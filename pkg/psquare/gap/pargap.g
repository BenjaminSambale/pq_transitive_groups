# SPDX-License-Identifier: GPL-2.0-or-later

BindGlobal("PSquareParGAPPackGroup", g -> [GeneratorsOfGroup(g), Size(g)]);

BindGlobal("PSquareParGAPUnpackGroup", function(data)
    local group;
    group := Group(data[1], ());
    SetSize(group, data[2]);
    return group;
end);

BindGlobal("PSquareParGAPWorkerState", rec());

BindGlobal("PSquareParGAPWorkerInit", function(p, packed)
    local top;
    PSquareParGAPWorkerState.prime := p;
    for top in packed do top.group := PSquareParGAPUnpackGroup(top.group); od;
    PSquareParGAPWorkerState.tops := List(packed, top -> PSquareCompactTopContext(p, top));
end);

BindGlobal("PSquareParGAPCompute", function(task)
    local start, p, ctx, plan, primitive, descriptor, output;
    start := Runtime();
    p := PSquareParGAPWorkerState.prime;
    if task.index = 0 then
        for descriptor in task.locals do
            descriptor.group := PSquareParGAPUnpackGroup(descriptor.group);
        od;
        primitive := PSquarePrimitiveGroups(p, task.locals, task.options);
        if primitive.complete then primitive.groups := List(primitive.groups, PSquareParGAPPackGroup); fi;
        output := rec(primitive := primitive);
    else
        ctx := PSquareParGAPWorkerState.tops[task.top];
        plan := PSquareCompactKernelPlan(p, ctx, PSquareCyclicRingPlan(p, task.modulus));
        output := PSquareCompactQuotientRows(p, ctx, plan, task.first, task.last);
    fi;
    output.index := task.index;
    output.rank := ValueGlobal("MPI_Comm_rank")();
    output.cpu_ms := Runtime()-start;
    return output;
end);

BindGlobal("PSquareParGAPParts", function(p, moduli, prime, locals, opts)
    local name, workers, preflight, ring, tasks, batches, descriptors, packed, tops,
        ctx, plan, block, part, first, last, top, stats, schedule, quotient, q,
        directory, primitive, primitiveProvider, primitiveOptions, results, i, output,
        start, dispatched, progress;
    for name in ["MPI_Initialized", "MPI_Comm_rank", "MPI_Comm_size",
            "BroadcastMsg", "MasterSlave", "TaskInputIterator"] do
        if not IsBoundGlobal(name) then Error("PSquare: start ParGAP first"); fi;
    od;
    if not ValueGlobal("MPI_Initialized")() or ValueGlobal("MPI_Comm_rank")() <> 0 then
        Error("PSquare: call the parallel constructor on the ParGAP master");
    fi;
    workers := ValueGlobal("MPI_Comm_size")()-1;
    if workers < 1 then Error("PSquare: at least one ParGAP worker is required"); fi;
    progress := IsBound(opts.progress) and opts.progress;
    start := NanosecondsSinceEpoch();
    preflight := PSquareCompactRingPlans(p, moduli, opts);
    if not preflight.complete then return preflight; fi;

    primitiveOptions := rec();
    for name in ["primitive_provider", "max_linear_order"] do
        if IsBound(opts.(name)) then primitiveOptions.(name) := opts.(name); fi;
    od;
    primitiveProvider := "auto";
    if IsBound(opts.primitive_provider) then primitiveProvider := opts.primitive_provider; fi;
    if not primitiveProvider in ["auto", "catalogue", "theory"] then
        Error("primitive_provider must be auto, catalogue or theory");
    fi;
    primitive := fail;
    if primitiveProvider <> "theory" then
        primitive := PSquarePrimitiveGroups(p, locals, rec(primitive_provider := "catalogue"));
        if not primitive.complete then
            if primitiveProvider = "catalogue" then return primitive; fi;
            primitive := fail;
        fi;
    fi;

    descriptors := PSquareCompactTops(p, prime);
    tops := List(descriptors, top -> PSquareCompactTopContext(p, top));
    packed := List(descriptors, ShallowCopy);
    for top in packed do top.group := PSquareParGAPPackGroup(top.group); od;
    tasks := [];
    schedule := [];
    for ring in preflight.rings do
        quotient := rec(complete := true, status := "complete", modulus := ring.modulus,
            candidate_count := ring.candidate_count, records := [], counts_by_top := [], cpu_ms := 0);
        Add(schedule, quotient);
        for top in [1..Length(tops)] do
            ctx := tops[top];
            plan := PSquareCompactKernelPlan(p, ctx, ring);
            stats := rec(top_index := top, count := 0, kernel_classes := plan.count,
                tasks := 0, ranks := []);
            if ctx.direct then stats.method := "characters"; else stats.method := "primary lifts"; fi;
            Add(quotient.counts_by_top, stats);
            block := Minimum(4096, Maximum(16, QuoInt(plan.count+4*workers-1, 4*workers)));
            for part in [0..QuoInt(plan.count-1, block)] do
                first := part*block+1;
                last := Minimum(first+block-1, plan.count);
                Add(tasks, rec(index := Length(tasks)+1, modulus := ring.modulus, top := top,
                    first := first, last := last));
                stats.tasks := stats.tasks+1;
            od;
        od;
    od;
    batches := ShallowCopy(tasks);
    StableSort(batches, {a, b} -> a.last-a.first > b.last-b.first);
    if primitive = fail then
        Add(batches, rec(index := 0, top := 0, modulus := 0, options := primitiveOptions,
            locals := List(locals, x -> rec(group := PSquareParGAPPackGroup(x.group),
                normalizer_index := x.normalizer_index, outer := x.outer))), 1);
    fi;

    directory := PackageInfo("PSquare")[1].InstallationPath;
    results := [];
    ValueGlobal("BroadcastMsg")(Concatenation(
        "SetPackagePath(\"PSquare\",", ViewString(directory), ");;",
        "if LoadPackage(\"PSquare\") <> true then Error(\"PSquare worker load failed\"); fi;",
        "PSquareParGAPWorkerInit(", String(p), ",", String(packed), ");;",
        "MasterSlave(ReturnFail, PSquareParGAPCompute, ReturnFail);;",
        "Unbind(PSquareParGAPWorkerState.tops);;"));
    dispatched := NanosecondsSinceEpoch();
    ValueGlobal("MasterSlave")(ValueGlobal("TaskInputIterator")(batches), ReturnFail,
        function(task, output)
            if output.index <> task.index or IsBound(results[task.index+1])
                    or not output.rank in [1..workers] then
                Error("PSquare: invalid ParGAP task result");
            fi;
            if task.index <> 0 and Length(output.rows) <> task.last-task.first+1 then
                Error("PSquare: incomplete kernel range");
            fi;
            results[task.index+1] := output;
            if progress then
                Print("PARGAP task=", task.index, " rank=", output.rank, " top=", task.top,
                    " cpu_ms=", output.cpu_ms, " modulus=", task.modulus, "\n");
            fi;
            return ValueGlobal("NO_ACTION");
        end);
    if Number(results) <> Length(batches) then Error("PSquare: missing ParGAP task result"); fi;
    if primitive = fail then
        primitive := results[1].primitive;
        if not primitive.complete then return primitive; fi;
        primitive.groups := List(primitive.groups, PSquareParGAPUnpackGroup);
    fi;
    for q in schedule do q.batches := []; od;
    for i in [1..Length(tasks)] do
        output := results[i+1];
        top := tasks[i].top;
        q := schedule[Position(moduli, tasks[i].modulus)];
        Add(q.batches, [top, output.rows]);
        stats := q.counts_by_top[top];
        stats.count := stats.count + output.count;
        AddSet(stats.ranks, output.rank);
        q.cpu_ms := q.cpu_ms + output.cpu_ms;
    od;
    return rec(complete := true, primitive := primitive, tops := tops, quotients := schedule,
        timing := rec(workers := workers, tasks := Length(batches),
            planning_wall_ms := QuoInt(dispatched-start, 10^6),
            dispatch_wall_ms := QuoInt(NanosecondsSinceEpoch()-dispatched, 10^6),
            worker_cpu_ms := Sum(Compacted(results), r -> r.cpu_ms)));
end);

BindGlobal("PSquareParGAPConstruction", function(arguments, detailed)
    local result;
    result := PSquareCompactConstruction(arguments, PSquareParGAPParts, detailed);
    if IsBound(result.timing) then
        result.parallel := result.timing;
        Unbind(result.timing);
    fi;
    return result;
end);

BindGlobal("PrimeSquareParallelConstruction", function(arg)
    return PSquareParGAPConstruction(arg, true);
end);

BindGlobal("PSquareTransitiveCatalogue", function(degree)
    if degree <= 48 and LoadPackage("transgrp") = true and
        ValueGlobal("TransitiveGroupsAvailable")(degree) then
        return ValueGlobal("AllTransitiveGroups")(NrMovedPoints, degree);
    fi;
    return fail;
end);

BindGlobal("PSquareParGAPListResult", function(arguments)
    local request, provider, p, groups, start;
    request := PSquareRequest(arguments);
    p := request.prime;
    provider := "auto";
    if IsBound(request.options.transitive_provider) then provider := request.options.transitive_provider; fi;
    if not provider in ["auto", "catalogue", "theory"] then
        Error("transitive_provider must be auto, catalogue or theory");
    fi;
    if provider <> "theory" then
        start := Runtime();
        groups := PSquareTransitiveCatalogue(p^2);
        if groups <> fail then
            return rec(complete := true, status := "complete", prime := p, degree := p^2,
                groups := groups, total := Length(groups), transitive_provider := "TransGrp",
                cpu_ms := Runtime()-start);
        fi;
        if provider = "catalogue" then
            return rec(complete := false, status := "unavailable", prime := p, degree := p^2,
                reason := "transitive catalogue unavailable");
        fi;
    fi;
    return PSquareParGAPConstruction(arguments, false);
end);

BindGlobal("PrimeSquareTransitiveGroupsParallel", function(arg)
    local result;
    result := PSquareParGAPListResult(arg);
    if not result.complete then Error("Prime-square parallel construction declined: ", result.reason); fi;
    return result.groups;
end);
