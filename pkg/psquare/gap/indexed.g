# SPDX-License-Identifier: GPL-2.0-or-later

BindGlobal("PSquareIndexedQuotient", function(family, number)
    local ctx, plan, i, step, indices, character, count, branch, j, choice, offset, weight;
    ctx := family.context;
    plan := family.plan;
    if not ctx.direct then
        i := PositionSorted(family.row_ends, number)-1;
        return [family.rows[i][1], family.rows[i][2][number-family.row_ends[i]]];
    fi;
    indices := [];
    character := 0;
    count := 1;
    step := 1;
    for i in [1..Length(plan.profiles)] do
        branch := plan.branches[i][step];
        j := PositionSorted(branch.lift_ends, number)-1;
        choice := branch.choices[j];
        indices[i] := choice[1];
        weight := Gcd(plan.profiles[i].constant_orders[choice[1]], ctx.character_order);
        offset := number-branch.lift_ends[j]-1;
        character := character + count*(offset mod weight);
        count := count*weight;
        number := QuoInt(offset, weight)+1;
        step := choice[2];
    od;
    return [indices, PSquareCompactCharacterOffsets(ctx, plan.ring.modulus,
        PSquareCompactConstantOrder(plan, indices), count, character)];
end);

BindGlobal("PSquareIndexedGroupAt", function(collection, number)
    local family, within, L, quotient, ctx, p, kernelOrder, gens, group, order, vector;
    if not IsPosInt(number) or number > collection.total then
        Error("PrimeSquare representative number is out of range");
    fi;
    if number <= collection.prefix_count then return collection.eager_groups[number]; fi;
    number := number-collection.prefix_count;
    if number > collection.counts.full_wreath then
        return collection.eager_groups[collection.prefix_count+number-collection.counts.full_wreath];
    fi;
    family := collection.wreath_families[PositionSorted(collection.wreath_ends, number)];
    within := number-family.first;
    L := family.locals[1+(within mod Length(family.locals))];
    quotient := PSquareIndexedQuotient(family, 1+QuoInt(within, Length(family.locals)));
    ctx := family.context;
    p := collection.prime;
    kernelOrder := PSquareCompactKernelOrder(family.plan, quotient[1]);
    gens := PSquareCompactWreathGenerators(p, ctx, L, family.top_index, quotient[2], family.back);
    if kernelOrder > 1 then
        vector := PSquareCompactKernelVector(family.plan, quotient[1]);
        Add(gens, PSquareCompactWreathPermutation([1..p], vector, L.columns, family.back));
    fi;
    group := Group(gens, ());
    order := L.base_order*Size(ctx.group)*kernelOrder;
    if collection.check_orders then
        if Size(group) <> order or not IsTransitive(group, [1..p^2]) then
            Error("PSquare: indexed wreath generators failed validation");
        fi;
    else
        SetSize(group, order);
    fi;
    return group;
end);

BindGlobal("PrimeSquareTransitiveGroupIndex", function(arg)
    local request, result, rings, opts, p, layout, tops, ring, locals, top, ctx, family,
        work, row, wreathCount;
    request := PSquareRequest(arg);
    opts := request.options;
    p := request.prime;
    rings := [];
    result := PSquareConstruct(arg, function(p, moduli, prime, locals, opts)
        local preflight, primitive;
        preflight := PSquareCompactRingPlans(p, moduli, opts, true);
        if not preflight.complete then return preflight; fi;
        primitive := PSquarePrimitiveGroups(p, locals, opts);
        if not primitive.complete then return primitive; fi;
        rings := preflight.rings;
        return rec(complete := true, primitive := primitive, quotients := []);
    end);
    if not result.complete then return result; fi;
    result.eager_groups := result.groups;
    Unbind(result.groups);
    result.wreath_families := [];
    result.wreath_ends := [];
    result.prefix_count := result.total;
    result.check_orders := IsBound(opts.check_orders) and opts.check_orders;
    result.group_at := number -> PSquareIndexedGroupAt(result, number);
    if p = 2 then return result; fi;

    result.prefix_count := result.total-result.counts.primitive;
    layout := PermList(List([0..p^2-1], i -> QuoInt(i,p)+1+p*(i mod p)));
    tops := List(PSquareCompactTops(p, result.prime_inputs), t -> PSquareCompactTopContext(p, t));
    wreathCount := 0;
    for ring in rings do
        locals := PSquareCompactWreathLocals(p, ring.modulus, result.simple_inputs, layout);
        for top in [1..Length(tops)] do
            ctx := tops[top];
            family := rec(top_index := top, context := ctx, locals := locals,
                first := wreathCount+1, back := layout*PSquareAxis(ctx.conjugator^-1, 1, p));
            if ctx.direct then
                family.plan := PSquareCompactKernelPlan(p, ctx, ring, true);
                family.quotient_count := family.plan.lift_count;
            else
                family.plan := PSquareCompactKernelPlan(p, ctx, ring);
                work := PSquareCompactQuotientRows(p, ctx, family.plan, 1, family.plan.count);
                family.rows := work.rows;
                family.row_ends := [0];
                for row in work.rows do Add(family.row_ends, Last(family.row_ends)+Length(row[2])); od;
                family.quotient_count := work.count;
            fi;
            wreathCount := wreathCount + family.quotient_count*Length(locals);
            Add(result.wreath_families, family);
            Add(result.wreath_ends, wreathCount);
        od;
    od;
    result.counts.full_wreath := wreathCount;
    result.total := result.total+wreathCount;
    return result;
end);
