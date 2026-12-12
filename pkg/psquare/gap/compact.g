# SPDX-License-Identifier: GPL-2.0-or-later

BindGlobal("PSquareCompactRingPlans", function(p, moduli, opts, indexed...)
    local limit, rings, e, ring, count, reason;
    limit := 2^22;
    if IsBound(opts.max_candidates) then limit := opts.max_candidates; fi;
    rings := [];
    for e in moduli do
        ring := PSquareCyclicRingPlan(p, e);
        count := ring.candidate_count;
        reason := "cyclic ring ideal count exceeds max_candidates";
        if not IsEmpty(indexed) then
            count := Maximum(Concatenation([1], List(ring.components,
                c -> (c.exponent+1)^c.number_factors)));
            reason := "primary cyclic ring ideal count exceeds max_candidates";
        fi;
        if count > limit then
            return rec(complete := false, status := "resource_guard",
                reason := reason, modulus := ring.modulus, candidates := count, limit := limit);
        fi;
        Add(rings, ring);
    od;
    return rec(complete := true, rings := rings);
end);

BindGlobal("PSquareCompactTop", function(p, descriptor, multiplier, projective)
    local ctx, normalizer, power, index, par, reducible, splitPrimes, n, q, socleOrder;
    ctx := PSquareNormalizePrime(p, descriptor.group, descriptor.normalizer);
    normalizer := ctx.normalizer;
    power := First(DivisorsInt(p-1), i -> multiplier^i in normalizer);
    index := Size(normalizer)/Size(ctx.group);
    # The Frattini argument reduces N(H)/H to the multipliers of C_p.
    reducible := [];
    splitPrimes := [];
    for par in projective do
        n := par.n;
        q := par.q;
        socleOrder := q^(n*(n-1)/2)*Product([2..n], i -> q^i-1)/Gcd(n, q-1);
        if n <= 2 or Size(descriptor.socle) <> socleOrder then continue; fi;
        AddSet(reducible, par.characteristic);
        # Dixon--Zalesski, Corollary 4.3, followed by the primary
        # filtration and restriction across the coprime field quotient.
        if [n,q] <> [3,2] and descriptor.e mod par.characteristic <> 0 then
            AddSet(splitPrimes, par.characteristic);
        fi;
    od;
    # The remaining residue augmentation exceptions in Proposition 1.4.
    if p = 11 and Size(ctx.group) = 660 then AddSet(reducible, 3); fi;
    if p = 23 and Size(ctx.group) = 10200960 then
        AddSet(reducible, 2);
        # Dixon--Zalesski, Section 6.3.4: one lift for the binary
        # augmentation kernel. Shapiro covers the other binary quotients.
        AddSet(splitPrimes, 2);
    fi;
    return rec(group := ctx.group,
        affine := IsSolvableGroup(ctx.group), conjugator := ctx.conjugator,
        direct := PSquareQuotientDirectCharacters(p, ctx.group, descriptor.socle),
        character_order := descriptor.e, multiplier := multiplier, scalar := multiplier^power,
        normalizer_order := index, reducible_primes := reducible, split_primes := splitPrimes,
        characters := List(GeneratorsOfGroup(ctx.group), h ->
            Position(descriptor.powers, Image(descriptor.hom, h^(ctx.conjugator^-1)))-1));
end);

BindGlobal("PSquareCompactTops", function(p, prime)
    local multiplier, projective;
    multiplier := PSquareCompactMultiplier(p);
    projective := PSquareProjectiveParameters(p);
    return List(prime, descriptor -> PSquareCompactTop(p, descriptor, multiplier, projective));
end);

BindGlobal("PSquareCompactTopContext", function(p, top)
    local ctx;
    ctx := ShallowCopy(top);
    ctx.images := List(GeneratorsOfGroup(top.group), h -> List([1..p], i -> i^h));
    ctx.zero := ListWithIdenticalEntries(Length(ctx.images), ListWithIdenticalEntries(p, 0));
    ctx.profiles := rec();
    ctx.plans := rec();
    ctx.primary := rec();
    return ctx;
end);

BindGlobal("PSquareCompactQuotientRows", function(p, ctx, plan, first, last)
    local rows, count;
    rows := [];
    count := 0;
    PSquareCompactVisitKernels(plan, first, last, function(indices, step)
        local classes;
        if ctx.direct then
            classes := Gcd(PSquareCompactConstantOrder(plan, indices), ctx.character_order);
            count := count + classes;
        else
            classes := PSquareCompactNativeLifts(p, ctx, plan, indices, step);
            count := count + Length(classes);
        fi;
        Add(rows, [ShallowCopy(indices), classes]);
    end);
    return rec(rows := rows, count := count);
end);

BindGlobal("PSquareCompactWreathPermutation", function(images, shifts, columns, back)
    return PermList(Concatenation(List([1..Length(images)], i ->
        columns[images[i]][1+shifts[i]])))^back;
end);

BindGlobal("PSquareCompactWreathLocals", function(p, e, locals, layout)
    return List(Filtered(locals, L -> L.normalizer_index = e), L ->
        rec(index := L.index, base_order := Size(L.group)^p,
            local_generators := List(GeneratorsOfGroup(L.group), g -> g^layout),
            columns := List([0..p-1], b -> List([0..e-1], i ->
                List([1..p], j -> b*p + j^(L.outer^i)))),
            lift_cache := rec()));
end);

BindGlobal("PSquareCompactCharacterOffsets", function(ctx, e, constant, count, index)
    return List(ctx.characters, x -> index*(constant/count)*x mod e);
end);

BindGlobal("PSquareCompactWreathGenerators", function(p, ctx, L, top, offsets, back)
    local key, lifts;
    if ctx.direct then
        key := String([top, offsets]);
        if not IsBound(L.lift_cache.(key)) then
            L.lift_cache.(key) := List([1..Length(ctx.images)], i ->
                PSquareCompactWreathPermutation(ctx.images[i],
                    ListWithIdenticalEntries(p, offsets[i]), L.columns, back));
        fi;
        lifts := L.lift_cache.(key);
    else
        if IsEmpty(offsets) then offsets := ctx.zero; fi;
        lifts := List([1..Length(ctx.images)], i ->
            PSquareCompactWreathPermutation(ctx.images[i], offsets[i], L.columns, back));
    fi;
    return Concatenation(L.local_generators, lifts);
end);

BindGlobal("PSquareCompactAssemble", function(result, parts, opts, detailed)
    local p, fullGroups, fullRecords, check, quotient, e, ring, locals, li, L, bi, batch, top, ctx,
        plan, entry, indices, levels, vector, kernelOrder, back, wreathBack, layout, identity,
        directCache, quotientCache, constant, offsets, classes, quotientGens, quotientKernel,
        wreathGens, wreathKernels, group, order, wreathOrder, prefix, suffix;
    p := result.prime;
    check := IsBound(opts.check_orders) and opts.check_orders;
    fullGroups := [];
    fullRecords := [];
    identity := [1..p];
    # Build consecutive block images by list concatenation and convert to
    # the package's point order with a single permutation conjugation.
    layout := PermList(List([0..p^2-1], i -> QuoInt(i,p)+1 + p*(i mod p)));
    for quotient in parts.quotients do
        e := quotient.modulus;
        ring := PSquareCyclicRingPlan(p, e);
        locals := PSquareCompactWreathLocals(p, e, result.simple_inputs, layout);
        quotientCache := List(parts.tops, ctx -> rec());
        for bi in [1..Length(quotient.batches)] do
            batch := quotient.batches[bi];
            Unbind(quotient.batches[bi]);
            top := batch[1];
            ctx := parts.tops[top];
            plan := PSquareCompactKernelPlan(p, ctx, ring);
            back := PSquareTopPermutation(ctx.conjugator^-1, e, p);
            wreathBack := layout * PSquareAxis(ctx.conjugator^-1, 1, p);
            directCache := quotientCache[top];
            for entry in batch[2] do
                indices := entry[1];
                kernelOrder := PSquareCompactKernelOrder(plan, indices);
                order := kernelOrder * Size(ctx.group);
                vector := PSquareCompactKernelVector(plan, indices);
                if kernelOrder > 1 then
                    wreathKernels := List(locals, L ->
                        PSquareCompactWreathPermutation(identity, vector, L.columns, wreathBack));
                    if detailed then
                        quotientKernel := PSquareQuotientPermutationFromData([identity, vector], e)^back;
                    fi;
                fi;
                if ctx.direct then
                    constant := PSquareCompactConstantOrder(plan, indices);
                    classes := List([0..entry[2]-1], i ->
                        PSquareCompactCharacterOffsets(ctx, e, constant, entry[2], i));
                else
                    classes := entry[2];
                fi;
                for offsets in classes do
                    if detailed then
                        if ctx.direct then
                            if not IsBound(directCache.(String(offsets))) then
                                directCache.(String(offsets)) := List([1..Length(ctx.images)], i ->
                                    PSquareQuotientPermutationFromData([ctx.images[i],
                                        ListWithIdenticalEntries(p, offsets[i])], e)^back);
                            fi;
                            quotientGens := ShallowCopy(directCache.(String(offsets)));
                            if kernelOrder > 1 then Add(quotientGens, quotientKernel); fi;
                            group := Group(quotientGens, ());
                        else
                            if IsEmpty(offsets) then offsets := ctx.zero; fi;
                            group := PSquareCompactQuotientGroup(ctx, plan, vector, offsets)^back;
                        fi;
                        SetSize(group, order);
                        levels := List([1..Length(indices)], i -> plan.profiles[i].levels[indices[i]]);
                        Add(quotient.records, rec(modulus := e, top_index := top, top_order := Size(ctx.group),
                            kernel_order := kernelOrder, order := order, levels := levels, group := group));
                    fi;
                    # Transitivity on blocks generates the other local factors.
                    for li in [1..Length(locals)] do
                        L := locals[li];
                        wreathGens := PSquareCompactWreathGenerators(p, ctx, L, top, offsets, wreathBack);
                        if kernelOrder > 1 then Add(wreathGens, wreathKernels[li]); fi;
                        group := Group(wreathGens, ());
                        wreathOrder := L.base_order*order;
                        if check then
                            if Size(group) <> wreathOrder or not IsTransitive(group, [1..p^2]) then
                                Error("PSquare: compact wreath generators failed validation");
                            fi;
                        else
                            SetSize(group, wreathOrder);
                        fi;
                        Add(fullGroups, group);
                        if detailed then
                            Add(fullRecords, rec(kind := "full_wreath",
                                parameter := [L.index, e, top, kernelOrder], order := wreathOrder));
                        fi;
                    od;
                od;
            od;
        od;
        Unbind(quotient.batches);
    od;
    prefix := [1..result.total-result.counts.primitive];
    suffix := [Length(prefix)+1..result.total];
    result.groups := Concatenation(result.groups{prefix}, fullGroups, result.groups{suffix});
    if detailed then
        result.records := Concatenation(result.records{prefix}, fullRecords, result.records{suffix});
    else
        Unbind(result.records);
    fi;
    result.counts.full_wreath := Length(fullGroups);
    result.total := Length(result.groups);
    result.quotients := parts.quotients;
    return result;
end);

