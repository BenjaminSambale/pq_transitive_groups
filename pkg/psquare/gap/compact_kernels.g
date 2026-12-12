# SPDX-License-Identifier: GPL-2.0-or-later

BindGlobal("PSquareCompactMultiplier", function(p)
    local root;
    root := Int(Z(p));
    return PermList(List([0..p-1], i -> 1 + (root*i mod p)));
end);

BindGlobal("PSquareCompactFactorAction", function(component, multiplier)
    return PermList(List(component.idempotents, idempotent ->
        Position(component.idempotents, Permuted(idempotent, multiplier))));
end);

BindGlobal("PSquareCompactInvariantLevels", function(p, ctx, component, constant)
    local n, a, q, ell, action, parts, partOf, i, j, bounds, shift, projection,
        idempotent, h, vectors, vector, levels, result, enumerate;
    n := component.number_factors;
    a := component.exponent;
    # For nonaffine tops with irreducible residue augmentation, its
    # invariant subgroups at prime powers are precisely the scalar levels.
    if ctx.affine or not component.prime in ctx.reducible_primes then
        if ctx.affine then
            action := PSquareCompactFactorAction(component, ctx.multiplier^((p-1)/ctx.character_order));
            parts := Orbits(Group(action), [1..n]);
        else
            parts := [[constant], Difference([1..n], [constant])];
        fi;
        partOf := List([1..n], i -> PositionProperty(parts, part -> i in part));
        return Set(List(Tuples([0..a], Length(parts)), tuple -> tuple{partOf}));
    fi;

    # The projection of h(X^s epsilon_i) onto component j generates
    # an ideal of valuation b_ij as h and s range over the given generators
    # and the cyclic shifts. Invariance is equivalent to j_j <= j_i + b_ij.
    q := component.modulus;
    ell := component.prime;
    shift := PermList(Concatenation([2..p], [1]));
    bounds := List([1..n], i -> List([1..n], j -> a));
    for i in [1..n] do
        bounds[i][i] := 0;
        idempotent := component.idempotents[i];
        vectors := List([0..p-1], s -> Permuted(idempotent, shift^s));
        for h in GeneratorsOfGroup(ctx.group) do
            for vector in vectors do
                vector := Permuted(vector, h);
                for j in [1..n] do
                    if bounds[i][j] = 0 then continue; fi;
                    projection := PSquareCyclicMultiply(vector, component.idempotents[j], q);
                    bounds[i][j] := Minimum(bounds[i][j], LogInt(Gcd(q, Gcd(projection)), ell));
                od;
            od;
        od;
    od;
    levels := [];
    result := [];
    enumerate := function(i, lower, upper)
        local level, lo, hi, j;
        if i > n then
            Add(result, ShallowCopy(levels));
            return;
        fi;
        for level in [lower[i]..upper[i]] do
            levels[i] := level;
            lo := ShallowCopy(lower);
            hi := ShallowCopy(upper);
            for j in [i+1..n] do
                lo[j] := Maximum(lo[j], level - bounds[j][i]);
                hi[j] := Minimum(hi[j], level + bounds[i][j]);
            od;
            enumerate(i+1, lo, hi);
        od;
    end;
    enumerate(1, ListWithIdenticalEntries(n, 0), ListWithIdenticalEntries(n, a));
    return result;
end);

BindGlobal("PSquareCompactPrimaryProfile", function(p, ctx, component)
    local key, constant, levels, action, images, profile;
    key := String(component.modulus);
    if IsBound(ctx.profiles.(key)) then return ctx.profiles.(key); fi;
    constant := Position(component.factor_degrees, 1);
    levels := PSquareCompactInvariantLevels(p, ctx, component, constant);
    action := PSquareCompactFactorAction(component, ctx.scalar);
    images := List(levels, level -> PositionSorted(levels, Permuted(level, action)));
    if ForAny([1..Length(levels)], i -> not IsBound(levels[images[i]])
            or levels[images[i]] <> Permuted(levels[i], action)) then
        Error("PSquare: block normalizer does not permute the invariant kernels");
    fi;
    profile := rec(component := component, constant := constant, levels := levels,
        action := PermList(images), vectors := [], orders := [],
        constant_orders := List(levels, level -> component.prime^level[constant]));
    ctx.profiles.(key) := profile;
    return profile;
end);

BindGlobal("PSquareCompactKernelPlan", function(p, ctx, ring, indexed...)
    local profiles, branches, counts, i, step, ends, choices, nextStep, n, j, cycle, unseen,
        power, profilesCount, steps, levelSteps, key, weighted, liftCounts, liftEnds, weight;
    key := String(ring.modulus);
    weighted := not IsEmpty(indexed);
    if weighted then key := Concatenation(key, "_weighted"); fi;
    if IsBound(ctx.plans.(key)) then return ctx.plans.(key); fi;
    profiles := List(ring.components, c -> PSquareCompactPrimaryProfile(p, ctx, c));
    profilesCount := Length(profiles);
    steps := DivisorsInt(ctx.normalizer_order);
    branches := [];
    counts := [];
    liftCounts := [];
    counts[profilesCount+1] := [];
    for step in steps do counts[profilesCount+1][step] := 1; od;
    if weighted then liftCounts[profilesCount+1] := ShallowCopy(counts[profilesCount+1]); fi;
    # A prefix leaves the subgroup generated by scalar^step. At each
    # coordinate, visit its orbit minima and continue with their stabilizers.
    for i in Reversed([1..profilesCount]) do
        branches[i] := [];
        counts[i] := [];
        if weighted then liftCounts[i] := []; fi;
        n := Length(profiles[i].levels);
        levelSteps := steps;
        if i = 1 then levelSteps := [1]; fi;
        for step in levelSteps do
            power := profiles[i].action^step;
            choices := [];
            ends := [0];
            if weighted then liftEnds := [0]; fi;
            unseen := BlistList([1..n], [1..n]);
            for j in [1..n] do
                if not unseen[j] then continue; fi;
                cycle := Cycle(power, j);
                for nextStep in cycle do unseen[nextStep] := false; od;
                nextStep := step*Length(cycle);
                Add(choices, [j, nextStep]);
                Add(ends, Last(ends) + counts[i+1][nextStep]);
                if weighted then
                    # The constant quotient and its character count
                    # factor independently across primary components.
                    weight := Gcd(profiles[i].constant_orders[j], ctx.character_order);
                    Add(liftEnds, Last(liftEnds) + weight*liftCounts[i+1][nextStep]);
                fi;
            od;
            branches[i][step] := rec(choices := choices, ends := ends);
            counts[i][step] := Last(ends);
            if weighted then
                branches[i][step].lift_ends := liftEnds;
                liftCounts[i][step] := Last(liftEnds);
            fi;
        od;
    od;
    ctx.plans.(key) := rec(ring := ring, profiles := profiles, branches := branches,
        count := counts[1][1]);
    if weighted then ctx.plans.(key).lift_count := liftCounts[1][1]; fi;
    return ctx.plans.(key);
end);

BindGlobal("PSquareCompactVisitKernels", function(plan, first, last, emit)
    local indices, visit;
    indices := [];
    visit := function(i, step, first, last)
        local branch, j, choice, start;
        if i > Length(plan.profiles) then
            emit(indices, step);
            return;
        fi;
        branch := plan.branches[i][step];
        j := PositionSorted(branch.ends, first)-1;
        while branch.ends[j] < last do
            choice := branch.choices[j];
            start := branch.ends[j];
            indices[i] := choice[1];
            visit(i+1, choice[2], Maximum(first-start, 1),
                Minimum(last, branch.ends[j+1])-start);
            j := j+1;
        od;
    end;
    visit(1, 1, first, last);
end);

BindGlobal("PSquareCompactKernelVector", function(plan, indices)
    local e, result, i, profile, component, index, v, j;
    e := plan.ring.modulus;
    result := ListWithIdenticalEntries(plan.ring.prime, 0);
    for i in [1..Length(indices)] do
        profile := plan.profiles[i];
        component := profile.component;
        index := indices[i];
        if not IsBound(profile.vectors[index]) then
            v := Sum([1..component.number_factors], j ->
                component.prime^profile.levels[index][j] * component.idempotents[j]);
            profile.vectors[index] := List(v, x -> x mod component.modulus);
        fi;
        result := result + plan.ring.components[i].crt * profile.vectors[index];
    od;
    return List(result, x -> x mod e);
end);

BindGlobal("PSquareCompactKernelOrder", function(plan, indices)
    local result, i, profile, index;
    result := 1;
    for i in [1..Length(indices)] do
        profile := plan.profiles[i];
        index := indices[i];
        if not IsBound(profile.orders[index]) then
            profile.orders[index] := PSquareCyclicPrimaryOrder(profile.component, profile.levels[index]);
        fi;
        result := result * profile.orders[index];
    od;
    return result;
end);

BindGlobal("PSquareCompactConstantOrder", function(plan, indices)
    return Product([1..Length(indices)], i -> plan.profiles[i].constant_orders[indices[i]]);
end);
