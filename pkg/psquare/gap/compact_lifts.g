# SPDX-License-Identifier: GPL-2.0-or-later

BindGlobal("PSquareCompactPrimaryOffsets", function(p, ctx, profile, index)
    local c, levels, key, work, aug, order, abelian, hom, gen, powers, shifts, cycle, sections,
        pointClasses, augClasses, constant, constantClasses, step, meanInverse, offsets, shift, i;
    c := profile.component;
    if Size(ctx.group) mod c.prime <> 0 or c.prime in ctx.split_primes then
        return [ctx.zero];
    fi;
    levels := profile.levels[index];
    key := String(c.modulus);
    if not IsBound(ctx.primary.(key)) then
        ctx.primary.(key) := rec(groups := rec(), offsets := rec());
    fi;
    work := ctx.primary.(key);
    if IsBound(work.offsets.(String(levels))) then return work.offsets.(String(levels)); fi;

    aug := Set(levels{Difference([1..c.number_factors], [profile.constant])});
    if Length(aug) = 1 then
        # Here the augmentation quotient is the augmentation module modulo
        # ell^j. By Shapiro, its cohomology is the point-stabilizer characters
        # modulo restrictions of the top characters. The restriction is
        # injective since the stabilizer has index p, coprime to ell.
        if not IsBound(ctx.point_abelianization) then
            ctx.point_stabilizer := Stabilizer(ctx.group, 1);
            ctx.point_hom := NaturalHomomorphismByNormalSubgroup(ctx.point_stabilizer,
                DerivedSubgroup(ctx.point_stabilizer));
            ctx.point_abelianization := Image(ctx.point_hom);
        fi;
        abelian := ctx.point_abelianization;
        order := c.prime^aug[1];
        pointClasses := Gcd(order, Size(abelian));
        if pointClasses = 1 or IsCyclic(abelian) then
            augClasses := pointClasses/Gcd(order, ctx.character_order);
            shifts := [ctx.zero];
            if augClasses > 1 then
                if not IsBound(ctx.point_exponents) then
                    gen := First(GeneratorsOfGroup(abelian), g -> Order(g) = Size(abelian));
                    if gen = fail then gen := First(Elements(abelian), g -> Order(g) = Size(abelian)); fi;
                    powers := List([0..Size(abelian)-1], i -> gen^i);
                    hom := ctx.point_hom;
                    cycle := PermList(Concatenation([2..p], [1]));
                    sections := List([0..p-1], i -> cycle^i);
                    ctx.point_exponents := List(GeneratorsOfGroup(ctx.group), h ->
                        List([1..p], i -> Position(powers, Image(hom, sections[i]*h*sections[i^h]^-1))-1));
                fi;
                step := order/pointClasses;
                meanInverse := PowerModInt(p, -1, c.modulus);
                shifts := List([0..augClasses-1], i ->
                    List(ctx.point_exponents, function(vector)
                        local v, mean;
                        v := List(vector, x -> i*step*x mod order);
                        mean := Sum(v)*meanInverse mod c.modulus;
                        return List(v, x -> (x-mean) mod c.modulus);
                    end));
            fi;
            constant := profile.constant_orders[index];
            constantClasses := Gcd(constant, ctx.character_order);
            if constantClasses = 1 then offsets := shifts;
            else
                step := constant/constantClasses;
                offsets := [];
                for shift in shifts do
                    for i in [0..constantClasses-1] do
                        Add(offsets, List([1..Length(shift)], j ->
                            List(shift[j], x -> (x+i*step*ctx.characters[j]) mod c.modulus)));
                    od;
                od;
            fi;
            work.offsets.(String(levels)) := offsets;
            return offsets;
        fi;
    fi;
    return PSquarePrimaryLiftOffsets(ctx, p, c, levels);
end);

BindGlobal("PSquareCompactQuotientGroup", function(ctx, plan, vector, offsets)
    local e, gens, i, group;
    e := plan.ring.modulus;
    gens := List([1..Length(ctx.images)], i ->
        PSquareQuotientPermutationFromData([ctx.images[i], offsets[i]], e));
    if not IsZero(vector) then
        Add(gens, PSquareQuotientPermutationFromData([[1..Length(vector)], vector], e));
    fi;
    return Group(gens, ());
end);

BindGlobal("PSquareCompactNativeLifts", function(p, ctx, plan, indices, step)
    local choices, e, result, offsets, tuple, vector, ambient, lifts, scalar, group, representatives;
    choices := List([1..Length(indices)], i ->
        PSquareCompactPrimaryOffsets(p, ctx, plan.profiles[i], indices[i]));
    if ForAll(choices, list -> Length(list) = 1 and ForAll(list[1], IsZero)) then
        return [[]];
    fi;
    e := plan.ring.modulus;
    result := [];
    for tuple in Cartesian(choices) do
        offsets := List(Sum([1..Length(indices)], i -> plan.ring.components[i].crt * tuple[i]),
            v -> List(v, x -> x mod e));
        Add(result, offsets);
    od;
    if Length(result) = 1 or step = ctx.normalizer_order then return result; fi;

    # The primary complements are already distinct modulo conjugacy by B.
    # Only the remaining block normalizer stabilizer can identify them.
    vector := PSquareCompactKernelVector(plan, indices);
    ambient := Group(Concatenation(PSquareQuotientBase(p, e),
        List(GeneratorsOfGroup(ctx.group), h -> PSquareTopPermutation(h, e, p))), ());
    scalar := PSquareTopPermutation(ctx.scalar^step, e, p);
    lifts := List([1..ctx.normalizer_order/step-1], i -> scalar^i);
    representatives := [];
    return Filtered(result, function(offsets)
        group := PSquareCompactQuotientGroup(ctx, plan, vector, offsets);
        if ForAny(lifts, g -> ForAny(representatives, old -> IsConjugate(ambient, group^g, old))) then
            return false;
        fi;
        Add(representatives, group);
        return true;
    end);
end);
