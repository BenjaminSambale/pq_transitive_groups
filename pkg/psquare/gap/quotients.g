# SPDX-License-Identifier: GPL-2.0-or-later
BindGlobal("PSquareTopPermutation",function(g,e,p)
 return PermList(List([1..p*e],j->((QuoInt(j-1,e)+1)^g-1)*e+(j-1)mod e+1));
end);
BindGlobal("PSquareQuotientPermutationFromData", function(data, e)
    return PermList(Concatenation(List([1..Length(data[1])], j ->
        List([0..e-1], offset -> (data[1][j]-1)*e + (offset+data[2][j]) mod e + 1))));
end);

BindGlobal("PSquareNormalizePrime",function(p,H,N)
 local c,orb,q;
 c:=First(GeneratorsOfGroup(SylowSubgroup(H,p)),x->Order(x)=p);
 orb:=List([0..p-1],j->1^(c^j));q:=PermList(orb)^-1;
 if c^q<>PermList(Concatenation([2..p],[1]))then Error("p-cycle alignment failed");fi;
 return rec(group:=H^q,normalizer:=N^q,conjugator:=q);
end);
BindGlobal("PSquareQuotientBase", function(p, modulus)
    return List([1..p], j -> PermList(Concatenation(
        [1..(j-1)*modulus], [(j-1)*modulus+2..j*modulus],
        [(j-1)*modulus+1], [j*modulus+1..p*modulus])));
end);

BindGlobal("PSquareQuotientKernel", function(base, code)
    local kernel;
    kernel := Group(List(code.rows, v -> Product([1..Length(base)], j -> base[j]^v[j])), ());
    if Size(kernel) <> code.order then Error("Cyclic ideal generators have incorrect order"); fi;
    return kernel;
end);

BindGlobal("PSquareNativeLiftClasses", function(ambient, base, kernel)
    local hom, quotient, module, complements;
    hom := NaturalHomomorphismByNormalSubgroup(ambient, kernel);
    quotient := Image(hom, ambient);
    module := Image(hom, base);
    if IsTrivial(module) then return [ambient]; fi;
    complements := ComplementClassesRepresentatives(quotient, module);
    return List(complements, complement -> PreImage(hom, complement));
end);

BindGlobal("PSquarePrimaryCohomologyVanishes", function(H, p, ell)
    local plan, levels, code, fieldOne, basis;
    if Size(H) mod ell <> 0 then return true; fi;
    # Shapiro gives H^1(H, F_ell^p) from the point-stabilizer characters.
    if ForAny(AbelianInvariants(Stabilizer(H, 1)), n -> n mod ell = 0) then
        return false;
    fi;
    if OrderMod(ell, p) = p-1 then return true; fi;

    # Test irreducibility of the augmentation module using its cyclic subspaces.
    plan := PSquareCyclicRingPlan(p, ell);
    fieldOne := One(GF(ell));
    for levels in PSquareCyclicRingLevels(plan) do
        code := PSquareCyclicRingCode(plan, levels);
        if code.order <= 1 or code.order >= ell^(p-1) then continue; fi;
        if ForAny(code.rows, v -> Sum(v) mod ell <> 0) then continue; fi;
        basis := BaseMat(List(code.rows, v -> fieldOne * v));
        if ForAll(GeneratorsOfGroup(H), g ->
            ForAll(basis, v -> SolutionMat(basis, Permuted(v, g)) <> fail)) then
            return false;
        fi;
    od;
    # The constant and irreducible augmentation factors both have H^1=0.
    # The prime-power filtration extends this to all primary quotients.
    return true;
end);

BindGlobal("PSquarePrimaryLiftOffsets", function(ctx, p, component, levels)
    local modulus, ringKey, kernelKey, work, plan, code, classes, blocks,
        topGenerators, expected, offsets, group, hom, generator, lift, vectors;
    modulus := component.modulus;
    ringKey := String(modulus);
    kernelKey := String(levels);
    if not IsBound(ctx.primary.(ringKey)) then
        ctx.primary.(ringKey) := rec(offsets := rec());
    fi;
    work := ctx.primary.(ringKey);
    if IsBound(work.offsets.(kernelKey)) then return work.offsets.(kernelKey); fi;

    topGenerators := GeneratorsOfGroup(ctx.group);
    if not IsBound(work.split) then
        work.split := PSquarePrimaryCohomologyVanishes(ctx.group, p, component.prime);
    fi;
    if work.split then
        offsets := [ListWithIdenticalEntries(Length(topGenerators), ListWithIdenticalEntries(p, 0))];
        work.offsets.(kernelKey) := offsets;
        return offsets;
    fi;
    if not IsBound(work.ambient) then
        work.base := PSquareQuotientBase(p, modulus);
        work.base_group := Group(work.base, ());
        work.ambient := Group(Concatenation(work.base,
            List(topGenerators, g -> PSquareTopPermutation(g, modulus, p))), ());
    fi;
    plan := PSquareCyclicRingPlan(p, modulus);
    code := PSquareCyclicRingCode(plan, [levels]);
    classes := PSquareNativeLiftClasses(work.ambient, work.base_group,
        PSquareQuotientKernel(work.base, code));
    expected := code.order * Size(ctx.group);
    if ForAny(classes, g -> Size(g) <> expected) then
        Error("A primary quotient lift has the wrong order");
    fi;

    blocks := List([1..p], j -> [(j-1)*modulus+1..j*modulus]);
    offsets := [];
    for group in classes do
        hom := ActionHomomorphism(group, blocks, OnSets);
        vectors := [];
        for generator in topGenerators do
            lift := PreImagesRepresentative(hom, generator);
            if lift = fail then Error("A primary lift does not project onto the top"); fi;
            Add(vectors, List([1..p], j -> (((j-1)*modulus+1)^lift-1) mod modulus));
        od;
        Add(offsets, vectors);
    od;
    work.offsets.(kernelKey) := offsets;
    return offsets;
end);

BindGlobal("PSquareQuotientDirectCharacters", function(p, H, socle)
    # Prime projective lines have q=p-1 a power of two. The classified
    # socle order identifies this case, including catalogue input.
    return IsSolvableGroup(H) or (p >= 5 and (Size(H) in [Factorial(p)/2, Factorial(p)]
        or (p-1 = 2^LogInt(p-1, 2) and Size(socle) = p*(p-1)*(p-2))));
end);
