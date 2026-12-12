# SPDX-License-Identifier: GPL-2.0-or-later
BindGlobal("PSquareTopPermutation",function(g,e,p)
 return PermList(List([1..p*e],j->((QuoInt(j-1,e)+1)^g-1)*e+(j-1)mod e+1));
end);
BindGlobal("PSquareQuotientPermutationData", function(g, p, e)
    local images;
    images := List([0..p-1], j -> (j*e+1)^g-1);
    return [List(images, point -> QuoInt(point,e)+1), List(images, point -> point mod e)];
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
        ctx.primary.(ringKey) := rec(groups := rec(), offsets := rec());
    fi;
    work := ctx.primary.(ringKey);
    if IsBound(work.offsets.(kernelKey)) then return work.offsets.(kernelKey); fi;

    topGenerators := GeneratorsOfGroup(ctx.group);
    if IsBound(work.groups.(kernelKey)) then
        classes := work.groups.(kernelKey);
    else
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
    if IsBound(work.groups.(kernelKey)) then Unbind(work.groups.(kernelKey)); fi;
    return offsets;
end);

BindGlobal("PSquareCRTLiftClasses", function(ctx, p, plan, kernel)
    local indices, choices, topGenerators, modulus, tuple, lifts, i, offsets, group, result;
    indices := [1..Length(plan.components)];
    choices := List(indices, i ->
        PSquarePrimaryLiftOffsets(ctx, p, plan.components[i], kernel.levels[i]));
    topGenerators := GeneratorsOfGroup(ctx.group);
    modulus := plan.modulus;
    result := [];
    for tuple in Cartesian(choices) do
        lifts := [];
        for i in [1..Length(topGenerators)] do
            offsets := Sum(indices, j -> plan.components[j].crt * tuple[j][i]);
            Add(lifts, PermList(List([0..p*modulus-1], function(point)
                local block;
                block := QuoInt(point, modulus)+1;
                return 1 + modulus * (block^topGenerators[i]-1)
                    + ((point mod modulus) + offsets[block]) mod modulus;
            end)));
        od;
        # The combined lifts generate the fibre product over the common top.
        group := Group(Concatenation(GeneratorsOfGroup(kernel.group), lifts), ());
        SetSize(group, kernel.order * Size(ctx.group));
        Add(result, group);
    od;
    return result;
end);

BindGlobal("PSquareQuotientDirectCharacters", function(p, H, socle)
    # Prime projective lines have q=p-1 a power of two. The classified
    # socle order identifies this case, including catalogue input.
    return IsSolvableGroup(H) or (p >= 5 and (Size(H) in [Factorial(p)/2, Factorial(p)]
        or (p-1 = 2^LogInt(p-1, 2) and Size(socle) = p*(p-1)*(p-2))));
end);

BindGlobal("PSquareQuotientGroups",function(p,e,descriptors,opts,shared...)
 local plan,limit,base,B,levels,code,kernels,ks,descriptor,ctx,H,N,
       transversal,q,used,stabilizers,k,rawClasses,U,
       classReps,topBack,records,kernelReps,rows,start,constant,c,d,charhom,charQ,
       charGen,charPowers,a,liftgens,topStart,charKernel,directCharacters,
       contexts,work,method,ringKey,reusePrimary,selectedLevels;
 start:=Runtime();limit:=100000;if IsBound(opts.max_candidates)then limit:=opts.max_candidates;fi;
 plan:=PSquareCyclicRingPlan(p,e);
 if plan.candidate_count>limit then return rec(complete:=false,status:="resource_guard",
  reason:="cyclic ring ideal count exceeds max_candidates",modulus:=e,candidates:=plan.candidate_count,limit:=limit);fi;
 base:=PSquareQuotientBase(p,e);
 B:=Group(base,());kernels:=[];
 if not IsEmpty(shared) and IsBound(shared[1].levels) then
  selectedLevels := shared[1].levels.(String(e));
 else
  selectedLevels := PSquareCyclicRingLevels(plan);
 fi;
 for levels in selectedLevels do
  code:=PSquareCyclicRingCode(plan,levels);
  k:=PSquareQuotientKernel(base,code);
  Add(kernels,rec(group:=k,order:=code.order,levels:=levels));
 od;
 records:=[];rows:=[];
 contexts := [];
 reusePrimary := false;
 if not IsEmpty(shared) then
  contexts := shared[1].tops;
  reusePrimary := e in shared[1].reusable_moduli;
 fi;
 for descriptor in descriptors do
  topStart:=Runtime();
  if not IsBound(contexts[descriptor.index]) then
   ctx := PSquareNormalizePrime(p,descriptor.group,descriptor.normalizer);
   ctx.primary := rec();
   contexts[descriptor.index] := ctx;
  else
   ctx := contexts[descriptor.index];
  fi;
  H:=ctx.group;N:=ctx.normalizer;
  transversal:=List(RightTransversal(N,H));used:=[];kernelReps:=0;
  directCharacters := PSquareQuotientDirectCharacters(p,H,descriptor.socle);
  method := "native";
  if directCharacters then
   method := "characters";
  elif Length(plan.components) > 1 then
   method := "CRT";
  elif reusePrimary then
   ringKey := String(e);
   if not IsBound(ctx.primary.(ringKey)) then
    ctx.primary.(ringKey) := rec(groups := rec(), offsets := rec());
   fi;
   work := ctx.primary.(ringKey);
  fi;
  q:=Group(Concatenation(base,List(GeneratorsOfGroup(H),g->PSquareTopPermutation(g,e,p))),());
  topBack:=PSquareTopPermutation(ctx.conjugator^-1,e,p);
  for ks in kernels do
   k:=ks.group;
   if not IsNormal(q,k)then continue;fi;
   if ForAny(used,old->ForAny(transversal,g->k^PSquareTopPermutation(g,e,p)=old))then continue;fi;
   Add(used,k);kernelReps:=kernelReps+1;
   classReps:=[];
   if directCharacters then
    # Affine tops: average over C_p. Natural A_p/S_p: augmentation
    # subquotients have H^1=0 for coefficient primes dividing p-1.
    # The projective-line case has the same vanishing: the binary
    # augmentation is irreducible and the point-stabilizer characters
    # come from the field quotient. In each case only constant
    # characters remain, fixed by the normalizer.
    constant:=Product(base);c:=First(DivisorsInt(e),a->constant^a in k);
    if IsSolvableGroup(H)then charKernel:=SylowSubgroup(H,p);
    else charKernel:=DerivedSubgroup(H);fi;
    charhom:=NaturalHomomorphismByNormalSubgroup(H,charKernel);charQ:=Image(charhom,H);d:=Size(charQ);
    if d=1 then charGen:=One(charQ);else charGen:=First(Elements(charQ),g->Order(g)=d);fi;
    charPowers:=List([0..d-1],a->charGen^a);
    for a in [0..Gcd(c,d)-1]do
     liftgens:=List(GeneratorsOfGroup(H),g->PSquareTopPermutation(g,e,p)*constant^(a*(c/Gcd(c,d))*(Position(charPowers,Image(charhom,g))-1)));
     U:=Group(Concatenation(GeneratorsOfGroup(k),liftgens),());
     SetSize(U,ks.order*Size(H));Add(classReps,U);
    od;
   else
    stabilizers:=Filtered(transversal,g->not g in H and k^PSquareTopPermutation(g,e,p)=k);
    if method = "CRT" then
     rawClasses := PSquareCRTLiftClasses(ctx, p, plan, ks);
    else
     rawClasses := PSquareNativeLiftClasses(q, B, k);
     if reusePrimary then
      work.groups.(String(ks.levels[1])) := rawClasses;
     fi;
    fi;
    # Apply the diagonal action on the combined lifts, after base conjugacy.
    for U in rawClasses do
     if ForAny(classReps,old->ForAny(stabilizers,g->IsConjugate(q,U^PSquareTopPermutation(g,e,p),old)))then continue;fi;
     if Size(U)<>ks.order*Size(H)then Error("A quotient lift has the wrong order");fi;
     Add(classReps,U);
    od;
   fi;
   for U in classReps do
    Add(records,rec(modulus:=e,top_index:=descriptor.index,top_order:=Size(H),
     kernel_order:=ks.order,order:=Size(U),levels:=ks.levels,group:=U^topBack));
   od;
  od;
  Add(rows,rec(top_index:=descriptor.index,kernel_classes:=kernelReps,
   count:=Number(records,r->r.top_index=descriptor.index),method:=method));
  if IsBound(opts.progress)and opts.progress then Print("QUOTIENT modulus=",e," top=",descriptor.index," classes=",rows[Length(rows)].count," cpu_ms=",Runtime()-topStart," method=",method,"\n");fi;
 od;
 return rec(complete:=true,status:="complete",modulus:=e,records:=records,
  counts_by_top:=rows,candidate_count:=plan.candidate_count,cpu_ms:=Runtime()-start);
end);

BindGlobal("PSquareQuotientSequence", function(p, moduli, descriptors, opts, shared...)
    local contexts, modulus, factors, quotients, result;
    if IsEmpty(shared) then contexts := rec(tops := []); else contexts := shared[1]; fi;
    contexts.reusable_moduli := [];
    for modulus in moduli do
        factors := Collected(FactorsInt(modulus));
        if Length(factors) > 1 then
            UniteSet(contexts.reusable_moduli, List(factors, f -> f[1]^f[2]));
        fi;
    od;
    quotients := [];
    for modulus in moduli do
        result := PSquareQuotientGroups(p, modulus, descriptors, opts, contexts);
        if not result.complete then return result; fi;
        Add(quotients, result);
    od;
    return rec(complete := true, quotients := quotients);
end);
