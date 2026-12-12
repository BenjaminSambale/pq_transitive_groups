# Product-action family for transitive groups of degree p*q, p<q prime.
# In prime degree, the primitive catalogue is the complete input list.

PQProductActionElement := function(a, b, p, q)
  local n;
  n := p * q;
  return PermList(List([1..n], function(x)
    local i, j;
    i := QuoInt(x - 1, q) + 1;
    j := (x - 1) mod q + 1;
    return (i^a - 1) * q + j^b;
  end));
end;

PQPrimeDegreeGroups := function(r)
  if r>1 and IsPrimeInt(r) and PrimitiveGroupsAvailable(r) then
    return List([1..NrPrimitiveGroups(r)],i->PrimitiveGroup(r,i));
  fi;
  Error("No complete primitive catalogue is available for prime degree ",r);
end;

PQPrimeSocleQuotient := function(h)
  local s, ep, q, d, a;
  s := Socle(h);
  ep := NaturalHomomorphismByNormalSubgroup(h, s);
  q := Image(ep);
  d := QuoInt(Size(h), Size(s));
  if d = 1 then
    return rec(group := h, socle := s, quotientMap := ep, quotient := q, degree := d,
               generator := One(q), lift := One(h));
  fi;
  if not IsCyclic(q) then
    Error("prime-degree socle quotient is not cyclic as expected");
  fi;
  a := MinimalGeneratingSet(q)[1];
  return rec(group := h, socle := s, quotientMap := ep, quotient := q, degree := d,
             generator := a, lift := PreImagesRepresentative(ep, a));
end;

PQQuotientNormalizerUnits := function(data)
  local normalizer, powers;
  if not IsBound(data.normalizerUnits) then
    normalizer := Normalizer(SymmetricGroup(LargestMovedPoint(data.group)),data.group);
    powers := List([0..data.degree-1],i->data.generator^i);
    data.normalizerUnits := Set(GeneratorsOfGroup(normalizer),g->
      Position(powers,Image(data.quotientMap,data.lift^g))-1);
  fi;
  return data.normalizerUnits;
end;

# Normalizing either projection changes the identification by multiplication
# by a unit modulo t. The inverse from the first projection generates the
# same subgroup of units, so the two images can be used together.
PQGoursatIdentifications := function(left,right,t)
  local units, actors, action;
  if t<=2 then return [1]; fi;
  units := Filtered([1..t-1],u->Gcd(u,t)=1);
  actors := Union(PQQuotientNormalizerUnits(left),PQQuotientNormalizerUnits(right));
  action := Group(List(actors,u->PermList(List([1..t],i->(u*i-1) mod t+1))));
  return List(OrbitsDomain(action,units),o->o[1]);
end;

PQCoordinateCycles := function(m, e)
  return List([1..m], function(i)
    return PermList(List([1..e*m], function(x)
      if QuoInt(x-1,e)+1 <> i then return x; fi;
      return e*(i-1)+(((x-1) mod e+1) mod e)+1;
    end));
  end);
end;

PQTopLift := function(e, h)
  local m;
  m := LargestMovedPoint(h);
  return PermList(List([1..e*m], function(x)
    return e*((QuoInt(x-1,e)+1)^h-1)+((x-1) mod e)+1;
  end));
end;

PQVectorGroup := function(basis,cycles)
  if Length(basis) = 0 then
    return Group(One(cycles[1]));
  fi;
  return Group(List(basis,v->Product([1..Length(cycles)],
    i->cycles[i]^Int(v[i]))));
end;

# Enumerate the kernels invariant under a prime-degree group H in C_e^m,
# one from each orbit of the lifted normalizer nh of H. The permutation
# action of H preserves the primary components of the base. Each component
# gives a list of invariant subgroups, by generators and order, and the
# permutations of this list induced by the generators of nh. The orbits
# are taken on tuples of indices, one for each prime, and the kernels are
# formed only for the representatives. The result also gives the stabilizer
# in nh of the i-th kernel.
PQMultiplierKernels := function(e,h,cycles,top,nh)
  local m, normalizerGens, components, part, p, a, primaryCycles, field,
        mats, keys, key, groups, lifts, cycle, liftedCycle, identity, shift,
        x, polynomial, factors, factor, cofactor, projector, coefficients,
        matrix, precision, square, modulus, idempotents, count, valuation,
        weights, bounds, image, tuples, vectors, degrees, g, i, j, y, n,
        domain, perms, reps, invariant, build;
  m := Length(cycles);
  normalizerGens := GeneratorsOfGroup(nh);
  invariant := k -> ForAll(GeneratorsOfGroup(top),x ->
    ForAll(GeneratorsOfGroup(k),y -> y^x in k));
  components := [];
  for part in Collected(FactorsInt(e)) do
    p := part[1];
    a := part[2];
    primaryCycles := List(cycles,c->c^QuoInt(e,p^a));
    field := GF(p);
    if a = 1 then
      mats := List(GeneratorsOfGroup(h),g ->
        Permuted(IdentityMat(m,field),g^-1));
      key := function(basis)
        if IsEmpty(basis) then return []; fi;
        return TriangulizedMat(List(basis,ShallowCopy));
      end;
      keys := Set(List(MTX.BasesSubmodules(GModuleByMats(mats,field)),key));
      Add(components,rec(count:=Length(keys),
        perms:=List(normalizerGens,n->PermList(List(keys,b->
          Position(keys,key(List(b,v->Permuted(v,n))))))),
        generators:=List(keys,b->List(b,v->Product([1..m],j->primaryCycles[j]^Int(v[j])))),
        sizes:=List(keys,b->p^Length(b))));
    elif p = m then
      # The cycle action is no longer semisimple modulo p. Enumerate only
      # this primary component, which is C_9^3 in degree 57.
      groups := Filtered(List(
        ConjugacyClassesSubgroups(Group(primaryCycles)),Representative),
        invariant);
      lifts := List(normalizerGens,n->PQTopLift(e,n));
      Add(components,rec(count:=Length(groups),
        perms:=List(lifts,n->PermList(List(groups,k->Position(groups,k^n)))),
        generators:=List(groups,GeneratorsOfGroup),
        sizes:=List(groups,Size)));
    else
      # An m-cycle makes the base the regular module of C_m. Each
      # irreducible factor of x^m-1 over GF(p) defines a direct summand
      # R_i over Z/(p^a), whose only C_m-invariant subgroups are the
      # p^(t_i) R_i. Let w_ij(g) be the p-adic valuation of the block
      # E_i g E_j, and a if this block is zero. The image of the sum of
      # the p^(t_i) R_i under g is the sum of the p^(t'_j) R_j with
      # t'_j = min(a, t_i+w_ij(g)), since it is again invariant under
      # the cycle when g normalizes H. Invariance means t' = t, that is
      # t_j <= t_i+w_ij(g) for all i and j.
      cycle := First(GeneratorsOfGroup(SylowSubgroup(h,m)),g -> not IsOne(g));
      liftedCycle := PQTopLift(e,cycle);
      modulus := p^a;
      identity := IdentityMat(m);
      shift := Permuted(identity,cycle^-1);
      x := Indeterminate(field);
      polynomial := x^m-One(field);
      factors := Factors(polynomial);
      idempotents := [];
      for factor in factors do
        cofactor := Quotient(polynomial,factor);
        projector := EuclideanRemainder(
          cofactor*GcdRepresentation(cofactor,factor)[1],polynomial);
        coefficients := CoefficientsOfUnivariatePolynomial(projector);
        matrix := Sum([1..Length(coefficients)],
          i -> Int(coefficients[i])*shift^(i-1)) mod modulus;
        # If E^2-E is divisible by p^k, replacing E by 3E^2-2E^3
        # makes the error divisible by p^(2k) and preserves its reduction.
        precision := 1;
        while precision < a do
          square := matrix*matrix mod modulus;
          matrix := (3*square-2*square*matrix) mod modulus;
          precision := 2*precision;
        od;
        Add(idempotents,matrix);
      od;
      count := Length(idempotents);
      valuation := function(mat)
        local v, row, y;
        v := a;
        for row in mat do
          for y in row do
            if y<>0 then v := Minimum(v,PValuation(y,p)); fi;
          od;
        od;
        return v;
      end;
      weights := function(g)
        local matrix, w, i, j, left;
        matrix := Permuted(identity,g^-1);
        w := [];
        for i in [1..count] do
          left := idempotents[i]*matrix mod modulus;
          w[i] := List([1..count],j->valuation(left*idempotents[j] mod modulus));
        od;
        return w;
      end;
      bounds := List([1..count],i->ListWithIdenticalEntries(count,a));
      for g in GeneratorsOfGroup(h) do
        if g in Group(cycle) then continue; fi;
        y := weights(g);
        bounds := List([1..count],i->List([1..count],j->Minimum(bounds[i][j],y[i][j])));
      od;
      tuples := [[]];
      for j in [1..count] do
        tuples := Concatenation(List(tuples,t -> List(Filtered([0..a],y ->
          ForAll([1..j-1],i -> y<=t[i]+bounds[i][j] and t[i]<=y+bounds[j][i])),
          y -> Concatenation(t,[y]))));
      od;
      tuples := Set(tuples);
      image := function(t,w)
        return List([1..count],j->Minimum(a,Minimum(List([1..count],i->t[i]+w[i][j]))));
      end;
      # R_i is free over Z/(p^a) with basis v_i, v_i c, ..., v_i c^(d_i-1),
      # where v_i is the first row of E_i and d_i the degree of the factor.
      degrees := List(factors,DegreeOfLaurentPolynomial);
      vectors := List([1..count],i->List([0..degrees[i]-1],k->
        Product([1..m],j->primaryCycles[j]^idempotents[i][1][j])^(liftedCycle^k)));
      Add(components,rec(count:=Length(tuples),
        perms:=List(List(normalizerGens,weights),w->PermList(List(tuples,t->
          Position(tuples,image(t,w))))),
        generators:=List(tuples,t->Concatenation(List(Filtered([1..count],j->t[j]<a),
          j->List(vectors[j],v->v^(p^t[j]))))),
        sizes:=List(tuples,t->Product([1..count],j->p^((a-t[j])*degrees[j])))));
    fi;
  od;
  for n in components do
    if ForAny(n.perms,IsBool) then Error("PQMultiplierKernels: normalizer action"); fi;
  od;
  domain := Cartesian(List(components,c->[1..c.count]));
  perms := List([1..Length(normalizerGens)],i->PermList(List(domain,t->
    Position(domain,List([1..Length(t)],j->t[j]^components[j].perms[i])))));
  reps := List(Orbits(Group(Concatenation([()],perms)),[1..Length(domain)]),o->o[1]);
  build := function(t)
    local gens, k;
    gens := Concatenation(List([1..Length(t)],j->components[j].generators[t[j]]));
    if IsEmpty(gens) then
      k := Group(One(cycles[1]));
    else
      k := Group(gens);
    fi;
    SetSize(k,Product([1..Length(t)],j->components[j].sizes[t[j]]));
    SetIsAbelian(k,true);
    return k;
  end;
  return rec(kernels:=List(reps,i->build(domain[i])),
    stabilizer:=i->Stabilizer(nh,reps[i],normalizerGens,perms,OnPoints));
end;

# For these tops, averaging an m-cycle splits the multiplier base into the
# diagonal and augmentation modules. The latter is irreducible modulo every
# prime dividing e. Shapiro identifies H^1 of the permutation module with
# Hom(H_1,C_j) over each quotient ring Z/j, and restriction from H accounts
# for all of it. The twists are diagonal characters, including the sign
# character for a symmetric top.
PQDiagonalAugmentationSections := function(e,h,cycles,top,character)
  local m, modulus, primary, primaryCycles, coprimeCycles, diagonal, differences, divisors,
        out, i, j, kernel, order, part, generators, g, twist, count, topLifts;
  m := Length(cycles);
  modulus := e;
  primary := [rec(generators:=[],size:=1)];
  if e mod m=0 then
    # This branch applies only to A_m and S_m, with m dividing e once.
    # The characteristic-m submodules form the chain 0 < D < U < V.
    # Every quotient has zero H^1, including V/D by H^2(H,F_m)=0.
    modulus := e/m;
    primaryCycles := List(cycles,c->c^modulus);
    Add(primary,rec(generators:=[Product(primaryCycles)],size:=m));
    Add(primary,rec(generators:=List([2..m],k->primaryCycles[k]/primaryCycles[1]),size:=m^(m-1)));
    Add(primary,rec(generators:=primaryCycles,size:=m^m));
  fi;
  coprimeCycles := List(cycles,c->c^(e/modulus));
  diagonal := Product(coprimeCycles);
  differences := List([2..m],k->coprimeCycles[k]/coprimeCycles[1]);
  divisors := DivisorsInt(modulus);
  out := [];
  for i in divisors do
    count := Gcd(character.degree,i);
    topLifts := [top];
    for twist in [1..count-1] do
      Add(topLifts,List([1..Length(top)],k->top[k]*diagonal^(character.exponents[k]*twist*i/count)));
    od;
    for j in divisors do
      kernel := Concatenation([diagonal^i],List(differences,d->d^j));
      order := Size(h)*(modulus/i)*(modulus/j)^(m-1);
      for part in primary do
        generators := Concatenation(kernel,part.generators);
        for twist in topLifts do
          g := Group(Concatenation(generators,twist));
          SetSize(g,order*part.size);
          Add(out,g);
        od;
      od;
    od;
  od;
  return out;
end;

PQAugmentationIrreducible := function(h,m,ell)
  local field, identity, basis, positions, matrices;
  if OrderMod(ell,m)=m-1 then return true; fi;
  field := GF(ell);
  identity := IdentityMat(m,field);
  positions := [1..m-1];
  basis := List(positions,i->identity[i]-identity[m]);
  matrices := List(GeneratorsOfGroup(h),x->List(basis,v->Permuted(v,x){positions}));
  return MTX.IsIrreducible(GModuleByMats(matrices,field));
end;

# A solvable prime-degree top has a normal regular C_m. If m is prime
# to e, inflation-restriction reduces the complement classes modulo K
# to Hom(H/C_m, D/(D intersect K)), where D is the diagonal. The top
# normalizer acts trivially on both cyclic groups in this Hom.
PQSolvableTopSections := function(e,h,cycles,kernels)
  local data, diagonal, topCycle, topLift, divisors, out, k,
        order, count, generators, i, g;
  data := PQPrimeSocleQuotient(h);
  diagonal := Product(cycles);
  topCycle := List(GeneratorsOfGroup(data.socle),x->PQTopLift(e,x));
  topLift := PQTopLift(e,data.lift);
  divisors := DivisorsInt(e);
  out := [];
  for k in kernels do
    order := 1;
    if Gcd(e,data.degree)>1 then order := First(divisors,d->diagonal^d in k); fi;
    count := Gcd(data.degree,order);
    generators := Concatenation(GeneratorsOfGroup(k),topCycle);
    for i in [0..count-1] do
      g := Group(Concatenation(generators,[topLift*diagonal^(i*order/count)]));
      SetSize(g,Size(k)*Size(h));
      Add(out,g);
    od;
  od;
  return out;
end;

# Representatives for subgroups of C_e^m : H, up to conjugacy by
# C_e^m : N_Sym(m)(H). For alternating and symmetric tops the lifts come
# from diagonal characters. Otherwise they are complement classes, taken
# from first cohomology on the primary components of the base.
PQSectionData := function(e,h)
  local m, nh, t, nt, kernels, out, cycles, normalizer, blocks, top, symmetric, standardTop,
        result, selfNormalizing, diagonal, character, data, powers, normalizerTop;
  m := LargestMovedPoint(h);
  if e=1 then return rec(groups:=[h],topMap:=IdentityMapping(h)); fi;
  cycles := PQCoordinateCycles(m,e);
  top := List(GeneratorsOfGroup(h),x->PQTopLift(e,x));
  blocks := List([1..m],i->[(i-1)*e+1..i*e]);
  symmetric := Size(h)=Factorial(m);
  standardTop := m>=5 and e mod (m^2)<>0 and (symmetric or
    (2*Size(h)=Factorial(m) and (m>5 or e mod 3<>0)));
  # A_4 has abelianization C_3, so at m=5 keep the general algorithm
  # for alternating tops when the coefficient ring has a 3-part.
  if standardTop then
    nh := SymmetricGroup(m);
  else
    nh := Normalizer(SymmetricGroup(m),h);
  fi;
  character := fail;
  if standardTop then
    character := rec(degree:=1);
    if symmetric then
      character := rec(degree:=2,exponents:=List(GeneratorsOfGroup(h),x->(1-SignPerm(x))/2));
    fi;
  elif Gcd(e,m)=1 and not IsSolvableGroup(h) then
    # The point stabilizer surjects onto H_ab since the derived group
    # is transitive. If the restriction adds no e-primary characters,
    # Shapiro gives H^1 of the augmentation quotients equal to zero.
    data := PQPrimeSocleQuotient(h);
    if Gcd(e,Product(AbelianInvariants(Stabilizer(h,1)))/data.degree)=1 and
       ForAll(Set(FactorsInt(e)),l->PQAugmentationIrreducible(h,m,l)) and
       (Gcd(e,data.degree)=1 or ForAll(PQQuotientNormalizerUnits(data),x->x=1)) then
      powers := List([0..data.degree-1],i->data.generator^i);
      character := rec(degree:=data.degree,exponents:=List(GeneratorsOfGroup(h),x->
        Position(powers,Image(data.quotientMap,x))-1));
    fi;
  fi;
  if character<>fail then
    normalizerTop := List(GeneratorsOfGroup(nh),x->PQTopLift(e,x));
    normalizer := Group(Concatenation(cycles,normalizerTop));
    result := rec(groups:=PQDiagonalAugmentationSections(e,h,cycles,top,character),
      normalizer:=normalizer,topMap:=ActionHomomorphism(normalizer,blocks,OnSets));
    if Gcd(e,m)=1 then
      diagonal := Product(cycles);
      result.normalizerOfSection := r->
        Group(Concatenation(GeneratorsOfGroup(r),[diagonal],normalizerTop));
    fi;
    return result;
  fi;
  t := Group(top);
  nt := Group(List(GeneratorsOfGroup(nh), x -> PQTopLift(e,x)));
  normalizer := Group(Concatenation(cycles,GeneratorsOfGroup(nt)));

  # The multiplier base centralizes every kernel, so the kernels are
  # chosen up to the top normalizer.
  data := PQMultiplierKernels(e,h,cycles,t,nh);
  kernels := data.kernels;
  if Gcd(e,m)=1 and IsSolvableGroup(h) then
    out := PQSolvableTopSections(e,h,cycles,kernels);
    return rec(groups:=out,normalizer:=normalizer,
               topMap:=ActionHomomorphism(normalizer,blocks,OnSets));
  fi;
  selfNormalizing := Size(nh)=Size(h);
  if selfNormalizing and Product(Set(FactorsInt(e)))=e then
    # The field cohomology implementation is read after this file.
    out := ValueGlobal("PQFieldSectionLifts")(e,h,cycles,kernels);
    result := rec(groups:=out,normalizer:=normalizer,
                  topMap:=ActionHomomorphism(normalizer,blocks,OnSets));
    if Gcd(e,m)=1 then
      # For a self-normalizing top, the remaining normalizer modulo R
      # comes from base elements fixed modulo K. An m-cycle has precisely
      # the diagonal as fixed module, also after taking the quotient.
      diagonal := Product(cycles);
      result.normalizerOfSection := r->Group(Concatenation(GeneratorsOfGroup(r),[diagonal]));
    fi;
    return result;
  fi;
  if selfNormalizing and Gcd(e,m)=1 then
    # The fixed points of an m-cycle on every quotient of the base by an
    # invariant kernel come from the diagonal, as in the squarefree case.
    out := ValueGlobal("PQPrimarySectionLifts")(e,h,cycles,kernels,fail);
    diagonal := Product(cycles);
    return rec(groups:=out,normalizer:=normalizer,
               topMap:=ActionHomomorphism(normalizer,blocks,OnSets),
               normalizerOfSection:=r->Group(Concatenation(GeneratorsOfGroup(r),[diagonal])));
  fi;
  # In general, the stabilizer of the kernel in the top normalizer acts
  # on the cohomology classes.
  out := ValueGlobal("PQPrimarySectionLifts")(e,h,cycles,kernels,
    List([1..Length(kernels)],data.stabilizer));
  return rec(groups:=out,normalizer:=normalizer,
             topMap:=ActionHomomorphism(normalizer,blocks,OnSets));
end;

PQProductActionGroups := function(p, q)
  local hs, ht, out, dataP, dataQ, gp, gq, d, t, u, n1, n2, gens, g,
        cp, homQ, chi, cpGroups, h1, data2, i;

  if not (1<p and p<q and IsPrimeInt(p) and IsPrimeInt(q)) then
    Error("usage: PQProductActionGroups(p,q), with primes p<q");
  fi;
  hs := PQPrimeDegreeGroups(p);
  ht := PQPrimeDegreeGroups(q);
  out := [];
  dataP := List(hs, PQPrimeSocleQuotient);
  dataQ := List(ht, PQPrimeSocleQuotient);

  # Goursat case with nontrivial kernels containing both socles.
  for gp in dataP do
    for gq in dataQ do
      for t in DivisorsInt(Gcd(gp.degree, gq.degree)) do
        n1 := Concatenation(GeneratorsOfGroup(gp.socle),[gp.lift^t]);
        n2 := Concatenation(GeneratorsOfGroup(gq.socle),[gq.lift^t]);
        gens := Concatenation(List(n1,a->PQProductActionElement(a,(),p,q)),
                              List(n2,b->PQProductActionElement((),b,p,q)));
        for u in PQGoursatIdentifications(gp,gq,t) do
          g := Group(Concatenation(gens,[PQProductActionElement(gp.lift,gq.lift^u,p,q)]));
          SetSize(g,Size(gp.group)*Size(gq.group)/t);
          Add(out,g);
        od;
      od;
    od;
  od;

  # In the graph case the normalizer of C_p realizes every automorphism.
  cpGroups := Filtered(hs, h -> Size(h) = p and Size(Socle(h)) = p);
  for h1 in cpGroups do
    cp := First(GeneratorsOfGroup(h1), x -> Order(x) = p);
    for i in [1..Length(dataQ)] do
      data2 := dataQ[i];
      d := data2.degree;
      if d mod p <> 0 then
        continue;
      fi;
      homQ := GroupHomomorphismByImages(data2.quotient,h1,[data2.generator],[cp]);
      if homQ = fail then
        Error("failed to construct the cyclic quotient map in graph family");
      fi;
      chi := data2.quotientMap * homQ;
      gens := List(GeneratorsOfGroup(ht[i]), x ->
        PQProductActionElement(Image(chi, x), x, p, q));
      g := Group(gens);
      SetSize(g,Size(ht[i]));
      Add(out,g);
    od;
  od;

  return out;
end;
