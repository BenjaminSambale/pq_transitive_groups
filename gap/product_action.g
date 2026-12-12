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

# Enumerate the kernels invariant under a prime-degree group H in C_e^m.
# Its permutation action preserves the primary components of the base.
PQMultiplierKernels := function(e,h,cycles,top)
  local m, kernels, part, p, a, primaryCycles, field, mats, module,
        cycle, liftedCycle, ring, identity, shift, x, polynomial, factor,
        cofactor, projector, coefficients, matrix, precision, square,
        first, orbit, choices, primaryKernels, invariant, modulus,
        idempotents, count, valuation, bounds, g, i, j, tuples, orbits;
  m := Length(cycles);
  invariant := k -> ForAll(GeneratorsOfGroup(top),x ->
    ForAll(GeneratorsOfGroup(k),y -> y^x in k));
  kernels := [Group(One(cycles[1]))];
  for part in Collected(FactorsInt(e)) do
    p := part[1];
    a := part[2];
    primaryCycles := List(cycles,c->c^QuoInt(e,p^a));
    field := GF(p);
    if a = 1 then
      mats := List(GeneratorsOfGroup(h),g ->
        Permuted(IdentityMat(m,field),g^-1));
      module := GModuleByMats(mats,field);
      primaryKernels := List(MTX.BasesSubmodules(module),
        basis -> PQVectorGroup(basis,primaryCycles));
    elif p = m then
      # The cycle action is no longer semisimple modulo p. Enumerate only
      # this primary component, which is C_9^3 in degree 57.
      primaryKernels := Filtered(List(
        ConjugacyClassesSubgroups(Group(primaryCycles)),Representative),
        invariant);
    else
      # An m-cycle makes the base the regular module of C_m. Each
      # irreducible factor of x^m-1 over GF(p) defines a direct summand
      # R_i over Z/(p^a), whose only C_m-invariant subgroups are the
      # p^(e_i) R_i. The sum of the p^(e_i) R_i is invariant under g if
      # and only if e_j <= e_i+w_ij, where w_ij is the p-adic valuation
      # of the block R_i -> R_j of g, and a if this block is zero.
      cycle := First(GeneratorsOfGroup(SylowSubgroup(h,m)),g -> not IsOne(g));
      liftedCycle := PQTopLift(e,cycle);
      modulus := p^a;
      identity := IdentityMat(m);
      shift := Permuted(identity,cycle^-1);
      x := Indeterminate(field);
      polynomial := x^m-One(field);
      idempotents := [];
      for factor in Factors(polynomial) do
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
      bounds := List([1..count],i->ListWithIdenticalEntries(count,a));
      for g in GeneratorsOfGroup(h) do
        if g in Group(cycle) then continue; fi;
        matrix := Permuted(identity,g^-1);
        for i in [1..count] do
          square := idempotents[i]*matrix mod modulus;
          for j in [1..count] do
            bounds[i][j] := Minimum(bounds[i][j],
              valuation(square*idempotents[j] mod modulus));
          od;
        od;
      od;
      tuples := [[]];
      for j in [1..count] do
        tuples := Concatenation(List(tuples,t -> List(Filtered([0..a],y ->
          ForAll([1..j-1],i -> y<=t[i]+bounds[i][j] and t[i]<=y+bounds[j][i])),
          y -> Concatenation(t,[y]))));
      od;
      orbits := List(idempotents,idem -> Orbit(Group(liftedCycle),
        Product([1..m],i -> primaryCycles[i]^idem[1][i]),OnPoints));
      primaryKernels := List(tuples,t -> Group(Concatenation([One(cycles[1])],
        Concatenation(List([1..count],i -> List(orbits[i],y -> y^(p^t[i]))))))) ;
    fi;
    if Length(kernels) = 1 and IsTrivial(kernels[1]) then
      kernels := primaryKernels;
    else
      kernels := Concatenation(List(primaryKernels,k ->
        List(kernels,l -> ClosureGroup(l,k))));
    fi;
  od;
  return kernels;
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
# C_e^m : N_Sym(m)(H). The complement calculation avoids a presentation
# enumeration of H and is especially useful when H is alternating or
# symmetric.
PQSectionData := function(e,h)
  local m, nh, b, t, nt, w, kernels, orbits, out, k, nk, ep,
        a, u, cs, c, reps, cycles, normalizer, blocks, top, symmetric, standardTop,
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
  b := Group(cycles);
  t := Group(top);
  nt := Group(List(GeneratorsOfGroup(nh), x -> PQTopLift(e,x)));
  w := Group(Concatenation(cycles,GeneratorsOfGroup(t)));
  normalizer := Group(Concatenation(cycles,GeneratorsOfGroup(nt)));

  # The multiplier base centralizes every kernel. After its top orbit
  # has been chosen, conjugacy of lifts is tested in the quotient by it.
  kernels := PQMultiplierKernels(e,h,cycles,t);
  orbits := OrbitsDomain(nt,kernels,OnPoints);
  if Gcd(e,m)=1 and IsSolvableGroup(h) then
    out := PQSolvableTopSections(e,h,cycles,List(orbits,o->o[1]));
    return rec(groups:=out,normalizer:=normalizer,
               topMap:=ActionHomomorphism(normalizer,blocks,OnSets));
  fi;
  selfNormalizing := Size(nh)=Size(h);
  if selfNormalizing and Product(Set(FactorsInt(e)))=e then
    # The field cohomology implementation is read after this file.
    out := ValueGlobal("PQFieldSectionLifts")(e,h,cycles,List(orbits,o->o[1]));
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
    out := ValueGlobal("PQPrimarySectionLifts")(e,h,cycles,List(orbits,o->o[1]));
    diagonal := Product(cycles);
    return rec(groups:=out,normalizer:=normalizer,
               topMap:=ActionHomomorphism(normalizer,blocks,OnSets),
               normalizerOfSection:=r->Group(Concatenation(GeneratorsOfGroup(r),[diagonal])));
  fi;
  out := [];
  for k in List(orbits,o->o[1]) do
    if Gcd(Size(h),Index(b,k))=1 then
      Add(out,ClosureGroup(k,t));
      continue;
    fi;
    nk := ClosureGroup(b,Stabilizer(nt,k,OnPoints));
    ep := NaturalHomomorphismByNormalSubgroup(nk,k);
    a := Image(ep,b);
    u := Image(ep,w);
    cs := ComplementClassesRepresentatives(u,a);
    reps := [];
    for c in cs do
      if not ForAny(reps,r->IsConjugate(Image(ep),r,c)) then Add(reps,c); fi;
    od;
    Append(out,List(reps,c->PreImage(ep,c)));
  od;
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
