# Product-action family for transitive groups of degree p*q, p<q prime.
# In prime degree, the primitive catalogue is the complete input list.

PQSectionProgress := function(label,start)
  if IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose") then
    Print(label," (",Runtime()-start," ms)\n");
  fi;
end;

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

# Theorem 11(X): the normalizers act trivially on each socle quotient.
PQGoursatIdentifications := function(left,right,t)
  return Filtered([1..t],u->Gcd(u,t)=1);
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
# Enumerate the C_p-invariant lattices between p^a Z^p and Z^p
# by their maximal invariant sublattices.  Every simple module of C_p
# over F_p is trivial, so each maximal proper invariant subgroup has
# index p and contains pK+(c-1)K.
PQCyclicPrimaryInvariantKernels := function(p,a,h,primaryCycles,top)
  local m, modulus, cycle, identity, modulusRows, field, ideals, queue,
        position, basis, inverse, action, relations, ann, d, j, suffix,
        v, pivot, mat, i, canonical, groups, k, g, valid, started;
  started:=Runtime();
  m:=Length(primaryCycles);
  if m<>p then Error("nonsemisimple cyclic primary degree");fi;
  modulus:=p^a;
  cycle:=First(GeneratorsOfGroup(SylowSubgroup(h,m)),g->not IsOne(g));
  identity:=IdentityMat(m);
  modulusRows:=modulus*identity;
  field:=GF(p);
  ideals:=[identity];queue:=[identity];position:=1;
  while position<=Length(queue) do
    basis:=queue[position];position:=position+1;
    if basis=modulusRows then continue;fi;
    inverse:=basis^-1;
    # Coordinates in the lattice basis. The relations from the bottom
    # lattice and from c-1 describe K/(pK+(c-1)K) over F_p.
    action:=List(basis,r->Permuted(r,cycle))*inverse;
    relations:=Concatenation(modulusRows*inverse,action-identity)*One(field);
    ann:=NullspaceMat(TransposedMat(relations));
    d:=Length(ann);
    # One vector for every projective line of the dual, normalized in
    # this annihilator basis. Its kernel has index p in K.
    for j in [1..d] do
      for suffix in Cartesian(List([j+1..d],i->AsList(field))) do
        v:=ann[j];
        for i in [j+1..d] do v:=v+suffix[i-j]*ann[i];od;
        pivot:=PositionProperty(v,z->not IsZero(z));
        v:=v/v[pivot];
        mat:=IdentityMat(m);
        for i in [1..m] do
          if i<>pivot then mat[i][pivot]:=-Int(v[i]);fi;
        od;
        mat[pivot][pivot]:=p;
        canonical:=HermiteNormalFormIntegerMat(mat*basis);
        if not canonical in ideals then
          AddSet(ideals,canonical);Add(queue,canonical);
        fi;
      od;
    od;
  od;
  groups:=[];
  # A cyclic invariant subgroup is a kernel exactly when it is also
  # invariant under the full top. Test the lattice before making a group.
  for basis in ideals do
    inverse:=basis^-1;
    valid:=ForAll(GeneratorsOfGroup(h),g->
      ForAll(List(basis,r->Permuted(r,g))*inverse,r->ForAll(r,IsInt)));
    if not valid then continue;fi;
    k:=Group(List(basis,row->Product([1..m],i->primaryCycles[i]^row[i])),());
    SetSize(k,modulus^m/AbsInt(DeterminantMat(basis)));
    Add(groups,k);
  od;
  if IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose") then
    Print("PQTRACE cyclic-primary-ideals p ",p," a ",a," m ",m,
      " cyclic ",Length(ideals)," invariant ",Length(groups)," ms ",Runtime()-started,"\n");
  fi;
  return groups;
end;

PQMultiplierKernels := function(e,h,cycles,top)
  local m, kernels, part, p, a, primaryCycles, field, mats, module,
        cycle, liftedCycle, ring, identity, shift, x, polynomial, factor,
        cofactor, projector, coefficients, matrix, precision, square,
        first, orbit, choices, primaryKernels, invariant;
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
      # Traverse maximal cyclic-invariant sublattices, without first
      # enumerating every element or subgroup of the primary base.
      primaryKernels := PQCyclicPrimaryInvariantKernels(p,a,h,primaryCycles,top);
    else
      # An m-cycle makes the base the regular module of C_m. Each
      # irreducible factor of x^m-1 over GF(p) defines a direct summand
      # over Z/(p^a), whose only C_m-invariant subgroups are its p^i multiples.
      cycle := First(GeneratorsOfGroup(SylowSubgroup(h,m)),g -> not IsOne(g));
      liftedCycle := PQTopLift(e,cycle);
      ring := ZmodnZ(p^a);
      identity := IdentityMat(m,ring);
      shift := Permuted(identity,cycle^-1);
      x := Indeterminate(field);
      polynomial := x^m-One(field);
      primaryKernels := [Group(One(cycles[1]))];
      for factor in Factors(polynomial) do
        cofactor := Quotient(polynomial,factor);
        projector := EuclideanRemainder(
          cofactor*GcdRepresentation(cofactor,factor)[1],polynomial);
        coefficients := CoefficientsOfUnivariatePolynomial(projector);
        matrix := Sum([1..Length(coefficients)],
          i -> Int(coefficients[i])*shift^(i-1));
        # If E^2-E is divisible by p^k, replacing E by 3E^2-2E^3
        # makes the error divisible by p^(2k) and preserves its reduction.
        precision := 1;
        while precision < a do
          square := matrix*matrix;
          matrix := 3*square-2*square*matrix;
          precision := 2*precision;
        od;
        first := Product([1..m],i -> primaryCycles[i]^Int(matrix[1][i]));
        orbit := Orbit(Group(liftedCycle),first,OnPoints);
        choices := List([0..a],i -> Group(List(orbit,g -> g^(p^i))));
        primaryKernels := Concatenation(List(choices,k ->
          List(primaryKernels,l -> ClosureGroup(l,k))));
      od;
      primaryKernels := Filtered(primaryKernels,invariant);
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
PQSolvableTopSections := function(e,h,cycles,kernelOrders,diagonalExponents,orbitSeeds)
  local data, diagonal, topCycle, topLift, out, k,
        order, count, generators, i, g, started, phase, quotientMs, groupMs,
        trace, j;
  started:=Runtime();
  quotientMs:=0; groupMs:=0;
  trace:=IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose");
  data := PQPrimeSocleQuotient(h);
  diagonal := Product(cycles);
  topCycle := List(GeneratorsOfGroup(data.socle),x->PQTopLift(e,x));
  topLift := PQTopLift(e,data.lift);
  out := [];
  for j in [1..Length(kernelOrders)] do
    phase:=Runtime();
    order := 1;
    if Gcd(e,data.degree)>1 then order := diagonalExponents[j]; fi;
    count := Gcd(data.degree,order);
    # The top cycle conjugates each seed through its full factor. Thus
    # these generators give the same section without a basis for every K.
    generators := Concatenation(orbitSeeds[j],topCycle);
    quotientMs:=quotientMs+Runtime()-phase;
    for i in [0..count-1] do
      phase:=Runtime();
      g := Group(Concatenation(generators,[topLift*diagonal^(i*order/count)]));
      SetSize(g,kernelOrders[j]*Size(h));
      Add(out,g);
      groupMs:=groupMs+Runtime()-phase;
    od;
  od;
  if trace then
    Print("PQTRACE solvable-lifts e ",e," m ",Length(cycles),
          " kernels ",Length(kernelOrders)," groups ",Length(out),
          " quotients ",quotientMs," groups-ms ",groupMs," total ",
          Runtime()-started," ms\n");
  fi;
  return out;
end;

# Representatives for subgroups of C_e^m : H, up to conjugacy by
# C_e^m : N_Sym(m)(H). The complement calculation avoids a presentation
# enumeration of H and is especially useful when H is alternating or
# symmetric.
PQSectionData := function(e,h)
  local m, nh, t, nt, kernels, orbits, out, cycles, normalizer, blocks,
        top, symmetric, standardTop,
        started, result, selfNormalizing, diagonal, character, data, powers, normalizerTop,
        kernelData,
        normalizerStart;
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
    normalizerStart:=Runtime();
    nh := Normalizer(SymmetricGroup(m),h);
    PQSectionProgress(Concatenation("section normalizer m ",String(m)),normalizerStart);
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
    # Theorem 11(X)'s argument also applies here: the socle S of H is
    # characteristic, and N_Sym(m)(S)/S is cyclic by Lemma 1(b).
    # Hence N_Sym(m)(H) acts trivially on H/S and its characters.
    data := PQPrimeSocleQuotient(h);
    if Gcd(e,Product(AbelianInvariants(Stabilizer(h,1)))/data.degree)=1 and
       ForAll(Set(FactorsInt(e)),l->PQAugmentationIrreducible(h,m,l)) then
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

  # The multiplier base centralizes every kernel. After its top orbit
  # has been chosen, conjugacy of lifts is tested in the quotient by it.
  if Gcd(e,m)=1 and IsSolvableGroup(h) then
    started := Runtime();
    kernelData := ValueGlobal("PQSolvableKernelTupleData")(e,h,cycles,nh,false);
    PQSectionProgress(Concatenation("section kernels solvable e ",String(e),
        " m ",String(m)),started);
    started:=Runtime();
    out := PQSolvableTopSections(e,h,cycles,kernelData.kernelOrders,
      kernelData.diagonalExponents,kernelData.orbitSeeds);
    PQSectionProgress(Concatenation("section lifts solvable e ",String(e),
        " m ",String(m)),started);
    return rec(groups:=out,normalizer:=normalizer,
      topMap:=ActionHomomorphism(normalizer,blocks,OnSets));
  fi;
  started:=Runtime();
  if Gcd(e,m)=1 then
    kernels:=ValueGlobal("PQPrimeKernelTuples")(e,h,cycles,nh);
    orbits:=List(kernels,k->[k]);
  else
    kernels:=PQMultiplierKernels(e,h,cycles,t);
    orbits:=OrbitsDomain(nt,kernels,OnPoints);
  fi;
  PQSectionProgress(Concatenation("section kernels e ",String(e)," m ",String(m)),started);
  selfNormalizing := Size(nh)=Size(h);
  if selfNormalizing and Product(Set(FactorsInt(e)))=e then
    # The field cohomology implementation is read after this file.
    started:=Runtime();
    out := ValueGlobal("PQFieldSectionLifts")(e,h,cycles,List(orbits,o->o[1]));
    PQSectionProgress(Concatenation("section lifts field e ",String(e),
        " m ",String(m)),started);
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
  started:=Runtime();
  out := ValueGlobal("PQPrimarySectionLifts")(e,h,cycles,List(orbits,o->o[1]),nh);
  PQSectionProgress(Concatenation("section lifts primary e ",String(e),
      " m ",String(m)),started);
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
