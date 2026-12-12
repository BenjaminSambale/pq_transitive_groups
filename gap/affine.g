# Affine-local-socle family. The construction is carried out in
# AGL(1,s) wr H, with exact complement classes for each translation module.

PQBlockCycle := function(s,m,i)
  return PermList(List([1..s*m], function(x)
    if QuoInt(x-1,s)+1 <> i then return x; fi;
    return s*(i-1)+(((x-1) mod s+1) mod s)+1;
  end));
end;

PQMultiplier := function(s)
  local g;
  if s = 2 then return (); fi;
  g := First([2..s-1],x->OrderMod(x,s)=s-1);
  return PermList(List([0..s-1],x->((x*g) mod s)+1));
end;

PQMonomialLift := function(r,topMap,s,m,e,alpha)
  local h, images, i, j, shift, a, dest;
  h := Image(topMap,r);
  images := [];
  for i in [1..m] do
    j := i^h;
    shift := (((e*(i-1)+1)^r-1) mod e);
    for a in [1..s] do
      dest := (a^(alpha^shift));
      Add(images,s*(j-1)+dest);
    od;
  od;
  return PermList(images);
end;

PQMonomialMatrix := function(r,topMap,e,m,s)
  local h, mat, i, j, shift, root;
  h := Image(topMap,r);
  mat := NullMat(m,m,GF(s));
  if s = 2 then root := 1;
  else root := First([2..s-1],x->OrderMod(x,s)=s-1); fi;
  for i in [1..m] do
    j := i^h;
    shift := (((e*(i-1)+1)^r-1) mod e);
    mat[i][j] := ((root^shift) mod s)*One(GF(s));
  od;
  return mat;
end;

PQTrivialQuotientAction := function(basis,mats,s)
  local m, rank, mat, i, v, diff;
  m := Length(mats[1]);
  rank := Length(basis);
  if rank <> m-1 then return false; fi;
  for mat in mats do
    for i in [1..m] do
      v := List([1..m],j->Zero(GF(s)));
      v[i] := One(GF(s));
      diff := v*mat-v;
      if RankMat(Concatenation(basis,[diff])) <> rank then
        return false;
      fi;
    od;
  od;
  return true;
end;

PQQuotientCoordinates := function(rows,width)
  local echelon, pivots, free, project;
  if IsEmpty(rows) then return rec(project := ShallowCopy, free := [1..width]); fi;
  echelon := SemiEchelonMat(rows);
  pivots := List([1..Length(echelon.vectors)],i->Position(echelon.heads,i));
  free := Difference([1..width],pivots);
  project := function(vector)
    local v, i;
    v := ShallowCopy(vector);
    for i in [1..Length(pivots)] do
      v := v-v[pivots[i]]*echelon.vectors[i];
    od;
    return v{free};
  end;
  return rec(project := project, free := free);
end;

PQTopPresentation := function(h)
  local ep, fp;
  ep := IsomorphismFpGroup(h);
  fp := Image(ep);
  return rec(map := ep, generators := List(GeneratorsOfGroup(fp),g->PreImagesRepresentative(ep,g)),
             relators := List(RelatorsOfFpGroup(fp),LetterRepAssocWord));
end;

# Assign a row vector to each generator, on the right of its split lift.
# In a relator, each vector is acted on by the suffix to its right. A
# negative letter contributes the negative vector acted on by the inverse
# of that generator as well. This gives linear equations for all cocycles.
PQAffineWordMatrix := function(word,actions,inverse,identity,zero)
  local coefficients, suffix, letter, i;
  suffix := identity;
  coefficients := ListWithIdenticalEntries(Length(actions),zero);
  for letter in Reversed(word) do
    i := AbsInt(letter);
    if letter>0 then
      coefficients[i] := coefficients[i]+suffix;
      suffix := actions[i]*suffix;
    else
      suffix := inverse[i]*suffix;
      coefficients[i] := coefficients[i]-suffix;
    fi;
  od;
  return Concatenation(coefficients);
end;

PQAffineCohomology := function(relators,actions,field)
  local d, k, identity, zero, inverse, equations, word, cocycles, coboundaries;
  d := Length(actions[1]);
  k := Length(actions);
  identity := IdentityMat(d,field);
  zero := NullMat(d,d,field);
  inverse := List(actions,a->a^-1);
  equations := [ListWithIdenticalEntries(k*d,Zero(field))];
  for word in relators do
    Append(equations,TransposedMat(PQAffineWordMatrix(word,actions,inverse,identity,zero)));
  od;
  cocycles := NullspaceMat(TransposedMat(equations));
  coboundaries := BaseMat(List([1..d],i ->
    Concatenation(List(actions,a->identity[i]-a[i]))));
  return rec(basis:=BaseSteinitzVectors(cocycles,coboundaries).factorspace,
             coboundaries:=coboundaries);
end;

# In a squarefree multiplier base the quotient by K is the product of
# its residue-field modules. Compute H^1 on each factor. When the top
# is self-normalizing, all these classes survive the normalizer action:
# elements over the top act by inner automorphisms, and the base adds
# only coboundaries.
PQFieldSectionLifts := function(e,h,cycles,kernels)
  local m, presentation, top, components, ell, field, units, mat, section,
        k, choices, gens, rows, coords, actions, cohom, zero, vectors,
        lifts, i, v, r, groups;
  m := Length(cycles);
  presentation := PQTopPresentation(h);
  top := List(presentation.generators,x->PQTopLift(e,x));
  components := [];
  for ell in Set(FactorsInt(e)) do
    field := GF(ell);
    units := (e/ell)*PowerModInt(e/ell,-1,ell);
    mat := IdentityMat(m,field);
    Add(components,rec(field:=field,prime:=ell,
      cycles:=List(cycles,x->x^units),
      actions:=List(presentation.generators,x->Permuted(mat,x^-1))));
  od;
  groups := [];
  for k in kernels do
    choices := [];
    gens := GeneratorsOfGroup(k);
    for section in components do
      field := section.field;
      if Size(h) mod section.prime<>0 then
        Add(choices,[ListWithIdenticalEntries(Length(top),())]);
        continue;
      fi;
      rows := List(gens,x->List([0..m-1],j->(((j*e+1)^x-1) mod e)*One(field)));
      coords := PQQuotientCoordinates(rows,m);
      if IsEmpty(coords.free) then
        Add(choices,[ListWithIdenticalEntries(Length(top),())]);
        continue;
      fi;
      actions := List(section.actions,a->List(a{coords.free},coords.project));
      cohom := PQAffineCohomology(presentation.relators,actions,field);
      zero := ListWithIdenticalEntries(Length(top)*Length(coords.free),Zero(field));
      vectors := [zero];
      if not IsEmpty(cohom.basis) then vectors := VectorSpace(field,cohom.basis,zero); fi;
      lifts := [];
      for v in vectors do
        Add(lifts,List([1..Length(top)],i->Product([1..Length(coords.free)],j->
          section.cycles[coords.free[j]]^Int(v[(i-1)*Length(coords.free)+j]))));
      od;
      Add(choices,lifts);
    od;
    for lifts in Cartesian(choices) do
      r := Group(Concatenation(gens,List([1..Length(top)],i->top[i]*Product(lifts,a->a[i]))));
      SetSize(r,Size(k)*Size(h));
      Add(groups,r);
    od;
  od;
  return groups;
end;

PQTranslationOrbitBases := function(bases,section)
  local dimensions, representatives, d, sameDimension, actors;
  dimensions := List(bases,Length);
  representatives := [];
  actors := fail;
  for d in Set(dimensions) do
    sameDimension := bases{Positions(dimensions,d)};
    if Length(sameDimension)>1 then
      sameDimension := Set(sameDimension,TriangulizedMat);
      if actors=fail then
        actors := Group(List(GeneratorsOfGroup(section.normalizer()),section.matrix));
      fi;
      sameDimension := List(OrbitsDomain(actors,sameDimension,OnSubspacesByCanonicalBasis),o->o[1]);
    fi;
    Append(representatives,sameDimension);
  od;
  return representatives;
end;

# The action on a cocycle is z^a(g) = z(g^(a^-1))^a. Evaluate the
# conjugated generators in the fixed presentation and reduce modulo B^1.
PQAffineCohomologyOrbits := function(cohom,actions,coords,basis,section,model,field)
  local d, identity, zero, inverse, reduce, reducedBasis, canonical,
        stabilizer, matrix, a, words, change, evaluations, actors, space;
  d := Length(coords.free);
  identity := IdentityMat(d,field);
  zero := NullMat(d,d,field);
  inverse := List(actions,x->x^-1);
  reduce := PQQuotientCoordinates(cohom.coboundaries,Length(cohom.basis[1])).project;
  reducedBasis := List(cohom.basis,reduce);
  canonical := TriangulizedMat(basis);
  stabilizer := Stabilizer(section.normalizer(),canonical,
    function(b,x) return OnSubspacesByCanonicalBasis(b,section.matrix(x)); end);
  actors := [];
  for a in GeneratorsOfGroup(stabilizer) do
    words := List(model.sectionGenerators,g->LetterRepAssocWord(UnderlyingElement(
      Image(model.presentation.map,Image(section.topMap,g^(a^-1))))));
    matrix := section.matrix(a);
    change := List(matrix{coords.free},coords.project);
    evaluations := List(words,w->PQAffineWordMatrix(w,actions,inverse,identity,zero)*change);
    Add(actors,List(cohom.basis,z->SolutionMat(reducedBasis,
      reduce(Concatenation(List(evaluations,e->z*e))))));
  od;
  space := AsList(field^Length(cohom.basis));
  return List(OrbitsDomain(Group(actors),space,OnRight),o->o[1]*cohom.basis);
end;

PQAffineLifts := function(t,basis,cycles,section,model,field)
  local coords, free, action, cohom, width, zero, groups, vectors, v, generators;
  coords := PQQuotientCoordinates(basis,Length(cycles));
  free := coords.free;
  width := Length(free);
  action := List(model.matrices,a->List(a{free},coords.project));
  cohom := PQAffineCohomology(model.presentation.relators,action,field);
  zero := ListWithIdenticalEntries(Length(model.lifts)*width,Zero(field));
  if IsEmpty(cohom.basis) then
    vectors := [zero];
  else
    vectors := PQAffineCohomologyOrbits(cohom,action,coords,basis,section,model,field);
  fi;
  groups := [];
  for v in vectors do
    if Length(basis)=1 and v=zero then continue; fi;
    generators := List([1..Length(model.lifts)],i -> model.lifts[i]*
      Product([1..width],j->cycles[free[j]]^Int(v[(i-1)*width+j])));
    Add(groups,Group(Concatenation(GeneratorsOfGroup(t),generators)));
  od;
  return groups;
end;

PQAffineBlockGroups := function(s,m,h,sections)
  local e, topMap, alpha, cycles, out, r, field, normalizer, section,
        mons, module, mats, basisList, basis, t, g, splitOnly, presentation,
        sectionMap, rGenerators, model, lifts, abelianOrder;
  e := s-1;
  topMap := sections.topMap;
  alpha := PQMultiplier(s);
  cycles := List([1..m],i->PQBlockCycle(s,m,i));
  field := GF(s);
  out := [];
  presentation := fail;
  abelianOrder := fail;
  section := rec(topMap:=topMap,matrix:=x->PQMonomialMatrix(x,topMap,e,m,s));
  section.normalizer := function()
    if normalizer=fail then
      if IsBound(sections.normalizerOfSection) then
        normalizer := sections.normalizerOfSection(r);
      else
        normalizer := Normalizer(sections.normalizer,r);
      fi;
    fi;
    return normalizer;
  end;
  for r in sections.groups do
    model := fail;
    normalizer := fail;
    mons := List(GeneratorsOfGroup(r),x->PQMonomialLift(x,topMap,s,m,e,alpha));
    # If the multiplier kernel D is nontrivial, each coordinate has a
    # nontrivial D-character because the top is transitive. Averaging over
    # D kills the fixed space even modulo T, so H^1(R,V/T) is zero.
    splitOnly := Size(r)>Size(h) or Gcd(Size(r),s)=1;
    mats := List(GeneratorsOfGroup(r),section.matrix);
    module := GModuleByMats(mats,field);
    # A line T gives a transversal system exactly when the lift splits
    # modulo T up to conjugation by translations. A larger T cannot act
    # faithfully on the points of a transversal system via each block.
    basisList := Filtered(MTX.BasesSubmodules(module),b->Length(b)>0 and
      (not splitOnly or Length(b)>1));
    for basis in PQTranslationOrbitBases(basisList,section) do
      t := PQVectorGroup(basis,cycles);
      if splitOnly or Length(basis)=m then
        lifts := [Group(Concatenation(GeneratorsOfGroup(t),mons))];
      else
        # Here R maps isomorphically to H. On a trivial one-dimensional
        # quotient the cohomology is Hom(H_ab,C_s).
        if abelianOrder=fail then abelianOrder := Product(AbelianInvariants(h)); fi;
        if Gcd(abelianOrder,s)=1 and PQTrivialQuotientAction(basis,mats,s) then
          g := Group(Concatenation(GeneratorsOfGroup(t),mons));
          SetSize(g,s^Length(basis)*Size(r));
          Add(out,g);
          continue;
        fi;
        if presentation=fail then presentation := PQTopPresentation(h); fi;
        if model=fail then
          sectionMap := RestrictedMapping(topMap,r);
          rGenerators := List(presentation.generators,g->PreImagesRepresentative(sectionMap,g));
          model := rec(presentation:=presentation,sectionGenerators:=rGenerators,
            lifts:=List(rGenerators,g->PQMonomialLift(g,topMap,s,m,e,alpha)),
            matrices:=List(rGenerators,section.matrix));
        fi;
        lifts := PQAffineLifts(t,basis,cycles,section,model,field);
      fi;
      for g in lifts do
        SetSize(g,s^Length(basis)*Size(r));
        Add(out,g);
      od;
    od;
  od;
  return out;
end;
# Row echelon form over Z/p^a in the first width columns, in the sense of
# Howell: whenever a pivot p^v is chosen, the row times p^(a-v) is put back
# into the pool. Then every element of the span that vanishes before a
# column is a combination of the pivot rows from that column on, and the
# rows left over span the elements that vanish in all width columns.
PQHowellForm := function(rows,p,a,width)
  local n, pool, pivots, col, best, bestValuation, i, x, v, r, extra;
  n := p^a;
  pool := Filtered(List(rows,r->r mod n),r->not IsZero(r));
  pivots := [];
  for col in [1..width] do
    best := 0;
    bestValuation := a;
    for i in [1..Length(pool)] do
      x := pool[i][col];
      if x<>0 then
        v := PValuation(x,p);
        if v<bestValuation then
          best := i;
          bestValuation := v;
          if v=0 then break; fi;
        fi;
      fi;
    od;
    if best=0 then continue; fi;
    r := pool[best];
    Remove(pool,best);
    r := r*((p^bestValuation/r[col]) mod n) mod n;
    for i in [1..Length(pool)] do
      x := pool[i][col];
      if x<>0 then pool[i] := (pool[i]-(x/p^bestValuation)*r) mod n; fi;
    od;
    Add(pivots,rec(column:=col,valuation:=bestValuation,row:=r));
    extra := p^(a-bestValuation)*r mod n;
    if not IsZero(extra) then Add(pool,extra); fi;
    pool := Filtered(pool,r->not IsZero(r));
  od;
  return rec(pivots:=pivots,rest:=pool);
end;

# The unique representative of x modulo the span of a Howell form with
# every pivot entry reduced below p^v.
PQHowellReduce := function(x,form,p,a)
  local n, pivot, y, q;
  n := p^a;
  x := x mod n;
  for pivot in form.pivots do
    y := x[pivot.column];
    if y>=p^pivot.valuation then
      q := QuoInt(y,p^pivot.valuation);
      x := (x-q*pivot.row) mod n;
    fi;
  od;
  return x;
end;

# A presentation on a small generating set. The size of the cocycle
# equations grows with the square of the number of generators, and only
# linearly with the number and length of the relators.
PQSmallPresentation := function(h)
  local generators, iso;
  generators := SmallGeneratingSet(h);
  iso := IsomorphismFpGroupByGenerators(h,generators);
  return rec(generators:=generators,map:=iso,
             relators:=List(RelatorsOfFpGroup(Image(iso)),LetterRepAssocWord));
end;

# Complement classes over an arbitrary multiplier modulus e. On the
# l-primary component, with n = l^a, the Smith form of K + nZ^m gives an
# integer matrix Q such that x lies in K + nZ^m exactly when x*Q = 0 mod n.
# The cocycles are the solutions mod n of the relator equations composed
# with Q. The classes are taken modulo the coboundaries and K in every
# generator slot, by closing the cocycle generators under addition in
# reduced form. The base acts by coboundaries. An element n of the
# stabilizer of K in the top normalizer maps the cocycle z to the cocycle
# whose value at g is z(n g n^-1) permuted by n. The orbits are taken on
# tuples of classes, one for each prime. Pass fail for the stabilizers
# when the top is self-normalizing, so that all classes survive.
PQPrimarySectionLifts := function(e,h,cycles,kernels,stabilizers)
  local m, presentation, top, slots, N, identity, zero, actions, inverse,
        words, components, part, n, units, groups, index, k, choices, gens,
        section, rows, smith, Q, products, equations, cocycles, subgroup,
        form, classes, seen, i, x, y, g, lifts, r, vector, ell, a, identityN,
        actors, perms, matrices, permutation, domain, combined, reps, word;
  m := Length(cycles);
  presentation := PQSmallPresentation(h);
  top := List(presentation.generators,x->PQTopLift(e,x));
  slots := Length(top);
  N := slots*m;
  identity := IdentityMat(m);
  zero := NullMat(m,m);
  actions := List(presentation.generators,x->Permuted(identity,x^-1));
  inverse := List(actions,TransposedMat);
  word := x->PQAffineWordMatrix(LetterRepAssocWord(UnderlyingElement(
    Image(presentation.map,x))),actions,inverse,identity,zero);
  words := List(presentation.relators,w->PQAffineWordMatrix(w,actions,inverse,identity,zero));
  identityN := IdentityMat(N);
  components := [];
  for part in Collected(FactorsInt(e)) do
    n := part[1]^part[2];
    units := (e/n)*PowerModInt(e/n,-1,n);
    Add(components,rec(prime:=part[1],exponent:=part[2],modulus:=n,
                       cycles:=List(cycles,x->x^units)));
  od;
  groups := [];
  for index in [1..Length(kernels)] do
    k := kernels[index];
    if stabilizers=fail then
      actors := [];
    else
      actors := GeneratorsOfGroup(stabilizers[index]);
    fi;
    # For each actor, the matrices sending z to the image cocycle.
    matrices := List(actors,x->List(presentation.generators,g->
      word(x*g*x^-1)*Permuted(identity,x^-1)));
    choices := [];
    perms := [];
    gens := GeneratorsOfGroup(k);
    for section in components do
      n := section.modulus;
      ell := section.prime;
      a := section.exponent;
      rows := List(gens,x->List([0..m-1],j->(((j*e+1)^x-1) mod e) mod n));
      smith := SmithNormalFormIntegerMatTransforms(Concatenation(rows,n*identity));
      Q := smith.coltrans*DiagonalMat(List([1..m],j->n/smith.normal[j][j]));
      if Size(h) mod ell<>0 or IsZero(Q mod n) then
        Add(choices,[ListWithIdenticalEntries(slots,())]);
        Add(perms,List(actors,x->()));
        continue;
      fi;
      products := List(words,w->w*Q mod n);
      equations := List([1..N],i->Concatenation(Concatenation(List(products,w->w[i])),
        identityN[i]));
      form := PQHowellForm(equations,ell,a,Length(equations[1])-N);
      cocycles := List(form.rest,x->x{[Length(x)-N+1..Length(x)]});
      subgroup := Concatenation(
        List([1..m],i->Concatenation(List(actions,b->identity[i]-b[i]))),
        Concatenation(List([1..slots],s->List(rows,x->Concatenation(
          List([1..slots],function(t) if s=t then return x; fi; return 0*x; end))))));
      form := PQHowellForm(subgroup,ell,a,N);
      if not ForAll(form.rest,IsZero) then Error("PQPrimarySectionLifts: echelon form"); fi;
      cocycles := Set(cocycles,x->PQHowellReduce(x,form,ell,a));
      cocycles := Filtered(cocycles,x->not IsZero(x));
      classes := [0*[1..N]];
      seen := Set(classes);
      i := 1;
      while i<=Length(classes) do
        for g in cocycles do
          y := PQHowellReduce(classes[i]+g,form,ell,a);
          if not y in seen then AddSet(seen,y); Add(classes,y); fi;
        od;
        i := i+1;
      od;
      classes := seen;
      Add(perms,List(matrices,mats->PermList(List(classes,z->Position(classes,
        PQHowellReduce(Concatenation(List(mats,x->z*x)),form,ell,a))))));
      if ForAny(perms[Length(perms)],IsBool) then
        Error("PQPrimarySectionLifts: normalizer action");
      fi;
      lifts := [];
      for vector in classes do
        Add(lifts,List([1..slots],i->Product([1..m],j->
          section.cycles[j]^vector[(i-1)*m+j])));
      od;
      Add(choices,lifts);
    od;
    domain := Cartesian(List(choices,c->[1..Length(c)]));
    if IsEmpty(actors) then
      reps := domain;
    else
      combined := List([1..Length(actors)],i->PermList(List(domain,t->
        Position(domain,List([1..Length(t)],j->t[j]^perms[j][i])))));
      reps := List(Orbits(Group(combined),[1..Length(domain)]),o->domain[o[1]]);
    fi;
    for permutation in reps do
      lifts := List([1..Length(choices)],j->choices[j][permutation[j]]);
      r := Group(Concatenation(gens,List([1..slots],i->top[i]*Product(lifts,b->b[i]))));
      SetSize(r,Size(k)*Size(h));
      Add(groups,r);
    od;
  od;
  return groups;
end;
