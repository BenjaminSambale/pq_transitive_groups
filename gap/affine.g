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

# Every element of a multiplier section preserves the displayed e-block
# partition. Its top permutation is therefore read directly from one point
# in each block, without solving an action-homomorphism image problem.
PQMonomialTop := function(r,e,m)
  return PermList(List([1..m],i->
    QuoInt((e*(i-1)+1)^r-1,e)+1));
end;

PQMonomialLift := function(r,topMap,s,m,e,alpha)
  local h, images, i, j, shift, a, dest;
  h := PQMonomialTop(r,e,m);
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
  h := PQMonomialTop(r,e,m);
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

# If first cohomology vanishes on every composition factor of a module,
# the long exact sequence gives vanishing on every subquotient. This
# certifies all multiplier quotients at once, even for nonsplit modules.
PQFieldQuotientsSplit := function(relators,actions,field)
  local factors, factor, cohom;
  factors := ShallowCopy(MTX.CompositionFactors(GModuleByMats(actions,field)));
  Sort(factors,function(a,b) return a.dimension<b.dimension; end);
  for factor in factors do
    cohom := PQAffineCohomology(relators,factor.generators,field);
    if not IsEmpty(cohom.basis) then return false; fi;
  od;
  return true;
end;

# In a squarefree multiplier base the quotient by K is the product of
# its residue-field modules. Compute H^1 on each factor. When the top
# is self-normalizing, all these classes survive the normalizer action:
# elements over the top act by inner automorphisms, and the base adds
# only coboundaries.
PQFieldSectionLifts := function(e,h,cycles,kernels)
  local m, presentation, top, components, ell, field, units, mat, section,
        k, choices, gens, rows, coords, actions, cohom, zero, vectors,
        lifts, i, v, r, groups, started, phase, cohomMs, groupMs, trace,
        actionsSplit, certificateMs;
  started:=Runtime();
  cohomMs:=0; groupMs:=0; certificateMs:=0;
  trace:=IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose");
  m := Length(cycles);
  presentation := PQTopPresentation(h);
  top := List(presentation.generators,x->PQTopLift(e,x));
  components := [];
  for ell in Set(FactorsInt(e)) do
    field := GF(ell);
    units := (e/ell)*PowerModInt(e/ell,-1,ell);
    mat := IdentityMat(m,field);
    actions := List(presentation.generators,x->Permuted(mat,x^-1));
    actionsSplit := Size(h) mod ell<>0;
    # With only the usual diagonal/augmentation choices, the extra
    # composition-factor calculation may not pay for itself. For larger
    # kernel lists, try the certificate before solving quotient systems.
    if not actionsSplit and Length(kernels)>4 then
      phase:=Runtime();
      actionsSplit:=PQFieldQuotientsSplit(presentation.relators,actions,field);
      certificateMs:=certificateMs+Runtime()-phase;
      if trace then
        Print("PQTRACE field-factor-certificate e ",e," m ",m,
          " prime ",ell," split ",actionsSplit," ms ",Runtime()-phase,"\n");
      fi;
    fi;
    Add(components,rec(field:=field,prime:=ell,split:=actionsSplit,
      cycles:=List(cycles,x->x^units),
      actions:=actions));
  od;
  groups := [];
  # When all components split there is no need to retain the presentation
  # generators in the resulting permutation groups.
  if ForAll(components,c->c.split) then
    top:=List(GeneratorsOfGroup(h),x->PQTopLift(e,x));
  fi;
  for k in kernels do
    choices := [];
    gens := GeneratorsOfGroup(k);
    for section in components do
      phase:=Runtime();
      field := section.field;
      if section.split then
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
      cohomMs:=cohomMs+Runtime()-phase;
      Add(choices,lifts);
    od;
    for lifts in Cartesian(choices) do
      phase:=Runtime();
      r := Group(Concatenation(gens,List([1..Length(top)],i->top[i]*Product(lifts,a->a[i]))));
      SetSize(r,Size(k)*Size(h));
      Add(groups,r);
      groupMs:=groupMs+Runtime()-phase;
    od;
  od;
  if trace then
    Print("PQTRACE field-lifts e ",e," m ",m," kernels ",Length(kernels),
          " groups ",Length(groups)," cohom ",cohomMs," certificate ",certificateMs,
          " groups-ms ",groupMs,
          " total ",Runtime()-started," ms\n");
  fi;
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

# For a solvable prime-degree top H=C_m:C_d, the nontrivial
# factors of X^m-1 are a regular orbit of the multiplier group modulo
# <s>. H-orbits of factors therefore have one cyclic normalizer action.
# Enumerate binary necklaces on these orbits, with the diagonal factor
# separate. A sum of the selected idempotents is a cyclic generator of
# the corresponding translation module, not a full basis.
PQSolvableScalarSupports:=function(s,m,h,cycles)
  local c,positions,field,x,poly,f,cofactor,proj,first,
        n,d,r,w,rotate,orbit,rows,i,j,rank,seeds,diagonal,seed,
        support,word,visit,started;
  started:=Runtime();
  c:=First(GeneratorsOfGroup(SylowSubgroup(h,m)),g->not IsOne(g));
  positions:=List([0..m-1],i->1^(c^i));
  field:=GF(s);x:=Indeterminate(field);poly:=x^m-One(field);
  n:=QuoInt(m-1,OrderMod(s,m));
  d:=Size(h)/m;
  r:=Gcd(n,QuoInt(m-1,d));
  w:=PrimitiveRootMod(m);
  f:=First(Factors(poly),z->z<>x-One(field));
  cofactor:=Quotient(poly,f);
  proj:=EuclideanRemainder(cofactor*GcdRepresentation(cofactor,f)[1],poly);
  first:=List(CoefficientsOfUnivariatePolynomial(proj),Int);
  Append(first,ListWithIdenticalEntries(m-Length(first),0));
  rotate:=function(row)
    local v,j;
    v:=ListWithIdenticalEntries(m,0);
    for j in [0..m-1] do v[(j*w mod m)+1]:=row[j+1];od;
    return v;
  end;
  orbit:=[first];
  for i in [2..n] do Add(orbit,rotate(orbit[i-1]));od;
  if rotate(orbit[n])<>first or Length(Set(orbit))<>n then
    Error("invalid cyclic factor orbit");
  fi;
  seed:=row->Product([1..m],i->cycles[positions[i]]^(row[i] mod s));
  seeds:=[];
  for i in [1..r] do
    rows:=Sum(List([0..QuoInt(n,r)-1],j->orbit[i+j*r]));
    Add(seeds,seed(rows));
  od;
  rank:=QuoInt(m-1,r);
  # A nonzero constant vector generates the diagonal factor.
  diagonal:=Product(cycles);
  support:=[];
  word:=ListWithIdenticalEntries(r+1,0);
  # Fredricksen-Kessler-Maiorana necklace recursion: only a canonical
  # word is emitted for each orbit under cyclic rotation.
  visit:=function(t,period)
    local j,selected,perm,dim;
    if t>r then
      if r mod period<>0 then return;fi;
      selected:=Filtered([1..r],j->word[j+1]=1);
      if IsEmpty(selected) then perm:=();else perm:=Product(seeds{selected});fi;
      dim:=rank*Length(selected);
      if dim>0 then Add(support,[perm,dim,false]);fi;
      Add(support,[perm*diagonal,dim+1,true]);
      return;
    fi;
    word[t+1]:=word[t-period+1];
    visit(t+1,period);
    if word[t-period+1]=0 then
      word[t+1]:=1;
      visit(t+1,t);
    fi;
  end;
  visit(1,1);
  if IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose") then
    Print("PQTRACE scalar-necklaces s ",s," m ",m," top ",Size(h),
      " factors ",n," orbits ",r," supports ",Length(support),
      " ms ",Runtime()-started,"\n");
  fi;
  return support;
end;

PQAffineBlockGroups := function(s,m,h,sections)
  local e, topMap, alpha, cycles, out, r, field, normalizer, section,
        mons, module, mats, basisList, basis, t, g, splitOnly, presentation,
        sectionMap, rGenerators, model, lifts, abelianOrder, scalarShift,
        fullBasis, diagonalBasis, augmentationBasis, irreducibleAugmentation,
        standardScalarTop, scalarBases, scalarSelected, scalarGroup, scalarKernel,
        solvableData, powers, diag, lifted, scalarTrivial, trace, callStart,
        phase, monomialMs, moduleMs, kernelMs, orbitMs, liftMs, outBefore,
        basisCount, hLabel, kernelLabel, generatorCache, generatorData,
        entries, cachedCount, newCount, fullCount, scalarSplitCertificate,
        scalarSplit, scalarSplitCount, scalarSupports, supportData,
        nonsplit, liftGenerators;
  e := s-1;
  topMap := sections.topMap;
  alpha := PQMultiplier(s);
  cycles := List([1..m],i->PQBlockCycle(s,m,i));
  field := GF(s);
  out := [];
  presentation := fail;
  abelianOrder := fail;
  irreducibleAugmentation := fail;
  scalarBases := fail;
  scalarSupports := fail;
  scalarSplitCertificate:=fail; scalarSplitCount:=0;
  solvableData := fail;
  diag:=ListWithIdenticalEntries(m,One(GF(s)));
  fullBasis := IdentityMat(m,field);
  scalarShift := function(x)
    local shift;
    shift := ((1^x-1) mod e);
    return ForAll([2..m],i->((e*(i-1)+1)^x-1) mod e=shift);
  end;
  # Many multiplier sections use the very same cyclic factor seeds and
  # lifted top generators. Their monomial lifts and scalar tests depend
  # only on the permutation and these fixed local coordinates.
  generatorCache:=NewDictionary((),true);
  cachedCount:=0; newCount:=0; fullCount:=0;
  generatorData:=function(x)
    local data,scalar;
    data:=LookupDictionary(generatorCache,x);
    if data<>fail then cachedCount:=cachedCount+1; return data; fi;
    scalar:=scalarShift(x);
    data:=rec(lift:=PQMonomialLift(x,topMap,s,m,e,alpha),scalar:=scalar,
      nonscalarKernel:=not scalar and IsOne(PQMonomialTop(x,e,m)));
    AddDictionary(generatorCache,x,data);
    newCount:=newCount+1;
    return data;
  end;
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
    trace:=IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose");
    callStart:=Runtime();
    phase:=Runtime();
    model := fail;
    normalizer := fail;
    entries:=List(GeneratorsOfGroup(r),generatorData);
    mons:=List(entries,x->x.lift);
    monomialMs:=Runtime()-phase;
    moduleMs:=0; kernelMs:=0; orbitMs:=0; liftMs:=0;
    # If the multiplier kernel D is nontrivial, each coordinate has a
    # nontrivial D-character because the top is transitive. Averaging over
    # D kills the fixed space even modulo T, so H^1(R,V/T) is zero.
    splitOnly := Size(r)>Size(h) or Gcd(Size(r),s)=1;
    # Large natural tops can have dozens of generators. A full monomial
    # matrix for each one is unnecessary when the kernel-character test
    # already forces the full translation space.
    mats := fail;
    scalarSelected := false;
    standardScalarTop := s>2 and s<>m and m>=7 and
      (Size(h)=Factorial(m) or 2*Size(h)=Factorial(m)) and
      ForAll(entries,x->x.scalar);
    if ForAny(entries,x->x.nonscalarKernel) then
      # The multiplier kernel has distinct coordinate characters. The
      # prime-degree top permutes them transitively, so V is its only
      # nonzero invariant translation subspace.
      basisList := [fullBasis];
    elif s>2 and s<>m and m>=5 and
         (Size(h)=Factorial(m) or 2*Size(h)=Factorial(m))
         and ForAll(entries,x->x.scalar) then
      # A scalar twist of the natural A_m or S_m permutation module has
      # just the diagonal, augmentation and full spaces when the
      # augmentation is irreducible. Check irreducibility once per top.
      if irreducibleAugmentation=fail then
        irreducibleAugmentation := PQAugmentationIrreducible(h,m,s);
      fi;
      standardScalarTop := standardScalarTop and irreducibleAugmentation;
      if irreducibleAugmentation then
        diagonalBasis := [ListWithIdenticalEntries(m,One(field))];
        augmentationBasis := List([1..m-1],i->fullBasis[i]-fullBasis[m]);
        basisList := [diagonalBasis,augmentationBasis,fullBasis];
        if splitOnly then basisList := [augmentationBasis,fullBasis]; fi;
      else
        mats := List(GeneratorsOfGroup(r),section.matrix);
        module := GModuleByMats(mats,field);
        basisList := Filtered(MTX.BasesSubmodules(module),b->Length(b)>0 and
          (not splitOnly or Length(b)>1));
      fi;
    elif Gcd(e,m)=1 and IsSolvableGroup(h) and ForAll(entries,x->x.scalar) then
      # Enumerate translation supports up to the cyclic normalizer once.
      # A single cyclic seed per support suffices in the resulting group.
      phase:=Runtime();
      if scalarSupports=fail then
        scalarSupports:=PQSolvableScalarSupports(s,m,h,cycles);
      fi;
      kernelMs:=Runtime()-phase;
      nonsplit:=not splitOnly and Size(h) mod s=0 and
        ForAll(GeneratorsOfGroup(r),x->((1^x-1) mod e)=0);
      liftGenerators:=fail;
      if nonsplit then
        if solvableData=fail then
          solvableData:=PQPrimeSocleQuotient(h);
          powers:=List([0..solvableData.degree-1],i->solvableData.generator^i);
        fi;
        liftGenerators:=List([1..Length(mons)],i->mons[i]*Product(cycles)^
          (Position(powers,Image(solvableData.quotientMap,
            PQMonomialTop(GeneratorsOfGroup(r)[i],e,m)))-1));
      fi;
      phase:=Runtime();outBefore:=Length(out);
      for supportData in scalarSupports do
        if supportData[2]>1 then
          g:=Group(Concatenation([supportData[1]],mons));
          SetSize(g,s^supportData[2]*Size(r));Add(out,g);
          if supportData[2]=m then fullCount:=fullCount+1;fi;
        fi;
        if nonsplit and not supportData[3] then
          g:=Group(Concatenation([supportData[1]],liftGenerators));
          SetSize(g,s^supportData[2]*Size(r));Add(out,g);
        fi;
      od;
      if trace then
        Print("PQTRACE scalar-support-lifts s ",s," m ",m," top ",Size(h),
          " groups ",Length(out)-outBefore," supports ",Length(scalarSupports),
          " kernel-ms ",kernelMs," lift-ms ",Runtime()-phase,
          " total-ms ",Runtime()-callStart,"\n");
      fi;
      continue;
    elif Gcd(e,m)=1 and ForAll(entries,x->x.scalar) then
      # A scalar twist has the same invariant subspaces as the natural
      # permutation module. Coprimality excludes nonconstant scalar
      # coboundaries and kills characters of the regular cycle; the top
      # normalizer fixes the remaining scalar character.
      if scalarBases=fail then
        phase:=Runtime();
        scalarGroup:=Normalizer(SymmetricGroup(m),h);
        scalarKernel:=PQPrimeKernelTuples(s,h,cycles,scalarGroup);
        kernelMs:=Runtime()-phase;
        scalarBases:=List(scalarKernel,k->List(GeneratorsOfGroup(k),g->
          List([1..m],i->((((i-1)*s+1)^g-1) mod s)*One(field))));
        scalarBases:=List(scalarBases,function(b)
          if IsEmpty(b) then return []; fi;
          return BaseMat(b);
        end);
      fi;
      basisList:=Filtered(scalarBases,b->Length(b)>0 and
        (not splitOnly or Length(b)>1));
      scalarSelected:=true;
    else
      mats := List(GeneratorsOfGroup(r),section.matrix);
      module := GModuleByMats(mats,field);
      # A line T gives a transversal system exactly when the lift splits
      # modulo T up to conjugation by translations. A larger T cannot act
      # faithfully on the points of a transversal system via each block.
      basisList := Filtered(MTX.BasesSubmodules(module),b->Length(b)>0 and
        (not splitOnly or Length(b)>1));
    fi;
    scalarSplit:=false;
    if scalarSelected and not splitOnly and not IsSolvableGroup(h) and
        Length(scalarBases)=4 and Set(List(scalarBases,Length))=[0,1,m-1,m] and
        ForAll(GeneratorsOfGroup(r),x->((1^x-1) mod e)=0) then
      # The scalar character is trivial, so R acts as H on its natural
      # permutation module. If the augmentation is irreducible, every
      # invariant space is a direct summand. Shapiro then proves all
      # quotient H^1 groups vanish when the point stabilizer has no
      # homomorphism to C_s. Check once for the top.
      if scalarSplitCertificate=fail then
        scalarSplitCertificate:=Gcd(s,Product(AbelianInvariants(Stabilizer(h,1))))=1
          and PQAugmentationIrreducible(h,m,s);
      fi;
      scalarSplit:=scalarSplitCertificate;
      if scalarSplit then scalarSplitCount:=scalarSplitCount+1; fi;
    fi;
    basisCount:=Length(basisList);
    if not scalarSelected then
      phase:=Runtime();
      basisList:=PQTranslationOrbitBases(basisList,section);
      orbitMs:=Runtime()-phase;
    fi;
    moduleMs:=Runtime()-callStart-monomialMs-kernelMs-orbitMs;
    outBefore:=Length(out);
    for basis in basisList do
      phase:=Runtime();
      if Length(basis)=m then
        # The top acts transitively on coordinates; a single nonzero
        # coordinate translation generates the whole translation module
        # under conjugation by the monomial section. No complement
        # calculation or full translation basis is needed here.
        g:=Group(Concatenation([cycles[1]],mons));
        SetSize(g,s^m*Size(r));
        Add(out,g);fullCount:=fullCount+1;
        liftMs:=liftMs+Runtime()-phase;
        continue;
      fi;
      t := PQVectorGroup(basis,cycles);
      if (standardScalarTop or scalarSplit) and not splitOnly and Length(basis)=1 then
        # This split diagonal group has the other block system and was
        # already selected in the product-action family. The applicable
        # natural-top argument or scalar certificate proves vanishing
        # on its translation quotient.
        continue;
      fi;
      if splitOnly or standardScalarTop or scalarSplit then
        lifts := [Group(Concatenation(GeneratorsOfGroup(t),mons))];
      elif scalarSelected and IsSolvableGroup(h) then
        # H^1 of the quotient reduces to the cyclic complement acting on
        # the fixed diagonal. The global scalars fuse all nonzero classes.
        lifts:=[];
        if Length(basis)>1 then
          Add(lifts,Group(Concatenation(GeneratorsOfGroup(t),mons)));
        fi;
        scalarTrivial:=ForAll(GeneratorsOfGroup(r),x->((1^x-1) mod e)=0);
        if scalarTrivial and Size(h) mod s=0 and
           RankMat(Concatenation(basis,[diag]))>Length(basis) then
          if solvableData=fail then
            solvableData:=PQPrimeSocleQuotient(h);
            powers:=List([0..solvableData.degree-1],i->solvableData.generator^i);
          fi;
          lifted:=List([1..Length(mons)],i->mons[i]*Product(cycles)^
            (Position(powers,Image(solvableData.quotientMap,
              PQMonomialTop(GeneratorsOfGroup(r)[i],e,m)))-1));
          Add(lifts,Group(Concatenation(GeneratorsOfGroup(t),lifted)));
        fi;
      else
        # Here R maps isomorphically to H. On a trivial one-dimensional
        # quotient the cohomology is Hom(H_ab,C_s).
        if mats=fail then mats := List(GeneratorsOfGroup(r),section.matrix); fi;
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
      liftMs:=liftMs+Runtime()-phase;
    od;
    if trace then
      if Size(h)<1000000000000 then hLabel:=String(Size(h));
      else hLabel:="large"; fi;
      if Size(r)=Size(h) then kernelLabel:="1"; else kernelLabel:=">1"; fi;
      Print("PQAF ",s,"x",m," H",hLabel," D",kernelLabel,
            " B",basisCount," G",Length(out)-outBefore," k",kernelMs,
            " m",moduleMs," o",orbitMs," l",liftMs," t",Runtime()-callStart,
            " ms\n");
    fi;
  od;
  if IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose") then
    Print("PQTRACE affine-cache s ",s," m ",m," top ",Size(h),
      " distinct ",newCount," reused ",cachedCount," full ",fullCount,
      " scalar-split ",scalarSplitCount,"\n");
  fi;
  return out;
end;
