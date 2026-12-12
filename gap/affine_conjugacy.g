# Conjugacy with the block system and its affine coordinates fixed.

# Over a prime multiplier modulus, align the base kernels using the top
# normalizer, then solve for the base conjugator in the quotient by that
# kernel. An element above the common top can be absorbed into the
# source section, so one representative per top coset suffices.
PQFieldSectionConjugator := function(left,right,topNormalizer,topMap,cycles,e)
  local top, leftMap, rightMap, leftKernel, rightKernel, field, vector,
        coords, topGenerators, targets, matrix, x, topLift, source, difference, shift;
  rightMap := RestrictedMapping(topMap,right);
  leftMap := RestrictedMapping(topMap,left);
  top := Image(rightMap);
  leftKernel := Kernel(leftMap);
  rightKernel := Kernel(rightMap);
  if Size(leftKernel)<>Size(rightKernel) then return fail; fi;
  field := GF(e);
  vector := g->List([0..Length(cycles)-1],i->(((i*e+1)^g-1) mod e)*One(field));
  coords := PQQuotientCoordinates(List(GeneratorsOfGroup(rightKernel),vector),Length(cycles));
  if IsEmpty(coords.free) then return (); fi;
  topGenerators := GeneratorsOfGroup(top);
  targets := List(topGenerators,g->PreImagesRepresentative(rightMap,g));
  matrix := List(cycles,v->Concatenation(List(targets,g->coords.project(vector(g^v/g)))));
  for x in RightTransversal(topNormalizer,top) do
    topLift := PQTopLift(e,x);
    if leftKernel^topLift<>rightKernel then continue; fi;
    source := List(topGenerators,g->PreImagesRepresentative(leftMap,g^(x^-1))^topLift);
    difference := Concatenation(List([1..Length(targets)],i->
      coords.project(vector(targets[i]/source[i]))));
    shift := SolutionMat(matrix,difference);
    if shift<>fail then return topLift*Product([1..Length(cycles)],i->cycles[i]^Int(shift[i])); fi;
  od;
  return fail;
end;

PQAffineConjugator := function(left,right,s,topNormalizer)
  local m, e, alpha, field, translations, base, leftKernel, rightKernel,
        log, multBase, quotient, topMap, lift, project,
        leftImage, rightImage, qChange, change, normalizer, kernelAction,
        vector, reduce, generators, splitLifts, coordinates, matrix, target,
        start, row, shift, shape, kernelStabilizer, actor, queue, words,
        known, i, candidate, coord, key, a;
  m := LargestMovedPoint(topNormalizer);
  e := s-1;
  alpha := PQMultiplier(s);
  field := GF(s);
  translations := List([1..m],i->PQBlockCycle(s,m,i));
  base := Group(translations);
  leftKernel := NormalIntersection(base,left);
  rightKernel := NormalIntersection(base,right);
  if Size(leftKernel) <> Size(rightKernel) then return fail; fi;

  log := [];
  for i in [0..e-1] do log[2^(alpha^i)-1] := i; od;
  multBase := PQCoordinateCycles(m,e);
  quotient := Group(Concatenation(multBase,
    List(GeneratorsOfGroup(topNormalizer),g->PQTopLift(e,g))));
  topMap := ActionHomomorphism(quotient,List([1..m],i->[(i-1)*e+1..i*e]),OnSets);
  lift := x -> PQMonomialLift(x,topMap,s,m,e,alpha);
  project := function(g)
    local images, i, a, b, j, power;
    images := [];
    for i in [1..m] do
      a := ((i-1)*s+1)^g-1;
      b := ((i-1)*s+2)^g-1;
      j := QuoInt(a,s);
      power := log[(b-a) mod s];
      Append(images,List([0..e-1],k->e*j+(k+power) mod e+1));
    od;
    return PermList(images);
  end;

  leftImage := Group(List(GeneratorsOfGroup(left),project));
  rightImage := Group(List(GeneratorsOfGroup(right),project));
  change := ();
  if leftImage <> rightImage then
    if IsPrimeInt(e) then
      qChange := PQFieldSectionConjugator(leftImage,rightImage,topNormalizer,topMap,multBase,e);
    else
      qChange := RepresentativeAction(quotient,leftImage,rightImage);
    fi;
    if qChange = fail then return fail; fi;
    change := lift(qChange);
    left := left^change;
    leftKernel := leftKernel^change;
  fi;

  normalizer := fail;
  kernelAction := function(k,x) return k^lift(x); end;
  if leftKernel <> rightKernel then
    # The orbit stays among the invariant subspaces of the common image.
    normalizer := Normalizer(quotient,rightImage);
    qChange := RepresentativeAction(normalizer,leftKernel,rightKernel,kernelAction);
    if qChange = fail then return fail; fi;
    left := left^lift(qChange);
    change := change*lift(qChange);
  fi;
  if left = right then return change; fi;

  # With image R and translation kernel T fixed, a lift is determined by
  # the translations it attaches to generators of R, reduced modulo T.
  vector := g -> List([1..m],i->((((i-1)*s+1)^g-1) mod s)*One(field));
  reduce := PQQuotientCoordinates(List(GeneratorsOfGroup(rightKernel),vector),m).project;
  generators := Filtered(GeneratorsOfGroup(rightImage),g->not IsOne(g));
  splitLifts := List(generators,lift);
  coordinates := function(g)
    local map, gens, i;
    gens := GeneratorsOfGroup(g);
    map := GroupHomomorphismByImagesNC(g,rightImage,gens,List(gens,project));
    return Concatenation(List([1..Length(generators)],i ->
      reduce(vector(PreImagesRepresentative(map,generators[i])/splitLifts[i]))));
  end;
  matrix := List(translations,v -> Concatenation(List(splitLifts,g ->
    reduce(vector(g^v/g)))));
  target := coordinates(right);
  start := coordinates(left);
  shift := SolutionMat(matrix,target-start);
  if shift <> fail then
    return change*Product([1..m],i->translations[i]^Int(shift[i]));
  fi;

  # The row span is the change effected by conjugation by translations.
  # Traverse the remaining normalizer orbit on the quotient by that span.
  if normalizer = fail then normalizer := Normalizer(quotient,rightImage); fi;
  kernelStabilizer := Stabilizer(normalizer,rightKernel,kernelAction);
  shape := PQQuotientCoordinates(matrix,Length(target)).project;
  key := shape(target);
  queue := [left];
  words := [()];
  known := [shape(start)];
  i := 1;
  while i <= Length(queue) do
    for actor in GeneratorsOfGroup(kernelStabilizer) do
      a := lift(actor);
      candidate := queue[i]^a;
      coord := coordinates(candidate);
      row := shape(coord);
      if row = key then
        shift := SolutionMat(matrix,target-coord);
        return change*words[i]*a*Product([1..m],j->translations[j]^Int(shift[j]));
      fi;
      if not row in known then
        Add(known,row);
        Add(queue,candidate);
        Add(words,words[i]*a);
      fi;
    od;
    i := i+1;
  od;
  return fail;
end;
