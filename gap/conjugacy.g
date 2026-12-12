# Conjugacy of transitive groups of degree pq, with p and q distinct.

PQBlockActionData := function(g,block)
  local partition, map, top, localGroup;
  partition := SortedList(Orbit(g,block,OnSets));
  map := ActionHomomorphism(g,partition,OnSets);
  top := Image(map);
  localGroup := Action(PreImage(map,Stabilizer(top,1)),partition[1]);
  return rec(partition := partition, map := map, top := top, localGroup := localGroup,
    profile := [Length(block),Size(top),Size(localGroup),IsSolvableGroup(localGroup)]);
end;

PQConjugacyData := function(g,n)
  local blocks, data, d, sizes, images, rows, columns, p, q, i, j,
        s, m, positions, cycle, lift, b;
  blocks := List(AllBlocks(g),b->PQBlockActionData(g,b));
  data := rec(group := g, degree := n,
    signature := [Size(g),SortedList(List(blocks,b->b.profile)),
      SortedList(List(Orbits(Stabilizer(g,1),[1..n]),Length))]);
  sizes := Set(List(blocks,b->b.profile[1]));
  if IsEmpty(sizes) then
    data.kind := "primitive";
    data.relabel := ();
    data.marked := g;
    return data;
  fi;
  images := [];

  # For a given block size the normalizer is transitive on the systems.
  # When both sizes occur, the larger-block system is unique, so we can
  # simultaneously fix a system of each size and use their grid.
  if Length(sizes)=2 then
    p := sizes[1]; q := sizes[2];
    rows := First(blocks,b->b.profile[1]=q);
    columns := First(blocks,b->b.profile[1]=p);
    for i in [1..p] do
      for j in [1..q] do
        images[Intersection(rows.partition[i],columns.partition[j])[1]] := (i-1)*q+j;
      od;
    od;
    data.kind := "grid";
    data.axes := [rows.top,columns.top];
  else
    d := blocks[1];
    s := sizes[1]; m := n/s;
    data.blockSize := s;
    data.top := d.top;
    positions := d.partition[1];
    if d.profile[4] then
      data.kind := "affine";
      cycle := First(GeneratorsOfGroup(SylowSubgroup(d.localGroup,s)),x->not IsOne(x));
      positions := List([0..s-1],j->positions[1^(cycle^j)]);
    else
      data.kind := "simple";
      data.socle := Socle(d.localGroup);
    fi;
    # Transport the same local coordinates to every block. The cyclic
    # translation group or the simple socle is now identical in each one.
    for i in [1..m] do
      lift := PreImagesRepresentative(d.map,RepresentativeAction(d.top,1,i));
      b := OnTuples(positions,lift);
      for j in [1..s] do images[b[j]] := (i-1)*s+j; od;
    od;
  fi;
  data.relabel := PermList(images);
  data.marked := g^data.relabel;
  return data;
end;

PQGridConjugator := function(left,right)
  local p, q, x, y, lift, aligned, rowReps, columnReps;
  p := LargestMovedPoint(right.axes[1]);
  q := LargestMovedPoint(right.axes[2]);
  x := RepresentativeAction(SymmetricGroup(p),left.axes[1],right.axes[1]);
  if x=fail then return fail; fi;
  y := RepresentativeAction(SymmetricGroup(q),left.axes[2],right.axes[2]);
  if y=fail then return fail; fi;
  lift := PQProductActionElement(x,y,p,q);
  aligned := left.marked^lift;
  if aligned=right.marked then return lift; fi;

  # The common Goursat quotient is cyclic. Thus the aligned subgroup is
  # normal in the product of its projections, and those projections can
  # be factored out of their coordinate normalizers in the search.
  if not IsBound(right.axisTransversals) then
    right.axisTransversals := List(right.axes,h ->
      RightTransversal(Normalizer(SymmetricGroup(LargestMovedPoint(h)),h),h));
  fi;
  for x in right.axisTransversals[1] do
    for y in right.axisTransversals[2] do
      if aligned^PQProductActionElement(x,y,p,q)=right.marked then
        return lift*PQProductActionElement(x,y,p,q);
      fi;
    od;
  od;
  return fail;
end;

PQWreathGroup := function(localGroup,top)
  local s, m, generators, i;
  s := LargestMovedPoint(localGroup);
  m := LargestMovedPoint(top);
  generators := List(GeneratorsOfGroup(top),x->PQTopLift(s,x));
  for i in [1..m] do
    Append(generators,List(GeneratorsOfGroup(localGroup),x->PQBlockLocalLift(s,m,i,x)));
  od;
  return Group(generators);
end;

PQSimpleConjugator := function(left,right,socle,topNormalizer)
  local s, m, normalizer, socleGens, ep, quotient, e, c, powers, project,
        outer, topMap, a, b, x, alpha;
  s := LargestMovedPoint(socle);
  m := LargestMovedPoint(topNormalizer);
  normalizer := Normalizer(SymmetricGroup(s),socle);
  socleGens := Concatenation(List([1..m],i->
    List(GeneratorsOfGroup(socle),g->PQBlockLocalLift(s,m,i,g))));
  if not ForAll(socleGens,g->g in left and g in right) then
    return RepresentativeAction(PQWreathGroup(normalizer,topNormalizer),left,right);
  fi;

  # Both groups contain the product of the local socles. Compare their
  # images in the quotient by that product and lift a conjugator back.
  ep := NaturalHomomorphismByNormalSubgroup(normalizer,socle);
  quotient := Image(ep);
  e := Size(quotient);
  if e=1 then return (); fi; # With trivial multiplier, the top determines the image.
  if not IsCyclic(quotient) then Error("expected a cyclic local normalizer quotient"); fi;
  c := MinimalGeneratingSet(quotient)[1];
  powers := List([0..e-1],i->c^i);
  project := function(g)
    local images, i, j, localPerm, power;
    images := [];
    for i in [1..m] do
      j := QuoInt(((i-1)*s+1)^g-1,s);
      localPerm := PermList(List([1..s],a->(((i-1)*s+a)^g-1) mod s+1));
      power := Position(powers,Image(ep,localPerm))-1;
      Append(images,List([0..e-1],k->e*j+(k+power) mod e+1));
    od;
    return PermList(images);
  end;
  a := Group(List(GeneratorsOfGroup(left),project));
  b := Group(List(GeneratorsOfGroup(right),project));
  if a=b then return (); fi;
  outer := Group(Concatenation(PQCoordinateCycles(m,e),
    List(GeneratorsOfGroup(topNormalizer),g->PQTopLift(e,g))));
  x := RepresentativeAction(outer,a,b);
  if x=fail then return fail; fi;
  topMap := ActionHomomorphism(outer,List([1..m],i->[(i-1)*e+1..i*e]),OnSets);
  alpha := PreImagesRepresentative(ep,c);
  return PQMonomialLift(x,topMap,s,m,e,alpha);
end;

PQConjugacyWitness := function(left,right)
  local change, s, m, topChange, marked, localChange, tau, witness;
  if left.signature<>right.signature then return fail; fi;
  if left.marked=right.marked then
    tau := ();
  elif left.kind="primitive" then
    tau := RepresentativeAction(SymmetricGroup(left.degree),left.marked,right.marked);
  elif left.kind="grid" then
    tau := PQGridConjugator(left,right);
  else
    s := right.blockSize;
    m := right.degree/s;
    topChange := RepresentativeAction(SymmetricGroup(m),left.top,right.top);
    if topChange=fail then return fail; fi;
    change := PQTopLift(s,topChange);
    if left.kind="simple" then
      localChange := RepresentativeAction(SymmetricGroup(s),left.socle,right.socle);
      if localChange=fail then return fail; fi;
      change := change*PermList(Concatenation(List([0..m-1],i->
        List([1..s],j->s*i+j^localChange))));
    fi;
    marked := left.marked^change;
    if marked=right.marked then return left.relabel*change/right.relabel; fi;
    if not IsBound(right.topNormalizer) then
      right.topNormalizer := Normalizer(SymmetricGroup(m),right.top);
    fi;
    if left.kind="affine" then
      tau := PQAffineConjugator(marked,right.marked,s,right.topNormalizer);
    else
      tau := PQSimpleConjugator(marked,right.marked,right.socle,right.topNormalizer);
    fi;
    if tau<>fail then tau := change*tau; fi;
  fi;
  if tau=fail then return fail; fi;
  witness := left.relabel*tau/right.relabel;
  Assert(1,left.group^witness=right.group);
  return witness;
end;

