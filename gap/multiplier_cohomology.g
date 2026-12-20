# Integer lattice model for cocycles with finite abelian coefficients.
PQPrimaryLattice := rows ->
  Filtered(HermiteNormalFormIntegerMat(rows),row->not IsZero(row));

PQPrimaryReduce := function(vector,lattice)
  local i;
  for i in [1..Length(lattice)] do
    vector := vector-QuoInt(vector[i]-(vector[i] mod lattice[i][i]),
      lattice[i][i])*lattice[i];
  od;
  return vector;
end;

# For coefficient lattice L containing d Z^m, the relator constraint
# x W in L is equivalent to x W (d L^-1) in d Z^m.
# Collect the dual constraints in one lattice, then take its dual.
PQPrimaryComponentFull:=function(modulus,kernel,actions,inverses,relators)
  local m,k,width,identity,zero,coeff,dual,relations,coboundaries,
        equations,word,matrix,constraints,cocycles,reduce,basis,classes,
        i,row,candidate;
  m:=Length(actions[1]); k:=Length(actions); width:=m*k;
  identity:=IdentityMat(m); zero:=NullMat(m,m);
  coeff:=PQPrimaryLattice(Concatenation(modulus*identity,kernel));
  dual:=modulus*coeff^-1;
  relations:=[];
  for i in [1..k] do
    Append(relations,List(coeff,row->Concatenation(List([1..k],function(j)
      if i=j then return row; fi;
      return zero[1];
    end))));
  od;
  coboundaries:=PQPrimaryLattice(Concatenation(relations,
    List([1..m],i->Concatenation(List(actions,a->identity[i]-a[i])))));
  equations:=modulus*IdentityMat(width);
  for word in relators do
    matrix:=PQAffineWordMatrix(word,actions,inverses,identity,zero);
    Append(equations,List(TransposedMat(matrix*dual),r->List(r,z->z mod modulus)));
  od;
  constraints:=PQPrimaryLattice(equations);
  cocycles:=modulus*TransposedMat(constraints)^-1;
  if not ForAll(cocycles,r->ForAll(r,IsInt)) then Error("nonintegral cocycle lattice"); fi;
  reduce:=v->PQPrimaryReduce(v,coboundaries);
  basis:=Set(List(cocycles,reduce));
  classes:=[ListWithIdenticalEntries(width,0)];
  i:=1;
  while i<=Length(classes) do
    for row in basis do
      candidate:=reduce(classes[i]+row);
      if not candidate in classes then Add(classes,candidate); fi;
    od;
    i:=i+1;
  od;
  return rec(classes:=classes,reduce:=reduce);
end;

# Remove redundant coordinates from the integral quotient before solving
# the cocycle equations. Relations with unit pivots eliminate generators.
PQPrimaryComponentCompact:=function(modulus,kernel,actions,inverses,relators)
  local m,k,lattice,active,eliminated,project,expand,projectedKernel,
        smaller,zero,pack,unpack,dim;
  m:=Length(actions[1]); k:=Length(actions);
  lattice:=PQPrimaryLattice(Concatenation(modulus*IdentityMat(m),kernel));
  active:=Filtered([1..m],i->lattice[i][i]>1);
  dim:=Length(active);
  if dim=0 then
    zero:=ListWithIdenticalEntries(k*m,0);
    return rec(classes:=[zero],reduce:=v->zero);
  fi;
  if dim=m then return PQPrimaryComponentFull(modulus,kernel,actions,inverses,relators); fi;
  eliminated:=Difference([1..m],active);
  project:=function(v)
    local i;
    for i in eliminated do v:=v-v[i]*lattice[i]; od;
    return v{active};
  end;
  expand:=function(v)
    local row,j;
    row:=ListWithIdenticalEntries(m,0);
    for j in [1..dim] do row[active[j]]:=v[j]; od;
    return row;
  end;
  projectedKernel:=List(lattice,project);
  smaller:=PQPrimaryComponentFull(modulus,projectedKernel,
    List(actions,a->List(a{active},project)),
    List(inverses,a->List(a{active},project)),relators);
  pack:=v->Concatenation(List([0..k-1],i->project(v{[i*m+1..(i+1)*m]})));
  unpack:=v->Concatenation(List([0..k-1],i->expand(v{[i*dim+1..(i+1)*dim]})));
  return rec(classes:=List(smaller.classes,unpack),
    reduce:=v->unpack(smaller.reduce(pack(v))));
end;

# Cache the field quotients within one presentation and test vanishing by
# ranks only. The quotient is specified by its reduced relation rows.
PQPrimaryLayerCache:=rec(actions:=fail,entries:=[]);;
PQPrimaryComponent:=function(modulus,kernel,actions,inverses,relators)
  local m,k,ell,field,level,lattice,dual,rows,key,entry,coords,subactions,
        dim,identity,zero,inv,equations,word,bd,vanishes;
  m:=Length(actions[1]); k:=Length(actions);
  ell:=FactorsInt(modulus)[1]; field:=GF(ell);
  if not IsIdenticalObj(PQPrimaryLayerCache.actions,actions) then
    PQPrimaryLayerCache:=rec(actions:=actions,entries:=[]);
  fi;
  level:=ell;
  while level<=modulus do
    lattice:=PQPrimaryLattice(Concatenation(level*IdentityMat(m),kernel));
    dual:=level*lattice^-1;
    rows:=NullspaceMat(dual*One(field));
    key:=[ell,rows];
    entry:=First(PQPrimaryLayerCache.entries,r->r.key=key);
    if entry=fail then
      coords:=PQQuotientCoordinates(rows,m);
      dim:=Length(coords.free);
      vanishes:=true;
      if dim>0 then
        subactions:=List(actions,a->List((a*One(field)){coords.free},coords.project));
        identity:=IdentityMat(dim,field); zero:=NullMat(dim,dim,field);
        inv:=List(subactions,a->a^-1);
        equations:=[];
        for word in relators do
          Append(equations,TransposedMat(PQAffineWordMatrix(word,subactions,inv,identity,zero)));
        od;
        bd:=List([1..dim],i->Concatenation(List(subactions,a->identity[i]-a[i])));
        vanishes:=k*dim-RankMat(equations)=RankMat(bd);
      fi;
      entry:=rec(key:=key,vanishes:=vanishes);
      Add(PQPrimaryLayerCache.entries,entry);
    fi;
    if not entry.vanishes then
      return PQPrimaryComponentCompact(modulus,kernel,actions,inverses,relators);
    fi;
    level:=level*ell;
  od;
  zero:=ListWithIdenticalEntries(k*m,0);
  return rec(classes:=[zero],reduce:=v->zero);
end;

# Over a prime coefficient ring, compute the quotient module and its
# cocycles directly over the finite field instead of via integer lattices.
PQPrimaryFieldComponent:=function(prime,kernel,actions,relators)
  local m,k,field,rows,coords,dim,fieldActions,subactions,cohom,width,
        coboundaryCoords,canonical,expand,reduce,zero,representatives,classes,
        vector,block,i,j;
  m:=Length(actions[1]); k:=Length(actions); field:=GF(prime);
  rows:=List(kernel,r->List(r,x->x*One(field)));
  coords:=PQQuotientCoordinates(rows,m);
  dim:=Length(coords.free); width:=k*dim;
  zero:=ListWithIdenticalEntries(k*m,0);
  if dim=0 then return rec(classes:=[zero],reduce:=v->zero); fi;
  fieldActions:=List(actions,a->a*One(field));
  subactions:=List(fieldActions,a->List(a{coords.free},coords.project));
  cohom:=PQAffineCohomology(relators,subactions,field);
  coboundaryCoords:=PQQuotientCoordinates(cohom.coboundaries,width);
  canonical:=function(v)
    local projected, result, j;
    projected:=coboundaryCoords.project(v);
    result:=ListWithIdenticalEntries(width,Zero(field));
    for j in [1..Length(coboundaryCoords.free)] do
      result[coboundaryCoords.free[j]]:=projected[j];
    od;
    return result;
  end;
  expand:=function(v)
    local result, j;
    result:=ListWithIdenticalEntries(m,Zero(field));
    for j in [1..dim] do result[coords.free[j]]:=v[j]; od;
    return result;
  end;
  reduce:=function(v)
    local projected, normalized, j;
    projected:=Concatenation(List([1..k],j->
      coords.project(v{[(j-1)*m+1..j*m]})));
    normalized:=canonical(projected);
    return Concatenation(List([1..k],j->
      expand(normalized{[(j-1)*dim+1..j*dim]})));
  end;
  representatives:=List(cohom.basis,canonical);
  vector:=VectorSpace(field,representatives,
    ListWithIdenticalEntries(width,Zero(field)));
  classes:=List(vector,function(v)
    v:=canonical(v);
    return Concatenation(List([1..k],j->
      expand(v{[(j-1)*dim+1..j*dim]})));
  end);
  return rec(classes:=classes,reduce:=reduce);
end;

PQPrimarySectionLifts := function(e,h,cycles,kernels,topNormalizer)
  local m, presentation, generators, k, top, identity, actions, inverses,
        moduli, componentModuli, words, actor, matrices, group, out, kernel,
        rows, components, choices, classes, action, orbit,
        v, crt, i, lift, combined, j, stabilizer, actionData, started, phase,
        actorMs, componentMs, orbitMs, groupMs, trace, splitTop, splitCount,
        componentSplits, certificateMs, ell, field, zero, index;
  started:=Runtime();
  actorMs:=0; componentMs:=0; orbitMs:=0; groupMs:=0;
  trace:=IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose");
  m := Length(cycles);
  presentation := PQTopPresentation(h);
  generators := presentation.generators;
  k := Length(generators);
  top := List(generators,g->PQTopLift(e,g));
  splitTop:=List(GeneratorsOfGroup(h),g->PQTopLift(e,g));
  splitCount:=0;
  identity := IdentityMat(m);
  actions := List(generators,g->Permuted(identity,g^-1));
  inverses := List(generators,g->Permuted(identity,g));
  moduli := List(Collected(FactorsInt(e)),pair->pair[1]^pair[2]);
  componentModuli := Filtered(moduli,d->Gcd(d,Size(h))>1);
  crt := List(componentModuli,d->(e/d)*PowerModInt(e/d,-1,d));
  componentSplits:=List(componentModuli,d->false);
  certificateMs:=0;
  # Each elementary abelian layer of a primary multiplier quotient is
  # a quotient of the residue-field permutation module. If its simple
  # factors have vanishing H^1, the long exact sequences give vanishing
  # for every layer and hence the full primary quotient, independently
  # of the choice of kernel and of the top normalizer.
  if m>=7 and Length(kernels)>4 then
    phase:=Runtime();
    for index in [1..Length(componentModuli)] do
      ell:=FactorsInt(componentModuli[index])[1];field:=GF(ell);
      componentSplits[index]:=PQFieldQuotientsSplit(presentation.relators,
        List(actions,a->a*One(field)),field);
    od;
    certificateMs:=Runtime()-phase;
  fi;
  zero:=ListWithIdenticalEntries(k*m,0);
  # Construct the normalizer action only if a kernel has more than the
  # single zero cohomology class. The zero class is fixed by every actor.
  actionData := fail;
  out := [];
  for kernel in kernels do
    phase:=Runtime();
    if ForAll(componentSplits,x->x) then
      # All primary components split simultaneously for every kernel.
      group:=Group(Concatenation(GeneratorsOfGroup(kernel),splitTop));
      SetSize(group,Size(kernel)*Size(h));
      Add(out,group);splitCount:=splitCount+1;
      groupMs:=groupMs+Runtime()-phase;
      continue;
    fi;
    rows := List(GeneratorsOfGroup(kernel),x->List([0..m-1],j->((j*e+1)^x-1) mod e));
    components := List([1..Length(componentModuli)],function(i)
      local d;
      d:=componentModuli[i];
      if componentSplits[i] then return rec(classes:=[zero],reduce:=v->zero);fi;
      if IsPrimeInt(d) then
        return PQPrimaryFieldComponent(d,rows,actions,presentation.relators);
      fi;
      return PQPrimaryComponent(d,rows,actions,inverses,presentation.relators);
    end);
    componentMs:=componentMs+Runtime()-phase;
    choices := List(components,c->c.classes);
    classes := Cartesian(choices);
    if IsEmpty(components) then classes := [[]]; fi;
    if Length(classes)=1 then
      phase:=Runtime();
      group:=Group(Concatenation(GeneratorsOfGroup(kernel),splitTop));
      SetSize(group,Size(kernel)*Size(h));
      Add(out,group);splitCount:=splitCount+1;
      groupMs:=groupMs+Runtime()-phase;
      continue;
    fi;
    if actionData=fail then
      # Elements over H act trivially on cohomology. One actor per coset
      # suffices, and the resulting matrices are reused for later kernels.
      phase:=Runtime();actionData:=[];
      for actor in RightTransversal(topNormalizer,h) do
        if IsOne(actor) then continue; fi;
        words := List(generators,g->LetterRepAssocWord(UnderlyingElement(Image(presentation.map,g^(actor^-1)))));
        matrices := List(words,w->PQAffineWordMatrix(w,actions,inverses,identity,NullMat(m,m)));
        Add(actionData,rec(lift:=PQTopLift(e,actor),
          matrix:=TransposedMat(Concatenation(List(matrices,b->
            TransposedMat(b*Permuted(identity,actor^-1)))))));
      od;
      actorMs:=Runtime()-phase;
    fi;
    stabilizer := Filtered(actionData,a->kernel^a.lift=kernel);
    # Apply the same actor across the primary components.
    action := function(tuple,a)
      return List([1..Length(components)],j->components[j].reduce(tuple[j]*a.matrix));
    end;
    while not IsEmpty(classes) do
      phase:=Runtime();
      v := classes[1];
      orbit := Set(Concatenation([v],List(stabilizer,a->action(v,a))));
      classes := Difference(Set(classes),orbit);
      orbitMs:=orbitMs+Runtime()-phase;
      combined := ListWithIdenticalEntries(k*m,0);
      for j in [1..Length(v)] do
        combined := combined+crt[j]*List(v[j],Int);
      od;
      lift := List([1..k],i->top[i]*Product([1..m],j->cycles[j]^(combined[(i-1)*m+j] mod e)));
      phase:=Runtime();
      group := Group(Concatenation(GeneratorsOfGroup(kernel),lift));
      SetSize(group,Size(kernel)*Size(h));
      Add(out,group);
      groupMs:=groupMs+Runtime()-phase;
    od;
  od;
  if trace then
    Print("PQTRACE primary-lifts e ",e," m ",m," kernels ",Length(kernels),
          " groups ",Length(out)," actors ",actorMs," components ",componentMs,
          " orbits ",orbitMs," groups-ms ",groupMs," total ",Runtime()-started,
          " ms\n");
    Print("PQTRACE primary-singletons e ",e," m ",m," kernels ",
      Length(kernels)," skipped ",splitCount," certificate-ms ",certificateMs,
      " certified-components ",Number(componentSplits,x->x),"\n");
  fi;
  return out;
end;
