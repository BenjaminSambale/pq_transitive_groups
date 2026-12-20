# In a solvable prime-degree top, all kernels are invariant under its
# normal regular cycle. The normalizer permutes the lifted CRT factors.
# Multiply coefficient vectors in Z/(modulus)[X]/(X^m-1).
PQTupleCyclicProduct := function(left,right,modulus)
  local m, result, i, j, position;
  m := Length(left);
  result := ListWithIdenticalEntries(m,0);
  for i in [1..m] do
    if left[i]=0 then continue; fi;
    for j in [1..m] do
      position := ((i+j-2) mod m)+1;
      result[position] := (result[position]+left[i]*right[j]) mod modulus;
    od;
  od;
  return result;
end;

PQSolvableKernelTupleData := function(arg)
  local e,h,cycles,nh,materialize,m, cycle, components, part, p, a, primary, field, x,
        polynomial, factor, cofactor, projector, coefficients, modulus,
        precision, square, first, summands, actions, choices,
        tuples, invariant, reps, out, tuple, gens, order, j, s, k,
        diagonalExponents, diagonalExponent, orbitSeeds, seedLists,
        kernelOrders, invariantOrbits, normalizerAction;
  e:=arg[1];h:=arg[2];cycles:=arg[3];nh:=arg[4];
  materialize:=Length(arg)=4 or arg[5];
  m := Length(cycles);
  cycle := First(GeneratorsOfGroup(SylowSubgroup(h,m)),g->not IsOne(g));
  summands := [];
  for part in Collected(FactorsInt(e)) do
    p := part[1]; a := part[2];
    primary := List(cycles,c->c^(e/p^a));
    field := GF(p);
    modulus := p^a;
    x := Indeterminate(field);
    polynomial := x^m-One(field);
    for factor in Factors(polynomial) do
      cofactor := Quotient(polynomial,factor);
      projector := EuclideanRemainder(
        cofactor*GcdRepresentation(cofactor,factor)[1],polynomial);
      coefficients := List(CoefficientsOfUnivariatePolynomial(projector),Int);
      Append(coefficients,ListWithIdenticalEntries(m-Length(coefficients),0));
      precision := 1;
      while precision < a do
        square := PQTupleCyclicProduct(coefficients,coefficients,modulus);
        coefficients := List(3*square-2*PQTupleCyclicProduct(square,coefficients,modulus),
          x->x mod modulus);
        precision := 2*precision;
      od;
      first := Product([1..m],i->primary[1^(cycle^(i-1))]^coefficients[i]);
      # In the cyclic summand the first deg(factor) shifts form a basis.
      components := List([0..Degree(factor)-1],i->first^PQTopLift(e,cycle^i));
      Add(summands,rec(p:=p,a:=a,rank:=Degree(factor),
        first:=first,gens:=components,group:=Group(components),
        isDiagonal:=(factor=x-One(field))));
    od;
  od;
  actions := function(top)
    local actor, perm;
    actor := PQTopLift(e,top);
    perm := List(summands,s->PositionProperty(summands,t->
      s.p=t.p and s.rank=t.rank and s.first^actor in t.group));
    if fail in perm or Length(Set(perm))<>Length(perm) then
      Error("invalid action on multiplier factors");
    fi;
    return PermList(perm);
  end;
  invariant := List(GeneratorsOfGroup(h),actions);
  # A tuple is H-invariant precisely when its entries are constant on
  # the factor orbits of H. Generate such tuples directly. In particular
  # the regular cyclic top fixes every factor, so no filtering is needed.
  if ForAll(invariant,IsOne) then
    tuples:=Cartesian(List(summands,s->[0..s.a]));
  else
    invariantOrbits:=SortedList(List(OrbitsDomain(Group(invariant,()),
      [1..Length(summands)],OnPoints),SortedList));
    choices:=List(invariantOrbits,o->[0..summands[o[1]].a]);
    tuples:=List(Cartesian(choices),function(values)
      local t,i,j;
      t:=ListWithIdenticalEntries(Length(summands),0);
      for i in [1..Length(values)] do
        for j in invariantOrbits[i] do t[j]:=values[i];od;
      od;
      return t;
    end);
  fi;
  normalizerAction:=Group(List(GeneratorsOfGroup(nh),actions),());
  reps := List(OrbitsDomain(normalizerAction,tuples,Permuted),o->o[1]);
  out := [];
  diagonalExponents:=[];
  seedLists:=[];
  kernelOrders:=[];
  for tuple in reps do
    gens := [];
    orbitSeeds:=[];
    order := 1;
    diagonalExponent:=1;
    for j in [1..Length(summands)] do
      s := summands[j];
      if s.isDiagonal then
        diagonalExponent:=diagonalExponent*s.p^tuple[j];
      fi;
      if tuple[j]=s.a then continue; fi;
      # The regular top cycle generates this entire factor from one seed.
      Add(orbitSeeds,s.first^(s.p^tuple[j]));
      if materialize then Append(gens,List(s.gens,g->g^(s.p^tuple[j])));fi;
      order := order*s.p^((s.a-tuple[j])*s.rank);
    od;
    if materialize then
      k := Group(gens,());
      SetSize(k,order);
      Add(out,k);
    fi;
    Add(kernelOrders,order);
    Add(seedLists,orbitSeeds);
    Add(diagonalExponents,diagonalExponent);
  od;
  return rec(kernels:=out, tuples:=reps, summands:=summands,
    orbitSeeds:=seedLists,kernelOrders:=kernelOrders,
    normalizerAction:=normalizerAction,
    diagonalExponents:=diagonalExponents);
end;

PQSolvableKernelTuples := function(e,h,cycles,nh)
  return PQSolvableKernelTupleData(e,h,cycles,nh).kernels;
end;

# Prime degree kernels over coefficient rings coprime to the degree.
# Index the coordinates by powers of a fixed regular cycle.
PQPrimeKernelTuples := function(e,h,cycles,nh)
  local m, c, positions, index, summands, part, ell, a, modulus, field,
        x, polynomial, factor, cofactor, projector, coeff, square,
        precision, rows, primary, acts, constraints, i,j,g,row,v, val,
        shift, count, tuples, reps, normalizer, actors, move, perm,
        result, tuple, gens, order, k, s;
  m := Length(cycles);
  c := First(GeneratorsOfGroup(SylowSubgroup(h,m)),g->not IsOne(g));
  positions := List([0..m-1],j->1^(c^j));
  index := List([1..m],j->Position(positions,j));
  summands := [];
  for part in Collected(FactorsInt(e)) do
    ell:=part[1]; a:=part[2]; modulus:=ell^a;
    field:=GF(ell);
    x:=Indeterminate(field);
    polynomial:=x^m-One(field);
    primary:=List(positions,j->cycles[j]^(e/modulus));
    for factor in Factors(polynomial) do
      cofactor:=Quotient(polynomial,factor);
      projector:=EuclideanRemainder(cofactor*GcdRepresentation(cofactor,factor)[1],polynomial);
      coeff:=List(CoefficientsOfUnivariatePolynomial(projector),Int);
      Append(coeff,ListWithIdenticalEntries(m-Length(coeff),0));
      precision:=1;
      while precision<a do
        square:=PQTupleCyclicProduct(coeff,coeff,modulus);
        coeff:=List(3*square-2*PQTupleCyclicProduct(square,coeff,modulus),z->z mod modulus);
        precision:=2*precision;
      od;
      rows:=List([0..Degree(factor)-1],j->List([1..m],k->coeff[((k-j-1) mod m)+1]));
      Add(summands,rec(ell:=ell,a:=a,modulus:=modulus,rank:=Degree(factor),
        projector:=coeff,rows:=rows,cycles:=primary));
    od;
  od;
  # A coordinate permutation sends coefficient at i to i^g.
  move:=function(row,g)
    local r,i;
    r:=ListWithIdenticalEntries(m,0);
    for i in [1..m] do r[index[positions[i]^g]]:=row[i]; od;
    return r;
  end;
  # Invariance of direct sum of ell^t_i times its cyclic factors is
  # equivalent to t_j <= t_i + valuation(projector_j g|factor_i).
  constraints:=[];
  for i in [1..Length(summands)] do
    for j in [1..Length(summands)] do
      if i=j or summands[i].ell<>summands[j].ell then continue; fi;
      s:=summands[j];
      val:=s.a;
      for g in GeneratorsOfGroup(h) do
        for row in summands[i].rows do
          v:=PQTupleCyclicProduct(move(row,g),s.projector,s.modulus);
          shift:=0;
          while shift<val and ForAll(v,z->z mod (s.ell^(shift+1))=0) do
            shift:=shift+1;
          od;
          val:=Minimum(val,shift);
          if val=0 then break; fi;
        od;
        if val=0 then break; fi;
      od;
      if val<s.a then Add(constraints,[i,j,val]); fi;
    od;
  od;
  tuples:=Filtered(Cartesian(List(summands,s->[0..s.a])),
    t->ForAll(constraints,r->t[r[2]]<=t[r[1]]+r[3]));
  # Frattini argument: nh = H N_nh(<c>), and H fixes invariant kernels.
  normalizer:=Normalizer(nh,Group(c));
  actors:=[];
  for g in GeneratorsOfGroup(normalizer) do
    perm:=List(summands,function(s)
      local t,row;
      row:=move(s.rows[1],g);
      return PositionProperty(summands,t->t.ell=s.ell and
        PQTupleCyclicProduct(row,t.projector,s.modulus)=row);
    end);
    if fail in perm or Length(Set(perm))<>Length(perm) then Error("factor action"); fi;
    Add(actors,PermList(perm));
  od;
  reps:=List(OrbitsDomain(Group(actors,()),tuples,Permuted),o->o[1]);
  result:=[];
  for tuple in reps do
    gens:=[]; order:=1;
    for i in [1..Length(summands)] do
      s:=summands[i];
      if tuple[i]=s.a then continue; fi;
      Append(gens,List(s.rows,row->Product([1..m],j->s.cycles[j]^(row[j]*s.ell^tuple[i]))));
      order:=order*s.ell^((s.a-tuple[i])*s.rank);
    od;
    k:=Group(gens,());
    SetSize(k,order);
    Add(result,k);
  od;
  return result;
end;
