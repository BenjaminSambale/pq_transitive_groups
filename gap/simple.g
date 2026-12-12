# Full local-socle family for nonabelian simple socles.

PQBlockLocalLift := function(s,m,i,a)
  return PermList(List([1..s*m],function(x)
    local b, y;
    b := QuoInt(x-1,s)+1;
    y := (x-1) mod s+1;
    if b = i then return s*(i-1)+(y^a); fi;
    return x;
  end));
end;

PQNonabelianLocalSocles := function(s)
  local groups, socles, g, l, reps, rep;
  groups := PQPrimeDegreeGroups(s);
  socles := Filtered(List(groups,Socle),l->not IsAbelian(l));
  reps := [];
  for l in socles do
    if not ForAny(reps,rep->IsConjugate(SymmetricGroup(s),rep,l)) then
      Add(reps,l);
    fi;
  od;
  return reps;
end;

PQSimpleSocleData := function(s,m,l)
  local normalizer, ep, quotient, e, alpha, localgens, i;
  normalizer := Normalizer(SymmetricGroup(s),l);
  ep := NaturalHomomorphismByNormalSubgroup(normalizer,l);
  quotient := Image(ep);
  e := Size(quotient);
  if not IsCyclic(quotient) then
    Error("the quotient N_Sym(s)(L)/L must be cyclic");
  fi;
  if e = 1 then
    alpha := One(normalizer);
  else
    alpha := PreImagesRepresentative(ep,MinimalGeneratingSet(quotient)[1]);
  fi;
  localgens := [];
  for i in [1..m] do
    Append(localgens,List(GeneratorsOfGroup(l),a->PQBlockLocalLift(s,m,i,a)));
  od;
  return rec(exponent:=e,alpha:=alpha,generators:=localgens,baseSize:=Size(l)^m);
end;

PQSimpleBlockGroups := function(s,m,localData,sectionData)
  local groups, r, outergens, g;
  groups := [];
  for r in sectionData.groups do
    outergens := List(GeneratorsOfGroup(r),x->
      PQMonomialLift(x,sectionData.topMap,s,m,localData.exponent,localData.alpha));
    g := Group(Concatenation(localData.generators,outergens));
    SetSize(g,localData.baseSize*Size(r));
    Add(groups,g);
  od;
  # The full product is transitive on each block and cannot preserve a
  # transversal system. The sections already represent normalizer orbits.
  return groups;
end;
