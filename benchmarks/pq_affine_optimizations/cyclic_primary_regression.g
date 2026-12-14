if IsExistingFile("pq_transitive_groups/init.g") then
  Read("pq_transitive_groups/init.g");
else
  Read("init.g");
fi;

PQCyclicPrimaryRegression := function()
  local a, e, cycles, base, h, top, old, new, t, oldMs,
        newMs, groups;
  for a in [2,3] do
    e := 3^a;
    cycles := PQCoordinateCycles(3,e);
    base := Group(cycles);
    for h in PQPrimeDegreeGroups(3) do
      top := Group(List(GeneratorsOfGroup(h),x->PQTopLift(e,x)));
      t := Runtime();
      old := Filtered(List(ConjugacyClassesSubgroups(base),Representative),k->
        ForAll(GeneratorsOfGroup(top),x->
          ForAll(GeneratorsOfGroup(k),y->y^x in k)));
      oldMs := Runtime()-t;
      t := Runtime();
      new := PQCyclicPrimaryInvariantKernels(3,a,h,cycles,top);
      newMs := Runtime()-t;
      if Length(old)<>Length(new) or
         not ForAll(old,k->ForAny(new,l->k=l)) or
         not ForAll(new,k->ForAny(old,l->k=l)) then
        Error("cyclic primary kernel sets differ");
      fi;
      Print("KERNEL ",e," top ",Size(h)," count ",Length(new),
            " oldms ",oldMs," newms ",newMs,"\n");
    od;
  od;
  t := Runtime();
  groups := PQTransitiveGroups(3,109);
  if Length(groups)<>1258 or not ForAll(groups,g->IsTransitive(g,[1..327])) then
    Error("degree-327 regression failed");
  fi;
  Print("DEGREE 327 groups ",Length(groups)," ms ",Runtime()-t,"\n");
end;

PQCyclicPrimaryRegression();
QUIT_GAP(0);
