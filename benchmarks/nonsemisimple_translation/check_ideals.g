Read("init.g");;
PQVerbose:=true;;
for a in [2,3] do
 e:=3^a;; cycles:=PQCoordinateCycles(3,e);;
 for h in PQPrimeDegreeGroups(3) do
  top:=Group(List(GeneratorsOfGroup(h),x->PQTopLift(e,x)));;
  old:=Filtered(List(ConjugacyClassesSubgroups(Group(cycles)),Representative),
    k->ForAll(GeneratorsOfGroup(top),g->ForAll(GeneratorsOfGroup(k),v->v^g in k)));;
  new:=PQCyclicPrimaryInvariantKernels(3,a,h,cycles,top);;
  if Length(old)<>Length(new) or not ForAll(old,k->ForAny(new,l->k=l)) then Error("ideals differ");fi;
  Print("IDEALS_EQUAL ",e," ",Size(h)," ",Length(new),"\n");
 od;
od;
for h in PQPrimeDegreeGroups(5) do
 cycles:=PQCoordinateCycles(5,25);;
 top:=Group(List(GeneratorsOfGroup(h),x->PQTopLift(25,x)));;
 new:=PQCyclicPrimaryInvariantKernels(5,2,h,cycles,top);;
 Print("IDEALS_25_5 ",Size(h)," ",Length(new),"\n");
od;
QUIT_GAP(0);
