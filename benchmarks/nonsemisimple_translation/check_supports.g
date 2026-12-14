Read("init.g");;
PQVerbose:=false;;
CheckSupports:=function(s,m)
 local h,cycles,nh,old,new,c,nt,k,mat,matched,j,used,tau;
 cycles:=List([1..m],i->PQBlockCycle(s,m,i));
 for h in Filtered(PQPrimeDegreeGroups(m),IsSolvableGroup) do
  nh:=Normalizer(SymmetricGroup(m),h);
  old:=Filtered(PQPrimeKernelTuples(s,h,cycles,nh),g->Size(g)>1);
  new:=PQSolvableScalarSupports(s,m,h,cycles);
  if Length(old)<>Length(new) then Error("support count mismatch");fi;
  c:=First(GeneratorsOfGroup(SylowSubgroup(h,m)),g->not IsOne(g));
  nt:=Group(List(GeneratorsOfGroup(nh),g->PQTopLift(s,g)));
  used:=[];
  for k in new do
   mat:=Group(List([0..m-1],i->k[1]^PQTopLift(s,c^i)),());
   if Size(mat)<>s^k[2] then Error("incorrect cyclic seed rank");fi;
   if (Product(cycles) in mat)<>k[3] then Error("incorrect diagonal indicator");fi;
   matched:=false;
   for j in [1..Length(old)] do
    if j in used or Size(old[j])<>Size(mat) then continue;fi;
    tau:=RepresentativeAction(nt,mat,old[j]);
    if tau<>fail then
     if mat^tau<>old[j] then Error("incorrect conjugator");fi;
     Add(used,j);matched:=true;break;
    fi;
   od;
   if not matched then Error("unmatched support");fi;
  od;
  Print("SUPPORTS_EQUAL ",s," ",m," ",Size(h)," ",Length(new),"\n");
 od;
end;;
CheckSupports(3,7);;
CheckSupports(3,13);;
CheckSupports(5,7);;
QUIT_GAP(0);
