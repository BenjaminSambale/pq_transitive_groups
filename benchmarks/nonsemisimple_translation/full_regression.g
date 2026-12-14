# Run from the pre-experiment source directory, with ExperimentDirectory set.
Read("init.g");;
SizeScreen([4096,24]);;
OldIdeals:=PQCyclicPrimaryInvariantKernels;;OldKernels:=PQMultiplierKernels;;OldAffine:=PQAffineBlockGroups;;
Read(Filename(ExperimentDirectory,"gap/product_action.g"));;
Read(Filename(ExperimentDirectory,"gap/affine.g"));;
NewIdeals:=PQCyclicPrimaryInvariantKernels;;NewKernels:=PQMultiplierKernels;;NewAffine:=PQAffineBlockGroups;;
CheckFull:=function(p,q)
 local n,old,new,ref,sigs,used,g,a,j,tau,found;
 n:=p*q;
 PQCyclicPrimaryInvariantKernels:=OldIdeals;PQMultiplierKernels:=OldKernels;PQAffineBlockGroups:=OldAffine;
 Reset(GlobalMersenneTwister,525202);Reset(GlobalRandomSource,525202);old:=PQTransitiveGroups(p,q);
 PQCyclicPrimaryInvariantKernels:=NewIdeals;PQMultiplierKernels:=NewKernels;PQAffineBlockGroups:=NewAffine;
 Reset(GlobalMersenneTwister,525202);Reset(GlobalRandomSource,525202);new:=PQTransitiveGroups(p,q);
 if Length(old)<>Length(new) then Error("count mismatch");fi;
 ref:=List(old,g->PQConjugacyData(g,n));sigs:=List(ref,a->a.signature);used:=BlistList([1..Length(old)],[]);
 for g in new do
  if Size(Group(GeneratorsOfGroup(g),()))<>Size(g) or not IsTransitive(g,[1..n]) then Error("invalid group");fi;
  a:=PQConjugacyData(g,n);found:=false;
  for j in Positions(sigs,a.signature) do
   if used[j] then continue;fi;
   tau:=PQConjugacyWitness(a,ref[j]);
   if tau<>fail then
    if g^tau<>old[j] then Error("invalid witness");fi;
    used[j]:=true;found:=true;break;
   fi;
  od;
  if not found then Error("unmatched class at degree ",n);fi;
 od;
 if not ForAll(used,x->x) then Error("unmatched baseline group");fi;
 Print("FULL_EQUAL ",n," ",Length(new),"\n");
end;;
CheckFull(3,7);;CheckFull(5,7);;CheckFull(3,13);;CheckFull(5,11);;CheckFull(3,19);;
QUIT_GAP(0);
