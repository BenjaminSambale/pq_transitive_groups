# Run from the baseline PQ checkout, setting ExperimentDirectory to the
# separate experimental directory. The constructor source is swapped only
# in this regression process, never in either working tree.
Read("init.g");;
SizeScreen([4096,24]);;
BaselineAffine:=PQAffineBlockGroups;;
BaselinePrimary:=PQPrimarySectionLifts;;
BaselineTuples:=PQSolvableKernelTupleData;;
BaselineTopSections:=PQSolvableTopSections;;
BaselineSectionData:=PQSectionData;;
Read(Filename(ExperimentDirectory,"gap/affine.g"));;
Read(Filename(ExperimentDirectory,"gap/multiplier_cohomology.g"));;
Read(Filename(ExperimentDirectory,"gap/multiplier_kernels.g"));;
Read(Filename(ExperimentDirectory,"gap/product_action.g"));;
ExperimentalTuples:=PQSolvableKernelTupleData;;
ExperimentalTopSections:=PQSolvableTopSections;;
ExperimentalSectionData:=PQSectionData;;
ExperimentalAffine:=PQAffineBlockGroups;;
ExperimentalPrimary:=PQPrimarySectionLifts;;

PQGeneralCheckFull:=function(p,q)
 local n,old,new,ref,sigs,used,g,a,j,tau,found;
 n:=p*q;
 PQAffineBlockGroups:=BaselineAffine; PQPrimarySectionLifts:=BaselinePrimary;
 PQSolvableKernelTupleData:=BaselineTuples; PQSolvableTopSections:=BaselineTopSections; PQSectionData:=BaselineSectionData;
 Reset(GlobalMersenneTwister,525202);Reset(GlobalRandomSource,525202);
 old:=PQTransitiveGroups(p,q);
 PQAffineBlockGroups:=ExperimentalAffine; PQPrimarySectionLifts:=ExperimentalPrimary;
 PQSolvableKernelTupleData:=ExperimentalTuples; PQSolvableTopSections:=ExperimentalTopSections; PQSectionData:=ExperimentalSectionData;
 Reset(GlobalMersenneTwister,525202);Reset(GlobalRandomSource,525202);
 new:=PQTransitiveGroups(p,q);
 if Length(old)<>Length(new) then Error("count difference");fi;
 ref:=List(old,g->PQConjugacyData(g,n));sigs:=List(ref,a->a.signature);used:=[];
 for g in new do
  if Size(Group(GeneratorsOfGroup(g),()))<>Size(g) or not IsTransitive(g,[1..n]) then Error("invalid group");fi;
  a:=PQConjugacyData(g,n);found:=false;
  for j in Positions(sigs,a.signature) do
   if j in used then continue;fi;
   tau:=PQConjugacyWitness(a,ref[j]);
   if tau<>fail then
    if g^tau<>old[j] then Error("invalid witness");fi;
    Add(used,j);found:=true;break;
   fi;
  od;
  if not found then Error("unmatched class at ",n);fi;
 od;
 Print("FULL_EQUAL ",n," ",Length(used),"\n");
end;;

PQGeneralCheckFull(5,7);;
PQGeneralCheckFull(5,11);;
PQGeneralCheckFull(7,11);;
# In degree 365 the largest saving comes from sections over C_4^73.
# Compare every section in those two affected nonsolvable tops.
PQGeneralCheckPrimary:=function(h)
 local e,nh,cycles,kernels,old,new,i;
 e:=4;
 nh:=Normalizer(SymmetricGroup(73),h);
 cycles:=PQCoordinateCycles(73,e);
 kernels:=PQPrimeKernelTuples(e,h,cycles,nh);
 old:=BaselinePrimary(e,h,cycles,kernels,nh);
 new:=ExperimentalPrimary(e,h,cycles,kernels,nh);
 if Length(old)<>Length(new) then Error("section count changed");fi;
 for i in [1..Length(old)] do
  if old[i]<>new[i] then Error("section changed at ",i);fi;
 od;
 Print("PRIMARY_EQUAL e ",e," m 73 top ",Size(h)," kernels ",
   Length(kernels)," sections ",Length(new),"\n");
end;;
for h in Filtered(PQPrimeDegreeGroups(73),h->Size(h) in [16482816,49448448]) do
 PQGeneralCheckPrimary(h);
od;;
QUIT_GAP(0);
