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

ThreePCheckFull:=function(p)
 local n,old,new,ref,sigs,used,g,a,j,tau,found;
 n:=3*p;
 PQAffineBlockGroups:=BaselineAffine; PQPrimarySectionLifts:=BaselinePrimary;
 PQSolvableKernelTupleData:=BaselineTuples; PQSolvableTopSections:=BaselineTopSections; PQSectionData:=BaselineSectionData;
 Reset(GlobalMersenneTwister,525202);Reset(GlobalRandomSource,525202);
 old:=PQTransitiveGroups(3,p);
 PQAffineBlockGroups:=ExperimentalAffine; PQPrimarySectionLifts:=ExperimentalPrimary;
 PQSolvableKernelTupleData:=ExperimentalTuples; PQSolvableTopSections:=ExperimentalTopSections; PQSectionData:=ExperimentalSectionData;
 Reset(GlobalMersenneTwister,525202);Reset(GlobalRandomSource,525202);
 new:=PQTransitiveGroups(3,p);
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

ThreePCheckPrimary:=function(e,h,kernels,cycles,nh)
 local old,new,i;
 old:=BaselinePrimary(e,h,cycles,kernels,nh);
 new:=ExperimentalPrimary(e,h,cycles,kernels,nh);
 if Length(old)<>Length(new) then Error("section count changed");fi;
 for i in [1..Length(old)] do
  if old[i]<>new[i] then Error("section changed at ",i);fi;
 od;
 Print("PRIMARY_EQUAL e ",e," m ",LargestMovedPoint(h)," order ",Size(h)," kernels ",Length(kernels)," sections ",Length(new),"\n");
end;;

ThreePCheckLargeSeeds:=function()
 local h,sections,indices,sample,old,new,i,l;
 for h in Filtered(PQPrimeDegreeGroups(127),h->Size(h) in [127,889,163849992929280]) do
  sections:=PQSectionData(2,h);
  l:=Length(sections.groups);
  if l<=18 then indices:=[1..l];
  else indices:=Set(Concatenation([1,2,3,l-2,l-1,l],List([1..12],i->QuoInt(i*l,13)+1)));fi;
  sample:=ShallowCopy(sections);sample.groups:=sections.groups{indices};
  old:=BaselineAffine(3,127,h,sample);new:=ExperimentalAffine(3,127,h,sample);
  if Length(old)<>Length(new) then Error("affine count changed");fi;
  for i in [1..Length(old)] do
   if old[i]<>new[i] then Error("affine group changed at ",i);fi;
  od;
  Print("LARGE_SEED_EQUAL top ",Size(h)," sections ",Length(indices)," groups ",Length(new),"\n");
 od;
end;;
# Compare all descriptor data without building two copies of the full kernels.
ThreePCheckDescriptors:=function(e,h)
 local nh,cycles,old,new,materialized,t,oldMs,newMs,i,j,positions;
 nh:=Normalizer(SymmetricGroup(LargestMovedPoint(h)),h);
 cycles:=PQCoordinateCycles(LargestMovedPoint(h),e);
 t:=Runtime();old:=BaselineTuples(e,h,cycles,nh);oldMs:=Runtime()-t;
 t:=Runtime();new:=ExperimentalTuples(e,h,cycles,nh,false);newMs:=Runtime()-t;
 if Length(old.tuples)<>Length(new.tuples) or Length(new.kernels)<>0 then Error("descriptor count");fi;
 positions:=old.tuples=new.tuples;
 for i in [1..Length(old.tuples)] do
  if positions then j:=i;else j:=Position(new.tuples,old.tuples[i]);fi;
  if j=fail or old.orbitSeeds[i]<>new.orbitSeeds[j] or
    old.diagonalExponents[i]<>new.diagonalExponents[j] or
    Size(old.kernels[i])<>new.kernelOrders[j] then Error("descriptor mismatch");fi;
 od;
 Print("DESCRIPTORS_EQUAL e ",e," m ",LargestMovedPoint(h)," top ",Size(h),
  " kernels ",Length(old.tuples)," old-ms ",oldMs," new-ms ",newMs,"\n");
end;;
for h in Filtered(PQPrimeDegreeGroups(127),h->Size(h) in [127,889,254]) do
 ThreePCheckDescriptors(2,h);
od;;
for h in PQPrimeDegreeGroups(3) do ThreePCheckDescriptors(16,h);od;;
ThreePCheckFull(17);;
ThreePCheckFull(19);;
h:=First(PQPrimeDegreeGroups(73),h->Size(h)=16482816);; nh:=Normalizer(SymmetricGroup(73),h);; cycles:=PQCoordinateCycles(73,2);;
kernels:=PQPrimeKernelTuples(2,h,cycles,nh);;
ThreePCheckPrimary(2,h,kernels,cycles,nh);;
h:=PQPrimeDegreeGroups(3)[1];; nh:=Normalizer(SymmetricGroup(3),h);; cycles:=PQCoordinateCycles(3,18);;
top:=Group(List(GeneratorsOfGroup(h),g->PQTopLift(18,g)));;
kernels:=PQMultiplierKernels(18,h,cycles,top);;
nt:=Group(List(GeneratorsOfGroup(nh),g->PQTopLift(18,g)));;
kernels:=List(OrbitsDomain(nt,kernels,OnPoints),o->o[1]);;
ThreePCheckPrimary(18,h,kernels,cycles,nh);;
ThreePCheckLargeSeeds();;
QUIT_GAP(0);
