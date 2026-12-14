Read("init.g");;
# Independent bottom-up traversal: p-element extensions correspond
# to fixed lines in the p-torsion of the lattice quotient.
ReverseIdeals:=function(p,a,h,cycles)
 local m,c,field,I,bottom,lattices,q,k,b,inv,act,relations,ann,j,tail,v,i,w,next,groups,g;
 m:=Length(cycles);field:=GF(p);I:=IdentityMat(m);bottom:=p^a*I;
 c:=First(GeneratorsOfGroup(SylowSubgroup(h,m)),g->not IsOne(g));
 lattices:=[bottom];q:=[bottom];k:=1;
 while k<=Length(q) do
  b:=q[k];k:=k+1;inv:=b^-1;
  act:=List(b,r->Permuted(r,c))*inv;
  relations:=List([1..m],i->Concatenation(b[i],(act-I)[i]))*One(field);
  ann:=NullspaceMat(relations);
  for j in [1..Length(ann)] do
   for tail in Cartesian(List([j+1..Length(ann)],i->AsList(field))) do
    v:=ann[j];for i in [j+1..Length(ann)] do v:=v+tail[i-j]*ann[i];od;
    w:=List(v,Int)*b/p;
    if not ForAll(w,IsInt) then Error("nonintegral extension");fi;
    next:=Filtered(HermiteNormalFormIntegerMat(Concatenation(b,[w])),r->not IsZero(r));
    if not next in lattices then AddSet(lattices,next);Add(q,next);fi;
   od;
  od;
 od;
 groups:=[];
 for b in lattices do
  inv:=b^-1;
  if not ForAll(GeneratorsOfGroup(h),g->ForAll(List(b,r->Permuted(r,g))*inv,r->ForAll(r,IsInt))) then continue;fi;
  g:=Group(List(b,row->Product([1..m],i->cycles[i]^row[i])),());
  Add(groups,g);
 od;
 return groups;
end;;
for pair in [[3,4],[5,2],[7,2]] do
 p:=pair[1];;a:=pair[2];;e:=p^a;;
 for h in PQPrimeDegreeGroups(p) do
  cycles:=PQCoordinateCycles(p,e);;top:=Group(List(GeneratorsOfGroup(h),g->PQTopLift(e,g)));;
  old:=ReverseIdeals(p,a,h,cycles);;new:=PQCyclicPrimaryInvariantKernels(p,a,h,cycles,top);;
  if Length(old)<>Length(new) or not ForAll(new,g->ForAny(old,k->g=k)) then Error("reverse ideal mismatch");fi;
  Print("REVERSE_EQUAL ",p," ",a," ",Size(h)," ",Length(new),"\n");
 od;
od;
QUIT_GAP(0);
