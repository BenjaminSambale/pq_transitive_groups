Read("init.g");;
CheckFactorSupports:=function(s,m)
 local h,cycles,nh,c,pos,field,x,poly,f,cofactor,proj,first,rows,factors,w,rotate,j,n,
       factorSeeds,old,new,canon,oldKeys,newKeys,entry,v,bits,diag,keys,exponent;
 cycles:=List([1..m],i->PQBlockCycle(s,m,i));field:=GF(s);
 x:=Indeterminate(field);poly:=x^m-One(field);
 for h in Filtered(PQPrimeDegreeGroups(m),IsSolvableGroup) do
  nh:=Normalizer(SymmetricGroup(m),h);
  c:=First(GeneratorsOfGroup(SylowSubgroup(h,m)),g->not IsOne(g));
  pos:=List([0..m-1],i->1^(c^i));
  f:=First(Factors(poly),f->f<>x-One(field));cofactor:=Quotient(poly,f);
  proj:=EuclideanRemainder(cofactor*GcdRepresentation(cofactor,f)[1],poly);
  first:=List(CoefficientsOfUnivariatePolynomial(proj),Int);
  Append(first,ListWithIdenticalEntries(m-Length(first),0));
  w:=PrimitiveRootMod(m);n:=(m-1)/OrderMod(s,m);
  rotate:=function(row)
   local v,j;v:=ListWithIdenticalEntries(m,0);
   for j in [0..m-1] do v[(j*w mod m)+1]:=row[j+1];od;
   return v;
  end;
  rows:=[first];for j in [2..n] do Add(rows,rotate(rows[j-1]));od;
  factorSeeds:=List(rows,row->Product([1..m],j->cycles[pos[j]]^row[j]));
  diag:=Product(cycles);
  canon:=function(bits,d)
   local min,i,rot;
   min:=bits;
   for i in [1..n-1] do
    rot:=Concatenation(bits{[i+1..n]},bits{[1..i]});
    if rot<min then min:=rot;fi;
   od;
   return [d,min];
  end;
  old:=Filtered(PQPrimeKernelTuples(s,h,cycles,nh),g->Size(g)>1);
  new:=PQSolvableScalarSupports(s,m,h,cycles);
  oldKeys:=List(old,k->canon(List(factorSeeds,g->g in k),diag in k));
  newKeys:=[];
  for entry in new do
   # Read the exponents of the cyclic seed in the same ordered coordinates.
   v:=List(pos,j->(((s*(j-1)+1)^entry[1]-1) mod s));
   bits:=List(rows,row->not ForAll(PQTupleCyclicProduct(v,row,s),IsZero));
   if entry[3]<>(Sum(v) mod s<>0) or
      entry[2]<>Number(bits,z->z)*Degree(f)+Number([entry[3]],z->z) then Error("support rank or diagonal");fi;
   Add(newKeys,canon(bits,entry[3]));
  od;
  if Length(oldKeys)<>Length(newKeys) or Length(Set(newKeys))<>Length(newKeys)
   or Set(oldKeys)<>Set(newKeys) then Error("factor support orbits differ");fi;
  Print("FACTOR_KEYS_EQUAL ",s," ",m," ",Size(h)," ",Length(newKeys),"\n");
 od;
end;;
CheckFactorSupports(5,31);;
CheckFactorSupports(11,31);;
CheckFactorSupports(3,73);;
QUIT_GAP(0);
