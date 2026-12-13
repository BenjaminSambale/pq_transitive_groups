# Run from the repository root with PQReviewPair, PQReviewCount and
# PQReviewProductCount set by run.py. The odd-degree constructor runs
# without TransGrp; the bundled TwoP package may load its suggested
# dependency, but PQ forces its theory provider.
Read("init.g");;
SetPackagePath("TwoP",Filename(PQRepositoryDirectory,"pkg/twop"));;
SetPackagePath("PSquare",Filename(PQRepositoryDirectory,"pkg/psquare"));;
Reset(GlobalMersenneTwister,525202);;
Reset(GlobalRandomSource,525202);;
SizeScreen([4096,24]);;

PQReviewSquareData := function(g,n)
  local blocks;
  blocks:=AllBlocks(g);
  return rec(group:=g,degree:=n,blockCount:=Length(blocks),
    signature:=[Size(g),SortedList(List(blocks,Length)),
      SortedList(List(Orbits(Stabilizer(g,1),[1..n]),Length))]);
end;

PQReviewSquareWitness := function(a,b)
  if a.group=b.group then return (); fi;
  if a.blockCount<=1 and b.blockCount<=1 then
    return PQConjugacyWitness(PQConjugacyData(a.group,a.degree),
                              PQConjugacyData(b.group,b.degree));
  fi;
  return RepresentativeAction(SymmetricGroup(a.degree),a.group,b.group);
end;

# Every match is checked in the full symmetric group, so a bijection
# proves that the two lists represent exactly the same classes.
PQReviewReferenceBijection := function(groups,reference,n,prepare,witness)
  local refData,signatures,used,i,a,j,tau,found,progress;
  if Length(groups)<>Length(reference) then Error("reference count mismatch"); fi;
  progress:=IsBound(PQReviewSavedReference);
  refData:=[];
  for i in [1..Length(reference)] do
    Add(refData,prepare(reference[i],n));
    if progress and i mod 100=0 then Print("REFERENCE_DATA ",i,"\n"); fi;
  od;
  signatures:=List(refData,r->r.signature);
  used:=BlistList([1..Length(reference)],[]);
  for i in [1..Length(groups)] do
    a:=prepare(groups[i],n);
    found:=false;
    for j in Positions(signatures,a.signature) do
      if used[j] then continue; fi;
      tau:=witness(a,refData[j]);
      if tau<>fail then
        if groups[i]^tau<>reference[j] then Error("invalid conjugacy witness"); fi;
        used[j]:=true;
        found:=true;
        break;
      fi;
    od;
    if not found then Error("unmatched reference class at degree ",n," index ",i); fi;
    if progress and i mod 100=0 then Print("REFERENCE_MATCHED ",i,"\n"); fi;
  od;
  if not ForAll(used,x->x) then Error("unused reference class"); fi;
end;

PQReviewCorollary12 := function(p,q)
  local left,right;
  left:=List(PQPrimeDegreeGroups(p),h->Size(h)/Size(Socle(h)));
  right:=List(PQPrimeDegreeGroups(q),h->Size(h)/Size(Socle(h)));
  return Sum(left,a->Sum(right,b->Gcd(a,b)))+
    Number(right,b->b mod p=0);
end;

PQReviewCheckDegree := function()
  local p,q,n,t,groups,elapsed,productCount,formula,reference,method,validation;
  p:=PQReviewPair[1]; q:=PQReviewPair[2]; n:=p*q;
  if IsBound(GAPInfo.PackagesLoaded.transgrp) then Error("TransGrp already loaded"); fi;
  t:=Runtime();
  groups:=PQTransitiveGroups(p,q);
  elapsed:=Runtime()-t;
  if p>2 and IsBound(GAPInfo.PackagesLoaded.transgrp) then Error("TransGrp loaded during odd-degree construction"); fi;
  if PQReviewCount>0 and Length(groups)<>PQReviewCount then Error("historical count mismatch"); fi;
  t:=Runtime();
  if not ForAll(groups,g->IsPermGroup(g) and LargestMovedPoint(g)=n and
      IsTransitive(g,[1..n])) then Error("invalid transitive group"); fi;
  validation:=Runtime()-t;
  productCount:=0; formula:=0;
  if p>2 and p<q then
    productCount:=Length(PQProductActionGroups(p,q));
    formula:=PQReviewCorollary12(p,q);
    if productCount<>formula or formula<>PQReviewProductCount then
      Error("product-action count mismatch");
    fi;
  fi;
  Print("CONSTRUCTED ",n," ",Length(groups)," ",elapsed," ",validation,
    " ",productCount," ",formula,"\n");
  t:=Runtime();
  method:="count-and-transitivity";
  if n<=48 then
    if LoadPackage("transgrp")<>true then Error("TransGrp required for comparison"); fi;
    if Length(groups)<>NrTransitiveGroups(n) then Error("catalogue count mismatch"); fi;
    if p=q then
      if Set(List(groups,TransitiveIdentification))<>[1..NrTransitiveGroups(n)] then
        Error("catalogue identification mismatch");
      fi;
    else
      reference:=List([1..NrTransitiveGroups(n)],i->TransitiveGroup(n,i));
      PQReviewReferenceBijection(groups,reference,n,PQConjugacyData,PQConjugacyWitness);
    fi;
    method:="TransGrp-bijection";
  elif IsBound(PQReviewSavedReference) then
    reference:=ReadAsFunction(ValueGlobal("PQReviewSavedReference"))();
    if p=q then
      PQReviewReferenceBijection(groups,reference,n,PQReviewSquareData,PQReviewSquareWitness);
    else
      PQReviewReferenceBijection(groups,reference,n,PQConjugacyData,PQConjugacyWitness);
    fi;
    method:="saved-list-bijection";
  fi;
  Print("REVIEW_PASS ",n," ",method," ",Runtime()-t,"\n");
end;

Print("GAP ",GAPInfo.Version," PrimGrp ",PackageInfo("primgrp")[1].Version,"\n");;
PQReviewCheckDegree();;
QUIT_GAP(0);
