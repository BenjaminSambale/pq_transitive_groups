# SPDX-License-Identifier: GPL-2.0-or-later
# The factorization of x^p-1 over GF(2), which describes the binary cyclic
# ideals, and the normalization of a prime-degree top to contain (1,2,...,p).

BindGlobal("TwoPCyclicKernelPlan",function(arg)
 local p,opts,maxp,f,x,pol,factors,d,r,keys,indices;
 if Length(arg)<1 or Length(arg)>2 then Error("Use TwoPCyclicKernelPlan(p[, options])");fi;
 p:=arg[1];opts:=rec();if Length(arg)=2 then opts:=arg[2];fi;
 if not IsInt(p) or p<3 or not IsPrimeInt(p) then
  Error("p must be an odd prime");fi;
 maxp:=4093;if IsBound(opts.max_prime)then maxp:=opts.max_prime;fi;
 if p>maxp then return rec(status:="resource_guard",prime:=p,
  reason:="prime exceeds the configured polynomial-degree limit",max_prime:=maxp);fi;
 f:=GF(2);x:=Indeterminate(f);pol:=x^p-One(x);factors:=Factors(pol);
 keys:=List(factors,g->List(CoefficientsOfUnivariatePolynomial(g),Int));
 indices:=[1..Length(factors)];
 SortParallel(keys,indices);factors:=factors{indices};
 d:=OrderMod(2,p);r:=1+(p-1)/d;
 if Length(factors)<>r or Set(List(factors,DegreeOfUnivariateLaurentPolynomial))<>
  Set([1,d]) then Error("Unexpected factorization of x^p-1");fi;
 return rec(status:="ready",prime:=p,field:=f,indeterminate:=x,polynomial:=pol,
  factors:=factors,factor_degrees:=List(factors,DegreeOfUnivariateLaurentPolynomial),
  number_factors:=r);
end);

BindGlobal("TwoPNormalizedPrimeTop",function(p,T)
 local c,orb,images,i,q,normalized;
 if not IsPermGroup(T)or LargestMovedPoint(T)>p or not IsTransitive(T,[1..p])then
  Error("top must be a transitive permutation group on exactly [1..p]");fi;
 c:=First(GeneratorsOfGroup(SylowSubgroup(T,p)),g->Order(g)=p);
 if c=fail then Error("Failed to obtain the guaranteed p-cycle");fi;
 orb:=List([0..p-1],i->1^(c^i));images:=ListWithIdenticalEntries(p,0);
 for i in [1..p]do images[orb[i]]:=i;od;
 q:=PermList(images);normalized:=T^q;
 if c^q<>PermList(Concatenation([2..p],[1]))then Error("Cycle normalization failed");fi;
 # T^q contains (1,2,...,p).
 return rec(top:=normalized,conjugator:=q);
end);
