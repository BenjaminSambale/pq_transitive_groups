# SPDX-License-Identifier: GPL-2.0-or-later
# Binary-kernel stage for degree 2p. This file does not enumerate transitive
# groups. Distinct returned kernels can be conjugate under the top normalizer.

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
  factors:=factors,factor_keys:=keys,factor_degrees:=List(factors,DegreeOfUnivariateLaurentPolynomial),
  order_of_two:=d,number_factors:=r,candidate_count:=2^r,
  nonzero_candidate_count:=2^r-1,
  cycle:=PermList(Concatenation([2..p],[1])),
  subset_convention:="mask bit i-1 selects factor i in the ideal generator; all factors gives zero kernel");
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
 return rec(original_top:=T,top:=normalized,conjugator:=q,cycle:=c,
  conjugator_convention:="original_top ^ conjugator = top containing (1,2,...,p)");
end);

BindGlobal("TwoPCyclicKernelVisit",function(arg)
 local p,opts,visitor,plan,maxc,topcontext,topgens,mask,n,g,selected,i,k,
  row,coeffs,rows,j,ok,result,accepted,start,perms,swaps,group,zero;
 if Length(arg)<>3 then Error("Use TwoPCyclicKernelVisit(p, options, visitor)");fi;
 p:=arg[1];opts:=arg[2];visitor:=arg[3];plan:=TwoPCyclicKernelPlan(p,opts);
 if plan.status<>"ready"then return plan;fi;
 maxc:=65536;if IsBound(opts.max_candidates)then maxc:=opts.max_candidates;fi;
 if plan.candidate_count>maxc then
  return rec(status:="resource_guard",prime:=p,candidate_count:=plan.candidate_count,
   max_candidates:=maxc,reason:="cyclic ideal domain exceeds configured visit limit");fi;
 topcontext:=fail;topgens:=[];
 if IsBound(opts.top)then topcontext:=TwoPNormalizedPrimeTop(p,opts.top);
  topgens:=GeneratorsOfGroup(topcontext.top);fi;
 accepted:=0;start:=Runtime();zero:=Zero(plan.field);
 for mask in [0..plan.candidate_count-1]do
  n:=mask;g:=One(plan.polynomial);selected:=[];
  for i in [1..plan.number_factors]do
   if n mod 2=1 then g:=g*plan.factors[i];Add(selected,i);fi;n:=QuoInt(n,2);
  od;
  k:=p-DegreeOfUnivariateLaurentPolynomial(g);rows:=[];
  if k>0 then
   for j in [0..k-1]do
    coeffs:=CoefficientsOfUnivariatePolynomial(plan.indeterminate^j*g);
    row:=ListWithIdenticalEntries(p,zero);row{[1..Length(coeffs)]}:=coeffs;Add(rows,row);
   od;
  fi;
  # Empty/zero space is invariant. All nonzero spaces are checked exactly
  # against the actual normalized top generators, not just their orders.
  ok:=true;
  if k>0 then
   ok:=ForAll(topgens,t->ForAll(rows,r->SolutionMat(rows,Permuted(r,t))<>fail));
  fi;
  if not ok then continue;fi;
  result:=rec(prime:=p,mask:=mask,generator_factor_indices:=selected,
   generator_polynomial:=g,dimension:=k,rows:=rows,
   coordinate_convention:="coefficient of x^(i-1) is coordinate i in normalized top labeling");
  if topcontext<>fail then result.top_conjugator:=topcontext.conjugator;fi;
  if IsBound(opts.with_group)and opts.with_group=true then
   # The adjacent pair labels are {1,2},{3,4},...,{2p-1,2p}.
   swaps:=List([1..p],i->(2*i-1,2*i));
   perms:=List(rows,r->Product([1..p],i->swaps[i]^Int(r[i])));
   group:=Group(perms,());SetSize(group,2^k);result.kernel:=group;
  fi;
  visitor(result);accepted:=accepted+1;
 od;
 return rec(status:="complete",prime:=p,visited:=plan.candidate_count,
  accepted:=accepted,top_context:=topcontext,cpu_ms:=Runtime()-start,
  plan:=plan,complete_scope:="all exact-top-invariant binary kernels in the normalized p-cycle frame; no conjugacy reduction");
end);

BindGlobal("TwoPCyclicKernels",function(arg)
 local p,opts,plan,limit,estimated,answers,summary;
 if Length(arg)<1 or Length(arg)>2 then Error("Use TwoPCyclicKernels(p[, options])");fi;
 p:=arg[1];opts:=rec();if Length(arg)=2 then opts:=arg[2];fi;
 plan:=TwoPCyclicKernelPlan(p,opts);if plan.status<>"ready"then return plan;fi;
 limit:=20000000;if IsBound(opts.max_matrix_cells)then limit:=opts.max_matrix_cells;fi;
 # Exact sum of matrix entries across all unfiltered ideals: p^2*2^(r-1).
 # The top filter can only lower this; collecting uses a conservative bound.
 estimated:=p^2*2^(plan.number_factors-1);
 if estimated>limit then return rec(status:="resource_guard",prime:=p,
  candidate_count:=plan.candidate_count,estimated_matrix_cells:=estimated,
  max_matrix_cells:=limit,reason:="collecting all matrices exceeds configured cell limit; use streaming TwoPCyclicKernelVisit");fi;
 answers:=[];summary:=TwoPCyclicKernelVisit(p,opts,function(k) Add(answers,k); end);
 if summary.status<>"complete"then return summary;fi;
 summary.kernels:=answers;return summary;
end);
