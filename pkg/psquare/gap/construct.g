# SPDX-License-Identifier: GPL-2.0-or-later
BindGlobal("PSquarePrimeInputs",function(p,opts)
 local provider,source,raw,rows,i,g,s,hom,Q,e,c,lift,N,desc;
 PSquareValidatePrime(p);
 provider:="auto";if IsBound(opts.prime_provider)then provider:=opts.prime_provider;fi;
 if not provider in ["auto","catalogue","primgrp","theory"]then
  Error("prime_provider must be auto, primgrp, catalogue or theory");fi;
 raw:=fail;
 if provider<>"theory"then
  # In prime degree every transitive action is primitive.
  source:="PrimGrp";raw:=PSquarePrimitiveCatalogue(p);
 fi;
 if raw<>fail then
  raw:=List(raw,g->rec(group:=g,family:="prime catalogue"));
 elif provider in ["catalogue","primgrp"]then return fail;
 else source:="theory";raw:=PSquarePrimeGroups(p);fi;
 rows:=[];
 for i in [1..Length(raw)]do
  desc:=raw[i];g:=desc.group;s:=Socle(g);
  hom:=NaturalHomomorphismByNormalSubgroup(g,s);Q:=Image(hom,g);e:=Size(Q);
  if e=1 then c:=One(Q);lift:=One(g);
  else c:=First(Elements(Q),x->Order(x)=e);lift:=PreImagesRepresentative(hom,c);fi;
  if desc.family="prime catalogue"then N:=Normalizer(SymmetricGroup(p),g);
  elif desc.family="affine"then
   N:=Group(PermList(Concatenation([2..p],[1])),PermList(List([0..p-1],j->1+(Int(Z(p))*j mod p))));
  elif desc.family in ["alternating","symmetric"]then N:=SymmetricGroup(p);
  elif desc.family="projective"then N:=ClosureGroup(desc.projective_model.socle,desc.projective_model.frobenius);
  else N:=g;fi;
  Add(rows,rec(index:=i,group:=g,socle:=s,hom:=hom,quotient:=Q,e:=e,c:=c,
   lift:=lift,powers:=List([0..e-1],j->c^j),normalizer:=N,family:=desc.family,provider:=source));
 od;return rows;
end);
BindGlobal("PSquareSimpleInputs",function(prime)
 local locals,h,N,hom,Q,e,out;
 locals:=[];
 for h in prime do if IsSimpleGroup(h.group)then
  N:=h.normalizer;hom:=NaturalHomomorphismByNormalSubgroup(N,h.group);Q:=Image(hom,N);e:=Size(Q);
  if e=1 then out:=();else out:=PreImagesRepresentative(hom,First(Elements(Q),x->Order(x)=e));fi;
  Add(locals,rec(index:=h.index,group:=h.group,normalizer:=N,normalizer_index:=e,outer:=out));
 fi;od;return locals;
end);
# The original quotient calculation is retained for the CRT timing control.
BindGlobal("PSquareLegacyParts", function(p, moduli, prime, locals, opts)
    local result;
    result := PSquareQuotientSequence(p, moduli, prime, opts);
    if not result.complete then return result; fi;
    result.primitive := PSquarePrimitiveGroups(p, locals, opts);
    if not result.primitive.complete then return result.primitive; fi;
    return result;
end);

BindGlobal("PSquareSerialParts", function(p, moduli, prime, locals, opts)
    local started, prepared, preflight, primitive, tops, plans, i, ring, top, ctx, plan,
        quotients, quotient, counts, work, quotientStart, topStart, progress;
    started := NanosecondsSinceEpoch();
    preflight := PSquareCompactRingPlans(p, moduli, opts);
    if not preflight.complete then return preflight; fi;
    primitive := PSquarePrimitiveGroups(p, locals, opts);
    if not primitive.complete then return primitive; fi;
    tops := List(PSquareCompactTops(p, prime), top -> PSquareCompactTopContext(p, top));
    plans := List(preflight.rings, ring -> List(tops, ctx -> PSquareCompactKernelPlan(p, ctx, ring)));
    prepared := NanosecondsSinceEpoch();
    progress := IsBound(opts.progress) and opts.progress;
    quotients := [];
    for i in [1..Length(preflight.rings)] do
        quotientStart := Runtime();
        ring := preflight.rings[i];
        quotient := rec(complete := true, status := "complete", modulus := ring.modulus,
            candidate_count := ring.candidate_count, records := [], counts_by_top := [], batches := []);
        for top in [1..Length(tops)] do
            topStart := Runtime();
            ctx := tops[top];
            plan := plans[i][top];
            work := PSquareCompactQuotientRows(p, ctx, plan, 1, plan.count);
            counts := rec(top_index := top, count := work.count, kernel_classes := plan.count);
            if ctx.direct then counts.method := "characters"; else counts.method := "primary lifts"; fi;
            Add(quotient.batches, [top, work.rows]);
            Add(quotient.counts_by_top, counts);
            if progress then
                Print("QUOTIENT modulus=", ring.modulus, " top=", top,
                    " classes=", work.count, " cpu_ms=", Runtime()-topStart, " method=", counts.method, "\n");
            fi;
        od;
        quotient.cpu_ms := Runtime()-quotientStart;
        Add(quotients, quotient);
    od;
    return rec(complete := true, primitive := primitive, tops := tops, quotients := quotients,
        timing := rec(planning_wall_ms := QuoInt(prepared-started, 10^6),
            enumeration_wall_ms := QuoInt(NanosecondsSinceEpoch()-prepared, 10^6)));
end);

BindGlobal("PSquareRequest", function(arguments)
    local p, opts;
    if Length(arguments)<1 or Length(arguments)>2 then Error("usage: PrimeSquareTransitiveGroups(p[,options])"); fi;
    p := arguments[1];
    PSquareValidatePrime(p);
    opts := rec();
    if Length(arguments)=2 then
        opts := arguments[2];
        if not IsRecord(opts) then Error("options must be a record"); fi;
    fi;
    return rec(prime := p, options := opts);
end);

BindGlobal("PSquareConstruct",function(arguments, computeParts)
 local request,p,opts,start,prime,locals,quotients,es,e,result,primitive,groups,records,counts,
       add,m,beta,z,rho1,rho2,tau,teich,hat,alpha,delta,torus,aa,bb,d,r,i,j,
       gamma,pi,pprime,s,h1,h2,n1,n2,inv,gens,aug,lambda,h,chi,row,L,out,
       localgens,lifted,qu,sigma,exponents,u,v,perm,g,check,maxdegree;
 request:=PSquareRequest(arguments);p:=request.prime;opts:=request.options;
 start:=Runtime();check:=false;if IsBound(opts.check_orders)then check:=opts.check_orders;fi;
 if p=2 then
  primitive:=PSquarePrimitiveGroups(p,[],opts);
  if not primitive.complete then primitive.prime:=p;return primitive;fi;
  groups:=Concatenation([Group((1,2,3,4)),Group((1,2)(3,4),(1,3)(2,4)),
   Group((1,2,3,4),(2,4))],primitive.groups);
  return rec(complete:=true,status:="complete",prime:=p,degree:=4,groups:=groups,
   total:=Length(groups),primitive_provider:=primitive.provider,cpu_ms:=Runtime()-start);
 fi;
 # Preflight before constructing any potentially expensive output.
 maxdegree:=100000;if IsBound(opts.max_degree)then maxdegree:=opts.max_degree;fi;
 if p^2>maxdegree then return rec(complete:=false,status:="resource_guard",reason:="degree exceeds max_degree",prime:=p,degree:=p^2);fi;
 prime:=PSquarePrimeInputs(p,opts);if prime=fail then return rec(complete:=false,status:="unavailable",reason:="requested prime provider unavailable");fi;
 locals:=PSquareSimpleInputs(prime);es:=Set(List(locals,x->x.normalizer_index));
 result:=computeParts(p,es,prime,locals,opts);
 if not result.complete then result.prime:=p;return result;fi;
 quotients:=result.quotients;primitive:=result.primitive;
 m:=p-1;beta:=Int(Z(p));groups:=[];records:=[];
 counts:=rec(normal_cyclic:=0,normal_elementary_type:=0,elementary_sylow:=0,augmentation:=0,full_wreath:=0,primitive:=0);
 add:=function(g,kind,param,expected)
  if check then
   if not IsTransitive(g,[1..p^2])or Size(g)<>expected then Error("Generator order/transitivity check failed");fi;
  else SetSize(g,expected);fi;
  Add(groups,g);Add(records,rec(kind:=kind,parameter:=param,order:=expected));counts.(kind):=counts.(kind)+1;
 end;
 z:=List([0..p-1],j->PermList(List([0..p^2-1],function(t)if t mod p=j then return(t+p)mod p^2+1;fi;return t+1;end)));
 rho1:=Product(z);rho2:=PermList(List([0..p^2-1],t->(t mod p+1)mod p+p*QuoInt(t,p)+1));
 tau:=PermList(Concatenation([2..p^2],[1]));
 teich:=First([1..p^2-1],a->Gcd(a,p)=1 and PowerModInt(a,m,p^2)=1 and ForAll(Filtered(DivisorsInt(m),d->d<m),d->PowerModInt(a,d,p^2)<>1));
 hat:=PermList(List([0..p^2-1],t->teich*t mod p^2+1));
 alpha:=PermList(List([0..p^2-1],t->beta*(t mod p)mod p+p*QuoInt(t,p)+1));
 delta:=PermList(List([0..p^2-1],t->t mod p+p*(beta*QuoInt(t,p)mod p)+1));
 torus:=[];
 for aa in DivisorsInt(m)do for bb in DivisorsInt(m)do for d in DivisorsInt(Gcd(aa,bb))do
  for r in Filtered([0..d-1],r->Gcd(r,d)=1)do Add(torus,Group([alpha^(m/aa)*delta^(r*m/bb),alpha^(d*m/aa),delta^(d*m/bb)]));od;
 od;od;od;
 for i in [1..p-1]do
  gamma:=Product([0..p-1],j->z[j+1]^(Binomial(p-i,j)*(-1)^(p-i-j)mod p));pi:=Group([tau,gamma]);
  for d in DivisorsInt(m)do add(Group(Concatenation(GeneratorsOfGroup(pi),[hat^(m/d)])),"normal_cyclic",[i,d],p^(i+1)*d);od;
  if i>=2 and i<=p-2 then
   pprime:=Group([rho1,rho2,gamma]);
   for j in [1..Length(torus)]do s:=torus[j];add(Group(Concatenation(GeneratorsOfGroup(pprime),GeneratorsOfGroup(s))),"normal_elementary_type",[i,j],p^(i+1)*Size(s));od;
  fi;
 od;
 for aa in [1..Length(prime)]do for bb in [aa..Length(prime)]do
  h1:=prime[aa];h2:=prime[bb];
  for d in DivisorsInt(Gcd(h1.e,h2.e))do
   n1:=PreImage(h1.hom,Subgroup(h1.quotient,[h1.c^d]));n2:=PreImage(h2.hom,Subgroup(h2.quotient,[h2.c^d]));
   for r in Filtered([0..d-1],r->Gcd(r,d)=1)do
    if d=1 then inv:=0;else inv:=PowerModInt(r,-1,d);fi;
    if aa<>bb or r<=inv then
     gens:=Concatenation(List(GeneratorsOfGroup(n1),g->PSquareAxis(g,1,p)),List(GeneratorsOfGroup(n2),g->PSquareAxis(g,2,p)),[PSquareAxis(h1.lift,1,p)*PSquareAxis(h2.lift,2,p)^r]);
     add(Group(gens),"elementary_sylow",[aa,bb,d,r],Size(h1.group)*Size(h2.group)/d);
    fi;
   od;
  od;
 od;od;
 aug:=List([1..p-1],j->z[j]*z[p]^-1);
 for h1 in prime do for e in DivisorsInt(m)do
  lambda:=delta^(m/e);
  for d in DivisorsInt(Gcd(e,h1.e))do for r in Filtered([0..d-1],r->Gcd(r,d)=1)do
   gens:=Concatenation(aug,[lambda^d]);
   for h in GeneratorsOfGroup(h1.group)do
    chi:=Position(h1.powers,Image(h1.hom,h))-1;Add(gens,PSquareAxis(h,1,p)*lambda^(r*chi));
   od;
   add(Group(gens),"augmentation",[h1.index,e,d,r],p^(p-1)*Size(h1.group)*e/d);
  od;od;
 od;od;
 for result in quotients do for row in result.records do
  e:=row.modulus;
  for L in Filtered(locals,x->x.normalizer_index=e)do
   out:=L.outer;
   localgens:=Concatenation(List([1..p],j->List(GeneratorsOfGroup(L.group),g->PSquareLocal(g,j,p))));lifted:=[];
   for qu in GeneratorsOfGroup(row.group)do
    sigma:=[];exponents:=[];
    for j in [1..p]do u:=((j-1)*e+1)^qu;sigma[j]:=QuoInt(u-1,e)+1;exponents[j]:=(u-1)mod e;od;
    perm:=PermList(List([0..p^2-1],t->sigma[t mod p+1]+p*((QuoInt(t,p)+1)^(out^exponents[t mod p+1])-1)));
    Add(lifted,perm);
   od;
   add(Group(Concatenation(localgens,lifted)),"full_wreath",[L.index,e,row.top_index,row.kernel_order],Size(L.group)^p*row.order);
  od;
 od;od;
 for g in primitive.groups do add(g,"primitive",[],Size(g));od;
 return rec(complete:=true,status:="complete",prime:=p,degree:=p^2,groups:=groups,
  total:=Length(groups),counts:=counts,records:=records,quotients:=quotients,
  prime_inputs:=prime,simple_inputs:=locals,prime_provider:=prime[1].provider,
  primitive_provider:=primitive.provider,cpu_ms:=Runtime()-start);
end);
BindGlobal("PSquareCompactConstruction", function(arguments, computeParts, detailed)
    local result, parts, request, start, wall, assembling;
    start := Runtime();
    wall := NanosecondsSinceEpoch();
    request := PSquareRequest(arguments);
    result := PSquareConstruct(arguments, function(p, moduli, prime, locals, opts)
        parts := computeParts(p, moduli, prime, locals, opts);
        if not parts.complete then return parts; fi;
        return rec(complete := true, primitive := parts.primitive, quotients := []);
    end);
    if result.complete and request.prime <> 2 then
        assembling := NanosecondsSinceEpoch();
        PSquareCompactAssemble(result, parts, request.options, detailed);
        result.timing := parts.timing;
        result.timing.assembly_wall_ms := QuoInt(NanosecondsSinceEpoch()-assembling, 10^6);
        result.timing.total_wall_ms := QuoInt(NanosecondsSinceEpoch()-wall, 10^6);
        result.cpu_ms := Runtime()-start;
    fi;
    return result;
end);

BindGlobal("PrimeSquareConstruction", function(arg)
    return PSquareCompactConstruction(arg, PSquareSerialParts, true);
end);
BindGlobal("PSquareSerialListResult", function(arguments)
    local request, p, opts, provider;
    request := PSquareRequest(arguments);
    p := request.prime;
    opts := request.options;
    provider := "auto";
    if IsBound(opts.transitive_provider) then provider := opts.transitive_provider; fi;
    if not provider in ["auto", "catalogue", "theory"] then
        Error("transitive_provider must be auto, catalogue or theory");
    fi;
    if provider = "catalogue" then
        return rec(complete := false, status := "unavailable", prime := p, degree := p^2,
            reason := "serial PSquare constructs the target, with catalogue input only for primitive actions");
    fi;
    return PSquareCompactConstruction(arguments, PSquareSerialParts, false);
end);
BindGlobal("PrimeSquareTransitiveGroups",function(arg)
 local result;result:=PSquareSerialListResult(arg);
 if not result.complete then Error("Prime-square list declined: ",result.reason);fi;
 return result.groups;
end);
