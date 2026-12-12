# SPDX-License-Identifier: GPL-2.0-or-later
# Ideals of (Z/eZ)[x]/(x^p-1), with p coprime to e.
BindGlobal("PSquareCyclicMultiply",function(a,b,m)
 local p,c,i,j;
 p:=Length(a);c:=ListWithIdenticalEntries(p,0);
 for i in [1..p]do if a[i]<>0 then
  for j in [1..p]do if b[j]<>0 then
   c[1+((i+j-2)mod p)]:=(c[1+((i+j-2)mod p)]+a[i]*b[j])mod m;
  fi;od;
 fi;od;return c;
end);
BindGlobal("PSquareRingPlanCache",rec());
DeclareGlobalFunction("PSquareCyclicRingPlan");
InstallGlobalFunction(PSquareCyclicRingPlan,function(p,e)
 local key,components,power,ell,a,q,F,x,pol,fac,f,quotient,bez,coeff,v,
       idem,degree,i,n,square,cube,one,c,allcount,crt;
 key:=Concatenation(String(p),"_",String(e));
 if IsBound(PSquareRingPlanCache.(key))then return PSquareRingPlanCache.(key);fi;
 if Gcd(p,e)<>1 then Error("Cyclic ring plan requires coprime length and modulus");fi;
 components:=[];allcount:=1;
 for power in Collected(Filtered(FactorsInt(e),x->x>1))do
  ell:=power[1];a:=power[2];q:=ell^a;
  if q <> e then
   # Use the same factor order in the primary and composite plans.
   c := ShallowCopy(PSquareCyclicRingPlan(p, q).components[1]);
   c.crt := (e/q) * PowerModInt(e/q, -1, q) mod e;
   Add(components, c);
   allcount := allcount * (a+1)^c.number_factors;
   continue;
  fi;
  F:=GF(ell);x:=Indeterminate(F);pol:=x^p-One(x);fac:=Factors(pol);
  idem:=[];degree:=[];
  for f in fac do
   quotient:=QuotientRemainder(pol,f)[1];bez:=GcdRepresentation(quotient,f);
   coeff:=CoefficientsOfUnivariatePolynomial((quotient*bez[1])mod pol);
   v:=ListWithIdenticalEntries(p,0);v{[1..Length(coeff)]}:=List(coeff,Int);
   # Newton lifting of an idempotent: t -> 3t^2-2t^3 doubles precision.
   n:=1;
   while n<a do
    square:=PSquareCyclicMultiply(v,v,q);cube:=PSquareCyclicMultiply(square,v,q);
    v:=List([1..p],i->(3*square[i]-2*cube[i])mod q);n:=2*n;
   od;
   if PSquareCyclicMultiply(v,v,q)<>v then Error("Idempotent lifting failed");fi;
   Add(idem,v);Add(degree,DegreeOfLaurentPolynomial(f));
  od;
  one:=ListWithIdenticalEntries(p,0);one[1]:=1;
  if List(Sum(idem),x->x mod q)<>one then Error("Idempotents do not sum to one");fi;
  for i in [1..Length(idem)]do for n in [i+1..Length(idem)]do
   if not IsZero(PSquareCyclicMultiply(idem[i],idem[n],q))then Error("Idempotents are not orthogonal");fi;
  od;od;
  crt:=(e/q)*PowerModInt(e/q,-1,q)mod e;
  c:=rec(prime:=ell,exponent:=a,modulus:=q,idempotents:=idem,
   factor_degrees:=degree,number_factors:=Length(fac),crt:=crt);
  Add(components,c);allcount:=allcount*(a+1)^Length(fac);
 od;
 c:=rec(prime:=p,modulus:=e,components:=components,candidate_count:=allcount);
 PSquareRingPlanCache.(key):=c;return c;
end);
BindGlobal("PSquareCyclicRingLevels",function(plan)
 return Cartesian(List(plan.components,c->Tuples([0..c.exponent],c.number_factors)));
end);
BindGlobal("PSquareCyclicPrimaryOrder", function(component, levels)
    return component.prime ^ Sum([1..component.number_factors],
        i -> (component.exponent-levels[i])*component.factor_degrees[i]);
end);
BindGlobal("PSquareCyclicRingCode",function(plan,levels)
 local rows,expected,c,k,g,i,j,v;
 rows:=[];expected:=1;
 for k in [1..Length(plan.components)]do
  c:=plan.components[k];g:=ListWithIdenticalEntries(plan.prime,0);
  for i in [1..c.number_factors]do
   g:=g+c.prime^levels[k][i]*c.idempotents[i];
  od;
  expected:=expected*PSquareCyclicPrimaryOrder(c,levels[k]);
  g:=List(g,x->c.crt*x mod plan.modulus);
  if not IsZero(g)then
   for j in [0..plan.prime-1]do
    v:=List([1..plan.prime],i->g[1+((i-j-1)mod plan.prime)]);Add(rows,v);
   od;
  fi;
 od;
 return rec(rows:=rows,order:=expected,levels:=levels);
end);
