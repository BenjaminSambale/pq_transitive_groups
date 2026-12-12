# Theory constructors use ordinary GAP groups, with no Hulpke overrides.
BindGlobal("PSquareProjectiveCache",rec());
BindGlobal("PSquarePrimeCache",rec());

BindGlobal("PSquareValidatePrime",function(p)
 if not IsInt(p)or p<2 or not IsPrimeInt(p)then Error("PSquare requires a prime p");fi;
 return true;
end);

BindGlobal("PSquarePrimitiveCatalogue", function(degree)
    if LoadPackage("primgrp") = true and PrimitiveGroupsAvailable(degree) then
        return AllPrimitiveGroups(NrMovedPoints, degree);
    fi;
    return fail;
end);

BindGlobal("PSquareProjectiveKey",function(model,row)
 local v,pos,z;
 v:=ShallowCopy(row);pos:=PositionProperty(v,x->not IsZero(x));
 if pos=fail then Error("A projective vector must be nonzero");fi;
 z:=v[pos]^-1;v:=List(v,x->x*z);
 return List(v,x->Position(model.elements,x));
end);

BindGlobal("PSquareProjectivePermutation",function(model,matrix)
 local images,v,key;
 images:=[];
 for v in model.points do
  key:=PSquareProjectiveKey(model,v*matrix);
  Add(images,LookupDictionary(model.point_index,key));
 od;
 if fail in images then Error("Projective matrix action left the point set");fi;
 return PermList(images);
end);

BindGlobal("PSquareProjectiveModel",function(n,q)
 local key,field,elements,ell,a,points,i,tail,v,model,dictionary,
       matgroup,matgens,pointgens,dualgens,images,group,order,first;
 key:=Concatenation(String(n),"_",String(q));
 if IsBound(PSquareProjectiveCache.(key))then return PSquareProjectiveCache.(key);fi;
 if n<2 or q<2 or not IsPrimePowerInt(q)then Error("Invalid projective parameters");fi;
 ell:=SmallestRootInt(q);a:=LogInt(q,ell);field:=GF(q);elements:=Elements(field);
 points:=[];
 for i in [1..n]do
  for tail in Tuples(elements,n-i)do
   v:=Concatenation(ListWithIdenticalEntries(i-1,Zero(field)),[One(field)],tail);
   Add(points,v);
  od;
 od;
 model:=rec(n:=n,q:=q,field:=field,elements:=elements,points:=points,
   characteristic:=ell,field_exponent:=a,degree:=Length(points));
 dictionary:=NewDictionary([],true);
 for i in [1..Length(points)]do AddDictionary(dictionary,PSquareProjectiveKey(model,points[i]),i);od;
 model.point_index:=dictionary;
 matgroup:=SL(n,q);matgens:=GeneratorsOfGroup(matgroup);
 pointgens:=List(matgens,m->PSquareProjectivePermutation(model,m));
 dualgens:=List(matgens,m->PSquareProjectivePermutation(model,TransposedMat(m^-1)));
 group:=Group(pointgens,());
 order:=q^(n*(n-1)/2)*Product([2..n],i->q^i-1)/Gcd(n,q-1);
 if Size(group)<>order then Error("Projective special linear group order failed");fi;
 images:=List(points,v->LookupDictionary(dictionary,PSquareProjectiveKey(model,List(v,x->x^ell))));
 model.socle:=group;model.matrix_group:=matgroup;model.matrix_generators:=matgens;
 model.point_generators:=pointgens;model.dual_generators:=dualgens;
 model.frobenius:=PermList(images);
 if Order(model.frobenius)<>a then Error("Projective field automorphism order failed");fi;
 PSquareProjectiveCache.(key):=model;return model;
end);

BindGlobal("PSquareProjectiveParameters",function(p)
 local q,n,v,answer,f,ell,a;
 answer:=[];
 for q in [2..p-1]do
  if not IsPrimePowerInt(q)then continue;fi;
  n:=2;v:=q+1;
  while v<=p do
   if v=p and IsPrimeInt(n)and not [n,q]in [[2,2],[2,4]]then
    ell:=SmallestRootInt(q);a:=LogInt(q,ell);
    Add(answer,rec(n:=n,q:=q,characteristic:=ell,field_exponent:=a));
   fi;
   n:=n+1;v:=v*q+1;
  od;
 od;
 return answer;
end);

BindGlobal("PSquarePrimeGroups",function(p)
 local key,answer,c,mu,r,d,H,S,a,par,model,point,dual,
       quotient_generator,desc,seed;
 PSquareValidatePrime(p);
 if p=2 then return [rec(group:=SymmetricGroup(2),socle:=SymmetricGroup(2),
  simple_socle:=SymmetricGroup(2),family:="affine",quotient_order:=1,
  quotient_generator:=())];fi;
 key:=String(p);if IsBound(PSquarePrimeCache.(key))then return PSquarePrimeCache.(key);fi;
 answer:=[];c:=PermList(Concatenation([2..p],[1]));S:=Group(c);
 r:=Int(Z(p));mu:=PermList(List([0..p-1],i->(r*i)mod p+1));
 if Order(mu)<>p-1 then Error("Prime affine multiplier is not primitive");fi;
 for d in DivisorsInt(p-1)do
  a:=mu^((p-1)/d);H:=Group(c,a);
  Add(answer,rec(group:=H,socle:=S,simple_socle:=S,family:="affine",
   quotient_order:=d,quotient_generator:=a,prime:=p));
 od;
 if p>=5 then
  S:=AlternatingGroup(p);
  Add(answer,rec(group:=S,socle:=S,simple_socle:=S,family:="alternating",
   quotient_order:=1,quotient_generator:=(),prime:=p));
  Add(answer,rec(group:=SymmetricGroup(p),socle:=S,simple_socle:=S,
   family:="symmetric",quotient_order:=2,quotient_generator:=(1,2),prime:=p));
 fi;
 for par in PSquareProjectiveParameters(p)do
  model:=PSquareProjectiveModel(par.n,par.q);S:=model.socle;
  for d in DivisorsInt(par.field_exponent)do
   a:=model.frobenius^(par.field_exponent/d);
   point:=Concatenation(model.point_generators,[a]);dual:=Concatenation(model.dual_generators,[a]);
   H:=Group(point,());
   if Size(H)<>Size(S)*d then Error("Semilinear prime group order failed");fi;
   Add(answer,rec(group:=H,socle:=S,simple_socle:=S,family:="projective",
    quotient_order:=d,quotient_generator:=a,n:=par.n,q:=par.q,
    characteristic:=par.characteristic,field_exponent:=par.field_exponent,
    point_generators:=point,dual_generators:=dual,projective_model:=model,prime:=p));
  od;
 od;
 if p=11 then
  if not IsBoundGlobal("PSquareSmallActions")then ReadPackage("PSquare","data/theory_small.g");fi;
  H:=Group(List(PSquareSmallActions.psl211,PermList),());
  Add(answer,rec(group:=H,socle:=H,simple_socle:=H,family:="psl211",
   quotient_order:=1,quotient_generator:=(),prime:=p));
  H:=MathieuGroup(11);
  Add(answer,rec(group:=H,socle:=H,simple_socle:=H,family:="m11",
   quotient_order:=1,quotient_generator:=(),prime:=p));
 fi;
 if p=23 then
  H:=MathieuGroup(23);
  Add(answer,rec(group:=H,socle:=H,simple_socle:=H,family:="m23",
   quotient_order:=1,quotient_generator:=(),prime:=p));
 fi;
 if not ForAll(answer,x->MovedPoints(x.group)=[1..p]and IsTransitive(x.group,[1..p]))then
  Error("A classified prime group has an invalid point action");fi;
 PSquarePrimeCache.(key):=answer;return answer;
end);

