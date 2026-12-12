# Theory constructors use ordinary GAP groups, with no Hulpke overrides.
BindGlobal("TwoPTheoryProjectiveCache",rec());
BindGlobal("TwoPTheoryPrimeCache",rec());

BindGlobal("TwoPTheoryValidatePrime",function(p)
 if not IsInt(p)or p<2 or not IsPrimeInt(p)then Error("TwoP requires a prime p");fi;
 return true;
end);

BindGlobal("TwoPTransitiveCatalogue", function(degree)
    if degree <= 48 and LoadPackage("transgrp") = true and TransitiveGroupsAvailable(degree) then
        return ValueGlobal("AllTransitiveGroups")(NrMovedPoints, degree);
    fi;
    return fail;
end);

BindGlobal("TwoPPrimitiveCatalogue", function(degree)
    if LoadPackage("primgrp") = true and PrimitiveGroupsAvailable(degree) then
        return AllPrimitiveGroups(NrMovedPoints, degree);
    fi;
    return fail;
end);

BindGlobal("TwoPTheoryProjectiveKey",function(model,row)
 local v,pos,z;
 v:=ShallowCopy(row);pos:=PositionProperty(v,x->not IsZero(x));
 if pos=fail then Error("A projective vector must be nonzero");fi;
 z:=v[pos]^-1;v:=List(v,x->x*z);
 return List(v,x->Position(model.elements,x));
end);

BindGlobal("TwoPTheoryProjectivePermutation",function(model,matrix)
 local images,v,key;
 images:=[];
 for v in model.points do
  key:=TwoPTheoryProjectiveKey(model,v*matrix);
  Add(images,LookupDictionary(model.point_index,key));
 od;
 if fail in images then Error("Projective matrix action left the point set");fi;
 return PermList(images);
end);

BindGlobal("TwoPTheoryProjectiveModel",function(n,q)
 local key,field,elements,ell,a,points,i,tail,v,model,dictionary,
       matgroup,matgens,pointgens,dualgens,images,group,order,first;
 key:=Concatenation(String(n),"_",String(q));
 if IsBound(TwoPTheoryProjectiveCache.(key))then return TwoPTheoryProjectiveCache.(key);fi;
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
 for i in [1..Length(points)]do AddDictionary(dictionary,TwoPTheoryProjectiveKey(model,points[i]),i);od;
 model.point_index:=dictionary;
 matgroup:=SL(n,q);matgens:=GeneratorsOfGroup(matgroup);
 pointgens:=List(matgens,m->TwoPTheoryProjectivePermutation(model,m));
 dualgens:=List(matgens,m->TwoPTheoryProjectivePermutation(model,TransposedMat(m^-1)));
 group:=Group(pointgens,());
 order:=q^(n*(n-1)/2)*Product([2..n],i->q^i-1)/Gcd(n,q-1);
 if Size(group)<>order then Error("Projective special linear group order failed");fi;
 images:=List(points,v->LookupDictionary(dictionary,TwoPTheoryProjectiveKey(model,List(v,x->x^ell))));
 model.socle:=group;model.matrix_group:=matgroup;model.matrix_generators:=matgens;
 model.point_generators:=pointgens;model.dual_generators:=dualgens;
 model.frobenius:=PermList(images);
 if Order(model.frobenius)<>a then Error("Projective field automorphism order failed");fi;
 TwoPTheoryProjectiveCache.(key):=model;return model;
end);

BindGlobal("TwoPTheoryProjectiveParameters",function(p)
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

BindGlobal("TwoPTheoryPrimeGroups",function(p)
 local key,answer,c,mu,r,d,H,S,a,par,model,point,dual,
       quotient_generator,desc,seed;
 TwoPTheoryValidatePrime(p);
 if p=2 then return [rec(group:=SymmetricGroup(2),socle:=SymmetricGroup(2),
  simple_socle:=SymmetricGroup(2),family:="affine",quotient_order:=1,
  quotient_generator:=())];fi;
 key:=String(p);if IsBound(TwoPTheoryPrimeCache.(key))then return TwoPTheoryPrimeCache.(key);fi;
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
 for par in TwoPTheoryProjectiveParameters(p)do
  model:=TwoPTheoryProjectiveModel(par.n,par.q);S:=model.socle;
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
  if not IsBoundGlobal("TwoPTheorySmallActions")then ReadPackage("TwoP","data/theory_small.g");fi;
  H:=Group(List(ValueGlobal("TwoPTheorySmallActions").psl211,PermList),());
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
 TwoPTheoryPrimeCache.(key):=answer;return answer;
end);

BindGlobal("TwoPPrimeInputs", function(p, opts)
    local provider, source, catalogue, models, answer, H, S, index, hom, Q, lift, row, model, field,
        factorial, order;
    TwoPTheoryValidatePrime(p);
    provider := "auto";
    if IsBound(opts.prime_provider) then provider := opts.prime_provider; fi;
    if not provider in ["auto", "catalogue", "primgrp", "theory"] then
        Error("prime_provider must be auto, catalogue, primgrp or theory");
    fi;
    if provider = "theory" then return TwoPTheoryPrimeGroups(p); fi;
    source := "TransGrp";
    catalogue := fail;
    if provider <> "primgrp" then catalogue := TwoPTransitiveCatalogue(p); fi;
    if catalogue = fail then
        # A transitive group of prime degree is primitive.
        catalogue := TwoPPrimitiveCatalogue(p);
        source := "PrimGrp";
    fi;
    if catalogue = fail then
        if provider in ["catalogue", "primgrp"] then return fail; fi;
        return TwoPTheoryPrimeGroups(p);
    fi;

    models := List(TwoPTheoryProjectiveParameters(p), x -> TwoPTheoryProjectiveModel(x.n, x.q));
    answer := [];
    factorial := Factorial(p);
    for H in catalogue do
        order := Size(H);
        lift := ();
        if p >= 5 and order in [factorial/2, factorial] then
            S := H;
            if order = factorial then
                S := AlternatingGroup(p);
                lift := (1,2);
            fi;
        else
            S := Socle(H);
            index := order/Size(S);
            if index > 1 then
                hom := NaturalHomomorphismByNormalSubgroup(H, S);
                Q := Image(hom, H);
                lift := PreImagesRepresentative(hom, First(Elements(Q), q -> Order(q) = index));
            fi;
        fi;
        index := order/Size(S);
        row := rec(group := H, socle := S, simple_socle := S, prime := p,
            quotient_order := index, quotient_generator := lift, catalogue_provider := source);
        if IsSolvableGroup(H) then
            row.family := "affine";
        elif order = factorial/2 then
            row.family := "alternating";
        elif order = factorial then
            row.family := "symmetric";
        elif p = 11 and Size(H) = 660 then
            row.family := "psl211";
        elif p = 11 and Size(H) = 7920 then
            row.family := "m11";
        elif p = 23 and Size(H) = 10200960 then
            row.family := "m23";
        else
            # The projective model supplies the corresponding point and dual actions.
            model := First(models, m -> Size(m.socle) = Size(S) and m.field_exponent mod index = 0);
            if model = fail then Error("Could not identify a prime-degree catalogue group"); fi;
            field := model.frobenius^(model.field_exponent/index);
            row.family := "projective";
            row.n := model.n;
            row.q := model.q;
            row.characteristic := model.characteristic;
            row.field_exponent := model.field_exponent;
            row.point_generators := Concatenation(model.point_generators, [field]);
            row.dual_generators := Concatenation(model.dual_generators, [field]);
            row.projective_model := model;
        fi;
        Add(answer, row);
    od;
    return answer;
end);

BindGlobal("TwoPTheoryPrimitiveGroups",function(p)
 local n,q,answer,model,a,d,r,diag,matrix,field,s,group,rows,actions;
 TwoPTheoryValidatePrime(p);n:=2*p;answer:=[AlternatingGroup(n),SymmetricGroup(n)];
 if p=2 then return rec(groups:=answer,count:=2,source:="natural A4 and S4");fi;
 q:=n-1;
 if IsPrimePowerInt(q)then
  model:=TwoPTheoryProjectiveModel(2,q);s:=model.socle;a:=model.field_exponent;
  matrix:=DiagonalMat([Z(q),One(GF(q))]);diag:=TwoPTheoryProjectivePermutation(model,matrix);
  field:=model.frobenius;
  for d in DivisorsInt(a)do
   Add(answer,Group(Concatenation(model.point_generators,[field^d]),()));
   for r in [0..d-1]do
    if (2*r)mod d=0 then
     group:=Group(Concatenation(model.point_generators,[field^d,diag*field^r]),());
     Add(answer,group);
    fi;
   od;
  od;
 fi;
 if p=5 then
  rows:=Combinations([1..5],2);
  Add(answer,Action(AlternatingGroup(5),rows,OnSets));
  Add(answer,Action(SymmetricGroup(5),rows,OnSets));
 fi;
 if p=11 then
  if not IsBoundGlobal("TwoPTheorySmallActions")then ReadPackage("TwoP","data/theory_small.g");fi;
  actions:=ValueGlobal("TwoPTheorySmallActions");
  for rows in [actions.m22,actions.autm22]do
   Add(answer,Group(List(rows,PermList),()));
  od;
 fi;
 if not ForAll(answer,g->MovedPoints(g)=[1..n]and IsTransitive(g,[1..n]))then
  Error("An explicit primitive action has the wrong degree");fi;
 return rec(groups:=answer,count:=Length(answer),source:="classified primitive actions constructed by generators");
end);

BindGlobal("TwoPPrimitiveGroups", function(p, opts)
    local provider, groups, result;
    TwoPTheoryValidatePrime(p);
    provider := "auto";
    if IsBound(opts.primitive_provider) then provider := opts.primitive_provider; fi;
    if not provider in ["auto", "catalogue", "theory"] then
        Error("primitive_provider must be auto, catalogue or theory");
    fi;
    groups := fail;
    if provider <> "theory" then groups := TwoPPrimitiveCatalogue(2*p); fi;
    if groups <> fail then
        return rec(complete := true, groups := groups, count := Length(groups),
            provider := "catalogue", source := "PrimGrp primitive permutation groups");
    fi;
    if provider = "catalogue" then
        return rec(complete := false, status := "unavailable", reason := "primitive catalogue unavailable");
    fi;
    result := TwoPTheoryPrimitiveGroups(p);
    result.complete := true;
    result.provider := "theory";
    return result;
end);
