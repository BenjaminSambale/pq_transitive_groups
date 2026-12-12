# SPDX-License-Identifier: GPL-2.0-or-later
BindGlobal("PSquareAxis",function(g,axis,p)
 if axis=1 then return PermList(List([0..p^2-1],t->(t mod p+1)^g+p*QuoInt(t,p)));
 else return PermList(List([0..p^2-1],t->t mod p+p*((QuoInt(t,p)+1)^g-1)+1));fi;
end);
BindGlobal("PSquareLocal",function(g,j,p)
 return PermList(List([0..p^2-1],function(t)
  if t mod p=j-1 then return j+p*((QuoInt(t,p)+1)^g-1);fi;return t+1;
 end));
end);
BindGlobal("PSquareInvolutoryUnits",function(t)
 local collected,power,q,roots,res,modulus,next,a,b;
 if t=1 then return [0];fi;res:=[0];modulus:=1;
 for power in Collected(FactorsInt(t))do
  q:=power[1]^power[2];
  if power[1]<>2 then roots:=[1,q-1];
  elif power[2]=1 then roots:=[1];elif power[2]=2 then roots:=[1,3];
  else roots:=[1,q-1,q/2-1,q/2+1];fi;
  next:=[];for a in res do for b in roots do Add(next,ChineseRem([modulus,q],[a,b])mod(modulus*q));od;od;
  res:=next;modulus:=modulus*q;
 od;return Set(res);
end);

BindGlobal("PSquareBundledPrimitiveCatalogue", function(degree)
    local filename, rows, groups, i, row, group, havePrimGrp;
    filename := Filename(DirectoriesPackageLibrary("PSquare", "data/primgrp"),
        Concatenation("degree_", String(degree), ".g.gz"));
    if filename = fail then return fail; fi;
    havePrimGrp := LoadPackage("primgrp") = true;
    rows := ReadAsFunction(filename)();
    if havePrimGrp and Length(rows) <> NrPrimitiveGroups(degree) then
        Error("PSquare: incomplete bundled primitive catalogue");
    fi;
    groups := [];
    for i in [1..Length(rows)] do
        row := rows[i];
        if row.degree <> degree or row.id <> i then
            Error("PSquare: incorrect bundled primitive catalogue index");
        fi;
        if row.generators = "Alt" then
            group := AlternatingGroup(degree);
        elif row.generators = "Sym" then
            group := SymmetricGroup(degree);
        else
            group := GroupByGenerators(row.generators, ());
        fi;
        SetSize(group, row.size);
        SetTransitivity(group, row.transitivity);
        SetIsSimpleGroup(group, IsOddInt(row.SimpleSolvable));
        SetIsSolvableGroup(group, row.SimpleSolvable >= 2);
        if IsBound(row.name) and not IsEmpty(row.name) then SetName(group, row.name); fi;
        if havePrimGrp then
            SetPrimitiveIdentification(group, i);
            SetONanScottType(group, row.ONanScottType);
            SetSocleTypePrimitiveGroup(group, rec(series := row.SocleType[1],
                parameter := row.SocleType[2], width := row.SocleType[3]));
        fi;
        Add(groups, group);
    od;
    return groups;
end);

BindGlobal("PSquarePrimitiveGroups",function(p,locals,opts)
 local provider,groups,source,rows,gl,F,lines,subgroups,H,irreducible,points,M,gens,v,
       affine,simple,d,a,t,u,w,delta,classes,L,e,out,N,normalgens,swap,G,model;
 provider:="auto";if IsBound(opts.primitive_provider)then provider:=opts.primitive_provider;fi;
 if not provider in ["auto","catalogue","theory"]then Error("primitive_provider must be auto, catalogue or theory");fi;
 groups:=fail;
 if provider<>"theory"then
  source:="PrimGrp bundled generator data";groups:=PSquareBundledPrimitiveCatalogue(p^2);
  if groups=fail then source:="PrimGrp complete primitive provider";groups:=PSquarePrimitiveCatalogue(p^2);fi;
 fi;
 if groups<>fail then
  return rec(complete:=true,groups:=groups,count:=Length(groups),provider:=source);
 fi;
 if provider="catalogue"then return rec(complete:=false,status:="unavailable",reason:="primitive catalogue unavailable");fi;
 if p=2 then
  return rec(complete:=true,groups:=[AlternatingGroup(4),SymmetricGroup(4)],count:=2,
   provider:="natural A4 and S4");
 fi;
 gl:=GL(2,p);
 if IsBound(opts.max_linear_order)and Size(gl)>opts.max_linear_order then
  return rec(complete:=false,status:="resource_guard",reason:="GL(2,p) order exceeds max_linear_order",order:=Size(gl));fi;
 F:=GF(p);lines:=Concatenation(List(Elements(F),a->[One(F),a]),[[Zero(F),One(F)]]);
 subgroups:=List(ConjugacyClassesSubgroups(gl),Representative);groups:=[];
 points:=List([0..p^2-1],i->[i mod p,QuoInt(i,p)]*One(F));
 for H in subgroups do
  irreducible:=not ForAny(lines,v->ForAll(GeneratorsOfGroup(H),function(m)
   local image;image:=v*m;if image[1]<>Zero(F)then image:=image/image[1];else image:=image/image[2];fi;return image=v;
  end));
  if not irreducible then continue;fi;
  gens:=List(GeneratorsOfGroup(H),m->PermList(List(points,v->1+Int((v*m)[1])+p*Int((v*m)[2]))));
  Add(gens,PermList(List(points,v->1+((Int(v[1])+1)mod p)+p*Int(v[2]))));
  Add(gens,PermList(List(points,v->1+Int(v[1])+p*((Int(v[2])+1)mod p))));
  G:=Group(gens,());SetSize(G,p^2*Size(H));Add(groups,G);
 od;
 # Nonaffine product actions: lift the complete cyclic quotient parameters.
 swap:=PermList(List([0..p^2-1],i->1+QuoInt(i,p)+p*(i mod p)));
 for simple in locals do
  L:=simple.group;if IsAbelian(L)then continue;fi;e:=simple.normalizer_index;out:=simple.outer;
  for d in DivisorsInt(e)do
   a:=out^(e/d);
   for t in DivisorsInt(d)do for u in PSquareInvolutoryUnits(t)do
    normalgens:=Concatenation(List(GeneratorsOfGroup(L),g->PSquareAxis(g,1,p)),List(GeneratorsOfGroup(L),g->PSquareAxis(g,2,p)),[PSquareAxis(a^t,1,p),PSquareAxis(a^t,2,p),PSquareAxis(a,1,p)*PSquareAxis(a^u,2,p)]);
    delta:=Gcd(t,u-1)*Gcd(t,u+1)/t;classes:=[0];if delta=2 then Add(classes,t/Gcd(t,u-1));fi;
    for w in classes do
     G:=Group(Concatenation(normalgens,[PSquareAxis(a^w,2,p)*swap]),());SetSize(G,2*(Size(L)*d)^2/t);Add(groups,G);
    od;
   od;od;
  od;
 od;
 Add(groups,AlternatingGroup(p^2));Add(groups,SymmetricGroup(p^2));
 if p=3 then
  model:=PSquareProjectiveModel(2,8);Add(groups,model.socle);
  Add(groups,ClosureGroup(model.socle,model.frobenius));
 elif p=11 then Add(groups,PSquareProjectiveModel(5,3).socle);fi;
 return rec(complete:=true,groups:=groups,count:=Length(groups),provider:="GL2 irreducibles, product actions, classified almost-simple actions");
end);
