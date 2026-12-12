# SPDX-License-Identifier: GPL-2.0-or-later
# Assemble the three disjoint cases with the selected primitive provider.
BindGlobal("TwoPTheoryConstruction",function(arg)
 local p,opts,start,descriptors,pairs,pblocks,primitive,groups,primeProvider;
 if Length(arg)<1 or Length(arg)>2 then
  Error("usage: TwoPTheoryConstruction(p[,options])");fi;
 p:=arg[1];TwoPTheoryValidatePrime(p);opts:=rec();
 if Length(arg)=2 then
  if not IsRecord(arg[2])then Error("TwoP options must be a record");fi;
  opts:=ShallowCopy(arg[2]);fi;
 start:=Runtime();
 primeProvider:="theory";
 if p=2 then
  pairs:=rec(complete:=true,groups:=[Group((1,2,3,4)),Group((1,2)(3,4),(1,3)(2,4)),
   Group((1,2,3,4),(2,4))]);
  pblocks:=rec(groups:=[]);
  descriptors:=[];
  primeProvider:="degree four";
 else
  descriptors:=TwoPPrimeInputs(p,opts);
  if descriptors=fail then
   return rec(status:="unavailable",complete:=false,prime:=p,degree:=2*p,
    reason:="prime-degree catalogue unavailable",cpu_ms:=Runtime()-start);
  fi;
  if IsBound(descriptors[1].catalogue_provider)then primeProvider:=descriptors[1].catalogue_provider;fi;
  opts.primeGroups:=descriptors;
  pairs:=TwoPTheoryPairGroups(p,opts);
  if not IsBound(pairs.complete)or not pairs.complete then
   return rec(status:="declined",complete:=false,prime:=p,degree:=2*p,
    reason:="binary-kernel resource limit",details:=pairs,cpu_ms:=Runtime()-start);
  fi;
  pblocks:=TwoPTheoryPBlockGroups(p,opts);
 fi;
 primitive:=TwoPPrimitiveGroups(p,opts);
 if not primitive.complete then
  primitive.prime:=p;primitive.degree:=2*p;primitive.cpu_ms:=Runtime()-start;
  return primitive;
 fi;
 groups:=Concatenation(pairs.groups,pblocks.groups,primitive.groups);
 return rec(status:="complete",complete:=true,prime:=p,degree:=2*p,
  groups:=groups,counts:=rec(pairs:=Length(pairs.groups),
   pblocks_no_pairs:=Length(pblocks.groups),primitive:=Length(primitive.groups),
   total:=Length(groups)),pairs:=pairs,pblocks:=pblocks,primitive:=primitive,
  prime_groups:=descriptors,prime_provider:=primeProvider,cpu_ms:=Runtime()-start,
  method:="classified imprimitive actions and selected primitive provider");
end);

BindGlobal("TwoPTargetCatalogue",function(p,opts)
 local provider,groups;
 TwoPTheoryValidatePrime(p);
 provider:="auto";if IsBound(opts.transitive_provider)then provider:=opts.transitive_provider;fi;
 if not provider in ["auto","catalogue","theory"]then Error("transitive_provider must be auto, catalogue or theory");fi;
 if provider="theory"then return fail;fi;
 groups:=TwoPTransitiveCatalogue(2*p);
 if groups=fail and provider="catalogue"then Error("transitive catalogue unavailable");fi;
 return groups;
end);

BindGlobal("TwoPTransitiveGroups",function(arg)
 local opts,groups,result;
 if Length(arg)<1 or Length(arg)>2 then Error("usage: TwoPTransitiveGroups(p[,options])");fi;
 opts:=rec();if Length(arg)=2 then opts:=arg[2];fi;
 if not IsRecord(opts)then Error("TwoP options must be a record");fi;
 groups:=TwoPTargetCatalogue(arg[1],opts);
 if groups<>fail then return groups;fi;
 result:=CallFuncList(TwoPTheoryConstruction,arg);
 if not result.complete then
  Error("TwoP construction declined: inspect TwoPTheoryConstruction(p,options)");fi;
 return result.groups;
end);
