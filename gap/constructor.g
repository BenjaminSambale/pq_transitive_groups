# Dispatch transitive group construction for a pair of primes.

PQProgress := function(label,start)
  if IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose") then
    if start=fail then
      Print(label,"\n");
    else
      Print(label," (",Runtime()-start," ms)\n");
    fi;
  fi;
end;

PQPrimePair := function(p,q)
  if not (IsInt(p) and IsInt(q) and p>1 and q>1 and IsPrimeInt(p) and IsPrimeInt(q)) then
    Error("PQ needs two primes");
  fi;
  return SortedList([p,q]);
end;

PQRequireSerialPackage := function(name,entry,relativePath)
  local path;
  if IsBoundGlobal(entry) then return; fi;
  if IsEmpty(PackageInfo(name)) then
    path := Filename(PQRepositoryDirectory,relativePath);
    if IsExistingFile(Concatenation(path,"/PackageInfo.g")) then
      SetPackagePath(name,path);
    fi;
  fi;
  if LoadPackage(name)<>true or not IsBoundGlobal(entry) then
    Error("the serial ",name," package must provide ",entry);
  fi;
end;

PQSerialOptions := function(opts)
  local result;
  result := ShallowCopy(opts);
  result.transitive_provider := "theory";
  if not IsBound(result.prime_provider) or result.prime_provider in ["auto","catalogue"] then
    result.prime_provider := "primgrp";
  fi;
  if not IsBound(result.primitive_provider) then result.primitive_provider := "catalogue"; fi;
  return result;
end;

PQTwoPGroups := function(q,opts)
  PQRequireSerialPackage("TwoP","TwoPTransitiveGroups","pkg/twop");
  return ValueGlobal("TwoPTransitiveGroups")(q,PQSerialOptions(opts));
end;

PQSquareGroups := function(p,opts,indexed)
  local result;
  opts := PQSerialOptions(opts);
  if indexed then
    PQRequireSerialPackage("PSquare","PrimeSquareTransitiveGroupIndex","pkg/psquare");
    result := ValueGlobal("PrimeSquareTransitiveGroupIndex")(p,opts);
    if not result.complete then Error("Prime-square index declined: ",result.reason); fi;
    return result;
  fi;
  PQRequireSerialPackage("PSquare","PrimeSquareTransitiveGroups","pkg/psquare");
  return ValueGlobal("PrimeSquareTransitiveGroups")(p,opts);
end;

PQGroupIndex := function(total,groupAt)
  return rec(complete:=true,total:=total,group_at:=function(i)
    if not IsPosInt(i) or i>total then Error("PQ representative number is out of range"); fi;
    return groupAt(i);
  end);
end;

# Theorem 8(J1): discard the product-action subgroups before constructing coset actions.
PQTrivialKernelGroups := function(p,q)
  local groups,h,k,subgroups,normalizer,reps,u,g,terminal,ep,data,excluded,
        aut, s, candidates, hindex, trace, phase, selectMs, subgroupMs,
        quotientMs, orbitMs, actionMs, rawCount, repCount, primeDegreeOrders;
  groups:=[];
  primeDegreeOrders:=Set(List(PQPrimeDegreeGroups(p),Size));
  hindex:=0;
  for h in PQPrimeDegreeGroups(q) do
    hindex:=hindex+1;
    trace:=IsBoundGlobal("PQVerbose") and ValueGlobal("PQVerbose");
    phase:=Runtime();
    if q>=7 and 2*Size(h)>=Factorial(q) then
      if trace then Print("PQTRACE trivial-skip ",p," ",q," ",hindex,
                          " order-bound ",Runtime()-phase," ms\n"); fi;
      continue;
    fi;
    selectMs:=0; subgroupMs:=0; quotientMs:=0; orbitMs:=0; actionMs:=0;
    phase:=Runtime();
    k:=Stabilizer(h,1);
    selectMs:=selectMs+Runtime()-phase;
    if Size(k) mod p<>0 then
      if trace then Print("PQTRACE trivial-skip ",p," ",q," ",hindex,
                          " stabilizer-order ",selectMs," ms\n"); fi;
      continue;
    fi;
    # If K is simple, any index-p subgroup gives a faithful transitive
    # action of K in prime degree p. Such an action is primitive, so its
    # order must occur in the official degree-p primitive list.
    phase:=Runtime();
    if IsSimpleGroup(k) and not Size(k) in primeDegreeOrders then
      if trace then Print("PQTRACE trivial-skip ",p," ",q," ",hindex,
                          " simple-order ",Runtime()-phase," ms\n"); fi;
      continue;
    fi;
    phase:=Runtime();
    terminal:=TrivialSubgroup(k);
    if p=3 then
      # Any homomorphism to the solvable group S3 kills the perfect residual.
      terminal:=Last(DerivedSeries(k));
    elif Size(k)>Factorial(p) then
      s:=Socle(k);
      if Size(s)>Factorial(p) and IsSimpleGroup(s) then terminal:=s; fi;
    fi;
    if Size(terminal)>1 then
      ep:=NaturalHomomorphismByNormalSubgroup(k,terminal);
      if Size(Image(ep)) mod p<>0 then
        if trace then Print("PQTRACE trivial-skip ",p," ",q," ",hindex,
                            " quotient-order ",Runtime()-phase," ms\n"); fi;
        continue;
      fi;
      subgroups:=List(Filtered(LowIndexSubgroups(Image(ep),p),
        u->Index(Image(ep),u)=p),u->PreImage(ep,u));
    else
      subgroups:=Filtered(LowIndexSubgroups(k,p),u->Index(k,u)=p);
    fi;
    subgroupMs:=Runtime()-phase;
    rawCount:=Length(subgroups);
    if not IsEmpty(subgroups) then
      phase:=Runtime();
      data:=PQPrimeSocleQuotient(h);
      if data.degree mod p=0 then
        excluded:=Intersection(k,Group(Concatenation(GeneratorsOfGroup(data.socle),
          [data.lift^p])));
        subgroups:=Filtered(subgroups,u->u<>excluded);
      fi;
      quotientMs:=Runtime()-phase;
    fi;
    phase:=Runtime();
    reps:=[];
    if [p,q] in [[3,7],[5,11]] and Length(subgroups)>1 then
      # The only possible nonunique p-systems in J1 are the simple exceptions.
      # Use the full automorphism group, as in Theorem 11.
      aut:=AutomorphismGroup(h);
      for u in subgroups do
        if not ForAny(reps,v->ForAny(Orbit(aut,v,OnPoints),w->IsConjugate(h,w,u))) then
          Add(reps,u);
        fi;
      od;
    elif Length(subgroups)>1 then
      normalizer:=Stabilizer(Normalizer(SymmetricGroup(q),h),1);
      for u in subgroups do
        if not ForAny(reps,v->IsConjugate(normalizer,v,u)) then Add(reps,u); fi;
      od;
    else
      reps:=subgroups;
    fi;
    orbitMs:=Runtime()-phase;
    repCount:=Length(reps);
    phase:=Runtime();
    for u in reps do
      if not IsTrivial(Core(h,u)) then Error("unexpected nonfaithful coset action"); fi;
      g:=Action(h,RightCosets(h,u),OnRight);
      SetSize(g,Size(h));
      Add(groups,g);
    od;
    actionMs:=Runtime()-phase;
    if trace then
      Print("PQTRACE trivial ",p," ",q," i ",hindex,
            " select ",selectMs," subgroup ",subgroupMs,
            " quotient ",quotientMs," orbit ",orbitMs," action ",actionMs,
            " raw ",rawCount," reps ",repCount," ms\n");
    fi;
  od;
  return groups;
end;

PQConstructFamilyCandidates := function(p,q)
  local n, groups, h, s, m, localData, simpleSocles, sections, e,
        prim, pair, start, newgroups, topIndex, sectionStart;
  pair := PQPrimePair(p,q);
  p := pair[1]; q := pair[2];
  if p=q then return PQSquareGroups(p,rec(),false); fi;
  if p=2 then return PQTwoPGroups(q,rec()); fi;
  n := p*q;
  if not PrimitiveGroupsAvailable(n) then
    Error("PrimGrp has no complete primitive list in degree ",n);
  fi;
  prim := List([1..NrPrimitiveGroups(n)],i->PrimitiveGroup(n,i));
  groups := ShallowCopy(prim);

  # Both block systems: the Goursat product-action family.
  start := Runtime();
  newgroups := PQProductActionGroups(p,q);
  Append(groups,newgroups);
  PQProgress(Concatenation("product action: ",String(Length(newgroups)),
                           " classes"),start);

  # One selected system of blocks. Cyclic local socles are affine; the
  # remaining local socles are nonabelian simple.
  for pair in [[p,q],[q,p]] do
    s := pair[1];
    m := pair[2];
    simpleSocles := List(PQNonabelianLocalSocles(s),l->PQSimpleSocleData(s,m,l));
    topIndex:=0;
    for h in PQPrimeDegreeGroups(m) do
      topIndex:=topIndex+1;
      start := Runtime();
      sections := [];
      sectionStart:=Runtime();
      sections[s-1] := PQSectionData(s-1,h);
      PQProgress(Concatenation("section data ",String(s)," x ",String(m),
          " top ",String(topIndex)," e ",String(s-1)),sectionStart);
      newgroups := PQAffineBlockGroups(s,m,h,sections[s-1]);
      Append(groups,newgroups);
      PQProgress(Concatenation("affine blocks ",String(s)," x ",String(m),
          " top order ",String(Size(h)),": ",String(Length(newgroups)),
          " classes"),start);
      for localData in simpleSocles do
        start := Runtime();
        e := localData.exponent;
        if not IsBound(sections[e]) then
          sectionStart:=Runtime();
          sections[e] := PQSectionData(e,h);
          PQProgress(Concatenation("section data ",String(s)," x ",String(m),
              " top ",String(topIndex)," e ",String(e)),sectionStart);
        fi;
        newgroups := PQSimpleBlockGroups(s,m,localData,sections[e]);
        Append(groups,newgroups);
        PQProgress(Concatenation("simple blocks ",String(s)," x ",
          String(m)," top order ",String(Size(h)),": ",
          String(Length(newgroups))," classes"),start);
      od;
    od;
  od;

  # Faithful actions induced from index-p subgroups in point stabilizers.
  start := Runtime();
  newgroups := PQTrivialKernelGroups(p,q);
  Append(groups,newgroups);
  PQProgress(Concatenation("trivial block kernel: ",String(Length(newgroups)),
                           " classes"),start);

  PQProgress(Concatenation("family class total: ",String(Length(groups))),fail);
  return groups;
end;

PQTransitiveGroupCandidates := function(p,q)
  return PQConstructFamilyCandidates(p,q);
end;

PQConstructGroups := function(pair,opts,indexed)
  local p, q, groups;
  p := pair[1]; q := pair[2];
  if p=q then return PQSquareGroups(p,opts,indexed); fi;
  if p=2 then
    groups := PQTwoPGroups(q,opts);
  else
    groups := PQConstructFamilyCandidates(p,q);
    SortBy(groups,Size);
  fi;
  if indexed then return PQGroupIndex(Length(groups),i->groups[i]); fi;
  return groups;
end;

# Force construction and report the time, including the parameter orbit calculations.
PQConstruction := function(p,q)
  local pair, start, groups, provider;
  pair := PQPrimePair(p,q);
  start := Runtime();
  provider := "PQ";
  if p=q then
    provider := "PrimeSquare";
  elif pair[1]=2 then
    provider := "TwoP";
  fi;
  groups := PQConstructGroups(pair,rec(transitive_provider:="theory"),false);
  return rec(groups := groups, candidates := Length(groups),
    constructionMs := Runtime()-start, conjugacyMs := 0, provider := provider);
end;

# Construct all representatives using the official primitive group inputs.
PQTransitiveGroups := function(arg)
  local pair, opts, provider, indexed;
  if Length(arg)<2 or Length(arg)>3 then
    Error("usage: PQTransitiveGroups(p,q[,options])");
  fi;
  pair := PQPrimePair(arg[1],arg[2]);
  opts := rec();
  if Length(arg)=3 then
    if not IsRecord(arg[3]) then Error("PQ options must be a record"); fi;
    opts := ShallowCopy(arg[3]);
  fi;
  provider := "auto";
  if IsBound(opts.transitive_provider) then provider := opts.transitive_provider; fi;
  if not provider in ["auto","theory"] then
    Error("PQ constructs the target degree, use TransGrp separately for catalogue lookup");
  fi;
  indexed := false;
  if IsBound(opts.indexed) then
    indexed := opts.indexed;
    if not indexed in [true,false] then Error("indexed must be true or false"); fi;
    Unbind(opts.indexed);
  fi;
  return PQConstructGroups(pair,opts,indexed);
end;
