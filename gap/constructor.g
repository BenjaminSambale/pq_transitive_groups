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
    path := Filename(PQWorkspaceDirectory,relativePath);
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
  PQRequireSerialPackage("TwoP","TwoPTransitiveGroups","twop_package/pkg/twop");
  return ValueGlobal("TwoPTransitiveGroups")(q,PQSerialOptions(opts));
end;

PQSquareGroups := function(p,opts,indexed)
  local result;
  opts := PQSerialOptions(opts);
  if indexed then
    PQRequireSerialPackage("PSquare","PrimeSquareTransitiveGroupIndex","psquare_package/pkg/psquare");
    result := ValueGlobal("PrimeSquareTransitiveGroupIndex")(p,opts);
    if not result.complete then Error("Prime-square index declined: ",result.reason); fi;
    return result;
  fi;
  PQRequireSerialPackage("PSquare","PrimeSquareTransitiveGroups","psquare_package/pkg/psquare");
  return ValueGlobal("PrimeSquareTransitiveGroups")(p,opts);
end;

PQGroupIndex := function(total,groupAt)
  return rec(complete:=true,total:=total,group_at:=function(i)
    if not IsPosInt(i) or i>total then Error("PQ representative number is out of range"); fi;
    return groupAt(i);
  end);
end;

PQTrivialKernelGroups := function(p,q)
  local groups, h, k, subgroups, normalizer, representatives, u, g;
  groups := [];
  for h in PQPrimeDegreeGroups(q) do
    # For q >= 7, A_(q-1) is simple and has order greater than p!.
    # An index-p action of either natural point stabilizer would kill it.
    if q>=7 and 2*Size(h)>=Factorial(q) then continue; fi;
    k := Stabilizer(h,1);
    if Size(k) mod p<>0 then continue; fi;
    subgroups := Filtered(LowIndexSubgroups(k,p),u->Index(k,u)=p and IsTrivial(Core(h,u)));
    representatives := subgroups;
    if Length(subgroups)>1 then
      # On aligning the block systems and the first block, a conjugator
      # induces an element of this normalizer's point stabilizer.
      normalizer := Stabilizer(Normalizer(SymmetricGroup(q),h),1);
      representatives := [];
      for u in subgroups do
        if not ForAny(representatives,v->IsConjugate(normalizer,v,u)) then
          Add(representatives,u);
        fi;
      od;
    fi;
    for u in representatives do
      g := Action(h,RightCosets(h,u),OnRight);
      # Core-freeness makes the coset action faithful, hence |G|=|h|.
      SetSize(g,Size(h));
      if ForAny(AllBlocks(g),b->Length(b)=q) then continue; fi;
      Add(groups,g);
    od;
  od;
  return groups;
end;

PQConstructFamilyCandidates := function(p,q)
  local n, groups, h, s, m, localData, simpleSocles, sections, e,
        prim, pair, start, newgroups;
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
    for h in PQPrimeDegreeGroups(m) do
      start := Runtime();
      sections := [];
      sections[s-1] := PQSectionData(s-1,h);
      newgroups := PQAffineBlockGroups(s,m,h,sections[s-1]);
      Append(groups,newgroups);
      PQProgress(Concatenation("affine blocks ",String(s)," x ",String(m),
          " top order ",String(Size(h)),": ",String(Length(newgroups)),
          " classes"),start);
      for localData in simpleSocles do
        start := Runtime();
        e := localData.exponent;
        if not IsBound(sections[e]) then sections[e] := PQSectionData(e,h); fi;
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
