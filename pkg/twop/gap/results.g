# Safe ordinary-session reader for a completed isolated construction.
BindGlobal("TwoPReadConstructedGroups",function(path)
 local data,n,groups,gens,row;
 if LoadPackage("json")=fail then Error("TwoP result reader requires JSON");fi;
 data:=JsonStringToGap(StringFile(path));
 if not IsRecord(data)or not IsBound(data.status)or data.status<>"constructed"
    or not IsBound(data.degree)or not IsInt(data.degree)
    or data.degree<6 or not IsEvenInt(data.degree)
    or not IsPrimeInt(data.degree/2)or not IsBound(data.groups)then
  Error("A completed degree-2p construction result is required");fi;
 n:=data.degree;groups:=[];
 for gens in data.groups do
  if not IsList(gens)or not ForAll(gens,row->IsList(row)and Length(row)=n
     and Set(row)=[1..n])then Error("Invalid permutation generator array");fi;
  Add(groups,Group(List(gens,PermList),()));
 od;
 if not ForAll(groups,g->MovedPoints(g)=[1..n]and IsTransitive(g,[1..n]))then
  Error("Result contains an invalid point action");fi;
 return groups;
end);
