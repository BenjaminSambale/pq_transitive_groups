# Exercise both the solvable and primary section paths and the trivial
# kernel quotient rejection with the public trace option enabled.
Read("init.g");;
PQVerbose:=true;;
SizeScreen([4096,24]);;
for PQTracePair in [[3,19],[3,31]] do
  Print("TRACE_CASE ",Product(PQTracePair)," tops ",NrPrimitiveGroups(PQTracePair[2]),"\n");
  PQTraceGroups:=PQTransitiveGroups(PQTracePair[1],PQTracePair[2]);;
  Print("TRACE_END ",Product(PQTracePair)," ",Length(PQTraceGroups),"\n");
od;
QUIT_GAP(0);
