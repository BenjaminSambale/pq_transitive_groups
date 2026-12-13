"""Verify the trace produced by trace.g, including every top-group skip."""
import re
import sys
from pathlib import Path


def main():
    log = Path(sys.argv[1]).read_text()
    if re.search(r"^(?:TUPLES|PRIME KERNELS|PRIMARY START|PRIMARY DONE)\b", log, re.M):
        raise RuntimeError("redundant raw diagnostic line")
    cases = re.findall(r"TRACE_CASE (\d+) tops (\d+)\n(.*?)TRACE_END (\d+) (\d+)",log,re.S)
    if [int(n) for n, *_ in cases] != [57,93]:
        raise RuntimeError("missing trace case")
    for n,top_count,part,end_degree,groups in cases:
        if n!=end_degree or int(groups)!={"57":282,"93":428}[n]:
            raise RuntimeError("wrong degree or group count")
        traced = [int(i) for i in re.findall(r"^PQTRACE trivial(?:-skip)? \d+ \d+ (?:i )?(\d+)\b",part,re.M)]
        if traced!=list(range(1,int(top_count)+1)):
            raise RuntimeError(f"missing or duplicate top trace in degree {n}")
        skips=part.count(" quotient-order ")
        if n=="93" and skips==0:
            raise RuntimeError("quotient-order skip not exercised")
        print(n,top_count,len(traced),skips,0,sep="\t")


if __name__=="__main__":
    main()
