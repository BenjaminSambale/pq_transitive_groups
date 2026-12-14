"""Fresh, sequential comparison on the ten hard distinct odd-prime PQ degrees."""
import argparse
import csv
import os
from pathlib import Path
import re
import time

HERE = Path(__file__).resolve().parent
EXPERIMENT = HERE.parents[1]
CASES = [(3,61,956),(5,31,3518),(7,43,3697),(11,23,1326),
         (3,73,1663),(3,109,1258),(11,31,15127),(5,71,16806),
         (5,73,10131),(3,127,59936)]

def run(p,q,expected,version,root,logdir):
    n=p*q
    code=f'''Read("init.g");;
SizeScreen([4096,24]);;
Reset(GlobalMersenneTwister,525202);;
Reset(GlobalRandomSource,525202);;
PQVerbose:=true;;
t:=Runtime();;
groups:=PQTransitiveGroups({p},{q});;
elapsed:=Runtime()-t;;
Print("RESULT ",Length(groups)," ",elapsed,"\\n");;
if Length(groups)<>{expected} then Error("unexpected count");fi;
t:=Runtime();;
if not ForAll(groups,g->IsTransitive(g,[1..{n}])) then Error("nontransitive representative");fi;
Print("TRANSITIVITY ",Runtime()-t,"\\n");;
QUIT_GAP(0);
'''
    log=logdir/f"degree{n}_{version}.log"
    start=time.monotonic()
    pid=os.fork()
    if pid==0:
        try:
            os.chdir(root)
            fd=os.open(log,os.O_WRONLY|os.O_CREAT|os.O_TRUNC,0o644)
            os.dup2(fd,1);os.dup2(fd,2);os.close(fd)
            os.execvp("gap",["gap","--bare","-A","-q","--quitonbreak","-c",code])
        except BaseException as exc:
            os.write(2,(repr(exc)+"\n").encode());os._exit(127)
    _,status,usage=os.wait4(pid,0)
    wall=time.monotonic()-start
    data=log.read_text(errors="replace")
    result=re.search(r"^RESULT (\d+) (\d+)$",data,re.M)
    check=re.search(r"^TRANSITIVITY (\d+)$",data,re.M)
    if os.waitstatus_to_exitcode(status)!=0 or not result or not check or int(result[1])!=expected:
        raise RuntimeError(f"{n} {version}: {data[-3000:]}")
    return [n,p,q,version,expected,int(result[2]),int(check[1]),f"{wall:.3f}",usage.ru_maxrss,log.name]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline",type=Path,required=True)
    parser.add_argument("--output",type=Path,default=HERE)
    parser.add_argument("--degree",type=int,action="append")
    args=parser.parse_args()
    out=args.output.resolve();logdir=out/"logs";logdir.mkdir(parents=True,exist_ok=True)
    with (out/"results.tsv").open("w",newline="") as f:
        writer=csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(["degree","p","q","version","groups","constructor_ms","transitivity_ms","wall_s","peak_rss_bytes_macos","log"])
        for p,q,count in CASES:
            if args.degree and p*q not in args.degree:continue
            # Complete each pair before advancing to the next degree.
            for version,root in [("baseline",args.baseline.resolve()),("improved",EXPERIMENT)]:
                print("START",p*q,version,flush=True)
                row=run(p,q,count,version,root,logdir)
                writer.writerow(row);f.flush();print(*row,sep="\t",flush=True)
if __name__=="__main__":main()
