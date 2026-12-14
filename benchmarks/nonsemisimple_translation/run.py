import argparse,csv,os,re,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
CASES={35:(5,7),55:(5,11),57:(3,19),91:(7,13),327:(3,109),341:(11,31),365:(5,73),381:(3,127),511:(7,73),781:(11,71),755:(5,151),793:(13,61)}
def run(n,root,version,logs,check):
    p,q=CASES[n]
    code=f'''Read("init.g");; SizeScreen([4096,24]);;
Reset(GlobalMersenneTwister,525202);; Reset(GlobalRandomSource,525202);;
PQVerbose:=true;; t:=Runtime();; groups:=PQTransitiveGroups({p},{q});;
Print("RESULT ",Length(groups)," ",Runtime()-t,"\\n");;'''
    if check:
        code+=f't:=Runtime();; if not ForAll(groups,g->Length(OrbitPerms(GeneratorsOfGroup(g),1))={n}) then Error("not transitive");fi;Print("TRANSITIVITY ",Runtime()-t,"\\n");;'
    code+='QUIT_GAP(0);'
    log=logs/f"degree{n}_{version}.log"
    start=time.monotonic();pid=os.fork()
    if pid==0:
        os.chdir(root);fd=os.open(log,os.O_WRONLY|os.O_CREAT|os.O_TRUNC,0o644);os.dup2(fd,1);os.dup2(fd,2);os.close(fd)
        os.execvp("gap",["gap","--bare","-A","-q","--quitonbreak","-c",code])
    _,status,usage=os.wait4(pid,0)
    data=log.read_text(errors="replace");m=re.search(r"^RESULT (\d+) (\d+)$",data,re.M);v=re.search(r"^TRANSITIVITY (\d+)$",data,re.M)
    if os.waitstatus_to_exitcode(status)!=0 or not m or check and not v:
        print("FAILED",n,version,"status",os.waitstatus_to_exitcode(status),"RSS",usage.ru_maxrss,flush=True)
        raise RuntimeError(data[-3000:])
    return [n,version,*m.groups(),v[1] if v else "NA",round(time.monotonic()-start,3),usage.ru_maxrss,log.name]
def main():
    a=argparse.ArgumentParser();a.add_argument("--baseline",type=Path,required=True);a.add_argument("--degree",type=int,action="append",required=True);a.add_argument("--new-only",action="store_true");a.add_argument("--skip-transitivity",action="store_true");a.add_argument("--output",type=Path,default=HERE);args=a.parse_args()
    out=args.output.resolve();logs=out/"logs";logs.mkdir(parents=True,exist_ok=True)
    path=out/"results.tsv";exists=path.exists()
    with path.open("a",newline="") as f:
        writer=csv.writer(f,delimiter="\t",lineterminator="\n")
        if not exists:writer.writerow(["degree","version","groups","constructor_ms","transitivity_ms","wall_s","peak_rss_bytes","log"])
        for n in args.degree:
            for ver,root in ([("improved",ROOT)] if args.new_only else [("baseline",args.baseline.resolve()),("improved",ROOT)]):
                print("START",n,ver,flush=True)
                r=run(n,root,ver,logs,not args.skip_transitivity);writer.writerow(r);f.flush();print(*r,sep="\t",flush=True)
if __name__=="__main__":main()
