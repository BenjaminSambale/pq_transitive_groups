"""Summarize paired runs and their inclusive/exclusive construction stage times."""
import argparse
import csv
from collections import defaultdict,Counter
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
STAGE=re.compile(r"^(product action|affine blocks .*?|simple blocks .*?|trivial block kernel): (\d+) classes \((\d+) ms\)$")
SECTION=re.compile(r"^section data (.*?) \((\d+) ms\)$")
SUB=re.compile(r"^section (normalizer|kernels(?: solvable)?|lifts (?:solvable|field|primary)) .* \((\d+) ms\)$")
AFFINE=re.compile(r"^PQAF \S+ H\S+ D\S+ B\d+ G\d+ (?:mon(\d+) )?k(\d+) m(\d+) o(\d+) l(\d+) t(\d+) ms$")
CACHE=re.compile(r"^(?:THREEP_AFFINE_CACHE|PQTRACE affine-cache) s (\d+) m (\d+) top (\d+) distinct (\d+) reused (\d+) full (\d+) scalar-split (\d+)$")
PRIMARY=re.compile(r"^(?:THREEP_PRIMARY_SINGLETONS|PQTRACE primary-singletons) e (\d+) m (\d+) kernels (\d+) skipped (\d+) certificate-ms (\d+) certified-components (\d+)$")
def parse(path):
    totals=Counter(); stages=[]; sub=Counter(); section=0; detail=Counter()
    for line in path.read_text().splitlines():
        if (m:=SUB.match(line)):
            key=m[1].replace(" ","_")+"_ms"
            sub[key]+=int(m[2]);totals[key]+=int(m[2])
        elif (m:=SECTION.match(line)):
            section+=int(m[2])
        elif (m:=AFFINE.match(line)):
            for k,v in zip(("monomial_ms","translation_kernel_ms","translation_module_ms","translation_orbit_ms","affine_lift_ms","affine_trace_ms"),m.groups()):
                if v is not None:detail[k]+=int(v);totals[k]+=int(v)
        elif (m:=CACHE.match(line)):
            for k,v in zip(("unique_monomial_generators","reused_monomial_generators","full_translation_groups","scalar_split_sections"),m.groups()[3:]):
                detail[k]+=int(v);totals[k]+=int(v)
        elif (m:=PRIMARY.match(line)):
            for k,v in zip(("primary_kernels","primary_singletons","primary_certificate_ms","primary_certified_components"),m.groups()[2:]):
                sub[k]+=int(v);totals[k]+=int(v)
        elif (m:=STAGE.match(line)):
            label,count,ms=m[1],int(m[2]),int(m[3])
            kind="affine" if label.startswith("affine blocks") else "simple" if label.startswith("simple blocks") else "product" if label.startswith("product action") else "trivial"
            stages.append(dict(label=label,groups=count,inclusive_ms=ms,section_ms=section,exclusive_ms=ms-section,**sub,**detail))
            totals[kind+"_ms"]+=ms;totals[kind+"_exclusive_ms"]+=ms-section;totals["section_ms"]+=section
            section=0;sub=Counter();detail=Counter()
    return totals,stages

def write(path,rows):
    if not rows:return
    fields=list(dict.fromkeys(k for r in rows for k in r))
    with path.open("w") as f:
        w=csv.DictWriter(f,fields,delimiter="\t",lineterminator="\n",restval="NA")
        w.writeheader();w.writerows(rows)

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--output",type=Path,default=HERE)
    out=parser.parse_args().output
    results=list(csv.DictReader((out/"results.tsv").open(),delimiter="\t"))
    pairs=defaultdict(dict);stages=[];summaries=[]
    for row in results:
        total,items=parse(out/"logs"/row["log"])
        n=int(row["degree"]);ver=row["version"];cpu=int(row["constructor_ms"])
        biggest=max(items,key=lambda item:item["inclusive_ms"])
        summary=dict(degree=n,version=ver,groups=int(row["groups"]),total_ms=cpu,
          **{k:total[k] for k in ("section_ms","affine_ms","affine_exclusive_ms","simple_ms","simple_exclusive_ms","product_ms","trivial_ms","normalizer_ms","kernels_ms","kernels_solvable_ms","lifts_solvable_ms","lifts_primary_ms","lifts_field_ms","translation_kernel_ms","translation_module_ms","translation_orbit_ms","affine_lift_ms","unique_monomial_generators","reused_monomial_generators","full_translation_groups","scalar_split_sections","primary_singletons","primary_certificate_ms","primary_certified_components")},
          other_ms=cpu-sum(total[k+"_ms"] for k in ("affine","simple","product","trivial")),
          largest_stage=biggest["label"],largest_stage_ms=biggest["inclusive_ms"],largest_stage_section_ms=biggest["section_ms"])
        summaries.append(summary);stages.extend(dict(degree=n,version=ver,**item) for item in items)
        pairs[n][ver]=(row,summary)
    comp=[]
    for n,pair in pairs.items():
        if len(pair)!=2:continue
        a,sa=pair["baseline"];b,sb=pair["improved"]
        old,new=int(a["constructor_ms"]),int(b["constructor_ms"])
        comp.append(dict(degree=n,p=a["p"],q=a["q"],groups=b["groups"],baseline_ms=old,improved_ms=new,
           saved_ms=old-new,saved_pct=round(100*(old-new)/old,2),speedup=round(old/new,3),
           baseline_peak_rss_bytes=a["peak_rss_bytes_macos"],improved_peak_rss_bytes=b["peak_rss_bytes_macos"],
           baseline_section_ms=sa["section_ms"],improved_section_ms=sb["section_ms"],
           baseline_affine_exclusive_ms=sa["affine_exclusive_ms"],improved_affine_exclusive_ms=sb["affine_exclusive_ms"],
           largest_remaining_stage=sb["largest_stage"],largest_stage_ms=sb["largest_stage_ms"],
           largest_stage_section_ms=sb["largest_stage_section_ms"]))
    write(out/"comparison.tsv",comp);write(out/"stage_summary.tsv",summaries);write(out/"top_stages.tsv",stages)

if __name__=="__main__": main()
