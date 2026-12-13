"""Run the pre-merge regression, one fresh GAP process per degree."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import time


ROOT = Path(__file__).resolve().parents[2]
CASES = ROOT / "benchmarks" / "odd_semiprimes_through_200.tsv"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--saved-reference-directory", type=Path,
                        help="Compare the odd semiprime degrees 49--100 to saved generator lists")
    parser.add_argument("--degree", type=int, action="append")
    args = parser.parse_args()
    with CASES.open() as handle:
        cases = [(int(r["p"]), int(r["q"]), int(r["classes"]), int(r["expected_X"] or 0))
                 for r in csv.DictReader(handle, delimiter="\t")]
    if args.saved_reference_directory:
        cases = [case for case in cases if 48 < case[0]*case[1] <= 100]
    else:
        cases.extend((2,q,0,0) for q in [2,3,5,7,11,13,17,19,23])
    cases.sort(key=lambda c:c[0]*c[1])
    out = args.output.resolve()
    logs = out / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    with (out / "results.tsv").open("w",newline="") as handle:
        writer = csv.writer(handle,delimiter="\t",lineterminator="\n")
        writer.writerow(["degree","p","q","groups","constructor_ms","transitivity_ms",
                         "product_action_count","corollary12_count","comparison","comparison_ms","wall_s"])
        for p,q,count,products in cases:
            n=p*q
            if args.degree and n not in args.degree:
                continue
            code=f"PQReviewPair:=[{p},{q}];; PQReviewCount:={count};; PQReviewProductCount:={products};;"
            if args.saved_reference_directory:
                reference=args.saved_reference_directory.resolve()/f"degree{n}.g"
                if not reference.is_file():
                    raise FileNotFoundError(reference)
                code+=f"PQReviewSavedReference:={json.dumps(str(reference))};;"
            code+='Read("tests/merge_review/check_degree.g");'
            start=time.monotonic()
            log=logs/f"degree{n}.log"
            print(f"Starting degree {n}",flush=True)
            with log.open("w") as stream:
                result=subprocess.run(["gap","--bare","-A","-q","--quitonbreak","-c",code],
                                      cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT)
            wall=time.monotonic()-start
            output=log.read_text(errors="replace")
            construction=re.search(r"CONSTRUCTED (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)",output)
            passed=re.search(r"REVIEW_PASS (\d+) (\S+) (\d+)",output)
            if result.returncode!=0 or not construction or not passed:
                raise RuntimeError(f"degree {n} failed:\n{output[-4000:]}")
            row=[n,p,q,*construction.groups()[1:],*passed.groups()[1:],f"{wall:.3f}"]
            writer.writerow(row)
            handle.flush()
            print("\t".join(map(str,row)),flush=True)


if __name__=="__main__":
    main()
