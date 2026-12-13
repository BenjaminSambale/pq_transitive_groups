# Regression after review of PR #1

This regression was run on the original-scope constructor with the review
fixes, at commit `8c17e30`, using GAP 4.16.1, PrimGrp 4.0.3 and TransGrp
3.6.5. The later three optimizations are absent from this branch.

Run from the repository root:

```sh
python3 tests/merge_review/run.py --output /path/to/results
```

Each case uses a fresh GAP process and sets both global random sources to
525202. The bundled TwoP and PSquare packages are selected explicitly. The
odd-degree constructor runs without TransGrp; the TwoP package may load it
as a suggested dependency but is called with the theory provider, as before.
The constructor time excludes transitivity checking, product-action count
recalculation and class comparisons. For each distinct odd-prime pair the
script separately checks the product-action count against Corollary 12 and
the historical count. For the semiprime degrees through 48 it verifies a
bijection with the official TransGrp list using identification (squares)
or verified permutation conjugators (distinct primes).

The [recorded results](results.tsv) cover 46 degrees and 25,451 groups. All
16 semiprime degrees through 48 passed the catalogue bijection check, and
all 37 odd semiprime degrees through 200 returned the expected 24,920
groups in 31.136 summed GAP CPU seconds. Each group was checked for
transitivity; all 32 distinct odd-prime product-action counts matched
Corollary 12. The fresh times are for this branch on the specified setup;
the earlier development benchmark used different run conditions.

For regression against archived group lists above degree 48, the runner
accepts `--saved-reference-directory /path/to/through100` containing GAP
functions in `degreeN.g` which return the saved lists. Those lists are
not included in this repository. The reference comparison verifies every
explicit conjugating permutation and requires a bijection with the saved
list. Agreement with saved lists is a regression, rather than an independent
completeness proof beyond degree 48.

The [saved-list results](saved_results.tsv) passed for degrees 49, 51, 55,
57, 65, 69, 77, 85, 87, 93 and 95. Together with the seven odd catalogue
degrees through 48, this covers 18 of the 19 odd semiprime degrees through
100. The additional degree-91 comparison was interrupted after at least
1,000 of 1,408 representatives had been matched by verified conjugators;
its complete class comparison remains unfinished. Its construction count,
transitivity and product-action count all passed the main regression.

The trace review can be reproduced with

```sh
gap --bare -A -q --quitonbreak tests/merge_review/trace.g > trace.log
python3 tests/merge_review/check_trace.py trace.log
```

The [trace results](trace_results.tsv) confirm that all eight tops in degree
57 and all twelve in degree 93 have a trace entry. The new `quotient-order`
rejection appears twice in degree 93; the redundant raw diagnostic lines
are absent.
