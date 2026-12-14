# PQ follow-up: nonsemisimple ideals and cyclic translation supports

The baseline is the local GitHub Desktop PQ branch `optimize-pq-affine-and-multiplier` at commit `87a981f`, which already includes the previous affine and multiplier optimizations. The experimental source was integrated into the same local feature branch. Only `gap/product_action.g` and `gap/affine.g` change the constructor relative to that baseline. The constructor remains `PQTransitiveGroups(p,q)` for distinct odd primes.

## 1. Nonsemisimple multiplier kernels

If the primary multiplier module has additive group $(\mathbb Z/p^a\mathbb Z)^p$ and the regular top has order $p$, its cyclic-invariant subgroups are the ideals of the cyclic group ring. The old general fallback enumerated all subgroups of the additive base, whereas the old small-case ideal algorithm enumerated every element and formed all principal ideals before closing under sums. Both can be unnecessary large computations.

Let $L$ be a row lattice between $p^a\mathbb Z^p$ and $\mathbb Z^p$ that is invariant under a regular cycle $c$. Write $K=L/p^a\mathbb Z^p$. Every simple module for the cyclic $p$-group over $\mathbb F_p$ is trivial, so every maximal proper cyclic-invariant subgroup of $K$ has index $p$ and contains $pK+(c-1)K$. Thus the maximal invariant subgroups of $K$ correspond exactly to hyperplanes of the elementary abelian quotient $K/(pK+(c-1)K)$. Starting at the whole base and descending through these maximal proper subgroups reaches every invariant subgroup, because in the finite lattice each proper invariant subgroup is contained in a maximal proper one.

If the matrix $B$ contains a row basis of $L$, the relations in this quotient are obtained by reducing $p^aB^{-1}$ and $B^cB^{-1}-I$ modulo $p$. The nullspace of the transpose of their concatenation gives the dual of the quotient. One normalized representative of each projective line of that dual determines an index-$p$ sublattice: if a functional has pivot $v_i=1$, use the integral basis transformation with rows $e_j-v_je_i$ for $j\ne i$ and $pe_i$. Take Hermite normal form after multiplying by $B$. Deduplicating these canonical lattices gives the next levels of the traversal. Testing the full top on the resulting lattice basis before materialization removes kernels not invariant under the full top.

This procedure is not specialized to the modulus 25 or to degree 5. The only structural requirement is the nonsemisimple primary case with prime cycle degree equal to the characteristic. It constructs only the invariant lattice and avoids enumerating all elements or all additive subgroups. Its cost depends on the number of such lattices and their index-$p$ covers, not directly on the order of the additive base.

For degree 755 (five blocks of size 151), the problematic primary base was $C_{25}^5$. The new traversal produces 46 cyclic-invariant subgroups in 8 ms, with 30, 22, 14 and 14 surviving for the other prime-degree tops of orders 10, 20, 60 and 120. The full reverse-orientation affine stages still require primary lift and translation work; the bottleneck in the kernel enumeration itself is removed.

## 2. Direct orbits of translation supports for solvable tops

Let $s$ and $m$ be distinct primes, and let $H=C_m:C_d$ be a solvable prime-degree top. In the scalar section case with $\gcd(s-1,m)=1$, invariant translation subspaces are those of the natural permutation module over $\mathbb F_s$. Write $o=\operatorname{ord}_m(s)$ and $n=(m-1)/o$. The factor $X-1$ gives the diagonal summand. The other $n$ factors of $X^m-1$ correspond to the cosets of $\langle s\rangle$ in the cyclic unit group modulo $m$. A primitive root modulo $m$ acts regularly on those factors. The complement of order $d$ acts by the step $(m-1)/d$ in this cyclic order; hence its factor orbits are indexed by residues modulo $r=\gcd(n,(m-1)/d)$. The full normalizer of $H$ acts on these $r$ orbits by cyclic rotation. Indeed, the unique regular $C_m$ is characteristic in $H$, and its full normalizer normalizes $H$ because the multiplier quotient is cyclic.

An invariant translation space is specified by a binary word of length $r$ (which factor orbits to include) and an independent bit for the diagonal. Instead of forming the full list of subsets and then taking orbits, the necklace recursion emits exactly one binary word from each cyclic rotation orbit. The number of nonzero orbit representatives is therefore

$$2\left(\frac1r\sum_{d\mid r}\varphi(d)2^{r/d}\right)-1.$$

The primitive idempotent of each irreducible factor is obtained by the polynomial CRT. Sum the idempotents in each selected factor orbit, then sum those selected by a necklace. The resulting vector has nonzero projection on every selected irreducible cyclic summand and zero projection on all others. Because the summands are pairwise nonisomorphic as modules for the regular cycle, this single vector generates the whole translation space as a cyclic module. The diagonal is added independently. The dimension is the number of selected factor orbits times $(m-1)/r$, plus the diagonal indicator.

Consequently only one translation permutation is needed for each support, together with the lifted section generators. These seeds are shared across scalar sections for the same top. The constructor retains the existing cohomology and product-action decisions (including omission of the split one-dimensional kernel, and the possible nonsplit class when the diagonal is absent). The lift generators' translation components do not affect their conjugation action on translations. The other affine paths are unchanged.

For degree 793, $s=13$ and $m=61$, with $o=3$. The cyclic top has $r=20$, so there are $2^{21}$ invariant subspaces before normalizer orbits but only 104,975 nonzero orbit representatives. In the new run their supports and cyclic seeds were produced in about 0.6 s. There is no materialization of all the pre-orbit subspaces or of a full basis for each representative. The output is still a list of actual GAP groups, not a compressed count or indexed collection.

## 3. Full target computations

GAP 4.16.1, serial processes; fixed seeds 525202; CPU time measured via `Runtime`, with transitivity validation outside the timed constructor. The previous attempts at both degrees were aborted at their bottlenecks, so there is no completed baseline time or exact speedup ratio for them.

| Degree | Groups | New construction (s) | Validation (s) | Process peak RSS (MiB) |
|---:|---:|---:|---:|---:|
| 755 | 76,281 | 40.887 | 32.452 | 571.1 |
| 793 | 1,905,721 | 24.697 | 172.993 | 890.3 |

The first degree-793 construction independently gave the same 1,905,721 groups in 24.555 s, but its subsequent ordinary `IsTransitive` scan reached GAP's memory limit. The rerun used `Length(OrbitPerms(GeneratorsOfGroup(g),1))=793` for every group, which does not retain group-level orbit/stabilizer information. The full scan passed. The degree-755 ordinary transitivity scan passed. The reported process peak RSS includes validation.

## 4. Effect on previously completed degrees

Paired fresh-process GAP CPU times (seconds), measured around construction without validation in either process:

| Degree | Groups | Baseline (s) | New (s) | Speedup |
|---:|---:|---:|---:|---:|
| 57 | 282 | 0.311 | 0.216 | 1.44× |
| 327 | 1,258 | 11.920 | 5.204 | 2.29× |
| 381 | 59,936 | 29.497 | 26.835 | 1.10× |
| 511 | 19,261 | 29.766 | 28.372 | 1.05× |
| 781 | 78,198 | 12.197 | 11.446 | 1.07× |

The principal further saving among these previously completed cases is degree 327: the modulus-27, three-block cyclic ideal calculation now takes only a few milliseconds. Improvements in degrees 381, 511 and 781 are more modest, as those cases already benefited from the earlier rounds. Single-run timings should not be overinterpreted.

## 5. Regression and reproduction

* The new descending ideal algorithm agreed by actual subgroup equality with the exhaustive old invariant-subgroup search for the degree-3 tops at moduli 9 and 27.
* An independent ascending lattice enumeration, starting with the bottom lattice and adjoining invariant index-p extensions, agreed by actual subgroup equality for all prime-degree tops in the cases (p,a)=(3,4), (5,2), (7,2). In particular it confirms all 46 cyclic kernels and every top-invariant subset at modulus 25.
* Explicit subgroup conjugacy checks passed for all the tested solvable degree-7 and degree-13 tops over the small test fields. A direct comparison of the canonical factor-support orbits with the previous `PQPrimeKernelTuples` result passed in 28 further top/field cases, including checks of the dimensions and diagonal indicator. Every recorded new necklace count also agrees with the Burnside formula above.
* Full-list bijections with the previous PQ constructor at degrees 21, 35, 39, 55 and 57 were verified by actual conjugators and by recomputing the group orders from their generators.
* All constructed representatives in the newly completed degrees 755 and 793 passed the generator-orbit or ordinary transitivity test. These structural and targeted regression checks are not an independent classification of all 1.9 million groups by pairwise conjugacy.

The timings, comparison table, targeted stage evidence and regression scripts and logs are in this directory. Raw per-degree traces are retained in the local experiment; the benchmark runner regenerates them in `logs/`. The source changes can be inspected with `git diff 87a981f -- gap/product_action.g gap/affine.g`. `run.py` takes a baseline directory and one or more `--degree` arguments. The option `--new-only` runs the new constructor without the baseline; `--skip-transitivity` excludes validation for both processes in a timing pair. `check_ideals.g`, `check_ideals_reverse.g`, `check_supports.g`, `check_supports_by_factors.g` and `check_necklace_counts.py` reproduce the targeted checks. Run `full_regression.g` from the baseline checkout with `ExperimentDirectory` set to the absolute experimental directory. The small support-conjugacy checks are recorded in `check_supports.log`; the larger cases use the direct factor-orbit test.

The follow-up is committed locally on the feature branch; the upstream repository and main branch are unchanged.

### Running the checks

From the repository root, run the GAP check scripts by their paths in `benchmarks/nonsemisimple_translation/`. The Python benchmark runner expects a checkout of commit `87a981f` as `--baseline`. For the two newly solved degrees, use `--degree 755 --degree 793 --new-only` (the baseline attempts did not finish). To repeat the smaller paired measurements, use `--degree 57 --degree 327 --degree 381 --degree 511 --degree 781 --skip-transitivity`.

The integrated source also passed all 46 cases of the existing `tests/merge_review/run.py` suite, totaling 25,451 representatives, including all 16 catalogue bijections through degree 48. The existing trace check passed. See `merged_regression.tsv` and `merged_trace.tsv`.

## Direct comparison with merged PR #1

The earlier tables compare against optimized intermediate versions. To measure the cumulative effect, we ran both the merged PR #1 source (commit `ae7917a474fb21491460e704c10893bd620fae02`) and the latest constructor (commit `1cc6a4c`) in fresh serial GAP processes with identical settings and seeds. The constructor CPU time excludes validation for both versions.

| Degree | Groups | PR #1 (s) | Latest (s) | Speedup |
|---:|---:|---:|---:|---:|
| 327 | 1,258 | 39.448 | 5.195 | 7.59× |
| 341 | 15,127 | 25.037 | 4.872 | 5.14× |
| 365 | 10,131 | 72.880 | 8.300 | 8.78× |

See `pr1_comparison.tsv` and `pr1_comparison_raw.tsv` for the paired data and process memory. With BASE a checkout of the exact PR #1 commit, reproduce using the same runner with `--baseline "$BASE" --output /tmp/pq-pr1-comparison --degree 327 --degree 341 --degree 365 --skip-transitivity`. These are single-run results and do not establish uniform speedups at every degree.
