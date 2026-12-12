TwoP 0.2.0 — construct transitive permutation groups of degree twice a prime

Ordinary GAP use

  SetPackagePath("TwoP","/absolute/path/to/pq_transitive_groups/pkg/twop");;
  LoadPackage("TwoP");;
  groups := TwoPTransitiveGroups(31);;
  Length(groups);
  # 194

The list contains actual permutation groups, one per conjugacy class.
For a covered target degree up to 48, the list-returning function uses
TransGrp directly. Otherwise it constructs the imprimitive cases from the
classification and uses PrimGrp for the target primitive groups when
available. The prime-degree inputs come from TransGrp through degree 48
when available, then from PrimGrp, then from the direct construction.
The projective models supply the matched point and dual generators used
in the two-block construction. The serial route was tested with GAP 4.16.1,
TransGrp 3.6.5 and PrimGrp 4.0.3.

To force the direct construction at every stage, use these options.

  options := rec(transitive_provider:="theory", prime_provider:="theory",
                 primitive_provider:="theory");;
  groups := TwoPTransitiveGroups(31,options);;

Each provider option defaults to "auto". Use "catalogue" to require that
particular lookup. The full construction record always computes the cases
and records the sources of the prime and primitive inputs.

For construction with PrimGrp as the sole catalogue input, use

  options := rec(transitive_provider:="theory", prime_provider:="primgrp",
                 primitive_provider:="catalogue");;

The prime-degree inputs are primitive, so PrimGrp supplies these as well as
the primitive groups of degree 2p.

For counts and construction details:

  result := TwoPTheoryConstruction(31);;
  result.complete;
  # true
  result.counts;
  # rec(pairs:=118,pblocks_no_pairs:=72,primitive:=4,total:=194)

The cases are disjoint: groups preserving pairs; groups preserving two blocks
of prime size and no pairs; primitive groups. For p=2, the imprimitive
groups are given by explicit C4, V4 and D8 generators. Optional calls TwoPTheoryPairGroups(p),
TwoPTheoryPBlockGroups(p) and TwoPTheoryPrimitiveGroups(p) construct the
individual cases. TwoPTheoryPrimeGroups(p) constructs the classified prime-
degree inputs, including explicit projective point and dual actions.

For nonsolvable tops outside the families with the known kernels 0, C, A and
E, the invariant binary kernels are the submodules of the binary permutation
module, found with the MeatAxe. For the exceptional pair lifts at p=7 and
p=23, the constructor solves the relator equations for cocycles on each
quotient and factors out the coboundaries. The extra PGL(2,11) action is constructed on
cosets of A5. The direct prime and primitive providers also use fixed
generators for standard primitive actions in degrees 11 and 22.

Limits and validation

The mathematics applies to all primes. The affine pair groups are visited as
binary necklaces of length t, the number of multiplier orbits on the
nonconstant factors of x^p-1, and the call declines when 2^t exceeds
max_candidates, by default 2^22. A declined call never returns an empty or
partial list as a complete answer. For p=127, t is at most 18 and the
construction gives 59033 groups. The PSL(7,2) top there has 14 invariant
binary kernels, and H^1 vanishes on each quotient, which was checked with
the cocycle equations. Counting formulas predict the output but do not
create groups.

Complete catalogue bijections were checked for every prime through 23
(degrees 4 through 46). Fresh generator orders, transitivity and the relevant
block conditions were checked for every prime 29 through 47 (degrees 58 through
94). Full independent symmetric-group conjugacy audits are not claimed
beyond degree 46. Pair construction at p=73 gave 329 groups, agreeing with the
formula; that larger control did not include independent group-order audits.

The package is an unpublished research implementation,
not a GAP-reviewed distributed package.
