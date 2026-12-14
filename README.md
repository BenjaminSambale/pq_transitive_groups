# Transitive groups of degree $pq$

GAP routines that construct the transitive permutation groups of degree $pq$
for primes $p$ and $q$, one group from each conjugacy class in $S_{pq}$.

The transitive groups of degrees 49 to 53 obtained in this project are
part of the extended TransGrp library at
[BenjaminSambale/transgrp](https://github.com/BenjaminSambale/transgrp),
branch `new-degrees`. Its `construction/` directory documents how those
groups were computed.

## Usage

Read `init.g` from the directory containing `pq_transitive_groups` and call
the constructor.

```gap
Read("pq_transitive_groups/init.g");;
groups := PQTransitiveGroups(3,19);;  # degree 57
r := PQConstruction(5,31);;           # degree 155, with timings
r.candidates;
```

`PQTransitiveGroups(p,q)` accepts either order of the arguments.
`PQConstruction(p,q)` returns a record with the fields `groups`,
`candidates`, `constructionMs` and `conjugacyMs`. Set `PQVerbose := true`
to print the number of classes and the time for each family.

The routines need GAP 4.16 and PrimGrp, which supplies the primitive groups
of degree $pq$ and the prime-degree inputs. TransGrp is not used. For distinct
odd primes the construction follows the classification in B. Sambale,
*Transitive permutation groups of degree pq: a structure theorem*.

The cases $p=2$ and $p=q$ are passed to the GAP packages TwoP and PSquare in
`pkg/twop` and `pkg/psquare`. The constructor loads an installed copy if
there is one and these directories otherwise. The primitive groups of
degree $p^2$ come from PrimGrp, so $p=q\ge 67$ needs the PrimGrp data for
degrees 4096 to 8191, which is distributed separately.

The current distinct-odd-prime constructor uses factor-exponent tuples to
take orbits on invariant multiplier kernels before constructing the groups.
It computes first cohomology on primary components, with cached vanishing
tests, and uses the revised conjugacy criteria in Theorem 11 before forming
permutation groups. The Chinese remainder theorem combines the component
classes. For self-normalizing tops with squarefree multiplier exponent,
there is no further normalizer action on these classes. In the general
primary section calculation, the same normalizer element acts on every
component.
The [implementation note](docs/constructor_improvements.md) gives the
module calculations, selection criteria, code entry points and validation
limits; its [benchmark table](benchmarks/odd_semiprimes_through_200.tsv)
contains the degree-by-degree measurements.

In the recorded development run, the routine constructed all 37 odd prime
products at most 200, including squares, returning 24,920 groups in 66.369
GAP CPU seconds total. Degree 155 returned 3,518 groups in 12.973 seconds.
The [regression on the reviewed branch](tests/merge_review/README.md) now
confirms the counts and transitivity for all 37 odd semiprime degrees
through 200 and the product-action counts from Corollary 12 for all 32
distinct odd-prime pairs. The fresh constructor calls took 31.136 summed
GAP CPU seconds. All 16 semiprime degrees through 48 also match the official
TransGrp catalogue bijectively. The development and reviewed-branch timing
conditions differ; these checks do not independently establish completeness
or irredundancy above the catalogue range. The regression also repeats the
archived-list class comparisons for the remaining odd semiprime degrees
through 100, with the degree-91 comparison still unfinished.

## Construction and conjugacy for distinct odd primes

If the group admits both block sizes, the block systems give a $p\times q$
grid and Goursat's lemma describes the possible subgroups from their two
projections. The common quotient is cyclic since its order is prime to the
larger prime and the map from the group on that axis therefore kills its
socle. A prime-degree group modulo its socle is cyclic. With one block size,
the construction handles a trivial block kernel via coset actions and a
nontrivial kernel via its local socles. For a
nonabelian local socle $L$, the final derived subgroup of the block kernel is
subdirect in $L^m$, where $m$ is the number of blocks. It is the full product
or a single diagonal, since $m$ is prime. For odd $m$, the diagonal can be
given the same coordinates on each block. Indeed there are at most two
prime-degree actions of $L$ in an automorphism orbit, so an orbit of these
actions of length dividing $m$ has length one. The diagonal then gives both
block sizes. [Jones and Sezer, §6](https://arxiv.org/pdf/2402.13672#page=7).

For the affine case with $m$ blocks of size $s$, the routine enumerates the
multiplier images $R$ in $C_{s-1}^m\rtimes H$, with $H$ the action on the
blocks. For each nonzero invariant translation subspace $T$, the remaining
lifts are represented by $H^1(R,\mathbb F_s^m/T)$. A nontrivial multiplier
kernel has order prime to $s$ and acts without fixed vectors on this quotient,
so inflation-restriction gives vanishing cohomology. The case $s\nmid|R|$ also
gives vanishing cohomology. In the remaining
cases $R\cong H$, and the code turns a presentation of $H$ into linear
equations over $\mathbb F_s$ for the cocycles. It then takes a complement to
the coboundaries. GAP's module and linear algebra routines suffice for this
step.

For conjugacy, it suffices to align a chosen system of each available block
size. The large-block system is unique. Lucchini's other cases are the
regular nonabelian group of order $pq$ and the exceptional actions of
$\mathrm{PSL}_3(2)$ and $\mathrm{PSL}_2(11)$. In the regular case the
centralizer permutes the small-block systems via Sylow conjugacy. The two
exceptional actions have primitive overgroups that interchange their two
systems. This allows each family to select its representatives with fixed
block systems. The comparison code uses the same reduction to find explicit
conjugators between representatives.
[Lucchini, Thm. 2](https://www.numdam.org/item/RSMUP_1991__86__131_0.pdf#page=3),
[Dobson et al., §3](https://arxiv.org/pdf/2003.07894#page=5).

For a fixed pair of grid projections, the order $t$ of the common quotient
determines both kernels. The remaining choices are identifications of the
cyclic quotients of order $t$. By Theorem 11, both projection normalizers act
trivially on these quotients, so every unit modulo $t$ gives a distinct
identification. When the degree-$p$ projection maps isomorphically to the
common quotient, its normalizer realizes all the automorphisms of $C_p$, so
one graph suffices.
For a faithful action on the blocks, fix the top $H$ and the first block.
When the $p$-system is unique, conjugacy of the coset actions amounts to
conjugacy of their point stabilizers under $N_{S_q}(H)_1$. In the exceptional
cases $(p,q)=(3,7)$ and $(5,11)$, the groups $\mathrm{PSL}_2(7)$ and
$\mathrm{PSL}_2(11)$ may have more than one $p$-system. The routine uses
orbits under $\operatorname{Aut}(H)$ together with conjugacy in $H$ in these
two degrees, as in Theorem 11(J1). It selects the representatives before
forming the coset actions.

For a single block size with nontrivial kernel, the multiplier sections
are chosen up to conjugacy in $C_e^m\rtimes N_{S_m}(H)$, where $e=s-1$ in
the affine case and $e=|N_{S_s}(L):L|$ in the nonabelian case. With $R$ fixed
in the affine case, its normalizer acts on the subspaces $T$, and the
stabilizer of $T$ in that normalizer acts on $H^1(R,V/T)$. The code computes
both sets of orbits before building the permutation groups. The cohomology
action on a cocycle is obtained by evaluating it on the conjugated
generators of $R$ and then applying the induced map on $V/T$.

Only a one-dimensional $T$ can give a second block size. Indeed, each
block of a second size would meet the given blocks in single points, so an
element of $T$ fixing one given block pointwise would fix every point. If
$T$ is a line, it acts regularly on the transversals of a second system.
Choosing the origins in one of these transversals shows that the cocycle
class is zero. Conversely, in the split lift, choosing coordinates so that
$T$ is diagonal makes all the coordinate multipliers equal. The constant
coordinate transversals give the second block system. Thus the split lift
for a line is accounted for by the grid family. The full product of
nonabelian local socles also rules out a second block size, since an element
acting in just one given block fixes another given block pointwise.

For alternating and symmetric actions on the $m$ blocks with $m\geq 5$,
the prime-to-$m$ multiplier module splits into diagonal and augmentation
summands by averaging an $m$-cycle. The augmentation is irreducible modulo
each prime in that part. A nonconstant vector gives a nonzero difference
supported on at most three coordinates by applying a $3$-cycle. A second
$3$-cycle involving two unused coordinates gives a scalar multiple of a
coordinate difference, and these differences generate the augmentation
module. Each invariant subgroup of a primary augmentation summand is
therefore a prime-power multiple of the summand. Shapiro's lemma identifies
the first cohomology of the permutation module with the homomorphisms from
the point stabilizer to the coefficient group. Restriction from the top
accounts for all of them in the symmetric case and in the alternating
case with perfect point stabilizer. The same holds for $A_5$ when the
coefficient group has order prime to $3$. Thus the only possible twists in
these cases are diagonal sign twists. [Weibel, §6.3](https://math.mit.edu/~hrm/palestine/weibel/06-group_homology_and_cohomology.pdf#page=12).

When $m$ divides $e$ exactly once, the characteristic-$m$ component in
these same cases has the chain $0<D<U<V$, where $D$ is the diagonal and
$U$ the augmentation. The difference argument gives this chain, and the
quotients all have zero first cohomology. For $V/D$ this follows from
$H^1(H,V)=H^2(H,D)=0$. Restriction of $H^2(H,D)$ to a Sylow $m$-subgroup is
injective, and a nontrivial automorphism induced by its normalizer acts
without nonzero fixed points on $H^2(C_m,D)$. In the prime-to-$m$ case the
diagonal and augmentation calculation also applies when the $m$-cycle
or the full top acts irreducibly on each residue-field augmentation and
the point stabilizer contributes no additional characters. In that case
the twists are characters of the top on the diagonal quotient. The
normalizer fixes these characters: the socle $S$ of the prime-degree top
$H$ is characteristic in $H$, and $N_{S_m}(S)/S$ is cyclic by Lemma 1(b)
of the revised paper. Thus $N_{S_m}(H)$ acts trivially on $H/S$, as in
the proof of Theorem 11(X).

For a solvable prime-degree top $H$ and $m$ prime to $e$, the normal regular
$C_m$ has vanishing first cohomology on the multiplier quotient. Its fixed
module is the image of the diagonal. Inflation and restriction reduce the
lift calculation to homomorphisms from $H/C_m$ to this diagonal quotient.
For a self-normalizing top and squarefree multiplier exponent, the routine
instead solves for cocycles and coboundaries on each residue-field quotient
and combines the lift vectors by the Chinese remainder theorem. Conjugation
over the top acts by inner automorphisms, and the multiplier base acts by
coboundaries, so the resulting cohomology classes give the lift orbits.
In all remaining cases the same equations are solved over
$\mathbb Z/\ell^a$ on each $\ell$-primary component. The kernel $K$ enters
through the Smith normal form of $K+\ell^a\mathbb Z^m$. The cocycles and
the coboundaries are brought into echelon form in the sense of Howell,
which gives a unique reduced representative of each class, and the classes
are enumerated from these representatives. If the top is not
self-normalizing, the stabilizer of $K$ in its normalizer acts on these
classes: an element $n$ maps the cocycle $z$ to the cocycle whose value at
$g$ is $z(ngn^{-1})$ permuted by $n$. The orbits are taken on tuples of
classes over the primes.

For larger inputs the primitive data must be installed. The multiplier-kernel
step works on the $\ell$-primary components of the multiplier base, where
$\ell^a$ exactly divides $e$. For $a=1$ it takes the submodules from the
MeatAxe. For $a>1$ and $\ell\neq m$, the $m$-cycle splits
$(\mathbb Z/\ell^a)^m$ into Galois ring summands $R_i$, one for each
irreducible factor of $x^m-1$ over $\mathbb F_\ell$, via Hensel lifts of
the idempotents $E_i$. The subgroups invariant under the cycle are the sums
of the $\ell^{t_i}R_i$. Such a sum is invariant under a generator $g$ of $H$
exactly when $t_j\le t_i+w_{ij}$ for all $i,j$, where $w_{ij}$ is the
$\ell$-adic valuation of $E_igE_j$, or $a$ if this block is zero. The
routine enumerates these tuples directly. An element $n$ of the normalizer
of $H$ maps the tuple $t$ to $t'$ with
$t'_j=\min(a,\min_i(t_i+w_{ij}(n)))$, since the image is again invariant
under the cycle. The normalizer orbits are computed on these tuples, and
on index tuples over the primes when $e$ has several prime divisors, so
the kernels are formed only for the representatives. For $\ell=m$ and $a>1$, it
enumerates the subgroup lattice of the primary component and retains its
$H$-invariant members. This step may be expensive for larger primes.

## Files

- `init.g` loads PrimGrp and the GAP source files.
- `gap/product_action.g` selects product-action representatives and defines
  the prime-degree inputs.
- `gap/affine.g` selects affine block representatives using the cohomology
  action.
- `gap/simple.g` constructs representatives with nonabelian simple local
  socles.
- `gap/conjugacy.g` and `gap/affine_conjugacy.g` find conjugating
  permutations between representatives.
- `gap/constructor.g` assembles the classification families and defines the
  public entry points.
- `pkg/twop` and `pkg/psquare` are the packages for degrees $2p$ and $p^2$.

## Authors and license

Copyright (C) 2026 Stefanos Aivazidis and Benjamin Sambale.

This program is free software; you can redistribute it and/or modify it
under the terms of the GNU General Public License as published by the Free
Software Foundation; either version 2 of the License, or (at your option)
any later version. See `LICENSE` for the full text.

## Further affine and multiplier improvements

The local follow-up branch uses compact solvable multiplier-kernel descriptors,
cyclic primary ideals, cohomology-vanishing certificates and cached affine
generators. See [the construction notes](docs/constructor_improvements.md)
and [the ten-degree benchmark](benchmarks/pq_affine_optimizations/README.md)
for the algorithms, measured savings and regression scope. The TwoP and
PSquare dispatches are unchanged.

### Nonsemisimple multiplier ideals and scalar translation supports

A further optimization uses maximal invariant sublattice traversal for
nonsemisimple primary multiplier kernels, and binary necklaces with cyclic
translation generators for solvable scalar sections. See the [construction
notes and benchmark](benchmarks/nonsemisimple_translation/README.md).
The previously blocked degrees 755 and 793 now produce full lists of
76,281 and 1,905,721 groups, respectively.
