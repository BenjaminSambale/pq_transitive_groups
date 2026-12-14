# Changes to the general $pq$ constructor

This note explains the changes on the `integrate-latest-general-pq` branch. It
concerns the construction for distinct odd primes. The entry point continues
to dispatch degrees $2p$ and $p^2$ to the bundled TwoP and PSquare packages.
The seven families and their conjugacy criteria are those of Sambale's revised
*Transitive permutation groups of degree $pq$: a structure theorem*, especially
Theorems 8 and 11. The changes here select kernels, sections and affine lifts
using the structure of those families before creating permutation groups.

## Multiplier kernels

Fix $m$ blocks of prime size $s$, a prime-degree top $H$, and multiplier
exponent $e=s-1$ (or the corresponding outer multiplier exponent in the
nonabelian local-socle case). The multiplier base is
$B=(\mathbb Z/e\mathbb Z)^m$. Its $H$-invariant subgroups are the possible
kernels of sections above $H$.

When $\gcd(e,m)=1$, a regular $m$-cycle makes each $\ell$-primary component
of $B$ a cyclic module. Factoring $X^m-1$ over $\mathbb F_\ell$ gives
summands $R_i$ over $\mathbb Z/\ell^a\mathbb Z$. The code lifts the factor
projectors to this ring and represents a cycle-invariant subgroup by a tuple
$(t_i)$, meaning $\bigoplus_i\ell^{t_i}R_i$ with $0\leq t_i\leq a$.
In [the kernel routine](../gap/multiplier_kernels.g), a generator $g$ of
$H$ sends the $i$th factor into the $j$th with minimum $\ell$-adic
valuation $v_{ij}(g)$. Thus the tuple is $H$-invariant exactly when

$$t_j\leq t_i+v_{ij}(g)$$

for every relevant $i,j,g$. The routine filters integer tuples by these
inequalities, then takes normalizer orbits on the tuples. By the Frattini
argument, the normalizer of the chosen regular cycle suffices for this orbit
calculation: $H$ already fixes each invariant kernel. Permutation groups are
formed only for the surviving orbit representatives.

For solvable $H$, the regular cycle is normal in $H$. Its normalizer
permutes the lifted factors, so the simpler factor-permutation action in
`PQSolvableKernelTupleData` applies. When $m$ divides $e$, the cyclic module
is no longer semisimple modulo $m$ and the semisimple tuple enumeration does not cover this case. The
follow-up below treats the nonsemisimple component by invariant sublattices.

## Sections above the top

For a selected kernel $K\leq B$, sections over $H$ are represented by
$H^1(H,B/K)$. The code computes the primary components separately. Components
whose order is coprime to $|H|$ have zero first cohomology and require no
section calculation. On each remaining component,
[the cohomology routine](../gap/multiplier_cohomology.g) first checks the
successive elementary abelian layers. A rank calculation determines whether
$H^1$ vanishes on a layer, and the result is cached within the presentation.
If all layers vanish, the long exact sequences give $H^1(H,B/K)=0$ on that
component.

When a layer does not vanish, the routine computes the cocycle lattice from
the relators and quotients it by the coboundary lattice. Unit pivots in the
coefficient lattice remove redundant coordinates before that calculation.
For prime modulus it works directly over the finite field. These alternatives
are implemented in `PQPrimaryComponentCompact` and
`PQPrimaryFieldComponent`.

The Chinese remainder theorem combines component representatives into a
section. Conjugacy cannot be decided by taking an independent normalizer
orbit in each component: a conjugator has one block action. Therefore
`PQPrimarySectionLifts` applies **the same element of $N_{S_m}(H)$** to the
entire tuple of component classes and constructs one group per orbit. The
self-normalizing, squarefree case uses the finite-field section path in
[`PQSectionData`](../gap/product_action.g), where there is no further
normalizer action on cohomology classes; the remaining general cases use
the primary path. The familiar diagonal and augmentation shortcuts remain
for the natural alternating and symmetric tops. For a nonsolvable
prime-degree top $H$ with the hypotheses of the diagonal/augmentation
shortcut, the same argument as in Theorem 11(X) shows that the normalizer
fixes its diagonal characters: the socle $S$ of $H$ is characteristic, and
$N_{S_m}(S)/S$ is cyclic by Lemma 1(b). Hence there is no need to compute
the induced automorphisms of $H/S$ explicitly.

## Affine lifts and trivial block kernels

Write $V=\mathbb F_s^m$ for the translation module and $T$ for a nonzero
$H$-invariant translation subgroup. The remaining lifts lie in
$H^1(R,V/T)$, where $R$ is the multiplier section. In
[`PQAffineBlockGroups`](../gap/affine.g), a nontrivial multiplier kernel
forces these classes to vanish. When that kernel contains a nonscalar
element, its distinct coordinate characters force $T=V$, so no submodule
lattice needs to be built. For scalar sections the routine selects the
invariant subspaces by the same factor-tuple method. Natural alternating and
symmetric tops use their diagonal and augmentation submodules when the
augmentation is irreducible. A solvable scalar top uses its cyclic quotient
to determine the residual diagonal cohomology. The general module and
cocycle calculation remains available when these conditions do not apply.

The trivial block-kernel family is treated in
[`PQTrivialKernelGroups`](../gap/constructor.g). The degree-$p$ primitive
orders and the point-stabilizer order rule out impossible index-$p$ actions
early. For $p=3$, any map to $S_3$ kills the perfect residual, so the
low-index search can be performed in the resulting quotient. The routine
removes the product-action subgroup before forming coset actions and takes
the required conjugacy orbits on point stabilizers. In the exceptional
degrees 21 and 55, it uses automorphisms of the top together with conjugacy
in the top, as specified by Theorem 11(J1), to account for the actions of
$\mathrm{PSL}_2(7)$ and $\mathrm{PSL}_2(11)$ with more than one $p$-system.

For the product-action family, Theorem 11 also changes the treatment of the
Goursat parameter: both projection normalizers act trivially on the socle
quotient, so all units modulo the common quotient order survive. The special
case in which the degree-$p$ projection itself is the quotient still gives
one graph, since its normalizer realizes the automorphisms of $C_p$.

## Evidence and limits

The [development benchmark table](../benchmarks/odd_semiprimes_through_200.tsv)
records fresh calls for all 37 odd prime products at most 200, including five
squares. They returned 24,920 groups in 66.369 summed GAP CPU seconds; degree
155 returned 3,518 groups in 12.973 seconds. Every returned group passed the
transitivity regression, and the 32 distinct-prime product-action counts
matched Corollary 12. The earlier saved-list comparison covered 18 of the 19
odd semiprime degrees through 100; degree 91 remained unfinished. Beyond that
range, agreement of counts and transitivity is evidence, not an independent
completeness or irredundancy proof. Historical timing columns in the table
come from separate runs and are not paired comparisons.

The timing observations were made on the development checkout before this
branch was prepared. The [regression on the reviewed branch](../tests/merge_review/README.md)
repeated the 37-degree benchmark with fresh processes and returned the
same 24,920 transitive groups in 31.136 summed GAP CPU seconds. All 32
product-action counts agree with Corollary 12. The 16 semiprime degrees
through 48 were also verified bijectively against the official catalogue.
The archived-list comparisons were repeated for the remaining odd semiprime
degrees through 100, with the degree-91 comparison still unfinished after
at least 1,000 verified matches. The new timings use different run conditions
from the development table.


## Further optimization of the affine and multiplier families

The follow-up branch retains the review corrections above. For solvable
prime-degree tops, a tuple describing a multiplier kernel must be
constant on the top's orbits on the lifted CRT factors. The code
generates the invariant tuples directly and takes orbits under the
top normalizer. A cyclic seed per nonzero factor, the kernel order
and its diagonal exponent then suffice for constructing the section.
The top's regular cycle generates the entire factor from its seed.
Thus the section generator lists no longer need a full basis for
every kernel. The materializing kernel interface remains available.

When the regular cycle's degree divides the primary modulus, the
semisimple decomposition is not available. For small primary components
(the order is at most 100000), the cyclic group ring instead gives an
ideal enumeration: form all principal ideals as row lattices containing
the modulus lattice, close under sums and filter for invariance under
the full top. This small-component algorithm was superseded by the maximal invariant
sublattice traversal described below.

The field and primary multiplier lifts now try certifying vanishing
first cohomology on the composition factors of the residue-field
permutation module, for relevant primes. The long exact sequence gives
vanishing on every subquotient if it vanishes on the simple factors.
For a primary multiplier quotient, its successive elementary abelian
layers are quotients of the residue-field permutation module. Applying
the same argument to the filtration proves vanishing on the whole
primary quotient. Uncertified components continue through the usual
cohomology solver. The normalizer action is built only for kernels
having more than one cohomology class; the unique class, when it is
the only one, is necessarily the split class.

For affine lifts the same monomial generator is often used by many
different sections. Cache its lift and scalar properties for the fixed
top and coordinate system. If the full translation module is selected,
one nonzero coordinate translation suffices alongside the section,
since the top is transitive on coordinates. This constructs the same
permutation group without materializing a full translation basis.
Finally, for an untwisted scalar section the natural permutation module
splits into its trivial and augmentation summands when the
characteristic is prime to the degree. When the augmentation is
irreducible and the point stabilizer has no homomorphism to the
additive field, Shapiro's lemma certifies vanishing of first cohomology
on the natural permutation module and both summands, hence on their
quotients. The code tests these hypotheses before taking the shortcut.

The [benchmark](../benchmarks/pq_affine_optimizations/README.md) records
the measured effect in ten difficult degrees, including six with
neither prime equal to 3.

## Nonsemisimple ideals and direct scalar translation orbits

The next follow-up replaces the earlier small-component ideal traversal
and expensive large-component subgroup fallback by descending through
maximal invariant sublattices. For solvable scalar tops it also enumerates
translation supports as binary necklaces under the induced cyclic
normalizer action, constructing one cyclic translation generator for
each orbit representative. The mathematical arguments, regression scope
and large-degree benchmarks are given in the
[follow-up notes](../benchmarks/nonsemisimple_translation/README.md).
