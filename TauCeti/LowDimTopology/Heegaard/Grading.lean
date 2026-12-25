/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.Algebra.Module.GradedModule.Monomial.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Finsupp.LSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Maslov gradings of the generators and of the flavor complexes

The relative Maslov grading of a Heegaard diagram
({module}`TauCeti.LowDimTopology.Heegaard.RelativeGrading`) assigns to generators $`x`, $`y` joined
by a domain $`D` the number $`\mu(D) - 2 \sum_i n_{z_i}(D)`. This file lifts it to a grading of the
generators and of the chain groups of all the flavors, and shows that the differentials have degree
$`-1` and that $`U` has degree $`-2`.

A *Maslov grading* ({forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading`) is a function
$`\operatorname{gr} : \operatorname{Generator} \to \mathbb{Q}` with
$`\operatorname{gr}(x) - \operatorname{gr}(y) = \mu(D) - 2 \sum_i n_{z_i}(D)` for every domain $`D`
from $`x` to $`y`. It computes the relative grading
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.relativeGrading_eq)}`IsMaslovGrading.relativeGrading_eq`),
and two Maslov gradings differ by a constant on each class of generators joined by domains
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.sub_eq_sub)}`IsMaslovGrading.sub_eq_sub`,
{forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_eq_add)}`IsMaslovGrading.exists_eq_add`).
One exists exactly when every domain $`E` from a generator to itself has
$`\mu(E) = 2 \sum_i n_{z_i}(E)`
({forward}`TauCeti.HeegaardRegionSystem.exists_isMaslovGrading_iff`); when the domains from a
generator to itself are normalized as in a singly pointed diagram of a closed surface, this says
that every periodic domain has Maslov index zero
({forward (full := TauCeti.HeegaardRegionSystem.exists_isMaslovGrading_iff_forall_periodicMaslovIndices_eq_bot)}`exists_isMaslovGrading_iff_forall_periodicMaslovIndices_eq_bot`).
On a geometric diagram the Maslov index of a periodic domain is the evaluation of $`c_1` of the
spin^c structure of the generator (not formalized here), so this is the case of torsion spin^c
structures, the case in which Ozsváth and Szabó grade the generators by integers. The grading is
$`\mathbb{Q}`-valued here because the combinatorial Maslov index is defined in $`\mathbb{Q}`,
although its value on every domain is an integer
({name}`TauCeti.HeegaardRegionSystem.IsDomainBetween.exists_maslovIndex_eq_intCast`); the Maslov
component of a knot grading is an integer-valued example
({name (scope := "TauCeti.LowDimTopology.Heegaard.Knot.EulerCharacteristic")}`TauCeti.HeegaardRegionSystem.IsKnotGrading.isMaslovGrading`).
When a periodic domain has nonzero Maslov index there is no Maslov grading, as for the genus-one
diagram of $`S^1 \times S^2` with its basepoint in a bigon, where two domains from one generator to
the other give $`\mu(D) - 2 n_z(D)` the values $`-1` and $`1`
({name (scope := "TauCeti.LowDimTopology.Heegaard.CircleTimesSphere")}`TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_circleTimesSphere_one`).

Without a Maslov grading the generators still carry a *Maslov grading modulo* a subgroup $`\Lambda`
of $`\mathbb{Q}` ({forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod`): a function
$`\operatorname{gr} : \operatorname{Generator} \to \mathbb{Q}` with
$`\operatorname{gr}(x) - \operatorname{gr}(y) \equiv \mu(D) - 2 \sum_i n_{z_i}(D) \pmod{\Lambda}`
for every domain $`D` from $`x` to $`y`. One exists exactly when every domain $`E` from a generator
to itself has $`\mu(E) - 2 \sum_i n_{z_i}(E) \in \Lambda`
({forward}`TauCeti.HeegaardRegionSystem.exists_isMaslovGradingMod_iff`), and with the normalization
of a singly pointed diagram exactly when $`\Lambda` contains the periodic Maslov indices of all
generators
({forward (full := TauCeti.HeegaardRegionSystem.exists_isMaslovGradingMod_iff_forall_periodicMaslovIndices_le)}`exists_isMaslovGradingMod_iff_forall_periodicMaslovIndices_le`).
On the generators joined by domains to a generator $`x_0` it exists modulo the periodic Maslov
indices at $`x_0` when every domain from $`x_0` to itself satisfies the normalization of the
relative grading, as in a singly pointed diagram
({name (full := TauCeti.HeegaardRegionSystem.maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton)}`maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton`)
({forward}`TauCeti.HeegaardRegionSystem.exists_coe_sub_eq_of_maslovIndex_sub_two_mul_sum_mem` with
$`\Lambda` these indices), the multiples of a natural number $`d`: this is the relative
$`\mathbb{Z} / d(s)` grading of Ozsváth and Szabó for a non-torsion spin^c structure $`s` (the
identification of $`d` with the divisibility of $`c_1(s)` is not formalized here). Modulo
$`\Lambda = \bot` it is a Maslov grading
({forward (full := TauCeti.HeegaardRegionSystem.isMaslovGradingMod_bot_iff)}`isMaslovGradingMod_bot_iff`).

A grading $`\operatorname{gr}` of the generators grades the chain groups with coefficients in any
commutative ring $`R`, such as {forward_lean}`𝔽₂ = ZMod 2` for the counts modulo two or
$`\mathbb{Z}` for the signed counts:

* $`\widehat{CF}`, by $`\operatorname{gr}` ({forward}`TauCeti.HeegaardRegionSystem.hatGrading`);
* $`CF^-` and $`CF^\infty`, in which $`U^k x` has degree $`\operatorname{gr}(x) - 2 k`
  ({forward}`TauCeti.HeegaardRegionSystem.minusGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityGrading`). Each is the grading of the $`R`-basis of
  the chains $`U^k x` by these degrees; for $`CF^-` this is an instance of the grading by any degree
  of the chains $`U^k x` ({name}`TauCeti.monomialGrading`);
* $`CF^+ = CF^\infty / CF^-`, by the images of the pieces of $`CF^\infty`
  ({forward}`TauCeti.HeegaardRegionSystem.plusGrading`). This is a grading because $`CF^-` is a
  homogeneous submodule of $`CF^\infty`.

In the notation $`[x, i] = U^{-i} x` of Ozsváth and Szabó this is their grading
$`\operatorname{gr}([x, i]) = \operatorname{gr}(x) + 2 i`, and $`U` lowers it by two
({forward (full := TauCeti.HeegaardRegionSystem.X_smul_mem_minusGradedPiece)}`X_smul_mem_minusGradedPiece`,
{forward (full := TauCeti.HeegaardRegionSystem.X_smul_mem_infinityGradedPiece)}`X_smul_mem_infinityGradedPiece`,
{forward (full := TauCeti.HeegaardRegionSystem.X_smul_mem_plusGrading_piece)}`X_smul_mem_plusGrading_piece`).
For a Maslov grading, the hat, minus, infinity and plus differentials over $`\mathbb{F}_2` have
degree $`-1`
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_hatDifferential)}`IsMaslovGrading.isHomogeneous_hatDifferential`,
{forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusDifferential)}`IsMaslovGrading.isHomogeneous_minusDifferential`,
{forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_infinityDifferential)}`IsMaslovGrading.isHomogeneous_infinityDifferential`,
{forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_plusDifferential)}`IsMaslovGrading.isHomogeneous_plusDifferential`):
a counted domain from $`x` to $`y` with $`n_z(D) = k` has Maslov index one, so it joins $`U^j x`, of
degree $`\operatorname{gr}(x) - 2 j`, to $`U^{j + k} y`, of degree
$`\operatorname{gr}(y) - 2 (j + k) = \operatorname{gr}(x) - 2 j - 1`. These degrees are proved for
any coefficients and any matrix whose coefficient from $`x` to $`y` involving $`U^k` vanishes unless
$`gr(x) - gr(y) \equiv 1 - 2 k (\operatorname{mod}(\Lambda))`
({forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_hat_of_apply_single_ne_zero)}`isHomogeneous_hat_of_apply_single_ne_zero`,
{forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_minus_of_coeff_apply_single_ne_zero)}`isHomogeneous_minus_of_coeff_apply_single_ne_zero`),
and passed from $`CF^-` to $`CF^\infty` and $`CF^+` for maps intertwined with such a differential by
the inclusion or the quotient map
({forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_infinity_of_apply_mapRange_toLaurent)}`isHomogeneous_infinity_of_apply_mapRange_toLaurent`,
{forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_plus_of_apply_mk)}`isHomogeneous_plus_of_apply_mk`).
The differentials over $`\mathbb{F}_2` are instances, and so are the signed differentials over
$`\mathbb{Z}` ({module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Grading`).

The maps of the short exact sequences relating the flavors
({module}`TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`) are homogeneous: the inclusion of
$`CF^-` into $`CF^\infty`
({forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_mapRange_toLaurent)}`isHomogeneous_mapRange_toLaurent`,
{forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_mapRange_toLaurent_minusGrading)}`isHomogeneous_mapRange_toLaurent_minusGrading`),
the quotient map onto $`CF^+`
({forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_mkQ_plusGrading)}`isHomogeneous_mkQ_plusGrading`,
an instance of {name}`TauCeti.InternalGrading.isHomogeneous_mkQ`) and setting $`U = 0`
({forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_mapRange_constantCoeff)}`isHomogeneous_mapRange_constantCoeff`,
{forward (full := TauCeti.HeegaardRegionSystem.reduceU_mem_hatGrading_piece)}`reduceU_mem_hatGrading_piece`)
have degree $`0`, and the inclusion of $`\widehat{CF}` into $`CF^+` has degree $`2`
({forward (full := TauCeti.HeegaardRegionSystem.isHomogeneous_hatToPlus)}`isHomogeneous_hatToPlus`),
since it sends $`x` to the class of $`U^{-1} x`. Our $`CF^-` is spanned by the $`U^k x` with
$`k \ge 0` rather than $`k > 0`, which is why this map, of degree $`0` in the conventions of Ozsváth
and Szabó, has degree $`2` here.

For a Maslov grading modulo $`\Lambda`, coarsening these gradings along
$`\mathbb{Q} \to \mathbb{Q} / \Lambda` ({name}`TauCeti.InternalGrading.coarsen`) grades the chain
groups by $`\mathbb{Q} / \Lambda`. In these gradings the four differentials have degree $`-1`
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_hatDifferential)}`IsMaslovGradingMod.isHomogeneous_hatDifferential`
and its three companions) and $`U` has degree $`-2`
({forward (full := TauCeti.HeegaardRegionSystem.X_smul_mem_coarsenGrading_minusGradedPiece)}`X_smul_mem_coarsenGrading_minusGradedPiece`,
{forward (full := TauCeti.HeegaardRegionSystem.X_smul_mem_coarsenGrading_infinityGradedPiece)}`X_smul_mem_coarsenGrading_infinityGradedPiece`,
{forward (full := TauCeti.HeegaardRegionSystem.X_smul_mem_coarsenGrading_plusGrading_piece)}`X_smul_mem_coarsenGrading_plusGrading_piece`,
and
{forward (full := TauCeti.HeegaardRegionSystem.T_smul_mem_coarsenGrading_infinityGradedPiece)}`T_smul_mem_coarsenGrading_infinityGradedPiece`
for every power of $`U` on $`CF^\infty`). The inclusion of $`CF^-` into $`CF^\infty` and the
quotient map onto $`CF^+` keep the coarsened degree
({forward (full := TauCeti.HeegaardRegionSystem.mapRange_toLaurent_mem_coarsenGrading_infinityGradedPiece)}`mapRange_toLaurent_mem_coarsenGrading_infinityGradedPiece`,
{forward (full := TauCeti.HeegaardRegionSystem.mk_mem_coarsenGrading_plusGrading_piece)}`mk_mem_coarsenGrading_plusGrading_piece`),
and the coarsened pieces of $`CF^+` are the images of those of $`CF^\infty`
({forward (full := TauCeti.HeegaardRegionSystem.mem_coarsenGrading_plusGrading_piece_iff)}`mem_coarsenGrading_plusGrading_piece_iff`).
The statements for Maslov gradings are the case $`\Lambda = \bot`, in which coarsening merges no
degrees ({name}`LinearMap.IsHomogeneous.of_coarsenGrading`).

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading`: a rational grading of the generators
  lifting the relative Maslov grading.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod`: a rational grading of the generators
  lifting the relative Maslov grading modulo a subgroup of $`\mathbb{Q}`.
* {forward}`TauCeti.HeegaardRegionSystem.minusGradedPiece`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityGradedPiece`: the homogeneous pieces of $`CF^-` and
  $`CF^\infty`.
* {forward}`TauCeti.HeegaardRegionSystem.hatGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.minusGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.plusGrading`: the internal gradings of $`\widehat{CF}`,
  $`CF^-`, $`CF^\infty` and $`CF^+`, with coefficients in a commutative ring.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.exists_isMaslovGrading_iff`: existence of Maslov gradings.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_eq_add`: their uniqueness up to a
  shift.
* {forward}`TauCeti.HeegaardRegionSystem.exists_isMaslovGradingMod_iff` and
  {forward}`TauCeti.HeegaardRegionSystem.exists_coe_sub_eq_of_maslovIndex_sub_two_mul_sum_mem`:
  existence of Maslov gradings modulo a subgroup, on all generators and on one class of
  generators; the latter gives the relative $`\mathbb{Z} / d` grading.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_hatDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_minusDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_infinityDifferential` and
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_plusDifferential`: the
  differentials have degree $`-1` modulo the subgroup.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_hatDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_infinityDifferential` and
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_plusDifferential`: the
  differentials have degree $`-1`.
* {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_hat_of_apply_single_ne_zero`,
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_minus_of_coeff_apply_single_ne_zero`,
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_infinity_of_apply_mapRange_toLaurent` and
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_plus_of_apply_mk`: the degree $`-1` modulo
  $`\Lambda` for any coefficients, for a map whose nonzero coefficients respect the grading, and
  passed along the inclusion of $`CF^-` into $`CF^\infty` and the quotient map onto $`CF^+` for maps
  intertwined with one of degree $`-1`.
* {forward}`TauCeti.HeegaardRegionSystem.finite_setOf_sub_two_mul_eq`,
  {forward}`TauCeti.HeegaardRegionSystem.finite_minusGradedPiece`: finitely many chains $`U^k x`
  have each degree, so the pieces of $`CF^-` are finitely generated.
* {forward}`TauCeti.HeegaardRegionSystem.exists_eq_add_two_mul_of_notMem_minusLattice`: the degree
  of a homogeneous chain of $`CF^\infty` outside $`CF^-` is $`\operatorname{gr}(x) + 2 (k + 1)` for
  one of its generators $`x`.
* {forward}`TauCeti.HeegaardRegionSystem.X_smul_mem_minusGradedPiece`,
  {forward}`TauCeti.HeegaardRegionSystem.X_smul_mem_infinityGradedPiece` and
  {forward}`TauCeti.HeegaardRegionSystem.X_smul_mem_plusGrading_piece`: $`U` has degree $`-2`, and
  {forward}`TauCeti.HeegaardRegionSystem.X_smul_mem_coarsenGrading_minusGradedPiece` and its two
  companions after coarsening.
* {forward}`TauCeti.HeegaardRegionSystem.X_smul_mem_minusGrading_homology_piece`,
  {forward}`TauCeti.HeegaardRegionSystem.X_smul_mem_infinityGrading_homology_piece` and
  {forward}`TauCeti.HeegaardRegionSystem.X_smul_mem_plusGrading_homology_piece`: $`U` lowers the
  degree of the homology of any homogeneous square-zero differential by two.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes $`CF^\infty`,
  $`CF^-`, $`CF^+`, and the grading $`\operatorname{gr}([x, i]) = \operatorname{gr}(x) + 2 i` for
  torsion spin^c structures), and the relative $`\mathbb{Z} / d(s)` grading for non-torsion spin^c
  structures.
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

section MaslovGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]

variable (H) in
/-- A *Maslov grading* of the generators: a rational grading {lean}`gr` whose differences are given
by every domain, $`\operatorname{gr}(x) - \operatorname{gr}(y) = \mu(D) - 2 \sum_i n_{z_i}(D)` for
each domain $`D` from $`x` to $`y`, where $`\mu` is the combinatorial Maslov index with region Euler
characteristics {lean}`χ`. With a single basepoint $`z` this is
$`gr(x) - gr(y) = \mu(D) - 2 n_z(D)`. Such a grading exists exactly when every domain from a
generator to itself has $`\mu(E) = 2 \sum_i n_{z_i}(E)`
({forward}`TauCeti.HeegaardRegionSystem.exists_isMaslovGrading_iff`), and it is then unique up to a
constant on each class of generators joined by domains. -/
structure IsMaslovGrading (χ : Region → ℤ) (gr : H.Generator → ℚ) : Prop where
  /-- The grading drops by $`\mu(D) - 2 \sum_i n_{z_i}(D)` along every domain {lean}`D`. -/
  sub_eq {x y : H.Generator} {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    gr x - gr y = H.maslovIndex χ x y D - 2 * ∑ z, (D (H.basepoint z) : ℚ)

variable {χ : Region → ℤ} {gr gr' : H.Generator → ℚ} {x y : H.Generator} {D E : Region → ℤ}

/-- If every domain {lean}`E` from a generator to itself has $`\mu(E) = 2 \sum_i n_{z_i}(E)`, the
normalization of the relative grading holds. -/
private theorem maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_forall
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E = 2 * ∑ z, (E (H.basepoint z) : ℚ))
    (x : H.Generator) (E : Region → ℤ) (hE : H.IsDomainBetween x x E) :
    H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x := by
  rw [hself x E hE, sub_self]
  exact zero_mem _

/-- If every domain $`E` from a generator to itself has $`\mu(E) = 2 \sum_i n_{z_i}(E)`, every
periodic domain has Maslov index zero at every generator. -/
private theorem maslovIndex_eq_zero_of_mem_periodicDomains_of_forall
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E = 2 * ∑ z, (E (H.basepoint z) : ℚ))
    {P : Region → ℤ} (hP : P ∈ H.periodicDomains) (x : H.Generator) :
    H.maslovIndex χ x x P = 0 := by
  obtain ⟨hxx, hz⟩ := (isDomainBetween_self_iff (x := x)).mpr hP
  simp [hself x P hxx, hz]

namespace IsMaslovGrading

/-- Shifting a Maslov grading by a constant gives a Maslov grading. -/
theorem add_const (h : H.IsMaslovGrading χ gr) (c : ℚ) :
    H.IsMaslovGrading χ fun x => gr x + c where
  sub_eq hD := by
    rw [← h.sub_eq hD]
    ring

end IsMaslovGrading

/-! ### Maslov gradings modulo a subgroup -/

variable (H) in
/-- A *Maslov grading modulo* a subgroup {lean}`Λ` of $`\mathbb{Q}`: a rational grading {lean}`gr`
of the generators whose differences are given by every domain modulo {lean}`Λ`,
$`\operatorname{gr}(x) - \operatorname{gr}(y) \equiv \mu(D) - 2 \sum_i n_{z_i}(D) \pmod{\Lambda}`
for each domain $`D` from $`x` to $`y`. Only the classes of the values $`\operatorname{gr}(x)` in
$`\mathbb{Q} / \Lambda` matter ({forward}`IsMaslovGradingMod.of_coe_eq`). For $`\Lambda = \bot` this
is a Maslov grading ({forward}`TauCeti.HeegaardRegionSystem.isMaslovGradingMod_bot_iff`). For
{lean}`Λ` the periodic Maslov indices, the multiples of the combinatorial divisibility $`d`
({name}`exists_periodicMaslovIndices_eq_zmultiples_natCast`), it is the relative $`\mathbb{Z} / d`
grading of Ozsváth and Szabó in a non-torsion spin^c sector, which exists on a class of generators
joined by domains when every domain from a generator of the class to itself satisfies the
normalization of the relative grading, as in a singly pointed diagram
({forward}`TauCeti.HeegaardRegionSystem.exists_coe_sub_eq_of_maslovIndex_sub_two_mul_sum_mem`). -/
structure IsMaslovGradingMod (Λ : AddSubgroup ℚ) (χ : Region → ℤ) (gr : H.Generator → ℚ) :
    Prop where
  /-- Modulo {lean}`Λ`, the grading drops by $`\mu(D) - 2 \sum_i n_{z_i}(D)` along every domain
  {lean}`D`.
-/
  coe_sub_eq {x y : H.Generator} {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    ((gr x - gr y : ℚ) : ℚ ⧸ Λ) =
      ((H.maslovIndex χ x y D - 2 * ∑ z, (D (H.basepoint z) : ℚ) : ℚ) : ℚ ⧸ Λ)

variable {Λ Λ' : AddSubgroup ℚ}

/-- A Maslov grading is a Maslov grading modulo every subgroup. -/
theorem IsMaslovGrading.isMaslovGradingMod (h : H.IsMaslovGrading χ gr) (Λ : AddSubgroup ℚ) :
    H.IsMaslovGradingMod Λ χ gr where
  coe_sub_eq hD := by rw [h.sub_eq hD]

namespace IsMaslovGradingMod

/-- Modulo {lean}`Λ`, the grading drops by $`\mu(D) - 2 \sum_i n_{z_i}(D)` along every domain
{lean}`D`, in the form of a membership in {lean}`Λ`. -/
theorem sub_sub_mem (h : H.IsMaslovGradingMod Λ χ gr) (hD : H.IsDomainBetween x y D) :
    gr x - gr y - (H.maslovIndex χ x y D - 2 * ∑ z, (D (H.basepoint z) : ℚ)) ∈ Λ :=
  QuotientAddGroup.eq_iff_sub_mem.mp (h.coe_sub_eq hD)

/-- A Maslov grading modulo {lean}`Λ` is a Maslov grading modulo every larger subgroup. -/
theorem mono (h : H.IsMaslovGradingMod Λ χ gr) (hΛ : Λ ≤ Λ') : H.IsMaslovGradingMod Λ' χ gr where
  coe_sub_eq hD := QuotientAddGroup.eq_iff_sub_mem.mpr (hΛ (h.sub_sub_mem hD))

/-- A Maslov grading modulo {lean}`Λ` only depends on the classes of its values modulo {lean}`Λ`. -/
theorem of_coe_eq (h : H.IsMaslovGradingMod Λ χ gr)
    (hgr : ∀ x, (gr' x : ℚ ⧸ Λ) = gr x) : H.IsMaslovGradingMod Λ χ gr' where
  coe_sub_eq hD := by rw [QuotientAddGroup.mk_sub, hgr, hgr, ← QuotientAddGroup.mk_sub,
    h.coe_sub_eq hD]

/-- Shifting a Maslov grading modulo {lean}`Λ` by a constant gives a Maslov grading modulo
{lean}`Λ`. -/
theorem add_const (h : H.IsMaslovGradingMod Λ χ gr) (c : ℚ) :
    H.IsMaslovGradingMod Λ χ fun x => gr x + c where
  coe_sub_eq hD := by rw [← h.coe_sub_eq hD, add_sub_add_right_eq_sub]

/-- Two Maslov gradings modulo {lean}`Λ` differ by the same amount modulo {lean}`Λ` at generators
joined by a domain. -/
theorem coe_sub_eq_coe_sub (h : H.IsMaslovGradingMod Λ χ gr) (h' : H.IsMaslovGradingMod Λ χ gr')
    (hD : H.IsDomainBetween x y D) :
    ((gr' x - gr x : ℚ) : ℚ ⧸ Λ) = ((gr' y - gr y : ℚ) : ℚ ⧸ Λ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  convert sub_mem (h'.sub_sub_mem hD) (h.sub_sub_mem hD) using 1
  ring

/-- *Maslov gradings modulo {lean}`Λ` are unique up to an overall shift modulo {lean}`Λ`.* When
every two generators are joined by a domain, two Maslov gradings modulo {lean}`Λ` differ by a
constant modulo {lean}`Λ`. -/
theorem exists_coe_eq_add (h : H.IsMaslovGradingMod Λ χ gr) (h' : H.IsMaslovGradingMod Λ χ gr')
    (hconn : ∀ x y : H.Generator, ∃ D, H.IsDomainBetween x y D) :
    ∃ c : ℚ, ∀ x, (gr' x : ℚ ⧸ Λ) = ((gr x + c : ℚ) : ℚ ⧸ Λ) := by
  rcases isEmpty_or_nonempty H.Generator with hH | ⟨⟨x₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  refine ⟨gr' x₀ - gr x₀, fun x => ?_⟩
  obtain ⟨D, hD⟩ := hconn x x₀
  rw [QuotientAddGroup.eq_iff_sub_mem]
  convert QuotientAddGroup.eq_iff_sub_mem.mp (h.coe_sub_eq_coe_sub h' hD) using 1
  ring

/-- In the presence of a Maslov grading modulo {lean}`Λ`, a domain {lean}`E` from a generator to
itself has $`\mu(E) - 2 \sum_i n_{z_i}(E)` in {lean}`Λ`. -/
theorem maslovIndex_sub_two_mul_sum_mem (h : H.IsMaslovGradingMod Λ χ gr)
    (hE : H.IsDomainBetween x x E) :
    H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ Λ := by
  simpa using neg_mem (h.sub_sub_mem hE)

/-- In the presence of a Maslov grading modulo {lean}`Λ`, the periodic Maslov indices at every
generator lie in {lean}`Λ`. -/
theorem periodicMaslovIndices_le (h : H.IsMaslovGradingMod Λ χ gr) (x : H.Generator) :
    H.periodicMaslovIndices χ x ≤ Λ := fun q hq => by
  obtain ⟨P, hP, rfl⟩ := mem_periodicMaslovIndices_iff.mp hq
  obtain ⟨hxx, hz⟩ := (isDomainBetween_self_iff (x := x)).mpr hP
  simpa [hz] using h.maslovIndex_sub_two_mul_sum_mem hxx

/-- Modulo {lean}`Λ`, a Maslov grading modulo {lean}`Λ` computes the relative grading of generators
joined by a domain: $`gr(x, y) \equiv gr(x) - gr(y)`. -/
theorem coe_relativeGrading_eq (h : H.IsMaslovGradingMod Λ χ gr)
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)
    (hD : H.IsDomainBetween x y D) :
    (H.relativeGrading χ x y : ℚ ⧸ Λ) = ((gr x - gr y : ℚ) : ℚ ⧸ Λ) := by
  have hrel := h.periodicMaslovIndices_le x
    (QuotientAddGroup.eq_iff_sub_mem.mp (hD.coe_relativeGrading_eq hself))
  rw [QuotientAddGroup.eq_iff_sub_mem]
  convert sub_mem hrel (h.sub_sub_mem hD) using 1
  ring

/-- *The hat differential lowers a Maslov grading modulo {lean}`Λ` by one.* A nonzero coefficient of
the hat differential from {lean}`x` to {lean}`y` forces
$`gr(x) - gr(y) \equiv 1 (\operatorname{mod}(\Lambda))`. -/
theorem coe_sub_eq_one_of_hatCoefficient_ne_zero (h : H.IsMaslovGradingMod Λ χ gr)
    (hc : H.hatCoefficient χ x y ≠ 0) : ((gr x - gr y : ℚ) : ℚ ⧸ Λ) = ((1 : ℚ) : ℚ ⧸ Λ) := by
  obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hc
  obtain ⟨hD, hz, -, hμ⟩ := mem_hatDomains_iff.mp hD
  simp [h.coe_sub_eq hD, hμ, hz]

/-- *The minus differential lowers a Maslov grading modulo {lean}`Λ` by one.* A term $`U^k y` of the
minus differential of {lean}`x` has $`gr(x) - gr(y) \equiv 1 - 2 k (\operatorname{mod}(\Lambda))`.
-/
theorem coe_sub_eq_one_sub_two_mul_of_coeff_minusCoefficient_ne_zero
    (h : H.IsMaslovGradingMod Λ χ gr) {k : ℕ} (hc : (H.minusCoefficient χ x y).coeff k ≠ 0) :
    ((gr x - gr y : ℚ) : ℚ ⧸ Λ) = ((1 - 2 * k : ℚ) : ℚ ⧸ Λ) := by
  obtain ⟨D, hD, hk⟩ := exists_mem_minusDomains_of_coeff_minusCoefficient_ne_zero hc
  obtain ⟨hD, -, hμ⟩ := mem_minusDomains_iff.mp hD
  rw [h.coe_sub_eq hD, hμ, ← Int.cast_sum, hk, Int.cast_natCast]

end IsMaslovGradingMod

/-- *Maslov gradings modulo the trivial subgroup are Maslov gradings.* -/
@[simp]
theorem isMaslovGradingMod_bot_iff : H.IsMaslovGradingMod ⊥ χ gr ↔ H.IsMaslovGrading χ gr := by
  refine ⟨fun h => ⟨fun hD => ?_⟩, fun h => h.isMaslovGradingMod ⊥⟩
  exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp (h.sub_sub_mem hD))

namespace IsMaslovGrading

/-! The following statements about Maslov gradings are the case $`\Lambda = \bot` of those about
Maslov gradings modulo $`\Lambda`. -/

/-- Two Maslov gradings differ by the same amount at generators joined by a domain. -/
theorem sub_eq_sub (h : H.IsMaslovGrading χ gr) (h' : H.IsMaslovGrading χ gr')
    (hD : H.IsDomainBetween x y D) : gr' x - gr x = gr' y - gr y :=
  QuotientAddGroup.mk'_bot_injective
    ((h.isMaslovGradingMod ⊥).coe_sub_eq_coe_sub (h'.isMaslovGradingMod ⊥) hD)

/-- *Maslov gradings are unique up to an overall shift.* When every two generators are joined
by a domain, two Maslov gradings differ by a constant. -/
theorem exists_eq_add (h : H.IsMaslovGrading χ gr) (h' : H.IsMaslovGrading χ gr')
    (hconn : ∀ x y : H.Generator, ∃ D, H.IsDomainBetween x y D) :
    ∃ c : ℚ, gr' = fun x => gr x + c := by
  obtain ⟨c, hc⟩ := (h.isMaslovGradingMod ⊥).exists_coe_eq_add (h'.isMaslovGradingMod ⊥) hconn
  exact ⟨c, funext fun x => QuotientAddGroup.mk'_bot_injective (hc x)⟩

/-- In the presence of a Maslov grading, a domain {lean}`E` from a generator to itself has Maslov
index $`2 \sum_i n_{z_i}(E)`. -/
theorem maslovIndex_self_eq_two_mul_sum (h : H.IsMaslovGrading χ gr)
    (hE : H.IsDomainBetween x x E) :
    H.maslovIndex χ x x E = 2 * ∑ z, (E (H.basepoint z) : ℚ) :=
  sub_eq_zero.mp
    (AddSubgroup.mem_bot.mp ((h.isMaslovGradingMod ⊥).maslovIndex_sub_two_mul_sum_mem hE))

/-- In the presence of a Maslov grading, every periodic domain has Maslov index zero at every
generator. -/
theorem maslovIndex_eq_zero_of_mem_periodicDomains (h : H.IsMaslovGrading χ gr)
    {P : Region → ℤ} (hP : P ∈ H.periodicDomains) (x : H.Generator) :
    H.maslovIndex χ x x P = 0 :=
  maslovIndex_eq_zero_of_mem_periodicDomains_of_forall
    (fun _ _ => h.maslovIndex_self_eq_two_mul_sum) hP x

/-- In the presence of a Maslov grading, the periodic Maslov indices vanish at every generator, so
the relative grading is well defined in $`\mathbb{Q}` rather than only modulo them. -/
theorem periodicMaslovIndices_eq_bot (h : H.IsMaslovGrading χ gr) (x : H.Generator) :
    H.periodicMaslovIndices χ x = ⊥ :=
  le_bot_iff.mp ((h.isMaslovGradingMod ⊥).periodicMaslovIndices_le x)

/-- A Maslov grading computes the relative grading of generators joined by a domain:
$`\operatorname{gr}(x, y) = \operatorname{gr}(x) - \operatorname{gr}(y)`. -/
theorem relativeGrading_eq (h : H.IsMaslovGrading χ gr) (hD : H.IsDomainBetween x y D) :
    H.relativeGrading χ x y = gr x - gr y :=
  QuotientAddGroup.mk'_bot_injective
    ((h.isMaslovGradingMod ⊥).coe_relativeGrading_eq
      (maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_forall
        fun _ _ => h.maslovIndex_self_eq_two_mul_sum) hD)

/-- *The minus differential lowers a Maslov grading by one.* A term $`U^k y` of the minus
differential of {lean}`x` has $`\operatorname{gr}(x) - \operatorname{gr}(y) = 1 - 2 k`. -/
theorem sub_eq_one_sub_two_mul_of_coeff_minusCoefficient_ne_zero (h : H.IsMaslovGrading χ gr)
    {k : ℕ} (hc : (H.minusCoefficient χ x y).coeff k ≠ 0) : gr x - gr y = 1 - 2 * k :=
  QuotientAddGroup.mk'_bot_injective
    ((h.isMaslovGradingMod ⊥).coe_sub_eq_one_sub_two_mul_of_coeff_minusCoefficient_ne_zero hc)

/-- *The hat differential lowers a Maslov grading by one.* A nonzero coefficient of the hat
differential from {lean}`x` to {lean}`y` forces $`\operatorname{gr}(x) - \operatorname{gr}(y) = 1`.
-/
theorem sub_eq_one_of_hatCoefficient_ne_zero (h : H.IsMaslovGrading χ gr)
    (hc : H.hatCoefficient χ x y ≠ 0) : gr x - gr y = 1 :=
  QuotientAddGroup.mk'_bot_injective
    ((h.isMaslovGradingMod ⊥).coe_sub_eq_one_of_hatCoefficient_ne_zero hc)

end IsMaslovGrading

/-- For domains {lean}`D` from {lean}`r` to {lean}`x`, {lean}`E` from {lean}`x` to {lean}`y` and
{lean}`F` from {lean}`r` to {lean}`y`, the domain $`D + E - F` from {lean}`r` to itself has
$`\mu - 2 \sum_i n_{z_i}` equal to the alternating sum of the values of {lean}`D`, {lean}`E` and
{lean}`F`.
-/
private theorem maslovIndex_sub_two_mul_sum_add_add_neg {r : H.Generator} {F : Region → ℤ}
    (hD : H.IsDomainBetween r x D) (hE : H.IsDomainBetween x y E)
    (hF : H.IsDomainBetween r y F) :
    H.maslovIndex χ r r (D + (E + -F)) - 2 * ∑ z, ((D + (E + -F)) (H.basepoint z) : ℚ) =
      H.maslovIndex χ r x D - 2 * ∑ z, (D (H.basepoint z) : ℚ) +
        (H.maslovIndex χ x y E - 2 * ∑ z, (E (H.basepoint z) : ℚ)) -
        (H.maslovIndex χ r y F - 2 * ∑ z, (F (H.basepoint z) : ℚ)) := by
  rw [hD.maslovIndex_add χ (hE.add hF.neg), hE.maslovIndex_add χ hF.neg, maslovIndex_neg]
  simp only [Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

/-- *Existence of Maslov gradings modulo {lean}`Λ`.* The generators carry a Maslov grading modulo
{lean}`Λ` exactly when every domain $`E` from a generator to itself has
$`\mu(E) - 2 \sum_i n_{z_i}(E)` in {lean}`Λ`. -/
theorem exists_isMaslovGradingMod_iff :
    (∃ gr, H.IsMaslovGradingMod Λ χ gr) ↔ ∀ (x : H.Generator) (E : Region → ℤ),
      H.IsDomainBetween x x E → H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ Λ := by
  refine ⟨fun ⟨_, h⟩ _ _ hE => h.maslovIndex_sub_two_mul_sum_mem hE, fun hself => ?_⟩
  -- Being joined by a domain is an equivalence relation on generators.
  let s : Setoid H.Generator :=
    { r := fun x y => ∃ D, H.IsDomainBetween x y D
      iseqv := ⟨fun x => ⟨0, isDomainBetween_zero x⟩, fun ⟨D, hD⟩ => ⟨-D, hD.neg⟩,
        fun ⟨D, hD⟩ ⟨E, hE⟩ => ⟨D + E, hD.add hE⟩⟩ }
  -- A chosen domain from the representative of the class of each generator to the generator.
  choose D hD using fun y : H.Generator => Quotient.mk_out (s := s) y
  refine ⟨fun y => -(H.maslovIndex χ (Quotient.mk s y).out y (D y) -
      2 * ∑ z, (D y (H.basepoint z) : ℚ)),
    ⟨fun {x y E} hE => QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩⟩
  -- `D x + E - D y` runs from the common representative to itself.
  have hxy : (Quotient.mk s x).out = (Quotient.mk s y).out :=
    congrArg Quotient.out (Quotient.sound ⟨E, hE⟩)
  have hDx := hD x
  rw [hxy] at hDx
  have h := neg_mem (hself _ _ (hDx.add (hE.add (hD y).neg)))
  rw [maslovIndex_sub_two_mul_sum_add_add_neg hDx hE (hD y)] at h
  convert h using 1
  simp only [hxy]
  ring

/-- When every domain from a generator to itself satisfies the normalization of the relative
grading, as in a singly pointed diagram of a closed surface of genus {lean}`n`
({name}`maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton`), the generators
carry a Maslov grading modulo {lean}`Λ` exactly when the periodic Maslov indices at every generator
lie in {lean}`Λ`. On a geometric diagram this asks {lean}`Λ` to contain the values of $`c_1` of the
spin^c structures of the generators on $`H_2(Y; \mathbb{Z})`. -/
theorem exists_isMaslovGradingMod_iff_forall_periodicMaslovIndices_le
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x) :
    (∃ gr, H.IsMaslovGradingMod Λ χ gr) ↔ ∀ x : H.Generator, H.periodicMaslovIndices χ x ≤ Λ :=
  ⟨fun ⟨_, h⟩ x => h.periodicMaslovIndices_le x,
    fun h => exists_isMaslovGradingMod_iff.mpr fun x E hE => h x (hself x E hE)⟩

/-- *Maslov gradings modulo {lean}`Λ` on one class of generators, and the relative $`\mathbb{Z} / d`
grading.* When every domain $`E` from {lean}`x₀` to itself has $`\mu(E) - 2 \sum_i n_{z_i}(E)` in
{lean}`Λ`, the generators joined by domains to {lean}`x₀` carry a grading $`\operatorname{gr}` with
$`\operatorname{gr}(x) - \operatorname{gr}(y) \equiv \mu(D) - 2 \sum_i n_{z_i}(D)` modulo {lean}`Λ`
for every domain $`D` from $`x` to $`y`. When every generator is joined to {lean}`x₀`,
$`\operatorname{gr}` is a Maslov grading modulo {lean}`Λ`.

For {lean}`Λ` the periodic Maslov indices at {lean}`x₀`, the multiples of some natural number $`d`
({name}`exists_periodicMaslovIndices_eq_zmultiples_natCast`), the hypothesis is the normalization of
the relative grading at {lean}`x₀`, and $`\operatorname{gr}` is the relative $`\mathbb{Z} / d`
grading. On a geometric diagram the generators joined to {lean}`x₀` are those of one spin^c
structure $`s` and $`d = d(s)` is the divisibility of $`c_1(s)` (not formalized here). -/
theorem exists_coe_sub_eq_of_maslovIndex_sub_two_mul_sum_mem {x₀ : H.Generator}
    (hself : ∀ E : Region → ℤ, H.IsDomainBetween x₀ x₀ E →
      H.maslovIndex χ x₀ x₀ E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ Λ) :
    ∃ gr : H.Generator → ℚ, ∀ {x y : H.Generator} {D E : Region → ℤ},
      H.IsDomainBetween x₀ x E → H.IsDomainBetween x y D →
      ((gr x - gr y : ℚ) : ℚ ⧸ Λ) =
        ((H.maslovIndex χ x y D - 2 * ∑ z, (D (H.basepoint z) : ℚ) : ℚ) : ℚ ⧸ Λ) := by
  classical
  -- Grade each generator joined to `x₀` by minus the value of a chosen domain from `x₀` to it.
  refine ⟨fun y => if hy : ∃ F, H.IsDomainBetween x₀ y F then
      -(H.maslovIndex χ x₀ y hy.choose - 2 * ∑ z, (hy.choose (H.basepoint z) : ℚ)) else 0,
    fun {x y D E} hE hD => QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
  have hx : ∃ F, H.IsDomainBetween x₀ x F := ⟨E, hE⟩
  have hy : ∃ F, H.IsDomainBetween x₀ y F := ⟨E + D, hE.add hD⟩
  -- The chosen domain to `x`, then `D`, then back along the chosen domain to `y`, is periodic.
  have h := neg_mem (hself _ (hx.choose_spec.add (hD.add hy.choose_spec.neg)))
  rw [maslovIndex_sub_two_mul_sum_add_add_neg hx.choose_spec hD hy.choose_spec] at h
  convert h using 1
  simp only [dite_eq_left hx, dite_eq_left hy]
  ring

/-- *Existence of Maslov gradings.* The generators carry a Maslov grading exactly when every domain
$`E` from a generator to itself has $`\mu(E) = 2 \sum_i n_{z_i}(E)`: this is the case
$`\Lambda = \bot` of {name}`TauCeti.HeegaardRegionSystem.exists_isMaslovGradingMod_iff`. -/
theorem exists_isMaslovGrading_iff :
    (∃ gr, H.IsMaslovGrading χ gr) ↔ ∀ (x : H.Generator) (E : Region → ℤ),
      H.IsDomainBetween x x E → H.maslovIndex χ x x E = 2 * ∑ z, (E (H.basepoint z) : ℚ) := by
  simp only [← isMaslovGradingMod_bot_iff, exists_isMaslovGradingMod_iff, AddSubgroup.mem_bot,
    sub_eq_zero]

/-- When every domain from a generator to itself satisfies the normalization of the relative
grading, as in a singly pointed diagram of a closed surface of genus {lean}`n`
({name}`maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton`), the generators
carry a Maslov grading exactly when the periodic Maslov indices vanish at every generator. On a
geometric diagram this is the condition that $`c_1` of the spin^c structures of the generators is
torsion. -/
theorem exists_isMaslovGrading_iff_forall_periodicMaslovIndices_eq_bot
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x) :
    (∃ gr, H.IsMaslovGrading χ gr) ↔ ∀ x : H.Generator, H.periodicMaslovIndices χ x = ⊥ := by
  simpa only [← isMaslovGradingMod_bot_iff, le_bot_iff] using
    exists_isMaslovGradingMod_iff_forall_periodicMaslovIndices_le (Λ := ⊥) hself

end MaslovGrading

section ChainGrading

variable (H) (R : Type*) [CommRing R] (gr : H.Generator → ℚ)

/-- The grading of $`\widehat{CF}` by a grading {lean}`gr` of the generators: the free grading
{name}`TauCeti.InternalGrading.finsupp` placing each generator $`x` in degree
$`\operatorname{gr}(x)`, whose degree-$`q` piece consists of the chains supported on the generators
of degree $`q`. -/
noncomputable abbrev hatGrading : InternalGrading R (H.Generator →₀ R) ℚ :=
  InternalGrading.finsupp R gr

/-- The degree-{lean}`q` piece of $`CF^-` for a grading {lean}`gr` of the generators: the span of
the chains $`U^k x` with $`\operatorname{gr}(x) - 2 k = q`. -/
noncomputable def minusGradedPiece (q : ℚ) : Submodule R (H.Generator →₀ R[X]) :=
  monomialGradedPiece R (fun x k => gr x - 2 * k) q

/-- The degree-{lean}`q` piece of $`CF^\infty` for a grading {lean}`gr` of the generators: the span
of the chains $`U^k x`, $`k \in \mathbb{Z}`, with $`\operatorname{gr}(x) - 2 k = q`. -/
noncomputable def infinityGradedPiece (q : ℚ) :
    Submodule R (H.Generator →₀ R[T;T⁻¹]) :=
  Submodule.span R
    (Finsupp.basis (fun _ : H.Generator => AddMonoidAlgebra.basis ℤ R) ''
      {i | gr i.1 - 2 * i.2 = q})

variable {H R gr}

/-- The pieces of $`CF^-` are the monomial pieces for the degree $`\operatorname{gr}(x) - 2 k` of
$`U^k x`. -/
theorem minusGradedPiece_eq_monomialGradedPiece :
    H.minusGradedPiece R gr = monomialGradedPiece R fun x k => gr x - 2 * k :=
  (rfl)

/-- A chain of $`CF^-` lies in the piece of degree {lean}`k` of the grading coarsened along
$`f : \mathbb{Q} \to \kappa` exactly when each of its terms $`U^j x` has
$`f(\operatorname{gr}(x) - 2 j) = k`. -/
@[simp]
theorem mem_coarsenGrading_minusGradedPiece_iff {κ : Type*} {f : ℚ → κ} {k : κ}
    {c : H.Generator →₀ R[X]} :
    c ∈ coarsenGrading (H.minusGradedPiece R gr) f k ↔
      ∀ x (j : ℕ), (c x).coeff j ≠ 0 → f (gr x - 2 * j) = k := by
  have h := coarsenGrading_span_image_fiber (R := R) f
    (Finsupp.basis fun _ : H.Generator => basisMonomials R)
    fun i : (Σ _ : H.Generator, ℕ) => gr i.1 - 2 * i.2
  rw [minusGradedPiece_eq_monomialGradedPiece, monomialGradedPiece_eq_span]
  simp only [h, Module.Basis.mem_span_image]
  simp [Set.subset_def, basisMonomials, Sigma.forall]

/-- A chain of $`CF^\infty` lies in the piece of degree {lean}`k` of the grading coarsened along
$`f : \mathbb{Q} \to \kappa` exactly when each of its terms $`U^j x` has
$`f(\operatorname{gr}(x) - 2 j) = k`. -/
@[simp]
theorem mem_coarsenGrading_infinityGradedPiece_iff {κ : Type*} {f : ℚ → κ} {k : κ}
    {c : H.Generator →₀ R[T;T⁻¹]} :
    c ∈ coarsenGrading (H.infinityGradedPiece R gr) f k ↔
      ∀ x (j : ℤ), (c x).coeff j ≠ 0 → f (gr x - 2 * j) = k := by
  have h := coarsenGrading_span_image_fiber (R := R) f
    (Finsupp.basis fun _ : H.Generator => AddMonoidAlgebra.basis ℤ R)
    fun i : (Σ _ : H.Generator, ℤ) => gr i.1 - 2 * i.2
  unfold infinityGradedPiece
  simp only [h, Module.Basis.mem_span_image]
  simp [Set.subset_def, AddMonoidAlgebra.basis, Sigma.forall]

/-- A chain of $`CF^-` has degree {lean}`q` exactly when each of its terms $`U^k x` has
$`\operatorname{gr}(x) - 2 k = q`. -/
@[simp]
theorem mem_minusGradedPiece_iff {q : ℚ} {c : H.Generator →₀ R[X]} :
    c ∈ H.minusGradedPiece R gr q ↔ ∀ x (k : ℕ), (c x).coeff k ≠ 0 → gr x - 2 * k = q :=
  mem_monomialGradedPiece_iff

/-- A chain of $`CF^\infty` has degree {lean}`q` exactly when each of its terms $`U^k x` has
$`\operatorname{gr}(x) - 2 k = q`. -/
@[simp]
theorem mem_infinityGradedPiece_iff {q : ℚ} {c : H.Generator →₀ R[T;T⁻¹]} :
    c ∈ H.infinityGradedPiece R gr q ↔ ∀ x (k : ℤ), (c x).coeff k ≠ 0 → gr x - 2 * k = q := by
  simpa using mem_coarsenGrading_infinityGradedPiece_iff (f := id) (k := q) (c := c)

/-- Shifting a grading of the generators by {lean}`c` shifts the pieces of $`CF^\infty` by
{lean}`c`: a chain has degree {lean}`q` for $`\operatorname{gr} + c` exactly when it has degree
$`q - c` for {lean}`gr`. -/
theorem infinityGradedPiece_add_const (c q : ℚ) :
    H.infinityGradedPiece R (fun x => gr x + c) q = H.infinityGradedPiece R gr (q - c) := by
  ext y
  simp only [mem_infinityGradedPiece_iff]
  exact forall₃_congr fun x k _ => ⟨fun h => by linarith, fun h => by linarith⟩

variable (H R gr) in
/-- The grading of $`CF^-` by a grading {lean}`gr` of the generators, in which $`U^k x` has degree
$`\operatorname{gr}(x) - 2 k`. -/
noncomputable def minusGrading : InternalGrading R (H.Generator →₀ R[X]) ℚ :=
  monomialGrading R fun x k => gr x - 2 * k

variable (H R gr) in
/-- The grading of $`CF^\infty` by a grading {lean}`gr` of the generators, in which $`U^k x` has
degree $`\operatorname{gr}(x) - 2 k` for every integer $`k`. -/
noncomputable def infinityGrading :
    InternalGrading R (H.Generator →₀ R[T;T⁻¹]) ℚ where
  piece := H.infinityGradedPiece R gr
  isInternal := (Finsupp.basis fun _ : H.Generator => AddMonoidAlgebra.basis ℤ R)
    |>.isInternal_span_image_fiber fun i => gr i.1 - 2 * i.2

@[simp]
theorem minusGrading_piece : (H.minusGrading R gr).piece = H.minusGradedPiece R gr :=
  monomialGrading_piece

@[simp]
theorem infinityGrading_piece : (H.infinityGrading R gr).piece = H.infinityGradedPiece R gr :=
  (rfl)

/-- The chain $`U^k x` of $`CF^-` has degree $`\operatorname{gr}(x) - 2 k`. -/
theorem single_X_pow_mem_minusGradedPiece (x : H.Generator) (k : ℕ) :
    Finsupp.single x (X ^ k : R[X]) ∈ H.minusGradedPiece R gr (gr x - 2 * k) :=
  single_X_pow_mem_monomialGradedPiece x k

/-- *Finitely many chains $`U^k x` of $`CF^-` have a given degree*: each generator $`x`
contributes at most one chain $`U^k x` of degree {lean}`q`. -/
theorem finite_setOf_sub_two_mul_eq (q : ℚ) :
    {xk : H.Generator × ℕ | gr xk.1 - 2 * (xk.2 : ℚ) = q}.Finite :=
  Set.Finite.of_finite_image (Set.toFinite _)
    fun xk (hxk : gr xk.1 - 2 * (xk.2 : ℚ) = q) yl (hyl : gr yl.1 - 2 * (yl.2 : ℚ) = q) h =>
      Prod.ext h <| by
        rw [h] at hxk
        exact_mod_cast (by linarith : (xk.2 : ℚ) = yl.2)

/-- *The pieces of $`CF^-` are finitely generated*: each generator $`x` contributes at most one
chain $`U^k x` of a given degree. -/
instance finite_minusGradedPiece (q : ℚ) : Module.Finite R (H.minusGradedPiece R gr q) :=
  finite_monomialGradedPiece (finite_setOf_sub_two_mul_eq q)

/-- The chain $`U^k x` of $`CF^\infty`, for an integer {lean}`k`, has degree
$`\operatorname{gr}(x) - 2 k`. -/
theorem single_T_mem_infinityGradedPiece (x : H.Generator) (k : ℤ) :
    Finsupp.single x (T k : R[T;T⁻¹]) ∈ H.infinityGradedPiece R gr (gr x - 2 * k) := by
  rw [mem_infinityGradedPiece_iff]
  intro y j hj
  by_cases hy : y = x
  · subst hy
    simp only [Finsupp.single_eq_same, T_apply, ne_eq, ite_eq_right_iff,
      Classical.not_imp] at hj
    rw [hj.1]
  · simp [Finsupp.single_eq_of_ne hy] at hj

/-- *$`U` lowers the degree of $`CF^-` by two.* -/
theorem X_smul_mem_minusGradedPiece {q : ℚ} {c : H.Generator →₀ R[X]}
    (hc : c ∈ H.minusGradedPiece R gr q) : (X : R[X]) • c ∈ H.minusGradedPiece R gr (q - 2) :=
  X_smul_mem_monomialGradedPiece (fun x k => by push_cast; ring) hc

/-- *Multiplication by $`U^m` shifts the degree of $`CF^\infty` by $`-2 m`*, for every integer
{lean}`m`.
-/
theorem T_smul_mem_infinityGradedPiece {q : ℚ} {c : H.Generator →₀ R[T;T⁻¹]}
    (hc : c ∈ H.infinityGradedPiece R gr q) (m : ℤ) :
    (T m : R[T;T⁻¹]) • c ∈ H.infinityGradedPiece R gr (q - 2 * m) := by
  rw [mem_infinityGradedPiece_iff] at hc ⊢
  intro x k hk
  rw [smul_apply, smul_eq_mul, T_mul, coeff_mul_T] at hk
  have := hc x (k - m) hk
  push_cast at this
  linarith

/-- *$`U` lowers the degree of $`CF^\infty` by two.* -/
theorem X_smul_mem_infinityGradedPiece {q : ℚ} {c : H.Generator →₀ R[T;T⁻¹]}
    (hc : c ∈ H.infinityGradedPiece R gr q) :
    (X : R[X]) • c ∈ H.infinityGradedPiece R gr (q - 2) := by
  have hX : (X : R[X]) • c = (T 1 : R[T;T⁻¹]) • c := by
    ext x
    simp only [smul_apply, X_smul_eq_T_one_mul, smul_eq_mul]
  simpa [hX] using T_smul_mem_infinityGradedPiece hc 1

/-- *The inclusion of $`CF^-` into $`CF^\infty` has degree $`0`.* -/
theorem isHomogeneous_mapRange_toLaurent :
    LinearMap.IsHomogeneous
      (Finsupp.mapRange.linearMap (Algebra.linearMap R[X] R[T;T⁻¹]))
      (H.minusGradedPiece R gr) (H.infinityGradedPiece R gr) 0 := by
  -- Check the degree on the basis `U ^ k x` of `CF⁻`, which spans its pieces.
  rw [minusGradedPiece_eq_monomialGradedPiece, monomialGradedPiece_eq_span]
  refine LinearMap.isHomogeneous_span_iff.2 ?_
  rintro p _ ⟨⟨x, k⟩, hi, rfl⟩
  have hb : Finsupp.mapRange.linearMap (Algebra.linearMap R[X] R[T;T⁻¹])
      (Finsupp.basis (fun _ : H.Generator => basisMonomials R) ⟨x, k⟩) =
      Finsupp.single x (T k) := by
    simp [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C_mul_T]
  rw [hb, add_zero, ← hi]
  exact single_T_mem_infinityGradedPiece x k

/-- *The inclusion of $`CF^-` into $`CF^\infty` has degree $`0`* for the gradings
{name}`TauCeti.HeegaardRegionSystem.minusGrading` and
{name}`TauCeti.HeegaardRegionSystem.infinityGrading`. -/
theorem isHomogeneous_mapRange_toLaurent_minusGrading :
    LinearMap.IsHomogeneous
      (Finsupp.mapRange.linearMap (Algebra.linearMap R[X] R[T;T⁻¹]))
      (H.minusGrading R gr).piece (H.infinityGrading R gr).piece 0 := by
  rw [minusGrading_piece, infinityGrading_piece]
  exact isHomogeneous_mapRange_toLaurent

/-- *The inclusion of $`CF^-` into $`CF^\infty` preserves the degree after coarsening* along any map
$`f : \mathbb{Q} \to \kappa`, for instance modulo a subgroup of $`\mathbb{Q}`. -/
theorem mapRange_toLaurent_mem_coarsenGrading_infinityGradedPiece {κ : Type*} [AddMonoid κ]
    {f : ℚ → κ} {k : κ} {c : H.Generator →₀ R[X]}
    (hc : c ∈ coarsenGrading (H.minusGradedPiece R gr) f k) :
    Finsupp.mapRange toLaurent (map_zero _) c ∈
      coarsenGrading (H.infinityGradedPiece R gr) f k := by
  have heq : Finsupp.mapRange toLaurent (map_zero _) c =
      Finsupp.mapRange.linearMap (Algebra.linearMap R[X] R[T;T⁻¹]) c := by
    ext x
    simp [LaurentPolynomial.algebraMap_eq_toLaurent]
  simpa [heq] using (isHomogeneous_mapRange_toLaurent.coarsenGrading_zero f).map_mem hc

/-- *The inclusion of $`CF^-` into $`CF^\infty` preserves the degree.* -/
theorem mapRange_toLaurent_mem_infinityGradedPiece {q : ℚ} {c : H.Generator →₀ R[X]}
    (hc : c ∈ H.minusGradedPiece R gr q) :
    Finsupp.mapRange toLaurent (map_zero _) c ∈ H.infinityGradedPiece R gr q := by
  simpa using mapRange_toLaurent_mem_coarsenGrading_infinityGradedPiece (f := id) (k := q)
    (by simpa using hc)

/-- *Setting $`U = 0` has degree $`0`*: taking constant coefficients maps the degree-$`q` piece of
$`CF^-` to the degree-$`q` piece of $`\widehat{CF}`. -/
theorem isHomogeneous_mapRange_constantCoeff :
    LinearMap.IsHomogeneous (Finsupp.mapRange.linearMap (lcoeff R 0))
      (H.minusGradedPiece R gr) (H.hatGrading R gr).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [mem_minusGradedPiece_iff] at hc
  rw [add_zero, InternalGrading.mem_finsupp_piece_iff]
  intro x hx
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, lcoeff_apply] at hx
  simpa using hc x 0 hx

/-- *Setting $`U = 0` preserves the degree*: it maps the degree-{lean}`q` piece of $`CF^-` to the
degree-{lean}`q` piece of $`\widehat{CF}`. -/
theorem mapRange_constantCoeff_mem_hatGrading_piece {q : ℚ} {c : H.Generator →₀ R[X]}
    (hc : c ∈ H.minusGradedPiece R gr q) :
    Finsupp.mapRange constantCoeff (map_zero _) c ∈ (H.hatGrading R gr).piece q := by
  have heq : Finsupp.mapRange constantCoeff (map_zero _) c =
      Finsupp.mapRange.linearMap (lcoeff R 0) c := by
    ext x
    simp [coeff_zero_eq_eval_zero, constantCoeff_apply]
  simpa [heq] using isHomogeneous_mapRange_constantCoeff.map_mem hc

/-- *Setting $`U = 0` has degree $`0`*: {name}`TauCeti.HeegaardRegionSystem.reduceU` maps the
degree-{lean}`p` piece of $`CF^-` to the degree-$`p + 0` piece of $`\widehat{CF}`. It is only
semilinear, so this is stated on elements, in the form of the degree hypotheses of the homology-map
lemmas. -/
theorem reduceU_mem_hatGrading_piece ⦃p : ℚ⦄ ⦃c : H.Generator →₀ R[X]⦄
    (hc : c ∈ (H.minusGrading R gr).piece p) : H.reduceU c ∈ (H.hatGrading R gr).piece (p + 0) := by
  rw [minusGrading_piece] at hc
  simpa only [reduceU_apply, add_zero] using mapRange_constantCoeff_mem_hatGrading_piece hc

/-- The chains of $`CF^\infty` with polynomial coefficients are spanned by the chains $`U^k x` with
$`k \ge 0`. -/
private theorem mem_minusLattice_iff_mem_span {c : H.Generator →₀ R[T;T⁻¹]} :
    c ∈ H.minusLattice R ↔ c ∈ Submodule.span R
      (Finsupp.basis (fun _ : H.Generator => AddMonoidAlgebra.basis ℤ R) ''
        {i | 0 ≤ i.2}) := by
  rw [mem_minusLattice_iff, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.basis_repr,
    Set.mem_ofPred_eq]
  refine ⟨fun h i hi => ?_, fun h x => ?_⟩
  · by_contra hneg
    exact hi (exists_toLaurent_eq_iff.mp (h i.1) i.2 (not_le.mp hneg))
  · rw [Set.mem_range, exists_toLaurent_eq_iff]
    intro k hk
    by_contra hne
    exact absurd (h ⟨x, k⟩ hne) (not_le.mpr hk)

variable (H R gr) in
/-- $`CF^-` is a homogeneous submodule of $`CF^\infty`: it contains the homogeneous components of
each of its chains. -/
theorem isHomogeneous_minusLattice :
    DirectSum.SetLike.IsHomogeneous (H.infinityGrading R gr).piece (H.minusLattice R) := by
  intro q c hc
  rw [mem_minusLattice_iff_mem_span] at hc ⊢
  refine InternalGrading.isHomogeneous_span (H.infinityGrading R gr) _ ?_ q hc
  rintro _ ⟨i, -, rfl⟩
  exact ⟨gr i.1 - 2 * i.2, Submodule.subset_span ⟨i, rfl, rfl⟩⟩

/-- *A chain of $`CF^\infty` outside $`CF^-` has a term of negative $`U`-exponent.* If the chain has
degree {lean}`q`, that term $`U^j x`, $`j < 0`, has degree $`\operatorname{gr}(x) - 2 j = q`, so
$`q = \operatorname{gr}(x) + 2 (k + 1)` for a generator $`x` on which the chain does not vanish and
some $`k : \mathbb{N}`. -/
theorem exists_eq_add_two_mul_of_notMem_minusLattice {q : ℚ}
    {c : H.Generator →₀ R[T;T⁻¹]} (hc : c ∈ H.infinityGradedPiece R gr q)
    (hc0 : c ∉ H.minusLattice R) : ∃ x, c x ≠ 0 ∧ ∃ k : ℕ, q = gr x + 2 * (k + 1) := by
  simp only [mem_minusLattice_iff, Set.mem_range, exists_toLaurent_eq_iff, not_forall,
    exists_prop] at hc0
  obtain ⟨x, j, hj, hj0⟩ := hc0
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -((k : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
  have hq := mem_infinityGradedPiece_iff.mp hc x _ hj0
  push_cast at hq
  exact ⟨x, fun hx => hj0 (by simp [hx]), k, by linarith⟩

variable (H R gr) in
/-- The grading of $`CF^+ = CF^\infty / CF^-` by a grading {lean}`gr` of the generators: its
degree-$`q` piece is the image of that of $`CF^\infty`, and the class of $`U^k x`, $`k < 0`, has
degree $`\operatorname{gr}(x) - 2 k`.
-/
noncomputable def plusGrading :
    InternalGrading R ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) ℚ :=
  (H.infinityGrading R gr).quotient (H.minusLattice R) (isHomogeneous_minusLattice H R gr)

/-- The degree-{lean}`q` piece of $`CF^+` is the image of the degree-{lean}`q` piece of
$`CF^\infty`. -/
@[simp]
theorem plusGrading_piece (q : ℚ) :
    (H.plusGrading R gr).piece q =
      (H.infinityGradedPiece R gr q).map ((H.minusLattice R).mkQ.restrictScalars R) :=
  InternalGrading.quotient_piece _ _ _ q

/-- A class of $`CF^+` has degree {lean}`q` exactly when it is the class of a chain of $`CF^\infty`
of degree {lean}`q`. -/
theorem mem_plusGrading_piece_iff {q : ℚ}
    {y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R} :
    y ∈ (H.plusGrading R gr).piece q ↔
      ∃ c ∈ H.infinityGradedPiece R gr q, Submodule.Quotient.mk c = y :=
  InternalGrading.mem_quotient_piece_iff _ _ _

/-- The class of a chain of $`CF^\infty` of degree {lean}`q` has degree {lean}`q` in $`CF^+`. -/
theorem mk_mem_plusGrading_piece {q : ℚ} {c : H.Generator →₀ R[T;T⁻¹]}
    (hc : c ∈ H.infinityGradedPiece R gr q) :
    (Submodule.Quotient.mk c : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) ∈
      (H.plusGrading R gr).piece q :=
  InternalGrading.mk_mem_quotient_piece _ _ _ hc

/-- *The quotient map of $`CF^\infty` onto $`CF^+` has degree $`0`* for the gradings
{name}`TauCeti.HeegaardRegionSystem.infinityGrading` and
{name}`TauCeti.HeegaardRegionSystem.plusGrading`. -/
theorem isHomogeneous_mkQ_plusGrading :
    LinearMap.IsHomogeneous (H.minusLattice R).mkQ (H.infinityGrading R gr).piece
      (H.plusGrading R gr).piece 0 :=
  InternalGrading.isHomogeneous_mkQ _ _ _

/-- *$`U` lowers the degree of $`CF^+` by two.* -/
theorem X_smul_mem_plusGrading_piece {q : ℚ}
    {y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R}
    (hy : y ∈ (H.plusGrading R gr).piece q) :
    (X : R[X]) • y ∈ (H.plusGrading R gr).piece (q - 2) := by
  obtain ⟨c, hc, rfl⟩ := mem_plusGrading_piece_iff.mp hy
  rw [← Submodule.Quotient.mk_smul]
  exact mk_mem_plusGrading_piece (X_smul_mem_infinityGradedPiece hc)

/-- *$`U` lowers the degree of the homology of $`CF^-` by two*, for any homogeneous square-zero
$`R[U]`-linear differential {lean}`d`. -/
theorem X_smul_mem_minusGrading_homology_piece {r : ℚ}
    {d : (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[X]}
    (hhom : LinearMap.IsHomogeneous d (H.minusGrading R gr).piece (H.minusGrading R gr).piece r)
    (hd : d ∘ₗ d = 0) {q : ℚ} {y : d.homology hd}
    (hy : y ∈ ((H.minusGrading R gr).homology hhom hd).piece q) :
    (X : R[X]) • y ∈ ((H.minusGrading R gr).homology hhom hd).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [minusGrading_piece] at hc ⊢
  rw [← sub_eq_add_neg]
  exact X_smul_mem_minusGradedPiece hc

/-- *$`U` lowers the degree of the homology of $`CF^\infty` by two*, for any homogeneous square-zero
$`R[U]`-linear differential {lean}`d`. -/
theorem X_smul_mem_infinityGrading_homology_piece {r : ℚ}
    {d : (H.Generator →₀ R[T;T⁻¹]) →ₗ[R[X]] H.Generator →₀ R[T;T⁻¹]}
    (hhom : LinearMap.IsHomogeneous d (H.infinityGrading R gr).piece
      (H.infinityGrading R gr).piece r)
    (hd : d ∘ₗ d = 0) {q : ℚ} {y : d.homology hd}
    (hy : y ∈ ((H.infinityGrading R gr).homology hhom hd).piece q) :
    (X : R[X]) • y ∈ ((H.infinityGrading R gr).homology hhom hd).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [infinityGrading_piece] at hc ⊢
  rw [← sub_eq_add_neg]
  exact X_smul_mem_infinityGradedPiece hc

/-- *$`U` lowers the degree of the homology of $`CF^+` by two*, for any homogeneous square-zero
$`R[U]`-linear differential {lean}`d`. -/
theorem X_smul_mem_plusGrading_homology_piece {r : ℚ}
    {d : ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) →ₗ[R[X]]
      (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R}
    (hhom : LinearMap.IsHomogeneous d (H.plusGrading R gr).piece (H.plusGrading R gr).piece r)
    (hd : d ∘ₗ d = 0) {q : ℚ} {y : d.homology hd}
    (hy : y ∈ ((H.plusGrading R gr).homology hhom hd).piece q) :
    (X : R[X]) • y ∈ ((H.plusGrading R gr).homology hhom hd).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [← sub_eq_add_neg]
  exact X_smul_mem_plusGrading_piece hc

/-- *The inclusion of $`\widehat{CF}` into $`CF^+` raises the degree by two.* It sends a generator
{lean}`x` to the class of $`U^{-1} x`, of degree $`\operatorname{gr}(x) + 2`. -/
theorem isHomogeneous_hatToPlus :
    LinearMap.IsHomogeneous H.hatToPlus (H.hatGrading R gr).piece (H.plusGrading R gr).piece 2 := by
  have hspan : (H.hatGrading R gr).piece = fun q => Submodule.span R
      ((fun x => Finsupp.single x (1 : R)) '' {x | gr x = q}) :=
    funext fun q =>
      (InternalGrading.finsupp_piece _ _ q).trans (Finsupp.supported_eq_span_single _ _)
  rw [hspan]
  refine LinearMap.isHomogeneous_span_iff.2 ?_
  rintro p _ ⟨x, hx, rfl⟩
  rw [hatToPlus_single, map_one, one_mul]
  refine mk_mem_plusGrading_piece ?_
  convert single_T_mem_infinityGradedPiece (gr := gr) x (-1) using 2
  simp only [Set.mem_ofPred_eq] at hx
  rw [← hx]
  push_cast
  ring

/-! ### Gradings of the chain groups modulo a subgroup

For a Maslov grading $`\operatorname{gr}` modulo a subgroup $`\Lambda` of $`\mathbb{Q}` the chain
groups are graded by $`\mathbb{Q} / \Lambda`: coarsening the gradings by $`\operatorname{gr}` above
along {name}`QuotientAddGroup.mk'` of Λ ({name}`TauCeti.InternalGrading.coarsen`) gives the internal
gradings the coarsening of {name}`TauCeti.HeegaardRegionSystem.hatGrading` for $`H`, $`R`,
$`\operatorname{gr}`, the coarsening of {name}`TauCeti.HeegaardRegionSystem.minusGrading` for $`H`,
$`R`, $`\operatorname{gr}`, the coarsening of {name}`TauCeti.HeegaardRegionSystem.infinityGrading`
for $`H`, $`R`, $`\operatorname{gr}` and the coarsening of
{name}`TauCeti.HeegaardRegionSystem.plusGrading` for $`H`, $`R`, $`\operatorname{gr}`, whose pieces
are the {name}`coarsenGrading` families below. The maps of the flavor exact sequences keep their
degrees after coarsening ({name}`LinearMap.IsHomogeneous.coarsenGrading`). -/

/-- *$`U` lowers the degree of $`CF^-` by two after coarsening* along an additive map {lean}`f`, for
instance modulo a subgroup of $`\mathbb{Q}`. -/
theorem X_smul_mem_coarsenGrading_minusGradedPiece {κ : Type*} [AddMonoid κ] (f : ℚ →+ κ)
    {k : κ} {c : H.Generator →₀ R[X]}
    (hc : c ∈ coarsenGrading (H.minusGradedPiece R gr) f k) :
    (X : R[X]) • c ∈ coarsenGrading (H.minusGradedPiece R gr) f (k + f (-2)) :=
  smul_mem_coarsenGrading (fun _ _ hc => by
    rw [← sub_eq_add_neg]
    exact X_smul_mem_minusGradedPiece hc) f hc

/-- *Multiplication by $`U^m` shifts the degree of $`CF^\infty` by $`-2 m` after coarsening* along
an additive map {lean}`f`, for every integer {lean}`m`. -/
theorem T_smul_mem_coarsenGrading_infinityGradedPiece {κ : Type*} [AddMonoid κ]
    (f : ℚ →+ κ) {k : κ} {c : H.Generator →₀ R[T;T⁻¹]}
    (hc : c ∈ coarsenGrading (H.infinityGradedPiece R gr) f k) (m : ℤ) :
    (T m : R[T;T⁻¹]) • c ∈ coarsenGrading (H.infinityGradedPiece R gr) f (k + f (-2 * m)) :=
  smul_mem_coarsenGrading (fun _ _ hc => by
    rw [neg_mul, ← sub_eq_add_neg]
    exact T_smul_mem_infinityGradedPiece hc m) f hc

/-- *$`U` lowers the degree of $`CF^\infty` by two after coarsening* along an additive map
{lean}`f`. -/
theorem X_smul_mem_coarsenGrading_infinityGradedPiece {κ : Type*} [AddMonoid κ] (f : ℚ →+ κ)
    {k : κ} {c : H.Generator →₀ R[T;T⁻¹]}
    (hc : c ∈ coarsenGrading (H.infinityGradedPiece R gr) f k) :
    (X : R[X]) • c ∈ coarsenGrading (H.infinityGradedPiece R gr) f (k + f (-2)) :=
  smul_mem_coarsenGrading (fun _ _ hc => by
    rw [← sub_eq_add_neg]
    exact X_smul_mem_infinityGradedPiece hc) f hc

/-- The class in $`CF^+` of a chain of $`CF^\infty` of coarsened degree {lean}`k` has coarsened
degree {lean}`k`: the quotient map has degree $`0`
({name}`TauCeti.InternalGrading.isHomogeneous_mkQ`) also after coarsening. -/
theorem mk_mem_coarsenGrading_plusGrading_piece {κ : Type*} [AddMonoid κ] {f : ℚ → κ} {k : κ}
    {c : H.Generator →₀ R[T;T⁻¹]}
    (hc : c ∈ coarsenGrading (H.infinityGradedPiece R gr) f k) :
    (Submodule.Quotient.mk c : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) ∈
      coarsenGrading (H.plusGrading R gr).piece f k := by
  simpa only [add_zero, Submodule.mkQ_apply, plusGrading] using
    (((H.infinityGrading R gr).isHomogeneous_mkQ (H.minusLattice R)
      (isHomogeneous_minusLattice H R gr)).coarsenGrading_zero f).map_mem hc

/-- A class of $`CF^+` has coarsened degree {lean}`k` exactly when it is the class of a chain of
$`CF^\infty` of coarsened degree {lean}`k`. -/
theorem mem_coarsenGrading_plusGrading_piece_iff {κ : Type*} [AddMonoid κ] {f : ℚ → κ} {k : κ}
    {y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R} :
    y ∈ coarsenGrading (H.plusGrading R gr).piece f k ↔
      ∃ c ∈ coarsenGrading (H.infinityGradedPiece R gr) f k, Submodule.Quotient.mk c = y := by
  refine ⟨fun hy => ?_, fun ⟨c, hc, hcy⟩ => hcy ▸ mk_mem_coarsenGrading_plusGrading_piece hc⟩
  refine coarsenGrading_induction hy (fun q hq y hy => ?_) ⟨0, zero_mem _, rfl⟩ ?_
  · obtain ⟨c, hc, rfl⟩ := mem_plusGrading_piece_iff.mp hy
    exact ⟨c, hq ▸ mem_coarsenGrading_of_mem f hc, rfl⟩
  · rintro - - ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c + d, add_mem hc hd, rfl⟩

/-- *$`U` lowers the degree of $`CF^+` by two after coarsening* along an additive map {lean}`f`. -/
theorem X_smul_mem_coarsenGrading_plusGrading_piece {κ : Type*} [AddMonoid κ] (f : ℚ →+ κ)
    {k : κ} {y : (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R}
    (hy : y ∈ coarsenGrading (H.plusGrading R gr).piece f k) :
    (X : R[X]) • y ∈ coarsenGrading (H.plusGrading R gr).piece f (k + f (-2)) :=
  smul_mem_coarsenGrading (fun _ _ hy => by
    rw [← sub_eq_add_neg]
    exact X_smul_mem_plusGrading_piece hy) f hy

section Differential

variable {Λ : AddSubgroup ℚ}

/-! ### Any coefficients and any matrix

The degree of a differential depends only on which of its matrix coefficients vanish, not on the
coefficient ring: a coefficient from $`x` to $`y` involving $`U^k` may be nonzero only when
$`gr(x) - gr(y) \equiv 1 - 2 k (\operatorname{mod}(\Lambda))`. The degree of the differential of
$`CF^\infty` follows from that of $`CF^-`, and the degree of the differential of $`CF^+` from that
of $`CF^\infty`, as soon as the inclusion of $`CF^-` into $`CF^\infty` and the quotient map onto
$`CF^+` intertwine them. So the degrees are proved here for any linear maps, and the mod-two
differentials below and the signed differentials over $`\mathbb{Z}`
({module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Grading`) are instances. -/

/-- *A differential of $`\widehat{CF}` of degree $`-1` modulo {lean}`Λ`.* An {lean}`R`-linear map of
$`\widehat{CF}` whose matrix coefficient from {lean}`x` to $`y` vanishes unless
$`gr(x) - gr(y) \equiv 1 (\operatorname{mod}(\Lambda))` has degree $`-1` modulo {lean}`Λ`. -/
theorem isHomogeneous_hat_of_apply_single_ne_zero
    {d : (H.Generator →₀ R) →ₗ[R] H.Generator →₀ R}
    (hd : ∀ x y, d (Finsupp.single x 1) y ≠ 0 →
      ((gr x - gr y : ℚ) : ℚ ⧸ Λ) = ((1 : ℚ) : ℚ ⧸ Λ)) :
    LinearMap.IsHomogeneous d
      (coarsenGrading (H.hatGrading R gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.hatGrading R gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) := by
  refine LinearMap.isHomogeneous_def.2 fun p c hc => ?_
  rw [InternalGrading.mem_coarsenGrading_finsupp_piece_iff] at hc ⊢
  intro y hy
  rw [d.apply_apply_eq_finsuppSum_mul, Finsupp.sum] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [RingHom.id_apply] at hx
  rw [← hc x (left_ne_zero_of_mul hx)]
  exact QuotientAddGroup.mk'_eq_mk'_add_of_coe_sub_eq (hd x y (right_ne_zero_of_mul hx))
    (by ring)

/-- *A differential of $`CF^-` of degree $`-1` modulo {lean}`Λ`.* An $`R[X]`-linear map of $`CF^-`
whose matrix coefficient from {lean}`x` to $`y` involves $`U^k` only when
$`gr(x) - gr(y) \equiv 1 - 2 k (\operatorname{mod}(\Lambda))` has degree $`-1` modulo {lean}`Λ`. -/
theorem isHomogeneous_minus_of_coeff_apply_single_ne_zero
    {d : (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[X]}
    (hd : ∀ x y (k : ℕ), (d (Finsupp.single x 1) y).coeff k ≠ 0 →
      ((gr x - gr y : ℚ) : ℚ ⧸ Λ) = ((1 - 2 * k : ℚ) : ℚ ⧸ Λ)) :
    LinearMap.IsHomogeneous d
      (coarsenGrading (H.minusGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.minusGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) := by
  -- The coarsened pieces are the monomial pieces for the coarsened degree of `U ^ k x`.
  have hpiece : coarsenGrading (H.minusGradedPiece R gr) (QuotientAddGroup.mk' Λ) =
      monomialGradedPiece R fun x k => QuotientAddGroup.mk' Λ (gr x - 2 * k) :=
    funext fun _ => Submodule.ext fun _ => by
      rw [mem_coarsenGrading_minusGradedPiece_iff, mem_monomialGradedPiece_iff]
  rw [hpiece]
  refine isHomogeneous_monomialGradedPiece (fun x y => d (Finsupp.single x 1) y)
    (fun x y a => ?_) fun x y k j hj => ?_
  · exact d.apply_single_apply_eq_mul x a y
  · exact QuotientAddGroup.mk'_eq_mk'_add_of_coe_sub_eq (hd x y j hj) (by push_cast; ring)

/-- *A differential of $`CF^\infty` of degree $`-1` modulo {lean}`Λ`.* If the inclusion of $`CF^-`
into $`CF^\infty` intertwines a differential {lean}`dm` of $`CF^-` of degree $`-1` modulo {lean}`Λ`
with an {lean}`R[T;T⁻¹]`-linear map {lean}`di` of $`CF^\infty`, then {lean}`di` has degree $`-1`
modulo {lean}`Λ`.
-/
theorem isHomogeneous_infinity_of_apply_mapRange_toLaurent
    {dm : (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[X]}
    {di : (H.Generator →₀ R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] H.Generator →₀ R[T;T⁻¹]}
    (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
      Finsupp.mapRange toLaurent (map_zero _) (dm c))
    (hdm : LinearMap.IsHomogeneous dm
      (coarsenGrading (H.minusGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.minusGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1))) :
    LinearMap.IsHomogeneous di
      (coarsenGrading (H.infinityGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.infinityGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) := by
  -- On the basis, `U ^ k x = U ^ k • x`, and `di x` is `dm x` viewed in `CF^∞`.
  refine LinearMap.isHomogeneous_coarsenGrading_span_iff.2 ?_
  rintro ⟨x, k⟩
  have hb : Finsupp.basis (fun _ : H.Generator => AddMonoidAlgebra.basis ℤ R) ⟨x, k⟩ =
      (T k : R[T;T⁻¹]) •
        Finsupp.mapRange toLaurent (map_zero _) (Finsupp.single x (1 : R[X])) := by
    rw [Finsupp.mapRange_single, map_one, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [Finsupp.coe_basis, AddMonoidAlgebra.basis_apply, single_eq_C_mul_T, map_one,
      one_mul]
  rw [hb, map_smul, hdi]
  have hx := hdm.map_mem
    (mem_coarsenGrading_of_mem (QuotientAddGroup.mk' Λ) (single_X_pow_mem_minusGradedPiece x 0))
  rw [pow_zero] at hx
  -- The inclusion of `CF⁻` into `CF^∞` keeps the coarsened degree.
  have hx' := mapRange_toLaurent_mem_coarsenGrading_infinityGradedPiece hx
  convert T_smul_mem_coarsenGrading_infinityGradedPiece (QuotientAddGroup.mk' Λ) hx' k using 2
  simp only [← map_add]
  congr 1
  push_cast
  ring

/-- *A differential of $`CF^+` of degree $`-1` modulo {lean}`Λ`.* If the quotient map from
$`CF^\infty` onto $`CF^+` intertwines a differential {lean}`di` of $`CF^\infty` of degree $`-1`
modulo {lean}`Λ` with a map {lean}`dp` of $`CF^+`, then {lean}`dp` has degree $`-1` modulo
{lean}`Λ`. -/
theorem isHomogeneous_plus_of_apply_mk
    {di : (H.Generator →₀ R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] H.Generator →₀ R[T;T⁻¹]}
    {dp : ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) →ₗ[R[X]]
      (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R}
    (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
    (hdi : LinearMap.IsHomogeneous di
      (coarsenGrading (H.infinityGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.infinityGradedPiece R gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1))) :
    LinearMap.IsHomogeneous dp
      (coarsenGrading (H.plusGrading R gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.plusGrading R gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) := by
  refine LinearMap.isHomogeneous_def.2 fun p y hy => ?_
  obtain ⟨c, hc, rfl⟩ := mem_coarsenGrading_plusGrading_piece_iff.mp hy
  rw [hdp]
  exact mk_mem_coarsenGrading_plusGrading_piece (hdi.map_mem hc)

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

namespace IsMaslovGradingMod

/-- *The hat differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo {lean}`Λ`.
-/
theorem isHomogeneous_hatDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.hatDifferential χ)
      (coarsenGrading (H.hatGrading (ZMod 2) gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.hatGrading (ZMod 2) gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_hat_of_apply_single_ne_zero fun x y hxy =>
    h.coe_sub_eq_one_of_hatCoefficient_ne_zero
      (by rwa [hatDifferential_single_apply, one_mul] at hxy)

/-- *The minus differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo
{lean}`Λ`. -/
theorem isHomogeneous_minusDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.minusDifferential χ)
      (coarsenGrading (H.minusGradedPiece (ZMod 2) gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.minusGradedPiece (ZMod 2) gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_minus_of_coeff_apply_single_ne_zero fun x y _ hk =>
    h.coe_sub_eq_one_sub_two_mul_of_coeff_minusCoefficient_ne_zero
      (by rwa [minusDifferential_single_apply, one_mul] at hk)

/-- *The infinity differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo
{lean}`Λ`. -/
theorem isHomogeneous_infinityDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.infinityDifferential χ)
      (coarsenGrading (H.infinityGradedPiece (ZMod 2) gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.infinityGradedPiece (ZMod 2) gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_infinity_of_apply_mapRange_toLaurent infinityDifferential_mapRange_toLaurent
    h.isHomogeneous_minusDifferential

/-- *The plus differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo {lean}`Λ`.
-/
theorem isHomogeneous_plusDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.plusDifferential χ)
      (coarsenGrading (H.plusGrading (ZMod 2) gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.plusGrading (ZMod 2) gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_plus_of_apply_mk plusDifferential_mk h.isHomogeneous_infinityDifferential

end IsMaslovGradingMod

namespace IsMaslovGrading

/-! Coarsening along the quotient map of $`\mathbb{Q}` by {lean}`(⊥ : AddSubgroup ℚ)`, which is
injective ({name}`QuotientAddGroup.mk'_bot_injective`), merges no degrees, so these are the case
$`\Lambda = \bot` of the statements modulo $`\Lambda`. -/

/-- *The hat differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_hatDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.hatDifferential χ) (H.hatGrading (ZMod 2) gr).piece
      (H.hatGrading (ZMod 2) gr).piece (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_hatDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- *The minus differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_minusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.minusDifferential χ) (H.minusGradedPiece (ZMod 2) gr)
      (H.minusGradedPiece (ZMod 2) gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_minusDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- *The infinity differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_infinityDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.infinityDifferential χ) (H.infinityGradedPiece (ZMod 2) gr)
      (H.infinityGradedPiece (ZMod 2) gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_infinityDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- *The plus differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_plusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.plusDifferential χ) (H.plusGrading (ZMod 2) gr).piece
      (H.plusGrading (ZMod 2) gr).piece (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_plusDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

end IsMaslovGrading

end Differential

end ChainGrading

end HeegaardRegionSystem

end TauCeti
