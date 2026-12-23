/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.RepresentationTheory.Continuous.Unitary.QuotientOrthogonality
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormality of Bessel functions on $`U \backslash G`

Let $`G` be the unitary group of the split form of $`\operatorname{diag}(1_{\kappa}, -N)` over
$`\mathbb{C}`, $`U` its unipotent Bessel group and
$`\iota = \operatorname{splitInclusion}(\varrho, N)` the embedding of $`U(\kappa)`. Let $`\nu` be a
measure on $`U`, invariant under inversion and under conjugation by $`\iota(U(\kappa))`, for which
the action of $`U` on $`G` by left multiplication has an orbit cutoff, and let $`\mu` be a left
invariant measure on $`G`. Then $`\operatorname{cutoffMeasure}(\nu, \mu)` computes integrals over
$`U \backslash G` of left $`U`-invariant functions.

Let $`W : G \to E` be a Bessel function ({name}`TauCeti.IsBesselFunction`) whose type $`\pi` is
irreducible, with $`E` a finite-dimensional complex inner product space. As a unitary continuous
representation, $`\pi` is {name}`TauCeti.StrongUnitary.toContRepresentation` of the composite of
$`\pi` with the inverse of {name}`TauCeti.StrongUnitary.linearIsometryEquiv`. The phase
$`\psi(\sigma(n))` by which $`W` transforms under $`n \in U` ({name}`TauCeti.besselPhase`) has
norm one, so $`y \mapsto W(y) \otimes W(y)^*` is left $`U`-invariant, and its integral over
$`U \backslash G` commutes with $`\pi`. By Schur's lemma it is the scalar $`\|W\|_2^2 / \dim E`.
Hence:

* {forward}`TauCeti.IsBesselFunction.integral_inner_basis_mul_inner_eq_ite`: if
  $`\|W\|_2^2 = \dim E`, then for any orthonormal basis $`b` of $`E`, the Gram matrix
  $`\int \langle b(i), W \rangle \langle W, b(j) \rangle` over $`U \backslash G` is the identity.
  The coordinates $`\langle b(i), W \rangle` themselves change by the phase $`\psi(\sigma(n))` under
  $`n \in U`, so only their products are functions on $`U \backslash G`;
* {forward}`TauCeti.IsBesselFunction.exists_integral_rankOne_eq_smul_id`: if
  $`\|W\|_2^2 \le \dim E`, then $`\int W \otimes W^*` over $`U \backslash G` is $`c` times the
  identity for some $`c \in [0, 1]`;
* {forward}`TauCeti.IsBesselFunction.integral_norm_inner_sq_le`: if $`\|W\|_2^2 \le \dim E`, then
  $`\int |\langle v, W \rangle|^2 \le \|v\|^2` over $`U \backslash G` for every $`v \in E`.

These are the generic statements of
{module}`TauCeti.RepresentationTheory.Continuous.Unitary.QuotientOrthogonality` for Bessel
functions: $`U(\kappa)` acts on $`G` by left multiplication through $`\iota`, and on $`U` by
conjugation through $`\iota` ({name}`Subgroup.semidirectGraphAction`), since $`\iota(U(\kappa))`
normalises $`U` ({name}`TauCeti.splitInclusion_mem_normalizer_besselU`).

The measure $`\nu` on $`U` is a parameter: the results hold for any measure satisfying the
invariance and cutoff hypotheses above.

The statements assume {name}`CompleteSpace` $`E` alongside
{name}`FiniteDimensional` $`\mathbb{C}` $`E`, because {name}`TauCeti.StrongUnitary` is defined
for complete spaces and Mathlib's {name}`FiniteDimensional.completeSpace` is not an instance.

## References

* The statements and the Schur lemma argument follow the Lean project grh-lean, in the community
  repository https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean) at revision [bc0e48a9c6][riemannhypothesis-bc0e48a], file
  [src/New/Spanning/Bessel/Orthonormality.lean][Orthonormality], declarations the source's theorem
  on the integral of a Bessel function times its conjugate, the source's existence theorem for the
  integral of the cut of a cut pair times its conjugate, the source's bound on the lower integral of
  the squared inner product with the cut of a cut pair and the source's orthonormality theorem for
  Bessel systems. There the statements are about the full function and the cut of a cut pair, with
  values in $`\mathbb{C}^I`, and the measure on $`U \backslash G_1` is a fixed one; here they are
  about any Bessel function with values in a finite-dimensional inner product space, for any
  measures with the invariance properties above.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[Orthonormality]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Spanning/Bessel/Orthonormality.lean
-/

public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace TauCeti.IsBesselFunction

open ContRepresentation

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}
  [MeasurableSpace (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : Matrix.unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {W : Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}

/-- A Bessel function of type {lean}`π` transforms under $`\iota(U(\kappa))` by the continuous
representation attached to {lean}`π`. -/
private theorem apply_splitInclusion_mul_toContRepresentation (hW : IsBesselFunction ϱ N π W)
    (h : Matrix.unitaryGroup κ ℂ) (y : Matrix.unitaryGroupOf (splitGram ϱ (middleGram N))) :
    W (splitInclusion ϱ N h * y) =
      StrongUnitary.toContRepresentation (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)
        h (W y) := by
  rw [StrongUnitary.toContRepresentation_apply_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, StrongUnitary.linearIsometryEquiv_symm_apply,
    hW.apply_splitInclusion_mul]

variable [MeasurableMul (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [MeasurableInv (besselU ϱ (middleGram (κ := κ) N))]
  [MeasurableSMul₂ (besselU ϱ (middleGram (κ := κ) N))
    (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {ν : Measure (besselU ϱ (middleGram (κ := κ) N))} [SFinite ν] [ν.IsInvInvariant]
  [HasOrbitCutoff ν (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {μ : Measure (Matrix.unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))} [SFinite μ]
  [μ.IsMulLeftInvariant] [FiniteDimensional ℂ E]

/-- *The second moment of a Bessel function of irreducible type over $`U \backslash G` is scalar.*
Let {lean}`W` be a Bessel function whose type {lean}`π` is irreducible, {lean}`ν` a measure on $`U`
invariant under inversion and under conjugation by $`\iota(U(\kappa))` with an orbit cutoff, and
{lean}`μ` a left invariant measure on $`G`. Then $`\int W \otimes W^*` over $`U \backslash G` is
$`\|W\|_2^2 / \dim E` times the identity.

No integrability is assumed. If $`\|W\|^2` is not integrable, then neither is $`W \otimes W^*`,
whose operator norm is $`\|W\|^2`, and both Bochner integrals are $`0`, so the identity holds
trivially. -/
theorem integral_rankOne_eq_smul_id (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν) :
    (∫ y, rankOne ℂ (W y) (W y) ∂ν.cutoffMeasure μ) =
      ((↑(∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) : ℂ) / Module.finrank ℂ E) •
        ContinuousLinearMap.id ℂ E :=
  IsUnitary.integral_rankOne_cutoffMeasure_eq_smul_id
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable

/-- *Normalised Bessel functions of irreducible type have orthonormal coordinates.* Let {lean}`W` be
a Bessel function whose type {lean}`π` is irreducible, with $`\|W\|_2^2 = \dim E` over
$`U \backslash G`, for a measure {lean}`ν` on $`U` invariant under inversion and under conjugation
by $`\iota(U(\kappa))` with an orbit cutoff and a left invariant measure {lean}`μ` on $`G`. Then for
every orthonormal basis {lean}`b` of {lean}`E`, the integral of
$`\langle b(i), W \rangle \langle W, b(j) \rangle` over $`U \backslash G` is $`1` if $`i = j` and
$`0` otherwise. -/
theorem integral_inner_basis_mul_inner_eq_ite (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) (i j : ι)
    (hnorm : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) = Module.finrank ℂ E) :
    (∫ y, ⟪b i, W y⟫_ℂ * ⟪W y, b j⟫_ℂ ∂ν.cutoffMeasure μ) = if i = j then 1 else 0 :=
  IsUnitary.integral_inner_basis_mul_inner_eq_ite_cutoffMeasure
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable b i j hnorm

/-- *The second moment of a Bessel function with $`\|W\|_2^2 \le \dim E` is a contraction.* Let
{lean}`W` be a Bessel function whose type {lean}`π` is irreducible, with $`\|W\|_2^2 \le \dim E`
over $`U \backslash G`, for a measure {lean}`ν` on $`U` invariant under inversion and under
conjugation by $`\iota(U(\kappa))` with an orbit cutoff and a left invariant measure {lean}`μ` on
$`G`. Then $`\int W \otimes W^*` over $`U \backslash G` is $`c` times the identity for some
$`c \in [0, 1]`. This is the case used for the cut of a Bessel function.

No integrability is assumed: if $`\|W\|^2` is not integrable, both Bochner integrals are $`0`, the
bound $`\|W\|_2^2 \le \dim E` holds trivially and the conclusion holds with $`c = 0`. -/
theorem exists_integral_rankOne_eq_smul_id (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    (hle : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ E) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ y, rankOne ℂ (W y) (W y) ∂ν.cutoffMeasure μ) = (c : ℂ) • ContinuousLinearMap.id ℂ E :=
  IsUnitary.exists_integral_rankOne_cutoffMeasure_eq_smul_id
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable hle

/-- *Testing a Bessel function with $`\|W\|_2^2 \le \dim E` against a vector is an $`L^2`
contraction.* Let {lean}`W` be a Bessel function whose type {lean}`π` is irreducible, with
$`\|W\|^2` integrable and $`\|W\|_2^2 \le \dim E` over $`U \backslash G`, for a measure {lean}`ν` on
$`U` invariant under inversion and under conjugation by $`\iota(U(\kappa))` with an orbit cutoff and
a left invariant measure {lean}`μ` on $`G`. Then the integral of $`|\langle v, W \rangle|^2` over
$`U \backslash G` is at most $`\|v\|^2` for every $`v \in E`. This is the case used for the cut of a
Bessel function. -/
theorem integral_norm_inner_sq_le (hW : IsBesselFunction ϱ N π W)
    (hirr : (StrongUnitary.toContRepresentation
      (StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp π)).toRepresentation.IsIrreducible)
    (hν : ∀ h, MeasurePreserving ((besselU ϱ (middleGram N)).semidirectGraphAction
      (splitInclusion ϱ N) splitInclusion_mem_normalizer_besselU h) ν ν)
    (hL2 : Integrable (fun y ↦ ‖W y‖ ^ 2) (ν.cutoffMeasure μ)) (v : E)
    (hle : (∫ y, ‖W y‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ Module.finrank ℂ E) :
    (∫ y, ‖⟪v, W y⟫_ℂ‖ ^ 2 ∂ν.cutoffMeasure μ) ≤ ‖v‖ ^ 2 :=
  IsUnitary.integral_norm_inner_sq_cutoffMeasure_le
    (StrongUnitary.isUnitary_toContRepresentation _) hirr hν
    (fun h ↦ measurePreserving_mul_left μ (splitInclusion ϱ N h)) splitInclusion_mul_smul
    hW.apply_smul hW.apply_splitInclusion_mul_toContRepresentation hW.stronglyMeasurable hL2 v hle

end TauCeti.IsBesselFunction
