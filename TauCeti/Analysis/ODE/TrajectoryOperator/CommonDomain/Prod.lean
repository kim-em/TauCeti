/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.Sobolev.GraphStep.Map
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of trajectory operators over a common domain

Let $`\iota_1`, a continuous $`\mathbb{R}`-linear map from $`D_1` to $`H_1`, and $`\iota_2`, a
continuous $`\mathbb{R}`-linear map from $`D_2` to $`H_2`, embed Banach spaces into Banach spaces,
and let $`A_1` and $`A_2` be essentially bounded families of operators
$`D_1 \to_{L[\mathbb{R}]} H_1` and $`D_2 \to_{L[\mathbb{R}]} H_2`, given as classes
$`\mathrm{AL}_1` and $`\mathrm{AL}_2` in $`L^\infty`. The trajectory operators
$`D_{A_i} u = (\iota_i \circ u)' + A_i(s) u(s)`
({name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`) act from
$`L^p(\Omega, D_i) \cap W^{1,p}(\Omega, H_i)` to $`L^p(\Omega, H_i)`. On the direct sums
{forward_lean}`WithLp q (D₁ × D₂)` and {forward_lean}`WithLp q (H₁ × H₂)`, with the embedding
$`\iota_1 \oplus \iota_2` and the block-diagonal family $`A(s) = A_1(s) \oplus A_2(s)`
({name}`ContinuousLinearMap.withLpProdMap`), the trajectory operator $`D_A` is
$`D_{A_1} \times D_{A_2}`, read through the identifications of the domain
({name}`TauCeti.WeakDerivStep.withLpProdEquiv`) and of the target
({name}`MeasureTheory.Lp.withLpProdEquiv`) with products
({forward}`TauCeti.WeakDerivStep.lpWithLpProdEquiv_familyDomainTrajectoryOperator`).

Consequently $`D_A` is Fredholm exactly when $`D_{A_1}` and $`D_{A_2}` are
({forward}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_withLpProdMap_iff`), and
its index is then the sum of theirs
({forward}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_withLpProdMap`). For $`q = 2`
and Hilbert spaces $`H_i`, {forward_lean}`WithLp 2 (H₁ × H₂)` is their orthogonal direct sum, and
this is the direct sum law for the index of $`\partial_s + A(s)`, the counterpart for the index of
the direct sum law of the spectral flow of $`A`.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, §4 (the operator $`\frac{d}{ds} + A(s)` with an unbounded family $`A`, and the
  direct sum axiom of the spectral flow).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal

variable {D₁ D₂ H₁ H₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
  {mu : Measure ℝ} [IsFiniteMeasureOnCompacts mu] {Omega : Opens ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] (ι₁ : D₁ →L[ℝ] H₁) (ι₂ : D₂ →L[ℝ] H₂)
  {AL₁ : Lp (D₁ →L[ℝ] H₁) ∞ (mu.restrict Omega)} {AL₂ : Lp (D₂ →L[ℝ] H₂) ∞ (mu.restrict Omega)}
  {AL : Lp (WithLp q (D₁ × D₂) →L[ℝ] WithLp q (H₁ × H₂)) ∞ (mu.restrict Omega)}

/-- *The trajectory operator of a block-diagonal family splits.* If $`A(s) = A_1(s) \oplus A_2(s)`
for almost every $`s`, then the components of $`(\iota \circ u)' + A u`, for
$`\iota = \iota_1 \oplus \iota_2`, are $`(\iota_1 \circ u_1)' + A_1 u_1` and
$`(\iota_2 \circ u_2)' + A_2 u_2`, where $`u_1` and $`u_2` are the components of {lean}`u`. -/
theorem lpWithLpProdEquiv_familyDomainTrajectoryOperator
    (hAL : ∀ᵐ s ∂(mu.restrict Omega), AL s = (AL₁ s).withLpProdMap q (AL₂ s))
    (u : WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega))) :
    Lp.withLpProdEquiv ℝ q (mu.restrict Omega)
        (familyDomainTrajectoryOperator (ι₁.withLpProdMap q ι₂) AL u) =
      (familyDomainTrajectoryOperator ι₁ AL₁ (withLpProdEquiv ι₁ ι₂ u).1,
        familyDomainTrajectoryOperator ι₂ AL₂ (withLpProdEquiv ι₁ ι₂ u).2) := by
  have hD := familyDomainTrajectoryOperator_apply_ae (ι₁.withLpProdMap q ι₂) AL u
  have hprev := ContinuousLinearMap.coeFn_compLpL (WithLp.fstL q ℝ D₁ D₂) (prev _ u)
  have hprev' := ContinuousLinearMap.coeFn_compLpL (WithLp.sndL q ℝ D₁ D₂) (prev _ u)
  have hderiv := (ContinuousLinearMap.compL ℝ ℝ _ _ (WithLp.fstL q ℝ H₁ H₂)).coeFn_compLpL
    (p := p) (μ := mu.restrict Omega) (weakFDeriv _ u)
  have hderiv' := (ContinuousLinearMap.compL ℝ ℝ _ _ (WithLp.sndL q ℝ H₁ H₂)).coeFn_compLpL
    (p := p) (μ := mu.restrict Omega) (weakFDeriv _ u)
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [Lp.coeFn_withLpProdEquiv_fst (𝕜 := ℝ)
        (familyDomainTrajectoryOperator (p := p) (ι₁.withLpProdMap q ι₂) AL u), hD,
      familyDomainTrajectoryOperator_apply_ae ι₁ AL₁ (withLpProdEquiv ι₁ ι₂ u).1, hAL, hprev,
      hderiv]
      with s h₁ h₂ h₃ hA hx hd
    rw [h₁, h₂, h₃, prev_withLpProdEquiv_fst, weakFDeriv_withLpProdEquiv_fst, hx, hd, hA]
    simp
  · filter_upwards [Lp.coeFn_withLpProdEquiv_snd (𝕜 := ℝ)
        (familyDomainTrajectoryOperator (p := p) (ι₁.withLpProdMap q ι₂) AL u), hD,
      familyDomainTrajectoryOperator_apply_ae ι₂ AL₂ (withLpProdEquiv ι₁ ι₂ u).2, hAL, hprev',
      hderiv']
      with s h₁ h₂ h₃ hA hx hd
    rw [h₁, h₂, h₃, prev_withLpProdEquiv_snd, weakFDeriv_withLpProdEquiv_snd, hx, hd, hA]
    simp

/-- The trajectory operator of a block-diagonal family is conjugate to the product of the
trajectory operators of its blocks. -/
private theorem comp_familyDomainTrajectoryOperator_withLpProdMap
    (hAL : ∀ᵐ s ∂(mu.restrict Omega), AL s = (AL₁ s).withLpProdMap q (AL₂ s)) :
    ((Lp.withLpProdEquiv ℝ q (mu.restrict Omega) (p := p) (E := H₁) (F := H₂) :
        Lp (WithLp q (H₁ × H₂)) p (mu.restrict Omega) →L[ℝ] _).comp
        (familyDomainTrajectoryOperator (p := p) (ι₁.withLpProdMap q ι₂) AL)) =
      ((familyDomainTrajectoryOperator (p := p) ι₁ AL₁).prodMap
          (familyDomainTrajectoryOperator (p := p) ι₂ AL₂)).comp
        (withLpProdEquiv (mu := mu) (Omega := Omega) (p := p) (q := q) ι₁ ι₂ :
          WeakDerivStep mu Omega p ((ι₁.withLpProdMap q ι₂).compLpL p (mu.restrict Omega)) →L[ℝ]
            _) :=
  ContinuousLinearMap.ext fun u ↦ lpWithLpProdEquiv_familyDomainTrajectoryOperator ι₁ ι₂ hAL u

/-- *A block-diagonal trajectory operator is Fredholm exactly when its blocks are.* -/
theorem isFredholm_familyDomainTrajectoryOperator_withLpProdMap_iff
    (hAL : ∀ᵐ s ∂(mu.restrict Omega), AL s = (AL₁ s).withLpProdMap q (AL₂ s)) :
    (familyDomainTrajectoryOperator (p := p) (ι₁.withLpProdMap q ι₂) AL).IsFredholm ↔
      (familyDomainTrajectoryOperator (p := p) ι₁ AL₁).IsFredholm ∧
        (familyDomainTrajectoryOperator (p := p) ι₂ AL₂).IsFredholm := by
  rw [ContinuousLinearMap.isFredholm_iff_of_comp_eq _ _
      (comp_familyDomainTrajectoryOperator_withLpProdMap ι₁ ι₂ hAL),
    ContinuousLinearMap.isFredholm_prodMap_iff]

/-- *The index of a block-diagonal trajectory operator is the sum of the indices of its blocks.* If
$`A(s) = A_1(s) \oplus A_2(s)` for almost every $`s` and the trajectory operators of $`A_1` and
$`A_2` are Fredholm, then the index of $`u \mapsto (\iota \circ u)' + A u`, for
$`\iota = \iota_1 \oplus \iota_2`, is the sum of their indices. -/
theorem index_familyDomainTrajectoryOperator_withLpProdMap
    (hAL : ∀ᵐ s ∂(mu.restrict Omega), AL s = (AL₁ s).withLpProdMap q (AL₂ s))
    (h₁ : (familyDomainTrajectoryOperator (p := p) ι₁ AL₁).IsFredholm)
    (h₂ : (familyDomainTrajectoryOperator (p := p) ι₂ AL₂).IsFredholm) :
    (familyDomainTrajectoryOperator (p := p) (ι₁.withLpProdMap q ι₂) AL).index =
      (familyDomainTrajectoryOperator (p := p) ι₁ AL₁).index +
        (familyDomainTrajectoryOperator (p := p) ι₂ AL₂).index := by
  have := h₁.finite_ker
  have := h₁.finite_coker
  have := h₂.finite_ker
  have := h₂.finite_coker
  rw [← ContinuousLinearMap.index_equiv_comp _
      (Lp.withLpProdEquiv ℝ q (mu.restrict Omega) (p := p) (E := H₁) (F := H₂)),
    comp_familyDomainTrajectoryOperator_withLpProdMap ι₁ ι₂ hAL,
    ContinuousLinearMap.index_comp_equiv, ContinuousLinearMap.index_prodMap]

end TauCeti.WeakDerivStep
