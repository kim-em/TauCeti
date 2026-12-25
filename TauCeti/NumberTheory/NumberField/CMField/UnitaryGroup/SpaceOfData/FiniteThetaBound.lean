/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta values at finite points bound the norm

Let $`\mathcal{S}(V)` be the space of data {name}`TauCeti.WeilData.spaceOfData` of a Weil datum
$`W` and signs $`s` on $`n`, with Heisenberg operators $`\varrho`
and finite vectors $`\operatorname{finVec}(z) = (0, \alpha(z))`,
$`z \in \mathbb{A}_f^n`. Let $`V` be a hermitian space with an adelic frame of signs $`s` and
rational vectors $`\Lambda_V = x^{-1} E^n`. A vector $`f` is read through its values
$`\theta(\varrho(y) f)` under a bounded form $`\theta` invariant under $`\Lambda_V`, typically a
theta functional.

The values at the finite points control all values: if
$`|\theta(\varrho(\operatorname{finVec}(z)) f)| \le M` for every $`z \in \mathbb{A}_f^n`, then
$`|\theta(\varrho(y) f)| \le M` for every adelic vector $`y`. Indeed the set of $`y` where the bound
holds is closed, and it contains every $`y = (x_{\infty}^{-1} \gamma, b)`, $`\gamma \in E^n`: we
have $`y = (0, b - x_f^{-1} \gamma) + x^{-1} \gamma`, and translating by the rational vector
$`x^{-1} \gamma` multiplies the value by the datum $`\beta(\cdot, x^{-1} \gamma)`
({name}`TauCeti.ReproducingModel.IsLatticeInvariant.apply_heisenbergRep_add`), which has modulus one
({name}`TauCeti.HeisenbergDatum.norm_apply`). These $`y` are dense since the infinite parts
$`x_{\infty}^{-1} \gamma` are dense in $`E_{\infty}^n`
({name}`TauCeti.FramedHermitianSpace.denseRange_fst_rationalVectors`).

For a theta functional $`\theta` and a right-invariant probability measure on
$`\mathbb{A}^n / \Lambda_V`, the inner product $`\langle f, f\rangle` is the mean of
$`|\theta(\varrho(y) f)|^2` (the case $`f' = f` of
{name}`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral`), so
$`|\langle f, f\rangle| \le M^2`. The companion statement, that every automorphism of $`\mathbb{C}`
has the same absolute values as some automorphism of $`\mathbb{C}` over $`K` when $`K` has only one
infinite place, is
{name (scope := "TauCeti.NumberTheory.NumberField.InfinitePlace.NormPreservingLift")}`RingEquiv.exists_algEquiv_complex_norm_eq`.

## Main results

* {forward}`TauCeti.WeilData.norm_apply_dataHeisenbergRep_le_of_forall_finVec`: a bound at the
  finite points is a bound at every adelic vector.
* {forward}`TauCeti.WeilData.norm_innerSL_self_le_of_forall_finVec`: a bound $`M` at the finite
  points gives $`|\langle f, f\rangle| \le M^2`.
* {forward}`TauCeti.WeilData.eq_zero_of_apply_dataHeisenbergRep_finVec_eq_zero`: a vector whose
  theta values at the finite points vanish is zero.
* {forward}`TauCeti.WeilData.exists_apply_dataHeisenbergRep_finVec_dataVacuum_ne_zero`: some theta
  value of the vacuum at a finite point is nonzero.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean][IntegralVacuum], declarations the source's
bound on the data inner product of a vector with itself and the source's lemma that the integral
vacuum has a nonzero value. There the space is standard and the vector is read through a fixed theta
functional; here the frame is any adelic frame and the theta functional is a parameter. The proofs
were written independently.

[IntegralVacuum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s)

/-- *A bound at the finite points bounds every theta value*: for a bounded form {lean}`θ` invariant
under the rational vectors $`\Lambda_V`, if $`|\theta(\varrho(\operatorname{finVec}(z)) f)| \le M`
for every $`z \in \mathbb{A}_f^n`, then $`|\theta(\varrho(y) f)| \le M` for every adelic vector
{lean}`y`. -/
theorem norm_apply_dataHeisenbergRep_le_of_forall_finVec {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant V.rationalVectors θ) {f : W.spaceOfData s}
    {M : ℝ} (hM : ∀ z, ‖θ (W.dataHeisenbergRep s (W.finVec z) f)‖ ≤ M)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    ‖θ (W.dataHeisenbergRep s y f)‖ ≤ M := by
  rw [dataHeisenbergRep_eq] at hM ⊢
  obtain ⟨a, b⟩ := y
  -- The bound holds at `(x_∞⁻¹ γ, b) = finVec(α⁻¹ (b - x_f⁻¹ γ)) + x⁻¹ γ`.
  refine V.denseRange_fst_rationalVectors.induction_on a
    (isClosed_le (by fun_prop) continuous_const) fun γ ↦ ?_
  have hy : (((V.rationalVectors γ).1, b) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) =
      W.finVec (W.finCoord.symm (b - (V.rationalVectors γ).2)) + V.rationalVectors γ :=
    Prod.ext (by simp [finVec_eq_coordEquiv]) (by simp [finVec_eq_coordEquiv])
  rw [hy, hθ.apply_heisenbergRep_add, norm_mul, HeisenbergDatum.norm_apply, one_mul]
  exact hM _

variable {V}
variable {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
  {θ : W.spaceOfData s →L[ℂ] ℂ}

/-- *The vacuum has a nonzero theta value at a finite point*: for a theta functional {lean}`θ` of
$`\Lambda_V`, some $`z \in \mathbb{A}_f^n` has
$`\theta(\varrho(\operatorname{finVec}(z)) \operatorname{vac}) \ne 0`. -/
theorem exists_apply_dataHeisenbergRep_finVec_dataVacuum_ne_zero
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    ∃ z, θ (W.dataHeisenbergRep s (W.finVec z) (W.dataVacuum s)) ≠ 0 := by
  by_contra! h
  have h0 := W.norm_apply_dataHeisenbergRep_le_of_forall_finVec V hθ.isLatticeInvariant
    (M := 0) fun z ↦ by rw [h z, norm_zero]
  rw [dataHeisenbergRep_eq, dataVacuum_eq] at h0
  have h1 := hθ.integral_norm_sq_eq_one
  simp_rw [norm_le_zero_iff.1 (h0 _), norm_zero, zero_pow two_ne_zero, integral_zero] at h1
  exact zero_ne_one h1

variable [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
  [ν.IsAddRightInvariant]

/-- *The norm is bounded by the theta values at the finite points*: for a theta functional {lean}`θ`
of $`\Lambda_V` and a right-invariant probability measure on $`\mathbb{A}^n / \Lambda_V`, if
$`|\theta(\varrho(\operatorname{finVec}(z)) f)| \le M` for every $`z \in \mathbb{A}_f^n`, then
$`|\langle f, f\rangle| \le M^2`.
-/
theorem norm_innerSL_self_le_of_forall_finVec [IsProbabilityMeasure ν]
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {f : W.spaceOfData s}
    {M : ℝ} (hM : ∀ z, ‖θ (W.dataHeisenbergRep s (W.finVec z) f)‖ ≤ M) :
    ‖ReproducingModel.innerSL f f‖ ≤ M ^ 2 := by
  have h := W.norm_apply_dataHeisenbergRep_le_of_forall_finVec V hθ.isLatticeInvariant hM
  rw [dataHeisenbergRep_eq] at h
  rw [hθ.innerSL_eq_integral, ← mul_one (M ^ 2), ← probReal_univ (μ := ν)]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [norm_mul, Complex.norm_conj, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

/-- *Theta values at the finite points determine a vector*: for a theta functional {lean}`θ` of
$`\Lambda_V`, if $`\theta(\varrho(\operatorname{finVec}(z)) f) = 0` for every
$`z \in \mathbb{A}_f^n`, then $`f = 0`. -/
theorem eq_zero_of_apply_dataHeisenbergRep_finVec_eq_zero [IsFiniteMeasure ν]
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {f : W.spaceOfData s}
    (hf : ∀ z, θ (W.dataHeisenbergRep s (W.finVec z) f) = 0) : f = 0 := by
  have h := W.norm_apply_dataHeisenbergRep_le_of_forall_finVec V hθ.isLatticeInvariant
    (M := 0) fun z ↦ by rw [hf z, norm_zero]
  rw [dataHeisenbergRep_eq] at h
  refine hθ.injective_apply_heisenbergRep (funext fun y ↦ ?_)
  simpa using h y

end TauCeti.WeilData
