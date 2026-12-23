/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import TauCeti.Analysis.HeisenbergModel.Wiener
import TauCeti.Analysis.RCLike.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta functionals on orthogonal sums

Let $`S` be an orthogonal sum of Heisenberg data with vacua
({name}`TauCeti.HeisenbergDatum.OrthogonalSum`), with splitting $`W_1 \times W_2 \simeq W`, the
equivalence {name}`TauCeti.HeisenbergDatum.OrthogonalSum.equiv` of $`S` and tensor product
$`v \otimes w` of model vectors, and let $`\Lambda = \varphi(I)`, $`\Lambda_1 = \varphi_1(I_1)`,
$`\Lambda_2 = \varphi_2(I_2)` be lattices of $`W`, $`W_1`, $`W_2` with the splitting maps
$`\Lambda_1 \times 0` into $`\Lambda` and the splitting maps $`0 \times \Lambda_2` into $`\Lambda`.
This file proves that theta functionals factor over the tensor product: for theta functionals
$`\theta_1`, $`\theta_2` of the self-dual lattices $`\Lambda_1`, $`\Lambda_2`, every bounded form
$`\mathcal{l}` invariant under $`\Lambda` satisfies
$`\mathcal{l} (v \otimes w) = c \cdot \theta_1 v \cdot \theta_2 w` for a constant $`c`, and
$`c \ne 0` when $`\mathcal{l}` is a theta functional of $`\Lambda`.

Fixing $`w`, the form $`v \mapsto \mathcal{l} (v \otimes w)` is invariant under $`\Lambda_1`, since
$`\varrho(\lambda_1) v \otimes w` is $`\varrho(x)(v \otimes w)`, with $`x` the image of
$`(\lambda_1, 0)` under the splitting, so it is a multiple of $`\theta_1` by uniqueness
({name}`TauCeti.ReproducingModel.IsThetaFunctional.eq_smul`); the same holds in $`w`. The constant
is nonzero because $`\varrho x e = \varrho x_1 e_1 \otimes \varrho x_2 e_2`, so $`c = 0` would make
the theta function of the vacuum vanish, against the normalisation of $`\mathcal{l}`.

## Main results

* {forward}`TauCeti.ReproducingModel.IsLatticeInvariant.exists_apply_tmul`: invariant forms factor
  over the tensor product.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.exists_apply_tmul`: theta functionals factor
  over the tensor product, with a nonzero constant; only that $`\Lambda` contains the image of
  $`\Lambda_1 \times \Lambda_2` under the splitting is assumed.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_tmul`: if
  $`\Lambda = \operatorname{equiv}_S(\Lambda_1 \times \Lambda_2)`, the constant has norm $`1`, by
  comparing the summation formulas.

## Attribution

Adapted from the source's theta box-product lemma for spaces in
[src/Lib/Weil/Construction/CanonicalTheta.lean][CanonicalTheta] and from the source's theta
box-product lemma for the target and the source's theta box-product lemma for the source in
[src/Lib/Weil/DualPair/FiniteAction.lean][FiniteAction] of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the equality is exact, for the canonical theta
functionals of spaces and of spaces of maps; here the theta functionals are arbitrary, so uniqueness
gives a constant, and the data are an orthogonal sum of any Heisenberg data.

[CanonicalTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/CanonicalTheta.lean
[FiniteAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/FiniteAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

variable {W W₁ W₂ : Type*} [AddCommGroup W] [TopologicalSpace W] [AddCommGroup W₁]
  [TopologicalSpace W₁] [AddCommGroup W₂] [TopologicalSpace W₂]
  {β : HeisenbergDatum W} {β₁ : HeisenbergDatum W₁} {β₂ : HeisenbergDatum W₂}
  {e : W → ℂ} {e₁ : W₁ → ℂ} {e₂ : W₂ → ℂ} {I I₁ I₂ : Type*} [AddCommGroup I] [AddCommGroup I₁]
  [AddCommGroup I₂] {φ : I →+ W} {φ₁ : I₁ →+ W₁} {φ₂ : I₂ →+ W₂}

namespace ReproducingModel

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁] [SecondCountableTopology W₁]
  [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂] [SecondCountableTopology W₂]
  {μ : Measure W} {μ₁ : Measure W₁} {μ₂ : Measure W₂} [μ.IsAddHaarMeasure]
  [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] [β.IsVacuum μ e] [β₁.IsVacuum μ₁ e₁]
  [β₂.IsVacuum μ₂ e₂] (S : β.OrthogonalSum β₁ β₂ e e₁ e₂)

namespace IsLatticeInvariant

variable {ℓ : ReproducingModel β μ e →L[ℂ] ℂ}

/-- If the splitting maps $`\Lambda_1 \times 0` into $`\Lambda`, then for a form {lean}`ℓ` invariant
under $`\Lambda` and a vector {lean}`w`, the form $`v \mapsto \mathcal{l} (v \otimes w)` is
invariant under $`\Lambda_1`. -/
theorem comp_flip_tmul (hℓ : IsLatticeInvariant φ ℓ)
    (h₁ : ∀ γ, S.equiv (φ₁ γ, 0) ∈ φ.range) (w : ReproducingModel β₂ μ₂ e₂) :
    IsLatticeInvariant φ₁ (ℓ ∘L (S.tmul (μ₁ := μ₁) μ).flip w) :=
  hℓ.transport (σ := RingHom.id ℂ)
    (a := (S.equiv : W₁ × W₂ →+ W).comp (AddMonoidHom.inl W₁ W₂)) h₁
    (fun x v ↦ by
      have h := S.heisenbergRep_tmul (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂) v w (S.equiv (x, 0))
      rw [S.equiv.symm_apply_apply, HeisenbergDatum.Representation.zero_apply] at h
      exact h.symm)
    fun _ ↦ rfl

/-- If the splitting maps $`0 \times \Lambda_2` into $`\Lambda`, then for a form {lean}`ℓ` invariant
under $`\Lambda` and a vector {lean}`v`, the form $`w \mapsto \mathcal{l} (v \otimes w)` is
invariant under $`\Lambda_2`. -/
theorem comp_tmul (hℓ : IsLatticeInvariant φ ℓ)
    (h₂ : ∀ γ, S.equiv (0, φ₂ γ) ∈ φ.range) (v : ReproducingModel β₁ μ₁ e₁) :
    IsLatticeInvariant φ₂ (ℓ ∘L S.tmul (μ₂ := μ₂) μ v) :=
  hℓ.transport (σ := RingHom.id ℂ)
    (a := (S.equiv : W₁ × W₂ →+ W).comp (AddMonoidHom.inr W₁ W₂)) h₂
    (fun x w ↦ by
      have h := S.heisenbergRep_tmul (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂) v w (S.equiv (0, x))
      rw [S.equiv.symm_apply_apply, HeisenbergDatum.Representation.zero_apply] at h
      exact h.symm)
    fun _ ↦ rfl

variable [LocallyCompactSpace W₁] [T2Space W₁] [CompactSpace (W₁ ⧸ φ₁.range)]
  [OpensMeasurableSpace (W₁ ⧸ φ₁.range)] [MeasurableAdd (W₁ ⧸ φ₁.range)]
  {ν₁ : Measure (W₁ ⧸ φ₁.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  [LocallyCompactSpace W₂] [T2Space W₂] [CompactSpace (W₂ ⧸ φ₂.range)]
  [OpensMeasurableSpace (W₂ ⧸ φ₂.range)] [MeasurableAdd (W₂ ⧸ φ₂.range)]
  {ν₂ : Measure (W₂ ⧸ φ₂.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  {θ₁ : ReproducingModel β₁ μ₁ e₁ →L[ℂ] ℂ} {θ₂ : ReproducingModel β₂ μ₂ e₂ →L[ℂ] ℂ}

/-- *Invariant forms factor over orthogonal sums.* If the splitting maps $`\Lambda_1 \times 0` into
$`\Lambda` and the splitting maps $`0 \times \Lambda_2` into $`\Lambda`, and {lean}`θ₁`, {lean}`θ₂`
are theta functionals of the self-dual lattices $`\Lambda_1`, $`\Lambda_2`, then a form {lean}`ℓ`
invariant under $`\Lambda` satisfies
$`\mathcal{l} (v \otimes w) = c \cdot \theta_1 v \cdot \theta_2 w` for a constant $`c`. -/
theorem exists_apply_tmul (hℓ : IsLatticeInvariant φ ℓ)
    (h₁ : ∀ γ, S.equiv (φ₁ γ, 0) ∈ φ.range) (h₂ : ∀ γ, S.equiv (0, φ₂ γ) ∈ φ.range)
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂)
    (hθ₁ : IsThetaFunctional φ₁ ν₁ θ₁) (hθ₂ : IsThetaFunctional φ₂ ν₂ θ₂) :
    ∃ c : ℂ, ∀ v w, ℓ (S.tmul μ v w) = c * θ₁ v * θ₂ w := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hθ₁.ne_zero
  -- In each variable, the form is a multiple of the theta functional.
  have hv (w : ReproducingModel β₂ μ₂ e₂) : ∃ a : ℂ, ℓ ∘L (S.tmul μ).flip w = a • θ₁ :=
    ⟨_, hθ₁.eq_smul hφ₁ (hℓ.comp_flip_tmul S h₁ w)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, ℓ ∘L S.tmul μ u = b • θ₂ :=
    ⟨_, hθ₂.eq_smul hφ₂ (hℓ.comp_tmul S h₂ u)⟩
  refine ⟨b / θ₁ u, fun v w ↦ ?_⟩
  obtain ⟨a, ha⟩ := hv w
  have hav := congr($ha v)
  have hau := congr($ha u)
  have hbw := congr($hb w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.smul_apply, smul_eq_mul] at hav hau hbw
  rw [hav, ← mul_div_cancel_right₀ a hu, ← hau, hbw]
  ring

end IsLatticeInvariant

namespace IsThetaFunctional

variable [LocallyCompactSpace W₁] [T2Space W₁] [CompactSpace (W₁ ⧸ φ₁.range)]
  [OpensMeasurableSpace (W₁ ⧸ φ₁.range)] [MeasurableAdd (W₁ ⧸ φ₁.range)]
  {ν₁ : Measure (W₁ ⧸ φ₁.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  [LocallyCompactSpace W₂] [T2Space W₂] [CompactSpace (W₂ ⧸ φ₂.range)]
  [OpensMeasurableSpace (W₂ ⧸ φ₂.range)] [MeasurableAdd (W₂ ⧸ φ₂.range)]
  {ν₂ : Measure (W₂ ⧸ φ₂.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  {ν : Measure (W ⧸ φ.range)} {θ : ReproducingModel β μ e →L[ℂ] ℂ}
  {θ₁ : ReproducingModel β₁ μ₁ e₁ →L[ℂ] ℂ} {θ₂ : ReproducingModel β₂ μ₂ e₂ →L[ℂ] ℂ}

/-- *Theta functionals factor over orthogonal sums.* If the splitting maps $`\Lambda_1 \times 0`
into $`\Lambda` and the splitting maps $`0 \times \Lambda_2` into $`\Lambda`, and {lean}`θ`,
{lean}`θ₁`, {lean}`θ₂` are theta functionals of $`\Lambda` and of the self-dual lattices
$`\Lambda_1`, $`\Lambda_2`, then $`\theta (v \otimes w) = c \cdot \theta_1 v \cdot \theta_2 w` for a
nonzero constant $`c`. -/
theorem exists_apply_tmul (hθ : IsThetaFunctional φ ν θ)
    (h₁ : ∀ γ, S.equiv (φ₁ γ, 0) ∈ φ.range) (h₂ : ∀ γ, S.equiv (0, φ₂ γ) ∈ φ.range)
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂)
    (hθ₁ : IsThetaFunctional φ₁ ν₁ θ₁) (hθ₂ : IsThetaFunctional φ₂ ν₂ θ₂) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v w, θ (S.tmul μ v w) = c * θ₁ v * θ₂ w := by
  obtain ⟨c, hc⟩ := hθ.isLatticeInvariant.exists_apply_tmul S h₁ h₂ hφ₁ hφ₂ hθ₁ hθ₂
  refine ⟨c, fun h ↦ ?_, hc⟩
  -- If `c = 0`, the theta function of the vacuum vanishes, so its mean square is `0`, not `1`.
  have h_zero (x : W) : θ (heisenbergRep x vacuum) = 0 := by
    obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
    rw [S.heisenbergRep_equiv_vacuum (μ₁ := μ₁) (μ₂ := μ₂), hc, h, zero_mul, zero_mul]
  simpa [h_zero] using hθ.integral_norm_sq_eq_one

/-- *Theta functionals factor over orthogonal sums, with a unit constant.* If
$`\psi : I_1 \times I_2 \simeq I` reads the lattice $`\Lambda = \varphi(I)` as the image of
$`\Lambda_1 \times \Lambda_2` under the splitting, and {lean}`θ`, {lean}`θ₁`, {lean}`θ₂` are theta
functionals of $`\Lambda` and of the self-dual lattices $`\Lambda_1`, $`\Lambda_2`, then
$`\theta (v \otimes w) = c \cdot \theta_1 v \cdot \theta_2 w` with $`\|c\| = 1`. -/
theorem exists_norm_eq_one_apply_tmul [LocallyCompactSpace W] [T2Space W]
    [CompactSpace (W ⧸ φ.range)] [OpensMeasurableSpace (W ⧸ φ.range)]
    [MeasurableAdd (W ⧸ φ.range)] [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (hθ : IsThetaFunctional φ ν θ) (ψ : I₁ × I₂ ≃ I)
    (hψ : ∀ p, φ (ψ p) = S.equiv (φ₁ p.1, φ₂ p.2))
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂)
    (hθ₁ : IsThetaFunctional φ₁ ν₁ θ₁) (hθ₂ : IsThetaFunctional φ₂ ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v w, θ (S.tmul μ v w) = c * θ₁ v * θ₂ w := by
  obtain ⟨c, -, hc⟩ := hθ.exists_apply_tmul S (fun γ ↦ ⟨ψ (γ, 0), by rw [hψ, map_zero]⟩)
    (fun γ ↦ ⟨ψ (0, γ), by rw [hψ, map_zero]⟩) hφ₁ hφ₂ hθ₁ hθ₂
  refine ⟨c, ?_, hc⟩
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hθ₁.ne_zero
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hθ₂.ne_zero
  -- Read over `Λ₁ × Λ₂`, the summation formula of `θ` at `v ⊗ w` is a product of two series.
  have h := (ψ.hasSum_iff.2 (hθ.hasSum_innerSL (S.isSelfDualLattice hφ₁ hφ₂ ψ hψ)
    (S.tmul μ v w) (S.tmul μ v w))).tsum_eq
  simp_rw [Function.comp_apply, hψ, S.heisenbergRep_tmul (μ₁ := μ₁) (μ₂ := μ₂),
    S.equiv.symm_apply_apply, S.innerSL_tmul] at h
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_innerSL hφ₁.finite_preimage v v)
    (summable_norm_innerSL hφ₂.finite_preimage w w), (hθ₁.hasSum_innerSL hφ₁ v v).tsum_eq,
    (hθ₂.hasSum_innerSL hφ₂ w w).tsum_eq, hc] at h
  have hcc : c * conj c = 1 := by
    refine mul_right_cancel₀ (b := θ₁ v * conj (θ₁ v) * (θ₂ w * conj (θ₂ w)))
      (by simpa using ⟨hv, hw⟩) ?_
    rw [map_mul, map_mul] at h
    linear_combination -h
  exact TauCeti.RCLike.mul_conj_eq_one_iff.1 hcc

end IsThetaFunctional

end ReproducingModel

end TauCeti
