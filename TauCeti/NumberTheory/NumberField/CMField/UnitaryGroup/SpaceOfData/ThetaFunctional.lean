/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.RationalVectors
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import TauCeti.Analysis.HeisenbergModel.ThetaFunctional.OrthogonalSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta functionals on the space of data

Let $`V = (J, x)` be a hermitian space with an adelic frame of signs $`s` over a CM field $`E`
({name}`TauCeti.FramedHermitianSpace`), with rational vectors $`\Lambda_V = x^{-1} E^{\iota}` in
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`
({name}`TauCeti.FramedHermitianSpace.rationalVectors`). On the space of data $`\mathcal{S}(V)`
({name}`TauCeti.WeilData.spaceOfData`) the Heisenberg datum is the adelic datum
$`\beta_s(x, y) = \psi(\tfrac{1}{2} j \cdot y^* \varepsilon_s x)` of $`t = j/2`, and $`\Lambda_V` is
a self-dual lattice of it.

So the abstract theory of theta functionals of
{module}`TauCeti.Analysis.HeisenbergModel.ThetaFunctional` applies to $`\Lambda_V` on
$`\mathcal{S}(V)`: after rewriting with {name}`TauCeti.WeilData.dataHeisenbergRep_eq` and
{name}`TauCeti.WeilData.dataVacuum_eq`, theta functionals exist
({name}`TauCeti.ReproducingModel.exists_isThetaFunctional`) and every invariant bounded form is a
multiple of one ({name}`TauCeti.ReproducingModel.IsThetaFunctional.eq_smul`), the summation formula
holds ({name}`TauCeti.ReproducingModel.IsLatticeInvariant.hasSum_mul_innerSL`,
{name}`TauCeti.ReproducingModel.IsThetaFunctional.hasSum_innerSL`), the inner product is the mean of
the theta functions ({name}`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral`), and a
vector is determined by its theta function
({name}`TauCeti.ReproducingModel.IsThetaFunctional.injective_apply_heisenbergRep`), each with
{forward}`TauCeti.WeilData.isSelfDualLattice_rationalVectors` supplying the self-duality.

Theta functionals factor over products of data $`f_1 \boxtimes f_2`
({name}`TauCeti.WeilData.boxProd`): if the splitting
$`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^n` carries $`\Lambda_{V_1} \times 0`
and $`0 \times \Lambda_{V_2}` into a lattice $`\Lambda` of $`\mathbb{A}^n` (only this inclusion is
assumed), then for theta functionals $`\theta`, $`\theta_1`, $`\theta_2` of $`\Lambda`,
$`\Lambda_{V_1}`, $`\Lambda_{V_2}` there is $`c \ne 0` with
$`\theta(f_1 \boxtimes f_2) = c \cdot \theta_1(f_1) \cdot \theta_2(f_2)`, by the abstract
{name}`TauCeti.ReproducingModel.IsThetaFunctional.exists_apply_tmul`. For the orthogonal sum
$`V_1 \oplus V_2` ({name}`TauCeti.FramedHermitianSpace.sum`), whose rational vectors are
$`\Lambda_{V_1} \times \Lambda_{V_2}` ({name}`TauCeti.FramedHermitianSpace.rationalVectors_sum`),
moreover $`\|c\| = 1`.

## Main results

* {forward}`TauCeti.WeilData.isSelfDualLattice_rationalVectors`: $`\Lambda_V` is a self-dual lattice
  of the Heisenberg datum of the space of data.
* {forward}`TauCeti.WeilData.exists_isProbabilityMeasure_isThetaFunctional`: $`\mathcal{S}(V)` has a
  theta functional for some right-invariant probability measure on
  $`\mathbb{A}^{\iota} / \Lambda_V`.
* {forward}`TauCeti.ReproducingModel.IsThetaFunctional.exists_apply_boxProd`,
  {forward}`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd`,
  {forward}`TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_boxProd_sum`: theta
  functionals factor over products of data.

## Attribution

The factorisation is adapted from the source's lemma on the theta functional of a box product of
spaces in [src/Lib/Weil/Construction/CanonicalTheta.lean][CanonicalTheta] and from the source's
box-product theta lemmas for the target and the source side in
[src/Lib/Weil/DualPair/FiniteAction.lean][FiniteAction] of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There it is an exact equality for the canonical theta
functionals, stated for spaces and spaces of maps; here the theta functionals are arbitrary, so
uniqueness gives a constant $`c`.

[CanonicalTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/CanonicalTheta.lean
[FiniteAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/FiniteAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The rational vectors $`\Lambda_V` are a self-dual lattice of the Heisenberg datum
$`\beta_s(x, y) = \psi(\tfrac{1}{2} j \cdot y^* \varepsilon_s x)` of the space of data. -/
theorem isSelfDualLattice_rationalVectors :
    (adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s).IsSelfDualLattice
      V.rationalVectors :=
  V.isSelfDualLattice_rationalVectors _ _ (div_ne_zero W.j_ne_zero two_ne_zero)

/-- The space of data $`\mathcal{S}(V)` has a theta functional for some right-invariant probability
measure on $`\mathbb{A}^{\iota} / \Lambda_V`. -/
theorem exists_isProbabilityMeasure_isThetaFunctional :
    ∃ (ν : Measure (((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range))
      (θ : W.spaceOfData s →L[ℂ] ℂ), IsProbabilityMeasure ν ∧ ν.IsAddRightInvariant ∧
        ReproducingModel.IsThetaFunctional V.rationalVectors ν θ := by
  let ν : Measure (((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : W.spaceOfData s →L[ℂ] ℂ,
      ReproducingModel.IsThetaFunctional V.rationalVectors ν θ :=
    ReproducingModel.exists_isThetaFunctional (W.isSelfDualLattice_rationalVectors V)
  exact ⟨ν, θ, inferInstance, inferInstance, hθ⟩

end TauCeti.WeilData

namespace TauCeti.ReproducingModel.IsThetaFunctional

open WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}
  {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}
  {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸ V₁.rationalVectors.range)}
  {ν₂ : Measure (((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ⧸ V₂.rationalVectors.range)}
  [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant] [IsProbabilityMeasure ν₂]
  [ν₂.IsAddRightInvariant] {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ} {θ₂ : W.spaceOfData s₂ →L[ℂ] ℂ}

/-- *Theta functionals factor over products of data.* If the splitting
$`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^n` of {lean}`e` carries
$`\Lambda_{V_1} \times 0` and $`0 \times \Lambda_{V_2}` into the lattice $`\Lambda = \varphi(I)`,
and {lean}`θ`, {lean}`θ₁`, {lean}`θ₂` are theta functionals of $`\Lambda`, $`\Lambda_{V_1}`,
$`\Lambda_{V_2}`, then $`\theta(f_1 \boxtimes f_2) = c \cdot \theta_1(f_1) \cdot \theta_2(f_2)` for
a nonzero constant $`c`. -/
theorem exists_apply_boxProd {I : Type*} [AddCommGroup I]
    {φ : I →+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)}
    {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsThetaFunctional φ ν θ) (hs : s ∘ e = Sum.elim s₁ s₂)
    (h₁ : ∀ γ, adelicSplitEquiv E e (V₁.rationalVectors γ, 0) ∈ φ.range)
    (h₂ : ∀ γ, adelicSplitEquiv E e (0, V₂.rationalVectors γ) ∈ φ.range)
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    (hθ₂ : IsThetaFunctional V₂.rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f₁ f₂, θ (W.boxProd hs f₁ f₂) = c * θ₁ f₁ * θ₂ f₂ := by
  simp_rw [← splitOrthogonalSum_equiv W hs] at h₁ h₂
  simpa only [boxProd_eq] using hθ.exists_apply_tmul (W.splitOrthogonalSum hs) h₁ h₂
    (W.isSelfDualLattice_rationalVectors V₁) (W.isSelfDualLattice_rationalVectors V₂) hθ₁ hθ₂

/-- *Theta functionals factor with a unit constant over a matching splitting.* If the splitting
$`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^n` of {lean}`e` identifies
$`\Lambda_{V_1} \times \Lambda_{V_2}` with the lattice $`\Lambda = \varphi(I)` via an equivalence
{lean}`ψ`, and {lean}`θ`, {lean}`θ₁`, {lean}`θ₂` are theta functionals of $`\Lambda`,
$`\Lambda_{V_1}`, $`\Lambda_{V_2}`, then
$`\theta(f_1 \boxtimes f_2) = c \cdot \theta_1(f_1) \cdot \theta_2(f_2)` for a constant $`c` with
$`\|c\| = 1`. -/
theorem exists_norm_eq_one_apply_boxProd {I : Type*} [AddCommGroup I]
    {φ : I →+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])}
    [CompactSpace (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)]
    [OpensMeasurableSpace (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)]
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)]
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ φ.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsThetaFunctional φ ν θ) (hs : s ∘ e = Sum.elim s₁ s₂)
    (ψ : (n₁ → E) × (n₂ → E) ≃ I)
    (hψ : ∀ p, φ (ψ p) = adelicSplitEquiv E e (V₁.rationalVectors p.1, V₂.rationalVectors p.2))
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    (hθ₂ : IsThetaFunctional V₂.rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f₁ f₂, θ (W.boxProd hs f₁ f₂) = c * θ₁ f₁ * θ₂ f₂ := by
  simp_rw [← splitOrthogonalSum_equiv W hs] at hψ
  simpa only [boxProd_eq] using hθ.exists_norm_eq_one_apply_tmul (W.splitOrthogonalSum hs) ψ hψ
    (W.isSelfDualLattice_rationalVectors V₁) (W.isSelfDualLattice_rationalVectors V₂) hθ₁ hθ₂

/-- *Theta functionals factor over the orthogonal sum of spaces*, with a unit constant: for theta
functionals {lean}`θ`, {lean}`θ₁`, {lean}`θ₂` of the rational vectors of $`V_1 \oplus V_2`,
{lean}`V₁`, {lean}`V₂`, $`\theta(f_1 \boxtimes f_2) = c \cdot \theta_1(f_1) \cdot \theta_2(f_2)`
with $`\|c\| = 1`. -/
theorem exists_norm_eq_one_apply_boxProd_sum
    {ν : Measure (((n₁ ⊕ n₂ → InfiniteAdeleRing E) × (n₁ ⊕ n₂ → 𝔸ᶠ[E])) ⧸
      (V₁.sum V₂).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (Sum.elim s₁ s₂) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V₁.sum V₂).rationalVectors ν θ)
    (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    (hθ₂ : IsThetaFunctional V₂.rationalVectors ν₂ θ₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f₁ f₂,
      θ (W.boxProd (s := Sum.elim s₁ s₂) (e := Equiv.refl _) rfl f₁ f₂) = c * θ₁ f₁ * θ₂ f₂ :=
  hθ.exists_norm_eq_one_apply_boxProd (e := Equiv.refl _) rfl
    (Equiv.sumArrowEquivProdArrow _ _ _).symm (fun p ↦ V₁.rationalVectors_sum V₂ p.1 p.2) hθ₁ hθ₂

end TauCeti.ReproducingModel.IsThetaFunctional
