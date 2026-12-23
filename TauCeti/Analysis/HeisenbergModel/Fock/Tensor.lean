/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# External products in the Fock model

This file treats the external products of the Fock model.

A splitting $`e : \iota_1 \oplus \iota_2 \simeq \iota` of the coordinates compatible with the signs
makes $`\beta_{\varepsilon}` and the Gaussian the orthogonal sum of those of the two parts
({forward}`TauCeti.Fock.coordSum`), so the tensor product of
{name}`TauCeti.HeisenbergDatum.OrthogonalSum` gives the external product
$`v \otimes w \in \mathcal{F}(\varepsilon)` of $`v \in \mathcal{F}(\varepsilon_1)` and
$`w \in \mathcal{F}(\varepsilon_2)`, and $`v_P \otimes v_Q = v_{PQ}`.

For a finite type $`T`, the external product $`\otimes_{\tau} v_{\tau}` of Fock vectors
$`v_{\tau} \in \mathcal{F}(\varepsilon)` is the function
$`x \mapsto \prod_{\tau} v_{\tau}(x(\tau, \cdot))` on $`T \times \iota \to \mathbb{C}`, a vector of
the Fock space of the signs $`(\tau, i) \mapsto \varepsilon i`: the reproducing kernel, the Gaussian
and the measure all factor over the blocks, and an integral over $`T \times \iota \to \mathbb{C}` of
a product of functions of the blocks is the product of the integrals. The map is a bounded
multilinear map with $`\lVert \otimes v_{\tau} \rVert = \prod \lVert v_{\tau} \rVert`,
$`\langle \otimes v_{\tau}, \otimes w_{\tau} \rangle = \prod \langle v_{\tau}, w_{\tau} \rangle` and
$`\otimes v_{P_{\tau}} = v_{\prod P_{\tau}}`. Block diagonal elements $`(u_{\tau})` of the unitary
group, Mathlib's {name}`Matrix.blockDiagonal` reindexed from $`\iota \times T` to $`T \times \iota`,
have multiplier $`\prod_{\tau} \Delta_{\infty}(u_{\tau})` and act factor by factor:
$`\omega((u_{\tau})) (\otimes v_{\tau}) = \otimes \omega(u_{\tau}) v_{\tau}`.

## Main definitions

* {forward}`TauCeti.Fock.coordSum`, {forward}`TauCeti.Fock.boxProd`: the splitting of the
  coordinates as an orthogonal sum, and the external product along it.
* {forward}`TauCeti.Fock.blockSplitEquiv`: the splitting
  $`S \times \iota_1 \sqcup S \times \iota_2 \simeq S \times \iota` of the block coordinates induced
  by a splitting of the coordinates.
* {forward}`TauCeti.Fock.piTensor`: the external product $`\otimes_{\tau} v_{\tau}` of a finite
  family.
* {forward}`TauCeti.Fock.blockDiagonalHom`,
  {forward (full := TauCeti.Fock.continuous_blockDiagonalHom)}`continuous_blockDiagonalHom`: the
  block diagonal embedding $`U(\varepsilon)^T \to U(\varepsilon \circ pr_2)`, continuous.

## Main results

* {forward}`TauCeti.Fock.boxProd_polyVector`: $`v_P \otimes v_Q = v_{PQ}`.
* {forward}`TauCeti.Fock.integral_gaussian_smul_eq_integral_integral`: a Gaussian integral splits
  into iterated Gaussian integrals along a splitting of the coordinates.
* {forward}`TauCeti.Fock.norm_piTensor`, {forward}`TauCeti.Fock.innerSL_piTensor`,
  {forward}`TauCeti.Fock.piTensor_polyVector`:
  $`\lVert \otimes v_{\tau} \rVert = \prod \lVert v_{\tau} \rVert`,
  $`\langle \otimes v_{\tau}, \otimes w_{\tau} \rangle = \prod \langle v_{\tau}, w_{\tau} \rangle`
  and $`\otimes v_{P_{\tau}} = v_{\prod P_{\tau}}`.
* {forward}`TauCeti.Fock.multiplier_blockDiagonalHom`, {forward}`TauCeti.Fock.weilRep_piTensor`:
  block diagonal elements have multiplier $`\prod_{\tau} \Delta_{\infty}(u_{\tau})` and act factor
  by factor.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/Weil/Fock/Basic.lean][Basic] (New.Fock.realCoordSum, New.Fock.realBoxProd,
New.Fock.realBoxProd_polyVector, New.Fock.pi_normalizedVolume, New.Fock.piTensor,
New.Fock.fockInner_piTensor, New.Fock.piTensor_polyVector, New.Fock.blockMatrix,
New.Fock.blockU, New.Fock.realMultiplier_blockU, New.Fock.realWeil_piTensor). The source's
identity of product measures is replaced by the integral identity
{forward}`TauCeti.Fock.integral_prod_block`, built on {name}`TauCeti.measurePreserving_curry`, and
its blockMatrix by Mathlib's {name}`Matrix.blockDiagonal` reindexed along {name}`Equiv.prodComm`.

{forward (full := TauCeti.Fock.integral_gaussian_smul_eq_integral_integral)}`integral_gaussian_smul_eq_integral_integral`
is the splitting step of New.Space.Splitting.IsAdapted.map\_projReal\_eq\_integral\_frameAt in
[src/Lib/Weil/MixedModel/RealTheta.lean][RealTheta] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[Basic]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Fock/Basic.lean
[RealTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/RealTheta.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public noncomputable section

open MeasureTheory Complex Finset MvPolynomial Matrix
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### Splittings of the coordinates -/

section Splitting

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ}

variable (ι₁ ι₂) in
/-- The isomorphism
$`(\iota_1 \to \mathbb{C}) \times (\iota_2 \to \mathbb{C}) \simeq (\iota \to \mathbb{C})` of a
splitting $`e : \iota_1 \oplus \iota_2 \simeq \iota` of the coordinates. -/
def coordSumEquiv (e : ι₁ ⊕ ι₂ ≃ ι) : (ι₁ → ℂ) × (ι₂ → ℂ) ≃ₜ+ (ι → ℂ) :=
  ((ContinuousLinearEquiv.sumPiEquivProdPi ℂ ι₁ ι₂ fun _ ↦ ℂ).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) e)).toContinuousAddEquiv

omit [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
@[simp]
theorem coordSumEquiv_apply (e : ι₁ ⊕ ι₂ ≃ ι) (x : (ι₁ → ℂ) × (ι₂ → ℂ)) (j : ι₁ ⊕ ι₂) :
    coordSumEquiv ι₁ ι₂ e x (e j) = Sum.elim x.1 x.2 j := by
  cases j <;> exact Equiv.piCongrLeft_apply_apply (P := fun _ ↦ ℂ) e _ _

omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- A sum over {lean}`ι` of a function of the coordinates of {forward_lean}`coordSumEquiv e x`
splits along {lean}`e`. -/
private theorem sum_coordSumEquiv (e : ι₁ ⊕ ι₂ ≃ ι) (f : ι → ℂ) :
    ∑ i, f i = ∑ j, f (e (Sum.inl j)) + ∑ j, f (e (Sum.inr j)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type]

omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The Gaussian splits along a splitting of the coordinates: the Gaussian of
{forward_lean}`coordSumEquiv e x` is the product of the Gaussians of the two parts of {lean}`x`. -/
theorem gaussian_coordSumEquiv (e : ι₁ ⊕ ι₂ ≃ ι) (x : (ι₁ → ℂ) × (ι₂ → ℂ)) :
    gaussian ι (coordSumEquiv ι₁ ι₂ e x) = gaussian ι₁ x.1 * gaussian ι₂ x.2 := by
  simp only [gaussian_apply, ← Complex.exp_add]
  congr 1
  rw [sum_coordSumEquiv e]
  simp only [coordSumEquiv_apply, Sum.elim_inl, Sum.elim_inr]
  ring

variable {e : ι₁ ⊕ ι₂ ≃ ι}

omit [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem holomorphicCoord_coordSumEquiv_inl (he : ε ∘ e = Sum.elim ε₁ ε₂)
    (x : (ι₁ → ℂ) × (ι₂ → ℂ)) (j : ι₁) :
    holomorphicCoord ε (coordSumEquiv ι₁ ι₂ e x) (e (Sum.inl j)) = holomorphicCoord ε₁ x.1 j := by
  have := congrFun he (Sum.inl j)
  simp only [Function.comp_apply, Sum.elim_inl] at this
  simp [holomorphicCoord_apply, this]

omit [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem holomorphicCoord_coordSumEquiv_inr (he : ε ∘ e = Sum.elim ε₁ ε₂)
    (x : (ι₁ → ℂ) × (ι₂ → ℂ)) (j : ι₂) :
    holomorphicCoord ε (coordSumEquiv ι₁ ι₂ e x) (e (Sum.inr j)) = holomorphicCoord ε₂ x.2 j := by
  have := congrFun he (Sum.inr j)
  simp only [Function.comp_apply, Sum.elim_inr] at this
  simp [holomorphicCoord_apply, this]

/-- A splitting $`e : \iota_1 \oplus \iota_2 \simeq \iota` of the coordinates compatible with the
signs makes $`\beta_{\varepsilon}` and the Gaussian the orthogonal sum of those of {lean}`ε₁` and
{lean}`ε₂`. -/
def coordSum (he : ε ∘ e = Sum.elim ε₁ ε₂) :
    (heisenbergDatum ε).OrthogonalSum (heisenbergDatum ε₁) (heisenbergDatum ε₂) (gaussian ι)
      (gaussian ι₁) (gaussian ι₂) where
  equiv := coordSumEquiv ι₁ ι₂ e
  apply_equiv_equiv x y := by
    have h₁ (j : ι₁) : ε (e (Sum.inl j)) = ε₁ j := congrFun he (Sum.inl j)
    have h₂ (j : ι₂) : ε (e (Sum.inr j)) = ε₂ j := congrFun he (Sum.inr j)
    simp only [heisenbergDatum_apply, star_dotProduct_signMatrix_mulVec, ← Complex.exp_add]
    congr 1
    rw [sum_coordSumEquiv e, sum_coordSumEquiv e]
    simp only [coordSumEquiv_apply, Sum.elim_inl, Sum.elim_inr, h₁, h₂]
    ring
  vacuum_equiv := gaussian_coordSumEquiv e

variable (he : ε ∘ e = Sum.elim ε₁ ε₂)

@[simp]
theorem coordSum_equiv : (coordSum he).equiv = coordSumEquiv ι₁ ι₂ e := (rfl)

/-- The _external product_ $`v \otimes w` of Fock vectors along a splitting of the coordinates, the
tensor product of the orthogonal sum {name}`TauCeti.Fock.coordSum`. -/
def boxProd : FockSpace ε₁ →L[ℂ] FockSpace ε₂ →L[ℂ] FockSpace ε :=
  (coordSum he).tmul (measure ι)

theorem boxProd_apply (v : FockSpace ε₁) (w : FockSpace ε₂) (x : (ι₁ → ℂ) × (ι₂ → ℂ)) :
    boxProd he v w (coordSumEquiv ι₁ ι₂ e x) = v x.1 * w x.2 := by
  rw [boxProd, HeisenbergDatum.OrthogonalSum.tmul_apply, coordSum_equiv,
    ContinuousAddEquiv.symm_apply_apply]

/-- Along a splitting compatible with the signs, $`v_P \otimes v_Q = v_{PQ}`. -/
theorem boxProd_polyVector (P : MvPolynomial ι₁ ℂ) (Q : MvPolynomial ι₂ ℂ) :
    boxProd he (polyVector ε₁ P) (polyVector ε₂ Q) =
      polyVector ε (rename (e ∘ Sum.inl) P * rename (e ∘ Sum.inr) Q) := by
  ext y
  obtain ⟨x, rfl⟩ := (coordSumEquiv ι₁ ι₂ e).surjective y
  have h₁ : holomorphicCoord ε (coordSumEquiv ι₁ ι₂ e x) ∘ e ∘ Sum.inl = holomorphicCoord ε₁ x.1 :=
    funext (holomorphicCoord_coordSumEquiv_inl he x)
  have h₂ : holomorphicCoord ε (coordSumEquiv ι₁ ι₂ e x) ∘ e ∘ Sum.inr = holomorphicCoord ε₂ x.2 :=
    funext (holomorphicCoord_coordSumEquiv_inr he x)
  rw [boxProd_apply, polyVector_apply, polyVector_apply, polyVector_apply, eval_mul, eval_rename,
    eval_rename, h₁, h₂, ← coordSum_equiv he, (coordSum he).vacuum_equiv x]
  ring

omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
variable (e) in
/-- A Gaussian integral splits along a splitting $`e : \iota_1 \oplus \iota_2 \simeq \iota` of the
coordinates into iterated Gaussian integrals:
$`\int e(y) G(y)\, d\mu(y) = \int \int e(y_1) e(y_2) G(y_1, y_2)\, d\mu(y_2)\, d\mu(y_1)`, when
$`e \cdot G` is integrable. -/
theorem integral_gaussian_smul_eq_integral_integral {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {G : (ι → ℂ) → Y} (hG : Integrable (fun y ↦ gaussian ι y • G y) (measure ι)) :
    ∫ y, gaussian ι y • G y ∂measure ι =
      ∫ y₁, ∫ y₂, (gaussian ι₁ y₁ * gaussian ι₂ y₂) • G (coordSumEquiv ι₁ ι₂ e (y₁, y₂))
        ∂measure ι₂ ∂measure ι₁ := by
  classical
  have he : (1 : ι → ℤˣ) ∘ e = Sum.elim (1 : ι₁ → ℤˣ) (1 : ι₂ → ℤˣ) := by
    ext (j | j) <;> simp
  rw [(coordSum he).integral_eq_integral_prod (μ₁ := measure ι₁) (μ₂ := measure ι₂),
    integral_prod]
  · simp only [coordSum_equiv, gaussian_coordSumEquiv]
  · exact ((coordSum he).measurePreserving_equiv (μ := measure ι) (μ₁ := measure ι₁)
      (μ₂ := measure ι₂)).integrable_comp_emb
        (coordSum he).equiv.toMeasurableEquiv.measurableEmbedding |>.2 hG

end Splitting

/-! ### Products over a finite set -/

section Product

/-- The signs $`(\tau, i) \mapsto \varepsilon i` on $`T \times \iota`. -/
abbrev blockSign (S : Type*) (ε : ι → ℤˣ) : S × ι → ℤˣ := fun p ↦ ε p.2

omit [Fintype ι] [DecidableEq ι] in
variable (S : Type*) in
/-- The block signs of the positive signs are positive. -/
@[simp]
theorem blockSign_one : blockSign S (1 : ι → ℤˣ) = 1 :=
  (rfl)

section BlockSplit

variable (S : Type*) {ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι)

/-- The splitting $`S \times \iota_1 \sqcup S \times \iota_2 \simeq S \times \iota` of the block
coordinates induced by a splitting $`e : \iota_1 \oplus \iota_2 \simeq \iota` of the coordinates. -/
def blockSplitEquiv : (S × ι₁) ⊕ (S × ι₂) ≃ S × ι :=
  (Equiv.prodSumDistrib S ι₁ ι₂).symm.trans ((Equiv.refl S).prodCongr e)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem blockSplitEquiv_inl (p : S × ι₁) : blockSplitEquiv S e (.inl p) = (p.1, e (.inl p.2)) :=
  (rfl)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem blockSplitEquiv_inr (p : S × ι₂) : blockSplitEquiv S e (.inr p) = (p.1, e (.inr p.2)) :=
  (rfl)

omit [Fintype ι] [DecidableEq ι] in
variable {e} in
/-- The induced splitting of the block coordinates carries the signs
$`(\tau, i) \mapsto \varepsilon i` to those of {lean}`ε₁` followed by those of {lean}`ε₂`. -/
theorem blockSign_comp_blockSplitEquiv {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ}
    (he : ε ∘ e = Sum.elim ε₁ ε₂) :
    blockSign S ε ∘ blockSplitEquiv S e = Sum.elim (blockSign S ε₁) (blockSign S ε₂) :=
  funext fun p ↦ by rcases p with p | p <;> exact congrFun he _

end BlockSplit

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [DecidableEq ι] [DecidableEq T] in
/-- Currying $`T \times \iota \to \mathbb{C} \simeq T \to \iota \to \mathbb{C}` carries Lebesgue
measure to the product of Lebesgue measures. -/
private theorem measurePreserving_curry_volume :
    MeasurePreserving (MeasurableEquiv.curry T ι ℂ) (volume : Measure (T × ι → ℂ))
      (Measure.pi fun _ : T ↦ (volume : Measure (ι → ℂ))) :=
  TauCeti.measurePreserving_curry fun _ _ ↦ volume

omit [DecidableEq ι] [DecidableEq T] in
private theorem measure_prod_const :
    (ENNReal.ofReal ((1 / Real.pi) ^ Fintype.card (T × ι))).toReal =
      ∏ _τ : T, (ENNReal.ofReal ((1 / Real.pi) ^ Fintype.card ι)).toReal := by
  rw [prod_const, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    Fintype.card_prod, ← pow_mul, mul_comm, Finset.card_univ]

omit [DecidableEq ι] [DecidableEq T] in
/-- A product of integrable functions of the blocks $`x \langle\tau, \cdot\rangle` is integrable on
$`T \times \iota \to \mathbb{C}`. -/
theorem integrable_prod_block {𝕜 : Type*} [RCLike 𝕜] {f : T → (ι → ℂ) → 𝕜}
    (hf : ∀ τ, Integrable (f τ) (measure ι)) :
    Integrable (fun x : T × ι → ℂ ↦ ∏ τ, f τ fun i ↦ x (τ, i)) (measure (T × ι)) := by
  simp only [measure_def] at hf ⊢
  have h : Integrable (fun y : T → ι → ℂ ↦ ∏ τ, f τ (y τ))
      (Measure.pi fun _ : T ↦ (volume : Measure (ι → ℂ))) :=
    Integrable.fintype_prod fun τ ↦ (integrable_smul_measure (by simp [Real.pi_pos])
      ENNReal.ofReal_ne_top).1 (hf τ)
  exact ((measurePreserving_curry_volume.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 h).smul_measure ENNReal.ofReal_ne_top

omit [DecidableEq ι] [DecidableEq T] in
/-- The integral over $`T \times \iota \to \mathbb{C}` of a product of functions of the blocks is
the product of the integrals. -/
theorem integral_prod_block {𝕜 : Type*} [RCLike 𝕜] (f : T → (ι → ℂ) → 𝕜) :
    ∫ x : T × ι → ℂ, ∏ τ, f τ (fun i ↦ x (τ, i)) ∂measure (T × ι) =
      ∏ τ, ∫ y, f τ y ∂measure ι := by
  have h : ∫ x : T × ι → ℂ, ∏ τ, f τ (fun i ↦ x (τ, i)) = ∏ τ, ∫ y, f τ y := by
    rw [← integral_fintype_prod_eq_prod (μ := fun _ : T ↦ (volume : Measure (ι → ℂ))),
      ← measurePreserving_curry_volume.integral_comp' (fun y : T → ι → ℂ ↦ ∏ τ, f τ (y τ))]
    -- `MeasurableEquiv.curry` is `Function.curry`, and `Function.curry x τ` is `fun i ↦ x (τ, i)`.
    simp only [MeasurableEquiv.coe_curry]
    rfl
  simp only [measure_def, integral_smul_measure]
  rw [h, measure_prod_const]
  simp only [RCLike.real_smul_eq_coe_mul, map_prod, prod_mul_distrib]


/-- The reproducing kernel on $`T \times \iota \to \mathbb{C}` is the product of the kernels of the
blocks. -/
private theorem heisenbergDatum_mul_gaussian_block (x y : T × ι → ℂ) :
    heisenbergDatum (blockSign T ε) y x * gaussian (T × ι) (x - y) =
      ∏ τ, (heisenbergDatum ε (fun i ↦ y (τ, i)) (fun i ↦ x (τ, i)) *
        gaussian ι ((fun i ↦ x (τ, i)) - fun i ↦ y (τ, i))) := by
  simp only [heisenbergDatum_apply, gaussian_apply, star_dotProduct_signMatrix_mulVec,
    ← Complex.exp_add, ← Complex.exp_sum, Pi.sub_apply]
  congr 1
  simp only [Fintype.sum_prod_type, sum_div, ← sum_neg_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]

omit [DecidableEq ι] [DecidableEq T] in
/-- The Gaussian on $`T \times \iota \to \mathbb{C}` is the product of the Gaussians of the blocks.
-/
theorem gaussian_block (x : T × ι → ℂ) : gaussian (T × ι) x = ∏ τ, gaussian ι fun i ↦ x (τ, i) := by
  simp only [gaussian_apply, ← Complex.exp_sum]
  congr 1
  simp only [Fintype.sum_prod_type, ← sum_neg_distrib, sum_div]

omit [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] in
theorem holomorphicCoord_block (x : T × ι → ℂ) (τ : T) :
    (fun i ↦ holomorphicCoord (blockSign T ε) x (τ, i)) = holomorphicCoord ε fun i ↦ x (τ, i) :=
  funext fun i ↦ by simp only [holomorphicCoord_apply]

/-- The multilinear form $`v \mapsto \prod_{\tau} v(\tau)(x(\tau, \cdot))`. -/
private def prodAt (x : T × ι → ℂ) : ((_ : T) → FockSpace ε) →ₘₗ[ℂ] ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ T ℂ).compLinearMap fun τ ↦
    (ReproducingModel.evalCLM (fun i ↦ x (τ, i))).toLinearMap

omit [DecidableEq T] in
private theorem prodAt_apply (x : T × ι → ℂ) (v : T → FockSpace ε) :
    prodAt x v = ∏ τ, v τ (fun i ↦ x (τ, i)) := by
  simp [prodAt]

/-- The product {lean}`∏ τ, v τ (x ⟨τ, ·⟩)` of Fock vectors is reproduced by the kernel on
$`T \times \iota`. -/
private theorem integral_prod_mul_kernel (v : T → FockSpace ε) (x : T × ι → ℂ) :
    ∫ y, (∏ τ, v τ fun i ↦ y (τ, i)) *
        (heisenbergDatum (blockSign T ε) y x * gaussian (T × ι) (x - y)) ∂measure (T × ι) =
      ∏ τ, v τ fun i ↦ x (τ, i) := by
  simp_rw [heisenbergDatum_mul_gaussian_block, ← prod_mul_distrib]
  rw [integral_prod_block fun τ y ↦ v τ y * (heisenbergDatum ε y (fun i ↦ x (τ, i)) *
    gaussian ι ((fun i ↦ x (τ, i)) - y))]
  exact prod_congr rfl fun τ _ ↦ (v τ).integral_mul_kernel _

/-- The product of Fock vectors as a multilinear map. -/
private def piTensorAux : ((_ : T) → FockSpace ε) →ₘₗ[ℂ] FockSpace (blockSign T ε) where
  toFun v := ReproducingModel.mk (fun x ↦ ∏ τ, v τ fun i ↦ x (τ, i))
    (integrable_prod_block fun τ ↦ (v τ).integrable) (integral_prod_mul_kernel v)
  map_update_add' v σ a b := ReproducingModel.ext fun x ↦ by
    simp only [ReproducingModel.mk_apply, ReproducingModel.add_apply, ← prodAt_apply]
    exact (prodAt x).map_update_add v σ a b
  map_update_smul' v σ c a := ReproducingModel.ext fun x ↦ by
    simp only [ReproducingModel.mk_apply, ReproducingModel.smul_apply, RingHom.id_apply,
      ← prodAt_apply]
    exact (prodAt x).map_update_smul v σ c a

private theorem norm_piTensorAux (v : T → FockSpace ε) : ‖piTensorAux v‖ = ∏ τ, ‖v τ‖ := by
  rw [ReproducingModel.norm_eq_integral_norm]
  simp only [piTensorAux, MultilinearMap.coe_mk, ReproducingModel.mk_apply, norm_prod]
  rw [integral_prod_block fun τ y ↦ ‖v τ y‖]
  simp only [← ReproducingModel.norm_eq_integral_norm]

variable (T ε) in
/-- The _external product_ $`\otimes_{\tau} v_{\tau}` of a family of Fock vectors indexed by a
finite type {lean}`T`: the Fock vector $`x \mapsto \prod_{\tau} v(\tau)(x(\tau, \cdot))` for the
signs $`(\tau, i) \mapsto \varepsilon i` on $`T \times \iota`, a bounded multilinear map. -/
def piTensor :
    ContinuousMultilinearMap ℂ (fun _ : T ↦ FockSpace ε) (FockSpace (blockSign T ε)) :=
  piTensorAux.mkContinuous 1 fun v ↦ by rw [one_mul, norm_piTensorAux]

@[simp]
theorem piTensor_apply (v : T → FockSpace ε) (x : T × ι → ℂ) :
    piTensor ε T v x = ∏ τ, v τ fun i ↦ x (τ, i) := by
  simp [piTensor, piTensorAux]

theorem norm_piTensor (v : T → FockSpace ε) : ‖piTensor ε T v‖ = ∏ τ, ‖v τ‖ :=
  norm_piTensorAux v

/-- $`\langle \otimes v_{\tau}, \otimes w_{\tau} \rangle =
\prod_{\tau} \langle v_{\tau}, w_{\tau} \rangle`. -/
theorem innerSL_piTensor (v w : T → FockSpace ε) :
    ReproducingModel.innerSL (piTensor ε T v) (piTensor ε T w) =
      ∏ τ, ReproducingModel.innerSL (v τ) (w τ) := by
  simp only [ReproducingModel.innerSL_apply, piTensor_apply, map_prod, ← prod_mul_distrib]
  exact integral_prod_block fun τ y ↦ conj (v τ y) * w τ y

/-- $`\otimes v_{P_{\tau}} = v_{\prod P_{\tau}}`, each $`P_{\tau}` renamed into the variables
$`(\tau, \cdot)`. -/
theorem piTensor_polyVector (P : T → MvPolynomial ι ℂ) :
    piTensor ε T (fun τ ↦ polyVector ε (P τ)) =
      polyVector (blockSign T ε) (∏ τ, rename (fun i ↦ (τ, i)) (P τ)) := by
  ext x
  simp only [piTensor_apply, polyVector_apply, map_prod, eval_rename, gaussian_block,
    prod_mul_distrib, Function.comp_def, ← holomorphicCoord_block]

/-! ### Block diagonal elements of $`U(\varepsilon)` -/

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
private theorem reindex_blockDiagonal_apply (M : T → Matrix ι ι ℂ) (p q : T × ι) :
    reindex (Equiv.prodComm ι T) (Equiv.prodComm ι T) (blockDiagonal M) p q =
      if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by
  simp [blockDiagonal_apply]

omit [Fintype ι] [Fintype T] in
private theorem signMatrix_blockSign :
    signMatrix (blockSign T ε) =
      reindex (Equiv.prodComm ι T) (Equiv.prodComm ι T) (blockDiagonal fun _ ↦ signMatrix ε) := by
  ext ⟨τ, i⟩ ⟨σ, j⟩
  simp only [signMatrix_eq_diagonal, diagonal_apply, reindex_blockDiagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

variable (T) in
/-- The block diagonal embedding $`U(\varepsilon)^T \to U(\varepsilon \circ pr_2)`: $`(u_{\tau})`
acts on $`T \times \iota \to \mathbb{C}` by Mathlib's {name}`Matrix.blockDiagonal` of the
$`u_{\tau}`, with rows and columns reindexed from $`\iota \times T` to $`T \times \iota`. -/
def blockDiagonalHom : (T → unitaryGroup ε) →* unitaryGroup (blockSign T ε) where
  toFun u := unitaryGroupOf.ofMatrix isUnit_signMatrix
    (reindex (Equiv.prodComm ι T) (Equiv.prodComm ι T)
      (blockDiagonal fun τ ↦ ((u τ : GL ι ℂ) : Matrix ι ι ℂ))) (by
      rw [signMatrix_blockSign, star_eq_conjTranspose, conjTranspose_reindex,
        blockDiagonal_conjTranspose, ← coe_reindexRingEquiv, ← map_mul, ← map_mul,
        ← blockDiagonal_mul, ← blockDiagonal_mul]
      exact congrArg _ (congrArg _ (funext fun τ ↦ by
        simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.mp (u τ).property)))
  map_one' := Subtype.ext (Units.ext (by
    simp only [unitaryGroupOf.val_ofMatrix, Pi.one_apply, OneMemClass.coe_one, Units.val_one]
    rw [← Pi.one_def, blockDiagonal_one, ← coe_reindexRingEquiv, map_one]))
  map_mul' u u' := Subtype.ext (Units.ext (by
    simp only [unitaryGroupOf.val_ofMatrix, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul]
    rw [← coe_reindexRingEquiv, ← map_mul, ← blockDiagonal_mul]))

@[simp]
theorem val_blockDiagonalHom (u : T → unitaryGroup ε) :
    (((blockDiagonalHom T u : unitaryGroup (blockSign T ε)) : GL (T × ι) ℂ) :
        Matrix (T × ι) (T × ι) ℂ) =
      reindex (Equiv.prodComm ι T) (Equiv.prodComm ι T)
        (blockDiagonal fun τ ↦ ((u τ : GL ι ℂ) : Matrix ι ι ℂ)) :=
  unitaryGroupOf.val_ofMatrix _ _ _

variable (T) in
/-- The block diagonal embedding is continuous. -/
@[fun_prop]
theorem continuous_blockDiagonalHom : Continuous (blockDiagonalHom (ε := ε) T) := by
  refine (unitaryGroupOf.isClosedEmbedding_val isUnit_signMatrix).continuous_iff.mpr ?_
  simp only [Function.comp_def, val_blockDiagonalHom]
  exact (continuous_pi fun τ ↦ (Units.continuous_val.comp continuous_subtypeVal).comp
    (continuous_apply τ)).matrix_blockDiagonal.matrix_reindex _ _

/-- A block diagonal element acts block by block. -/
theorem blockDiagonalHom_smul_apply (u : T → unitaryGroup ε) (y : T × ι → ℂ) (τ : T) :
    (fun i ↦ (blockDiagonalHom T u • y) (τ, i)) = u τ • fun i ↦ y (τ, i) := by
  ext i
  simp [smul_def, mulVec, dotProduct, Fintype.sum_prod_type, reindex_blockDiagonal_apply, ite_mul]

/-- The bijection between the negative indices of $`T \times \iota` and {lean}`T` times those of
{lean}`ι`. -/
private def negIndexEquiv :
    {p : T × ι // blockSign T ε p = -1} ≃ T × {i // ε i = -1} where
  toFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  invFun q := ⟨(q.1, q.2.val), q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- $`\Delta_{\infty}` is multiplicative on block diagonal elements:
$`\Delta_{\infty}((u_{\tau})) = \prod_{\tau} \Delta_{\infty}(u_{\tau})`.
-/
theorem multiplier_blockDiagonalHom (u : T → unitaryGroup ε) :
    multiplier (blockSign T ε) (blockDiagonalHom T u) = ∏ τ, multiplier ε (u τ) := by
  have h_block : negBlock (blockSign T ε) (reindex (Equiv.prodComm ι T) (Equiv.prodComm ι T)
      (blockDiagonal fun τ ↦ ((u τ : GL ι ℂ) : Matrix ι ι ℂ))) =
      (reindex (Equiv.prodComm _ T) (Equiv.prodComm _ T)
        (blockDiagonal fun τ ↦ negBlock ε ((u τ : GL ι ℂ) : Matrix ι ι ℂ))).submatrix
          negIndexEquiv negIndexEquiv := by
    ext p q
    simp only [negBlock_apply, submatrix_apply, reindex_blockDiagonal_apply, negIndexEquiv,
      Equiv.coe_fn_mk]
  simp only [multiplier_apply, val_blockDiagonalHom, h_block, det_submatrix_equiv_self,
    det_reindex_self, det_blockDiagonal, map_prod]

/-- Block diagonal elements act on external products factor by factor:
$`\omega((u_{\tau})) (\otimes v_{\tau}) = \otimes \omega(u_{\tau}) v_{\tau}`. -/
theorem weilRep_piTensor (u : T → unitaryGroup ε) (v : T → FockSpace ε) :
    weilRep (blockSign T ε) (blockDiagonalHom T u) (piTensor ε T v) =
      piTensor ε T fun τ ↦ weilRep ε (u τ) (v τ) := by
  ext x
  simp only [ReproducingModel.weilRep_apply, piTensor_apply, multiplier_blockDiagonalHom]
  rw [prod_mul_distrib]
  congr 1
  simp_rw [heisenbergDatum_mul_gaussian_block, blockDiagonalHom_smul_apply, ← prod_mul_distrib]
  exact integral_prod_block fun τ y ↦ v τ y * (heisenbergDatum ε (u τ • y) (fun i ↦ x (τ, i)) *
    gaussian ι ((fun i ↦ x (τ, i)) - u τ • y))

end Product

end TauCeti.Fock
