/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.ComplexLinearPart
public import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix coefficients of the Fock model between harmonic polynomial vectors

Let $`\omega_{\varepsilon}` be the Weil representation of $`U(\varepsilon)` on the Fock space
$`\mathcal{F}(\varepsilon)`, $`v_P` the polynomial vector of a complex polynomial $`P`, and
$`\langle v_Q, \omega_{\varepsilon}(u) v_P\rangle` a matrix coefficient between polynomial vectors.
In the harmonic matrix-coefficient formula, one takes a labelling $`d` of the coordinates, a matrix
$`u \in U(\varepsilon)` block diagonal for $`d` ($`u_{ij} = 0` whenever $`d_i \ne d_j`), and
_harmonic_ polynomials killed by the mixed second derivatives $`\partial_i \partial_j` with
$`d_i = d_j` and $`\varepsilon_i \ne \varepsilon_j`. With
$`C(u) = P_+ u P_+ + P_- \operatorname{conj}(u) P_-` ({name}`TauCeti.Fock.complexLinearPart`),
$`\langle v_Q, \omega_{\varepsilon}(u) v_P\rangle = \det(u_{--})^{-1} \langle v_{Q'}, v_P\rangle`,
where $`u_{--}` is the block of $`u` on the coordinates of sign $`-1` and $`Q'` is $`Q` after the
substitution $`X_b \mapsto \sum_t (C(u)^{-1})_{tb} X_t` ({name}`TauCeti.polynomialAction`). This
file proves that formula and its consequence that
$`\langle v_P, \omega_{\varepsilon}(u) v_P\rangle > 0` for positive definite $`u` and harmonic
$`P \ne 0`.

The proof is an induction on the degree of $`Q`
({name}`MvPolynomial.pderiv_pderiv_eq_zero_induction_on`) driven by three recurrence identities,
each stated under the weaker local hypotheses it actually uses:

* _Derivatives on the right_ ({forward}`TauCeti.Fock.innerSL_weilRep_pderiv`): no labelling is
  needed; it suffices that $`\partial_k Q = 0` whenever $`\varepsilon_k \ne \varepsilon_i` and
  $`u_{ki} \ne 0`, yielding
  $`\langle v_Q, \omega_{\varepsilon}(u) v_{\partial_i P}\rangle = \sum_k \operatorname{conj}(C(u)_{ki}) \langle v_{X_k Q}, \omega_{\varepsilon}(u) v_P\rangle`.
* _Factors $`X_j` on the left_ ({forward}`TauCeti.Fock.innerSL_X_mul_weilRep`): it suffices that
  $`u_{ki} = 0` whenever $`d_k \ne d_j`, $`d_i = d_j`, and $`\varepsilon_i = \varepsilon_j`, and
  that $`\partial_i Q = 0` whenever $`d_i = d_j` and $`\varepsilon_i \ne \varepsilon_j`, yielding
  $`\langle v_{X_j Q}, \omega_{\varepsilon}(u) v_P\rangle = \sum_i \operatorname{conj}((C(u)^{-1})_{ij}) \langle v_Q, \omega_{\varepsilon}(u) v_{\partial_i P}\rangle`.
* _Vanishing against the vacuum_ ({forward}`TauCeti.Fock.innerSL_vacuum_weilRep_X_mul_eq_zero`): it
  suffices that $`u_{ik} = 0` whenever $`d_k \ne d_j`, $`d_i = d_j`, and
  $`\varepsilon_i = \varepsilon_j`, and that $`\partial_i Q = 0` whenever $`d_i = d_j` and
  $`\varepsilon_i \ne \varepsilon_j`, yielding
  $`\langle e, \omega_{\varepsilon}(u) v_{X_j Q}\rangle = 0`.

The base case $`Q = 1` is
$`\langle e, \omega_{\varepsilon}(u) v_P\rangle = \det(u_{--})^{-1} \langle e, v_P\rangle`, by a
second induction on $`P` starting from {name}`TauCeti.Fock.weilRep_vacuum_apply_zero`. For
positivity, $`C(u)` is positive definite when $`u` is, so $`C(u)^{-1} = B^{H} B`, and the
coefficient becomes $`\det(u_{--})^{-1} \langle v_{B P}, v_{B P}\rangle` by the adjointness of
substitutions in the Fischer pairing ({name}`TauCeti.Fock.innerSL_polyVector_polynomialAction`).

## Main results

* {forward}`TauCeti.Fock.innerSL_weilRep_pderiv`: a derivative $`\partial_i` on the right.
* {forward}`TauCeti.Fock.innerSL_X_mul_weilRep`: a factor $`X_j` on the left.
* {forward}`TauCeti.Fock.innerSL_vacuum_weilRep_X_mul_eq_zero`: vanishing against the vacuum.
* {forward}`TauCeti.Fock.innerSL_vacuum_weilRep_polyVector`: the coefficient against the vacuum.
* {forward}`TauCeti.Fock.innerSL_polyVector_weilRep_polyVector`: the harmonic matrix-coefficient
  formula.
* {forward}`TauCeti.Fock.innerSL_polyVector_weilRep_polyVector_pos`: positivity at positive definite
  $`u`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit 72fead1, Apache 2.0, Copyright
2026 Anthropic, PBC), file [src/Lib/Weil/Fock/OscillatorPair.lean][OscillatorPair] (the source's
lemma for a derivative on the right, the source's lemma for a factor on the left, and the inductive
step of the source's lemma on the coefficient against the vacuum), and from its descendant
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis
at commit bc0e48a9c6, Apache 2.0), same file (the source's lemma on the coefficient against the
vacuum, the source's lemma identifying the matrix coefficient with the Fock inner product, and the
coefficient part of [fockInner_detTwist_pos][OscillatorPair-442]). The source's
$`\operatorname{linSubst}(A)` is {name}`TauCeti.polynomialAction` applied to $`A` here.

## References

* M. Kashiwara, M. Vergne, _On the Segal–Shale–Weil representations and harmonic polynomials_,
  Invent. Math. 44 (1978), 1–47.
* M. G. Davidson, *The harmonic representation of U(p,q) and its connection with the generalized
  unit disk*, Pacific J. Math. 129 (1987), 33–55, Proposition 2.2 (the harmonic matrix-coefficient
  formula {forward}`TauCeti.Fock.innerSL_polyVector_weilRep_polyVector`).
* R. Howe, _Transcending classical invariant theory_, J. Amer. Math. Soc. 2 (1989), 535–552.

[OscillatorPair]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Fock/OscillatorPair.lean
[OscillatorPair-442]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Fock/OscillatorPair.lean#L442
-/

public noncomputable section

open Matrix MvPolynomial
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace TauCeti.Fock

open ReproducingModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {κ : Type*} {d : ι → κ}
  (u : unitaryGroup ε)

/-- Let $`u \in U(\varepsilon)` and {lean}`Q` satisfy $`\partial_k Q = 0` for every $`k` with
$`\varepsilon k \ne \varepsilon i` and $`u_{ki} \ne 0`. Then a derivative $`\partial_i` on the right
of a matrix coefficient of $`\omega_{\varepsilon}(u)` becomes a combination of factors $`X_k` on the
left:
$`\langle v_Q, \omega_{\varepsilon}(u) v_{\partial_i P}\rangle = \sum_k \operatorname{conj}(C(u)_{ki}) \langle v_{X_k Q}, \omega_{\varepsilon}(u) v_P\rangle`,
where $`C(u) = P_+ u P_+ + P_- \operatorname{conj}(u) P_-` is the complex-linear part. -/
theorem innerSL_weilRep_pderiv
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ} {i : ι}
    (hQ : ∀ k, ε k ≠ ε i → ((u : GL ι ℂ) : Matrix ι ι ℂ) k i ≠ 0 → pderiv k Q = 0) :
    innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) =
      ∑ k, conj (complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ) k i) *
        innerSL (polyVector ε (X k * Q)) (weilRep ε u (polyVector ε P)) := by
  have h_other (k : ι) (hk : ε k ≠ ε i) :
      ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0 ∨
        innerSL (polyVector ε (pderiv k Q)) (weilRep ε u (polyVector ε P)) = 0 := by
    by_cases hu : ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0
    · exact .inl hu
    · simp [hQ k hk hu]
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · -- For `ε i = 1`, `∂_i` is the lowering operator `B_i`, and `C(u)_{ki} = u_{ki}` for `ε k = 1`.
    rw [← lowerOp_apply_of_eq_one hi, innerSL_weilRep_lowerOp, hi]
    simp only [Units.val_one, Int.cast_one, one_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Int.units_eq_one_or (ε k) with hk | hk
    · rw [raiseOp_apply_of_eq_one hk, complexLinearPart_apply_of_pos ε _ hk hi]
    · rw [complexLinearPart_apply_of_ne ε _ (by simp [hi, hk]), raiseOp_apply_of_eq_neg_one hk]
      rcases h_other k (by simp [hi, hk]) with h | h <;> simp [h]
  · -- For `ε i = -1`, `∂_i` is minus the raising operator `A_i`, and `C(u)_{ki} = conj (u_{ki})`
    -- for `ε k = -1`.
    have hraise : pderiv i P = -raiseOp ε i P := by
      simpa only [neg_neg] using (congrArg Neg.neg (raiseOp_apply_of_eq_neg_one hi P)).symm
    rw [hraise, map_neg, map_neg, map_neg, innerSL_weilRep_raiseOp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Int.units_eq_one_or (ε k) with hk | hk
    · rw [complexLinearPart_apply_of_ne ε _ (by simp [hi, hk]), lowerOp_apply_of_eq_one hk]
      rcases h_other k (by simp [hi, hk]) with h | h <;> simp [h]
    · simp only [lowerOp_apply_of_eq_neg_one hk, complexLinearPart_apply_of_neg ε _ hk hi,
        Complex.conj_conj, hk, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        mul_neg_one, neg_mul, neg_neg]

/-- Let $`u \in U(\varepsilon)` satisfy $`u_{ki} = 0` whenever $`d k \ne d j`, $`d i = d j`, and
$`\varepsilon i = \varepsilon j`, and let $`\partial_i Q = 0` for every $`i` with the label of
{lean}`j` and the sign opposite to that of {lean}`j`. Then a factor $`X_j` on the left of a matrix
coefficient of $`\omega_{\varepsilon}(u)` becomes a combination of derivatives on the right:
$`\langle v_{X_j Q}, \omega_{\varepsilon}(u) v_P\rangle = \sum_i \operatorname{conj}((C(u)^{-1})_{ij}) \langle v_Q, \omega_{\varepsilon}(u) v_{\partial_i P}\rangle`,
where $`C(u) = P_+ u P_+ + P_- \operatorname{conj}(u) P_-` is the complex-linear part. -/
theorem innerSL_X_mul_weilRep
    {j : ι}
    (hd : ∀ k i, d k ≠ d j → d i = d j → ε i = ε j → ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0)
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ}
    (hQ : ∀ i, d i = d j → ε i ≠ ε j → pderiv i Q = 0) :
    innerSL (polyVector ε (X j * Q)) (weilRep ε u (polyVector ε P)) =
      ∑ i, conj ((complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ i j) *
        innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) := by
  set C := complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ)
  let w (k : ι) : ℂ := innerSL (polyVector ε (X k * Q)) (weilRep ε u (polyVector ε P))
  let s : Set ι := {k | d k = d j ∧ ε k = ε j}
  have hC : ∀ k l, k ∉ s → l ∈ s → C k l = 0 := fun k l hk hl ↦ by
    by_cases h_sign : ε k = ε l
    · have h_label : d k ≠ d j := fun h ↦ hk ⟨h, h_sign.trans hl.2⟩
      simp [C, complexLinearPart_apply, hd k l h_label hl.1 hl.2]
    · exact complexLinearPart_apply_of_ne ε _ h_sign
  have h_row (i : ι) (hi : i ∈ s) :
      (Cᴴ *ᵥ w) i = innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) := by
    rw [innerSL_weilRep_pderiv u P fun k hk_sign hu ↦
      hQ k (by_contra fun hk_label ↦ hu (hd k i hk_label hi.1 hi.2)) (hk_sign.trans_eq hi.2)]
    simp only [mulVec_apply_eq_sum, conjTranspose_apply, RCLike.star_def, w, C]
  let : Invertible C := (isUnit_complexLinearPart ε u).invertible
  -- The entries of `Cᴴ⁻¹ = (C⁻¹)ᴴ` in row `j` are the `conj ((C⁻¹)_{ij})`.
  have h_inv (v : ι → ℂ) : (Cᴴ⁻¹ *ᵥ v) j = ∑ i, conj (C⁻¹ i j) * v i := by
    simp only [mulVec_apply_eq_sum, ← conjTranspose_nonsing_inv, conjTranspose_apply,
      RCLike.star_def]
  calc w j = (Cᴴ⁻¹ *ᵥ Cᴴ *ᵥ w) j := congrFun (Matrix.inv_mulVec_eq_vec (A := Cᴴ) rfl).symm j
    _ = ∑ i, conj (C⁻¹ i j) * (Cᴴ *ᵥ w) i := h_inv _
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i ∈ s
      · rw [h_row i hi]
      · rw [C.inv_apply_eq_zero_of_notMem_of_mem hC hi ⟨rfl, rfl⟩, map_zero, zero_mul, zero_mul]

/-- Let $`u \in U(\varepsilon)` satisfy $`u_{ik} = 0` whenever $`d k \ne d j`, $`d i = d j`, and
$`\varepsilon i = \varepsilon j`, and let $`\partial_i Q = 0` for every $`i` with the label of
{lean}`j` and the sign opposite to that of {lean}`j`. Then $`\omega_{\varepsilon}(u) v_{X_j Q}` is
orthogonal to the vacuum: $`\langle e, \omega_{\varepsilon}(u) v_{X_j Q}\rangle = 0`. -/
theorem innerSL_vacuum_weilRep_X_mul_eq_zero
    {j : ι}
    (hd : ∀ k i, d k ≠ d j → d i = d j → ε i = ε j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i k = 0)
    {Q : MvPolynomial ι ℂ} (hQ : ∀ i, d i = d j → ε i ≠ ε j → pderiv i Q = 0) :
    innerSL vacuum (weilRep ε u (polyVector ε (X j * Q))) = 0 := by
  have hd_inv (k i : ι) (hk : d k ≠ d j) (hi : d i = d j) (hε : ε i = ε j) :
      ((u⁻¹ : unitaryGroup ε) : GL ι ℂ) k i = 0 := by
    rw [val_inv_unitaryGroup, signMatrix_eq_diagonal]
    simp [diagonal_mul, mul_diagonal, hd k i hk hi hε]
  have hvac : innerSL (polyVector ε (X j * Q)) (weilRep ε u⁻¹ vacuum) = 0 := by
    simpa [polyVector_one] using innerSL_X_mul_weilRep u⁻¹ hd_inv 1 hQ
  rw [← innerSL_weilRep_inv, ← conj_innerSL, hvac, map_zero]

/-- Let $`u \in U(\varepsilon)` satisfy $`u_{ij} = 0` whenever $`d i \ne d j`, and let {lean}`P`
satisfy $`\partial_i \partial_j P = 0` whenever $`d i = d j` and $`\varepsilon i \ne \varepsilon j`.
Then the coefficient of $`\omega_{\varepsilon}(u) v_P` against the vacuum is
$`\langle e, \omega_{\varepsilon}(u) v_P\rangle = \det(u_{--})^{-1} \langle e, v_P\rangle`, where
$`u_{--}` is the block of {lean}`u` on the coordinates of sign $`-1`. -/
theorem innerSL_vacuum_weilRep_polyVector
    (hd : ∀ i j, d i ≠ d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    innerSL vacuum (weilRep ε u (polyVector ε P)) =
      (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ * innerSL vacuum (polyVector ε P) := by
  set c := (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹
  -- Both sides are linear in `P`; `S` is the submodule on which they agree.
  let S := LinearMap.eqLocus
    (((ReproducingModel.innerSL vacuum).comp (weilRep ε u)).toLinearMap ∘ₗ polyVector ε)
    (c • (ReproducingModel.innerSL vacuum).toLinearMap ∘ₗ polyVector ε)
  have hS (P : MvPolynomial ι ℂ) : P ∈ S ↔ innerSL vacuum (weilRep ε u (polyVector ε P)) =
      c * innerSL vacuum (polyVector ε P) := by
    simp only [S, LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, LinearMap.smul_apply,
      smul_eq_mul]
  refine (hS P).1 <| pderiv_pderiv_eq_zero_induction_on (r := fun i j ↦ d i = d j ∧ ε i ≠ ε j) P
    (fun i j h ↦ hP i j h.1 h.2) S ((hS 1).2 ?_) fun j R _ hR ↦ (hS _).2 ?_
  · -- For `P = 1` this is the overlap of the vacuum with its image.
    simp [c, polyVector_one, innerSL_vacuum, gaussian_apply]
  · -- Both sides vanish on `X_j R`.
    have h_left := innerSL_vacuum_weilRep_X_mul_eq_zero u
      (fun k i hk hi _ ↦ hd i k fun h ↦ hk (h.symm.trans hi))
      fun i h_label h_sign ↦ hR i ⟨h_label, h_sign⟩
    have h_right : innerSL vacuum (polyVector ε (X j * R)) = 0 := by
      rw [← conj_innerSL, ← polyVector_one, innerSL_polyVector_X_mul]
      simp
    rw [h_left, h_right, mul_zero]

/-- *Harmonic matrix coefficients.* Let $`u \in U(\varepsilon)` satisfy $`u_{ij} = 0` whenever
$`d i \ne d j`, and let {lean}`P` and {lean}`Q` satisfy
$`\partial_i \partial_j P = \partial_i \partial_j Q = 0` whenever $`d i = d j` and
$`\varepsilon i \ne \varepsilon j`. Then
$`\langle v_Q, \omega_{\varepsilon}(u) v_P\rangle = \det(u_{--})^{-1} \langle v_{Q'}, v_P\rangle`,
where $`u_{--}` is the block of {lean}`u` on the coordinates of sign $`-1` and $`Q'` is {lean}`Q`
after the substitution $`X_b \mapsto \sum_t (C(u)^{-1})_{tb} X_t`
({name}`TauCeti.polynomialAction`), with $`C(u) = P_+ u P_+ + P_- \operatorname{conj}(u) P_-` the
complex-linear part. -/
theorem innerSL_polyVector_weilRep_polyVector
    (hd : ∀ i j, d i ≠ d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (Q : MvPolynomial ι ℂ) (hQ : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j Q) = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    innerSL (polyVector ε Q) (weilRep ε u (polyVector ε P)) =
      (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ *
        innerSL (polyVector ε
          (polynomialAction (complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ Q))
          (polyVector ε P) := by
  -- Induction on `Q`, for all such `P` at once: both sides obey `innerSL_X_mul_weilRep`, and the
  -- first derivatives of `P` satisfy the hypothesis on `P` again.
  set c := (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹
  set A := (complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ))⁻¹
  -- For fixed `P`, both sides are conjugate-linear in `Q`; `S` is the submodule on which they
  -- agree for every such `P`.
  let coeff (w : FockSpace ε) : MvPolynomial ι ℂ →ₛₗ[starRingEnd ℂ] ℂ :=
    (ReproducingModel.innerSL.flip w).toLinearMap.comp (polyVector ε)
  let S := ⨅ (P : MvPolynomial ι ℂ) (_ : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0),
    LinearMap.eqLocus (coeff (weilRep ε u (polyVector ε P)))
      (c • (coeff (polyVector ε P)).comp (polynomialAction A).toLinearMap)
  have hS (Q : MvPolynomial ι ℂ) : Q ∈ S ↔ ∀ P : MvPolynomial ι ℂ,
      (∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) →
        innerSL (polyVector ε Q) (weilRep ε u (polyVector ε P)) =
          c * innerSL (polyVector ε (polynomialAction A Q)) (polyVector ε P) := by
    simp only [S, coeff, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply,
      LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul]
  refine (hS Q).1 (pderiv_pderiv_eq_zero_induction_on (r := fun i j ↦ d i = d j ∧ ε i ≠ ε j) Q
    (fun i j h ↦ hQ i j h.1 h.2) S ((hS 1).2 fun P hP ↦ ?_)
    fun j R h_ind hR ↦ (hS _).2 fun P hP ↦ ?_) P hP
  · rw [map_one (polynomialAction A), polyVector_one, innerSL_vacuum_weilRep_polyVector u hd P hP]
  have h_subst : polynomialAction A (X j * R) = ∑ i, A i j • (X i * polynomialAction A R) := by
    simp [Finset.sum_mul, smul_eq_C_mul, mul_assoc]
  calc innerSL (polyVector ε (X j * R)) (weilRep ε u (polyVector ε P))
      = ∑ i, conj (A i j) * innerSL (polyVector ε R) (weilRep ε u (polyVector ε (pderiv i P))) :=
        innerSL_X_mul_weilRep u (fun k i hk hi _ ↦ hd k i fun h ↦ hk (h.trans hi)) P
          fun i h_label h_sign ↦ hR i ⟨h_label, h_sign⟩
    _ = ∑ i, conj (A i j) *
          (c * innerSL (polyVector ε (polynomialAction A R)) (polyVector ε (pderiv i P))) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [(hS R).1 h_ind (pderiv i P) fun k l h_label h_sign ↦
            pderiv_pderiv_pderiv_eq_zero (hP k l h_label h_sign) i]
    _ = c * innerSL (polyVector ε (polynomialAction A (X j * R))) (polyVector ε P) := by
      simp [h_subst, innerSL_polyVector_X_mul, Finset.mul_sum, mul_left_comm]

/-- *Positivity of harmonic matrix coefficients.* Let $`u \in U(\varepsilon)` be positive definite
with $`u_{ij} = 0` whenever $`d i \ne d j`, and let $`P \ne 0` satisfy
$`\partial_i \partial_j P = 0` whenever $`d i = d j` and $`\varepsilon i \ne \varepsilon j`. Then
$`\langle v_P, \omega_{\varepsilon}(u) v_P\rangle` is a positive real number. -/
theorem innerSL_polyVector_weilRep_polyVector_pos
    (hu : ((u : GL ι ℂ) : Matrix ι ι ℂ).PosDef)
    (hd : ∀ i j, d i ≠ d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    {P : MvPolynomial ι ℂ} (hP_ne : P ≠ 0)
    (hP : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    0 < innerSL (polyVector ε P) (weilRep ε u (polyVector ε P)) := by
  set U := ((u : GL ι ℂ) : Matrix ι ι ℂ)
  -- `C(u)` is positive definite, so `C(u)⁻¹ = Bᴴ B` for an invertible `B`, and the coefficient is
  -- `det(u₋₋)⁻¹ ⟨v_{B · P}, v_{B · P}⟩`.
  obtain ⟨B, hB_unit, hB⟩ :
      ∃ B : Matrix ι ι ℂ, IsUnit B ∧ (complexLinearPart ε U)⁻¹ = star B * B := by
    open scoped Matrix.Norms.L2Operator in
    exact CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1
      (posDef_complexLinearPart ε hu).inv.isStrictlyPositive
  have h_inj : Function.Injective (polynomialAction B) := by
    rw [polynomialAction_eq_linearSubst_transpose]
    refine linearSubst_injective ?_
    rw [det_transpose]
    exact ((isUnit_iff_isUnit_det B).1 hB_unit).ne_zero
  have hBP : polyVector ε (polynomialAction B P) ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ polyVector_injective, map_eq_zero_iff _ h_inj]
  rw [innerSL_polyVector_weilRep_polyVector u hd P hP P hP, hB, star_eq_conjTranspose,
    polynomialAction_mul_apply, ← innerSL_polyVector_polynomialAction]
  exact mul_pos (inv_pos.2 (posDef_negBlock ε hu).det_pos) (innerSL_self_pos hBP)

end TauCeti.Fock
