/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.NegBlock
public import TauCeti.LinearAlgebra.Matrix.PosSemidef.InvAdd
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# The phase of the multiplier of a hyperbolic Levi element

Let $`H_p` be the hyperbolic space with the adelic frame $`x_H` of
{name}`TauCeti.FramedHermitianSpace.hyperbolic`, of signs $`+1` on the first and $`-1` on the second
copy of $`p`, and let $`m_H(a, 1)` be the adelic Levi element of
$`a = (a_{\infty}, a_f) \in \operatorname{GL}_p(E_{\infty}) \times \operatorname{GL}_p(\mathbb{A}_f)`
for the hyperbolic splitting of $`H_p` over an empty core, so that
$`m_H(a, 1) = x_H^{-1} \operatorname{diag}((a^{-1})^*, a) x_H`. For Weil data with splitting
character $`\upsilon`, and $`c`, $`\varepsilon` integral, the product
$`\Delta(m_H(a, 1)) \upsilon(\det a)` of the Weil multiplier and the splitting character at the
idele $`\det a = (\det a_{\infty}, \det a_f)` is a nonnegative real number.

The factor of this product at each infinite place and its finite factor are each nonnegative reals.
A scalar $`c` with $`|c|^2 = |d|` at an idele class $`d`, whose phase against some $`m` with
$`m \upsilon(d) \ge 0` is positive, is $`\chi_{\mathbb{A}}(d)^{-1}`, where
$`\chi_{\mathbb{A}} = \upsilon |\cdot|^{-1/2}` is the adelic character of the Weil data.

## Main results

* {forward}`TauCeti.IsotropicSplitting.conj_det_negBlock_adelicLevi_hyperbolic_mul_nonneg`: the
  factor of $`\Delta(m_H(a, 1)) \upsilon(\det a)` at an infinite place is a nonnegative real number.
* {forward}`TauCeti.IsotropicSplitting.finMultiplier_adelicLevi_hyperbolic_mul_nonneg`: so is the
  finite factor $`\Delta_f(m_H(a, 1)) \upsilon_f(\det a_f)`.
* {forward}`TauCeti.IsotropicSplitting.weilMultiplier_adelicLevi_hyperbolic_mul_upsilon_nonneg`:
  $`0 \le \Delta(m_H(a, 1)) \upsilon(\det a)`.

The nonnegativity of $`\operatorname{conj}(\det((A^{-1})^* + A)) \det(A)` and of its hyperbolic
block form ({name}`Matrix.conj_det_conjTranspose_inv_add_mul_det_nonneg`,
{name}`Matrix.conj_det_toBlocks₂₂_hyperbolic_mul_det_nonneg`), the block of sign $`-1`
({name}`TauCeti.Fock.det_negBlock_sumElim`) and the identification of $`\chi_{\mathbb{A}}(d)^{-1}`
by modulus and phase
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.AdelicChar")}`TauCeti.WeilData.eq_inv_adelicChar_of_norm_sq_of_phase`)
are in {module}`TauCeti.LinearAlgebra.Matrix.PosSemidef.InvAdd`,
{module}`TauCeti.Analysis.HeisenbergModel.Fock.NegBlock` and
{module -checked}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.AdelicChar`.

## References

Ported from the source's lemma on the nonnegativity of the hyperbolic Levi multiplier, the source's
lemma on the nonnegativity of the real multiplier times the determinant over its norm and
[New.Space.Splitting.eq\_inv\_chiAdelic\_of\_norm\_sq\_of\_phase][ThetaInvariance-316] in
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where the element is any $`g_1` with the matrix
$`x_H^{-1} \operatorname{diag}((a^{-1})^*, a) x_H`; here it is the Levi element $`m_H(a, 1)`.

[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[ThetaInvariance-316]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean#L316
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix NumberField IsDedekindDomain ComplexOrder
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {p : Type*} [Fintype p]
  [DecidableEq p] {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) {m₀ : Type*}
  [Fintype m₀] [DecidableEq m₀] [IsEmpty m₀] {t₀ : m₀ → ℤˣ} (U₀ : FramedHermitianSpace E t₀)

/-- *The factor at an infinite place.* Let $`m_H(a, 1)` be the adelic Levi element of
$`a = (a_{\infty}, a_f)` for the hyperbolic splitting of $`H_p` over an empty core {lean}`U₀`, and
{lean}`w` an infinite place. Its Fock multiplier at {lean}`w` read through $`\Phi_w`,
$`\operatorname{conj}(\det m_H(a, 1)_{--})`, times the phase
$`\Phi_w(\det a_{\infty}) / |\det a_{\infty}|_w` of $`\det a_{\infty}` at {lean}`w` is a nonnegative
real number. -/
theorem conj_det_negBlock_adelicLevi_hyperbolic_mul_nonneg (Φ : CMType E) (w : InfinitePlace E)
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    0 ≤ conj (Fock.negBlock (Sum.elim (1 : p → ℤˣ) (-1))
      ((Φ.unitaryAt w _ (adelicUnitaryGroup.infinitePart E _
        (((IsotropicSplitting.hyperbolic p U₀.gram).copy
          (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1))) : GL (p ⊕ p) ℂ) :
            Matrix (p ⊕ p) (p ⊕ p) ℂ)).det *
      (Φ.completionEmbedding w (w.ideleInfiniteCoord
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1))) /
        ‖(w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det a.1)) : w.Completion)‖) := by
  set mH := ((IsotropicSplitting.hyperbolic p U₀.gram).copy
    (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)
  set f := Φ.infiniteAdeleToComplex w with hf
  set X := (FramedHermitianSpace.hyperbolic p hc hε).frame.1
  -- `m_H = x_H⁻¹ diag((a⁻¹)*, a) x_H`.
  have hm : (mH.val.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      (↑X⁻¹ : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) *
        fromBlocks (↑a.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ 0 0
          (a.1 : Matrix p p (InfiniteAdeleRing E)) * X := by
    rw [Matrix.mul_assoc, ← frame_fst_hyperbolic_mul_adelicLevi_fst hc hε U₀ a, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  -- Read through `Φ_w`, `x_H` is `r (1 −1; 1 1)` with `r² = 1/2`, and `a` is `A`.
  set A : GL p ℂ := GeneralLinearGroup.map f a.1 with hA
  have hr : 0 ≤ f (invSqrtTwo E) * f (invSqrtTwo E) := by
    have h2 : 2 * f (invSqrtTwo E) * f (invSqrtTwo E) = 1 := by
      rw [← map_ofNat f 2, ← map_mul, ← map_mul, mul_assoc, two_mul_invSqrtTwo_mul_self, map_one]
    rw [show f (invSqrtTwo E) * f (invSqrtTwo E) = ((2⁻¹ : ℝ) : ℂ) by
      push_cast; linear_combination h2 / 2]
    exact Complex.zero_le_real.2 (by norm_num)
  have hstar : Function.Semiconj f star star := Φ.infiniteAdeleToComplex_star w
  have hM : ((Φ.unitaryAt w _ (adelicUnitaryGroup.infinitePart E _ mH) : GL (p ⊕ p) ℂ) :
      Matrix (p ⊕ p) (p ⊕ p) ℂ) = (f (invSqrtTwo E) • fromBlocks 1 1 (-1) 1) *
        fromBlocks (↑A⁻¹ : Matrix p p ℂ)ᴴ 0 0 (A : Matrix p p ℂ) *
          (f (invSqrtTwo E) • fromBlocks 1 (-1) 1 1) := by
    rw [CMType.coe_unitaryAt, adelicUnitaryGroup.coe_infinitePart, hm, Matrix.map_mul,
      Matrix.map_mul, FramedHermitianSpace.val_inv_frame_fst_hyperbolic,
      FramedHermitianSpace.val_frame_fst_hyperbolic]
    -- Push `f` through the block matrices.
    rw [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_smul' _ _ _ (map_mul f)]
    simp only [← hf, fromBlocks_map, Matrix.map_neg _ (map_neg f),
      Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f),
      conjTranspose_map f hstar, hA, ← map_inv, GeneralLinearGroup.val_map_apply]
  -- The phase of `det a` at `w` is that of `det A`.
  have hd : Φ.completionEmbedding w (w.ideleInfiniteCoord
      (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1))) =
        (A : Matrix p p ℂ).det := by
    simp only [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele,
      ← CMType.infiniteAdeleToComplex_apply, GeneralLinearGroup.val_det_apply, RingHom.map_det,
      RingHom.mapMatrix_apply, hA, GeneralLinearGroup.val_map_apply, ← hf]
  rw [← Φ.norm_completionEmbedding, hd, Fock.det_negBlock_sumElim, hM, div_eq_mul_inv,
    ← mul_assoc]
  refine mul_nonneg (Matrix.conj_det_toBlocks₂₂_hyperbolic_mul_det_nonneg hr A) ?_
  rw [← Complex.ofReal_inv]
  exact Complex.zero_le_real.2 (inv_nonneg.2 (norm_nonneg _))

variable {Φ : CMType E} (W : WeilData Φ) (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)

include hcO hεO in
/-- *The finite factor.* Let $`m_H(a, 1)` be the adelic Levi element of $`a = (a_{\infty}, a_f)` for
the hyperbolic splitting over an empty core {lean}`U₀` of the hyperbolic space $`H_p` built from
{lean}`c`, {lean}`ε`. If {lean}`c` and {lean}`ε` are integral, the finite multiplier
$`\Delta_f(m_H(a, 1))` times $`\upsilon_f(\det a_f)` is a nonnegative real number. -/
theorem finMultiplier_adelicLevi_hyperbolic_mul_nonneg
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    0 ≤ W.finMultiplier ((((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)).val.2) *
      (W.υ.finitePart (GeneralLinearGroup.det a.2) : ℂ) := by
  set mH := ((IsotropicSplitting.hyperbolic p U₀.gram).copy
    (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)
  set Y := (FramedHermitianSpace.hyperbolic p hc hε).frame.2
  -- `m_H = y_H⁻¹ diag((a⁻¹)*, a) y_H` with `y_H ∈ GL(Ô)`.
  have hm : mH.val.2 = Y⁻¹ * fromBlocksGL (star a.2⁻¹, a.2) * Y := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, coe_fromBlocksGL, Units.coe_star, star_eq_conjTranspose,
      Matrix.mul_assoc, ← frame_snd_hyperbolic_mul_adelicLevi_snd hc hε U₀ a, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  obtain ⟨k, hk⟩ : Y ∈ (FiniteAdeleRing.integralGL E (p ⊕ p)).range :=
    FiniteAdeleRing.mem_range_integralGL_iff.2
      ⟨(FramedHermitianSpace.isOrthoIntegral_frame_hyperbolic p hc hε hcO hεO).mem_integralAdeles,
        (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO
          hεO).mem_integralAdeles⟩
  -- So `Δ_f(m_H) = Δ_f((a⁻¹)*) Δ_f(a) = conj (χ(det a) Δ_f(a)) Δ_f(a)`, with `χ = υ [·]^{1/2}`.
  rw [hm, ← hk, ← map_inv, W.finMultiplier_integralGL_mul_mul_integralGL,
    W.finMultiplier_fromBlocksGL, W.finMultiplier_star, W.finMultiplier_inv,
    W.finitePart_adelicChar_apply]
  set u := (W.υ.finitePart (GeneralLinearGroup.det a.2) : ℂ)
  set z := W.finMultiplier a.2
  set r : ℝ := (FiniteAdeleRing.genIndex E (GeneralLinearGroup.det a.2 : 𝔸ᶠ[E]) : ℝ) ^ (2⁻¹ : ℝ)
  have h : conj (u * r * z) * z * u = ((‖u‖ ^ 2 * r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul']
    ring
  rw [h]
  exact Complex.zero_le_real.2 (mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (by exact_mod_cast FiniteAdeleRing.genIndex_nonneg _) _)) (by positivity))

include hcO hεO in
/-- *The phase of the multiplier of a hyperbolic Levi element.* Let $`m_H(a, 1)` be the adelic Levi
element of
$`a = (a_{\infty}, a_f) \in \operatorname{GL}_p(E_{\infty}) \times \operatorname{GL}_p(\mathbb{A}_f)`
for the hyperbolic splitting over an empty core {lean}`U₀` of the hyperbolic space $`H_p` built from
{lean}`c`, {lean}`ε`. If {lean}`c` and {lean}`ε` are integral, the Weil multiplier
$`\Delta(m_H(a, 1))` times the splitting character $`\upsilon` at the idele
$`(\det a_{\infty}, \det a_f)` is a nonnegative real number. -/
theorem weilMultiplier_adelicLevi_hyperbolic_mul_upsilon_nonneg
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    0 ≤ W.weilMultiplier (((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)) *
      (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.2)) : ℂ) := by
  -- `υ(det a)` is the phase of `det a_∞` times `υ_f(det a_f)`.
  rw [WeilData.weilMultiplier_def, W.upsilon_ofInfiniteIdele_mul_ofFiniteIdele, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib, adelicUnitaryGroup.coe_finitePart]
  exact mul_nonneg (Finset.prod_nonneg fun w _ ↦
    conj_det_negBlock_adelicLevi_hyperbolic_mul_nonneg hc hε U₀ Φ w a)
    (finMultiplier_adelicLevi_hyperbolic_mul_nonneg hc hε U₀ W hcO hεO a)

end TauCeti.IsotropicSplitting
