/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelPeriodMatrix
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Hermitian
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import TauCeti.Geometry.Symplectic.Transport
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Matrix.OfReal
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal polarization of the fibres of the Siegel family

For $`\Omega` in the Siegel upper half space $`H_g`, the fibre of the Siegel family over $`\Omega`
is the complex torus $`\mathbb{C}^g / (\mathbb{Z}^g + \Omega \mathbb{Z}^g)`, whose lattice is the
image of the period map $`\Pi_{\Omega} : \mathbb{Z}^g \times \mathbb{Z}^g \to \mathbb{C}^g`,
$`(a, b) \mapsto \Omega a + b` ({name}`TauCeti.siegelPeriodMatrix`). This file equips the fixed
lattice $`\mathbb{Z}^{2g}` ({forward_lean}`TauCeti.Hodge.StandardWeightOne.Lattice (Fin g)`) with
the complex structure of that fibre and shows that the standard unimodular alternating form is a
principal Riemann form for it, for every $`\Omega \in H_g`.

Since $`\operatorname{Im} \Omega` is invertible, the real extension of $`\Pi_{\Omega}`
({name}`TauCeti.siegelRealPeriodMap`) is a real-linear isomorphism
$`\mathbb{R} \otimes \mathbb{Z}^{2g} \cong \mathbb{C}^g`
({forward}`TauCeti.SiegelUpperHalfSpace.periodEquiv`); transporting multiplication by $`i` along it
gives the complex structure $`J_{\Omega}`
({forward}`TauCeti.SiegelUpperHalfSpace.almostComplexStructure`). The Riemann form is
$`E(x, y) = \sum_i (x_{a,i} y_{b,i} - x_{b,i} y_{a,i})`, so that $`E(\Omega e_i, e_j) = \delta_{ij}`
and $`E` vanishes on $`\mathbb{Z}^g` and on $`\Omega \mathbb{Z}^g`. It is the negative $`-Q` of the
standard symplectic form {forward_lean}`Q = TauCeti.Hodge.StandardWeightOne.riemannForm`, whose sign
is adapted to the lattice $`\mathbb{Z}^g + i \mathbb{Z}^g` with the opposite order of coordinates.
The Hermitian form of $`E` for $`J_{\Omega}` is
$`H(z, w) = z^T (\operatorname{Im} \Omega)^{-1} \overline{w}` on $`\mathbb{C}^g`; its positivity is
that of $`(\operatorname{Im} \Omega)^{-1}`.

The integral symplectic group acts compatibly: for $`M \in \operatorname{Sp}_{2g}(\mathbb{Z})` the
lattice automorphism $`\rho(M) = M^{-T}` ({name}`TauCeti.siegelLatticeMap`) preserves $`E`, and its
real extension carries $`J_{\Omega}` to $`J_{M \cdot \Omega}`, because the period map intertwines it
with the complex-linear fibre map $`R_M(\Omega) = (C \Omega + D)^{-T}`. Hence
{name (scope := "TauCeti.Geometry.Hodge.WeightOne.Lattice.Morphism")}`TauCeti.AlmostComplexStructure.latticeHodgeHom`
makes $`\rho(M)` a morphism of weight-one Hodge structures from the fibre over $`\Omega` to the
fibre over $`M \cdot \Omega` that preserves the polarization.

## Main declarations

* {forward}`TauCeti.SiegelUpperHalfSpace.periodEquiv`: the real period isomorphism of the fibre over
  $`\Omega \in H_g`.
* {forward}`TauCeti.SiegelUpperHalfSpace.almostComplexStructure`: the complex structure
  $`J_{\Omega}` on $`\mathbb{R} \otimes \mathbb{Z}^{2g}`.

## Main results

* {forward}`TauCeti.SiegelUpperHalfSpace.isRiemannForm`: $`-Q` is a Riemann form for $`J_{\Omega}`;
  it is principal by {name}`TauCeti.Hodge.StandardWeightOne.isPerfPair_neg_riemannForm`.
* {forward}`TauCeti.SiegelUpperHalfSpace.hermitian_eq`: its Hermitian form is
  $`z^T (\operatorname{Im} \Omega)^{-1} \overline{w}`.
* {forward}`TauCeti.SiegelUpperHalfSpace.almostComplexStructure_basePoint`: at $`\Omega = i\cdot1`
  the complex structure is the negative of the standard one.
* {forward}`TauCeti.SiegelUpperHalfSpace.periodEquiv_smul_baseChange_siegelLatticeMap`: the period
  equivariance $`\Pi_{M \cdot \Omega} \circ \rho(M) = R_M(\Omega) \circ \Pi_{\Omega}` on the
  realification.
* {forward}`TauCeti.SiegelUpperHalfSpace.isComplexLinearMap_baseChange_siegelLatticeMap`: $`\rho(M)`
  carries $`J_{\Omega}` to $`J_{M \cdot \Omega}`; it preserves $`Q`, hence $`-Q`, by
  {name}`TauCeti.Hodge.StandardWeightOne.riemannForm_mulVec_mulVec`, since $`\rho(M)` is symplectic
  ({name}`TauCeti.siegelLatticeMap_mem_symplecticGroup`).

## References

* Faltings–Chai, _Degeneration of Abelian Varieties_, I.6, pp. 29–30, for the Siegel family and
  its standard principal polarization.
* C. Birkenhake, H. Lange, _Complex Abelian Varieties_, §8.1, for the Hermitian form
  $`z^T (\operatorname{Im} \Omega)^{-1} \overline{w}` of the principal polarization of
  $`\mathbb{C}^g / (\mathbb{Z}^g + \Omega \mathbb{Z}^g)`.
-/

public section

open Matrix Complex
open scoped TensorProduct ComplexOrder

namespace TauCeti

variable {g : ℕ}

namespace SiegelUpperHalfSpace

open Hodge Hodge.StandardWeightOne

/-! ### The complex structure of a fibre -/

/-- The *real period isomorphism* of the fibre over $`\Omega \in H_g`: the realification
$`\mathbb{R} \otimes \mathbb{Z}^{2g}` of the lattice is identified with $`\mathbb{C}^g` by
$`(a, b) \mapsto \Omega a + b`. -/
noncomputable def periodEquiv (Ω : SiegelUpperHalfSpace g) :
    Realification (StandardWeightOne.Lattice (Fin g)) ≃ₗ[ℝ] (Fin g → ℂ) :=
  (realCoord (Fin g)).trans <| LinearEquiv.ofBijective (siegelRealPeriodMap ↑Ω) <|
    bijective_siegelRealPeriodMap (det_im_ne_zero Ω.property)

/-- The real period isomorphism is the real period map in real coordinates. -/
theorem periodEquiv_apply (Ω : SiegelUpperHalfSpace g)
    (x : Realification (StandardWeightOne.Lattice (Fin g))) :
    periodEquiv Ω x = siegelRealPeriodMap ↑Ω (realCoord (Fin g) x) :=
  (rfl)

/-- The real period isomorphism sends a lattice vector {lean}`v` to its period $`\Pi_{\Omega} v`, so
the image of the lattice is $`\mathbb{Z}^g + \Omega \mathbb{Z}^g`. -/
@[simp]
theorem periodEquiv_one_tmul (Ω : SiegelUpperHalfSpace g) (v : StandardWeightOne.Lattice (Fin g)) :
    periodEquiv Ω (1 ⊗ₜ v) = siegelPeriodMatrix ↑Ω *ᵥ fun i ↦ (v i : ℂ) := by
  simp [periodEquiv_apply, siegelRealPeriodMap_apply]

/-- The *complex structure of the fibre over {lean}`Ω`* on the realification
$`\mathbb{R} \otimes \mathbb{Z}^{2g}`: multiplication by $`i` on $`\mathbb{C}^g`, transported along
the real period isomorphism. -/
noncomputable def almostComplexStructure (Ω : SiegelUpperHalfSpace g) :
    AlmostComplexStructure (Realification (StandardWeightOne.Lattice (Fin g))) :=
  (AlmostComplexStructure.ofComplexModule (Fin g → ℂ)).transport (periodEquiv Ω).symm

/-- Under the real period isomorphism, the complex structure of the fibre is multiplication
by $`i`. -/
@[simp]
theorem periodEquiv_almostComplexStructure (Ω : SiegelUpperHalfSpace g)
    (x : Realification (StandardWeightOne.Lattice (Fin g))) :
    periodEquiv Ω (almostComplexStructure Ω x) = I • periodEquiv Ω x := by
  simp [almostComplexStructure, AlmostComplexStructure.ofComplexModule_apply]

/-! ### The Riemann form and its Hermitian form -/

/-- The *imaginary part of $`z^T (\operatorname{Im} \Omega)^{-1} \overline{w}` on periods* is the
standard alternating form $`\sum_i (a_i b'_i - b_i a'_i)` of $`(a, b)` and $`(a', b')`. -/
private theorem im_dotProduct_siegelRealPeriodMap {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) (v w : Fin g ⊕ Fin g → ℝ) :
    (siegelRealPeriodMap Ω v ⬝ᵥ ((Ω.map Complex.im)⁻¹.map ((↑) : ℝ → ℂ) *ᵥ
        star (siegelRealPeriodMap Ω w))).im =
      ∑ i, (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i)) := by
  have hre (u : Fin g ⊕ Fin g → ℝ) : (fun i ↦ (siegelRealPeriodMap Ω u i).re) =
      Ω.map Complex.re *ᵥ (u ∘ Sum.inl) + u ∘ Sum.inr :=
    funext fun i ↦ re_siegelRealPeriodMap_apply Ω u i
  have him (u : Fin g ⊕ Fin g → ℝ) :
      (fun i ↦ (siegelRealPeriodMap Ω u i).im) = Ω.map Complex.im *ᵥ (u ∘ Sum.inl) :=
    funext fun i ↦ im_siegelRealPeriodMap_apply Ω u i
  have hX : (Ω.map Complex.re)ᵀ = Ω.map Complex.re := by rw [← transpose_map, transpose_eq hΩ]
  have hY : (Ω.map Complex.im)ᵀ = Ω.map Complex.im := by rw [← transpose_map, transpose_eq hΩ]
  have hYu : IsUnit (Ω.map Complex.im).det := (det_im_ne_zero hΩ).isUnit
  rw [im_dotProduct_map_ofReal_mulVec_star, hre, him, hre, him]
  generalize Ω.map Complex.re = X at *
  generalize Ω.map Complex.im = Y at *
  -- `Y` is symmetric and invertible, so `(Y a)ᵀ Y⁻¹ c = aᵀ c` and `cᵀ Y⁻¹ (Y a) = cᵀ a`, and `X`
  -- is symmetric, so `(X a)ᵀ c = aᵀ (X c)`.
  have hsymm {Z : Matrix (Fin g) (Fin g) ℝ} (hZ : Zᵀ = Z) (a c : Fin g → ℝ) :
      (Z *ᵥ a) ⬝ᵥ c = a ⬝ᵥ (Z *ᵥ c) := by
    rw [← vecMul_transpose, hZ, dotProduct_mulVec]
  rw [hsymm hY, mulVec_mulVec, mul_nonsing_inv _ hYu, one_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ hYu, one_mulVec, add_dotProduct, hsymm hX, dotProduct_add]
  simp only [dotProduct, Function.comp_apply, Finset.sum_sub_distrib]
  ring

/-- The real extension of the Riemann form $`-Q` of the Siegel fibre over {lean}`Ω` is the imaginary
part of $`z^T (\operatorname{Im} \Omega)^{-1} \overline{w}` on periods. -/
private theorem baseChange_neg_riemannForm_apply (Ω : SiegelUpperHalfSpace g)
    (x y : Realification (StandardWeightOne.Lattice (Fin g))) :
    (-riemannForm (Fin g)).baseChange ℝ x y =
      (periodEquiv Ω x ⬝ᵥ ((Ω.val.map Complex.im)⁻¹.map ((↑) : ℝ → ℂ) *ᵥ
        star (periodEquiv Ω y))).im := by
  rw [periodEquiv_apply, periodEquiv_apply, im_dotProduct_siegelRealPeriodMap Ω.property,
    LinearMap.BilinForm.baseChange_neg, LinearMap.neg_apply, LinearMap.neg_apply,
    baseChange_riemannForm_apply]
  simp only [toBilin'_apply', J, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec, zero_add,
    add_zero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib]
  ring

/-- *The standard principal polarization of the Siegel fibres.* For every {lean}`Ω` in the Siegel
upper half space, the standard alternating form $`-Q`, with $`-Q(\Omega e_i, e_j) = \delta_{ij}` on
periods, is a Riemann form for the complex structure of the fibre over {lean}`Ω`. It is principal by
{name}`TauCeti.Hodge.StandardWeightOne.isPerfPair_neg_riemannForm`. -/
theorem isRiemannForm (Ω : SiegelUpperHalfSpace g) :
    (almostComplexStructure Ω).IsRiemannForm (-riemannForm (Fin g)) where
  isAlt := (isRiemannForm_riemannForm (Fin g)).isAlt.neg
  invariant x y := by
    rw [baseChange_neg_riemannForm_apply Ω, baseChange_neg_riemannForm_apply Ω,
      periodEquiv_almostComplexStructure, periodEquiv_almostComplexStructure, star_smul,
      mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_I, mul_neg, I_mul_I, neg_neg, one_mul]
  positive x hx := by
    -- `-Q_ℝ (J x, x)` is the real part of `zᵀ (Im Ω)⁻¹ (conj z)` for the period `z ≠ 0` of `x`,
    -- which is positive because `(Im Ω)⁻¹` is positive definite.
    rw [baseChange_neg_riemannForm_apply Ω, periodEquiv_almostComplexStructure, smul_dotProduct,
      smul_eq_mul, Complex.I_mul_im]
    have hz : star (periodEquiv Ω x) ≠ 0 :=
      star_ne_zero.mpr ((periodEquiv Ω).map_ne_zero_iff.mpr hx)
    have h := (posDef_im Ω.property).inv.map_ofReal.dotProduct_mulVec_pos hz
    rw [star_star] at h
    exact (Complex.pos_iff.mp h).1

/-- *The Hermitian form of the Siegel polarization* is
$`H(z, w) = z^T (\operatorname{Im} \Omega)^{-1} \overline{w}` on periods. -/
theorem hermitian_eq (Ω : SiegelUpperHalfSpace g)
    (x y : Realification (StandardWeightOne.Lattice (Fin g))) :
    AlmostComplexStructure.RiemannForm.hermitian (almostComplexStructure Ω) (-riemannForm (Fin g))
        x y =
      periodEquiv Ω x ⬝ᵥ ((Ω.val.map Complex.im)⁻¹.map ((↑) : ℝ → ℂ) *ᵥ
        star (periodEquiv Ω y)) := by
  rw [AlmostComplexStructure.RiemannForm.hermitian_apply, baseChange_neg_riemannForm_apply Ω,
    baseChange_neg_riemannForm_apply Ω, periodEquiv_almostComplexStructure, smul_dotProduct,
    smul_eq_mul, Complex.I_mul_im, mul_comm I, Complex.re_add_im]

/-- At the base point $`\Omega = i\cdot1` the complex structure of the fibre is the negative of the
standard complex structure {name}`TauCeti.Hodge.StandardWeightOne.almostComplexStructure`, whose
lattice is $`\mathbb{Z}^g + i \mathbb{Z}^g` with the opposite order of coordinates. -/
theorem almostComplexStructure_basePoint :
    almostComplexStructure (basePoint : SiegelUpperHalfSpace g) =
      -StandardWeightOne.almostComplexStructure (Fin g) := by
  refine AlmostComplexStructure.ext fun x ↦ (periodEquiv basePoint).injective ?_
  rw [periodEquiv_almostComplexStructure, AlmostComplexStructure.neg_apply, map_neg,
    periodEquiv_apply, periodEquiv_apply, realCoord_almostComplexStructure,
    siegelRealPeriodMap_apply_eq, siegelRealPeriodMap_apply_eq, coe_basePoint]
  ext i
  simp [J, fromBlocks_mulVec, smul_mulVec, neg_mulVec]
  linear_combination (↑(realCoord (Fin g) x (Sum.inl i)) : ℂ) * I_mul_I

/-! ### The symplectic action on the fibres -/

/-- *Period equivariance on the realification*: for $`M \in \operatorname{Sp}_{2g}(\mathbb{Z})`, the
real extension of the lattice map $`\rho(M) = M^{-T}` followed by the period isomorphism of
$`M \cdot \Omega` is the period isomorphism of {lean}`Ω` followed by the complex-linear fibre map
$`R_M(\Omega) = (C \Omega + D)^{-T}`. -/
theorem periodEquiv_smul_baseChange_siegelLatticeMap (M : symplecticGroup (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) (x : Realification (StandardWeightOne.Lattice (Fin g))) :
    periodEquiv (M • Ω) ((siegelLatticeMap M.val).mulVecLin.baseChange ℝ x) =
      siegelFiberMap M.val Ω *ᵥ periodEquiv Ω x := by
  have h := TensorProduct.isBaseChange ℤ (StandardWeightOne.Lattice (Fin g)) ℝ
  refine LinearMap.congr_fun (h.algHom_ext
    ((periodEquiv (M • Ω)).toLinearMap ∘ₗ (siegelLatticeMap M.val).mulVecLin.baseChange ℝ)
    (((siegelFiberMap M.val Ω).mulVecLin.restrictScalars ℝ) ∘ₗ (periodEquiv Ω).toLinearMap)
    fun v ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply,
    LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, mulVecLin_apply,
    periodEquiv_one_tmul, val_smul]
  exact (siegelFiberMap_mulVec_siegelPeriodMatrix_mulVec M.property Ω.property v).symm

/-- *The integral symplectic group acts by complex-linear maps on the fibres*: for
$`M \in \operatorname{Sp}_{2g}(\mathbb{Z})`, the real extension of the lattice map
$`\rho(M) = M^{-T}` carries the complex structure of the fibre over {lean}`Ω` to that of the fibre
over $`M \cdot \Omega`. With {name}`TauCeti.Hodge.StandardWeightOne.riemannForm_mulVec_mulVec` and
{name}`TauCeti.siegelLatticeMap_mem_symplecticGroup`, which show that $`\rho(M)` preserves the
Riemann form,
{name (scope := "TauCeti.Geometry.Hodge.WeightOne.Lattice.Morphism")}`TauCeti.AlmostComplexStructure.latticeHodgeHom`
makes it a morphism of the weight-one Hodge structures of the two fibres that preserves their
polarizations. -/
theorem isComplexLinearMap_baseChange_siegelLatticeMap (M : symplecticGroup (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) :
    IsComplexLinearMap (almostComplexStructure Ω) (almostComplexStructure (M • Ω))
      ((siegelLatticeMap M.val).mulVecLin.baseChange ℝ) := by
  refine (isComplexLinearMap_iff_apply _ _ _).mpr fun x ↦ (periodEquiv (M • Ω)).injective ?_
  rw [periodEquiv_almostComplexStructure, periodEquiv_smul_baseChange_siegelLatticeMap,
    periodEquiv_smul_baseChange_siegelLatticeMap, periodEquiv_almostComplexStructure, mulVec_smul]

end SiegelUpperHalfSpace

end TauCeti
