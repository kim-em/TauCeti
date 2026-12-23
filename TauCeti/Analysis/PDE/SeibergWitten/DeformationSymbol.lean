/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Geometry.Symplectic.Orientation
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal symbol of the anti-self-dual deformation operator

On an oriented Riemannian four-manifold the gauge-fixed linearization of the anti-self-dual
equations is the first-order operator
$`\delta_0 = (-d^*, \sqrt{2} d^+) : \Omega^1 \to \Omega^0 \oplus \Omega^+`. Its principal symbol at
a covector $`\xi` is the linear map
$`\sigma_{\xi}(a) = (\langle \xi, a \rangle, \sqrt{2} (\xi \land a)^+)`,
$`(\xi \land a)^+ = (\xi \land a + \star(\xi \land a)) / 2`, from covectors to
$`\mathbb{R} \oplus \Lambda^+` ({forward}`TauCeti.SeibergWitten.deformationSymbol`, and restricted
to the self-dual submodule $`\Lambda^+`,
{forward}`TauCeti.SeibergWitten.deformationSymbolSelfDual`); here a covector is identified with a
vector, and a two-form with a two-vector, through the metric. This file proves the pointwise algebra
of $`\sigma_{\xi}` used to orient the determinant line of $`\delta_0`.

*Ellipticity.*
$`\langle \xi, a \rangle \langle \xi, b \rangle + \langle \sqrt{2} (\xi \land a)^+, \sqrt{2} (\xi \land b)^+ \rangle = \|\xi\|^2 \langle a, b \rangle`,
so for $`\xi \ne 0` the symbol is $`\|\xi\|` times an isometry into $`\mathbb{R} \oplus \Lambda^+`
with the Euclidean inner product (using only that $`(\xi \land a) \land (\xi \land b)` repeats
$`\xi`). Since $`\dim V = 4` and $`\dim \Lambda^+ = 3`, $`\sigma_{\xi}` is a linear isomorphism
$`V \simeq_{\mathbb{R}} \mathbb{R} \times \Lambda^+` at every nonzero covector
({forward}`TauCeti.SeibergWitten.deformationSymbolEquiv`). Moreover $`\sigma_{\xi}` is natural under
orientation-preserving linear isometries ({forward}`TauCeti.SeibergWitten.deformationSymbol_map`).

*Complex linearity.* Let $`J` be an orthogonal almost complex structure inducing the orientation,
with Kähler two-vector $`\omega` ({name}`TauCeti.AlmostComplexStructure.kahlerForm`) and
$`\omega_u = \omega / \sqrt{2}`, a unit self-dual form. On
$`\mathbb{R} \oplus \Lambda^+ = \mathbb{R} \oplus \mathbb{R} \omega_u \oplus (\mathbb{R} \omega_u)^{\perp}`
put $`J'(f, g \omega_u + \rho) = (-g, f \omega_u + \omega_u \times \rho)`, where
$`\omega_u \times \rho = D_J \rho / 2` is the rotation by a right angle of the anti-$`J`-invariant
self-dual forms, $`D_J` being the derivation action of $`J` on two-forms. As a formula on
$`\mathbb{R} \oplus \bigwedge^2`,
$`J'(f, \eta) = (-\langle \omega_u, \eta \rangle, f \omega_u + D_J \eta / 2)`
({forward}`TauCeti.SeibergWitten.deformationComplexStructure`). Then $`J'` preserves
$`\mathbb{R} \oplus \Lambda^+`, is orthogonal and squares to $`-1` there
({forward}`TauCeti.SeibergWitten.deformationSelfDualComplexStructure`), and
$`\sigma_{\xi}(J a) = J'(\sigma_{\xi}(a))` for every $`\xi`
({forward}`TauCeti.SeibergWitten.isComplexLinearMap_deformationSymbolSelfDual`). Consequently the
complex-linear part $`\delta_{\omega} = (\delta_0 - J' \delta_0 J) / 2` of $`\delta_0` has the same
principal symbol as $`\delta_0`: their difference is of order zero.

*The frame calculation.* Let $`e` be a positively oriented orthonormal basis with $`J e_0 = e_1` and
$`J e_2 = e_3`, and put $`\rho_1 = (\sqrt{2} / 2) (e_0 \land e_2 - e_1 \land e_3)` and
$`\rho_2 = (\sqrt{2} / 2) (e_0 \land e_3 + e_1 \land e_2)`. At $`\xi = e_0` the symbol sends the
frame $`(e_0, e_1, e_2, e_3)` to $`((1, 0), (0, \omega_u), (0, \rho_1), (0, \rho_2))`, an
orthonormal frame of $`\mathbb{R} \oplus \Lambda^+`, and $`J' (1, 0) = (0, \omega_u)`,
$`J' (0, \rho_1) = (0, \rho_2)`. So the symbol carries the $`J`-adapted real orthonormal basis
$`(e_0, J e_0, e_2, J e_2)` of $`V` (with complex basis $`(e_0, e_2)`) to the $`J'`-adapted real
orthonormal basis $`((1, 0), J' (1, 0), (0, \rho_1), J' (0, \rho_1))` of
$`\mathbb{R} \oplus \Lambda^+` (with complex basis $`((1, 0), (0, \rho_1))`). Every unit covector is
$`e_0` for such a frame
({name}`TauCeti.AlmostComplexStructure.exists_orthonormalBasis_apply_zero_eq`), so by unitary
covariance the calculation holds at every unit $`\xi`. The factor $`\sqrt{2}` is forced: rescaling
the two-form component of $`\sigma_{\xi}` by $`t` gives a map intertwining $`J` and $`J'` only for
$`t = 1` ({forward}`TauCeti.SeibergWitten.forall_deformationSymbol_toLinearMap_smul_snd_iff`), so
the symbol of $`(-d^*, d^+)` is not complex linear.

*The complex orientation of $`\mathbb{R} \oplus \Lambda^+`.* Since $`\sigma_{\xi}` is complex linear
from $`J` to $`J'`, it carries the complex orientation of $`J`, which is $`o`, to the complex
orientation of $`J'`
({forward}`TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure`). The symbol does
not involve $`J`, so the complex orientation of $`J'` on $`\mathbb{R} \oplus \Lambda^+` depends only
on $`o`, not on the choice of $`J`
({forward}`TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure_congr`), and the
orientation $`\sigma_{\xi}` carries $`o` to does not depend on the nonzero covector $`\xi`
({forward}`TauCeti.SeibergWitten.map_deformationSymbolEquiv_eq_map_deformationSymbolEquiv`). This is
the pointwise model for orienting the determinant line of the complex-linear operator
$`\delta_{\omega}` complexly: the complex orientations of its source and target are those the symbol
of $`\delta_0` relates.

## Main definitions

* {forward}`TauCeti.SeibergWitten.deformationSymbol`, at an orientation $`o` and a covector
  $`\xi`: the principal symbol $`\sigma_{\xi}` of $`\delta_0 = (-d^*, \sqrt{2} d^+)`, a linear
  map $`V \to \mathbb{R} \times \bigwedge^2 V`.
* {forward}`Orientation.abelianDeformationSymbol`: the principal symbol of $`(-2 d^*, d^+)`, with
  the two-form component viewed in the ambient exterior square.
* {forward}`TauCeti.SeibergWitten.deformationSymbolSelfDual` and
  {forward}`TauCeti.SeibergWitten.deformationSymbolEquiv`: $`\sigma_{\xi}` valued in
  $`\mathbb{R} \times \Lambda^+`, and as a linear isomorphism
  $`V \simeq_{\mathbb{R}} \mathbb{R} \times \Lambda^+` for $`\xi \ne 0`.
* {forward}`TauCeti.SeibergWitten.deformationComplexStructure` applied to $`J` and
  {forward}`TauCeti.SeibergWitten.deformationSelfDualComplexStructure`, for a positively oriented
  orthonormal basis $`e` with $`J e_0 = e_1` and $`J e_2 = e_3`: the ambient linear
  endomorphism $`J'` on $`\mathbb{R} \times \bigwedge^2 V` and its restriction to
  $`\mathbb{R} \times \Lambda^+` bundled as an
  {forward_lean (ns := TauCeti.SeibergWitten)}`AlmostComplexStructure`.

## Main results

* {forward}`TauCeti.SeibergWitten.hodgeStar_deformationSymbol_snd`: $`\sigma_{\xi}` takes values in
  $`\mathbb{R} \oplus \Lambda^+`.
* {forward}`TauCeti.SeibergWitten.deformationSymbol_fst_mul_add_inner_snd`: the polarized
  ellipticity identity
  $`\langle \xi, a \rangle \langle \xi, b \rangle + \langle \sqrt{2} (\xi \land a)^+, \sqrt{2} (\xi \land b)^+ \rangle = \|\xi\|^2 \langle a, b \rangle`.
* {forward}`TauCeti.SeibergWitten.deformationSymbol_fst_sq_add_norm_snd_sq`,
  {forward}`TauCeti.SeibergWitten.deformationSymbol_injective`, and
  {forward}`TauCeti.SeibergWitten.deformationSymbolSelfDual_bijective`: ellipticity and bijectivity
  onto $`\mathbb{R} \times \Lambda^+` for $`\xi \ne 0`.
* {forward}`Orientation.abelianDeformationSymbol_injective`: the abelian symbol into
  $`\mathbb{R} \times \bigwedge^2 V` is injective at nonzero covectors.
* {forward}`TauCeti.SeibergWitten.deformationSymbol_map` and
  {forward}`TauCeti.SeibergWitten.deformationComplexStructure_map`: covariance under
  orientation-preserving (and complex-linear) isometries.
* {forward}`TauCeti.SeibergWitten.hodgeStar_deformationComplexStructure_snd`,
  {forward}`TauCeti.SeibergWitten.deformationComplexStructure_deformationComplexStructure`, and
  {forward}`TauCeti.SeibergWitten.inner_deformationComplexStructure`: $`J'` preserves
  $`\mathbb{R} \oplus \Lambda^+`, squares to $`-1` there, and preserves the product inner product.
* {forward}`TauCeti.SeibergWitten.deformationSymbol_comp_toLinearMap` and
  {forward}`TauCeti.SeibergWitten.isComplexLinearMap_deformationSymbolSelfDual`:
  $`\sigma_{\xi} \circ J = J' \circ \sigma_{\xi}`.
* {forward}`TauCeti.SeibergWitten.two_inv_smul_sub_deformationComplexStructure_deformationSymbol`:
  the complex-linear part of the symbol is the symbol,
  $`(\sigma_{\xi}(a) - J'(\sigma_{\xi}(J a))) / 2 = \sigma_{\xi}(a)`.
* {forward}`TauCeti.SeibergWitten.deformationSymbol_toLinearMap_self`,
  {forward}`TauCeti.SeibergWitten.deformationSymbol_apply_two`,
  {forward}`TauCeti.SeibergWitten.deformationSymbol_apply_three`: the frame calculation
  $`J e_0 \mapsto (0, \omega_u)`, $`e_2 \mapsto (0, \rho_1)`, $`e_3 \mapsto (0, \rho_2)` at
  $`\xi = e_0`.
* {forward}`TauCeti.SeibergWitten.deformationComplexStructure_one_zero`,
  {forward}`TauCeti.SeibergWitten.deformationComplexStructure_zero_smul_sub`: $`J' 1 = \omega_u` and
  $`J' \rho_1 = \rho_2`.
* {forward}`TauCeti.SeibergWitten.deformationComplexStructure_inner_kahlerForm_of_lieMap_eq_zero`:
  $`J'` on the values $`(\langle \omega, \gamma \rangle, \sqrt{2} \beta^+)` of $`\delta_0` at a
  point where $`D_J(2 \beta + D_J \gamma) = 0`, the pointwise input for the complex linearity of
  $`\delta_0` on a Kähler surface.
* {forward}`TauCeti.SeibergWitten.forall_deformationSymbol_toLinearMap_smul_snd_iff`: the
  normalization $`\sqrt{2}` is the only one making the symbol complex linear.
* {forward}`TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure`: $`\sigma_{\xi}`
  carries $`o` to the complex orientation of $`J'`.
* {forward}`TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure_congr` and
  {forward}`TauCeti.SeibergWitten.map_deformationSymbolEquiv_eq_map_deformationSymbolEquiv`: this
  orientation of $`\mathbb{R} \oplus \Lambda^+` depends neither on $`J` nor on $`\xi`.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford (1990).
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  (o : Orientation ℝ V (Fin 4)) (hkl : 2 + 2 = finrank ℝ V)

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_of_finrank_eq_four : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- *The principal symbol of $`\delta_0 = (-d^*, \sqrt{2} d^+)`* at {lean}`ξ`:
$`\sigma_{\xi}(a) = (\langle \xi, a \rangle, \sqrt{2} (\xi \land a)^+)`, where
$`(\xi \land a)^+ = (\xi \land a + \star(\xi \land a)) / 2` is the self-dual part, so that the
second component is $`(\sqrt{2} / 2) (\xi \land a + \star(\xi \land a))`. -/
def deformationSymbol (ξ : V) : V →ₗ[ℝ] ℝ × ⋀[ℝ]^2 V where
  toFun a := (⟪ξ, a⟫, (√2 / 2) • (ιMulti ℝ 2 ![ξ, a] + o.hodgeStar hkl (ιMulti ℝ 2 ![ξ, a])))
  map_add' a b := by
    simp only [inner_add_right, ιMulti_two_add_right, map_add, Prod.mk_add_mk, smul_add]
    abel_nf
  map_smul' c a := by
    simp only [real_inner_smul_right, ιMulti_two_smul_right, map_smul, ← smul_add, smul_comm c,
      RingHom.id_apply, Prod.smul_mk, smul_eq_mul]

@[simp]
theorem deformationSymbol_apply_fst (ξ a : V) : (deformationSymbol o hkl ξ a).1 = ⟪ξ, a⟫ :=
  (rfl)

@[simp]
theorem deformationSymbol_apply_snd (ξ a : V) :
    (deformationSymbol o hkl ξ a).2 =
      (√2 / 2) • (ιMulti ℝ 2 ![ξ, a] + o.hodgeStar hkl (ιMulti ℝ 2 ![ξ, a])) :=
  (rfl)

/-- The symbol takes values in $`\mathbb{R} \oplus \Lambda^+`: its two-form component is self-dual.
-/
theorem hodgeStar_deformationSymbol_snd (ξ a : V) :
    o.hodgeStar hkl (deformationSymbol o hkl ξ a).2 = (deformationSymbol o hkl ξ a).2 := by
  rw [deformationSymbol_apply_snd, map_smul, map_add,
    o.hodgeStar_hodgeStar_of_even even_two hkl, add_comm]

/-- *Polarized ellipticity of $`\delta_0`*:
$`\langle \xi, a \rangle \langle \xi, b \rangle + \langle \sqrt{2} (\xi \land a)^+, \sqrt{2} (\xi \land b)^+ \rangle = \|\xi\|^2 \langle a, b \rangle`.
For a unit {lean}`ξ` the symbol is therefore an isometry into $`\mathbb{R} \oplus \Lambda^+` with
its Euclidean inner product, and it carries orthonormal frames to orthonormal frames. -/
theorem deformationSymbol_fst_mul_add_inner_snd (ξ a b : V) :
    (deformationSymbol o hkl ξ a).1 * (deformationSymbol o hkl ξ b).1 +
      ⟪(deformationSymbol o hkl ξ a).2, (deformationSymbol o hkl ξ b).2⟫ =
      ‖ξ‖ ^ 2 * ⟪a, b⟫ := by
  -- `⟪x, ⋆y⟫ = vol(ξ, b, ξ, a) = 0` and `⟪⋆x, y⟫ = vol(ξ, a, ξ, b) = 0` for `x = ξ ∧ a` and
  -- `y = ξ ∧ b`, since both volumes repeat `ξ`.
  have hxy : ⟪ιMulti ℝ 2 ![ξ, a], o.hodgeStar hkl (ιMulti ℝ 2 ![ξ, b])⟫ = 0 := by
    rw [real_inner_comm, o.inner_hodgeStar_ιMulti_two hkl]
    exact o.volumeForm.map_eq_zero_of_eq ![ξ, b, ξ, a] (i := 0) (j := 2) rfl (by decide)
  have hyx : ⟪o.hodgeStar hkl (ιMulti ℝ 2 ![ξ, a]), ιMulti ℝ 2 ![ξ, b]⟫ = 0 := by
    rw [o.inner_hodgeStar_ιMulti_two hkl]
    exact o.volumeForm.map_eq_zero_of_eq ![ξ, a, ξ, b] (i := 0) (j := 2) rfl (by decide)
  simp only [deformationSymbol_apply_fst, deformationSymbol_apply_snd, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, hxy, hyx, o.inner_hodgeStar_hodgeStar,
    inner_ιMulti_two, real_inner_comm ξ a, real_inner_self_eq_norm_sq]
  linear_combination (‖ξ‖ ^ 2 * ⟪a, b⟫ - ⟪ξ, b⟫ * ⟪ξ, a⟫) / 2 * Real.mul_self_sqrt zero_le_two

/-- *Ellipticity of $`\delta_0`*:
$`\langle \xi, a \rangle^2 + \|\sqrt{2} (\xi \land a)^+\|^2 = \|\xi\|^2 \|a\|^2`. Thus
$`\sigma_{\xi}` is $`\|\xi\|` times an isometry into $`\mathbb{R} \oplus \Lambda^+` with its
Euclidean norm. -/
theorem deformationSymbol_fst_sq_add_norm_snd_sq (ξ a : V) :
    (deformationSymbol o hkl ξ a).1 ^ 2 + ‖(deformationSymbol o hkl ξ a).2‖ ^ 2 =
      ‖ξ‖ ^ 2 * ‖a‖ ^ 2 := by
  rw [sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a,
    deformationSymbol_fst_mul_add_inner_snd]

/-- *The symbol of $`\delta_0` is injective at every nonzero covector*: $`\delta_0` is elliptic. -/
theorem deformationSymbol_injective {ξ : V} (hξ : ξ ≠ 0) :
    Function.Injective (deformationSymbol o hkl ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  have h := deformationSymbol_fst_sq_add_norm_snd_sq o hkl ξ a
  rw [ha, Prod.fst_zero, Prod.snd_zero, norm_zero] at h
  have : ‖a‖ ^ 2 = 0 := by
    have hξ' : ‖ξ‖ ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.1 (by linarith)).resolve_left hξ'
  simpa using this

/-- The principal symbol of $`(-2 d^*, d^+)` in an oriented four-dimensional inner product space. It
rescales the function and bivector components of {name}`deformationSymbol` by $`2` and
$`\sqrt{2} / 2`, respectively, with covectors identified with vectors by the inner product. The
two-form component is viewed in the ambient exterior square. -/
def _root_.Orientation.abelianDeformationSymbol (ξ : V) : V →ₗ[ℝ] ℝ × ⋀[ℝ]^2 V :=
  (LinearEquiv.toLinearMap <|
    (LinearEquiv.smulOfUnit (M := ℝ) (Units.mk0 (2 : ℝ) two_ne_zero)).prodCongr
      (LinearEquiv.smulOfUnit (M := ⋀[ℝ]^2 V)
        (Units.mk0 (√2 / 2 : ℝ)
          (div_ne_zero (ne_of_gt (Real.sqrt_pos.2 zero_lt_two)) two_ne_zero)))) ∘ₗ
    deformationSymbol o (Fact.out : finrank ℝ V = 4).symm ξ

/-- {name (full := Orientation.abelianDeformationSymbol)}`abelianDeformationSymbol` multiplies the
normalized symbol's components by $`2` and $`\sqrt{2} / 2`. -/
@[simp]
theorem _root_.Orientation.abelianDeformationSymbol_apply (ξ v : V) :
    o.abelianDeformationSymbol ξ v =
      ((2 : ℝ) • (deformationSymbol o (Fact.out : finrank ℝ V = 4).symm ξ v).1,
        (√2 / 2 : ℝ) • (deformationSymbol o (Fact.out : finrank ℝ V = 4).symm ξ v).2) := (rfl)

/-- The principal symbol {name}`Orientation.abelianDeformationSymbol` of the abelian deformation
operator is injective at every nonzero covector {lean}`ξ`. -/
theorem _root_.Orientation.abelianDeformationSymbol_injective {ξ : V} (hξ : ξ ≠ 0) :
    Function.Injective (o.abelianDeformationSymbol ξ) := by
  rw [Orientation.abelianDeformationSymbol, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp (deformationSymbol_injective o _ hξ)

/-- At {lean}`ξ` itself the symbol is $`\sigma_{\xi}(\xi) = (\|\xi\|^2, 0)`. -/
@[simp]
theorem deformationSymbol_self (ξ : V) : deformationSymbol o hkl ξ ξ = (‖ξ‖ ^ 2, 0) := by
  have h : ιMulti ℝ 2 ![ξ, ξ] = 0 :=
    (ιMulti ℝ 2).map_eq_zero_of_eq ![ξ, ξ] (i := 0) (j := 1) rfl zero_ne_one
  refine Prod.ext ?_ ?_
  · simp
  · simp [h]

/-- *The principal symbol of $`\delta_0` valued in $`\mathbb{R} \times \Lambda^+`*: restricting the
two-form component of {name}`deformationSymbol` to the $`+1` eigenspace of the Hodge star. -/
def deformationSymbolSelfDual (ξ : V) :
    V →ₗ[ℝ] ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  (LinearMap.fst ℝ ℝ (⋀[ℝ]^2 V) ∘ₗ deformationSymbol o hkl ξ).prod
    ((LinearMap.snd ℝ ℝ (⋀[ℝ]^2 V) ∘ₗ deformationSymbol o hkl ξ).codRestrict _ fun a ↦ by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      exact hodgeStar_deformationSymbol_snd o hkl ξ a)

@[simp]
theorem deformationSymbolSelfDual_apply_fst (ξ a : V) :
    (deformationSymbolSelfDual o hkl ξ a).1 = ⟪ξ, a⟫ :=
  (rfl)

@[simp]
theorem coe_deformationSymbolSelfDual_apply_snd (ξ a : V) :
    ((deformationSymbolSelfDual o hkl ξ a).2 : ⋀[ℝ]^2 V) = (deformationSymbol o hkl ξ a).2 :=
  (rfl)

/-- The self-dual-valued symbol is injective at every nonzero covector. -/
theorem deformationSymbolSelfDual_injective {ξ : V} (hξ : ξ ≠ 0) :
    Function.Injective (deformationSymbolSelfDual o hkl ξ) := fun _ _ hab ↦
  deformationSymbol_injective o hkl hξ <| Prod.ext (Prod.mk.inj hab).1
    (congrArg Subtype.val (Prod.mk.inj hab).2)

/-- The target $`\mathbb{R} \oplus \Lambda^+` of the symbol is four-dimensional, since
$`\dim \Lambda^+ = 3`. -/
theorem finrank_prod_eigenspace_hodgeStar_one :
    finrank ℝ (ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) = 4 := by
  rw [Module.finrank_prod, Module.finrank_self,
    o.finrank_eigenspace_hodgeStar_one_of_finrank_eq_four hkl]

/-- *Ellipticity as bijectivity*: at every nonzero covector $`\xi \ne 0`, the principal symbol of
$`\delta_0` is a bijection $`V \to \mathbb{R} \times \Lambda^+`. -/
theorem deformationSymbolSelfDual_bijective {ξ : V} (hξ : ξ ≠ 0) :
    Function.Bijective (deformationSymbolSelfDual o hkl ξ) := by
  have hinj := deformationSymbolSelfDual_injective o hkl hξ
  refine ⟨hinj, ?_⟩
  have hdim : finrank ℝ V =
      finrank ℝ (ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :=
    (Fact.out : finrank ℝ V = 4).trans (finrank_prod_eigenspace_hodgeStar_one o hkl).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj

/-- *The principal symbol isomorphism $`V \simeq_{\mathbb{R}} \mathbb{R} \times \Lambda^+`* at a
nonzero covector $`\xi \ne 0`. -/
def deformationSymbolEquiv {ξ : V} (hξ : ξ ≠ 0) :
    V ≃ₗ[ℝ] ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  LinearEquiv.ofBijective (deformationSymbolSelfDual o hkl ξ)
    (deformationSymbolSelfDual_bijective o hkl hξ)

@[simp]
theorem deformationSymbolEquiv_apply {ξ : V} (hξ : ξ ≠ 0) (a : V) :
    deformationSymbolEquiv o hkl hξ a = deformationSymbolSelfDual o hkl ξ a :=
  (rfl)

@[simp]
theorem toLinearMap_deformationSymbolEquiv {ξ : V} (hξ : ξ ≠ 0) :
    (deformationSymbolEquiv o hkl hξ).toLinearMap = deformationSymbolSelfDual o hkl ξ :=
  (rfl)

section Covariance

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Fact (finrank ℝ V' = 4)]
  {o' : Orientation ℝ V' (Fin 4)} (hkl' : 2 + 2 = finrank ℝ V')

/-- *Naturality of {name}`deformationSymbol` under orientation-preserving linear isometries.* -/
theorem deformationSymbol_map {f : V ≃ₗᵢ[ℝ] V'} (ho : o.map (Fin 4) f.toLinearEquiv = o')
    (ξ a : V) :
    deformationSymbol o' hkl' (f ξ) (f a) =
      ((deformationSymbol o hkl ξ a).1,
        exteriorPower.map 2 f.toLinearMap (deformationSymbol o hkl ξ a).2) := by
  subst ho
  refine Prod.ext (f.inner_map_map ξ a) ?_
  dsimp only
  have hmap : exteriorPower.map 2 f.toLinearMap (ιMulti ℝ 2 ![ξ, a]) = ιMulti ℝ 2 ![f ξ, f a] :=
    exteriorPower.map_apply_ιMulti_two f.toLinearMap ξ a
  rw [deformationSymbol_apply_snd, deformationSymbol_apply_snd, map_smul, map_add,
    ← o.hodgeStar_map f hkl hkl', hmap]

end Covariance

/-- The linear map $`J'(f, \eta) = (-\langle \omega_u, \eta \rangle, f \omega_u + D_J \eta / 2)` on
$`\mathbb{R} \times \bigwedge^2 V` determined by an almost complex structure {lean}`J`, where
$`\omega` is the Kähler two-vector of {lean}`J`,
$`\omega_u = \omega / \sqrt{2} = (\sqrt{2} / 2) \omega` and $`D_J` is the derivation action of
{lean}`J` on two-forms. The formula makes sense for every {lean}`J`.

When {lean}`J` is orthogonal and induces the orientation, witnessed by a positively oriented
orthonormal basis $`e` with $`J e_0 = e_1` and $`J e_2 = e_3`, the form $`\omega_u` is a self-dual
unit vector and $`D_J \omega = 0`, so writing $`\eta = g \omega_u + \rho` with $`\rho \bot \omega_u`
self-dual gives $`J'(f, g \omega_u + \rho) = (-g, f \omega_u + \omega_u \times \rho)`. Under these
hypotheses $`J'` preserves $`\mathbb{R} \oplus \Lambda^+`
({forward}`hodgeStar_deformationComplexStructure_snd`) and is a complex structure there
({forward}`deformationComplexStructure_deformationComplexStructure`). -/
def deformationComplexStructure (J : AlmostComplexStructure V) :
    ℝ × ⋀[ℝ]^2 V →ₗ[ℝ] ℝ × ⋀[ℝ]^2 V where
  toFun p := (-(√2 / 2 * ⟪J.kahlerForm, p.2⟫),
    (√2 / 2 * p.1) • J.kahlerForm + (2⁻¹ : ℝ) • exteriorPower.lieMap 2 J.toLinearMap p.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, map_add, Prod.mk_add_mk, mul_add,
      add_smul, smul_add, neg_add]
    abel_nf
  map_smul' c p := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
      module

@[simp]
theorem deformationComplexStructure_apply_fst (J : AlmostComplexStructure V)
    (p : ℝ × ⋀[ℝ]^2 V) :
    (deformationComplexStructure J p).1 = -(√2 / 2 * ⟪J.kahlerForm, p.2⟫) :=
  (rfl)

@[simp]
theorem deformationComplexStructure_apply_snd (J : AlmostComplexStructure V)
    (p : ℝ × ⋀[ℝ]^2 V) :
    (deformationComplexStructure J p).2 =
      (√2 / 2 * p.1) • J.kahlerForm + (2⁻¹ : ℝ) • exteriorPower.lieMap 2 J.toLinearMap p.2 :=
  (rfl)

section ComplexCovariance

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Fact (finrank ℝ V' = 4)]

/-- *Naturality of {name}`deformationComplexStructure` under complex-linear isometries.* -/
theorem deformationComplexStructure_map {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure V'} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {f : V ≃ₗᵢ[ℝ] V'} (hfJ : IsComplexLinearMap J J' f.toLinearMap) (p : ℝ × ⋀[ℝ]^2 V) :
    deformationComplexStructure J' (p.1, exteriorPower.map 2 f.toLinearMap p.2) =
      ((deformationComplexStructure J p).1,
        exteriorPower.map 2 f.toLinearMap (deformationComplexStructure J p).2) := by
  have hω := AlmostComplexStructure.map_kahlerForm_of_isComplexLinearMap hJ hfJ
  have hfJ' := (isComplexLinearMap_iff_apply J J' f.toLinearMap).1 hfJ
  have hlie : exteriorPower.map 2 f.toLinearMap ∘ₗ exteriorPower.lieMap 2 J.toLinearMap =
      exteriorPower.lieMap 2 J'.toLinearMap ∘ₗ exteriorPower.map 2 f.toLinearMap := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, hv,
      exteriorPower.lieMap_two_apply_ιMulti, map_add, exteriorPower.map_apply_ιMulti_two,
      exteriorPower.map_apply_ιMulti_two, exteriorPower.map_apply_ιMulti_two,
      exteriorPower.lieMap_two_apply_ιMulti, hfJ', hfJ']
  refine Prod.ext ?_ ?_
  · rw [deformationComplexStructure_apply_fst, deformationComplexStructure_apply_fst, ← hω]
    exact congrArg (fun t ↦ -(√2 / 2 * t))
      (exteriorPower.inner_map_map f.toLinearIsometry J.kahlerForm p.2)
  · simp only [deformationComplexStructure_apply_snd, map_add, map_smul, hω]
    rw [← LinearMap.comp_apply (exteriorPower.map 2 f.toLinearMap), hlie, LinearMap.comp_apply]

end ComplexCovariance

/-- $`J' (1, 0) = (0, \omega_u)`, with $`\omega_u = (\sqrt{2} / 2) \omega`. -/
theorem deformationComplexStructure_one_zero (J : AlmostComplexStructure V) :
    deformationComplexStructure J (1, 0) = (0, (√2 / 2) • J.kahlerForm) := by
  refine Prod.ext ?_ ?_ <;> simp

/-! ### The symbol in a positively oriented orthonormal coframe -/

section Coframe

variable {o} {e : OrthonormalBasis (Fin 4) ℝ V} (he : e.toBasis.orientation = o)
include he

/-- At $`\xi = e_0` the symbol sends $`e_2` to $`(0, \rho_1)`,
$`\rho_1 = (\sqrt{2} / 2) (e_0 \land e_2 - e_1 \land e_3)`, since
$`\star(e_0 \land e_2) = -(e_1 \land e_3)` in a positively oriented orthonormal basis. -/
theorem deformationSymbol_apply_two :
    deformationSymbol o hkl (e 0) (e 2) =
      (0, (√2 / 2) • (ιMulti ℝ 2 ![e 0, e 2] - ιMulti ℝ 2 ![e 1, e 3])) := by
  refine Prod.ext ?_ ?_
  · simp
  · rw [deformationSymbol_apply_snd, o.hodgeStar_ιMulti_zero_two hkl he, sub_eq_add_neg]

/-- At $`\xi = e_0` the symbol sends $`e_3` to $`(0, \rho_2)`,
$`\rho_2 = (\sqrt{2} / 2) (e_0 \land e_3 + e_1 \land e_2)`, since
$`\star(e_0 \land e_3) = e_1 \land e_2` in a positively oriented orthonormal basis. -/
theorem deformationSymbol_apply_three :
    deformationSymbol o hkl (e 0) (e 3) =
      (0, (√2 / 2) • (ιMulti ℝ 2 ![e 0, e 3] + ιMulti ℝ 2 ![e 1, e 2])) := by
  refine Prod.ext ?_ ?_
  · simp
  · rw [deformationSymbol_apply_snd, o.hodgeStar_ιMulti_zero_three hkl he]

end Coframe

/-! ### Complex linearity for the complex orientation -/

section Frame

variable {o} {e : OrthonormalBasis (Fin 4) ℝ V} (he : e.toBasis.orientation = o)
  {J : AlmostComplexStructure V} (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)

include he h₀ h₂

/-- $`J'` preserves $`\mathbb{R} \oplus \Lambda^+`: its two-form component is self-dual on self-dual
input. -/
theorem hodgeStar_deformationComplexStructure_snd {p : ℝ × ⋀[ℝ]^2 V}
    (hp : o.hodgeStar hkl p.2 = p.2) :
    o.hodgeStar hkl (deformationComplexStructure J p).2 = (deformationComplexStructure J p).2 := by
  rw [deformationComplexStructure_apply_snd, map_add, map_smul, map_smul,
    AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ hkl he,
    o.hodgeStar_lieMap hkl (AlmostComplexStructure.inner_apply_left
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂)), hp]

/-- *$`J'` is a complex structure on $`\mathbb{R} \oplus \Lambda^+`*:
$`J' (J' (f, \eta)) = -(f, \eta)` for self-dual $`\eta`. -/
theorem deformationComplexStructure_deformationComplexStructure {p : ℝ × ⋀[ℝ]^2 V}
    (hp : o.hodgeStar hkl p.2 = p.2) :
    deformationComplexStructure J (deformationComplexStructure J p) = -p := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hω : ⟪J.kahlerForm, J.kahlerForm⟫ = 2 := by
    rw [AlmostComplexStructure.inner_kahlerForm_self hJ, Fact.out (p := finrank ℝ V = 4)]
    norm_num
  have hDω : exteriorPower.lieMap 2 J.toLinearMap J.kahlerForm = 0 :=
    AlmostComplexStructure.lieMap_kahlerForm J
  -- `⟪ω, D_J η⟫ = -⟪D_J ω, η⟫ = 0`.
  have hωD : ⟪J.kahlerForm, exteriorPower.lieMap 2 J.toLinearMap p.2⟫ = 0 := by
    rw [real_inner_comm, inner_lieMap_left
      (AlmostComplexStructure.inner_apply_left hJ), hDω, inner_zero_right, neg_zero]
  have hDD :=
    AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self
      h₀ h₂ hkl he hp
  refine Prod.ext ?_ ?_
  · simp only [deformationComplexStructure_apply_fst, deformationComplexStructure_apply_snd,
      inner_add_right, real_inner_smul_right, hω, hωD, Prod.fst_neg]
    linear_combination (-p.1 / 2) * Real.mul_self_sqrt zero_le_two
  · simp only [deformationComplexStructure_apply_fst, deformationComplexStructure_apply_snd,
      map_add, map_smul, hDω, hDD, smul_zero, zero_add, Prod.snd_neg]
    linear_combination (norm := module)
      -(Real.mul_self_sqrt zero_le_two • (((4⁻¹ : ℝ) * ⟪J.kahlerForm, p.2⟫) • J.kahlerForm))

/-- *Orthogonality of $`J'` on $`\mathbb{R} \times \Lambda^+`*: for self-dual {lean}`p.2`
($`\star p_2 = p_2`) and arbitrary {lean}`q`, $`J'` preserves the product inner product
$`(p, q) \mapsto p_1 q_1 + \langle p_2, q_2 \rangle`. -/
theorem inner_deformationComplexStructure {p q : ℝ × ⋀[ℝ]^2 V}
    (hp : o.hodgeStar hkl p.2 = p.2) :
    (deformationComplexStructure J p).1 * (deformationComplexStructure J q).1 +
        ⟪(deformationComplexStructure J p).2, (deformationComplexStructure J q).2⟫ =
      p.1 * q.1 + ⟪p.2, q.2⟫ := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hskew := AlmostComplexStructure.inner_apply_left hJ
  have hω : ⟪J.kahlerForm, J.kahlerForm⟫ = 2 := by
    rw [AlmostComplexStructure.inner_kahlerForm_self hJ, Fact.out (p := finrank ℝ V = 4)]
    norm_num
  have hDω : exteriorPower.lieMap 2 J.toLinearMap J.kahlerForm = 0 :=
    AlmostComplexStructure.lieMap_kahlerForm J
  have hωD (x : ⋀[ℝ]^2 V) : ⟪J.kahlerForm, exteriorPower.lieMap 2 J.toLinearMap x⟫ = 0 := by
    rw [real_inner_comm, inner_lieMap_left hskew, hDω, inner_zero_right, neg_zero]
  have hDω' (x : ⋀[ℝ]^2 V) : ⟪exteriorPower.lieMap 2 J.toLinearMap x, J.kahlerForm⟫ = 0 := by
    rw [real_inner_comm, hωD]
  have hlie : ⟪exteriorPower.lieMap 2 J.toLinearMap p.2,
      exteriorPower.lieMap 2 J.toLinearMap q.2⟫ =
      4 * ⟪p.2, q.2⟫ - 2 * ⟪J.kahlerForm, p.2⟫ * ⟪J.kahlerForm, q.2⟫ := by
    rw [← neg_neg ⟪exteriorPower.lieMap 2 J.toLinearMap p.2, _⟫,
      ← inner_lieMap_left hskew,
      AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self h₀ h₂ hkl he hp,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  simp only [deformationComplexStructure_apply_fst, deformationComplexStructure_apply_snd,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hω, hωD, hDω', hlie]
  linear_combination
    (4⁻¹ * (⟪J.kahlerForm, p.2⟫ * ⟪J.kahlerForm, q.2⟫ + 2 * p.1 * q.1)) *
      Real.mul_self_sqrt zero_le_two

/-- *The bundled almost complex structure $`J'` on $`\mathbb{R} \times \Lambda^+`* induced by
{lean}`J` for the complex orientation. -/
def deformationSelfDualComplexStructure :
    AlmostComplexStructure
      (ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) where
  toLinearMap :=
    let embed : ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 →ₗ[ℝ]
        ℝ × ⋀[ℝ]^2 V :=
      (LinearMap.fst ℝ ℝ _).prod ((Submodule.subtype _).comp (LinearMap.snd ℝ ℝ _))
    (LinearMap.fst ℝ ℝ (⋀[ℝ]^2 V) ∘ₗ deformationComplexStructure J ∘ₗ embed).prod
      ((LinearMap.snd ℝ ℝ (⋀[ℝ]^2 V) ∘ₗ deformationComplexStructure J ∘ₗ embed).codRestrict _
        fun p ↦ by
          rw [Module.End.mem_eigenspace_iff, one_smul]
          exact hodgeStar_deformationComplexStructure_snd hkl he h₀ h₂
            ((Module.End.mem_eigenspace_iff.1 p.2.property).trans (one_smul _ _)))
  square_neg := LinearMap.ext fun p ↦ by
    have hp : o.hodgeStar hkl (p.2 : ⋀[ℝ]^2 V) = p.2 :=
      (Module.End.mem_eigenspace_iff.1 p.2.property).trans (one_smul _ _)
    have h := deformationComplexStructure_deformationComplexStructure hkl he h₀ h₂
      (p := (p.1, (p.2 : ⋀[ℝ]^2 V))) hp
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)

@[simp]
theorem deformationSelfDualComplexStructure_apply_fst
    (p : ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    (deformationSelfDualComplexStructure hkl he h₀ h₂ p).1 =
      -(√2 / 2 * ⟪J.kahlerForm, (p.2 : ⋀[ℝ]^2 V)⟫) :=
  (rfl)

@[simp]
theorem coe_deformationSelfDualComplexStructure_apply_snd
    (p : ℝ × Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1) :
    ((deformationSelfDualComplexStructure hkl he h₀ h₂ p).2 : ⋀[ℝ]^2 V) =
      (deformationComplexStructure J (p.1, (p.2 : ⋀[ℝ]^2 V))).2 :=
  (rfl)

/-- *The principal symbol of $`\delta_0` is complex linear*:
$`\sigma_{\xi}(J a) = J'(\sigma_{\xi}(a))` for every {lean}`ξ`, that is,
$`\sigma_{\xi} \circ J = J' \circ \sigma_{\xi}`. -/
theorem deformationSymbol_comp_toLinearMap (ξ : V) :
    deformationSymbol o hkl ξ ∘ₗ J.toLinearMap =
      deformationComplexStructure J ∘ₗ deformationSymbol o hkl ξ := by
  refine LinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ hkl he
  have hz := AlmostComplexStructure.ιMulti_sub_ιMulti_add_hodgeStar h₀ h₂ hkl he ξ a
  refine Prod.ext ?_ ?_
  · -- `⟪ω, (ξ ∧ a)⁺⟫ = ⟪ω, ξ ∧ a⟫ = ⟪J ξ, a⟫ = -⟪ξ, J a⟫`.
    simp only [deformationSymbol_apply_fst, deformationComplexStructure_apply_fst,
      deformationSymbol_apply_snd, real_inner_smul_right, inner_add_right]
    have hs := o.isSymmetric_hodgeStar_of_even even_two hkl J.kahlerForm (ιMulti ℝ 2 ![ξ, a])
    simp only [LinearEquiv.coe_toLinearMap] at hs
    rw [← hs, hω, AlmostComplexStructure.inner_kahlerForm_ιMulti hJ,
      AlmostComplexStructure.inner_apply_left hJ]
    linear_combination (-⟪ξ, J a⟫ / 2) * Real.mul_self_sqrt zero_le_two
  · simp only [deformationSymbol_apply_snd, deformationComplexStructure_apply_snd,
      deformationSymbol_apply_fst, map_smul, map_add,
      ← o.hodgeStar_lieMap hkl (AlmostComplexStructure.inner_apply_left hJ),
      exteriorPower.lieMap_two_apply_ιMulti]
    rw [map_sub] at hz
    linear_combination (norm := module) (√2 / 4 : ℝ) • hz

/-- *Bundled complex linearity of {name}`deformationSymbolSelfDual`*:
$`\sigma_{\xi} : V \to \mathbb{R} \times \Lambda^+` intertwines {lean}`J` and $`J'`. -/
theorem isComplexLinearMap_deformationSymbolSelfDual (ξ : V) :
    IsComplexLinearMap J (deformationSelfDualComplexStructure hkl he h₀ h₂)
      (deformationSymbolSelfDual o hkl ξ) := by
  rw [isComplexLinearMap_iff_apply]
  intro a
  have h := LinearMap.congr_fun (deformationSymbol_comp_toLinearMap hkl he h₀ h₂ ξ) a
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)

/-- At {lean}`ξ` the symbol sends {lean}`J ξ` to $`(0, \|\xi\|^2 \omega_u)`,
$`\omega_u = (\sqrt{2} / 2) \omega`: for a unit $`\xi = e_0` this is the frame computation
$`e_0 \mapsto (1, 0)`, $`e_1 = J e_0 \mapsto (0, \omega_u)`. -/
theorem deformationSymbol_toLinearMap_self (ξ : V) :
    deformationSymbol o hkl ξ (J ξ) = (0, (√2 / 2 * ‖ξ‖ ^ 2) • J.kahlerForm) := by
  rw [← LinearMap.comp_apply, deformationSymbol_comp_toLinearMap hkl he h₀ h₂,
    LinearMap.comp_apply, deformationSymbol_self]
  refine Prod.ext ?_ ?_ <;> simp

omit he in
/-- *$`J' \rho_1 = \rho_2`*: $`J' (0, \rho_1) = (0, \rho_2)` for
$`\rho_1 = (\sqrt{2} / 2) (e_0 \land e_2 - e_1 \land e_3)` and
$`\rho_2 = (\sqrt{2} / 2) (e_0 \land e_3 + e_1 \land e_2)`, the images of $`e_2` and $`e_3 = J e_2`
under the symbol at $`e_0`. With $`J' (1, 0) = (0, \omega_u)`
({name}`deformationComplexStructure_one_zero`), the symbol at $`e_0` thus sends the frame
$`(e_0, J e_0, e_2, J e_2)` to
$`((1, 0), J' (1, 0), (0, \rho_1), J' (0, \rho_1)) = ((1, 0), (0, \omega_u), (0, \rho_1), (0, \rho_2))`.
-/
theorem deformationComplexStructure_zero_smul_sub :
    deformationComplexStructure J
        (0, (√2 / 2) • (ιMulti ℝ 2 ![e 0, e 2] - ιMulti ℝ 2 ![e 1, e 3])) =
      (0, (√2 / 2) • (ιMulti ℝ 2 ![e 0, e 3] + ιMulti ℝ 2 ![e 1, e 2])) := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have h₁ : J (e 1) = -e 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (e 3) = -e 2 := by rw [← h₂, J.apply_apply]
  refine Prod.ext ?_ ?_
  · -- `⟪ω, e₀ ∧ e₂⟫ = ⟪e₁, e₂⟫ = 0` and `⟪ω, e₁ ∧ e₃⟫ = -⟪e₀, e₃⟫ = 0`.
    simp only [deformationComplexStructure_apply_fst, real_inner_smul_right, inner_sub_right,
      AlmostComplexStructure.inner_kahlerForm_ιMulti hJ, h₀, h₁, inner_neg_left,
      e.orthonormal.inner_eq_zero (by decide : (1 : Fin 4) ≠ 2),
      e.orthonormal.inner_eq_zero (by decide : (0 : Fin 4) ≠ 3)]
    simp
  · -- `D_J (e₀ ∧ e₂ - e₁ ∧ e₃) = 2 (e₀ ∧ e₃ + e₁ ∧ e₂)`.
    simp only [deformationComplexStructure_apply_snd, map_smul, map_sub, lieMap_two_apply_ιMulti]
    rw [h₀, h₁, h₂, h₃, ιMulti_two_neg_left, ιMulti_two_neg_right]
    module

/-- *The complex-linear part of $`\delta_0` has the same principal symbol as $`\delta_0`*: the
symbol of $`\delta_{\omega} = (\delta_0 - J' \delta_0 J) / 2` at {lean}`ξ`, namely
$`(\sigma_{\xi} - J' \sigma_{\xi} J) / 2`, equals $`\sigma_{\xi}`. Hence $`\delta_0` and
$`\delta_{\omega}` differ by an operator of order zero. -/
theorem two_inv_smul_sub_deformationComplexStructure_deformationSymbol (ξ a : V) :
    (2⁻¹ : ℝ) • (deformationSymbol o hkl ξ a -
        deformationComplexStructure J (deformationSymbol o hkl ξ (J a))) =
      deformationSymbol o hkl ξ a := by
  rw [← LinearMap.comp_apply (deformationSymbol o hkl ξ),
    deformationSymbol_comp_toLinearMap hkl he h₀ h₂, LinearMap.comp_apply,
    deformationComplexStructure_deformationComplexStructure
    hkl he h₀ h₂ (hodgeStar_deformationSymbol_snd o hkl ξ a)]
  module

/-- *$`J'` on the first jets of $`\delta_0` at an integrable point.* Let {lean}`β` and {lean}`γ` be
two-vectors with $`D_J(2 \beta + D_J \gamma) = 0`, which says that
$`\beta(J u, w) + \beta(u, J w) + \gamma(u, w) - \gamma(J u, J w) = 0`. Then $`J'` sends
$`(\langle \omega, \gamma \rangle, \sqrt{2} \beta^+)` to
$`(-\langle \omega, \beta \rangle, \sqrt{2} \gamma^+)`, where $`\beta^+ = (\beta + \star\beta) / 2`.

At a point of a four-manifold, with $`\beta = da` and $`\gamma = d(J_1 a)` for a one-form $`a`, the
hypothesis holds when the Nijenhuis tensor vanishes, and the two pairs are the values of
$`\delta_0 a` and $`\delta_0(J_1 a)` when the Kähler form is closed. -/
theorem deformationComplexStructure_inner_kahlerForm_of_lieMap_eq_zero {β γ : ⋀[ℝ]^2 V}
    (h : lieMap 2 J.toLinearMap ((2 : ℝ) • β + lieMap 2 J.toLinearMap γ) = 0) :
    deformationComplexStructure J
        (⟪J.kahlerForm, γ⟫, √2 • (2⁻¹ : ℝ) • (β + o.hodgeStar hkl β)) =
      (-⟪J.kahlerForm, β⟫, √2 • (2⁻¹ : ℝ) • (γ + o.hodgeStar hkl γ)) := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hstar := o.hodgeStar_lieMap hkl (AlmostComplexStructure.inner_apply_left hJ)
  have hω := AlmostComplexStructure.inner_kahlerForm_hodgeStar h₀ h₂ hkl he
  set D := lieMap 2 J.toLinearMap
  set p := (2⁻¹ : ℝ) • (γ + o.hodgeStar hkl γ) with hp
  have hpp : o.hodgeStar hkl p = p := o.hodgeStar_smul_add_hodgeStar even_two hkl γ
  have hωp : ⟪J.kahlerForm, p⟫ = ⟪J.kahlerForm, γ⟫ := by
    rw [hp, real_inner_smul_right, inner_add_right, hω]
    ring
  -- `D_J β⁺ = -D_J² γ⁺ / 2`, as `D_J β = -D_J² γ / 2` and `D_J` commutes with `⋆`.
  have hDβ : D β = -(2⁻¹ : ℝ) • D (D γ) := by
    rw [map_add, map_smul] at h
    linear_combination (norm := module) (2⁻¹ : ℝ) • h
  have hDstar (x : ⋀[ℝ]^2 V) : D (o.hodgeStar hkl x) = o.hodgeStar hkl (D x) := (hstar x).symm
  have hDq : D ((2⁻¹ : ℝ) • (β + o.hodgeStar hkl β)) = -(2⁻¹ : ℝ) • D (D p) := by
    simp only [hp, map_smul, map_add, hDstar, hDβ]
    module
  refine Prod.ext ?_ ?_
  · simp only [deformationComplexStructure_apply_fst, real_inner_smul_right, inner_add_right, hω]
    linear_combination (-⟪J.kahlerForm, β⟫ / 2) * Real.mul_self_sqrt zero_le_two
  · rw [deformationComplexStructure_apply_snd, map_smul, hDq,
      AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self h₀ h₂ hkl he hpp, hωp]
    module

/-- *The normalization $`\sqrt{2}` is forced.* Rescaling the two-form component of the symbol by
{lean}`t` gives a map $`a \mapsto (\langle \xi, a \rangle, t \sqrt{2} (\xi \land a)^+)` that
intertwines {lean}`J` and $`J'` only for $`t = 1`. In particular the symbol
$`a \mapsto (\langle \xi, a \rangle, (\xi \land a)^+)` of the normalization $`(-d^*, d^+)`, the case
$`t = 1 / \sqrt{2}`, is not complex linear. -/
theorem forall_deformationSymbol_toLinearMap_smul_snd_iff {ξ : V} (hξ : ξ ≠ 0) (t : ℝ) :
    (∀ a, ((deformationSymbol o hkl ξ (J a)).1, t • (deformationSymbol o hkl ξ (J a)).2) =
        deformationComplexStructure J
          ((deformationSymbol o hkl ξ a).1, t • (deformationSymbol o hkl ξ a).2)) ↔ t = 1 := by
  refine ⟨fun h ↦ ?_, fun ht a ↦ ?_⟩
  · -- Test at `a = ξ`: the rescaled map sends `J ξ` to `(0, t ‖ξ‖² ω_u)`, while `J′` sends the
    -- image `(‖ξ‖², 0)` of `ξ` to `(0, ‖ξ‖² ω_u)`, and `ω_u ≠ 0`.
    have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
    have : Nontrivial V := nontrivial_of_ne ξ 0 hξ
    have hω := AlmostComplexStructure.kahlerForm_ne_zero hJ
    have hc : √2 / 2 * ‖ξ‖ ^ 2 ≠ 0 := by positivity
    have h' := congrArg Prod.snd (h ξ)
    simp only [deformationSymbol_toLinearMap_self hkl he h₀ h₂, deformationSymbol_self,
      smul_zero, deformationComplexStructure_apply_snd, map_zero, add_zero, smul_smul] at h'
    exact (mul_left_inj' hc).1 ((smul_left_injective ℝ hω h').trans (one_mul _).symm)
  · subst ht
    simp only [one_smul]
    exact LinearMap.congr_fun (deformationSymbol_comp_toLinearMap hkl he h₀ h₂ ξ) a

/-- *The symbol carries the orientation to the complex orientation of $`J'`.* At every nonzero
covector {lean}`ξ`, the symbol isomorphism $`\sigma_{\xi} : V \simeq \mathbb{R} \oplus \Lambda^+`
carries the orientation {lean}`o` of {lean}`V`, which is the complex orientation of {lean}`J`, to
the complex orientation of $`J'` on $`\mathbb{R} \oplus \Lambda^+`. -/
theorem orientation_deformationSelfDualComplexStructure {ξ : V} (hξ : ξ ≠ 0) :
    (deformationSelfDualComplexStructure hkl he h₀ h₂).orientation
        (finrank_prod_eigenspace_hodgeStar_one o hkl) =
      o.map (Fin 4) (deformationSymbolEquiv o hkl hξ) := by
  have hJ : J.orientation (Fact.out : finrank ℝ V = 4) = o :=
    (J.orientation_eq_basis_orientation_four (b := e.toBasis) (by simpa using h₀)
      (by simpa using h₂) Fact.out).trans he
  have h := AlmostComplexStructure.map_orientation (e := deformationSymbolEquiv o hkl hξ)
    (isComplexLinearMap_deformationSymbolSelfDual hkl he h₀ h₂ ξ) (Fact.out : finrank ℝ V = 4)
  rw [hJ] at h
  exact h.symm

end Frame

/-- *The complex orientation of $`J'` does not depend on $`J`.* Two almost complex structures
{lean}`J₁` and {lean}`J₂` on {lean}`V` with positively oriented unitary frames for the same
orientation {lean}`o` induce, through the construction $`J'` on $`\mathbb{R} \oplus \Lambda^+`, the
same complex orientation of $`\mathbb{R} \oplus \Lambda^+`. -/
theorem orientation_deformationSelfDualComplexStructure_congr {o : Orientation ℝ V (Fin 4)}
    {e₁ e₂ : OrthonormalBasis (Fin 4) ℝ V} (he₁ : e₁.toBasis.orientation = o)
    (he₂ : e₂.toBasis.orientation = o) {J₁ J₂ : AlmostComplexStructure V}
    (h₀₁ : J₁ (e₁ 0) = e₁ 1) (h₂₁ : J₁ (e₁ 2) = e₁ 3) (h₀₂ : J₂ (e₂ 0) = e₂ 1)
    (h₂₂ : J₂ (e₂ 2) = e₂ 3) :
    (deformationSelfDualComplexStructure hkl he₁ h₀₁ h₂₁).orientation
        (finrank_prod_eigenspace_hodgeStar_one o hkl) =
      (deformationSelfDualComplexStructure hkl he₂ h₀₂ h₂₂).orientation
        (finrank_prod_eigenspace_hodgeStar_one o hkl) := by
  -- Both are the image of `o` under the symbol isomorphism at `e₁ 0`, which does not involve
  -- the complex structure.
  rw [orientation_deformationSelfDualComplexStructure hkl he₁ h₀₁ h₂₁ (e₁.orthonormal.ne_zero 0),
    orientation_deformationSelfDualComplexStructure hkl he₂ h₀₂ h₂₂ (e₁.orthonormal.ne_zero 0)]

/-- *The symbol orientation does not depend on the covector.* For nonzero covectors {lean}`ξ` and
{lean}`η`, the symbol isomorphisms $`\sigma_{\xi}` and $`\sigma_{\eta}` carry the orientation
{lean}`o` of {lean}`V` to the same orientation of $`\mathbb{R} \oplus \Lambda^+`, the complex
orientation of $`J'` for any $`J` with a positively oriented unitary frame. -/
theorem map_deformationSymbolEquiv_eq_map_deformationSymbolEquiv {ξ η : V} (hξ : ξ ≠ 0)
    (hη : η ≠ 0) :
    o.map (Fin 4) (deformationSymbolEquiv o hkl hξ) =
      o.map (Fin 4) (deformationSymbolEquiv o hkl hη) := by
  obtain ⟨e, he⟩ : ∃ e : OrthonormalBasis (Fin 4) ℝ V, e.toBasis.orientation = o :=
    ⟨o.finOrthonormalBasis (by norm_num) Fact.out, o.finOrthonormalBasis_orientation _ _⟩
  obtain ⟨J, h₀, h₂⟩ := e.exists_almostComplexStructure_finFour
  rw [← orientation_deformationSelfDualComplexStructure hkl he h₀ h₂ hξ,
    ← orientation_deformationSelfDualComplexStructure hkl he h₀ h₂ hη]

end TauCeti.SeibergWitten
