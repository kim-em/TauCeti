/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
public import TauCeti.Algebra.AlgebraicGroup.NormTorus.Complex
public import TauCeti.Topology.Algebra.PointTopology.WeilRestriction
import Mathlib.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Deligne torus

The *Deligne torus* is the real algebraic group
$`S = \operatorname{Res}_{\mathbb{C}/\mathbb{R}} \mathbb{G}_m`, the Weil restriction of the
multiplicative group of $`\mathbb{C}`. Here it is the commutative Hopf $`\mathbb{R}`-algebra
{forward}`TauCeti.DeligneTorus.S`, defined as
{lean}`TauCeti.Algebra.WeilRestriction ℝ ℂ (LaurentPolynomial ℂ)`. Its points over a commutative
$`\mathbb{R}`-algebra $`R` are the units of $`\mathbb{C} \otimes_{\mathbb{R}} R`
({forward}`TauCeti.DeligneTorus.pointsMulEquiv`), and its real points are $`\mathbb{C}^x`
({forward}`TauCeti.DeligneTorus.realPointsMulEquiv`), homeomorphically for the point topology
({forward}`TauCeti.DeligneTorus.isHomeomorph_realPointsMulEquiv`).

On points it carries the homomorphisms pinned in Milne's conventions for Hodge structures:

* the diagonal $`d : \mathbb{G}_m \to S`, $`r \mapsto 1 \otimes r`, which on real points is the
  inclusion $`\mathbb{R}^x \to \mathbb{C}^x` ({forward}`TauCeti.DeligneTorus.diagonal`);
* the weight $`w = d \circ \operatorname{inv}`, $`r \mapsto r^{-1}`
  ({forward}`TauCeti.DeligneTorus.weight`);
* the norm $`\operatorname{Nm} : S \to \mathbb{G}_m`, the norm of $`\mathbb{C}/\mathbb{R}`
  ({forward}`TauCeti.DeligneTorus.norm`), which on real points is
  $`z \mapsto z \cdot \operatorname{conj}(z) = |z|^2`, so that $`\operatorname{Nm} \circ d` is the
  squaring map and $`\operatorname{Nm} \circ w` is $`r \mapsto r^{-2}`.

## Main definitions

* {forward}`TauCeti.DeligneTorus.S`: the coordinate Hopf algebra of the Deligne torus.
* {forward}`TauCeti.DeligneTorus.pointsMulEquiv`:
  $`S(R) \simeq_{*} (\mathbb{C} \otimes_{\mathbb{R}} R)^\times`.
* {forward}`TauCeti.DeligneTorus.realPointsMulEquiv`: $`S(\mathbb{R}) \simeq_{*} \mathbb{C}^\times`.
* {forward}`TauCeti.DeligneTorus.imaginaryUnitPoint`: the real point corresponding to $`i` in
  $`\mathbb{C}^x`.
* {forward}`TauCeti.DeligneTorus.diagonal`, {forward}`TauCeti.DeligneTorus.weight`,
  {forward}`TauCeti.DeligneTorus.norm`: the diagonal, weight and norm on points.

## Main results

* {forward}`TauCeti.DeligneTorus.realPointsMulEquiv_apply`: the complex number attached to a real
  point is its value on the coordinate $`T` of $`\mathbb{G}_m`, read in
  $`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R} \simeq \mathbb{C}`.
* {forward}`TauCeti.DeligneTorus.realPointsMulEquiv_imaginaryUnitPoint`: the coordinate of the
  imaginary-unit point is $`i`.
* {forward}`TauCeti.DeligneTorus.isHomeomorph_realPointsMulEquiv`:
  $`S(\mathbb{R}) \simeq \mathbb{C}^x` is a homeomorphism.
* {forward}`TauCeti.DeligneTorus.pointsMulEquiv_mapValue`,
  {forward}`TauCeti.DeligneTorus.mapValue_diagonal`,
  {forward}`TauCeti.DeligneTorus.mapValue_weight`, {forward}`TauCeti.DeligneTorus.norm_mapValue`:
  the identification of points, the diagonal, the weight and the norm are natural in $`R`.
* {forward}`TauCeti.DeligneTorus.norm_diagonal`, {forward}`TauCeti.DeligneTorus.norm_weight`:
  $`\operatorname{Nm} \circ d` is $`r \mapsto r^2` and $`\operatorname{Nm} \circ w` is
  $`r \mapsto r^{-2}`.
* {forward}`TauCeti.DeligneTorus.weight_eq_inv_diagonal`,
  {forward}`TauCeti.DeligneTorus.weight_two`: the weight is $`r \mapsto d(r)^{-1}`; for instance
  $`w(2) = 1/2` in $`\mathbb{C}^x`.
* {forward}`TauCeti.DeligneTorus.coe_norm_real`,
  {forward}`TauCeti.DeligneTorus.norm_real_eq_one_iff`: on real points the norm is
  {name}`Complex.normSq`, and its kernel is the unit circle.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, *Hodge structures as representations of
  {forward (full := TauCeti.DeligneTorus.S)}`S`*, p. 26, displays (20)–(23).
* P. Deligne, _Travaux de Shimura_, Séminaire Bourbaki, exposé 389 (1971), §1.
-/

public section

open WithConv TauCeti.Algebra
open scoped LaurentPolynomial TensorProduct TauCeti.PointTopology

namespace TauCeti.DeligneTorus

/-- *The Deligne torus* $`S = \operatorname{Res}_{\mathbb{C}/\mathbb{R}} \mathbb{G}_m`, as its
coordinate Hopf $`\mathbb{R}`-algebra, the Weil restriction of the Laurent polynomials
$`\mathbb{C}[T, T^{-1}]`. -/
abbrev S : Type := WeilRestriction ℝ ℂ ℂ[T;T⁻¹]

variable (R : Type*) [CommRing R] [Algebra ℝ R]

/-- *The points of the Deligne torus.* For a commutative $`\mathbb{R}`-algebra {lean}`R`, the points
$`S(R)` are the units of $`\mathbb{C} \otimes_{\mathbb{R}} R`. -/
noncomputable def pointsMulEquiv : WithConv (S →ₐ[ℝ] R) ≃* (ℂ ⊗[ℝ] R)ˣ :=
  WeilRestriction.multiplicativeGroupPoints ℝ ℂ R

variable {R}

/-- The unit attached to a point of {name}`S` is the value at the coordinate $`T` of the point of
$`\mathbb{G}_m` over $`\mathbb{C} \otimes_{\mathbb{R}} R` that it classifies. -/
@[simp]
theorem coe_pointsMulEquiv (f : WithConv (S →ₐ[ℝ] R)) :
    (pointsMulEquiv R f : ℂ ⊗[ℝ] R) =
      WeilRestriction.homEquiv ℝ ℂ ℂ[T;T⁻¹] R f.ofConv (LaurentPolynomial.T 1) :=
  WeilRestriction.multiplicativeGroupPoints_apply f

/-- The point of {name}`S` attached to a unit {lean}`u` of $`\mathbb{C} \otimes_{\mathbb{R}} R`
classifies evaluation of Laurent polynomials at {lean}`u`. -/
@[simp]
theorem pointsMulEquiv_symm_apply (u : (ℂ ⊗[ℝ] R)ˣ) :
    ((pointsMulEquiv R).symm u).ofConv =
      (WeilRestriction.homEquiv ℝ ℂ ℂ[T;T⁻¹] R).symm (laurentEval u) :=
  WeilRestriction.multiplicativeGroupPoints_symm_apply u

/-- *Naturality of {name}`pointsMulEquiv` in {lean}`R`*: post-composing a point with
{lean}`h : R →ₐ[ℝ] R'` corresponds to applying $`\mathbb{C} \otimes h` to units. -/
theorem pointsMulEquiv_mapValue {R' : Type*} [CommRing R'] [Algebra ℝ R'] (h : R →ₐ[ℝ] R')
    (f : WithConv (S →ₐ[ℝ] R)) :
    pointsMulEquiv R' (AlgHom.mapValue h f) =
      Units.map (Algebra.TensorProduct.lTensor (S := ℂ) ℂ h : ℂ ⊗[ℝ] R →* ℂ ⊗[ℝ] R')
        (pointsMulEquiv R f) := by
  rw [AlgHom.mapValue_apply]
  exact WeilRestriction.multiplicativeGroupPoints_naturality h f

/-- *The real points of the Deligne torus* are $`\mathbb{C}^x`, through
$`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R} \simeq \mathbb{C}`. -/
noncomputable def realPointsMulEquiv : WithConv (S →ₐ[ℝ] ℝ) ≃* ℂˣ :=
  (pointsMulEquiv ℝ).trans (Units.mapEquiv (Algebra.TensorProduct.rid ℝ ℝ ℂ).toMulEquiv)

/-- The real point of the Deligne torus corresponding to the imaginary unit in $`\mathbb{C}^x`. Its
coordinate under this identification is given by {forward}`realPointsMulEquiv_imaginaryUnitPoint`.
-/
noncomputable def imaginaryUnitPoint : WithConv (S →ₐ[ℝ] ℝ) :=
  realPointsMulEquiv.symm (Units.mk0 Complex.I Complex.I_ne_zero)

/-- Under $`S(\mathbb{R}) \simeq \mathbb{C}^x`, the imaginary-unit point is sent to the unit $`i`.
-/
@[simp]
theorem realPointsMulEquiv_imaginaryUnitPoint :
    realPointsMulEquiv imaginaryUnitPoint = Units.mk0 Complex.I Complex.I_ne_zero :=
  realPointsMulEquiv.apply_symm_apply _

/-- The complex number attached to a real point of {name}`S` is its unit in
$`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R}`, read in
$`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R} \simeq \mathbb{C}`. -/
theorem coe_realPointsMulEquiv (f : WithConv (S →ₐ[ℝ] ℝ)) :
    (realPointsMulEquiv f : ℂ) = Algebra.TensorProduct.rid ℝ ℝ ℂ (pointsMulEquiv ℝ f) := by
  simp [realPointsMulEquiv]

/-- The real point of {name}`S` attached to $`z : \mathbb{C}^x` is the unit $`z \otimes 1` of
$`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R}`. -/
@[simp]
theorem pointsMulEquiv_realPointsMulEquiv_symm (z : ℂˣ) :
    pointsMulEquiv ℝ (realPointsMulEquiv.symm z) =
      Units.map ((Algebra.TensorProduct.rid ℝ ℝ ℂ).symm : ℂ →* ℂ ⊗[ℝ] ℝ) z := by
  ext
  simp [realPointsMulEquiv]

/-- The complex number attached to a real point of {name}`S` is its value on the coordinate $`T` of
$`\mathbb{G}_m`, read in $`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R} \simeq \mathbb{C}`. -/
theorem realPointsMulEquiv_apply (f : WithConv (S →ₐ[ℝ] ℝ)) :
    (realPointsMulEquiv f : ℂ) = Algebra.TensorProduct.rid ℝ ℝ ℂ
      (WeilRestriction.homEquiv ℝ ℂ ℂ[T;T⁻¹] ℝ f.ofConv (LaurentPolynomial.T 1)) := by
  rw [coe_realPointsMulEquiv, coe_pointsMulEquiv]

/-- *$`S(\mathbb{R}) \simeq \mathbb{C}^x` is a homeomorphism* for the point topology on
$`S(\mathbb{R})` and the units topology on $`\mathbb{C}^x`. It is the Weil restriction comparison of
point topologies followed by the identification of the points of $`\mathbb{G}_m` over $`\mathbb{C}`
with $`\mathbb{C}^x`. -/
theorem isHomeomorph_realPointsMulEquiv : IsHomeomorph realPointsMulEquiv := by
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := ℂ)
  let h := (PointTopology.isHomeomorph_ofConv.homeomorph _).trans
    ((WeilRestriction.basePointsHomeomorph ℝ ℂ ℂ[T;T⁻¹]).trans
      ((PointTopology.isHomeomorph_ofConv.homeomorph _).symm.trans
        (MultiplicativeGroup.pointsContinuousMulEquiv ℂ ℂ).toHomeomorph))
  have heq : ⇑realPointsMulEquiv = ⇑h := funext fun f => Units.ext <| by
    simp [h, realPointsMulEquiv_apply, Function.surjInv_eq, Algebra.TensorProduct.coe_rid]
  rw [heq]
  exact h.isHomeomorph

/-! ### The diagonal, the weight and the norm -/

variable (R)

/-- *The diagonal* $`d : \mathbb{G}_m \to S` on points, $`r \mapsto 1 \otimes r`. On real points it
is the inclusion $`\mathbb{R}^x \to \mathbb{C}^x`
({forward}`TauCeti.DeligneTorus.coe_realPointsMulEquiv_diagonal`). -/
noncomputable def diagonal : Rˣ →* WithConv (S →ₐ[ℝ] R) :=
  (pointsMulEquiv R).symm.toMonoidHom.comp
    (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] ℂ ⊗[ℝ] R).toMonoidHom)

/-- *The weight* $`w = d \circ \operatorname{inv} : \mathbb{G}_m \to S` on points,
$`r \mapsto 1 \otimes r^{-1}`. -/
noncomputable def weight : Rˣ →* WithConv (S →ₐ[ℝ] R) :=
  (diagonal R).comp (MulEquiv.inv Rˣ).toMonoidHom

/-- *The norm* $`\operatorname{Nm} : S \to \mathbb{G}_m` on points, the norm of
$`\mathbb{C} \otimes_{\mathbb{R}} R` over {lean}`R`. -/
noncomputable def norm : WithConv (S →ₐ[ℝ] R) →* Rˣ :=
  (NormTorus.norm ℝ ℂ R).comp (pointsMulEquiv R).toMonoidHom

variable {R}

@[simp]
theorem pointsMulEquiv_diagonal (r : Rˣ) :
    pointsMulEquiv R (diagonal R r) =
      Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] ℂ ⊗[ℝ] R).toMonoidHom r := by
  simp [diagonal]

/-- The weight is $`r \mapsto d(r)^{-1}`, which pins its sign convention. -/
theorem weight_eq_inv_diagonal (r : Rˣ) : weight R r = (diagonal R r)⁻¹ := by
  simp [weight]

/-- The weight on points is $`r \mapsto (1 \otimes r)^{-1}`. -/
@[simp]
theorem pointsMulEquiv_weight (r : Rˣ) :
    pointsMulEquiv R (weight R r) =
      (Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] ℂ ⊗[ℝ] R).toMonoidHom r)⁻¹ := by
  rw [weight_eq_inv_diagonal, map_inv (pointsMulEquiv R), pointsMulEquiv_diagonal]

theorem norm_apply (f : WithConv (S →ₐ[ℝ] R)) :
    norm R f = NormTorus.norm ℝ ℂ R (pointsMulEquiv R f) :=
  (rfl)

/-- *Naturality of the diagonal in {lean}`R`*: post-composing $`d(r)` with {lean}`h : R →ₐ[ℝ] R'` is
$`d(h(r))`. -/
theorem mapValue_diagonal {R' : Type*} [CommRing R'] [Algebra ℝ R'] (h : R →ₐ[ℝ] R')
    (r : Rˣ) : AlgHom.mapValue h (diagonal R r) = diagonal R' (Units.map (h : R →* R') r) := by
  apply (pointsMulEquiv R').injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_diagonal, pointsMulEquiv_diagonal]
  ext
  simp

/-- *Naturality of the weight in {lean}`R`*: post-composing $`w(r)` with {lean}`h : R →ₐ[ℝ] R'` is
$`w(h(r))`. -/
theorem mapValue_weight {R' : Type*} [CommRing R'] [Algebra ℝ R'] (h : R →ₐ[ℝ] R')
    (r : Rˣ) : AlgHom.mapValue h (weight R r) = weight R' (Units.map (h : R →* R') r) := by
  apply (pointsMulEquiv R').injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_weight, pointsMulEquiv_weight]
  ext
  simp

/-- *Naturality of the norm in {lean}`R`*: the norm of a point post-composed with
{lean}`h : R →ₐ[ℝ] R'` is {lean}`h` applied to its norm. -/
theorem norm_mapValue {R' : Type*} [CommRing R'] [Algebra ℝ R'] (h : R →ₐ[ℝ] R')
    (f : WithConv (S →ₐ[ℝ] R)) :
    norm R' (AlgHom.mapValue h f) = Units.map (h : R →* R') (norm R f) := by
  rw [norm_apply, pointsMulEquiv_mapValue, NormTorus.norm_unitsMap_lTensor, norm_apply]

/-- *$`\operatorname{Nm} \circ d` is the squaring map*: $`\operatorname{Nm}(d(r)) = r^2`. -/
@[simp]
theorem norm_diagonal (r : Rˣ) : norm R (diagonal R r) = r ^ 2 := by
  rw [norm_apply, pointsMulEquiv_diagonal, ← Complex.finrank_real_complex]
  exact NormTorus.norm_unitsMap_includeRight r

/-- $`\operatorname{Nm} \circ w` is $`r \mapsto r^{-2}`. -/
@[simp]
theorem norm_weight (r : Rˣ) : norm R (weight R r) = (r ^ 2)⁻¹ := by
  rw [weight_eq_inv_diagonal, map_inv (norm R), norm_diagonal]

/-- On real points the diagonal is the inclusion $`\mathbb{R}^x \to \mathbb{C}^x`. -/
@[simp]
theorem coe_realPointsMulEquiv_diagonal (r : ℝˣ) :
    (realPointsMulEquiv (diagonal ℝ r) : ℂ) = (r : ℝ) := by
  simp [realPointsMulEquiv]

/-- On real points the weight is $`r \mapsto r^{-1}`. -/
@[simp]
theorem coe_realPointsMulEquiv_weight (r : ℝˣ) :
    (realPointsMulEquiv (weight ℝ r) : ℂ) = ((r : ℝ) : ℂ)⁻¹ := by
  rw [weight_eq_inv_diagonal, map_inv realPointsMulEquiv, Units.val_inv_eq_inv_val,
    coe_realPointsMulEquiv_diagonal]

/-- $`w(2) = 1/2` in $`S(\mathbb{R}) = \mathbb{C}^x`: the weight is $`r \mapsto r^{-1}`, not
$`r \mapsto r`. -/
theorem weight_two : (realPointsMulEquiv (weight ℝ (Units.mk0 2 two_ne_zero)) : ℂ) = 1 / 2 := by
  rw [coe_realPointsMulEquiv_weight]
  norm_num

/-- On real points, read in $`\mathbb{C}`, the norm is the squared modulus
$`z \mapsto z \cdot \operatorname{conj}(z)`. -/
theorem coe_norm_real (f : WithConv (S →ₐ[ℝ] ℝ)) :
    (norm ℝ f : ℝ) = Complex.normSq (realPointsMulEquiv f) := by
  rw [norm_apply, NormTorus.coe_norm_complex, coe_realPointsMulEquiv]

/-- *The real points of the kernel of the norm are the unit circle $`U(1)`.* -/
theorem norm_real_eq_one_iff (f : WithConv (S →ₐ[ℝ] ℝ)) :
    norm ℝ f = 1 ↔ ‖(realPointsMulEquiv f : ℂ)‖ = 1 := by
  rw [norm_apply, ← NormTorus.mem_normOne, coe_realPointsMulEquiv]
  exact NormTorus.mem_normOne_complex_iff

end TauCeti.DeligneTorus
