/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant vector fields on a torus

For a finite family of positive periods $`p(i)`, the torus
$`T^n = \prod_i \operatorname{AddCircle}(p(i))` is a smooth manifold modelled on the product
({name}`ModelWithCorners.pi`) over $`\iota` of copies of the model {name}`modelWithCornersSelf` of
$`\mathbb{R}`, and its tangent space at every point is $`\iota \to \mathbb{R}`.
A real vector $`v : \iota \to \mathbb{R}` is therefore a tangent vector at every point, and this
file makes the constant choice $`x \mapsto v` a smooth vector field
({forward}`TauCeti.torusConstVectorField` applied to $`p` and $`v`). For unit periods and $`v` equal
to {name}`Pi.single` at $`i` with value $`1` it is the coordinate field $`\partial_{x_i}`.

The covering map $`(\iota \to \mathbb{R}) \to T^n`, $`t \mapsto ([t i])_i`, has derivative the
identity at every point, so it sends the constant field $`v` of $`\iota \to \mathbb{R}` to the
constant field $`v` of the torus. Since it is a surjective analytic local diffeomorphism, this shows
that the constant field is analytic ({forward}`TauCeti.contMDiff_torusConstVectorField`).

The integral curves of the constant field are the linear translation orbits $`t \mapsto x + [t v]`
({forward}`TauCeti.isMIntegralCurve_torusConstVectorField`), the trajectories of the translation
diffeotopy
{name (scope := "TauCeti.Geometry.Diffeomorphism.Diffeotopy.Torus")}`TauCeti.torusTranslationDiffeotopy`.
So $`v` is the generator of the translations of the torus along $`v`.

## Main definitions

* {forward}`TauCeti.torusConstVectorField` applied to $`p` and $`v`: the constant vector field $`v`
  on the torus, as a smooth section of its tangent bundle.

## Main results

* {forward}`TauCeti.torusConstVectorField_apply`: its value at every point is $`v`.
* {forward}`TauCeti.contMDiff_torusConstVectorField`: it is a $`C^n` section for every $`n`,
  including analytic.
* {forward}`TauCeti.isMIntegralCurve_torusConstVectorField`: its integral curves are the translation
  orbits $`t \mapsto x + [t v]`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 8 (vector fields on the torus) and Chapter 9
  (integral curves).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] (p : ι → ℝ) [∀ i, Fact (0 < p i)] (v : ι → ℝ)

/-- The constant section $`x \mapsto v` of the tangent bundle of the torus
{lean}`∀ i, AddCircle (p i)` is $`C^n` for every {lean}`n`, including analytic. -/
theorem contMDiff_torusConstVectorField {n : ℕ∞ω} :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).tangent n
      (fun x ↦ (⟨x, v⟩ : TangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (∀ i, AddCircle (p i)))) := by
  -- The covering map `t ↦ ([t i])ᵢ` is a surjective analytic local diffeomorphism with derivative
  -- the identity of `ι → ℝ`.
  have hsurj : Surjective fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i)) :=
    Surjective.piMap fun _ ↦ QuotientAddGroup.mk_surjective
  -- Through the covering map, the field is the lifted derivative `t ↦ ([t], dπ_t v)`.
  rw [← (AddCircle.isLocalDiffeomorph_coe_pi p ω).contMDiff_comp_iff hsurj le_top]
  refine (contMDiffOn_univ.1 (((AddCircle.contMDiff_coe_pi p ω).contMDiffOn (s := Set.univ)
    ).contMDiffOn_totalSpaceMk_mfderiv_apply (m := n) le_top isOpen_univ v)).congr fun t ↦ ?_
  rw [comp_apply, AddCircle.mfderiv_coe_pi]
  -- Both sides are `⟨[t], v⟩`, the identity map applied to `v` being `v` by definition.
  rfl

/-- The *constant vector field* {lean}`v` on the torus {lean}`∀ i, AddCircle (p i)`, a smooth
section of its tangent bundle. Each tangent space of the torus is $`\iota \to \mathbb{R}`, read in
the product charts, and the field takes the value {lean}`v` at every point. For unit periods and
$`v` equal to {name}`Pi.single` at $`i` with value $`1` it is the coordinate field
$`\partial_{x_i}`. -/
def torusConstVectorField :
    Cₛ^∞⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ); ι → ℝ,
      TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (M := ∀ i, AddCircle (p i))⟯ :=
  ⟨fun _ ↦ v, contMDiff_torusConstVectorField p v⟩

/-- The constant vector field takes the value {lean}`v` at every point. -/
@[simp]
theorem torusConstVectorField_apply (x : ∀ i, AddCircle (p i)) : torusConstVectorField p v x = v :=
  (rfl)

/-- The integral curves of the constant vector field {lean}`v` are the translation orbits
$`t \mapsto x + [t v]`, defined for all time. -/
theorem isMIntegralCurve_torusConstVectorField (x : ∀ i, AddCircle (p i)) :
    IsMIntegralCurve (fun t : ℝ ↦ x + fun i ↦ ((t * v i : ℝ) : AddCircle (p i)))
      (torusConstVectorField p v) := fun t ↦
  -- The velocity `v` of the translation orbit is the value of the field.
  (AddCircle.hasMFDerivAt_pi_add_coe_mul v x t).congr_mfderiv
    (ContinuousLinearMap.smulRight_one_eq_toSpanSingleton (R₁ := ℝ) (x := v)).symm

end TauCeti
