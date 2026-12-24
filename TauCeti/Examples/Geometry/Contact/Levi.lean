/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Standard
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the sign and the nondegeneracy of the Levi form on $`\mathbb{R}^3`

The Levi form of a $`C^1` distribution $`D` is $`L_D(U, V) = -[U, V] \bmod D`
({name}`TauCeti.distributionLeviForm`). Its sign is the one for which a one-form $`\alpha` with
kernel $`D` carries $`L_D` to the restriction of $`d\alpha` to $`D`
({name}`TauCeti.SmoothForm.liftQ_distributionLeviForm_kerDistribution`), and a hyperplane field is a
contact structure when $`L_D` is nondegenerate ({name}`TauCeti.IsContactDistribution`). This file
tests both conventions on two plane fields of
$`\mathbb{R}^3 = \mathbb{R} \times \mathbb{R} \times \mathbb{R}`, with coordinates $`(x, y, z)`.

* *The standard contact structure.* Let $`\alpha = dz - x dy` ({name}`TauCeti.standardContactForm`),
  with kernel $`\xi` ({name}`TauCeti.standardContactDistribution`). The frame $`U = \partial_x`,
  $`V = \partial_y + x \partial_z` of $`\xi` has $`[U, V] = \partial_z`
  ({name}`TauCeti.lieBracket_standardContactFrame`), so $`L_\xi(U, V) = -\partial_z \bmod \xi`
  ({name}`TauCeti.distributionLeviForm_standardContactDistribution_apply`). The form $`\alpha` takes
  the value $`\alpha(-\partial_z) = -1` on this class, and $`d\alpha = -dx \wedge dy` gives
  $`d\alpha(U, V) = -1`
  ({forward (full := TauCeti.Examples.ContactLevi.mextDeriv_standardContactForm_apply_frame)}`mextDeriv_standardContactForm_apply_frame`),
  so the two sides of the general comparison agree here
  ({forward (full := TauCeti.Examples.ContactLevi.standardContactForm_apply_eq_mextDeriv_apply_frame)}`standardContactForm_apply_eq_mextDeriv_apply_frame`).
  With the opposite sign convention $`+[U, V] \bmod \xi`, the form $`\alpha` would see
  $`\alpha([U, V]) = 1 = -d\alpha(U, V)`
  ({forward (full := TauCeti.Examples.ContactLevi.standardContactForm_apply_mlieBracket_frame)}`standardContactForm_apply_mlieBracket_frame`),
  that is, the restriction of $`-d\alpha` to $`\xi`.
* *An involutive plane field.* The coordinate planes
  $`D = \operatorname{span}(\partial_x, \partial_y)`
  ({forward (full := TauCeti.Examples.ContactLevi.coordinatePlane)}`coordinatePlane`) form a smooth
  distribution of rank $`2 = \dim \mathbb{R}^3 - 1` whose planes are proper subspaces
  ({forward (full := TauCeti.Examples.ContactLevi.isContMDiffDistribution_coordinatePlane)}`isContMDiffDistribution_coordinatePlane`,
  {forward (full := TauCeti.Examples.ContactLevi.coordinatePlane_ne_top)}`coordinatePlane_ne_top`),
  so $`D` is a hyperplane field, exactly as $`\xi` is. But $`D` is involutive, so its Levi form
  vanishes
  ({forward (full := TauCeti.Examples.ContactLevi.distributionLeviForm_coordinatePlane)}`distributionLeviForm_coordinatePlane`),
  and $`u \mapsto L_D(u, \cdot)` is the zero map on a plane, not an isomorphism
  ({forward (full := TauCeti.Examples.ContactLevi.not_bijective_distributionLeviForm_coordinatePlane)}`not_bijective_distributionLeviForm_coordinatePlane`).
  Hence $`D` is not a contact structure
  ({forward (full := TauCeti.Examples.ContactLevi.not_isContactDistribution_coordinatePlane)}`not_isContactDistribution_coordinatePlane`):
  having rank $`\dim M - 1` does not make a hyperplane field contact.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 1.1 (contact structures as maximally non-integrable hyperplane fields) and
  Example 2.1.3 (the standard contact structure on $`\mathbb{R}^3`).
-/

public section

noncomputable section

open Function Module VectorField
open scoped Manifold ContDiff

namespace TauCeti.Examples.ContactLevi

/-! ### The standard contact structure -/

/-- *The exterior derivative of $`dz - x dy` on the contact frame.* At $`p = (x, y, z)`,
$`d\alpha = -dx \wedge dy` takes the value $`d\alpha_p(\partial_x, \partial_y + x \partial_z) = -1`.
-/
theorem mextDeriv_standardContactForm_apply_frame (p : ℝ × ℝ × ℝ) :
    mextDeriv standardContactForm.val p ![((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 1, p.1) : ℝ × ℝ × ℝ)] =
      -1 :=
  -- The tangent spaces of `ℝ³` are `ℝ³` itself, by definition, so the general formula for `dα`
  -- applies to these vectors of `ℝ³`.
  (mextDeriv_standardContactForm_apply p _ _).trans (by norm_num)

/-- *The form $`dz - x dy` on its Levi form.* The Levi form of $`\xi = \ker \alpha`,
$`\alpha = dz - x dy`, sends the frame $`\partial_x`, $`\partial_y + x \partial_z` of $`\xi` to the
class of $`-\partial_z = (0, 0, -1)`
({name}`TauCeti.distributionLeviForm_standardContactDistribution_apply`), and
$`\alpha(-\partial_z) = -1` is the value $`d\alpha(\partial_x, \partial_y + x \partial_z)`, computed
from $`d\alpha = -dx \wedge dy`. -/
theorem standardContactForm_apply_eq_mextDeriv_apply_frame (p : ℝ × ℝ × ℝ) :
    standardContactForm.val p ![((0, 0, -1) : ℝ × ℝ × ℝ)] =
      mextDeriv standardContactForm.val p
        ![((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 1, p.1) : ℝ × ℝ × ℝ)] := by
  rw [mextDeriv_standardContactForm_apply_frame]
  -- As above, `(0, 0, -1)` is a tangent vector of `ℝ³` by definition.
  exact (standardContactForm_apply p _).trans (by norm_num)

/-- *The opposite sign convention.* The Lie bracket of the frame fields $`\partial_x` and
$`\partial_y + x \partial_z` of $`\ker (dz - x dy)` is $`\partial_z`, the Reeb field of
$`\alpha = dz - x dy`, so
$`\alpha([\partial_x, \partial_y + x \partial_z]) = 1 = -d\alpha(\partial_x, \partial_y + x \partial_z)`.
A Levi form defined as $`+[U, V] \bmod \xi` would therefore be carried by $`\alpha` to the
restriction of $`-d\alpha` to $`\xi`, not of $`d\alpha`. -/
theorem standardContactForm_apply_mlieBracket_frame (p : ℝ × ℝ × ℝ) :
    standardContactForm.val p ![mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun _ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)) (fun q ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ)) p] =
      -mextDeriv standardContactForm.val p
        ![((1, 0, 0) : ℝ × ℝ × ℝ), ((0, 1, p.1) : ℝ × ℝ × ℝ)] := by
  have hbracket : mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun _ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)) (fun q ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ)) p =
        standardReebField p :=
    ((congrFun mlieBracket_eq_lieBracket p).trans (lieBracket_standardContactFrame p)).trans
      (standardReebField_apply p).symm
  rw [hbracket, standardContactForm_apply_standardReebField,
    mextDeriv_standardContactForm_apply_frame, neg_neg]

/-! ### The involutive plane field $`\operatorname{span}(\partial_x, \partial_y)` -/

/-- The coordinate plane $`\operatorname{span}(\partial_x, \partial_y)` of $`\mathbb{R}^3`, the
kernel of $`dz`. Taken at every point, it is an involutive plane field
({forward}`distributionLeviForm_coordinatePlane`). -/
def coordinatePlane : Submodule ℝ (ℝ × ℝ × ℝ) :=
  Submodule.span ℝ {(1, 0, 0), (0, 1, 0)}

/-- A vector $`(a, b, c)` lies in the coordinate plane
$`\operatorname{span}(\partial_x, \partial_y)` exactly when $`c = 0`. -/
@[simp]
theorem mem_coordinatePlane {v : ℝ × ℝ × ℝ} : v ∈ coordinatePlane ↔ v.2.2 = 0 := by
  refine Submodule.mem_span_pair.trans ⟨?_, fun hv ↦ ⟨v.1, v.2.1, ?_⟩⟩
  · rintro ⟨a, b, rfl⟩
    simp
  · ext <;> simp [hv]

/-- The coordinate plane $`\operatorname{span}(\partial_x, \partial_y)` is a proper subspace of
$`\mathbb{R}^3`. -/
theorem coordinatePlane_ne_top : coordinatePlane ≠ ⊤ := fun h ↦ by
  simpa using (h ▸ Submodule.mem_top : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ coordinatePlane)

/-- The coordinate plane $`\operatorname{span}(\partial_x, \partial_y)` has dimension
$`2 = \dim \mathbb{R}^3 - 1`. -/
theorem finrank_coordinatePlane :
    finrank ℝ coordinatePlane = finrank ℝ (ℝ × ℝ × ℝ) - 1 := by
  have hli : LinearIndependent ℝ ![((1, 0, 0) : ℝ × ℝ × ℝ), (0, 1, 0)] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add, Prod.mk_eq_zero] at hst
    exact ⟨hst.1, hst.2.1⟩
  rw [coordinatePlane, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli]
  simp

variable (n : ℕ∞ω)

/-- The coordinate planes $`\operatorname{span}(\partial_x, \partial_y)` form a $`C^n` distribution
on $`\mathbb{R}^3` of rank $`2 = \dim \mathbb{R}^3 - 1`, the rank of a contact structure. -/
theorem isContMDiffDistribution_coordinatePlane :
    IsContMDiffDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) n (finrank ℝ (ℝ × ℝ × ℝ) - 1)
      (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) :=
  finrank_coordinatePlane ▸ isContMDiffDistribution_const coordinatePlane

/-- The Levi form of the involutive plane field $`\operatorname{span}(\partial_x, \partial_y)` on
$`\mathbb{R}^3` vanishes at every point. -/
theorem distributionLeviForm_coordinatePlane (p : ℝ × ℝ × ℝ) :
    distributionLeviForm (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) p = 0 :=
  (isInvolutiveDistribution_const
    coordinatePlane.isClosed_of_finiteDimensional).distributionLeviForm_eq_zero p

/-- The Levi form of the plane field $`\operatorname{span}(\partial_x, \partial_y)` on
$`\mathbb{R}^3` is degenerate at every point: the map $`u \mapsto L_D(u, \cdot)` is zero on the
plane $`D`, so it is not an isomorphism onto $`\operatorname{Hom}(D, T \mathbb{R}^3 / D)`. -/
theorem not_bijective_distributionLeviForm_coordinatePlane (p : ℝ × ℝ × ℝ) :
    ¬Bijective
      (distributionLeviForm (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) p) := by
  intro h
  rw [distributionLeviForm_coordinatePlane] at h
  -- The zero map sends `∂_x` and `0` to the same bilinear map, the zero map.
  have hx := h.injective (a₁ := ⟨((1, 0, 0) : ℝ × ℝ × ℝ), mem_coordinatePlane.mpr rfl⟩)
    (a₂ := ⟨((0, 0, 0) : ℝ × ℝ × ℝ), mem_coordinatePlane.mpr rfl⟩) rfl
  exact one_ne_zero (congrArg Prod.fst (congrArg Subtype.val hx))

/-- *Rank does not make a hyperplane field contact.* The plane field
$`\operatorname{span}(\partial_x, \partial_y)` on $`\mathbb{R}^3` is a smooth distribution of rank
$`\dim \mathbb{R}^3 - 1` by proper subspaces, but it is not a contact structure, since its Levi form
is degenerate. -/
theorem not_isContactDistribution_coordinatePlane :
    ¬IsContactDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) n (fun _ : ℝ × ℝ × ℝ ↦ coordinatePlane) :=
  fun h ↦ not_bijective_distributionLeviForm_coordinatePlane 0 (h.bijective_distributionLeviForm 0)

end TauCeti.Examples.ContactLevi
