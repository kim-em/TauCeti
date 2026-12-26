/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# Descending retractions of $`\operatorname{SL}(n, \mathbb{k})` onto $`\operatorname{SU}(n)` to
$`\operatorname{PSL}(n, \mathbb{k})`

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, every central element of
$`\operatorname{SL}(n, \mathbb{k})` is a unitary scalar matrix, so two matrices of
$`\operatorname{SL}(n, \mathbb{k})` with the same class in
$`\operatorname{PSL}(n, \mathbb{k}) = \operatorname{SL}(n, \mathbb{k}) / Z` differ by left
multiplication by a central element of $`\operatorname{SU}(n)`. Hence a retraction
$`r : \operatorname{SL}(n, \mathbb{k}) \to \operatorname{SU}(n)` which commutes with left
multiplication by these central elements induces a retraction of
$`\operatorname{PSL}(n, \mathbb{k})` onto the projective special unitary group
$`\operatorname{PSU}(n)`, the image of $`\operatorname{SU}(n)`
({forward}`Matrix.ProjectiveSpecialLinearGroup.descendRetraction`). Likewise a strong deformation
retraction of $`\operatorname{SL}(n, \mathbb{k})` onto $`\operatorname{SU}(n)` commuting with the
center descends to a strong deformation retraction of $`\operatorname{PSL}(n, \mathbb{k})` onto
$`\operatorname{PSU}(n)` ({forward}`Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel`); its
end commutes with the center as well
({forward}`Matrix.SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel`). Continuity of the
descended deformation holds because
$`\operatorname{SL}(n, \mathbb{k}) \to \operatorname{PSL}(n, \mathbb{k})` is an open quotient map,
so that its product with the unit interval is again a quotient map.

## Main definitions

* {forward}`Matrix.ProjectiveSpecialLinearGroup.descendRetraction`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel`: the retraction and the
  deformation retraction of $`\operatorname{PSL}(n, \mathbb{k})` onto $`\operatorname{PSU}(n)`
  induced by a retraction or a deformation retraction of $`\operatorname{SL}(n, \mathbb{k})` onto
  $`\operatorname{SU}(n)` commuting with the center.

## Main results

* {forward}`Matrix.SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel`: the end of a deformation
  retraction of $`\operatorname{SL}(n, \mathbb{k})` onto $`\operatorname{SU}(n)` commuting with the
  center commutes with the center.
* {forward}`Matrix.SpecialLinearGroup.retraction_toSL_of_homotopyRel`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.descendRetraction_toPSL`: the end of a deformation
  retraction of $`\operatorname{SL}(n, \mathbb{k})` onto $`\operatorname{SU}(n)` fixes
  $`\operatorname{SU}(n)`, and the descent of a retraction fixing $`\operatorname{SU}(n)` fixes
  $`\operatorname{PSU}(n)`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.descendRetraction_mk`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel_mk`: the descended maps are
  induced by the maps of $`\operatorname{SL}(n, \mathbb{k})`.
-/

public section

noncomputable section

open scoped unitInterval ContinuousMap

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.specialUnitaryGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Two matrices of $`\operatorname{SL}(n, \mathbb{k})` with the same class in
$`\operatorname{PSL}(n, \mathbb{k})` differ by left multiplication by a special unitary matrix which
is central in $`\operatorname{SL}(n, \mathbb{k})`. -/
private theorem exists_toSL_mul_eq {g g' : SpecialLinearGroup n 𝕜}
    (h : (g : ProjectiveSpecialLinearGroup n 𝕜) = g') :
    ∃ k : specialUnitaryGroup n 𝕜, toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) ∧
      g' = toSL k * g := by
  have hc := QuotientGroup.eq.mp h
  obtain ⟨k, hk⟩ := center_le_range_toSL hc
  refine ⟨k, hk ▸ hc, ?_⟩
  rw [hk, ← Subgroup.mem_center_iff.mp hc g, mul_inv_cancel_left]

/-- A homotopy relative to $`\operatorname{SU}(n)` from the identity of
$`\operatorname{SL}(n, \mathbb{k})` to a retraction {lean}`r` onto $`\operatorname{SU}(n)`, which
commutes with left multiplication by the central elements of $`\operatorname{SL}(n, \mathbb{k})`,
forces {lean}`r` to commute with them too: {lean}`r` is the end of the homotopy. -/
theorem _root_.Matrix.SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel
    {r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜)}
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g))
    (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜)
    (hk : toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜)) :
    r (toSL k * g) = k * r g :=
  toSL_injective <| by
    have h := hF 1 k g hk
    rw [F.apply_one, F.apply_one] at h
    rw [map_mul toSL]
    exact h

/-- The end {lean}`r` of a homotopy relative to $`\operatorname{SU}(n)` from the identity of
$`\operatorname{SL}(n, \mathbb{k})` to {lean}`r` fixes $`\operatorname{SU}(n)`. -/
theorem _root_.Matrix.SpecialLinearGroup.retraction_toSL_of_homotopyRel
    {r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜)}
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (k : specialUnitaryGroup n 𝕜) :
    r (toSL k) = k :=
  toSL_injective (F.fst_eq_snd (Set.mem_range_self k)).symm

/-- *Descent of retractions of $`\operatorname{SL}(n, \mathbb{k})` onto $`\operatorname{SU}(n)`.* A
retraction $`r : \operatorname{SL}(n, \mathbb{k}) \to \operatorname{SU}(n)` which commutes with left
multiplication by the central elements of $`\operatorname{SL}(n, \mathbb{k})` induces a retraction
$`\operatorname{PSL}(n, \mathbb{k}) \to \operatorname{PSU}(n)`: the class of $`g` goes to the class
of $`r(g)`. -/
def descendRetraction (r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜))
    (hr : ∀ (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → r (toSL k * g) = k * r g) :
    C(ProjectiveSpecialLinearGroup n 𝕜, (toPSL : specialUnitaryGroup n 𝕜 →* _).range) where
  toFun := Quotient.lift (fun g => toPSL.rangeRestrict (r g))
    fun g g' h => by
      obtain ⟨k, hk, rfl⟩ := exists_toSL_mul_eq (Quotient.sound h)
      have hk' : toPSL.rangeRestrict k = 1 := Subtype.ext <| by
        rw [MonoidHom.coe_rangeRestrict, OneMemClass.coe_one, ← MonoidHom.mem_ker, ker_toPSL]
        exact hk
      rw [hr k g hk, map_mul, hk', one_mul]
  continuous_toFun := Continuous.quotient_lift
    ((continuous_toPSL.comp r.continuous).subtype_mk _) _

/-- The descended retraction sends the class of {lean}`g` to the class of {lean}`r g`. -/
@[simp]
theorem descendRetraction_mk (r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜))
    (hr : ∀ (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → r (toSL k * g) = k * r g)
    (g : SpecialLinearGroup n 𝕜) :
    descendRetraction r hr (g : ProjectiveSpecialLinearGroup n 𝕜) = toPSL.rangeRestrict (r g) :=
  (rfl)

/-- The descended retraction fixes $`\operatorname{PSU}(n)` when {lean}`r` fixes
$`\operatorname{SU}(n)`. -/
theorem descendRetraction_toPSL (r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜))
    (hr : ∀ (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → r (toSL k * g) = k * r g)
    (hr' : ∀ k : specialUnitaryGroup n 𝕜, r (toSL k) = k) (k : specialUnitaryGroup n 𝕜) :
    descendRetraction r hr (toPSL k) = toPSL.rangeRestrict k := by
  rw [toPSL_apply, descendRetraction_mk, hr']

variable {r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜)}

/-- The deformation of $`\operatorname{PSL}(n, \mathbb{k})` induced by a deformation {lean}`F` of
$`\operatorname{SL}(n, \mathbb{k})` which commutes with the center; it is well defined because the
center consists of unitary scalars. -/
private def descendHomotopyAux
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g)) :
    C(I × ProjectiveSpecialLinearGroup n 𝕜, ProjectiveSpecialLinearGroup n 𝕜) where
  toFun p := Quotient.lift
    (fun g => ((F (p.1, g) : SpecialLinearGroup n 𝕜) : ProjectiveSpecialLinearGroup n 𝕜))
    (fun g g' h => by
      obtain ⟨k, hk, rfl⟩ := exists_toSL_mul_eq (Quotient.sound h)
      rw [hF p.1 k g hk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hk, one_mul])
    p.2
  -- `I × SL(n, 𝕜) → I × PSL(n, 𝕜)` is an open quotient map, and composed with it this map is the
  -- class of `F`.
  continuous_toFun :=
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp
      (QuotientGroup.continuous_mk.comp F.continuous)

private theorem descendHomotopyAux_mk
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g))
    (t : I) (g : SpecialLinearGroup n 𝕜) :
    descendHomotopyAux F hF (t, (g : ProjectiveSpecialLinearGroup n 𝕜)) =
      (F (t, g) : SpecialLinearGroup n 𝕜) :=
  (rfl)

/-- *Descent of deformation retractions of $`\operatorname{SL}(n, \mathbb{k})` onto
$`\operatorname{SU}(n)`.* A homotopy relative to $`\operatorname{SU}(n)` from the identity of
$`\operatorname{SL}(n, \mathbb{k})` to a retraction
$`r : \operatorname{SL}(n, \mathbb{k}) \to \operatorname{SU}(n)`, which commutes with left
multiplication by the central elements of $`\operatorname{SL}(n, \mathbb{k})`, induces a homotopy
relative to $`\operatorname{PSU}(n)` from the identity of $`\operatorname{PSL}(n, \mathbb{k})` to
the descended retraction $`\operatorname{PSL}(n, \mathbb{k}) \to \operatorname{PSU}(n)`. -/
def descendHomotopyRel
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g)) :
    (ContinuousMap.id (ProjectiveSpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C((toPSL : specialUnitaryGroup n 𝕜 →* _).range, ProjectiveSpecialLinearGroup n 𝕜)).comp
          (descendRetraction r (SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel F hF)))
      ((toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range) where
  toFun := descendHomotopyAux F hF
  continuous_toFun := (descendHomotopyAux F hF).continuous
  map_zero_left x := by
    induction x using QuotientGroup.induction_on with | H g => _
    rw [descendHomotopyAux_mk, F.apply_zero, ContinuousMap.id_apply, ContinuousMap.id_apply]
  map_one_left x := by
    induction x using QuotientGroup.induction_on with | H g => _
    rw [descendHomotopyAux_mk, F.apply_one]
    simp
  prop' t := by
    rintro _ ⟨k, rfl⟩
    simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, toPSL_apply]
    rw [descendHomotopyAux_mk, F.eq_fst t (Set.mem_range_self k), ContinuousMap.id_apply]

/-- The descended homotopy of $`\operatorname{PSL}(n, \mathbb{k})` is induced by the homotopy of
$`\operatorname{SL}(n, \mathbb{k})`. -/
@[simp]
theorem descendHomotopyRel_mk
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g))
    (t : I) (g : SpecialLinearGroup n 𝕜) :
    descendHomotopyRel F hF (t, (g : ProjectiveSpecialLinearGroup n 𝕜)) =
      (F (t, g) : SpecialLinearGroup n 𝕜) :=
  descendHomotopyAux_mk F hF t g

end Matrix.ProjectiveSpecialLinearGroup
