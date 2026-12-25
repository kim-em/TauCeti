/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.Link.Filling
public import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
import scripts.DocRoles

set_option doc.verso true

/-!
# Surgery coefficients of rational surgery on a link

Let $`\Phi i : D^2 \times S^1 \to X` be pairwise disjoint solid torus neighbourhoods of the
components $`f(i)` of a link in a Hausdorff space $`X` with
$`H_1(X; \mathbb{Z}) = H_2(X; \mathbb{Z}) = 0`, such as $`S^3` or an integral homology sphere
({name}`TauCeti.IsSolidTorusLinkNeighborhood`). _Rational surgery_ on the link with coefficients
$`r(i) \in \mathbb{Q} \cup \{\infty\}` is the Dehn filling of the link exterior
({name}`TauCeti.LinkDehnFilling`) whose $`i`-th filling slope has value $`r(i)` in the preferred
framing of the $`i`-th component (Rolfsen, _Knots and Links_, 9G). That framing is the one of the
component alone ({name}`TauCeti.IsSolidTorusNeighborhood.preferredFramedBoundaryTorus`): its
longitude is null-homologous in the complement of that component, regardless of the other
components. These slopes are {forward}`TauCeti.IsSolidTorusLinkNeighborhood.surgerySlope`, so that a
rational surgery on the link with coefficients $`r`, inside a space $`Y`, is a term of
{name}`TauCeti.LinkDehnFilling` for the link, these slopes and $`Y`.

The boundary tori are also framed by the neighbourhoods $`\Phi i` themselves. In the framing of
$`\Phi i`, the $`i`-th surgery slope has value $`r(i) - n(i)`, where $`n(i)` is the framing number
of $`\Phi i`
({forward}`TauCeti.IsSolidTorusLinkNeighborhood.value_surgerySlope_framedBoundaryTorus`). The
coefficient $`\infty` is the meridian of each component, and $`\infty`-surgery on every component
gives back the ambient space
({forward}`TauCeti.IsSolidTorusLinkNeighborhood.nonempty_linkDehnFilling_surgerySlope_infty`).

## Main definitions

* {forward}`TauCeti.IsSolidTorusLinkNeighborhood.surgerySlope`: the filling slopes of rational
  surgery on a link with given coefficients.

## Main results

* {forward}`TauCeti.IsSolidTorusLinkNeighborhood.surgerySlope_eq_iff`: the $`i`-th surgery slope is
  the slope of value $`r(i)` in the preferred framing of the $`i`-th component.
* {forward}`TauCeti.IsSolidTorusLinkNeighborhood.value_surgerySlope_framedBoundaryTorus`: its value
  in the framing of $`\Phi i` is $`r(i)` minus the framing number of $`\Phi i`.
* {forward}`TauCeti.IsSolidTorusLinkNeighborhood.surgerySlope_eq_meridian_iff`: the surgery slope is
  the meridian exactly for the coefficient $`\infty`.
* {forward}`TauCeti.IsSolidTorusLinkNeighborhood.nonempty_linkDehnFilling_surgerySlope_infty`: the
  ambient space is the $`\infty`-surgery on every component.

## References

* D. Rolfsen, _Knots and Links_, Publish or Perish (1976), Section 2E (the preferred framing of a
  knot in $`S^3`) and Chapter 9, Sections 9F and 9G (surgery on a link: the surgery coefficient of
  each component is read in its own preferred framing).
-/

public section

noncomputable section

open CategoryTheory Limits Set

open scoped OnePoint

namespace TauCeti

namespace IsSolidTorusLinkNeighborhood

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X] {f : ι → Circle → X}
  {Φ : ι → SolidTorus → X}
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))
  (h : IsSolidTorusLinkNeighborhood f Φ) (r : ι → OnePoint ℚ) (i : ι)

/-- The *surgery slopes* of rational surgery on a link with coefficients
$`r(i) \in \mathbb{Q} \cup \{\infty\}`: on the {lean}`i`-th boundary torus of the link exterior, the
slope of value {lean}`r i` in the preferred framing of the {lean}`i`-th component. For
$`r(i) = p / q` in lowest terms it is the class $`p \cdot \mu_i + q \cdot \lambda_i`, for the
meridian $`\mu_i` and the preferred longitude $`\lambda_i` of the {lean}`i`-th component. -/
def surgerySlope : Slope (h.neighborhood i).framedBoundaryTorus.H :=
  ((h.neighborhood i).preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.symm (r i)

/-- The {lean}`i`-th surgery slope is the slope of value {lean}`r i` in the preferred framing of the
{lean}`i`-th component. -/
theorem surgerySlope_eq_iff (s : Slope (h.neighborhood i).framedBoundaryTorus.H) :
    h.surgerySlope h₁ h₂ r i = s ↔
      ((h.neighborhood i).preferredFramedBoundaryTorus h₁ h₂).value s = r i := by
  rw [surgerySlope, Equiv.symm_apply_eq, FramedBoundaryTorus.slopeEquiv_apply, eq_comm]

/-- The {lean}`i`-th surgery slope has value {lean}`r i` in the preferred framing of the
{lean}`i`-th component. -/
@[simp]
theorem value_surgerySlope :
    ((h.neighborhood i).preferredFramedBoundaryTorus h₁ h₂).value (h.surgerySlope h₁ h₂ r i) =
      r i :=
  (h.surgerySlope_eq_iff h₁ h₂ r i _).1 rfl

/-- *Surgery coefficients in the framing of a solid torus neighbourhood.* In the framing of the
boundary torus by {lean}`Φ i`, the {lean}`i`-th surgery slope has value $`r(i) - n`, where $`n` is
the framing number of {lean}`Φ i`, and value $`\infty` if {lean}`r i = ∞`. -/
@[simp]
theorem value_surgerySlope_framedBoundaryTorus :
    (h.neighborhood i).framedBoundaryTorus.value (h.surgerySlope h₁ h₂ r i) =
      (r i).map (· - ((h.neighborhood i).framingNumber h₁ h₂ : ℚ)) := by
  have hr := h.value_surgerySlope h₁ h₂ r i
  rw [FramedBoundaryTorus.value_shiftLongitude] at hr
  rw [← hr]
  induction (h.neighborhood i).framedBoundaryTorus.value (h.surgerySlope h₁ h₂ r i) with
  | infty => rfl
  | coe x => simp

/-- The {lean}`i`-th surgery slope is the meridian of the {lean}`i`-th component exactly when its
coefficient is $`\infty`. -/
theorem surgerySlope_eq_meridian_iff :
    h.surgerySlope h₁ h₂ r i = (h.neighborhood i).framedBoundaryTorus.meridian ↔ r i = ∞ := by
  rw [surgerySlope_eq_iff, FramedBoundaryTorus.value_shiftLongitude,
    FramedBoundaryTorus.value_meridian, OnePoint.map_infty, eq_comm]

/-- *$`\infty`-surgery on a link is the ambient space.* The ambient space is the Dehn filling of the
link exterior along the surgery slopes of coefficient $`\infty` on every component: gluing the solid
torus neighbourhoods back by the identity. -/
theorem nonempty_linkDehnFilling_surgerySlope_infty :
    Nonempty (LinkDehnFilling h (h.surgerySlope h₁ h₂ fun _ ↦ ∞) X) := by
  have hs : h.surgerySlope h₁ h₂ (fun _ ↦ ∞) =
      fun i ↦ (h.neighborhood i).framedBoundaryTorus.meridian :=
    funext fun i ↦ (h.surgerySlope_eq_meridian_iff h₁ h₂ _ i).2 rfl
  rw [hs]
  exact ⟨h.meridianDehnFilling⟩

end IsSolidTorusLinkNeighborhood

end TauCeti
