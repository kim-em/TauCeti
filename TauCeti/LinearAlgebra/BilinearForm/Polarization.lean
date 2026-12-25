/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import scripts.DocRoles

set_option doc.verso true

/-!
# Half-skew and polarization identities for bilinear maps

For an alternating bilinear map $`\omega` with $`2` invertible, halving $`\omega` gives a bilinear
map whose skew part $`\tfrac{1}{2} \cdot \omega - (\tfrac{1}{2} \cdot \omega)^T` recovers $`\omega`
itself ({forward}`LinearMap.IsAlt.invOf_two_smul_sub_flip`).

For a general bilinear map $`B` with $`2` invertible, half of its skew part $`\omega = B - B^T` and
its quadratic diagonal $`q(x) = \tfrac{1}{2} \cdot B(x, x)` satisfy the coboundary relation
$`\tfrac{1}{2} \cdot \omega(x, y) + q(x + y) = B(x, y) + q(x) + q(y)`
({forward}`LinearMap.BilinMap.polarization_cocycle`).

A pairing $`B : X \times Y \to C` gives such a $`B` on $`W = X \times Y`, its *polarized form*
$`((x, y), (x', y')) \mapsto B x y'` ({forward}`LinearMap.polarizedForm`). Its skew part
$`((x, y), (x', y')) \mapsto B x y' - B x' y` is alternating, and it is the symplectic form of $`W`
for which $`X` and $`Y` are complementary Lagrangians when $`B` is a perfect pairing; the polarized
form is the bilinear map of the polarized coordinates of the Heisenberg group of $`W`.

## Main definitions

* {forward}`LinearMap.polarizedForm`: the bilinear map $`((x, y), (x', y')) \mapsto B x y'` on
  $`X \times Y` of a pairing $`B : X \times Y \to C`.

## Main results

* {forward}`LinearMap.IsAlt.invOf_two_smul_sub_flip`:
  $`\tfrac{1}{2} \cdot \omega - (\tfrac{1}{2} \cdot \omega)^T = \omega` for alternating $`\omega`
  when $`2` is invertible.
* {forward}`LinearMap.BilinMap.polarization_cocycle`:
  $`\tfrac{1}{2} \cdot (B - B^T)(x, y) + q(x + y) = B(x, y) + q(x) + q(y)` for
  $`q(x) = \tfrac{1}{2} \cdot B(x, x)` when $`2` is invertible.
* {forward}`LinearMap.isAlt_polarizedForm_sub_flip`: the skew part of a polarized form is
  alternating.
* {forward}`LinearMap.separatingLeft_polarizedForm_sub_flip`: the skew part of the polarized form of
  a nondegenerate pairing is left-separating.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), I.§3.
* S. Kudla, _Notes on the local theta correspondence_ (1996), I.2, for polarized coordinates.
-/

public section

namespace LinearMap.IsAlt

variable {R W C : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
  [AddCommGroup C] [Module R C]

/-- *The skew part of the half-form $`\omega / 2` is {lean}`ω` itself*: for an alternating bilinear
map {lean}`ω` with $`2` invertible,
$`\tfrac{1}{2} \cdot \omega - (\tfrac{1}{2} \cdot \omega)^T = \omega`. -/
@[simp]
theorem invOf_two_smul_sub_flip [Invertible (2 : R)] {ω : LinearMap.BilinMap R W C}
    (hω : ω.IsAlt) :
    ⅟(2 : R) • ω - (⅟(2 : R) • ω).flip = ω := by
  ext w v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply, ← hω.neg w v,
    smul_neg, sub_neg_eq_add, invOf_two_smul_add_invOf_two_smul]

end LinearMap.IsAlt

namespace LinearMap.BilinMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- *The polarization cocycle identity.* For a bilinear map {lean}`B` with $`2` invertible, half of
its skew part and its quadratic diagonal satisfy the coboundary relation
$`(\omega x y)/2 + q(x+y) = B x y + q x + q y`, where $`\omega = B - B^T` and $`q(x) = B(x, x) / 2`.

Only the additive monoid structure of the source is needed: expanding {lean}`B (x + y) (x + y)` by
biadditivity ({name}`LinearMap.map_add`) lets the skew part cancel the mixed term {lean}`B y x`,
leaving both diagonal terms {lean}`B x x` and {lean}`B y y` and combining the two copies of
{lean}`B x y`. Subtraction is used only in the target. -/
theorem polarization_cocycle (B : LinearMap.BilinMap R M N) [Invertible (2 : R)] (x y : M) :
    (⅟(2 : R) • (B - B.flip)) x y + ⅟(2 : R) • B (x + y) (x + y)
      = B x y + ⅟(2 : R) • B x x + ⅟(2 : R) • B y y := by
  have hstep : (⅟(2 : R) • (B - B.flip)) x y = ⅟(2 : R) • (B x y - B y x) := by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply]
  have hdiag : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    simp only [map_add, LinearMap.add_apply]
    abel
  have hinner : B x y - B y x + (B x x + B x y + B y x + B y y)
      = (2 : R) • B x y + B x x + B y y := by
    rw [two_smul]
    abel
  rw [hstep, hdiag, ← smul_add, hinner]
  simp only [smul_add, invOf_smul_smul]

end LinearMap.BilinMap

namespace LinearMap

variable {R X Y C : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

section AddCommMonoid

variable [AddCommMonoid C] [Module R C]

/-- The *polarized form* of a pairing $`B : X \times Y \to C`: the bilinear map
$`((x, y), (x', y')) \mapsto B x y'` on $`X \times Y`. Its skew part
$`((x, y), (x', y')) \mapsto B x y' - B x' y` is alternating, and is the symplectic form of the
polarization $`X \times Y` when {lean}`B` is a perfect pairing. -/
def polarizedForm (B : X →ₗ[R] Y →ₗ[R] C) : LinearMap.BilinMap R (X × Y) C :=
  B.compl₁₂ (LinearMap.fst R X Y) (LinearMap.snd R X Y)

@[simp]
theorem polarizedForm_apply (B : X →ₗ[R] Y →ₗ[R] C) (w v : X × Y) :
    B.polarizedForm w v = B w.1 v.2 :=
  (rfl)

end AddCommMonoid

/-- The skew part $`((x, y), (x', y')) \mapsto B x y' - B x' y` of a polarized form is alternating.
-/
theorem isAlt_polarizedForm_sub_flip [AddCommGroup C] [Module R C] (B : X →ₗ[R] Y →ₗ[R] C) :
    (B.polarizedForm - B.polarizedForm.flip).IsAlt := fun w ↦ by
  simp

/-- The skew part $`((x, y), (x', y')) \mapsto B x y' - B x' y` of the polarized form of a
nondegenerate pairing is left-separating: {lean}`X` and {lean}`Y` are complementary Lagrangians of a
nondegenerate symplectic form. -/
theorem separatingLeft_polarizedForm_sub_flip [AddCommGroup C] [Module R C]
    {B : X →ₗ[R] Y →ₗ[R] C} (hB : B.Nondegenerate) :
    (B.polarizedForm - B.polarizedForm.flip).SeparatingLeft := fun v hv ↦
  Prod.ext (hB.1 _ fun y ↦ by simpa using hv (0, y)) (hB.2 _ fun x ↦ by simpa using hv (x, 0))

end LinearMap
