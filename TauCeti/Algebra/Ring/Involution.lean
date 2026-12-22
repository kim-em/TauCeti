/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert's Theorem 90 for an involution of a commutative ring

Let $`\tau` be an involutive ring endomorphism of a commutative ring $`R` that moves some element.
If $`\tau(x) \cdot x = 1`, then $`x \cdot \tau(y) = y` for some nonzero $`y`; over a field this says
$`x = y / \tau y`. This is the elementary form of Hilbert's Theorem 90 for a quadratic extension,
with explicit witnesses: $`y = 1 + x`, or $`y = d - \tau d` when $`x = -1` and $`\tau d \ne d`.

The units $`c` with $`\tau(c) \cdot c = 1` form a subgroup of $`R^x`, the norm-one units. For the
conjugation of a quadratic extension $`E/F` this is the norm-one torus $`E^1`. If $`u` is a norm-one
unit and $`1 + u` is the value of a unit $`w`, then $`u = w / \sigma w`. This is an explicit witness
for Hilbert's Theorem 90.

## Main definitions

* {forward}`TauCeti.normOneSubgroup`: the subgroup $`\{c \in R^\times \mid \sigma(c) \cdot c = 1\}`
  for a ring endomorphism $`\sigma`.

## Main results

* {forward}`TauCeti.exists_add_mul_apply_ne_zero`: if a map $`\tau : R \to R` fixes $`1` and moves
  some element $`d`, then for every $`x` there exists $`z` with $`z + x \cdot \tau(z) \ne 0`.
* {forward}`TauCeti.exists_ne_zero_mul_apply_eq_of_apply_mul_self_eq_one`: if
  $`\tau(x) \cdot x = 1`, then $`x \cdot \tau(y) = y` for some $`y \ne 0`.
* {forward}`Units.div_map_eq_of_apply_mul_self_eq_one`: if $`\sigma(u) \cdot u = 1` and the unit
  $`w` has the value $`1 + u`, then $`w / \sigma w = u`.

## References

* S. Lang, _Algebra_, third edition, Chapter VI, Theorem 6.3.
* Z. Yun and W. Zhang, _Shtukas and the Taylor expansion of L-functions (II)_, Ann. of Math. (2)
  189 (2019), appendix A.3.3, p. 524, {url}`https://math.mit.edu/~zyun/GZW_ramified_published.pdf`.
-/

public section

namespace TauCeti

/-- If a map $`\tau : R \to R` fixes $`1` and moves some element {lean}`d`, then for any $`x : R`
there exists $`z : R` with $`z + x \cdot \tau(z) \ne 0`. -/
theorem exists_add_mul_apply_ne_zero {R : Type*} [Ring R] {τ : R → R} (hτ1 : τ 1 = 1) {d : R}
    (hd : τ d ≠ d) (x : R) : ∃ z : R, z + x * τ z ≠ 0 := by
  by_cases hx₁ : x = -1
  · exact ⟨d, by simpa [hx₁, sub_eq_add_neg] using sub_ne_zero.mpr hd.symm⟩
  · exact ⟨1, fun h ↦ hx₁ (eq_neg_of_add_eq_zero_right (by simpa [hτ1] using h))⟩

variable {R : Type*} [CommRing R]

/-- *Hilbert's Theorem 90 for an involution.* Let {lean}`τ` be an involutive ring endomorphism of a
commutative ring {lean}`R` that moves some element {lean}`d`. If {lean}`τ x * x = 1`, then
$`x \cdot \tau(y) = y` for some nonzero $`y`; over a field this says $`x = y / \tau y`. One can take
$`y = 1 + x`, or $`y = d - \tau d` when $`x = -1`. -/
theorem exists_ne_zero_mul_apply_eq_of_apply_mul_self_eq_one {τ : R →+* R}
    (hτ : ∀ z, τ (τ z) = z) {d : R} (hd : τ d ≠ d) {x : R} (hx : τ x * x = 1) :
    ∃ y ≠ 0, x * τ y = y := by
  obtain ⟨z, hz⟩ := exists_add_mul_apply_ne_zero (map_one τ) hd x
  refine ⟨z + x * τ z, hz, ?_⟩
  rw [map_add, map_mul, hτ]
  linear_combination z * hx

section NormOne

variable {S : Type*} [CommSemiring S]

/-- The *norm-one units* {lean}`{c : Sˣ | σ c * c = 1}` of a commutative semiring with an
endomorphism {lean}`σ`, as the kernel of {lean}`fun c : Sˣ => σ c * c`. For the conjugation of a
quadratic extension $`E/F` this is the norm-one torus $`E^1`. -/
def normOneSubgroup (σ : S →+* S) : Subgroup Sˣ :=
  (Units.map (σ : S →* S) * MonoidHom.id Sˣ).ker

/-- A unit lies in {lean}`normOneSubgroup σ` exactly when {lean}`σ c * c = 1`. -/
@[simp]
theorem mem_normOneSubgroup {σ : S →+* S} {c : Sˣ} : c ∈ normOneSubgroup σ ↔ σ c * c = 1 := by
  simp [normOneSubgroup, Units.ext_iff]

/-- For a ring endomorphism {lean}`σ`, a unit {lean}`u` with {lean}`σ u * u = 1`, and a unit
{lean}`w` with value $`1 + u`, the quotient $`w / \sigma w` equals {lean}`u`. -/
theorem _root_.Units.div_map_eq_of_apply_mul_self_eq_one {S : Type*} [Semiring S] (u : Sˣ)
    (σ : S →+* S) (hu : σ u * u = 1) (w : Sˣ) (hw : (w : S) = 1 + u) :
    w / Units.map (σ : S →* S) w = u := by
  have hu' : (u : S) * σ u = 1 := by rw [← Units.inv_eq_of_mul_eq_one_left hu, Units.mul_inv]
  rw [div_eq_iff_eq_mul, Units.ext_iff]
  simp [hw, mul_add, hu', add_comm]

end NormOne

end TauCeti
