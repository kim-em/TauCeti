/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Algebra.Quaternion.NormForm

import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic subalgebra of a quaternion algebra

Let {forward_lean}`E = QuadraticAlgebra R a b`, with $`\omega^2 = a + b \omega`, and
$`B = \mathbb{H}[R,a,b,c]`, with $`i^2 = a + b i` and $`j^2 = c`. Sending $`\omega` to $`i` embeds
$`E` in $`B`. The embedding is injective, commutes with the conjugations, carries the norm of $`E`
to the reduced norm of $`B`, and satisfies $`j \alpha = \sigma(\alpha) j` for $`\alpha \in E`, where
$`\sigma` is the conjugation of $`E`.

## Main definitions

* {forward}`TauCeti.QuaternionAlgebra.ofQuadraticAlgebra`: the embedding the $`R`-algebra
  homomorphism from $`E` to $`B`, $`\omega \mapsto i`.

## Main results

* {forward}`TauCeti.QuaternionAlgebra.ofQuadraticAlgebra_injective`: the embedding is injective.
* {forward}`TauCeti.QuaternionAlgebra.star_ofQuadraticAlgebra`: it commutes with the conjugations.
* {forward}`TauCeti.QuaternionAlgebra.normForm_ofQuadraticAlgebra`: the reduced norm restricts to
  the norm of $`E`.
* {forward}`TauCeti.QuaternionAlgebra.j_mul_ofQuadraticAlgebra`: $`j \alpha = \sigma(\alpha) j`.
* {forward}`TauCeti.QuaternionAlgebra.ofQuadraticAlgebra_mul_comm_of_star_eq`: an element of $`E`
  fixed by $`\sigma` is central in $`B`.

## References

* J. Voight, _Quaternion Algebras_, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 2.
-/

public section

open scoped Quaternion

namespace TauCeti

namespace QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {R : Type*} [CommRing R] {a b : R} (c : R)

/-- The embedding of the quadratic algebra $`R[\omega]`, $`\omega^2 = a + b \omega`, into
$`\mathbb{H}[R,a,b,c]` sending $`\omega` to $`i`. -/
def ofQuadraticAlgebra : QuadraticAlgebra R a b →ₐ[R] ℍ[R,a,b,c] :=
  QuadraticAlgebra.lift ⟨⟨0, 1, 0, 0⟩, by ext <;> simp⟩

theorem ofQuadraticAlgebra_apply (z : QuadraticAlgebra R a b) :
    ofQuadraticAlgebra c z = ⟨z.re, z.im, 0, 0⟩ := by
  ext <;> simp [ofQuadraticAlgebra, QuadraticAlgebra.lift_apply_apply]

@[simp]
theorem re_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).re = z.re := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imI_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imI = z.im := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imJ_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imJ = 0 := by
  rw [ofQuadraticAlgebra_apply]

@[simp]
theorem imK_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (ofQuadraticAlgebra c z).imK = 0 := by
  rw [ofQuadraticAlgebra_apply]

/-- The embedding of $`R[\omega]` into $`\mathbb{H}[R,a,b,c]` is injective. -/
theorem ofQuadraticAlgebra_injective :
    Function.Injective (ofQuadraticAlgebra (a := a) (b := b) c) := fun z w h => by
  have hre := congrArg re h
  have him := congrArg imI h
  simp only [re_ofQuadraticAlgebra, imI_ofQuadraticAlgebra] at hre him
  ext <;> assumption

/-- The embedding commutes with the conjugations of $`R[\omega]` and $`\mathbb{H}[R,a,b,c]`. -/
@[simp]
theorem star_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    star (ofQuadraticAlgebra c z) = ofQuadraticAlgebra c (star z) := by
  ext <;> simp

/-- The reduced norm of $`\mathbb{H}[R,a,b,c]` restricts to the norm of $`R[\omega]`. -/
@[simp]
theorem normForm_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    normForm a b c (ofQuadraticAlgebra c z) = z.norm := by
  simp only [normForm_apply_coordinates, QuadraticAlgebra.norm_def, re_ofQuadraticAlgebra,
    imI_ofQuadraticAlgebra, imJ_ofQuadraticAlgebra, imK_ofQuadraticAlgebra]
  ring

/-- $`j \alpha = \sigma(\alpha) j` for $`\alpha` in the quadratic subalgebra. -/
theorem j_mul_ofQuadraticAlgebra (z : QuadraticAlgebra R a b) :
    (⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) * ofQuadraticAlgebra c z =
      ofQuadraticAlgebra c (star z) * ⟨0, 0, 1, 0⟩ := by
  ext <;> simp

/-- An element of $`R[\omega]` fixed by the conjugation is central in $`\mathbb{H}[R,a,b,c]`. -/
theorem ofQuadraticAlgebra_mul_comm_of_star_eq {z : QuadraticAlgebra R a b} (hz : star z = z)
    (x : ℍ[R,a,b,c]) : ofQuadraticAlgebra c z * x = x * ofQuadraticAlgebra c z := by
  have h1 := congrArg QuadraticAlgebra.re hz
  have h2 := congrArg QuadraticAlgebra.im hz
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h1 h2
  ext <;>
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_ofQuadraticAlgebra, imI_ofQuadraticAlgebra,
      imJ_ofQuadraticAlgebra, imK_ofQuadraticAlgebra]
  · ring
  · ring
  · linear_combination (-x.imJ) * h1 - a * x.imK * h2
  · linear_combination x.imK * h1 - x.imJ * h2

/-- The images of a unit of $`R[\omega]` and of its inverse cancel in $`\mathbb{H}[R,a,b,c]`. -/
@[simp]
theorem ofQuadraticAlgebra_units_mul_inv (u : (QuadraticAlgebra R a b)ˣ) :
    ofQuadraticAlgebra c (u : QuadraticAlgebra R a b) * ofQuadraticAlgebra c ↑u⁻¹ = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

/-- The images of the inverse of a unit of $`R[\omega]` and of the unit cancel in
$`\mathbb{H}[R,a,b,c]`. -/
@[simp]
theorem ofQuadraticAlgebra_units_inv_mul (u : (QuadraticAlgebra R a b)ˣ) :
    ofQuadraticAlgebra c ↑u⁻¹ * ofQuadraticAlgebra c (u : QuadraticAlgebra R a b) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

end QuaternionAlgebra

end TauCeti
