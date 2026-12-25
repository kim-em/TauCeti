/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
public import TauCeti.NumberTheory.QuadraticOrder.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex lattices of fractional ideals of imaginary quadratic orders

Let $`D \le 0` with $`D \equiv 0, 1 \pmod 4` and $`D` not a square, let $`K = \mathbb{Q}(\sqrt{D})`,
let $`O` be the quadratic order of discriminant $`D` and let $`\iota : K \to \mathbb{C}` be the
complex embedding {name}`QuadraticAlgebra.complexEmbedding`. A fractional ideal $`\mathfrak{a}` of
$`O` gives the $`\mathbb{Z}`-submodule $`\iota(\mathfrak{a})` of $`\mathbb{C}`
({forward}`TauCeti.QuadraticOrder.complexFractionalIdeal`). The unit ideal goes to the complex order
{forward_lean (ns := TauCeti.QuadraticOrder)}`complexOrder D`
({forward (full := TauCeti.QuadraticOrder.complexFractionalIdeal_one)}`complexFractionalIdeal_one`),
the map is multiplicative
({forward (full := TauCeti.QuadraticOrder.complexFractionalIdeal_mul)}`complexFractionalIdeal_mul`),
and it turns multiplication by $`x \in K` into multiplication by $`\iota(x)`
({forward (full := TauCeti.QuadraticOrder.complexFractionalIdeal_spanSingleton_mul)}`complexFractionalIdeal_spanSingleton_mul`).

## Main definitions

* {forward}`TauCeti.QuadraticOrder.complexFractionalIdeal`: the image
  $`\iota(\mathfrak{a}) \subseteq \mathbb{C}` of a fractional ideal.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §10.
-/

public section
noncomputable section

open QuadraticAlgebra FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.QuadraticOrder

variable {D : ℤ} {hD : D % 4 = 0 ∨ D % 4 = 1} [Fact (¬ IsSquare D)]

/-- *The complex lattice of a fractional ideal.* For $`D \le 0`, the image in $`\mathbb{C}` of a
fractional ideal $`\mathfrak{a}` of the quadratic order of discriminant {lean}`D` under
{name}`QuadraticAlgebra.complexEmbedding`, as a $`\mathbb{Z}`-submodule. For invertible
$`\mathfrak{a}` and $`D < 0` it is a period lattice
({name (scope := "TauCeti.NumberTheory.BinaryQuadraticForm.PicAction")}`TauCeti.BinaryQuadraticForm.exists_periodPair_lattice_eq_complexFractionalIdeal`).
-/
def complexFractionalIdeal (hD0 : D ≤ 0)
    (I : FractionalIdeal (numberFieldOrder D hD).toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    Submodule ℤ ℂ :=
  ((I : Submodule (numberFieldOrder D hD).toSubalgebra
      (QuadraticAlgebra ℚ (D : ℚ) 0)).restrictScalars ℤ).map
    ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ).toLinearMap

/-- Definitional expansion of {name}`complexFractionalIdeal`. -/
theorem complexFractionalIdeal_def (hD0 : D ≤ 0)
    (I : FractionalIdeal (numberFieldOrder D hD).toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    complexFractionalIdeal hD0 I =
      ((I : Submodule (numberFieldOrder D hD).toSubalgebra
          (QuadraticAlgebra ℚ (D : ℚ) 0)).restrictScalars ℤ).map
        ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ).toLinearMap :=
  (rfl)

/-- The members of {lean}`complexFractionalIdeal hD0 I` are the images of the members of {lean}`I`.
-/
theorem mem_complexFractionalIdeal_iff (hD0 : D ≤ 0)
    {I : FractionalIdeal (numberFieldOrder D hD).toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)}
    {z : ℂ} :
    z ∈ complexFractionalIdeal hD0 I ↔
      ∃ x ∈ I, complexEmbedding (Int.cast_nonpos.mpr hD0) x = z := by
  simp [complexFractionalIdeal]

/-- The complex lattice of the unit ideal is the complex order {lean}`complexOrder D`. -/
@[simp] theorem complexFractionalIdeal_one (hD0 : D ≤ 0) :
    complexFractionalIdeal hD0
        (1 : FractionalIdeal (numberFieldOrder D hD).toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
      Subalgebra.toSubmodule (complexOrder D hD0 hD) := by
  ext z
  simp only [mem_complexFractionalIdeal_iff, FractionalIdeal.mem_one_iff, complexOrder_def,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_map]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, numberFieldOrder_toSubalgebra D hD ▸ w.property, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, ⟨⟨w, (numberFieldOrder_toSubalgebra D hD).symm ▸ hw⟩, rfl⟩, rfl⟩

/-- The complex lattice of a product of fractional ideals is the product of their lattices. -/
@[simp] theorem complexFractionalIdeal_mul (hD0 : D ≤ 0)
    (I J : FractionalIdeal (numberFieldOrder D hD).toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    complexFractionalIdeal hD0 (I * J) =
      complexFractionalIdeal hD0 I * complexFractionalIdeal hD0 J := by
  rw [complexFractionalIdeal, coeToSubmodule_mul, Submodule.restrictScalars_mul]
  exact Submodule.map_mul _ _ _

/-- Multiplying a fractional ideal by $`x \in K` multiplies its complex lattice by the image of
{lean}`x`. -/
theorem complexFractionalIdeal_spanSingleton_mul (hD0 : D ≤ 0) (x : QuadraticAlgebra ℚ (D : ℚ) 0)
    (I : FractionalIdeal (numberFieldOrder D hD).toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    complexFractionalIdeal hD0 (spanSingleton _ x * I) =
      (complexFractionalIdeal hD0 I).map
        (LinearMap.mulLeft ℤ (complexEmbedding (Int.cast_nonpos.mpr hD0) x)) := by
  ext z
  simp only [mem_complexFractionalIdeal_iff, mem_singleton_mul, Submodule.mem_map,
    LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (map_mul _ _ _).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, map_mul _ _ _⟩

end TauCeti.QuadraticOrder
