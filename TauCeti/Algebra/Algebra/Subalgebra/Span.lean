/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Spans over a subalgebra

A subalgebra $`S` of a commutative algebra $`A` acts on $`A` by multiplication, so a subset of $`A`
spans an $`S`-submodule of $`A`. For a unit $`\delta` of $`A`, the $`S`-span of $`\delta` is
$`\delta S`: an element $`x` lies in it exactly when $`\delta^{-1} x \in S`. For instance, for the
integral adeles {forward_lean}`Ô` of a number field and a finite idele $`\delta`, the fractional
ideal $`\delta \hat{O}` consists of the adeles $`x` with $`\delta^{-1} x` integral.

## Main results

* {forward}`Subalgebra.mem_span_singleton_iff_inv_mul_mem`:
  $`x \in S \cdot \delta \leftrightarrow \delta^{-1} x \in S` for a unit $`\delta`.
* {forward}`Subalgebra.restrictScalars_span_singleton`: the underlying $`R`-submodule of
  $`S \cdot x` is $`x S`.
-/

public section

namespace Subalgebra

open scoped Pointwise

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Restricting the {lean}`S`-span of {lean}`x` to {lean}`R` gives the pointwise translate of
{lean}`S` by {lean}`x`. -/
theorem restrictScalars_span_singleton (S : Subalgebra R A) (x : A) :
    (Submodule.span S {x}).restrictScalars R = x • S.toSubmodule := by
  rw [← Submodule.smul_one_eq_span, ← restrictScalars_one]
  ext
  simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists]

/-- For a unit {lean}`δ` of a commutative algebra {lean}`A` and a subalgebra {lean}`S`, an element
{lean}`x` lies in the {lean}`S`-span of {lean}`δ` exactly when $`\delta^{-1} x \in S`. -/
theorem mem_span_singleton_iff_inv_mul_mem (S : Subalgebra R A) (δ : Aˣ) {x : A} :
    x ∈ Submodule.span S {(δ : A)} ↔ ↑δ⁻¹ * x ∈ S := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp [smul_def, ← mul_assoc, mul_comm _ (c : A)]
  · intro h
    exact ⟨⟨_, h⟩, by simp [smul_def, mul_comm, ← mul_assoc]⟩

end Subalgebra
