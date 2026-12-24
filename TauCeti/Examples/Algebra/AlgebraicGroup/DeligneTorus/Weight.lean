/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Weight
import scripts.DocRoles

set_option doc.verso true

/-!
# A weight decomposition along irrational lines

On $`V = \mathbb{Q}^2`, the real line $`\mathbb{R} \cdot (1, \sqrt{2})` of
$`\mathbb{R} \otimes_{\mathbb{Q}} V` contains no nonzero rational vector, so it is not the scalar
extension of a $`\mathbb{Q}`-subspace of $`V`. By the rational weight criterion, a representation of
the Deligne torus on $`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^2` with this line as one of its
weight components has a weight cocharacter that is not defined over $`\mathbb{Q}`. This file proves
only this conditional statement: it does not construct a representation of $`S` with such a weight
component.

## Main results

* {forward}`TauCeti.DeligneTorus.not_exists_baseChange_eq_span_singleton_sqrtTwoVector`: the line
  $`\mathbb{R} \cdot (1, \sqrt{2})` is not the scalar extension of a $`\mathbb{Q}`-subspace of
  $`\mathbb{Q}^2`.
* {forward}`TauCeti.DeligneTorus.not_exists_weightComodule_eq_of_weightComponent_eq_span`: a
  representation of $`S` with this line as a weight component has a weight not defined over
  $`\mathbb{Q}`.

## TODO

* Construct a concrete non-example: the representation $`h` of $`S` on
  $`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^2` acting trivially on
  $`\mathbb{R} \cdot (1, \sqrt{2})` and through the norm $`z \mapsto z \cdot \operatorname{conj}(z)`
  on $`\mathbb{R} \cdot (1, -\sqrt{2})`, and show that its part of weight $`0` is
  $`\mathbb{R} \cdot (1, \sqrt{2})`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, _Homomorphisms
  $`S \to \operatorname{GL}(V)`_, p. 26.
-/

public section

open scoped LaurentPolynomial TensorProduct

namespace TauCeti.DeligneTorus

/-- The vector $`(1, \sqrt{2}) = 1 \otimes e_0 + \sqrt{2} \otimes e_1` of
$`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^2`. -/
noncomputable def sqrtTwoVector : ℝ ⊗[ℚ] (Fin 2 → ℚ) :=
  (1 : ℝ) ⊗ₜ Pi.single 0 1 + (√2 : ℝ) ⊗ₜ Pi.single 1 1

/-- *The line $`\mathbb{R} \cdot (1, \sqrt{2})` is not defined over $`\mathbb{Q}`*: it is not the
scalar extension of any $`\mathbb{Q}`-subspace of $`\mathbb{Q}^2`, since it contains no nonzero
rational vector. -/
theorem not_exists_baseChange_eq_span_singleton_sqrtTwoVector :
    ¬ ∃ U : Submodule ℚ (Fin 2 → ℚ), U.baseChange ℝ = Submodule.span ℝ {sqrtTwoVector} := by
  rintro ⟨U, hU⟩
  -- the coordinates of `(1, √2)`, through `ℝ ⊗[ℚ] ℚ² → ℝ²`
  have hcoord : TensorProduct.piScalarRightHom ℚ ℝ ℝ (Fin 2) sqrtTwoVector = ![1, √2] := by
    ext i
    fin_cases i <;> simp [sqrtTwoVector]
  -- `U` is not zero, because the line is not
  have hU0 : U ≠ ⊥ := by
    rintro rfl
    have h := Submodule.mem_span_singleton_self (R := ℝ) sqrtTwoVector
    rw [← hU, Submodule.baseChange_bot, Submodule.mem_bot] at h
    simpa [h] using congrFun hcoord 0
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  -- a nonzero rational vector `u` of `U` lies on the line: `u = t • (1, √2)`
  have hmem : (1 : ℝ) ⊗ₜ[ℚ] u ∈ Submodule.span ℝ {sqrtTwoVector} :=
    hU ▸ Submodule.tmul_mem_baseChange_of_mem 1 hu
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have h := congrArg (TensorProduct.piScalarRightHom ℚ ℝ ℝ (Fin 2)) ht
  rw [map_smul, hcoord, TensorProduct.piScalarRightHom_tmul] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one,
    Rat.smul_def] at h0 h1
  -- so `√2 = u₁ / u₀` would be rational
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0, eq_comm, Rat.cast_eq_zero] at h0
    rw [ht0, zero_mul, eq_comm, Rat.cast_eq_zero] at h1
    exact hu0 (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
  exact irrational_sqrt_two ⟨u 1 / u 0, by
    rw [Rat.cast_div, ← h1, ← h0, mul_div_cancel_left₀ _ ht0]⟩

/-- *A weight along an irrational line is not defined over $`\mathbb{Q}`.* If a representation of
the Deligne torus on $`\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{Q}^2` has the line
$`\mathbb{R} \cdot (1, \sqrt{2})` as its part of some weight {lean}`n`, then its weight cocharacter
is not the scalar extension of a representation of $`\mathbb{G}_m` on $`\mathbb{Q}^2`. -/
theorem not_exists_weightComodule_eq_of_weightComponent_eq_span
    (ρ : Comodule ℝ S (ℝ ⊗[ℚ] (Fin 2 → ℚ))) {n : ℤ}
    (hn : weightComponent (ℝ ⊗[ℚ] (Fin 2 → ℚ)) n = Submodule.span ℝ {sqrtTwoVector}) :
    ¬ ∃ c : Comodule ℚ ℚ[T;T⁻¹] (Fin 2 → ℚ),
      weightComodule (ℝ ⊗[ℚ] (Fin 2 → ℚ)) = Comodule.addMonoidAlgebraBaseChange ℝ c := by
  rw [exists_weightComodule_eq_iff_forall]
  intro h
  obtain ⟨U, hU⟩ := h n
  exact not_exists_baseChange_eq_span_singleton_sqrtTwoVector ⟨U, hU.trans hn⟩

end TauCeti.DeligneTorus
