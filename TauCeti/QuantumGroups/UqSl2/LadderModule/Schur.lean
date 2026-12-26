/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.RingTheory.Semisimple.Schur

import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur scalars for signed ladder modules

At a generic parameter $`q`, the signed ladder modules $`L_m^{\varepsilon}` of $`U_q(sl_2)` are
simple, pairwise non-isomorphic for distinct $`(m, \varepsilon)`, and have one-dimensional
endomorphism algebras over $`\mathbb{C}`. This file packages Schur's lemma into a uniform scalar
extraction {forward (full := TauCeti.UqSl2.LadderModule.schurScalar)}`LadderModule.schurScalar` on
arbitrary {forward_lean (ns := TauCeti.UqSl2.LadderModule)}`UqSl2 q`-linear maps
from $`L_m^{\varepsilon}` to $`L_n^{\delta}` as the $`v_0`-coordinate of $`f v_0`.

Every intertwiner $`f`, a $`U_q(sl_2)`-linear map from $`L_m^{\varepsilon}` to $`L_n^{\delta}`,
satisfies
$`f(\operatorname{vec}(q, m, \varepsilon, j)) = \operatorname{schurScalar}(f) \cdot \operatorname{vec}(q, n, \delta, j)`
for every $`j : \mathbb{Z}`
({forward (full := TauCeti.UqSl2.LadderModule.apply_vec_eq_schurScalar_smul)}`apply_vec_eq_schurScalar_smul`),
so {forward (full := TauCeti.UqSl2.LadderModule.schurScalar)}`schurScalar` is multiplicative under
composition ({forward (full := TauCeti.UqSl2.LadderModule.schurScalar_comp)}`schurScalar_comp`) and
agrees on endomorphisms with {name}`TauCeti.endAlgEquivSelfOfIsSimpleModule`
({forward (full := TauCeti.UqSl2.LadderModule.endAlgEquivSelfOfIsSimpleModule_eq_schurScalar)}`endAlgEquivSelfOfIsSimpleModule_eq_schurScalar`).

## References

* C. Kassel, _Quantum Groups_, Graduate Texts in Mathematics 155, Section VI.3.
-/

public noncomputable section

namespace TauCeti.UqSl2.LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m n : ℕ} {ε δ : ℤˣ}

/-- At a generic parameter, any {lean}`UqSl2 q`-linear map between signed ladder modules with
different highest weights or signs vanishes. -/
theorem hom_eq_zero_of_ne (hq : IsGenericQuantumParameter q) (h : m ≠ n ∨ ε ≠ δ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : f = 0 := by
  have := isSimpleModule (m := m) (ε := ε) hq
  have := isSimpleModule (m := n) (ε := δ) hq
  exact hom_eq_zero_of_isEmpty_linearEquiv (isEmpty_linearEquiv_of_ne hq h) f

/-- The scalar attached to a {lean}`UqSl2 q`-linear map $`L_m^{\varepsilon} \to L_n^{\delta}`,
extracted as the $`v_0` coordinate of the image of $`v_0`. -/
def schurScalar (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : ℂ :=
  (basis q n δ).repr (f (vec q m ε 0)) 0

/-- The zero intertwiner has Schur scalar zero. -/
@[simp] theorem schurScalar_zero :
    schurScalar (0 : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) = 0 := by
  simp [schurScalar]

/-- {name}`schurScalar` is additive. -/
@[simp] theorem schurScalar_add (f g : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (f + g) = schurScalar f + schurScalar g := by simp [schurScalar]

/-- {name}`schurScalar` commutes with negation. -/
@[simp] theorem schurScalar_neg (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (-f) = -schurScalar f := by simp [schurScalar]

/-- {name}`schurScalar` commutes with subtraction. -/
@[simp] theorem schurScalar_sub (f g : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (f - g) = schurScalar f - schurScalar g := by simp [schurScalar]

/-- {name}`schurScalar` is $`\mathbb{C}`-linear. -/
@[simp] theorem schurScalar_smul (c : ℂ) (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (c • f) = c * schurScalar f := by simp [schurScalar]

/-- {name}`schurScalar` commutes with finite sums. -/
theorem schurScalar_sum {ι : Type*} (s : Finset ι)
    (f : ι → LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (∑ i ∈ s, f i) = ∑ i ∈ s, schurScalar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- If {name}`f` sends $`v_0` to $`c \cdot v_0`, then {lean}`schurScalar f = c`. -/
theorem schurScalar_eq_of_apply_vec_zero
    {f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ} {c : ℂ}
    (hf : f (vec q m ε 0) = c • vec q n δ 0) : schurScalar f = c := by
  simp [schurScalar, hf]

/-- The identity endomorphism has Schur scalar $`1`. -/
@[simp] theorem schurScalar_id :
    schurScalar (LinearMap.id : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q m ε) = 1 :=
  schurScalar_eq_of_apply_vec_zero (by simp)

/-- On a simple signed ladder module, {name}`TauCeti.endAlgEquivSelfOfIsSimpleModule` evaluates to
{name}`schurScalar`. -/
@[simp] theorem endAlgEquivSelfOfIsSimpleModule_eq_schurScalar
    [IsSimpleModule (UqSl2 q) (LadderModule q m ε)]
    (f : Module.End (UqSl2 q) (LadderModule q m ε)) :
    endAlgEquivSelfOfIsSimpleModule (k := ℂ) f = schurScalar f :=
  (schurScalar_eq_of_apply_vec_zero
    ((endAlgEquivSelfOfIsSimpleModule_smul f (vec q m ε 0)).symm)).symm

/-- At a generic parameter, every {lean}`UqSl2 q`-endomorphism of $`L_m^{\varepsilon}` acts as
scalar multiplication by its {name}`schurScalar`. -/
theorem apply_eq_schurScalar_smul (hq : IsGenericQuantumParameter q)
    (f : Module.End (UqSl2 q) (LadderModule q m ε)) (x : LadderModule q m ε) :
    f x = schurScalar f • x := by
  have := isSimpleModule (m := m) (ε := ε) hq
  rw [← endAlgEquivSelfOfIsSimpleModule_eq_schurScalar, endAlgEquivSelfOfIsSimpleModule_smul]

/-- At a generic parameter, {name}`schurScalar` vanishes between inequivalent signed ladder modules.
-/
theorem schurScalar_eq_zero_of_ne (hq : IsGenericQuantumParameter q) (h : m ≠ n ∨ ε ≠ δ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) : schurScalar f = 0 := by
  rw [hom_eq_zero_of_ne hq h f, schurScalar_zero]

/-- At a generic parameter, any {lean}`UqSl2 q`-linear map $`L_m^{\varepsilon} \to L_n^{\delta}`
sends every ladder vector $`v_j` to $`\operatorname{schurScalar}(f) \cdot v_j`. -/
theorem apply_vec_eq_schurScalar_smul (hq : IsGenericQuantumParameter q)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) (j : ℤ) :
    f (vec q m ε j) = schurScalar f • vec q n δ j := by
  by_cases hmn : m = n ∧ ε = δ
  · rcases hmn with ⟨rfl, rfl⟩; exact apply_eq_schurScalar_smul hq f (vec q m ε j)
  · rw [hom_eq_zero_of_ne hq (by tauto) f, schurScalar_zero, LinearMap.zero_apply, zero_smul]

/-- {name}`schurScalar` is multiplicative under composition of {lean}`UqSl2 q`-linear maps between
arbitrary signed ladder modules. -/
@[simp] theorem schurScalar_comp (hq : IsGenericQuantumParameter q) {p : ℕ} {ζ : ℤˣ}
    (g : LadderModule q n δ →ₗ[UqSl2 q] LadderModule q p ζ)
    (f : LadderModule q m ε →ₗ[UqSl2 q] LadderModule q n δ) :
    schurScalar (g.comp f) = schurScalar g * schurScalar f := by
  refine schurScalar_eq_of_apply_vec_zero ?_
  rw [LinearMap.comp_apply, apply_vec_eq_schurScalar_smul hq f 0, LinearMap.map_smul_of_tower,
    apply_vec_eq_schurScalar_smul hq g 0, smul_smul, mul_comm]

end TauCeti.UqSl2.LadderModule
