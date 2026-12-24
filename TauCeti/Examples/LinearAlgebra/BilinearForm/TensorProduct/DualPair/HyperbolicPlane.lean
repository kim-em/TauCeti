/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct.DualPair
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.TensorProduct.Congr
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic plane over $`\mathbb{F}_3` and mutual centralizers of the dual pair

Over a nondiscrete local field, the images of $`O(V)` and $`\operatorname{Sp}(W)` in the isometry
group of $`V \otimes W` are each other's full centralizers. This file checks that the local-field
hypothesis is needed. Let $`V = \mathbb{F}_3^2` with the hyperbolic form
$`b(x, y) = x_0 y_1 + x_1 y_0` ({forward}`TauCeti.DualPairExamples.hyperbolicF3`) and $`s` the swap
of the two coordinates ({forward}`TauCeti.DualPairExamples.swapF3`), which interchanges the
isotropic basis vectors.

* $`O(V) = \{\pm 1, \pm s\}`: an automorphism $`g` is an isometry of $`b` exactly when $`g = c` or
  $`g = c s` for some $`c` with $`c^2 = 1`
  ({forward}`TauCeti.DualPairExamples.mem_isometryGroup_hyperbolicF3_iff`).
* So $`s` centralizes $`O(V)` ({forward}`TauCeti.DualPairExamples.commute_swapF3`). For every form
  $`\omega` on every $`W`, $`s \otimes 1` is an isometry of $`b \otimes \omega`
  ({forward}`TauCeti.DualPairExamples.congr_swapF3_refl_mem_isometryGroup_tmul`) commuting with the
  image $`g \otimes 1` of every $`g \in O(V)`
  ({forward}`TauCeti.DualPairExamples.commute_congr_swapF3_refl`).
* But $`s \otimes 1` is not $`1 \otimes h` for any automorphism $`h` of a nonzero $`W`
  ({forward}`TauCeti.DualPairExamples.congr_swapF3_refl_ne`): the centralizer of the image of
  $`O(V)` is larger than the image of $`\operatorname{Sp}(W)`.

## References

* S. Kudla, _Notes on the local theta correspondence_ (1996), II.1.
-/

public section

open TensorProduct
open LinearMap (BilinForm)

namespace TauCeti.DualPairExamples

/-- The hyperbolic form $`b(x, y) = x_0 y_1 + x_1 y_0` on $`\mathbb{F}_3^2`. -/
noncomputable def hyperbolicF3 : BilinForm (ZMod 3) (Fin 2 → ZMod 3) :=
  Matrix.toBilin' !![0, 1; 1, 0]

/-- The hyperbolic form in coordinates. -/
@[simp]
theorem hyperbolicF3_apply (x y : Fin 2 → ZMod 3) :
    hyperbolicF3 x y = x 0 * y 1 + x 1 * y 0 := by
  simp [hyperbolicF3, Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The swap $`s (x_0, x_1) = (x_1, x_0)` of the two coordinates of $`\mathbb{F}_3^2`. -/
noncomputable def swapF3 : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
  LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) (Equiv.swap 0 1)

/-- The swap in coordinates. -/
@[simp]
theorem swapF3_apply (x : Fin 2 → ZMod 3) (i : Fin 2) :
    swapF3 x i = x (Equiv.swap 0 1 i) := by
  simp [swapF3, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- An automorphism of $`\mathbb{F}_3^2` is determined by the images of the two basis vectors. -/
private theorem apply_eq_of_basis (g : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3))
    (x : Fin 2 → ZMod 3) :
    g x = x 0 • g (Pi.single 0 1) + x 1 • g (Pi.single 1 1) := by
  conv_lhs => rw [show x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 by
    ext i; fin_cases i <;> simp]
  rw [map_add, map_smul, map_smul]

/-- The images {lean}`a`, {lean}`d` of the isotropic basis vectors under an isometry satisfy
$`b(a, a) = b(d, d) = 0` and $`b(a, d) = 1`; over $`\mathbb{F}_3` this forces
$`(a, d) = (c e_0, c e_1)` or $`(c e_1, c e_0)` with $`c^2 = 1`. -/
private theorem isometry_basis_cases :
    ∀ a d : Fin 2 → ZMod 3, a 0 * a 1 + a 1 * a 0 = 0 → d 0 * d 1 + d 1 * d 0 = 0 →
      a 0 * d 1 + a 1 * d 0 = 1 → ∃ c : ZMod 3, c ^ 2 = 1 ∧
        ((a = ![c, 0] ∧ d = ![0, c]) ∨ (a = ![0, c] ∧ d = ![c, 0])) := by
  decide

/-- *The orthogonal group of the hyperbolic plane over $`\mathbb{F}_3`* is $`\{\pm 1, \pm s\}`: an
automorphism is an isometry exactly when it is $`c` or $`c s` for some $`c` with $`c^2 = 1`. -/
theorem mem_isometryGroup_hyperbolicF3_iff
    (g : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3)) :
    g ∈ hyperbolicF3.isometryGroup ↔ ∃ c : ZMod 3, c ^ 2 = 1 ∧
      ((∀ x, g x = c • x) ∨ ∀ x, g x = c • swapF3 x) := by
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc, hgc⟩ ↦ LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ ?_⟩
  · have h := fun i j ↦ LinearMap.mem_isometryGroup_iff.mp hg (Pi.single i 1) (Pi.single j 1)
    simp only [hyperbolicF3_apply] at h
    obtain ⟨c, hc, hcases⟩ := isometry_basis_cases _ _ (by simpa using h 0 0)
      (by simpa using h 1 1) (by simpa using h 0 1)
    refine ⟨c, hc, hcases.imp (fun ⟨ha, hd⟩ x ↦ ?_) (fun ⟨ha, hd⟩ x ↦ ?_)⟩ <;>
    · rw [apply_eq_of_basis, ha, hd]
      ext i
      fin_cases i <;> simp [mul_comm]
  · have hc' : c * c = 1 := by rw [← sq, hc]
    rcases hgc with hgc | hgc <;>
    · simp only [hgc, hyperbolicF3_apply, swapF3_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      linear_combination (x 0 * y 1 + x 1 * y 0) * hc'

/-- The swap is an isometry of the hyperbolic form. -/
theorem swapF3_mem_isometryGroup : swapF3 ∈ hyperbolicF3.isometryGroup :=
  (mem_isometryGroup_hyperbolicF3_iff _).mpr ⟨1, by norm_num, Or.inr fun x ↦ by simp⟩

/-- The swap centralizes $`O(V)`: it commutes with every isometry of the hyperbolic form. -/
theorem commute_swapF3 {g : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3)}
    (hg : g ∈ hyperbolicF3.isometryGroup) : Commute swapF3 g := by
  obtain ⟨c, -, hgc⟩ := (mem_isometryGroup_hyperbolicF3_iff g).mp hg
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [mul_apply_eq_comp]
  rcases hgc with hgc | hgc <;> simp [hgc, map_smul]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]

/-- For every form {lean}`ω` on {lean}`W`, $`s \otimes 1` is an isometry of $`b \otimes \omega`. -/
theorem congr_swapF3_refl_mem_isometryGroup_tmul (ω : BilinForm (ZMod 3) W) :
    TensorProduct.congr swapF3 (LinearEquiv.refl _ W) ∈ (hyperbolicF3.tmul ω).isometryGroup :=
  LinearMap.BilinForm.congr_mem_isometryGroup_tmul _ ω swapF3_mem_isometryGroup (one_mem _)

/-- *$`s \otimes 1` centralizes the image of $`O(V)`*: it commutes with $`g \otimes 1` for every
$`g \in O(V)`. -/
theorem commute_congr_swapF3_refl {g : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3)}
    (hg : g ∈ hyperbolicF3.isometryGroup) :
    Commute (TensorProduct.congr swapF3 (LinearEquiv.refl _ W))
      (TensorProduct.congr g (LinearEquiv.refl _ W)) := by
  have h := (commute_swapF3 hg).eq
  unfold Commute SemiconjBy
  rw [← LinearEquiv.one_eq_refl, ← TensorProduct.congr_mul, ← TensorProduct.congr_mul, h]

/-- *$`s \otimes 1` is not in the image of $`\operatorname{Sp}(W)`.* For a nonzero {lean}`W`,
$`s \otimes 1 \ne 1 \otimes h` for every automorphism {lean}`h` of {lean}`W`: on $`\mathbb{F}_3^2`
the centralizer of the image of $`O(V)` is larger than the image of the symplectic factor. -/
theorem congr_swapF3_refl_ne [Nontrivial W] (h : W ≃ₗ[ZMod 3] W) :
    TensorProduct.congr swapF3 (LinearEquiv.refl _ W) ≠
      TensorProduct.congr (LinearEquiv.refl _ (Fin 2 → ZMod 3)) h := by
  intro heq
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrefl : TensorProduct.congr swapF3 h.symm = LinearEquiv.refl _ _ := by
    refine LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun v w ↦ ?_
    have := congr($heq (v ⊗ₜ h.symm w))
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
      at this
    simpa using this
  obtain ⟨a, hs, -⟩ := (TensorProduct.congr_eq_refl_iff (K := ZMod 3)).mp hrefl
  have := congrFun (hs (Pi.single 0 1)) 1
  simp at this

end TauCeti.DualPairExamples
