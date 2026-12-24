/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.LatticeSeed

set_option doc.verso true

/-!
# Signed mutation of lattice seeds in the determinant lattice

On $`N = N_{\mathrm{uf}} = N^\circ = \mathbb{Z}^2` with the determinant form
$`\{x, y\} = x_0 y_1 - x_1 y_0`, the family $`e_1 = e_2 = (1, 0)` is a lattice seed although it is
neither independent nor spanning, and positive mutation at the first label gives $`(-e_1, e_2)`. For
the standard basis with unit weights, positive mutation at the first label fixes the second vector,
and a second positive mutation sends it to $`e_2 - e_1`, its image under the transvection
$`n \mapsto n + \{n, e_1\} e_1`.
-/

public section

noncomputable section

namespace TauCeti.Examples

open SkewLatticeDatum

/-- The determinant form $`\{x, y\} = x_0 y_1 - x_1 y_0` on $`\mathbb{Z}^2`, with rational values.
-/
def determinantForm : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun x y ↦ ((x 0 * y 1 - x 1 * y 0 : ℤ) : ℚ))
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_mul]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_mul]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring)

/-- The determinant skew lattice datum on $`\mathbb{Z}^2`:
$`N_{\mathrm{uf}} = N^\circ = \mathbb{Z}^2` and $`\{x, y\} = x_0 y_1 - x_1 y_0`. -/
def determinantDatum : SkewLatticeDatum (Fin 2 → ℤ) where
  unfrozen := ⊤
  unfrozen_saturated := ClosureOperator.isClosed_top _
  dualSublattice := ⊤
  dualSublattice_finiteIndex := by
    rw [Submodule.top_toAddSubgroup]
    infer_instance
  form := determinantForm
  form_skew x y := by
    simp only [determinantForm, LinearMap.mk₂_apply, Int.cast_sub, Int.cast_mul]
    ring
  form_unfrozen_dualSublattice_den_eq_one _ _ := Rat.den_intCast _
  form_unfrozen_inf_dualSublattice_den_eq_one _ _ _ := Rat.den_intCast _

/-- The repeated family $`e_1 = e_2 = (1, 0)` with unit weights. -/
def repeatedSeed : determinantDatum.LatticeSeed (Fin 2) where
  vec _ := ⟨Pi.single 0 1, Submodule.mem_top⟩
  weight _ := 1
  weight_pos _ := Nat.one_pos
  weight_smul_mem _ := Submodule.mem_top

/-- The standard basis $`e_1 = (1, 0)`, $`e_2 = (0, 1)` with unit weights. -/
def basisSeed : determinantDatum.LatticeSeed (Fin 2) where
  vec i := ⟨Pi.single i 1, Submodule.mem_top⟩
  weight _ := 1
  weight_pos _ := Nat.one_pos
  weight_smul_mem _ := Submodule.mem_top

/-- Positive mutation of the repeated family at the first label gives $`(-e_1, e_2)`. -/
theorem repeatedSeed_mutation :
    ((repeatedSeed.mutation 0 1).vec 0 : Fin 2 → ℤ) = -Pi.single 0 1 ∧
      ((repeatedSeed.mutation 0 1).vec 1 : Fin 2 → ℤ) = Pi.single 0 1 := by
  have h : repeatedSeed.exchangeMatrix 1 0 = 0 :=
    Int.cast_injective (α := ℚ) (by simp [repeatedSeed])
  refine ⟨by simp [repeatedSeed], ?_⟩
  rw [LatticeSeed.mutation_vec_of_ne _ _ _ (by decide), h]
  simp [repeatedSeed]

/-- Positive mutation of the standard basis at the first label fixes $`e_2`. -/
theorem basisSeed_mutation_vec_one :
    ((basisSeed.mutation 0 1).vec 1 : Fin 2 → ℤ) = Pi.single 1 1 := by
  have h : basisSeed.exchangeMatrix 1 0 = -1 :=
    Int.cast_injective (α := ℚ) (by simp [basisSeed, determinantDatum, determinantForm])
  rw [LatticeSeed.mutation_vec_of_ne _ _ _ (by decide), h]
  simp [basisSeed]

/-- A second positive mutation of the standard basis at the first label sends $`e_2` to
$`e_2 - e_1`. -/
theorem basisSeed_mutation_mutation_vec_one :
    (((basisSeed.mutation 0 1).mutation 0 1).vec 1 : Fin 2 → ℤ) =
      Pi.single 1 1 - Pi.single 0 1 := by
  have h : basisSeed.exchangeMatrix 1 0 = -1 :=
    Int.cast_injective (α := ℚ) (by simp [basisSeed, determinantDatum, determinantForm])
  rw [LatticeSeed.mutation_vec_of_ne _ _ _ (by decide),
    LatticeSeed.exchangeMatrix_mutation_apply_right_self, h, Submodule.coe_add, Submodule.coe_smul,
    basisSeed_mutation_vec_one, LatticeSeed.mutation_vec_self]
  simp [basisSeed, sub_eq_add_neg]

end TauCeti.Examples
