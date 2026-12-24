/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.Integral.EtaTwentyThree
public import TauCeti.NumberTheory.ModularForms.MulDiscriminant
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

set_option doc.verso true

/-!
# Checks for multiplication by the discriminant

The eta product $`f = \eta(z) \eta(23z)` is a cusp form of weight one on $`\Gamma_1(23)`. Its
$`q`-expansion is $`q \prod_n (1 - q^n)(1 - q^{23n}) = q - q^2 - q^3 + \cdots`, the pentagonal
series times its $`q^{23}`-expansion
({name}`TauCeti.Examples.EtaTwentyThree.qExpansion_etaTwentyThree`). Multiplying by
$`\Delta = q - 24q^2 + 252q^3 + \cdots` gives the form $`f \Delta = q^2 - 25q^3 + \cdots` of weight
$`13`. Multiplying back by $`\Delta^{-1} = q^{-1} (1 + 24q + \cdots)` recovers $`a_1 = b_2 = 1` and
$`a_2 = b_3 + 24 b_2 = -1` from the coefficients $`b_n` of $`f \Delta`: integral combinations, so
the denominator stays $`1`.
-/

public section

open Complex Topology PowerSeries UpperHalfPlane ModularForm CongruenceSubgroup
open Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm
open scoped MatrixGroups Real

namespace TauCeti.Examples.EtaTwentyThree

/-- $`f \Delta`, a modular form of weight $`13` on $`\Gamma_1(23)`. -/
noncomputable abbrev etaTwentyThreeMulDiscriminant : ModularForm ((Gamma1 23).map (mapGL ℝ)) 13 :=
  mulDiscriminant (Subgroup.map_le_range _ _) (CuspForm.toModularFormₗ etaTwentyThree)

/-- The $`q`-expansion of $`f \Delta` is the product of those of $`f` and $`\Delta`. -/
theorem qExpansion_etaTwentyThreeMulDiscriminant :
    qExpansion 1 etaTwentyThreeMulDiscriminant =
      qExpansion 1 etaTwentyThree * qExpansion 1 discriminant := by
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL
  have hcoe : ⇑(CuspForm.toModularFormₗ etaTwentyThree) = ⇑etaTwentyThree :=
    funext (CuspForm.toModularFormₗ_apply _)
  rw [coe_mulDiscriminant, hcoe]
  exact qExpansion_mul (ModularFormClass.analyticAt_cuspFunction_zero etaTwentyThree one_pos
    (one_mem_strictPeriods_Gamma1_map 23)) hΔ

/-- $`f \Delta = q^2 - 25q^3 + \cdots`. -/
theorem qExpansion_etaTwentyThreeMulDiscriminant_coeff :
    (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 1 = 0 ∧
      (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 = 1 ∧
      (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 3 = -25 := by
  obtain ⟨h0, h1, h2, h3⟩ := qExpansion_etaTwentyThree_coeff
  rw [qExpansion_etaTwentyThreeMulDiscriminant]
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3,
    discriminant_qExpansion_coeff_zero, discriminant_qExpansion_coeff_one,
    discriminant_qExpansion_coeff_two]
  norm_num

/-- Multiplying `f Δ = b₂ q² + b₃ q³ + ⋯` by `Δ⁻¹ = q⁻¹ (1 + 24q + ⋯)` recovers
`(a₁, a₂) = (b₂, b₃ + 24 b₂) = (1, -1)`, with denominator `1`. -/
example :
    (qExpansion 1 etaTwentyThree).coeff 1 = (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 ∧
      (qExpansion 1 etaTwentyThree).coeff 2 =
        (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 3 +
          24 * (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 := by
  obtain ⟨-, h1, h2, -⟩ := qExpansion_etaTwentyThree_coeff
  obtain ⟨-, h2', h3'⟩ := qExpansion_etaTwentyThreeMulDiscriminant_coeff
  rw [h1, h2, h2', h3']
  norm_num

end TauCeti.Examples.EtaTwentyThree
