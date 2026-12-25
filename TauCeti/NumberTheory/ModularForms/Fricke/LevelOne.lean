/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.OldSpace

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke operator on level-one forms raised to level $`N`

At level one the Fricke matrix {forward_lean}`W₁ = !![0, -1; 1, 0]` is the inversion $`S`, which
lies in the modular group, so $`W_1` fixes every level-one form
({name (full := TauCeti.frickeOperator_one_apply)}`frickeOperator_one_apply` of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator`). Feeding this into the intertwining
relation $`W_N(V_d(f)) = d^{-1} \cdot e^{k - 1} \cdot V_e(W_M(f))` of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.OldSpace` at $`M = 1` shows that the Fricke
operator $`W_N` exchanges the two level-raises of a level-one form $`f` of weight $`k`:

```
W_N (V₁ f) = N ^ (k - 1) · V_N f,        W_N (V_N f) = N⁻¹ · V₁ f.
```

Hence the form $`g = V_1 f - N^k \cdot V_N f` of level $`\Gamma_1(N)` has Fricke image
$`W_N g = N^{k - 1} \cdot (V_N f - V_1 f)`, which in even weight $`k` reads
$`\mathcal{W}_N g = N^{k / 2} \cdot (V_N f - V_1 f)` for the normalized operator $`\mathcal{W}_N`.
On $`q`-expansions, $`g` has expansion $`F - N^k \cdot F(q^N)` and $`W_N g` has expansion
$`N^{k - 1} \cdot (F(q^N) - F)`, where $`F` is the expansion of $`f`. When $`f` is a level-one
Eisenstein series congruent to $`1` modulo a prime $`N = p`, this is the auxiliary form of the trace
argument removing a factor $`\Gamma_0(p)` from the level: $`g` is still congruent to $`1`, while its
Fricke image is divisible by a large power of $`p` (see
{module -checked}`TauCeti.NumberTheory.ModularForms.LevelOne.FrickeCongruence`).

## Main results

* {forward}`TauCeti.frickeOperator_levelRaise_one_of_levelOne`,
  {forward}`TauCeti.frickeOperator_levelRaise_self_of_levelOne`: $`W_N` sends $`V_1 f` to
  $`N^{k - 1} \cdot V_N f` and $`V_N f` to $`N^{-1} \cdot V_1 f`.
* {forward}`TauCeti.frickeOperator_levelRaise_one_sub_smul_levelRaise`,
  {forward}`TauCeti.normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise`: the Fricke image
  of $`V_1 f - N^k \cdot V_N f`, raw and normalized.
* {forward}`TauCeti.qExpansion_levelRaise_sub_levelRaise_one`: the $`q`-expansion of
  $`V_N f - V_1 f`.
* {forward}`TauCeti.qExpansion_levelRaise_one_sub_smul_levelRaise`,
  {forward}`TauCeti.qExpansion_frickeOperator_levelRaise_one_sub_smul_levelRaise`,
  {forward}`TauCeti.qExpansion_normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise`: the
  $`q`-expansions of this form and of its Fricke images.

## References

* K. A. Ribet, _Report on mod $`\mathcal{l}` representations of
  $`\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})`_, proof of Theorem 2.1, Step 4 (author p.
  6).
* J.-P. Serre, _Formes modulaires et fonctions zêta $`p`-adiques_, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), where the same auxiliary form shows that
  $`p`-adic modular forms of level $`p` have level one.
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane PowerSeries

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {k : ℤ}

variable {N : ℕ} [NeZero N]

/-- *The Fricke operator sends $`V_1 f` to $`N^{k - 1} \cdot V_N f`* for a level-one form {lean}`f`:
this is the intertwining relation of {name}`frickeOperator_levelRaise` at $`d = 1`, $`e = N`,
together with $`W_1 f = f`. -/
theorem frickeOperator_levelRaise_one_of_levelOne
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k (ModularForm.levelRaise 1 h₁ f) =
      (N : ℂ) ^ (k - 1) • ModularForm.levelRaise N hN f := by
  rw [frickeOperator_levelRaise (by simp) h₁ hN f, frickeOperator_one_apply]
  simp

/-- *The Fricke operator sends $`V_N f` to $`N^{-1} \cdot V_1 f`* for a level-one form {lean}`f`:
this is the intertwining relation of {name}`frickeOperator_levelRaise` at $`d = N`, $`e = 1`,
together with $`W_1 f = f`. -/
theorem frickeOperator_levelRaise_self_of_levelOne
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k (ModularForm.levelRaise N hN f) =
      (N : ℂ)⁻¹ • ModularForm.levelRaise 1 h₁ f := by
  rw [frickeOperator_levelRaise (by simp) hN h₁ f, frickeOperator_one_apply]
  simp

/-- *The Fricke image of $`V_1 f - N^k \cdot V_N f`* for a level-one form {lean}`f` of weight
{lean}`k` is $`N^{k - 1} \cdot (V_N f - V_1 f)`. -/
theorem frickeOperator_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    frickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      (N : ℂ) ^ (k - 1) • (ModularForm.levelRaise N hN f - ModularForm.levelRaise 1 h₁ f) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [map_sub, map_smul, frickeOperator_levelRaise_one_of_levelOne h₁ hN,
    frickeOperator_levelRaise_self_of_levelOne h₁ hN, smul_smul, ← zpow_sub_one₀ hN0, smul_sub]

/-- *The normalized Fricke image of $`V_1 f - N^k \cdot V_N f`* for a level-one form {lean}`f` of
even weight {lean}`k` is $`N^{k / 2} \cdot (V_N f - V_1 f)`. -/
theorem normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise (hk : Even k)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    normalizedFrickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      (N : ℂ) ^ (k / 2) • (ModularForm.levelRaise N hN f - ModularForm.levelRaise 1 h₁ f) := by
  rw [normalizedFrickeOperator_def, LinearMap.smul_apply,
    frickeOperator_levelRaise_one_sub_smul_levelRaise h₁ hN, smul_smul,
    atkinLehnerNormalizer_mul_zpow_sub_one (NeZero.ne N) hk]

/-- *The $`q`-expansion of $`V_N f - V_1 f`* is $`F(q^N) - F`, where $`F` is the $`q`-expansion of
the level-one form {lean}`f`. -/
theorem qExpansion_levelRaise_sub_levelRaise_one
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 ⇑(ModularForm.levelRaise N hN f - ModularForm.levelRaise 1 h₁ f) =
      (qExpansion 1 f).expand N (NeZero.ne N) - qExpansion 1 f := by
  have h1 := one_mem_strictPeriods_Gamma1_map 1
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma1_map N),
    ModularForm.qExpansion_levelRaise h1 h₁, ModularForm.qExpansion_levelRaise h1 hN, expand_one,
    AlgHom.id_apply]

/-- *The $`q`-expansion of $`V_1 f - N^k \cdot V_N f`* is $`F - N^k \cdot F(q^N)`, where $`F` is the
$`q`-expansion of the level-one form {lean}`f`. -/
theorem qExpansion_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 ⇑(ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f) =
      qExpansion 1 f - C ((N : ℂ) ^ k) * (qExpansion 1 f).expand N (NeZero.ne N) := by
  have h1 := one_mem_strictPeriods_Gamma1_map 1
  have hN1 := one_mem_strictPeriods_Gamma1_map N
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hN1, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hN1, ModularForm.qExpansion_levelRaise h1 h₁,
    ModularForm.qExpansion_levelRaise h1 hN]
  simp [smul_eq_C_mul]

/-- *The $`q`-expansion of the Fricke image of $`V_1 f - N^k \cdot V_N f`* is
$`N^{k - 1} \cdot (F(q^N) - F)`, where $`F` is the $`q`-expansion of the level-one form {lean}`f`.
-/
theorem qExpansion_frickeOperator_levelRaise_one_sub_smul_levelRaise
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 (frickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f)) =
      C ((N : ℂ) ^ (k - 1)) * ((qExpansion 1 f).expand N (NeZero.ne N) - qExpansion 1 f) := by
  rw [frickeOperator_levelRaise_one_sub_smul_levelRaise h₁ hN, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
    qExpansion_levelRaise_sub_levelRaise_one, smul_eq_C_mul]

/-- *The $`q`-expansion of the normalized Fricke image of $`V_1 f - N^k \cdot V_N f`* is
$`N^{k / 2} \cdot (F(q^N) - F)` in even weight {lean}`k`, where $`F` is the $`q`-expansion of the
level-one form {lean}`f`. -/
theorem qExpansion_normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise (hk : Even k)
    (h₁ : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (hN : (Gamma1 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (Gamma1 1).map (mapGL ℝ))
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    qExpansion 1 (normalizedFrickeOperator k
        (ModularForm.levelRaise 1 h₁ f - (N : ℂ) ^ k • ModularForm.levelRaise N hN f)) =
      C ((N : ℂ) ^ (k / 2)) * ((qExpansion 1 f).expand N (NeZero.ne N) - qExpansion 1 f) := by
  rw [normalizedFrickeOperator_levelRaise_one_sub_smul_levelRaise hk h₁ hN, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map N),
    qExpansion_levelRaise_sub_levelRaise_one, smul_eq_C_mul]

end TauCeti
