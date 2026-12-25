/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Mul.AddChar
public import TauCeti.NumberTheory.Padics.Distribution.Residue
import TauCeti.NumberTheory.Padics.AddChar.Basic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier formula for restriction to residue classes

Let $`K` be a complete ultrametric normed field over $`\mathbb{Q}_p` containing a primitive
$`p^n`-th root of unity $`\zeta`, so that the $`p^n`-th roots of unity in $`K` are the
$`\eta = \zeta^j` for $`j < p^n`. Each of them defines the character $`\chi_{\eta - 1}(x) = \eta^x`
of $`\mathbb{Z}_p`, which factors through $`\mathbb{Z}/p^n`
({name}`PadicInt.addChar_of_value_at_one_sub_one_apply`) and lies in the open unit disc
({name}`TauCeti.norm_pow_sub_one_lt_one_of_pow_eq_one`). By the orthogonality of the characters of
$`\mathbb{Z}/p^n`, the indicator of a residue class $`b + p^n\mathbb{Z}_p` is their average

$`\mathbf{1}_{b + p^n\mathbb{Z}_p}(x) = p^{-n} \sum_{\eta^{p^n} = 1} \eta^{-b} \eta^{x}`.

So restriction to $`b + p^n\mathbb{Z}_p` is the corresponding average of the twists by these
characters, for locally analytic functions and dually for locally analytic distributions
({forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue_eq_sum_mulAddChar`). As twisting by
$`\chi_{\eta - 1}` substitutes $`\eta(1 + T) - 1` into the Amice transform
({name}`TauCeti.LocallyAnalyticDistribution.evalAt_amiceTransform_mulAddChar`), this gives the Amice
transform of the restriction of $`\mu` to $`b + p^n\mathbb{Z}_p`:

$`A_{\operatorname{Res}_b \mu}(T) = p^{-n} \sum_{\eta^{p^n} = 1} \eta^{-b} A_{\mu}(\eta(1 + T) - 1)`.

The substituted series have nonzero constant terms, so the identity holds by evaluation on the open
unit disc
({forward (full := TauCeti.LocallyAnalyticDistribution.evalAt_amiceTransform_restrictResidue)}`evalAt_amiceTransform_restrictResidue`),
and coefficientwise as convergent series in the moments of $`\mu`
({forward (full := TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_restrictResidue)}`hasSum_coeff_amiceTransform_restrictResidue`).
The class is named by an integer $`b`; the right-hand side depends only on $`b` modulo $`p^n`, since
$`\eta^{p^n} = 1`, and it lies in $`K` because the left-hand side does.

## Main results

* {forward}`TauCeti.LocallyAnalytic.restrictResidue_eq_sum_mulAddChar`,
  {forward}`TauCeti.LocallyAnalyticDistribution.restrictResidue_eq_sum_mulAddChar`: restriction to
  $`b + p^n\mathbb{Z}_p` is the average $`p^{-n} \sum_j \zeta^{-j b} \chi_{\zeta^j - 1}` of
  character twists.
* {forward}`TauCeti.LocallyAnalyticDistribution.evalAt_amiceTransform_restrictResidue`: the Fourier
  formula
  $`A_{\operatorname{Res}_b \mu}(w) = p^{-n} \sum_j \zeta^{-j b} A_{\mu}(\zeta^j (1 + w) - 1)` for
  $`\|w\| < 1`.
* {forward}`TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_restrictResidue`: the
  moments of $`\operatorname{Res}_b \mu` as convergent series in those of $`\mu`.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.4.3 and
  Proposition II.4.1.
-/

public section

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

namespace LocallyAnalytic

variable {K : Type*} [NormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Module ℚ_[p] K] [IsBoundedSMul ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
  {ζ : K} {n : ℕ}

/-- *Restriction to a residue class is an average of character twists.* For a primitive $`p^n`-th
root of unity {lean}`ζ` and an integer {lean}`b`, multiplying a locally analytic function by the
indicator of $`b + p^n\mathbb{Z}_p` is
$`f \mapsto p^{-n} \sum_{j < p^n} (\zeta^j)^{-b} \chi_{\zeta^j - 1} f`, where
$`\chi_{\zeta^j - 1}(x) = (\zeta^j)^x`. -/
theorem restrictResidue_eq_sum_mulAddChar (hζ : IsPrimitiveRoot ζ (p ^ n)) (b : ℤ)
    (f : LocallyAnalytic p K K) :
    restrictResidue K n (b : ZMod (p ^ n)) f = (p ^ n : K)⁻¹ • ∑ j : Fin (p ^ n),
      (ζ ^ (j : ℕ)) ^ (-b) • mulAddChar (ζ ^ (j : ℕ) - 1)
        (norm_pow_sub_one_lt_one_of_pow_eq_one hζ.pow_eq_one j) f := by
  have hpn : (p ^ n : K) ≠ 0 := by
    have := hζ.neZero'
    exact_mod_cast NeZero.ne ((p ^ n : ℕ) : K)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne _)
  refine eval_injective K PadicInt.isSMulRegular_natCast_p_of_module_padic <|
    ContinuousMap.ext fun x ↦ ?_
  have hχ (j : ℕ) := PadicInt.addChar_of_value_at_one_sub_one_apply
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow] : (ζ ^ j) ^ p ^ n = 1)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (norm_pow_sub_one_lt_one_of_pow_eq_one hζ.pow_eq_one j)) x
  -- The character sum `∑ⱼ (ζ ^ (v - b)) ^ j`, for `v < pⁿ` representing `x`, detects the class.
  have hsum : ∑ j : Fin (p ^ n), (ζ ^ (j : ℕ)) ^ (-b) * (ζ ^ (j : ℕ)) ^ (PadicInt.toZModPow n x).val
      = if PadicInt.toZModPow n x = b then (p ^ n : K) else 0 := by
    have hcond : ((p ^ n : ℕ) : ℤ) ∣ ((PadicInt.toZModPow n x).val : ℤ) - b ↔
        PadicInt.toZModPow n x = b := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val, eq_comm]
    have := hζ.sum_zpow_pow_eq ((PadicInt.toZModPow n x).val - b)
    simp only [hcond] at this
    push_cast at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hζ0]
    ring_nf
  simp only [map_smul, map_sum, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, eval_restrictResidue, eval_mulAddChar, hχ, smul_eq_mul, ← mul_assoc]
  rw [← Finset.sum_mul, hsum]
  split_ifs <;> simp [hpn]

end LocallyAnalytic

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Module ℚ_[p] K] [IsBoundedSMul ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
  {ζ : K} {n : ℕ}

/-- *Restriction to a residue class is an average of character twists.* For a primitive $`p^n`-th
root of unity {lean}`ζ` and an integer {lean}`b`, the restriction of a locally analytic distribution
to $`b + p^n\mathbb{Z}_p` is $`p^{-n} \sum_{j < p^n} (\zeta^j)^{-b} \chi_{\zeta^j - 1} \mu`, where
$`\chi_{\zeta^j - 1}(x) = (\zeta^j)^x`. -/
theorem restrictResidue_eq_sum_mulAddChar (hζ : IsPrimitiveRoot ζ (p ^ n)) (b : ℤ)
    (μ : LocallyAnalyticDistribution p K) :
    restrictResidue n (b : ZMod (p ^ n)) μ = (p ^ n : K)⁻¹ • ∑ j : Fin (p ^ n),
      (ζ ^ (j : ℕ)) ^ (-b) • mulAddChar (ζ ^ (j : ℕ) - 1)
        (norm_pow_sub_one_lt_one_of_pow_eq_one hζ.pow_eq_one j) μ :=
  Subtype.ext <| LinearMap.ext fun f ↦ by
    simp [LocallyAnalytic.restrictResidue_eq_sum_mulAddChar hζ b, Finset.mul_sum]

/-- *The Fourier formula for restriction to a residue class.* For a primitive $`p^n`-th root of
unity {lean}`ζ`, an integer {lean}`b` and $`\|w\| < 1`, the Amice transform of the restriction of
{lean}`μ` to $`b + p^n\mathbb{Z}_p` takes at {lean}`w` the value
$`p^{-n} \sum_{j < p^n} (\zeta^j)^{-b} A_{\mu}(\zeta^j (1 + w) - 1)`. -/
theorem evalAt_amiceTransform_restrictResidue (hζ : IsPrimitiveRoot ζ (p ^ n)) (b : ℤ)
    (μ : LocallyAnalyticDistribution p K) {w : K} (hw : ‖w‖ < 1) :
    (amiceTransform (restrictResidue n (b : ZMod (p ^ n)) μ)).evalAt w =
      (p ^ n : K)⁻¹ * ∑ j : Fin (p ^ n),
        (ζ ^ (j : ℕ)) ^ (-b) * (amiceTransform μ).evalAt (ζ ^ (j : ℕ) * (1 + w) - 1) := by
  obtain ⟨k, hk⟩ := exists_lt_amiceRadius (p := p) hw
  rw [← stage_addCharExpansion _ hk, restrictResidue_eq_sum_mulAddChar hζ b, map_smul, map_sum,
    smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, stage_addCharExpansion, evalAt_amiceTransform_mulAddChar _ _ hw,
    add_sub_cancel, smul_eq_mul]

/-- *The moments of a restriction to a residue class.* For a primitive $`p^n`-th root of unity
{lean}`ζ` and an integer {lean}`b`, the {lean}`m`-th moment of the restriction of {lean}`μ` to
$`b + p^n\mathbb{Z}_p` is the convergent series
$`\sum_k p^{-n} \sum_{j < p^n} (\zeta^j)^{-b} b_k \binom{k}{m} (\zeta^j)^m (\zeta^j - 1)^{k - m}` in
the moments $`b_k` of {lean}`μ`: the coefficient of $`T^m` in
$`p^{-n} \sum_{j < p^n} (\zeta^j)^{-b} A_{\mu}(\zeta^j (1 + T) - 1)`. -/
theorem hasSum_coeff_amiceTransform_restrictResidue (hζ : IsPrimitiveRoot ζ (p ^ n)) (b : ℤ)
    (μ : LocallyAnalyticDistribution p K) (m : ℕ) :
    HasSum (fun k ↦ (p ^ n : K)⁻¹ * ∑ j : Fin (p ^ n), (ζ ^ (j : ℕ)) ^ (-b) *
        ((amiceTransform μ).coeff k *
          k.choose m • ((ζ ^ (j : ℕ)) ^ m * (ζ ^ (j : ℕ) - 1) ^ (k - m))))
      ((amiceTransform (restrictResidue n (b : ZMod (p ^ n)) μ)).coeff m) := by
  rw [restrictResidue_eq_sum_mulAddChar hζ b]
  simp only [map_smul, map_sum, smul_eq_mul]
  refine (hasSum_sum fun j _ ↦ ?_).mul_left _
  simpa only [add_sub_cancel] using
    (hasSum_coeff_amiceTransform_mulAddChar
      (norm_pow_sub_one_lt_one_of_pow_eq_one hζ.pow_eq_one j) μ m).mul_left ((ζ ^ (j : ℕ)) ^ (-b))

end LocallyAnalyticDistribution

end TauCeti
