/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise multiplication for {name}`lp`

Specialisation of Mathlib's {name}`lp.holderL` to pointwise multiplication
{forward}`lp.mulL`, a continuous $`\mathbb{k}`-bilinear map
$`\ell^p(\iota, R) \to_{L[\mathbb{k}]} \ell^q(\iota, R) \to_{L[\mathbb{k}]} \ell^r(\iota, R)`
($`1/r = 1/p + 1/q`) on a non-unital normed
$`\mathbb{k}`-algebra $`R`, with {forward}`lp.mulL_apply_apply`, {forward}`lp.norm_mulL_le`, and
{forward}`lp.norm_mulL_apply_apply_le`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace lp

variable {ι 𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (𝕜) (R : Type*) [NonUnitalNormedRing R] [NormedSpace 𝕜 R]
  [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

/-- Pointwise multiplication
$`\mathcal{l}^p(\iota, R) \times \mathcal{l}^q(\iota, R) \to \mathcal{l}^r(\iota, R)` for
$`1/r = 1/p + 1/q`. -/
def mulL (r : ℝ≥0∞) [Fact (1 ≤ r)] [p.HolderTriple q r] :
    lp (fun _ : ι ↦ R) p →L[𝕜] lp (fun _ : ι ↦ R) q →L[𝕜] lp (fun _ : ι ↦ R) r :=
  holderL r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 R) (K := 1) fun _ ↦
    by simpa using ContinuousLinearMap.opNorm_mul_le 𝕜 R

/-- Coordinatewise evaluation of {name}`lp.mulL`. -/
@[simp] theorem mulL_apply_apply (r : ℝ≥0∞) [Fact (1 ≤ r)] [p.HolderTriple q r]
    (a : lp (fun _ : ι ↦ R) p) (b : lp (fun _ : ι ↦ R) q) (i : ι) :
    mulL 𝕜 R r a b i = a i * b i := by
  rw [mulL, holderL, LinearMap.mkContinuous₂_apply, coe_holderₗ_apply_apply,
    ContinuousLinearMap.mul_apply']

/-- Operator norm bound {lean}`‖lp.mulL 𝕜 R (ι := ι) (p := p) (q := q) r‖ ≤ 1`. -/
theorem norm_mulL_le (r : ℝ≥0∞) [Fact (1 ≤ r)] [p.HolderTriple q r] :
    ‖mulL 𝕜 R (ι := ι) (p := p) (q := q) r‖ ≤ 1 :=
  (norm_holderL_le (p := p) (q := q) r (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 R) (K := 1) fun _ ↦
    by simpa using ContinuousLinearMap.opNorm_mul_le 𝕜 R).trans_eq NNReal.coe_one

/-- Pointwise norm bound {lean}`‖lp.mulL 𝕜 R r a b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mulL_apply_apply_le (r : ℝ≥0∞) [Fact (1 ≤ r)] [p.HolderTriple q r]
    (a : lp (fun _ : ι ↦ R) p) (b : lp (fun _ : ι ↦ R) q) :
    ‖mulL 𝕜 R r a b‖ ≤ ‖a‖ * ‖b‖ := by
  simpa using (mulL 𝕜 R r).le_of_opNorm₂_le_of_le (norm_mulL_le 𝕜 R r) le_rfl le_rfl

end lp
