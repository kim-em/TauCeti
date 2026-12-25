/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic compatibility of {name}`ContinuousMap.toLp`

On a compact topological space $`\alpha` equipped with a finite Borel measure $`\mu`, Mathlib's
bounded linear map {name}`ContinuousMap.toLp`,
$`\operatorname{toLp}(p, \mu, \mathbb{k}) : C(\alpha, E) \to_{L[\mathbb{k}]} \operatorname{Lp}(E, p, \mu)`,
sends every continuous function to its $`L^p` equivalence class, whose norm is the $`L^p` seminorm
of the function ({forward}`ContinuousMap.norm_toLp`). This file records its compatibility with
constants, {name}`star`, $`L^\infty` multiplication, and Hölder scalar multiplication (the
{name}`HSMul` instance from $`\operatorname{Lp}(\mathbb{k}, p, \mu)` and
$`\operatorname{Lp}(E, q, \mu)` to $`\operatorname{Lp}(E, r, \mu)`):

* {forward}`ContinuousMap.toLp_const`:
  $`\operatorname{toLp}(p, \mu, \mathbb{k}, \operatorname{const}(\alpha, c)) = \operatorname{Lp.const}(p, \mu, c)`.
* {forward}`ContinuousMap.toLp_one`:
  $`\operatorname{toLp}(p, \mu, \mathbb{k}, 1) = \operatorname{Lp.const}(p, \mu, 1)`.
* {forward}`ContinuousMap.toLp_star`:
  $`\operatorname{toLp}(p, \mu, \mathbb{k}, \operatorname{star}(f)) = \operatorname{star}(\operatorname{toLp}(p, \mu, \mathbb{k}, f))`.
* {forward}`ContinuousMap.toLp_mul`:
  $`\operatorname{toLp}(\infty, \mu, \mathbb{k}, f \cdot g) = \operatorname{toLp}(\infty, \mu, \mathbb{k}, f) \cdot \operatorname{toLp}(\infty, \mu, \mathbb{k}, g)`.
* {forward}`ContinuousMap.toLp_smul_toLp`: under {forward_lean}`[ENNReal.HolderTriple p q r]`,
  $`\operatorname{toLp}(p, \mu, \mathbb{k}, f) \cdot \operatorname{toLp}(q, \mu, \mathbb{k}, g) = \operatorname{toLp}(r, \mu, \mathbb{k}, f \cdot g)`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ContinuousMap

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [SecondCountableTopologyEither α E]

/-- The norm of the $`L^p` class of a continuous function is its $`L^p` seminorm. -/
theorem norm_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : C(α, E)) :
    ‖toLp p μ 𝕜 f‖ = (eLpNorm f p μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_toLp μ f)]

/-- {name}`ContinuousMap.toLp` sends the constant continuous map {lean}`c` to
{lean}`MeasureTheory.Lp.const p μ c`. -/
@[simp]
theorem toLp_const {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : E) :
    toLp p μ 𝕜 (const α c) = Lp.const p μ c := by
  apply Lp.ext
  filter_upwards [coeFn_toLp (p := p) (𝕜 := 𝕜) μ (const α c),
    Lp.coeFn_const p μ c] with x hc hconst
  rw [hc, hconst, const_apply, Function.const_apply]

/-- {name}`ContinuousMap.toLp` sends $`1 : C(\alpha, E)` to
{lean}`MeasureTheory.Lp.const p μ (1 : E)`. -/
@[simp]
theorem toLp_one {p : ℝ≥0∞} [Fact (1 ≤ p)] [One E] :
    toLp p μ 𝕜 (1 : C(α, E)) = Lp.const p μ (1 : E) := by
  apply Lp.ext
  filter_upwards [coeFn_toLp (p := p) (𝕜 := 𝕜) μ (1 : C(α, E)),
    Lp.coeFn_const p μ (1 : E)] with x h1 hconst
  rw [h1, hconst, one_apply, Function.const_apply]

/-- {name}`ContinuousMap.toLp` commutes with the pointwise {name}`star` involution. -/
@[simp] theorem toLp_star {p : ℝ≥0∞} [Fact (1 ≤ p)] [StarAddMonoid E] [NormedStarGroup E]
    (f : C(α, E)) : toLp p μ 𝕜 (star f) = star (toLp p μ 𝕜 f) := Lp.ext <| by
  filter_upwards [coeFn_toLp (p := p) (𝕜 := 𝕜) μ (star f), Lp.coeFn_star (toLp p μ 𝕜 f),
    coeFn_toLp (p := p) (𝕜 := 𝕜) μ f] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.star_apply, h₃, star_apply]

/-- At exponent $`\infty`, {name}`ContinuousMap.toLp` sends pointwise products in $`C(\alpha, R)` to
products in {lean}`Lp R ∞ μ`. -/
@[simp] theorem toLp_mul {R : Type*} [NormedRing R] [Module 𝕜 R] [IsBoundedSMul 𝕜 R]
    [SecondCountableTopologyEither α R] (f g : C(α, R)) :
    toLp ∞ μ 𝕜 (f * g) = toLp ∞ μ 𝕜 f * toLp ∞ μ 𝕜 g := Lp.ext <| by
  filter_upwards [coeFn_toLp (p := ∞) (𝕜 := 𝕜) μ (f * g),
    Lp.coeFn_mul (toLp ∞ μ 𝕜 f) (toLp ∞ μ 𝕜 g),
    coeFn_toLp (p := ∞) (𝕜 := 𝕜) μ f, coeFn_toLp (p := ∞) (𝕜 := 𝕜) μ g] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.mul_apply, h₃, h₄, mul_apply]

/-- Heterogeneous scalar multiplication of {name}`ContinuousMap.toLp` classes on a compact
finite-measure space represents pointwise scalar multiplication $`f \cdot g : C(\alpha, E)`. -/
theorem toLp_smul_toLp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] [SecondCountableTopologyEither α 𝕜]
    (f : C(α, 𝕜)) (g : C(α, E)) :
    (toLp p μ 𝕜 f • toLp q μ 𝕜 g : Lp E r μ) = toLp r μ 𝕜 (f • g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := r) (toLp p μ 𝕜 f) (toLp q μ 𝕜 g),
    coeFn_toLp (p := p) (𝕜 := 𝕜) μ f, coeFn_toLp (p := q) (𝕜 := 𝕜) μ g,
    coeFn_toLp (p := r) (𝕜 := 𝕜) μ (f • g)] with x hsmul hf hg hfg
  rw [hsmul, Pi.smul_apply', hf, hg, hfg, smul_apply']

end ContinuousMap

end
