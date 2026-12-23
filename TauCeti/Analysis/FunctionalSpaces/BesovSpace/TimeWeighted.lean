/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product
public import TauCeti.Analysis.FunctionalSpaces.TimeWeighted
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bony product in time-weighted Besov spaces

For $`\alpha < 0 < \beta` with $`\alpha + \beta > 0`, the spatial Bony product
{name}`TauCeti.BesovSpace.smulL`,
$`B^\alpha_{p_1,q_1} \times B^\beta_{p_2,q_2} \to_{L[\mathbb{C}]} B^\alpha_{r,q_1}`,
acts pointwise on
time-weighted continuous functions ({name}`TauCeti.TimeWeighted.bilinear`), mapping
$`C_{\eta_1}((0, T]; B^\alpha_{p_1,q_1}) \times C_{\eta_2}((0, T]; B^\beta_{p_2,q_2})` into
$`C_{\eta_1 + \eta_2}((0, T]; B^\alpha_{r,q_1})` with a uniform norm bound independent of the
integrability exponents, $`T`, $`\eta_1`, and $`\eta_2`.

## Main declarations

* {forward}`TauCeti.BesovSpace.exists_norm_timeWeighted_bilinear_smulL_apply_apply_le`: for
  $`u \in C_{\eta_1}((0, T]; B^\alpha_{p_1,q_1})` and
  $`v \in C_{\eta_2}((0, T]; B^\beta_{p_2,q_2})`, the pointwise product $`t \mapsto u t v t`
  ({name}`TauCeti.TimeWeighted.bilinear` applied to
  {name (full := TauCeti.BesovSpace.smulL)}`smulL`) lies in
  $`C_{\eta_1 + \eta_2}((0, T]; B^\alpha_{r,q_1})`, with
  $`\sup_t t^{\eta_1 + \eta_2} \|u t v t\| \le C \|u\| \|v\|` for a constant $`C` depending only on
  $`\varphi`, $`\alpha`, and $`\beta`, not on the exponents, $`T`, $`\eta_1`, or $`\eta_2`.

## References

* G. Da Prato and A. Debussche, _Strong solutions to the stochastic quantization equations_, Ann.
  Probab. *31* (2003), 1900–1916.
* J.-C. Mourrat and H. Weber, _Global well-posedness of the dynamic $`\Phi^4` model in the plane_,
  Ann. Probab. *45* (2017), 2398–2476.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, §2.8.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

variable {φ : ContDiffBump (0 : E)} {α β : ℝ}

variable (F φ) in
/-- *The product estimate in time-weighted spaces.* For $`\alpha < 0 < \alpha + \beta` there is
$`C \ge 0`, depending only on {lean}`φ`, {lean}`α` and {lean}`β`, such that for all exponents with
$`1/r = 1/p_1 + 1/p_2`, all $`T, \eta_1, \eta_2 : \mathbb{R}`, all
$`u \in C_{\eta_1}((0, T]; B^\alpha_{p_1,q_1})` and all
$`v \in C_{\eta_2}((0, T]; B^\beta_{p_2,q_2})`, the pointwise product $`t \mapsto u t v t` in
$`C_{\eta_1 + \eta_2}((0, T]; B^\alpha_{r,q_1})` satisfies
$`\sup_{0 < t \le T} t^{\eta_1 + \eta_2} \|u t v t\| \le C \|u\| \|v\|`. On the Hölder–Zygmund scale
this is the product
$`C_{\eta_1}((0, T]; \mathcal{C}^\alpha) \times C_{\eta_2}((0, T]; \mathcal{C}^\beta) \to C_{\eta_1 + \eta_2}((0, T]; \mathcal{C}^\alpha)`.
-/
theorem exists_norm_timeWeighted_bilinear_smulL_apply_apply_le (hα : α < 0) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [p₁.HolderTriple p₂ r] (T η₁ η₂ : ℝ)
      (u : TimeWeighted T η₁ (BesovSpace ℂ φ α p₁ q₁))
      (v : TimeWeighted T η₂ (BesovSpace F φ β p₂ q₂)),
      ‖TimeWeighted.bilinear T η₁ η₂ (smulL r hα hαβ) u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_smulL_apply_le F φ hα hαβ
  refine ⟨C, hC, fun {p₁ p₂ r q₁ q₂} _ _ _ _ _ _ T η₁ η₂ u v ↦ ?_⟩
  have hB : ‖smulL (φ := φ) (F := F) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r hα hαβ‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_bound₂ _ hC h
  calc ‖TimeWeighted.bilinear T η₁ η₂ (smulL r hα hαβ) u v‖
      ≤ ‖smulL (φ := φ) (F := F) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r hα hαβ‖ * ‖u‖ *
          ‖v‖ :=
        TimeWeighted.norm_bilinear_apply_apply_le _ u v
    _ ≤ C * ‖u‖ * ‖v‖ := by gcongr

end TauCeti.BesovSpace
