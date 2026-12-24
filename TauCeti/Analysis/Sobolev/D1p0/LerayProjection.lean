/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Lp
public import TauCeti.Analysis.Sobolev.D1p0.Basic
import TauCeti.Analysis.Sobolev.D1p0.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# $`D^{1,p}_0(E)` and the kernel of the Leray projection

Let $`E` be a finite-dimensional real inner product space and let $`1 < p < \infty`. The kernel of
the Leray projection $`\mathbb{P}` on $`L^p(E; E)` ({name}`TauCeti.lerayProjectionLp`) is the
closure of the gradients of test functions ({name}`TauCeti.ker_lerayProjectionLp`), and the
homogeneous Sobolev space $`D^{1,p}_0(E)` ({name}`TauCeti.D1p0`) is the same closure, taken inside
$`L^p(\operatorname{volume}|_{\top}; E)`. This file records the two resulting inclusions.

## Main declarations

* {forward}`TauCeti.lerayProjectionLp_eq_zero_of_ae_eq_d1p0`: $`\mathbb{P}` annihilates
  $`D^{1,p}_0(E)`.
* {forward}`TauCeti.ker_lerayProjectionLp_le_comap_d1p0Submodule`: the kernel of $`\mathbb{P}` lies
  in $`D^{1,p}_0(E)`. For $`p = 2` this is
  {name (scope := "TauCeti.Analysis.Sobolev.D1p0.Wasserstein")}`TauCeti.wassersteinTangentSpace_le_comap_d1p0Submodule`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The Leray projection annihilates $`D^{1,p}_0(E)`.* Every element of the homogeneous Sobolev
space $`D^{1,p}_0(E)` is a weak gradient on the whole space, so for $`1 < p < \infty` the Leray
projection on $`L^p(E; E)` sends its gradient field to $`0`. -/
theorem lerayProjectionLp_eq_zero_of_ae_eq_d1p0 (hp₁ : 1 < p) (hp : p ≠ ∞)
    (u : D1p0 (volume : Measure E) ⊤ p) {w : Lp E p (volume : Measure E)}
    (hw : w =ᵐ[volume] (u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E)))) :
    lerayProjectionLp hp₁ hp w = 0 := by
  obtain ⟨π, hπ⟩ := D1p0.exists_hasWeakFDerivOn u
  refine HasWeakFDerivOn.lerayProjectionLp_eq_zero hp₁ hp (hπ.congr_ae_deriv ?_)
  filter_upwards [ae_restrict_of_ae hw] with x hx
  rw [hx]

/-- *The closure of the test gradients in $`L^p` lies in $`D^{1,p}_0(E)`.* For $`1 < p < \infty`,
the kernel of the Leray projection on $`L^p(E; E)`, which is the closure of the test gradients
({name}`TauCeti.ker_lerayProjectionLp`), lands in $`D^{1,p}_0(E)` once moved to
$`L^p(\operatorname{volume}|_{\top}; E)`, where that space lives. For $`p = 2` the kernel is
{name}`TauCeti.wassersteinTangentSpace` and this is
{name (scope := "TauCeti.Analysis.Sobolev.D1p0.Wasserstein")}`TauCeti.wassersteinTangentSpace_le_comap_d1p0Submodule`.
-/
theorem ker_lerayProjectionLp_le_comap_d1p0Submodule (hp₁ : 1 < p) (hp : p ≠ ∞) :
    (lerayProjectionLp (E := E) hp₁ hp).ker ≤
      (d1p0Submodule (volume : Measure E) ⊤ p).toSubmodule.comap
        (LpToLpRestrictCLM E E ℝ (volume : Measure E) p ((⊤ : Opens E) : Set E)).toLinearMap := by
  rw [ker_lerayProjectionLp]
  refine Submodule.topologicalClosure_minimal _ ?_
    ((d1p0Submodule (volume : Measure E) ⊤ p).isClosed.preimage
      (LpToLpRestrictCLM E E ℝ (volume : Measure E) p ((⊤ : Opens E) : Set E)).continuous)
  rintro _ ⟨φ, rfl⟩
  refine LpToLpRestrictCLM_mem_d1p0Submodule_of_ae_eq_gradient φ (ae_restrict_of_ae ?_)
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := volume)
    (TestFunction.gradientCLM φ)] with x hx
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hx,
    TestFunction.gradientCLM_apply]

end TauCeti
