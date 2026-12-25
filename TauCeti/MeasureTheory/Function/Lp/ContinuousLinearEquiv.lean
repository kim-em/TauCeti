/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Postcomposition on $`L^p` by continuous linear equivalences

Mathlib's {name}`ContinuousLinearMap.compLpL` postcomposes $`\operatorname{Lp}(E, p, \mu)` classes
with a continuous linear map. For a continuous linear equivalence $`e` from $`E` to $`F` over
$`\Bbbk`, postcomposition with $`e` and with {name}`ContinuousLinearEquiv.symm` of $`e` are mutually
inverse, which gives the continuous linear equivalence {forward}`ContinuousLinearEquiv.compLpL`
of $`e` (with $`p` and $`\mu`) from $`\operatorname{Lp}(E, p, \mu)` to
$`\operatorname{Lp}(F, p, \mu)` over $`\Bbbk`. It is the counterpart for
continuous linear equivalences of {name}`LinearIsometryEquiv.compLpₗᵢ`; at the level of
{name}`ContinuousLinearMap.compLp` the inverse laws are
{forward}`ContinuousLinearEquiv.symm_compLp_compLp` and
{forward}`ContinuousLinearEquiv.compLp_symm_compLp`. In particular, postcomposition with an
invertible continuous linear map is invertible
({forward}`ContinuousLinearMap.IsInvertible.compLpL`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearEquiv

variable {α 𝕜 E F : Type*} {_ : MeasurableSpace α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (e : E ≃L[𝕜] F) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α)

/-- Postcomposing $`L^p` classes with a continuous linear equivalence {lean}`e : E ≃L[𝕜] F`, bundled
as a continuous linear equivalence {lean}`Lp E p μ ≃L[𝕜] Lp F p μ` with inverse postcomposition with
{lean}`e.symm`. -/
def compLpL : Lp E p μ ≃L[𝕜] Lp F p μ :=
  .ofContinuousLinearMap ((e : E →L[𝕜] F).compLpL p μ) ((e.symm : F →L[𝕜] E).compLpL p μ)
    (by rw [ContinuousLinearMap.compLpL_comp_compLpL, e.coe_comp_coe_symm,
      ContinuousLinearMap.id_compLpL])
    (by rw [ContinuousLinearMap.compLpL_comp_compLpL, e.coe_symm_comp_coe,
      ContinuousLinearMap.id_compLpL])

/-- As a continuous linear map, {lean}`e.compLpL p μ` is {name}`ContinuousLinearMap.compLpL` of
{lean}`e`. -/
@[simp]
theorem coe_compLpL : (e.compLpL p μ : Lp E p μ →L[𝕜] Lp F p μ) = (e : E →L[𝕜] F).compLpL p μ :=
  (rfl)

/-- Applied to {lean}`u`, {lean}`e.compLpL p μ` is {name}`ContinuousLinearMap.compLpL` of {lean}`e`
applied to {lean}`u`. -/
@[simp]
theorem compLpL_apply (u : Lp E p μ) : e.compLpL p μ u = (e : E →L[𝕜] F).compLpL p μ u :=
  (rfl)

/-- The inverse of {lean}`e.compLpL p μ` is postcomposition with {lean}`e.symm`. -/
@[simp]
theorem symm_compLpL : (e.compLpL p μ).symm = e.symm.compLpL p μ :=
  (rfl)

variable {e p μ}

/-- {lean}`e.compLpL p μ u` is almost everywhere $`e \circ u`. -/
theorem coeFn_compLpL (u : Lp E p μ) : e.compLpL p μ u =ᵐ[μ] fun a ↦ e (u a) :=
  (e : E →L[𝕜] F).coeFn_compLpL u

omit [Fact (1 ≤ p)] in
/-- Postcomposing an $`L^p` class with {lean}`e` and then with {lean}`e.symm` gives it back. -/
theorem symm_compLp_compLp (u : Lp E p μ) :
    (e.symm : F →L[𝕜] E).compLp ((e : E →L[𝕜] F).compLp u) = u := by
  rw [ContinuousLinearMap.compLp_compLp, e.coe_symm_comp_coe, ContinuousLinearMap.id_compLp]

omit [Fact (1 ≤ p)] in
/-- Postcomposing an $`L^p` class with {lean}`e.symm` and then with {lean}`e` gives it back. -/
theorem compLp_symm_compLp (u : Lp F p μ) :
    (e : E →L[𝕜] F).compLp ((e.symm : F →L[𝕜] E).compLp u) = u :=
  e.symm.symm_compLp_compLp u

omit [Fact (1 ≤ p)] in
/-- Applying {lean}`e` pointwise to the postcomposition of {lean}`u` with {lean}`e.symm` recovers
{lean}`u` almost everywhere. -/
theorem apply_symm_compLp_ae_eq (u : Lp F p μ) :
    (fun a ↦ e ((e.symm : F →L[𝕜] E).compLp u a)) =ᵐ[μ] u := by
  filter_upwards [(e.symm : F →L[𝕜] E).coeFn_compLp u] with a ha
  rw [ha, coe_coe, apply_symm_apply]

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {α 𝕜 E F : Type*} {_ : MeasurableSpace α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Postcomposing $`L^p` classes with an invertible continuous linear map is invertible. -/
theorem IsInvertible.compLpL {L : E →L[𝕜] F} (hL : L.IsInvertible) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure α) : (L.compLpL p μ).IsInvertible := by
  obtain ⟨e, rfl⟩ := hL
  exact ⟨e.compLpL p μ, e.coe_compLpL p μ⟩

end ContinuousLinearMap
