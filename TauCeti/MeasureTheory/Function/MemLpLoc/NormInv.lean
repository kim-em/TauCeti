/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Integral.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# Local $`L^p` membership of the inverse norm and of norm powers

On a nontrivial finite-dimensional real normed space $`E` carrying a Borel additive Haar measure,
the singular radial kernel $`x \mapsto \|x\|^{-1}` belongs to {name}`TauCeti.MemLpLoc` p U on a
neighbourhood $`U` of the origin if and only if $`p < \operatorname{finrank}_{\mathbb{R}} E`
({forward}`TauCeti.memLpLoc_norm_inv_iff_lt_finrank`). For finite $`p`, the norm power
$`x \mapsto \|x\|^s` belongs to {name}`TauCeti.MemLpLoc` p U if and only if
$`-\operatorname{finrank}_{\mathbb{R}} E < s \cdot p` ({forward}`TauCeti.memLpLoc_norm_rpow_iff`);
the sufficiency holds on every set $`U`, without nontriviality
({forward}`TauCeti.memLpLoc_norm_rpow`).

These characterizations are kept apart from {module}`TauCeti.MeasureTheory.Function.MemLpLoc`
because their proofs use the radial integral bounds in
{module}`TauCeti.MeasureTheory.Integral.NormRpow`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti

/-- On a nontrivial finite-dimensional real normed space, $`x \mapsto \|x\|^{-1}` belongs to
{name}`MemLpLoc` {lean}`p` {lean}`U` on a neighbourhood {lean}`U` of the origin if and only if
{lean}`p < Module.finrank ℝ E`. -/
theorem memLpLoc_norm_inv_iff_lt_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {U : Set E}
    (hU : U ∈ 𝓝 (0 : E)) :
    MemLpLoc p U (fun x : E => ‖x‖⁻¹) μ ↔ p < Module.finrank ℝ E := by
  refine ⟨fun h => ?_, fun h => memLpLoc_iff.2 fun K _ hK =>
    hK.isBounded.memLp_norm_inv_restrict h⟩
  by_contra! hp
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  exact not_memLp_norm_inv_closedBall hε hp (memLpLoc_iff.1 h _ hεU (isCompact_closedBall 0 ε))

/-- On a finite-dimensional real normed space and for finite {lean}`p`, $`x \mapsto \|x\|^s` belongs
to {name}`MemLpLoc` {lean}`p` {lean}`U` on every set {lean}`U` when
{lean}`-Module.finrank ℝ E < s * p.toReal`. -/
theorem memLpLoc_norm_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {U : Set E} {s : ℝ}
    (hp : p ≠ ∞) (hs : -(Module.finrank ℝ E : ℝ) < s * p.toReal) :
    MemLpLoc p U (fun x : E => ‖x‖ ^ s) μ :=
  memLpLoc_iff.2 fun _ _ hK => hK.isBounded.memLp_norm_rpow_restrict hp hs

/-- On a nontrivial finite-dimensional real normed space and for finite {lean}`p`,
$`x \mapsto \|x\|^s` belongs to {name}`MemLpLoc` {lean}`p` {lean}`U` on a neighbourhood {lean}`U` of
the origin if and only if {lean}`-Module.finrank ℝ E < s * p.toReal`. -/
theorem memLpLoc_norm_rpow_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {U : Set E} {s : ℝ}
    (hU : U ∈ 𝓝 (0 : E)) (hp : p ≠ ∞) :
    MemLpLoc p U (fun x : E => ‖x‖ ^ s) μ ↔ -(Module.finrank ℝ E : ℝ) < s * p.toReal := by
  refine ⟨fun h => ?_, memLpLoc_norm_rpow hp⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  exact (isBounded_closedBall.memLp_norm_rpow_restrict_iff (closedBall_mem_nhds 0 hε) hp).1
    (memLpLoc_iff.1 h _ hεU (isCompact_closedBall 0 ε))

end TauCeti
