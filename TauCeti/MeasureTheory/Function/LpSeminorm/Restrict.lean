/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Sets.Opens
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` seminorm and {name}`MeasureTheory.MemLp` under restriction to the top open set

Spaces of functions on an open set $`\Omega : \operatorname{Opens}(\alpha)` are defined over the
restriction ({name}`MeasureTheory.Measure.restrict`) of $`\mu` to $`\Omega`, viewed as a set. When
$`f` itself mentions the restriction ({name}`MeasureTheory.Measure.restrict`) of $`\mu` to the top
open set $`\top` in its type (such as the coercion of an $`L^p` or Sobolev class on $`\top`),
rewriting directly with {name}`MeasureTheory.Measure.restrict_coe_opens_top` produces an ill-typed
motive. The non-dependent lemmas {forward}`TauCeti.eLpNorm_restrict_coe_opens_top` and
{forward}`TauCeti.memLp_restrict_coe_opens_top` rewrite only the measure argument of
{name}`MeasureTheory.eLpNorm` and {name}`MeasureTheory.MemLp`.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {α ε : Type*} {_ : MeasurableSpace α} [TopologicalSpace α] [ENorm ε] [TopologicalSpace ε]

/-- Restricting a measure to {lean}`(⊤ : Opens α)` leaves {name}`eLpNorm` unchanged, without
rewriting inside the function argument. -/
theorem eLpNorm_restrict_coe_opens_top (f : α → ε) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm f p (μ.restrict ((⊤ : Opens α) : Set α)) = eLpNorm f p μ := by
  rw [μ.restrict_coe_opens_top]

/-- Restricting a measure to {lean}`(⊤ : Opens α)` leaves {name}`MemLp` unchanged, without rewriting
inside the function argument. -/
theorem memLp_restrict_coe_opens_top {f : α → ε} {p : ℝ≥0∞} {μ : Measure α} :
    MemLp f p (μ.restrict ((⊤ : Opens α) : Set α)) ↔ MemLp f p μ := by
  rw [μ.restrict_coe_opens_top]

end TauCeti
