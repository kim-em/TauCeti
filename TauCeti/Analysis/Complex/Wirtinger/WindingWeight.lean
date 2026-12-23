/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Green.WindingWeight.Cycle
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrability of winding weights against Wirtinger derivatives

For a contour cycle $`C` lying in an open set $`U` ($`C` lies in $`U`) and null-homologous in $`U`
({forward_lean (ns := TauCeti.Contour.Cycle)}`(C : Cycle).IsNullHomologous (U : Set ℂ)`), and a
map $`F : \mathbb{C} \to E` that is real $`C^1` on $`U` ({name}`ContDiffOn` of order $`1` over
$`\mathbb{R}` on $`U`), the trace-zero winding weight {name}`TauCeti.Contour.Cycle.windingWeight` of
$`C` multiplied by $`\partial F` or $`\bar\partial F` is integrable on $`U`.

## Main results

* {forward}`TauCeti.Contour.Cycle.integrableOn_windingWeight_smul_conjWirtingerDeriv`
* {forward}`TauCeti.Contour.Cycle.integrableOn_windingWeight_smul_wirtingerDeriv`
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.Contour.Cycle

/-- For {lean}`C` in an open set {lean}`U` and null-homologous in {lean}`U`,
{name}`TauCeti.Contour.Cycle.windingWeight` of $`C` at $`z`, times $`\bar\partial F(z)` is
integrable on {lean}`U` whenever {lean}`F` is real $`C^1` on {lean}`U`. -/
theorem integrableOn_windingWeight_smul_conjWirtingerDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (C : Cycle) {U : Set ℂ} {F : ℂ → E} (hU : IsOpen U) (htrace : C.IsIn U)
    (hnull : C.IsNullHomologous U) (hF : ContDiffOn ℝ 1 F U) :
    IntegrableOn (fun z ↦ C.windingWeight z • conjWirtingerDeriv F z 1) U :=
  C.integrableOn_windingWeight_smul htrace hnull
    (hF.conjWirtingerDeriv_apply_of_isOpen hU (m := 0) (by simp) 1).continuousOn

/-- For {lean}`C` in an open set {lean}`U` and null-homologous in {lean}`U`,
{lean}`fun z ↦ C.windingWeight z • wirtingerDeriv F z 1` is integrable on {lean}`U` whenever
{lean}`F` is real $`C^1` on {lean}`U`. -/
theorem integrableOn_windingWeight_smul_wirtingerDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (C : Cycle) {U : Set ℂ} {F : ℂ → E} (hU : IsOpen U) (htrace : C.IsIn U)
    (hnull : C.IsNullHomologous U) (hF : ContDiffOn ℝ 1 F U) :
    IntegrableOn (fun z ↦ C.windingWeight z • wirtingerDeriv F z 1) U :=
  C.integrableOn_windingWeight_smul htrace hnull
    (hF.wirtingerDeriv_apply_of_isOpen hU (m := 0) (by simp) 1).continuousOn

end TauCeti.Contour.Cycle

end
