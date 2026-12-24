/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Strip.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiating the translation action on $`W^{1,p}` of the cylinder

Translation in the $`s` direction acts on the Sobolev space $`W^{1,p}(\mathbb{R} \times S^1, V)` of
the cylinder by linear isometries ({name}`TauCeti.StripSobolev.translate`). Its orbit maps lose a
derivative: the value $`b \mapsto \xi (\cdot + b, \cdot)` of the translates of an element $`\xi` is
differentiable as a map into $`L^p(\mathbb{R} \times S^1, V)`, with derivative the translate of the
$`s`-derivative $`\xi_s` ({forward}`TauCeti.CylinderSobolev.hasDerivAt_valueL_translate`), and for
$`p < \infty` it is continuously differentiable
({forward}`TauCeti.CylinderSobolev.contDiff_valueL_translate`). For $`p = \infty` the space is only
the closure of the test sections, not $`W^{1,\infty}`. These are the cylinder cases of
{name}`TauCeti.StripSobolev.hasDerivAt_fst_translateLp` and
{name}`TauCeti.StripSobolev.contDiff_fst_translateLp`: the test sections of the cylinder are $`C^2`
and vanish for $`|s|` large.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The test sections of the cylinder are $`C^1` and vanish for $`|s|` large. -/
private theorem contDiff_and_exists_of_mem_testSection {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection V) :
    ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  ⟨(mem_testSection_iff.1 hξ).1.of_le (by norm_num), (mem_testSection_iff.1 hξ).2.2⟩

/-- *The derivative of the translation orbit in $`W^{1,p}(\mathbb{R} \times S^1, V)`.* For every
$`1 \le p \le \infty`, the value $`b \mapsto \xi (\cdot + b, \cdot)` of the translates of an element
$`\xi` of {lean}`TauCeti.CylinderSobolev.W1p V p` has derivative $`\xi_s (\cdot + a, \cdot)` in
$`L^p(\mathbb{R} \times S^1, V)` at every {lean}`a`. For $`p < \infty` this is the Sobolev space of
the cylinder; for $`p = \infty` it is only the closure of the test sections, not $`W^{1,\infty}`. -/
theorem hasDerivAt_valueL_translate (x : W1p V p) (a : ℝ) :
    HasDerivAt (fun b : ℝ ↦ valueL p (translate p (testSection V) b x))
      (derivSL p (translate p (testSection V) a x)) a := by
  simp only [valueL_eq_compLpL, derivSL_eq_compLpL, coe_translate]
  exact hasDerivAt_fst_translateLp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property a

/-- *The translation orbit in $`W^{1,p}(\mathbb{R} \times S^1, V)` is $`C^1` into $`L^p`* for
$`p < \infty`. -/
theorem contDiff_valueL_translate (hp : p ≠ ∞) (x : W1p V p) :
    ContDiff ℝ 1 fun b : ℝ ↦ valueL p (translate p (testSection V) b x) := by
  simp only [valueL_eq_compLpL, coe_translate]
  exact contDiff_fst_translateLp hp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property

end TauCeti.CylinderSobolev
