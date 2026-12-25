/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspaces of $`L^p` multiplication operators

When an essentially bounded scalar symbol $`a : \operatorname{Lp}(\mathbb{k}, \infty, \mu)` avoids a
scalar $`c : \mathbb{k}` almost everywhere, {name}`MeasureTheory.Lp.multiplicationOperator` applied
to $`a` has trivial $`c`-eigenspace on $`\operatorname{Lp}(E, p, \mu)` ($`1 \le p \le \infty`).

## Main results

* {forward}`MeasureTheory.Lp.eq_zero_of_multiplicationOperator_eq_smul`: any $`c`-eigenvector
  vanishes when $`\forall^{\mathrm{ae}} x \,\partial\mu,\ a(x) \ne c`.
* {forward}`MeasureTheory.Lp.not_hasEigenvalue_multiplicationOperator`: $`c` is not an eigenvalue of
  $`\operatorname{multiplicationOperator}(a)` when
  $`\forall^{\mathrm{ae}} x \,\partial\mu,\ a(x) \ne c`.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a symbol {lean}`(a : Lp 𝕜 ∞ μ)` avoids {lean}`c` almost everywhere, then
$`\operatorname{multiplicationOperator}(a)` on {lean}`Lp E p μ` has trivial {lean}`c`-eigenspace. -/
theorem eq_zero_of_multiplicationOperator_eq_smul
    {a : Lp 𝕜 ∞ μ} {c : 𝕜} (ha : ∀ᵐ x ∂μ, a x ≠ c) {f : Lp E p μ}
    (hf : multiplicationOperator a f = c • f) : f = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [(Lp.ext_iff.mp hf.symm).trans (multiplicationOperator_ae a f),
    Lp.coeFn_smul c f, ha] with x hmul hsmul hne
  have heq : (a x - c) • f x = 0 := by
    rw [sub_smul, ← hmul, hsmul, Pi.smul_apply, sub_self]
  exact (smul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne)

/-- If a symbol {lean}`(a : Lp 𝕜 ∞ μ)` avoids {lean}`c` almost everywhere, then {lean}`c` is not an
eigenvalue of $`\operatorname{multiplicationOperator}(a)` on {lean}`Lp E p μ`. -/
theorem not_hasEigenvalue_multiplicationOperator
    (a : Lp 𝕜 ∞ μ) {c : 𝕜} (ha : ∀ᵐ x ∂μ, a x ≠ c) :
    ¬ Module.End.HasEigenvalue (multiplicationOperator (E := E) (p := p) a).toLinearMap c := by
  intro hc
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  exact hv0 <| eq_zero_of_multiplicationOperator_eq_smul ha (Module.End.mem_eigenspace_iff.mp hv)

end MeasureTheory.Lp

end
