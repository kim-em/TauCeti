/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivatives of the sigmoid in the bounded Hölder spaces $`C_b^{k,\alpha}(\mathbb{R})`

Every derivative of the sigmoid $`\sigma x = 1 / (1 + \exp (-x))` is a polynomial in $`\sigma`,
hence bounded, and Lipschitz since the next derivative is bounded too
({name}`Real.exists_abs_iteratedDeriv_sigmoid_le`, {name}`Real.memHolder_iteratedDeriv_sigmoid`). So
for $`\alpha \le 1` every derivative $`\sigma^{(n)}` lies in $`C_b^{k,\alpha}(\mathbb{R})` for every
$`k` ({forward}`TauCeti.CkHolderSpace.exists_coe_eq_iteratedDeriv_sigmoid`).

Since $`\sigma` is the derivative of {lean}`fun x : ℝ => Real.log (1 + Real.exp x)`, this says that
the logarithm of the weight $`1 + \exp x`, which is unbounded, has derivatives of every positive
order in $`C_b^{k,\alpha}(\mathbb{R})`. This is the hypothesis under which, at every order,
multiplication by this weight identifies the unweighted space $`C_{\mathrm{par},b}^{k+2+\alpha}`
with the weighted class $`u / (1 + \exp x) \in C_{\mathrm{par},b}^{k+2+\alpha}`, while the
conjugated coefficients remain in the unweighted coefficient space $`C_{\mathrm{par},b}^{k+\alpha}`.
-/

public section

noncomputable section

open Real
open scoped NNReal

namespace TauCeti.CkHolderSpace

variable {k : ℕ} {α : ℝ≥0}

/-- For $`\alpha \le 1`, every derivative $`\sigma^{(n)}` of the sigmoid is a bounded
$`C^{k,\alpha}` map on $`\mathbb{R}` for every {lean}`k`. -/
theorem exists_coe_eq_iteratedDeriv_sigmoid (hα : α ≤ 1) (n : ℕ) :
    ∃ f : CkHolderSpace k α ℝ ℝ, ⇑f = iteratedDeriv n sigmoid := by
  have hd (i : ℕ) : iteratedDeriv i (iteratedDeriv n sigmoid) = iteratedDeriv (i + n) sigmoid := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  obtain ⟨C, hC⟩ := memHolder_iteratedDeriv_sigmoid (k + n) hα
  have hσ : ContDiff ℝ k (iteratedDeriv n sigmoid) := by
    rw [iteratedDeriv_eq_iterate]
    exact ((contDiff_sigmoid.of_le le_top).iterate_deriv n).of_le (by exact_mod_cast le_top)
  refine ⟨ofContDiff _ hσ (fun i _ ↦ ?_) ⟨C, ?_⟩, coe_ofContDiff _ _ _ _⟩
  · obtain ⟨C', hC'⟩ := exists_abs_iteratedDeriv_sigmoid_le (i + n)
    exact ⟨C', fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd, Real.norm_eq_abs]
      exact hC' x⟩
  · rw [iteratedFDeriv_eq_equiv_comp, hd, (LinearIsometryEquiv.isometry _).holderWith_comp_iff]
    exact hC

end TauCeti.CkHolderSpace
