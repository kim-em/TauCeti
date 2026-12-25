/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Exchanging index pairs in a doubly contracted sum

For a symmetric matrix $`g`, a four-index sum weighted by $`g^{\mu}a g^{\nu}b` is unchanged when the
index pair $`(\mu, \nu)` is exchanged with the pair $`(a, b)`:

$`\sum_{\mu,\nu,a,b} g^{\mu a} g^{\nu b} \Phi_{ab}^{\mu\nu} = \sum_{\mu,\nu,a,b} g^{\mu a} g^{\nu b} \Phi_{\mu\nu}^{ab}`.

This is the step that makes the two factors of a metric contraction such as $`F_{\mu}\nu F^{\mu}\nu`
contribute equally to its variation.

## Main results

* {forward}`Matrix.IsSymm.sum_sum_sum_sum_mul_smul_swap`: the exchange of the two index pairs.
-/

public section

namespace Matrix

/-- For a symmetric matrix {lean}`g`, the index pairs $`(\mu, \nu)` and $`(a, b)` may be exchanged
in a sum weighted by $`g^{\mu}a g^{\nu}b`. -/
theorem IsSymm.sum_sum_sum_sum_mul_smul_swap {ι R M : Type*} [Fintype ι] [Mul R]
    [AddCommMonoid M] [SMul R M] {g : Matrix ι ι R} (hg : g.IsSymm) (Φ : ι → ι → ι → ι → M) :
    ∑ μ, ∑ ν, ∑ a, ∑ b, (g μ a * g ν b) • Φ a b μ ν =
      ∑ μ, ∑ ν, ∑ a, ∑ b, (g μ a * g ν b) • Φ μ ν a b := by
  have h (f : ι → ι → ι → ι → M) :
      ∑ μ, ∑ ν, ∑ a, ∑ b, f μ ν a b = ∑ p : ι × ι, ∑ q : ι × ι, f p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h, h, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun p ↦ Fintype.sum_congr _ _ fun q ↦ ?_
  rw [hg.apply p.1 q.1, hg.apply p.2 q.2]

end Matrix
