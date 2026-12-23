/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.HasseDerivBound
public import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde
import scripts.DocRoles

set_option doc.verso true

/-!
# Entry bounds for confluent Vandermonde matrices

The row of the jet $`\langle i, k\rangle` of the confluent Vandermonde matrix with nodes $`a` is the
family $`j \mapsto D^k (X^j) (a i)`, whose entries are bounded by
$`\operatorname{choose}(j, k) \cdot \|a(i)\|^{j - k}` in
{module}`TauCeti.Analysis.Polynomial.HasseDerivBound`. This file turns node bounds into row bounds
on the entries of {name}`Matrix.confluentVandermonde` $`a` $`m`, in the form consumed by
row-dependent determinant bounds.

## Main results

* {forward}`Matrix.norm_confluentVandermonde_le`: node bounds $`\|a i\| \le N i` and bounds
  $`B \rho` on $`\operatorname{choose}(j, k) \cdot N(i)^{j - k}` over the exponents
  $`j < \sum_i m(i)` bound the entries of the row {forward_lean}`ρ = finSigmaFinEquiv ⟨i, k⟩` of
  {name}`Matrix.confluentVandermonde` $`a` $`m`.
-/

public section

namespace Matrix

variable {R : Type*} [SeminormedRing R] [NormOneClass R] {r : ℕ}

/-- The row bounds of a confluent Vandermonde matrix: if $`\|a i\| \le N i` for every node and
{lean}`B ρ` bounds $`\operatorname{choose}(j, k) \cdot N(i)^{j - k}` for every exponent
{lean}`j < ∑ i, m i`, where {forward_lean}`ρ = finSigmaFinEquiv ⟨i, k⟩`, then {lean}`B ρ` bounds
every entry of the row {lean}`ρ`. -/
theorem norm_confluentVandermonde_le {a : Fin r → R} {m : Fin r → ℕ} {N : Fin r → ℝ}
    (hN : ∀ i, ‖a i‖ ≤ N i) {B : Fin (∑ i, m i) → ℝ}
    (hB : ∀ i (k : Fin (m i)), ∀ j < ∑ i, m i,
      (j.choose k : ℝ) * N i ^ (j - k) ≤ B (finSigmaFinEquiv ⟨i, k⟩))
    (ρ j : Fin (∑ i, m i)) :
    ‖confluentVandermonde a m ρ j‖ ≤ B ρ := by
  obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective ρ
  rw [confluentVandermonde_apply, Equiv.symm_apply_apply]
  refine (Polynomial.norm_eval_hasseDeriv_X_pow_le k j (a i)).trans
    (le_trans ?_ (hB i k j j.isLt))
  gcongr
  exact hN i

end Matrix
