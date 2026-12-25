/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Slash
public import TauCeti.NumberTheory.ModularForms.Newforms.Descent.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# The descent slash sum at the cusps

Every member of the descent family is the image of a rational matrix
({name (full := TauCeti.descendMatrix_eq_map)}`descendMatrix_eq_map`), so the descent slash sum is a
finite sum of rational slashes, and a function vanishing, resp. bounded, at every cusp keeps that
property after it ({name}`OnePoint.isZeroAt_sum_rat_slash`,
{name}`OnePoint.isBoundedAt_sum_rat_slash`). This is the cusp half of the statement that the descent
sends cusp forms to cusp forms; the other half, invariance, is
{module}`TauCeti.NumberTheory.ModularForms.Newforms.Descent.Sum`.

## Main results

* {forward}`TauCeti.isZeroAt_descendSlash`: the descent slash sum of a function vanishing at every
  cusp vanishes at every cusp.
* {forward}`TauCeti.isBoundedAt_descendSlash`: the same for boundedness.

Corresponds to the source's lemma on Hecke descent for cusp forms of the AINTLIB LeanModularForms
project ([LeanModularForms/StrongMultiplicityOne/HeckeDescent.lean][HeckeDescent], Chris Birkbeck,
commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`), which argues
summand by summand for cusp forms of level $`\Gamma_1(N)`; here the family's rationality feeds the
general finite-sum statement, for any function and any arithmetic group.

[HeckeDescent]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/HeckeDescent.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {p N : ℕ} (k : ℤ) {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {f : ℍ → ℂ}
  {c : OnePoint ℝ}

/-- *The descent slash sum vanishes at every cusp* when the function does. -/
theorem isZeroAt_descendSlash [NeZero p] (hf : ∀ c : OnePoint ℝ, IsCusp c Γ → c.IsZeroAt f k)
    (hc : IsCusp c Γ) : c.IsZeroAt (descendSlash k p N f) k := by
  rw [descendSlash_def]
  simp_rw [descendMatrix_eq_map, ← ModularForm.rat_slash]
  exact OnePoint.isZeroAt_sum_rat_slash k _ _ hf hc

/-- *The descent slash sum is bounded at every cusp* when the function is. -/
theorem isBoundedAt_descendSlash [NeZero p]
    (hf : ∀ c : OnePoint ℝ, IsCusp c Γ → c.IsBoundedAt f k) (hc : IsCusp c Γ) :
    c.IsBoundedAt (descendSlash k p N f) k := by
  rw [descendSlash_def]
  simp_rw [descendMatrix_eq_map, ← ModularForm.rat_slash]
  exact OnePoint.isBoundedAt_sum_rat_slash k _ _ hf hc

end TauCeti
