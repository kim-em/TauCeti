/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Generated
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Ring.Semireal
import scripts.DocRoles

set_option doc.verso true

/-!
# The Archimedean criterion and compactness in polynomial rings

For generators $`g` of type {forward_lean}`Fin k → MvPolynomial ι ℝ`, $`K(g)`
({forward_lean}`TauCeti.basicClosedSet g`) is the basic closed semi-algebraic set
$`\{x \mid g_1(x) \ge 0, \ldots, g_k(x) \ge 0\}`. Every element of the generated quadratic module
$`Q(g)` ({name}`TauCeti.quadraticModuleOf` of $`g`) or of the generated preprime $`P(g)`
({name}`TauCeti.preprimeOf` of $`g`) is nonnegative on $`K(g)`
({forward}`TauCeti.eval_nonneg_of_mem_quadraticModuleOf` and
{forward}`TauCeti.eval_nonneg_of_mem_preprimeOf`).

A quadratic module $`Q` of $`\mathbb{R}[x_1, \ldots, x_d]` is Archimedean exactly when it contains
$`N - \sum_i x_i^2` for some $`N`, and exactly when it contains some $`N_i - x_i^2` for each $`i`
({forward}`TauCeti.IsQuadraticModule.isArchimedeanCone_iff`), because the variables generate the
polynomial ring. If $`Q(g)` is Archimedean, $`K(g)` is compact
({forward}`TauCeti.isCompact_basicClosedSet`), since each $`N_i - x_i^2 \ge 0` on $`K(g)`; this
holds for any set of variables.

## Main definitions

* {forward_lean}`TauCeti.basicClosedSet g`: $`K(g)`.

## Main statements

* {forward}`TauCeti.IsQuadraticModule.isArchimedeanCone_iff`: the Archimedean criterion.
* {forward}`TauCeti.isCompact_basicClosedSet`: $`K(g)` is compact when $`Q(g)` is Archimedean.

The compactness argument is adapted from B. Braams, lean-POLY,
{url}`https://github.com/bjbraams/lean-POLY`, file POLY/Positivity/Archimedean.lean.

## References

* K. Schmüdgen, _The Moment Problem_, Graduate Texts in Mathematics 277, Springer, 2017, (12.3),
  p. 284, Corollaries 12.8 and 12.9, pp. 287-288.
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι : Type*}

/-- The basic closed semi-algebraic set $`K(g) = \{x \mid g_1(x) \ge 0, \ldots, g_k(x) \ge 0\}`
(Schmüdgen, (12.3)). -/
def basicClosedSet {k : ℕ} (g : Fin k → MvPolynomial ι ℝ) : Set (ι → ℝ) :=
  {x | ∀ j, 0 ≤ eval x (g j)}

variable {k : ℕ} {g : Fin k → MvPolynomial ι ℝ}

/-- Membership in $`K(g)`. -/
@[simp]
theorem mem_basicClosedSet {x : ι → ℝ} : x ∈ basicClosedSet g ↔ ∀ j, 0 ≤ eval x (g j) :=
  Iff.rfl

/-- With no generators, $`K` is the whole space. -/
@[simp]
theorem basicClosedSet_fin_zero (g : Fin 0 → MvPolynomial ι ℝ) : basicClosedSet g = Set.univ :=
  Set.eq_univ_of_forall fun _ j => j.elim0

/-- Every element of $`Q(g)` is nonnegative on $`K(g)`. -/
theorem eval_nonneg_of_mem_quadraticModuleOf {x : ι → ℝ} (hx : x ∈ basicClosedSet g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ quadraticModuleOf g) : 0 ≤ eval x p := by
  obtain ⟨s, hs, rfl⟩ := mem_quadraticModuleOf.1 hp
  have h (j) : 0 ≤ eval x (s j) := ((hs j).map (eval x)).nonneg
  simp only [map_add, map_sum, map_mul]
  exact add_nonneg (h 0) (Finset.sum_nonneg fun j _ => mul_nonneg (h _) (hx j))

/-- Every element of $`P(g)` is nonnegative on $`K(g)`. -/
theorem eval_nonneg_of_mem_preprimeOf {x : ι → ℝ} (hx : x ∈ basicClosedSet g)
    {p : MvPolynomial ι ℝ} (hp : p ∈ preprimeOf g) : 0 ≤ eval x p := by
  obtain ⟨c, hc, rfl⟩ := mem_preprimeOf.1 hp
  simp only [Finsupp.sum, map_sum, map_mul, MvPolynomial.algebraMap_eq, eval_C, map_prod, map_pow]
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg (hc n) (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)

/-- $`K(g)` is closed. -/
theorem isClosed_basicClosedSet (g : Fin k → MvPolynomial ι ℝ) : IsClosed (basicClosedSet g) := by
  have : basicClosedSet g = ⋂ j, {x | 0 ≤ eval x (g j)} := by ext; simp
  rw [this]
  exact isClosed_iInter fun j => isClosed_le continuous_const (MvPolynomial.continuous_eval _)

/-- *Compactness* (Schmüdgen, Corollary 12.9): if $`Q(g)` is Archimedean, then $`K(g)` is compact,
since some $`N_i - x_i^2 \in Q(g)` is nonnegative on $`K(g)` for each $`i`, so $`K(g)` lies in a
closed box. The set of variables may be infinite (product topology). -/
theorem isCompact_basicClosedSet (h : IsArchimedeanCone (quadraticModuleOf g)) :
    IsCompact (basicClosedSet g) := by
  choose N hN using ((isQuadraticModule_quadraticModuleOf g).isArchimedeanCone_iff_forall_sub_sq_mem
    (MvPolynomial.adjoin_range_X (σ := ι) (R := ℝ))).1 h
  refine (isCompact_univ_pi fun i => isCompact_Icc (a := -√(N i)) (b := √(N i))).of_isClosed_subset
    (isClosed_basicClosedSet g) fun x hx i _ => ?_
  have hxi : x i ^ 2 ≤ N i := by
    simpa [sub_nonneg] using eval_nonneg_of_mem_quadraticModuleOf hx (hN i)
  exact abs_le.1 (Real.abs_le_sqrt hxi)

variable [Fintype ι]

/-- *The Archimedean criterion* (Schmüdgen, Corollary 12.8): a quadratic module {lean}`Q` of
$`\mathbb{R}[x_1, \ldots, x_d]` is Archimedean exactly when $`N - \sum_i x_i^2 \in Q` for some $`N`,
and exactly when for each $`i` some $`N_i - x_i^2 \in Q`. -/
theorem IsQuadraticModule.isArchimedeanCone_iff {Q : Set (MvPolynomial ι ℝ)}
    (hQ : IsQuadraticModule Q) :
    (IsArchimedeanCone Q ↔ ∃ N : ℝ, C N - ∑ i, X i ^ 2 ∈ Q) ∧
      (IsArchimedeanCone Q ↔ ∀ i, ∃ N : ℝ, C N - X i ^ 2 ∈ Q) := by
  have hX := MvPolynomial.adjoin_range_X (σ := ι) (R := ℝ)
  simpa only [MvPolynomial.algebraMap_eq] using
    ⟨hQ.isArchimedeanCone_iff_exists_sub_sum_sq_mem hX,
      hQ.isArchimedeanCone_iff_forall_sub_sq_mem hX⟩

end TauCeti
