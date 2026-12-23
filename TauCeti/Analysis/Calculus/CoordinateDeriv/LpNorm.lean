/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` norms of derivatives of partial derivatives

On $`\mathbb{R}^n`, with respect to any measure $`\mu`, the derivatives of order $`i` of the first
partial derivatives $`\partial_j f` and the derivative of order $`i + 1` of $`f` control each other
in $`L^p(\mu)`:

* $`\|D^i (\partial_j f)\|_p \le \|D^{i+1} f\|_p`
  ({forward}`TauCeti.lpNorm_iteratedFDeriv_coordinateDeriv_le`), and in particular
  $`D^i (\partial_j f) \in L^p` when $`D^{i+1} f \in L^p`
  ({forward}`TauCeti.memLp_iteratedFDeriv_coordinateDeriv`), so that the partial derivatives of a
  smooth function with all derivatives in $`L^p` are again such functions
  ({forward}`TauCeti.memLp_iteratedFDeriv_coordinateDeriv_of_forall`);
* $`\|D^{i+1} f\|_p \le \sum_j \|D^i (\partial_j f)\|_p` for $`1 \le p`
  ({forward}`TauCeti.lpNorm_iteratedFDeriv_succ_le_sum_coordinateDeriv`).

They are the $`L^p` forms of the pointwise bounds
{name}`TauCeti.norm_iteratedFDeriv_coordinateDeriv_le` and
{name}`TauCeti.norm_iteratedFDeriv_succ_le_sum_coordinateDeriv`.
-/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} {μ : Measure (CoordinateSpace n)}

/-- A derivative of order {lean}`i` of a partial derivative of a $`C^{i+1}` function {lean}`f` is in
$`L^p(\mu)` if the derivative of order $`i + 1` of {lean}`f` is. -/
theorem memLp_iteratedFDeriv_coordinateDeriv {i : ℕ} {f : CoordinateSpace n → F}
    (hf : ContDiff ℝ (i + 1) f) (hfm : MemLp (iteratedFDeriv ℝ (i + 1) f) p μ) (j : Fin n) :
    MemLp (iteratedFDeriv ℝ i (coordinateDeriv [j] f)) p μ :=
  hfm.of_le ((hf.coordinateDeriv_of_le [j] (by simp)).continuous_iteratedFDeriv
      le_rfl).aestronglyMeasurable
    (.of_forall (norm_iteratedFDeriv_coordinateDeriv_le hf j))

/-- The partial derivatives of a smooth function with all derivatives in $`L^p(\mu)` again have all
derivatives in $`L^p(\mu)`. -/
theorem memLp_iteratedFDeriv_coordinateDeriv_of_forall {f : CoordinateSpace n → F}
    (hf : ContDiff ℝ ∞ f) (hfm : ∀ i, MemLp (iteratedFDeriv ℝ i f) p μ) (j : Fin n) (i : ℕ) :
    MemLp (iteratedFDeriv ℝ i (coordinateDeriv [j] f)) p μ :=
  memLp_iteratedFDeriv_coordinateDeriv (hf.of_le (by exact_mod_cast le_top)) (hfm _) j

/-- The $`L^p(\mu)` norm of a derivative of order {lean}`i` of a partial derivative of a $`C^{i+1}`
function {lean}`f` is at most that of the derivative of order $`i + 1` of {lean}`f`,
$`\|D^i (\partial_j f)\|_p \le \|D^{i+1} f\|_p`, when the latter is in $`L^p(\mu)`. -/
theorem lpNorm_iteratedFDeriv_coordinateDeriv_le {i : ℕ} {f : CoordinateSpace n → F}
    (hf : ContDiff ℝ (i + 1) f) (hfm : MemLp (iteratedFDeriv ℝ (i + 1) f) p μ) (j : Fin n) :
    lpNorm (iteratedFDeriv ℝ i (coordinateDeriv [j] f)) p μ ≤
      lpNorm (iteratedFDeriv ℝ (i + 1) f) p μ :=
  (lpNorm_le_mul_lpNorm_of_ae_le_mul
    (memLp_iteratedFDeriv_coordinateDeriv hf hfm j).aestronglyMeasurable hfm
    (.of_forall fun x ↦ (norm_iteratedFDeriv_coordinateDeriv_le hf j x).trans_eq
      (one_mul _).symm)).trans_eq (one_mul _)

/-- For $`1 \le p`, the $`L^p(\mu)` norm of the derivative of order $`i + 1` of a $`C^{i+1}`
function is at most the sum of the $`L^p(\mu)` norms of the derivatives of order {lean}`i` of its
partial derivatives, $`\|D^{i+1} f\|_p \le \sum_j \|D^i (\partial_j f)\|_p`. -/
theorem lpNorm_iteratedFDeriv_succ_le_sum_coordinateDeriv {i : ℕ} {f : CoordinateSpace n → F}
    (hf : ContDiff ℝ (i + 1) f) (hp : 1 ≤ p) :
    lpNorm (iteratedFDeriv ℝ (i + 1) f) p μ ≤
      ∑ j, lpNorm (iteratedFDeriv ℝ i (coordinateDeriv [j] f)) p μ :=
  lpNorm_le_sum_lpNorm_of_ae_le_sum hp
    (fun j _ ↦ ((hf.coordinateDeriv_of_le [j] (by simp)).continuous_iteratedFDeriv
      le_rfl).aestronglyMeasurable)
    (fun j _ ↦ .of_forall (norm_iteratedFDeriv_coordinateDeriv_le hf j))
    (.of_forall (norm_iteratedFDeriv_succ_le_sum_coordinateDeriv hf))

end TauCeti
