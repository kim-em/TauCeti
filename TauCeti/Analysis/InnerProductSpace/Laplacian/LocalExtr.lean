/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.DerivativeTest

import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian at an interior local extremum

At an interior local maximum of a $`C^2` function the Laplacian is nonpositive, and at an interior
local minimum it is nonnegative; this is the second-derivative form of the maximum principle. The
Laplacian is the trace of the Hessian, and {module}`TauCeti.Analysis.Calculus.DerivativeTest` signs
each diagonal Hessian entry at a local extremum.

## Main declarations

* {forward}`TauCeti.laplacian_nonpos_of_isLocalMax` /
  {forward}`TauCeti.laplacian_nonneg_of_isLocalMin`: the Laplacian is nonpositive at a local maximum
  and nonnegative at a local minimum.
* {forward}`TauCeti.not_isLocalMax_of_laplacian_pos` /
  {forward}`TauCeti.not_isLocalMin_of_laplacian_neg`: a strictly subharmonic function
  ($`0 < \Delta f x`) has no interior local maximum, the classical first step of the maximum
  principle; the superharmonic mirror image has no interior local minimum.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {x : E}

/-- *Maximum principle, second-derivative form.* At an interior local maximum of a $`C^2`
function the Laplacian is nonpositive. -/
theorem laplacian_nonpos_of_isLocalMax (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    Δ f x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonpos fun i _ => by
    simpa [iteratedFDeriv_two_apply] using fderiv_fderiv_self_nonpos_of_isLocalMax
      (hf.eventually_differentiableAt (by norm_num)) hmax _

/-- *Minimum principle, second-derivative form.* At an interior local minimum of a $`C^2`
function the Laplacian is nonnegative. -/
theorem laplacian_nonneg_of_isLocalMin (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ Δ f x := by
  simpa [laplacian_neg] using laplacian_nonpos_of_isLocalMax (f := -f) hf.neg hmin.neg

/-- A strictly subharmonic $`C^2` function ({lean}`0 < Δ f x`) has no interior local maximum at
{lean}`x`. This is the classical opening move of the maximum principle. -/
theorem not_isLocalMax_of_laplacian_pos (hf : ContDiffAt ℝ 2 f x) (hlap : 0 < Δ f x) :
    ¬ IsLocalMax f x := fun hmax => (laplacian_nonpos_of_isLocalMax hf hmax).not_gt hlap

/-- A strictly superharmonic $`C^2` function ({lean}`Δ f x < 0`) has no interior local minimum at
{lean}`x`. -/
theorem not_isLocalMin_of_laplacian_neg (hf : ContDiffAt ℝ 2 f x) (hlap : Δ f x < 0) :
    ¬ IsLocalMin f x := fun hmin => (laplacian_nonneg_of_isLocalMin hf hmin).not_gt hlap

end TauCeti
