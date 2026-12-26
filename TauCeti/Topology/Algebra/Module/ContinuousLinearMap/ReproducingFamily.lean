/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Expanding a continuous linear form along a reproducing family

Let $`(e_j)` be a finite family of vectors of a topological module $`W` over a commutative semiring
$`R`, and $`(\delta^j)` a family of continuous linear forms on $`W` which reproduces every vector,
$`\sum_j \delta^j(v)\, e_j = v`; a basis and its coordinate forms are an example, and so is a frame
of a vector bundle with its dual frame at a point where the frame is not cut off. Then every
continuous linear form $`L` on $`W` is $`\sum_j L(e_j)\, \delta^j`. This is the continuous
counterpart, for a general reproducing family rather than a basis, of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.Dual.Basis")}`Module.Basis.sum_dual_apply_smul_coord`.

## Main results

* {forward}`ContinuousLinearMap.sum_apply_smul_eq_of_forall_sum_smul_eq`:
  $`\sum_j L(e_j)\, \delta^j = L` when $`\sum_j \delta^j(v)\, e_j = v` for every $`v`.
-/

public section

namespace ContinuousLinearMap

/-- *Expansion of a continuous linear form along a reproducing family.* If the forms $`\delta^j` and
the vectors $`e_j` satisfy $`\sum_j \delta^j(v)\, e_j = v` for every $`v`, then every continuous
linear form {lean}`L` is $`\sum_j L(e_j)\, \delta^j`. -/
theorem sum_apply_smul_eq_of_forall_sum_smul_eq {R W ι : Type*} [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [AddCommMonoid W] [Module R W]
    [TopologicalSpace W] [Fintype ι] (L : W →L[R] R) {e : ι → W} {δ : ι → W →L[R] R}
    (h : ∀ v, ∑ j, δ j v • e j = v) :
    ∑ j, L (e j) • δ j = L := by
  refine ext fun v ↦ ?_
  simpa [mul_comm] using congrArg L (h v)

end ContinuousLinearMap
