/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Order.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# The largest norm along an orbit

For a group $`K` acting on a seminormed group $`E`, the largest norm along the orbit of $`v` is
$`\|v\|_K = \sup_k \|k \cdot v\|` ({forward}`MulAction.orbitSupNorm`). It is constant on orbits
({forward}`MulAction.orbitSupNorm_smul`) and, when $`E` is a real normed space and $`K` commutes
with the real scalars, positively homogeneous ({forward}`MulAction.orbitSupNorm_real_smul`). For a
compact group acting continuously it is a genuine supremum: it bounds every $`\|k \cdot v\|`
({forward}`MulAction.norm_smul_le_orbitSupNorm`), in particular the norm
({forward}`MulAction.norm_le_orbitSupNorm`), it is the least such bound
({forward}`MulAction.orbitSupNorm_le`), and it is continuous
({forward}`MulAction.continuous_orbitSupNorm`). It is thus a continuous $`K`-invariant function
bounded below by the norm.

## Main definitions

* {forward}`MulAction.orbitSupNorm`: the largest norm $`\sup_k \|k \cdot v\|` along an orbit.
-/

public section

noncomputable section

namespace MulAction

variable (K : Type*) {E : Type*} [Group K] [SeminormedAddCommGroup E] [MulAction K E]

/-- The largest norm $`\|v\|_K = \sup_k \|k \cdot v\|` along the orbit of {lean}`v`. For a compact
group acting continuously it is a continuous {lean}`K`-invariant function bounded below by the norm
({forward}`MulAction.continuous_orbitSupNorm`, {forward}`MulAction.orbitSupNorm_smul`,
{forward}`MulAction.norm_le_orbitSupNorm`). -/
def orbitSupNorm (v : E) : ℝ :=
  ⨆ k : K, ‖k • v‖

variable {K}

/-- The largest norm along an orbit is the supremum of the norms along the orbit. -/
theorem orbitSupNorm_def (v : E) : orbitSupNorm K v = ⨆ k : K, ‖k • v‖ :=
  (rfl)

/-- The largest norm along an orbit is constant on the orbit. -/
@[simp]
theorem orbitSupNorm_smul (k : K) (v : E) : orbitSupNorm K (k • v) = orbitSupNorm K v := by
  simp only [orbitSupNorm, smul_smul]
  exact (Equiv.mulRight k).surjective.iSup_comp fun g ↦ ‖g • v‖

/-- The largest norm along an orbit is positively homogeneous, when the group commutes with the
real scalars. -/
theorem orbitSupNorm_real_smul [NormedSpace ℝ E] [SMulCommClass K ℝ E] {t : ℝ} (ht : 0 ≤ t)
    (v : E) : orbitSupNorm K (t • v) = t * orbitSupNorm K v := by
  simp only [orbitSupNorm, smul_comm _ t, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm

/-- The largest norm along an orbit is at most any common bound of the norms along the orbit. -/
theorem orbitSupNorm_le {v : E} {C : ℝ} (h : ∀ k : K, ‖k • v‖ ≤ C) : orbitSupNorm K v ≤ C :=
  ciSup_le h

variable [TopologicalSpace K] [CompactSpace K] [ContinuousSMul K E]

/-- For a compact group acting continuously, the norm of every point of an orbit is at most the
largest norm along the orbit. -/
theorem norm_smul_le_orbitSupNorm (k : K) (v : E) : ‖k • v‖ ≤ orbitSupNorm K v :=
  le_ciSup (isCompact_range (continuous_id.smul continuous_const).norm).bddAbove k

/-- For a compact group acting continuously, the norm is at most the largest norm along the
orbit. -/
theorem norm_le_orbitSupNorm (v : E) : ‖v‖ ≤ orbitSupNorm K v := by
  simpa using norm_smul_le_orbitSupNorm (1 : K) v

/-- For a compact group acting continuously, the largest norm along an orbit is continuous. -/
theorem continuous_orbitSupNorm : Continuous (orbitSupNorm K : E → ℝ) := by
  have h := isCompact_univ.continuous_sSup (f := fun (v : E) (k : K) ↦ ‖k • v‖)
    (continuous_snd.smul continuous_fst).norm
  simpa only [Set.image_univ, sSup_range, ← orbitSupNorm_def] using h

end MulAction
