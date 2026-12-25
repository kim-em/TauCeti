/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.Derivation
import scripts.DocRoles

set_option doc.verso true

/-!
# Replacing one basis vector by an arbitrary vector

Let $`f` be an alternating map of $`n + 1` arguments and $`b` a basis indexed by
{forward_lean}`Fin (n + 1)`. Evaluating $`f` on a vector $`w` followed by the basis with its $`i`-th
vector removed gives $`(-1)^i` times the $`i`-th coordinate of $`w`, times $`f(b)`. This is the
coordinate formula for the contraction of a top-degree form with a vector, the alternating-map form
of Cramer's rule.

In any degree, {forward}`AlternatingMap.alternatizeUncurryFin_curryLeft_comp` identifies the
alternation of contractions $`v \mapsto \iota_{A v} \omega` with the derivation
$`\operatorname{alternatingDerivation}(A)(\omega)`. This identity holds over any commutative ring.
-/

public section

namespace AlternatingMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N] {n : ℕ}

/-- Evaluating an alternating map on {lean}`w` followed by the basis {lean}`b` with its {lean}`i`-th
vector removed gives $`(-1)^i` times the {lean}`i`-th coordinate of {lean}`w` times the value on
{lean}`b`. -/
theorem map_vecCons_removeNth_basis (f : M [⋀^Fin (n + 1)]→ₗ[R] N)
    (b : Module.Basis (Fin (n + 1)) R M) (w : M) (i : Fin (n + 1)) :
    f (Matrix.vecCons w (i.removeNth b)) = ((-1) ^ (i : ℕ) * b.repr w i) • f b := by
  classical
  -- Move `w` into the `i`-th slot, then expand it in the basis: only its `i`-th coordinate
  -- survives, since every other basis vector already occurs among the remaining arguments.
  rw [← f.neg_one_pow_smul_map_insertNth, Fin.insertNth_removeNth]
  conv_lhs => rw [← b.sum_repr w]
  rw [f.map_update_sum_smul b (Finset.mem_univ i)]
  simp [mul_smul, ← Int.cast_smul_eq_zsmul R]

/-- Alternating the contractions $`v \mapsto \iota_{A v} \omega` is the derivation of {lean}`A` on
{lean}`ω`, over any commutative ring. -/
theorem alternatizeUncurryFin_curryLeft_comp (ω : M [⋀^Fin (n + 1)]→ₗ[R] N) (A : M →ₗ[R] M) :
    alternatizeUncurryFin (ω.curryLeft.comp A) = A.alternatingDerivation ω := by
  ext v
  rw [alternatizeUncurryFin_apply, LinearMap.alternatingDerivation_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, curryLeft_apply_apply, ← Fin.insertNth_removeNth,
    map_insertNth]

end AlternatingMap
