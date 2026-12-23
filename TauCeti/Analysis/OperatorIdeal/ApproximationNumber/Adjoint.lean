/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint invariance of approximation numbers

For a bounded operator $`T`, a continuous $`\Bbbk`-linear map from $`E` to $`F`, between Hilbert
spaces over $`\mathbb{R}` or $`\mathbb{C}`, the operator and its adjoint have the same approximation
numbers: $`a_n(T^\dagger) = a_n(T)`. Taking adjoints is an isometry for the operator norm, and it
preserves the maps of rank at most $`n` ({name}`ContinuousLinearMap.rank_adjoint_le_iff`), so it
carries the infimum defining $`a_n(T)` onto the one defining $`a_n(T^\dagger)`. Summing over the
first $`k` indices, the Ky Fan gauges agree as well.

On finite-dimensional spaces this is the adjoint invariance of singular values; in general it is
the reason the operator ideals built from the approximation numbers are closed under adjoints.

## Main declarations

* {forward}`ContinuousLinearMap.singularValue_adjoint`: $`a_n(T^\dagger) = a_n(T)`.
* {forward}`ContinuousLinearMap.kyFanGauge_adjoint`: $`K_k(T^\dagger) = K_k(T)`.

## References

* A. Pietsch, _Eigenvalues and s-Numbers_, Cambridge Studies in Advanced Mathematics 13,
  Cambridge University Press (1987), Chapter 2.
* I. C. Gohberg, M. G. Krein, _Introduction to the Theory of Linear Nonselfadjoint Operators_,
  Translations of Mathematical Monographs 18, AMS (1969), Chapter II.
-/

public section

open scoped InnerProduct NNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Taking adjoints does not increase approximation numbers: each approximant $`R` of {lean}`T`
gives the approximant $`R^\dagger` of {lean}`T†` at the same distance. -/
private theorem singularValue_adjoint_le (T : E →L[𝕜] F) (n : ℕ) :
    (T†).singularValue n ≤ T.singularValue n := by
  refine (T.isGLB_singularValue n).2 ?_
  rintro _ ⟨R, hR, rfl⟩
  refine ((T†).singularValue_le_nnnorm_sub ((rank_adjoint_le_iff R).mpr hR)).trans_eq ?_
  rw [← map_sub, LinearIsometryEquiv.nnNorm_map]

/-- *Adjoint invariance.* A bounded operator between Hilbert spaces and its adjoint have the
same approximation numbers: $`a_n(T^\dagger) = a_n(T)`. -/
@[simp]
theorem singularValue_adjoint (T : E →L[𝕜] F) (n : ℕ) :
    (T†).singularValue n = T.singularValue n :=
  (singularValue_adjoint_le T n).antisymm (by simpa using singularValue_adjoint_le (T†) n)

/-- *Ky Fan adjoint invariance.* $`K_k(T^\dagger) = K_k(T)`. -/
@[simp]
theorem kyFanGauge_adjoint (T : E →L[𝕜] F) (k : ℕ) : (T†).kyFanGauge k = T.kyFanGauge k := by
  simp [kyFanGauge_def]

end ContinuousLinearMap
