/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import scripts.DocRoles

set_option doc.verso true

/-!
# Powers of ideal sheaves

Powers of an ideal sheaf on a scheme decrease, as for ideals
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.pow_le_self`,
{forward}`AlgebraicGeometry.Scheme.IdealSheafData.pow_le_pow_right`), so the ideal sheaf of the
closed immersion $`V(I^n) \longrightarrow X` lies in $`I` for $`n \ne 0`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι_pow_le`). If $`J^n \le I`, every
$`m`-th power of a section of $`J` with $`m \ge n` is a section of $`I`
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.pow_mem_ideal_of_pow_le`); in particular, if
$`J^n = 0` such powers vanish
({forward}`AlgebraicGeometry.Scheme.IdealSheafData.pow_eq_zero_of_mem_ideal`). A nonzero power of an
ideal sheaf has the same radical ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.radical_pow`).
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} (I : X.IdealSheafData)

/-- A nonzero power of an ideal sheaf is contained in it, as for ideals ({name}`Ideal.pow_le_self`).
-/
theorem pow_le_self {n : ℕ} (hn : n ≠ 0) : I ^ n ≤ I :=
  pow_le_of_le_one bot_le ((le_top : I ≤ ⊤).trans_eq one_eq_top.symm) hn

/-- Powers of an ideal sheaf decrease, as for ideals ({name}`Ideal.pow_le_pow_right`). -/
theorem pow_le_pow_right {m n : ℕ} (h : m ≤ n) : I ^ n ≤ I ^ m :=
  pow_le_pow_of_le_one bot_le ((le_top : I ≤ ⊤).trans_eq one_eq_top.symm) h

/-- A nilpotent ideal sheaf has a nilpotent ideal of sections over each affine open. -/
theorem isNilpotent_ideal {J : X.IdealSheafData} (hJ : IsNilpotent J) (U : X.affineOpens) :
    IsNilpotent (J.ideal U) := by
  obtain ⟨n, hn⟩ := hJ
  refine ⟨n, ?_⟩
  simpa [zero_eq_bot] using congrArg (fun K : X.IdealSheafData ↦ K.ideal U) hn

/-- If $`J^n \le I`, then $`a^m` is a section of {lean}`I` for every $`m \ge n`, every affine open
{lean}`U` and every section {lean}`a` of {lean}`J` over {lean}`U`, as for ideals
({name}`Ideal.pow_mem_pow`, {name}`Ideal.pow_le_pow_right`). -/
theorem pow_mem_ideal_of_pow_le {I J : X.IdealSheafData} {m n : ℕ} (hn : J ^ n ≤ I) (hnm : n ≤ m)
    (U : X.affineOpens) {a : Γ(X, U)} (ha : a ∈ J.ideal U) : a ^ m ∈ I.ideal U :=
  -- `(J ^ n).ideal U` is `J.ideal U ^ n` by definition (`ideal_pow`).
  hn U (Ideal.pow_le_pow_right hnm (Ideal.pow_mem_pow ha m))

/-- If $`J^n = 0`, then $`a^m = 0` for every $`m \ge n`, every affine open {lean}`U` and every
section {lean}`a` of {lean}`J` over {lean}`U`, as for ideals ({name}`Ideal.pow_eq_zero_of_mem`). -/
theorem pow_eq_zero_of_mem_ideal {J : X.IdealSheafData} {m n : ℕ} (hn : J ^ n = 0) (hnm : n ≤ m)
    (U : X.affineOpens) {a : Γ(X, U)} (ha : a ∈ J.ideal U) : a ^ m = 0 := by
  have h := pow_mem_ideal_of_pow_le (hn.trans zero_eq_bot).le hnm U ha
  rwa [ideal_bot, Pi.bot_apply, Ideal.mem_bot] at h

/-- The ideal sheaf of the closed immersion $`V(I^n) \longrightarrow X`, for $`n \ne 0`, is
contained in {lean}`I`, so closed immersions with ideal sheaf {lean}`I` lift along it. -/
theorem ker_subschemeι_pow_le {n : ℕ} (hn : n ≠ 0) : (I ^ n).subschemeι.ker ≤ I :=
  (ker_subschemeι _).trans_le (I.pow_le_self hn)

/-- The radical of a nonzero power of an ideal sheaf is its radical, as for ideals
(Mathlib's {name}`Ideal.radical_pow`): both are the vanishing ideal of the common support. -/
@[simp]
theorem radical_pow {n : ℕ} (hn : n ≠ 0) : (I ^ n).radical = I.radical := by
  rw [← vanishingIdeal_support, ← vanishingIdeal_support, support_pow I n hn]

end AlgebraicGeometry.Scheme.IdealSheafData
