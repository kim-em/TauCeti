/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Int.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# Trigonometric polynomials on a frequency band

The band {forward_lean (ns := TauCeti)}`band N` consists of the $`2N` integers $`-N \le k < N`. The
trigonometric polynomial {forward_lean (ns := TauCeti)}`bandTrigPoly N d x` is
$`\sum_{k \in \operatorname{band}(N)} d(k) e^{ikx}`. These definitions are used by the window method
for nonequispaced Fourier sums.
-/

public section

open Complex Finset

namespace TauCeti

/-! ## The band and its trigonometric polynomials -/

/-- The band $`-N \le k < N` of $`2N` frequencies. -/
def band (N : ℕ) : Finset ℤ := Finset.Ico (-(N : ℤ)) N

/-- The defining formula of {name}`band`. -/
theorem band_def (N : ℕ) : band N = Finset.Ico (-(N : ℤ)) N := (rfl)

/-- Membership in the band $`-N \le k < N`. -/
@[simp]
theorem mem_band {N : ℕ} {k : ℤ} : k ∈ band N ↔ -(N : ℤ) ≤ k ∧ k < N := by
  rw [band_def, Finset.mem_Ico]

/-- The band of width zero is empty. -/
@[simp]
theorem band_zero : band 0 = ∅ := by
  simp [band_def]

/-- The band $`-N \le k < N` has $`2N` frequencies. -/
@[simp]
theorem card_band (N : ℕ) : (band N).card = 2 * N := by
  rw [band_def, Int.card_Ico]
  omega

/-- A trigonometric polynomial $`\sum_{k \in \operatorname{band}(N)} d(k) e^{ikx}` with coefficients
{lean}`d` on the band. -/
noncomputable def bandTrigPoly (N : ℕ) (d : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ band N, d k * cexp (k * x * I)

/-- The defining formula of {name}`bandTrigPoly`. -/
theorem bandTrigPoly_def (N : ℕ) (d : ℤ → ℂ) (x : ℝ) :
    bandTrigPoly N d x = ∑ k ∈ band N, d k * cexp (k * x * I) :=
  (rfl)

/-- The trigonometric polynomial on the empty band vanishes. -/
@[simp]
theorem bandTrigPoly_zero_left (d : ℤ → ℂ) (x : ℝ) : bandTrigPoly 0 d x = 0 := by
  simp [bandTrigPoly_def]

end TauCeti
