/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic orientation of the Fubini–Study form

The Fubini–Study form $`\omega_{FS}` of $`\mathbb{CP}^n` tames its complex structure, so its
symplectic orientation is the complex orientation of $`\mathbb{CP}^n`
({forward}`TauCeti.ComplexProjectiveSpace.orientation_fubiniStudyForm`).

Multiplying a symplectic form on a manifold of dimension $`2n` by a negative number multiplies its
volume form by a number of sign $`(-1)^n`. So the symplectic orientation of $`-2\pi \omega_{FS}`,
the form for which the unitary moment map of $`\mathbb{CP}^n` is a moment map, is the complex
orientation of $`\mathbb{CP}^n` when $`n` is even and its opposite when $`n` is odd.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.orientation_fubiniStudyForm`: the symplectic orientation
  of $`\omega_{FS}` is the complex orientation of $`\mathbb{CP}^n`.
* {forward}`TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_even`,
  {forward}`TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_odd`: the
  symplectic orientation of $`-2\pi \omega_{FS}` is $`(-1)^n` times the complex orientation.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.1 (the symplectic orientation).
-/

public section

noncomputable section

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- *The symplectic orientation of $`\omega_{FS}` is the complex orientation.* The Fubini–Study form
tames the complex structure of $`\mathbb{CP}^n`, so its symplectic orientation is the complex
orientation, which on the complex manifold $`\mathbb{CP}^n` is the canonical orientation
{name}`TauCeti.complexManifoldOrientation`. -/
theorem orientation_fubiniStudyForm :
    (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.orientation
        (finrank_real_of_complex (Fin n → ℂ)) =
      complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n) :=
  ((compatible_fubiniStudyForm (n := n)).tames.orientation_eq _).trans
    SmoothAlmostComplexStructure.orientation_ofComplexManifold

/-- *The orientation of $`-2\pi \omega_{FS}` in even complex dimension.* For even {lean}`n`, the
symplectic orientation of $`-2\pi \omega_{FS}` is the complex orientation of $`\mathbb{CP}^n`: its
volume form $`(-2\pi)^n \omega_{FS}^n` is a positive multiple of $`\omega_{FS}^n`. -/
theorem orientation_neg_two_pi_smul_fubiniStudyForm_of_even (hn : Even n) :
    ((isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.smul (-(2 * Real.pi))
          (by simp [Real.pi_ne_zero])).orientation (finrank_real_of_complex (Fin n → ℂ)) =
      complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n) := by
  rw [(isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.orientation_smul_of_neg_of_even _
      (by simp [Real.pi_pos]) (by simpa using hn),
    orientation_fubiniStudyForm]

/-- *The orientation of $`-2\pi \omega_{FS}` in odd complex dimension.* For odd {lean}`n`, the
symplectic orientation of $`-2\pi \omega_{FS}` is the opposite of the complex orientation of
$`\mathbb{CP}^n`: its volume form $`(-2\pi)^n \omega_{FS}^n` is a negative multiple of
$`\omega_{FS}^n`. -/
theorem orientation_neg_two_pi_smul_fubiniStudyForm_of_odd (hn : Odd n) :
    ((isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.smul (-(2 * Real.pi))
          (by simp [Real.pi_ne_zero])).orientation (finrank_real_of_complex (Fin n → ℂ)) =
      -complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n) := by
  rw [(isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.orientation_smul_of_neg_of_odd _
      (by simp [Real.pi_pos]) (by simpa using hn),
    orientation_fubiniStudyForm]

end ComplexProjectiveSpace

end TauCeti
