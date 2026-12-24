/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Manifold.ComplexProjectiveSpace.Orientation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kirillov–Kostant–Souriau orientation of $`\mathbb{C}P^n`

Identify $`\mathfrak{u}(n + 1)^*` with the Hermitian matrices by the trace pairing
$`\langle H, X\rangle = -i tr(H X)`. For a line $`x_0` of $`\mathbb{C}^{n+1}` and
$`\nu = \langle\Pi_{x_0}, \cdot\rangle` the covector of its projector, the map
$`[g] \mapsto g \cdot x_0` is a diffeomorphism $`\Phi` from the coadjoint orbit
$`U(n + 1) / U(n + 1)_{\nu}` onto $`\mathbb{C}P^n` which pulls $`\sigma = -2\pi \omega_{FS}` back to
the Kirillov–Kostant–Souriau form $`\omega_{\nu}`
({name}`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`). The KKS
form orients the orbit by its symplectic orientation. This file computes that orientation, rather
than assuming that it is the complex orientation of $`\mathbb{C}P^n`: it is the complex orientation
exactly when $`n` is even.

* *The orientation of $`\sigma`.* The symplectic orientation of $`\sigma = -2\pi \omega_{FS}` is the
  complex orientation of $`\mathbb{C}P^n` when $`n` is even
  ({name}`TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_even`) and
  its opposite when $`n` is odd
  ({name}`TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_odd`), in
  {module}`TauCeti.Geometry.Symplectic.Manifold.ComplexProjectiveSpace.Orientation`.
* *The orbit.* The orbit has dimension $`2 n`
  ({forward}`TauCeti.ComplexProjectiveSpace.finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap`),
  and every smooth map from the orbit to $`\mathbb{C}P^n` pulling $`\sigma` back to $`\omega_{\nu}`,
  such as $`\Phi`, preserves orientation from the KKS orientation to the symplectic orientation of
  $`\sigma` ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation`).
  Hence it preserves orientation from the KKS orientation to the complex orientation when $`n` is
  even
  ({forward}`TauCeti.ComplexProjectiveSpace.isOrientationPreservingAt_complexManifoldOrientation_of_even`)
  and reverses it when $`n` is odd
  ({forward}`TauCeti.ComplexProjectiveSpace.isOrientationReversingAt_complexManifoldOrientation_of_odd`).

For $`n = 1`, the orbit of $`U(2)` through $`\langle\operatorname{diag}(1, 0), \cdot\rangle` is the
Riemann sphere $`\mathbb{C}P^1`, and its KKS orientation is opposite to the complex orientation of
$`\mathbb{C}P^1`. The sign comes from the convention: with the pairing
$`\langle H, X\rangle = -i tr(H X)` and the KKS form
$`\omega_{\nu}([\xi], [\eta]) = \nu([\xi, \eta])`, the moment map
$`L \mapsto \langle\Pi_L, \cdot\rangle` of the unitary action is the moment map of
$`-2\pi \omega_{FS}`, a negative multiple of the Kähler form.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap`:
  the coadjoint orbit through $`\langle\Pi_{x_0}, \cdot\rangle` has real dimension $`2 n`.
* {forward}`TauCeti.ComplexProjectiveSpace.isOrientationPreservingAt_complexManifoldOrientation_of_even`,
  {forward}`TauCeti.ComplexProjectiveSpace.isOrientationReversingAt_complexManifoldOrientation_of_odd`:
  the identification of the coadjoint orbit with $`\mathbb{C}P^n` preserves orientation from the KKS
  orientation to the complex orientation exactly when $`n` is even.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (the symplectic form of a coadjoint orbit).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Homework 17 (coadjoint orbits) and Section 1.1 (the symplectic orientation).
-/

public section

noncomputable section

open Matrix Module TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The orientation of the coadjoint orbit -/

section LieGroup

-- The same real normed algebra structure on matrices as in
-- `TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace`, so the statements below use the
-- instances of `unitaryGroupMomentMap` syntactically and unification does not unfold them.
attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *The coadjoint orbit $`\mathbb{C}P^n` has dimension $`2 n`.* The model space of the coadjoint
orbit of $`U(n + 1)` through the covector $`\langle\Pi_{x_0}, \cdot\rangle` of a line {lean}`x₀` has
the real dimension of $`\mathbb{C}P^n`, since the orbit is diffeomorphic to $`\mathbb{C}P^n`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap
    (x₀ : ComplexProjectiveSpace n) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀))) =
      2 * finrank ℂ (Fin n → ℂ) := by
  exact (exists_diffeomorph_mpullback_eq_coadjointOrbitForm x₀).elim fun Φ _ ↦
    ((Φ.isLocalDiffeomorph (QuotientGroup.mk 1)).finrank_eq (by simp)).trans
      (finrank_real_of_complex (Fin n → ℂ))

/-- *The KKS orientation of $`\mathbb{C}P^n` in even complex dimension.* For even {lean}`n`, a
smooth map from the coadjoint orbit through $`\langle\Pi_{x_0}, \cdot\rangle` to $`\mathbb{C}P^n`
which pulls $`-2\pi \omega_{FS}` back to the KKS form, such as the diffeomorphism
$`[g] \mapsto g \cdot x_0`, preserves orientation from the KKS orientation to the complex
orientation of $`\mathbb{C}P^n` at every point. -/
theorem isOrientationPreservingAt_complexManifoldOrientation_of_even (hn : Even n)
    {x₀ : ComplexProjectiveSpace n}
    {Φ : (unitaryGroup (Fin (n + 1)) ℂ ⧸
      (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)) →
      ComplexProjectiveSpace n}
    (hΦ : ContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)))
      𝓘(ℝ, Fin n → ℂ) ∞ Φ)
    (hΦσ : SmoothForm.mpullback Φ hΦ ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (unitaryGroupMomentMap n x₀).coadjointOrbitForm) (y) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((unitaryGroupMomentMap n x₀).isSymplectic_coadjointOrbitForm.isNondegenerate.orientation
        (finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap x₀))
      (complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n)) Φ y := by
  rw [← orientation_neg_two_pi_smul_fubiniStudyForm_of_even hn]
  exact SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation _ _ _ _ hΦ hΦσ y

/-- *The KKS orientation of $`\mathbb{C}P^n` in odd complex dimension.* For odd {lean}`n`, a smooth
map from the coadjoint orbit through $`\langle\Pi_{x_0}, \cdot\rangle` to $`\mathbb{C}P^n` which
pulls $`-2\pi \omega_{FS}` back to the KKS form, such as the diffeomorphism
$`[g] \mapsto g \cdot x_0`, reverses orientation from the KKS orientation to the complex orientation
of $`\mathbb{C}P^n` at every point. For $`n = 1` the KKS orientation of the orbit $`\mathbb{C}P^1`
of $`U(2)` is opposite to the complex orientation of the Riemann sphere. -/
theorem isOrientationReversingAt_complexManifoldOrientation_of_odd (hn : Odd n)
    {x₀ : ComplexProjectiveSpace n}
    {Φ : (unitaryGroup (Fin (n + 1)) ℂ ⧸
      (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)) →
      ComplexProjectiveSpace n}
    (hΦ : ContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)))
      𝓘(ℝ, Fin n → ℂ) ∞ Φ)
    (hΦσ : SmoothForm.mpullback Φ hΦ ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (unitaryGroupMomentMap n x₀).coadjointOrbitForm) (y) :
    Manifold.Orientation.IsOrientationReversingAt
      ((unitaryGroupMomentMap n x₀).isSymplectic_coadjointOrbitForm.isNondegenerate.orientation
        (finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap x₀))
      (complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n)) Φ y := by
  rw [← Manifold.Orientation.isOrientationPreservingAt_neg_right,
    ← orientation_neg_two_pi_smul_fubiniStudyForm_of_odd hn]
  exact SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation _ _ _ _ hΦ hΦσ y

end LieGroup

end ComplexProjectiveSpace

end TauCeti
