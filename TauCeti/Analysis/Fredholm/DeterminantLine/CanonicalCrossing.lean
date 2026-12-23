/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Analysis.Fredholm.DeterminantLine.Crossing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical orientation across a regular crossing

Let $`A` be a Fredholm operator intertwining almost complex structures and $`B` a compact
perturbation of $`A`. The canonical orientation of the determinant line of $`B`
({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) is the complex orientation of $`A`
transported along the segment $`A + t(B - A)`, $`0 \le t \le 1`. When every operator of the segment
is bijective its sign is $`1`
({name}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`).

This file computes the sign when the segment degenerates exactly once, at a regular crossing
$`t_0 \in (0, 1)`: the crossing map $`\ker T(t_0) \to F / \operatorname{range} T(t_0)`,
$`v \mapsto [(B - A) v]`, of the segment $`T(t) = A + t(B - A)`
({name}`ContinuousLinearMap.parameterToCoker`) is bijective. Then the sign of $`B` is $`(-1)^k`,
where $`k = \dim \ker T(t_0)` ({name}`TauCeti.IsComplexLinearMap`.
{forward (full := TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_parameterToCoker_bijective)}`detLineSign_canonicalDetLineOrientation_of_parameterToCoker_bijective`).
Transport from $`0` to a point $`s \in (0, t_0)` stays among invertible operators, so it carries the
complex orientation of $`A` to the orientation given by bijectivity
({name}`TauCeti.IsComplexLinearMap`.
{name (full := TauCeti.IsComplexLinearMap.detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine)}`detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine`),
and transport from $`s` to $`1` across the crossing multiplies the orientation given by bijectivity
by $`(-1)^k` ({name}`TauCeti.detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`).

In Taubes's count of pseudoholomorphic curves, this is how the untwisted normal operator of a
positive hyperbolic orbit torus acquires the determinant sign $`-1`: its segment from the
complex-linear part crosses the degenerate operators once, with a one-dimensional kernel. A
crossing with a one-dimensional kernel is regular as soon as the crossing direction moves the
kernel off the range ({name}`ContinuousLinearMap.parameterToCoker_bijective_of_forall_eq_smul`).

## Main results

* {name}`TauCeti.IsComplexLinearMap`.
  {forward (full := TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_parameterToCoker_bijective)}`detLineSign_canonicalDetLineOrientation_of_parameterToCoker_bijective`:
  across one regular crossing with kernel of dimension $`k`, the canonical orientation has sign
  $`(-1)^k`.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc. 27
  (1995), 1–33, §4 (regular crossings).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Module

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F} {A B : E →L[ℝ] F}

/-- *The canonical orientation across a regular crossing.* Let {lean}`A` intertwine almost complex
structures, be Fredholm, and let $`B - A` be compact. Suppose that the segment
$`T(t) = A + t(B - A)` is bijective for $`t \in [0, 1]` except at one $`t_0 \in (0, 1)`, where the
crossing map $`\ker T(t_0) \to F / \operatorname{range} T(t_0)`, $`v \mapsto [(B - A) v]`, is
bijective. Then the canonical orientation of the determinant line of {lean}`B` has sign
$`(-1)^{\dim \ker T(t_0)}`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_parameterToCoker_bijective
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → Function.Bijective ⇑(A + t • (B - A)))
    (hΓ : Function.Bijective (ContinuousLinearMap.parameterToCoker (A + t₀ • (B - A))
      ((B - A) ∘L (LinearMap.ker ((A + t₀ • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F)).subtypeL))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      (-1) ^ finrank ℝ (LinearMap.ker ((A + t₀ • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  have hTc : Continuous fun t : ℝ ↦ A + t • (B - A) := by fun_prop
  have hTF (t : ℝ) : (A + t • (B - A)).IsFredholm :=
    hAF.add_of_isCompactOperator (by simpa using hK.smul t)
  -- An intermediate point `s ∈ (0, t₀)`: the segment is invertible on `[0, s]`.
  set s := t₀ / 2 with hs
  have hs0 : 0 < s := by linarith [ht₀.1]
  have hst : s < t₀ := by linarith [ht₀.1]
  have hinv (t : ℝ) (ht : t ∈ uIcc 0 s) : (A + t • (B - A)).IsInvertible := by
    rw [uIcc_of_le hs0.le] at ht
    exact ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.2
      ⟨hTF t, hb t ⟨ht.1, by linarith [ht.2, ht₀.2]⟩ (by linarith [ht.2])⟩
  have hb₁ : Function.Bijective ⇑(A + (1 : ℝ) • (B - A)) :=
    hb 1 (right_mem_Icc.2 zero_le_one) (ht₀.2.ne')
  -- The complex orientation of `A` is that of a complex positive element `z`.
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  rw [canonicalDetLineOrientation_def, hA.complexDetLineOrientation_eq hz hz0,
    Module.Ray.map_apply, Module.Ray.detLineSign_map_detLineCongrOfEq,
    ← detLineOrientationTransport_trans (b := s) hTc.continuousOn hTc.continuousOn
      hTc.continuousOn (fun t _ ↦ hTF t) (fun t _ ↦ hTF t),
    detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine
      hTc.continuousOn hinv _ hz hz0,
    detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul (T' := B - A) hst ht₀.2
      hTc.continuousOn (fun t _ ↦ hTF t)
      (fun t ht htt ↦ hb t ((uIcc_of_le (hst.trans ht₀.2).le ▸ ht).elim
        fun h₁ h₂ ↦ ⟨hs0.le.trans h₁, h₂⟩) htt)
      (by simpa using HasDerivAt.const_add A (HasDerivAt.smul_const (hasDerivAt_id t₀) (B - A))) hΓ]
  -- The orientation given by bijectivity has sign `1`, and `(-1) ^ k` scales it.
  rw [smul_rayOfNeZero, Module.Ray.detLineSign_rayOfNeZero hb₁, Units.smul_def,
    LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  simp [sign_pow]

end TauCeti
