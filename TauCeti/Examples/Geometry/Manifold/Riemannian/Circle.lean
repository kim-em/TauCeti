/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the Laplacian of the circle and of its cyclic quotients

Concrete computations testing the sign and normalization conventions of the self-adjoint Laplacian
$`\Delta^+ = -\operatorname{div} \operatorname{grad}` on $`L^2` of a closed manifold
({name}`TauCeti.Manifold.SobolevH1.negLaplacian`), its weak eigenspaces and its energy form
$`q(f, g) = \int \langle \operatorname{grad} f, \operatorname{grad} g \rangle`
({name}`TauCeti.Manifold.SobolevH1.dirichletForm`), on the round circle $`S^1` and on its quotient
$`S^1 / \mu_d` by the rotations by $`d`-th roots of unity ({name}`TauCeti.CircleQuotient` $`d`).

* *The constant mode.* The constant function $`1` is the mode $`k = 0`, and the Laplacian kills it:
  $`\Delta 1 = 0`
  ({forward (full := TauCeti.CircleSpectrumExample.smoothLaplaceBeltrami_circleFourierMode_re_zero)}`smoothLaplaceBeltrami_circleFourierMode_re_zero`),
  and its energy is $`0`
  ({forward (full := TauCeti.CircleSpectrumExample.dirichletForm_ofSmooth_one_one)}`dirichletForm_ofSmooth_one_one`).
* *The sign of the realization.* For the mode $`\cos (kx)`, both the energy-form eigenvalue and the
  operator eigenvalue are $`k^2 \ge 0`, not $`-k^2`
  ({name}`TauCeti.dirichletForm_ofSmooth_circleFourierMode_self`,
  {name}`TauCeti.toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian`). For $`k = 2` the
  energy of $`\cos (2x)` is $`4` times its squared $`L^2` norm
  ({forward (full := TauCeti.CircleSpectrumExample.dirichletForm_ofSmooth_circleFourierMode_re_two)}`dirichletForm_ofSmooth_circleFourierMode_re_two`).
  In particular $`1` is an eigenvalue of $`\Delta^+` on the circle while $`-1` is not
  ({forward (full := TauCeti.CircleSpectrumExample.one_mem_spectrum_negLaplacian_circle)}`one_mem_spectrum_negLaplacian_circle`,
  {forward (full := TauCeti.CircleSpectrumExample.neg_one_notMem_spectrum_negLaplacian_circle)}`neg_one_notMem_spectrum_negLaplacian_circle`).
* *Invariant modes on the cyclic quotient.* The mode $`z^k` descends to the quotient by the
  rotations by $`d`-th roots of unity exactly when $`d \mid k`
  ({name}`TauCeti.CircleQuotient.exists_comp_mk_eq_zpow_iff`), so $`k = d j`; the first mode $`z`
  does not descend for $`d > 1` ({name}`TauCeti.CircleQuotient.not_exists_comp_mk_eq_coe`). The
  invariant mode has the eigenvalue $`d^2 j^2` both on the circle and on the quotient
  ({forward (full := TauCeti.CircleSpectrumExample.sq_mul_sq_mem_spectrum_negLaplacian_circle_and_circleQuotient)}`sq_mul_sq_mem_spectrum_negLaplacian_circle_and_circleQuotient`).
  For $`d = 2` and $`j = 1`, the quotient is a circle of length $`\pi` and its first nonconstant
  mode $`\cos (2x)` has eigenvalue $`4`
  ({forward (full := TauCeti.CircleSpectrumExample.four_mem_spectrum_negLaplacian_circleQuotient_two)}`four_mem_spectrum_negLaplacian_circleQuotient_two`).
-/

public section

noncomputable section

open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold TauCeti.RoundCircle

namespace TauCeti.CircleSpectrumExample

/-! ## The circle -/

/-- The constant mode $`\cos (0 x) = 1` is killed by the Laplacian of the circle: $`\Delta 1 = 0`.
-/
theorem smoothLaplaceBeltrami_circleFourierMode_re_zero :
    smoothLaplaceBeltrami (𝓡 1) Circle (circleFourierMode Complex.reCLM 0) = 0 := by
  rw [Module.End.mem_eigenspace_iff.1 (circleFourierMode_mem_eigenspace Complex.reCLM 0)]
  simp

/-- The energy $`\int \|\operatorname{grad} 1\|^2` of the constant function $`1` on the circle is
$`0`. -/
theorem dirichletForm_ofSmooth_one_one :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 1, Circle; ℝ⟯))
        (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 1, Circle; ℝ⟯)) = 0 :=
  SobolevH1.dirichletForm_ofSmooth_one _

/-- The energy of $`\cos (2x)` on the circle is $`4` times its squared $`L^2` norm. -/
theorem dirichletForm_ofSmooth_circleFourierMode_re_two :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (circleFourierMode Complex.reCLM 2))
        (SobolevH1.ofSmooth (circleFourierMode Complex.reCLM 2)) =
      4 * ‖SobolevH1.toLp (SobolevH1.ofSmooth (circleFourierMode Complex.reCLM 2))‖ ^ 2 := by
  rw [dirichletForm_ofSmooth_circleFourierMode_self]
  norm_num

/-- $`1`, the eigenvalue of $`\cos x`, lies in the spectrum of the self-adjoint Laplacian
$`\Delta^+` of the circle. -/
theorem one_mem_spectrum_negLaplacian_circle :
    (1 : ℝ) ∈ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum := by
  have h := sq_mem_spectrum_negLaplacian_circle 1
  rwa [Int.cast_one, one_pow] at h

/-- $`-1` does not lie in the spectrum of the self-adjoint Laplacian $`\Delta^+` of the circle: the
realization is the nonnegative Laplacian $`-\operatorname{div} \operatorname{grad}`, not
$`\operatorname{div} \operatorname{grad}`. -/
theorem neg_one_notMem_spectrum_negLaplacian_circle :
    (-1 : ℝ) ∉ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum := fun h ↦ by
  have := SobolevH1.spectrum_negLaplacian_subset_Ici h
  norm_num at this

/-! ### The cyclic quotients -/

/-- *The invariant mode of frequency $`d j` has eigenvalue $`d^2 j^2` on both sides*: on the circle
and on its quotient by the rotations by {lean}`d`-th roots of unity. -/
theorem sq_mul_sq_mem_spectrum_negLaplacian_circle_and_circleQuotient (d : ℕ) [NeZero d]
    (j : ℤ) :
    ((d : ℝ) ^ 2 * j ^ 2) ∈ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum ∧
      ((d : ℝ) ^ 2 * j ^ 2) ∈ (SobolevH1.negLaplacian (𝓡 1) (CircleQuotient d)).spectrum := by
  have h : (((d * j : ℤ) : ℝ) ^ 2) = (d : ℝ) ^ 2 * j ^ 2 := by push_cast; ring
  exact ⟨h ▸ sq_mem_spectrum_negLaplacian_circle (d * j),
    CircleQuotient.sq_mul_sq_mem_spectrum_negLaplacian d j⟩

/-- On the quotient of the circle by the rotation by $`\pi`, a circle of length $`\pi`, the
descended mode $`\cos (2x)` gives the eigenvalue $`4` of the self-adjoint Laplacian. -/
theorem four_mem_spectrum_negLaplacian_circleQuotient_two :
    (4 : ℝ) ∈ (SobolevH1.negLaplacian (𝓡 1) (CircleQuotient 2)).spectrum := by
  have h := CircleQuotient.sq_mul_sq_mem_spectrum_negLaplacian 2 1
  rwa [show ((2 : ℕ) : ℝ) ^ 2 * ((1 : ℤ) : ℝ) ^ 2 = 4 by norm_num] at h

end TauCeti.CircleSpectrumExample
