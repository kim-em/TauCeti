/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
public import TauCeti.Analysis.ODE.DysonSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotations along the complex lines of an almost complex structure

An almost complex structure $`J` on a real vector space $`V` makes each plane spanned by a nonzero
vector $`x` and $`J x` a complex line, on which $`\cos \theta \cdot x + \sin \theta \cdot J x` is
the multiple of $`x` by $`e^{i\theta}`. This file treats the rotations
$`t \mapsto \cos(\theta t) x + \sin(\theta t) J x` as the flow of the linear vector field
$`\theta J`:

* the rotation solves the linear differential equation $`\gamma' = \theta J \gamma`
  ({forward}`TauCeti.AlmostComplexStructure.hasDerivAt_cos_smul_add_sin_smul`), as do the rotation
  operators $`\cos(\theta(t)) + \sin(\theta(t), J)` themselves
  ({forward}`TauCeti.AlmostComplexStructure.hasDerivAt_rotation_cos_sin`), so that they are the
  propagator ({name}`TauCeti.dysonSeriesLeft`) of the constant generator $`\theta J`
  ({forward}`TauCeti.AlmostComplexStructure.dysonSeriesLeft_smul_eq_rotation`); the path of
  rotations is smooth ({forward}`TauCeti.AlmostComplexStructure.contDiff_rotation_cos_sin`) with
  derivative bounded by $`|\theta| \|J\| (1 + \|J\|)`
  ({forward}`TauCeti.AlmostComplexStructure.norm_deriv_rotation_cos_sin_le`), and on a
  finite-dimensional space every solution is the rotation of its initial value
  ({forward}`TauCeti.AlmostComplexStructure.eq_cos_smul_add_sin_smul_of_hasDerivAt`);
* for $`x \ne 0`, the rotation has period $`T` exactly when $`\theta T` is an integer multiple of
  $`2\pi` ({forward}`TauCeti.AlmostComplexStructure.periodic_cos_smul_add_sin_smul_iff`), since $`x`
  and $`J x` are linearly independent
  ({name}`TauCeti.AlmostComplexStructure.linearIndependent_pair`).

These rotations are the Hamiltonian flows of the quadratic Hamiltonians $`a \|x\|^2` on a symplectic
vector space with a compatible complex structure, and the Reeb flow of its unit sphere.
-/

public section

open Function Real

namespace TauCeti.AlmostComplexStructure

variable {V : Type*}

section Periodic

variable [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)

/-- *Periods of a rotation.* For $`x \ne 0`, the rotation
$`t \mapsto \cos(\theta t) x + \sin(\theta t) J x` along the complex line through {lean}`x` has
period {lean}`T` exactly when $`\theta T` is an integer multiple of $`2 \pi`: the vectors {lean}`x`
and {lean}`J x` are linearly independent, so the rotation returns to {lean}`x` only when
$`\cos(\theta(T)) = 1`. -/
theorem periodic_cos_smul_add_sin_smul_iff {x : V} (hx : x ≠ 0) (θ T : ℝ) :
    Periodic (fun t ↦ cos (θ * t) • x + sin (θ * t) • J x) T ↔
      ∃ k : ℤ, θ * T = k * (2 * π) := by
  constructor
  · intro h
    -- At time `0` the period gives `(cos (θ T) - 1) x + sin (θ T) J x = 0`.
    have h0 := h 0
    simp only [zero_add, mul_zero, cos_zero, sin_zero, one_smul, zero_smul, add_zero] at h0
    have hlin : (cos (θ * T) - 1) • x + sin (θ * T) • J x = 0 :=
      calc (cos (θ * T) - 1) • x + sin (θ * T) • J x
          = (cos (θ * T) • x + sin (θ * T) • J x) - x := by module
        _ = 0 := by rw [h0, sub_self]
    have hc := LinearIndependent.pair_iff.1 (J.linearIndependent_pair hx) _ _ hlin
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 (sub_eq_zero.1 hc.1)
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩ t
    simp only [mul_add, hk, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

end Periodic

section Derivative

variable [NormedAddCommGroup V] [NormedSpace ℝ V] (J : AlmostComplexStructure V)

/-- *A rotation solves $`\gamma' = \theta J \gamma`.* The rotation
$`t \mapsto \cos(\theta t) x + \sin(\theta t) J x` along the complex line through {lean}`x` is a
solution of the linear differential equation $`\gamma' = \theta J \gamma`. -/
theorem hasDerivAt_cos_smul_add_sin_smul (θ : ℝ) (x : V) (t : ℝ) :
    HasDerivAt (fun t ↦ cos (θ * t) • x + sin (θ * t) • J x)
      (θ • J (cos (θ * t) • x + sin (θ * t) • J x)) t := by
  have hθ : HasDerivAt (fun t ↦ θ * t) θ t := by simpa using (hasDerivAt_id t).const_mul θ
  have h := ((hθ.cos).smul_const x).add ((hθ.sin).smul_const (J x))
  convert h using 1
  rw [J.apply_add, J.apply_smul, J.apply_smul, J.apply_apply]
  module

/-- *The solutions of $`\gamma' = \theta J \gamma` are rotations.* On a finite-dimensional space, a
curve solving the linear differential equation $`\gamma' = \theta J \gamma` is the rotation
$`t \mapsto \cos(\theta t) \gamma(0) + \sin(\theta t) J \gamma(0)` of its initial value along the
complex line through it. -/
theorem eq_cos_smul_add_sin_smul_of_hasDerivAt [FiniteDimensional ℝ V] {θ : ℝ} {γ : ℝ → V}
    (hγ : ∀ t, HasDerivAt γ (θ • J (γ t)) t) (t : ℝ) :
    γ t = cos (θ * t) • γ 0 + sin (θ * t) • J (γ 0) := by
  -- Both curves solve the equation of the Lipschitz linear field `θ J`.
  set L : V →L[ℝ] V := θ • LinearMap.toContinuousLinearMap J.toLinearMap
  have hL (y : V) : L y = θ • J y := by simp [L, LinearMap.coe_toContinuousLinearMap']
  have h := ODE_solution_unique_univ (v := fun _ ↦ ⇑L) (s := fun _ ↦ Set.univ) (t₀ := 0)
    (fun _ ↦ L.lipschitzWith.lipschitzOnWith) (fun t ↦ ⟨by simpa only [hL] using hγ t, trivial⟩)
    (fun t ↦ ⟨by simpa only [hL] using J.hasDerivAt_cos_smul_add_sin_smul θ (γ 0) t, trivial⟩)
    (by simp)
  exact congrFun h t

/-- *The rotation operators solve $`\Gamma' = \theta J \Gamma`.* On a finite-dimensional space, the
path of rotations $`t \mapsto \cos(\theta t) + \sin(\theta t) J`
({name}`TauCeti.AlmostComplexStructure.rotation`) of {lean}`V` solves the linear differential
equation $`\Gamma' = \theta J \Gamma` in the bounded operators. -/
theorem hasDerivAt_rotation_cos_sin [FiniteDimensional ℝ V] (θ t : ℝ) :
    HasDerivAt (fun t ↦ J.rotation (cos (θ * t), sin (θ * t)))
      (θ • (LinearMap.toContinuousLinearMap J.toLinearMap).comp
        (J.rotation (cos (θ * t), sin (θ * t)))) t := by
  have hθ : HasDerivAt (fun t ↦ θ * t) θ t := by simpa using (hasDerivAt_id t).const_mul θ
  have h := ((hθ.cos).smul_const (ContinuousLinearMap.id ℝ V)).add
    ((hθ.sin).smul_const (LinearMap.toContinuousLinearMap J.toLinearMap))
  convert h using 1
  · exact funext fun t ↦ rotation_def J _
  ext v
  simp [J.apply_add, J.apply_smul, J.apply_apply]
  module

/-- The path of rotations $`t \mapsto \cos(\theta t) + \sin(\theta t) J` is smooth. -/
theorem contDiff_rotation_cos_sin [FiniteDimensional ℝ V] (θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun t ↦ J.rotation (cos (θ * t), sin (θ * t)) := by
  simp only [rotation_def]
  exact ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

/-- The derivative $`\theta J (\cos(\theta t) + \sin(\theta t) J)` of the path of rotations is
bounded by $`|\theta| \|J\| (1 + \|J\|)`. -/
theorem norm_deriv_rotation_cos_sin_le [FiniteDimensional ℝ V] (θ t : ℝ) :
    ‖deriv (fun t ↦ J.rotation (cos (θ * t), sin (θ * t))) t‖ ≤
      |θ| * (‖LinearMap.toContinuousLinearMap J.toLinearMap‖ *
        (1 + ‖LinearMap.toContinuousLinearMap J.toLinearMap‖)) := by
  rw [(J.hasDerivAt_rotation_cos_sin θ t).deriv, norm_smul, Real.norm_eq_abs]
  gcongr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (J.norm_rotation_le (cos_sq_add_sin_sq _)) (norm_nonneg _))

/-- *The propagator of $`\Gamma' = \theta J \Gamma` is the path of rotations.* On a
finite-dimensional space, the Dyson series ({name}`TauCeti.dysonSeriesLeft`) of the constant
generator $`\theta J` is the path of rotations $`t \mapsto \cos(\theta t) + \sin(\theta t) J`. -/
theorem dysonSeriesLeft_smul_eq_rotation [FiniteDimensional ℝ V] (θ t : ℝ) :
    dysonSeriesLeft (fun _ ↦ θ • LinearMap.toContinuousLinearMap J.toLinearMap) t =
      J.rotation (cos (θ * t), sin (θ * t)) := by
  have h := eq_dysonSeriesLeft_mul (p := fun _ ↦ θ • LinearMap.toContinuousLinearMap J.toLinearMap)
    continuous_const (f := fun t ↦ J.rotation (cos (θ * t), sin (θ * t)))
    (fun t ↦ J.hasDerivAt_rotation_cos_sin θ t) t
  have h0 : J.rotation (cos (θ * 0), sin (θ * 0)) = 1 := by
    ext v
    simp
  rw [h0, mul_one] at h
  exact h.symm

end Derivative

end TauCeti.AlmostComplexStructure
