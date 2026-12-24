/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.FlatTorusFlow
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: linear flows on $`\mathbb{C} / \Lambda`

Checks for the linear flow $`z \mapsto z + t\theta` on $`\mathbb{C} / \Lambda`
({forward_lean}`TauCeti.FlatTorusFlow Λ θ`) and the theorem that it is not weakly mixing for
discrete $`\Lambda` and $`\theta \ne 0` ({name}`TauCeti.FlatTorusFlow.not_isWeaklyMixing`).

* *The square torus.* For the Gaussian integers $`\Lambda = \mathbb{Z} + i\mathbb{Z}`, which are
  their own dual lattice, $`\mu = 1` gives the mode $`\exp(2\pi i \operatorname{Re} z)` with
  eigenvalue $`\langle1, \theta\rangle = \operatorname{Re} \theta`. The flow in the direction
  $`\theta = \exp(i\pi/4)` closes up at time $`\sqrt{2}`:
  $`0 + \sqrt{2} \theta = 1 + i \in \Lambda`. Every linear flow of this torus with $`\theta \ne 0`
  is not weakly mixing.
* *$`\theta \ne 0` is needed.* For $`\theta = 0` the flow is the identity, and the Dirac measure at
  $`0`, which gives every set measure $`0` or $`1`, is weakly mixing.
* *Discreteness is needed.* For $`\Lambda = \mathbb{C}` the quotient is a point, on which every
  probability measure is weakly mixing.
-/

public section

noncomputable section

open MeasureTheory Complex Submodule
open scoped Real RealInnerProductSpace ZLattice

namespace TauCeti.Examples.FlatTorusFlow

open TauCeti.FlatTorusFlow

/-! ## The square torus -/

/-- The Gaussian integers $`\mathbb{Z} + i\mathbb{Z}`, the $`\mathbb{Z}`-span of the orthonormal
basis $`1, i` of $`\mathbb{C}`. -/
abbrev gaussianLattice : AddSubgroup ℂ := (span ℤ (Set.range basisOneI)).toAddSubgroup

/-- $`1` lies in the dual lattice of the Gaussian integers, which are self-dual. -/
theorem one_mem_dual_gaussianLattice : (1 : ℂ) ∈ ZLattice.dual gaussianLattice.toIntSubmodule := by
  rw [gaussianLattice, Submodule.toAddSubgroup_toIntSubmodule, ← toBasis_orthonormalBasisOneI,
    OrthonormalBasis.coe_toBasis, ZLattice.dual_span_orthonormalBasis]
  exact subset_span ⟨0, by simp [coe_orthonormalBasisOneI]⟩

/-- The mode of `μ = 1` on the square torus is `exp(2πi Re z)`, with eigenvalue `Re θ`. -/
example (θ z : ℂ) :
    mode (θ := θ) ⟨1, one_mem_dual_gaussianLattice⟩ (mk z) = exp (2 * π * z.re * I) ∧
      ⟪((⟨1, one_mem_dual_gaussianLattice⟩ : ZLattice.dual gaussianLattice.toIntSubmodule) : ℂ),
        θ⟫ = θ.re := by
  refine ⟨?_, by simp [Complex.inner]⟩
  rw [mode_mk]
  simp [Complex.inner]

/-- In the direction `θ = exp(iπ/4)` the orbit of `0` on the square torus is closed at time `√2`,
since `√2 exp(iπ/4) = 1 + i`. -/
example : (√2 +ᵥ (0 : FlatTorusFlow gaussianLattice (exp (π / 4 * I)))) = 0 := by
  have h₀ := vadd_mk (Λ := gaussianLattice) (θ := exp (π / 4 * I)) √2 0
  rw [mk_zero] at h₀
  rw [h₀, zero_add, mk_eq_zero_iff]
  have h : (√2 : ℂ) * exp (π / 4 * I) = 1 + I := by
    have h2 : (√2 : ℂ) * √2 = 2 := by
      rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
    rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    linear_combination (1 + I) / 2 * h2
  rw [h]
  refine add_mem (subset_span ⟨0, by simp⟩) (subset_span ⟨1, by simp⟩)

/-- Every linear flow of the square torus with `θ ≠ 0` is not weakly mixing. -/
example {θ : ℂ} (hθ : θ ≠ 0) (ν : Measure (FlatTorusFlow gaussianLattice θ)) [IsFiniteMeasure ν]
    [NeZero ν] [VAddInvariantMeasure ℝ (FlatTorusFlow gaussianLattice θ) ν] :
    ¬ ν.IsWeaklyMixing :=
  not_isWeaklyMixing hθ ν

/-! ### The hypotheses are needed -/

/-- For $`\theta = 0` the flow is the identity. -/
theorem vadd_eq_self_of_zero {Λ : AddSubgroup ℂ} (t : ℝ) (x : FlatTorusFlow Λ 0) : t +ᵥ x = x := by
  rw [vadd_eq_mk_add, mul_zero, mk_zero, zero_add]

/-- For `θ = 0` the Dirac measure at `0` is weakly mixing: the flow is the identity, and the Dirac
measure gives every measurable set measure `0` or `1`. -/
example {Λ : AddSubgroup ℂ} : (Measure.dirac (0 : FlatTorusFlow Λ 0)).IsWeaklyMixing := by
  refine Measure.isWeaklyMixing_def.2 fun A B hA hB => ?_
  have hzero (t : ℝ) : |(Measure.dirac (0 : FlatTorusFlow Λ 0)).real
      ((fun x => t +ᵥ x) ⁻¹' A ∩ B) - (Measure.dirac 0).real A * (Measure.dirac 0).real B| = 0 := by
    simp only [vadd_eq_self_of_zero, Set.preimage_id']
    by_cases h₁ : (0 : FlatTorusFlow Λ 0) ∈ A <;> by_cases h₂ : (0 : FlatTorusFlow Λ 0) ∈ B <;>
      simp [measureReal_def, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB,
        Measure.dirac_apply' _ (hA.inter hB), h₁, h₂]
  simp_rw [hzero, intervalIntegral.integral_zero, mul_zero]
  exact tendsto_const_nhds

/-- For `Λ = ℂ` the quotient is a point, on which every probability measure is weakly mixing. -/
example {θ : ℂ} (ν : Measure (FlatTorusFlow ⊤ θ)) [IsProbabilityMeasure ν] : ν.IsWeaklyMixing :=
  have : Subsingleton (FlatTorusFlow ⊤ θ) := ⟨fun x y => by
    obtain ⟨z, rfl⟩ := mk_surjective x
    obtain ⟨w, rfl⟩ := mk_surjective y
    exact mk_eq_mk_iff.2 (AddSubgroup.mem_top _)⟩
  Measure.isWeaklyMixing_of_subsingleton

end TauCeti.Examples.FlatTorusFlow
