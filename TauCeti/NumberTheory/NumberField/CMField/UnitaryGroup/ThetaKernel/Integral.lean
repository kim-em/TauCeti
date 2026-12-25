/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta integrals

Let $`\Theta = (\omega, \theta)` be a theta kernel for hermitian spaces $`S` and $`T` with adelic
unitary groups $`G(s)` and $`G(t)`, and let $`\nu` be a measure on $`G(t)`. The *theta integral* of
a datum $`\varphi` is the function

  $`I(\varphi)(g) = \int \theta(\omega(g, h)\varphi)\, d\nu(h)`

on $`G(s)`. It is meant for the quotient measure of $`\Gamma_T \backslash G(t)`, the cutoff measure
$`\operatorname{cutoffMeasure}_{\Gamma_T}(\mu)` of a Haar measure $`\mu`; it is then the theta lift
of the constant function $`1` for the kernel with the two groups exchanged
({forward (full := TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral_eq_swap_lift)}`ThetaKernel.thetaIntegral_eq_swap_lift`).

A datum is *target-bounded* if the kernel is bounded, uniformly in the second variable, by a
function of moderate growth of the first: $`|\theta (\omega (g, h) \varphi)| \le m(g)` for all $`g`
and $`h`, with $`|m(g)| \le C ht_S(g)^A`. For a finite measure the theta integral of such a datum
converges, and it is continuous and left invariant under $`\Gamma_S`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral` of $`\Theta`, $`\nu` and
  $`\varphi`: the theta integral $`I(\varphi)`.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded` of $`\Theta` and
  $`\varphi`: the bound $`|\theta (\omega (g, h) \varphi)| \le m(g)` by a function
  $`m` of moderate growth.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.targetBounded` of $`\Theta`: the subspace of
  target-bounded data.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegralLinearMap` of $`\Theta` and
  $`\nu`: the theta integral as a linear map on that subspace.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral_omega`: over
  $`\Gamma_T \backslash G(t)`, $`I(\omega (k, k') \varphi)(g) = I(\varphi)(g k)`.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.exists_linearMap_eq_thetaIntegral`: a linear
  map of the datum agrees with the theta integral on target-bounded data.
* {forward}`TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.isAutomorphicFunction_thetaIntegral`:
  the theta integral of a target-bounded datum is automorphic for $`S`.

## Attribution

Ported from the source's New.Exchange.IsTargetBounded, the source's
New.Exchange.exists_linear_thetaIntegral, the source's New.Exchange.thetaIntegral_pairWeil and the
source's New.Exchange.IsTargetBounded.isAutFunction_thetaIntegral in
[src/Lib/Weil/DualPair/ThetaIntegrals.lean][ThetaIntegrals] of
leanprover-community/riemann-hypothesis at [bc0e48a9c6][riemannhypothesis-bc0e48a]
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the kernel is the one of a pair of hermitian spaces and
target-boundedness quantifies over its characters; here the kernel is any theta kernel, and the
measure is a parameter.

[ThetaIntegrals]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ThetaIntegrals.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

noncomputable section

open MeasureTheory Filter Topology NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}

namespace ThetaKernel

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (Θ : ThetaKernel S T X)

/-! ### Target-bounded data -/

/-- A datum {lean}`φ` is *target-bounded* if the kernel $`\theta (\omega (g, h) \varphi)` is
bounded, uniformly in $`h \in G(t)`, by a function of $`g \in G(s)` of moderate growth:
$`|\theta (\omega (g, h) \varphi)| \le m(g)` with $`|m(g)| \le C ht_S(g)^A`. -/
def IsTargetBounded (φ : X) : Prop :=
  ∃ m : adelicUnitaryGroup E s → ℝ, S.HasModerateGrowth m ∧ ∀ g h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ m g

theorem isTargetBounded_iff (φ : X) :
    Θ.IsTargetBounded φ ↔
      ∃ m : adelicUnitaryGroup E s → ℝ, S.HasModerateGrowth m ∧ ∀ g h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ m g :=
  Iff.rfl

/-- The datum $`0` is target-bounded. -/
theorem isTargetBounded_zero : Θ.IsTargetBounded 0 :=
  ⟨0, hasModerateGrowth_zero, fun g h ↦ by simp⟩

/-- The sum of two target-bounded data is target-bounded. -/
theorem IsTargetBounded.add {φ φ' : X} (hφ : Θ.IsTargetBounded φ) (hφ' : Θ.IsTargetBounded φ') :
    Θ.IsTargetBounded (φ + φ') := by
  obtain ⟨m, hm, hb⟩ := hφ
  obtain ⟨m', hm', hb'⟩ := hφ'
  refine ⟨m + m', hm.add hm', fun g h ↦ ?_⟩
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (hb g h) (hb' g h))

/-- A multiple of a target-bounded datum is target-bounded. -/
theorem IsTargetBounded.smul {φ : X} (hφ : Θ.IsTargetBounded φ) (c : ℂ) :
    Θ.IsTargetBounded (c • φ) := by
  obtain ⟨m, hm, hb⟩ := hφ
  refine ⟨‖c‖ • m, hm.const_smul ‖c‖, fun g h ↦ ?_⟩
  rw [map_smul, map_smul, norm_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hb g h) (norm_nonneg c)

/-- The subspace of target-bounded data. -/
def targetBounded : Submodule ℂ X where
  carrier := {φ | Θ.IsTargetBounded φ}
  add_mem' := IsTargetBounded.add Θ
  zero_mem' := Θ.isTargetBounded_zero
  smul_mem' c _ hφ := IsTargetBounded.smul Θ hφ c

@[simp]
theorem mem_targetBounded {φ : X} : φ ∈ Θ.targetBounded ↔ Θ.IsTargetBounded φ :=
  Iff.rfl

/-! ### The theta integral -/

variable [MeasurableSpace (adelicUnitaryGroup E t)] (ν : Measure (adelicUnitaryGroup E t))

/-- The *theta integral* $`I(\varphi)(g) = \int \theta(\omega(g, h)\varphi)\, d\nu(h)` of a datum
{lean}`φ`, for a measure {lean}`ν` on $`G(t)`. For the quotient measure {lean}`ν` of
$`\Gamma_T \backslash G(t)` it is the integral of the theta kernel over $`[T]`. -/
def thetaIntegral (φ : X) (g : adelicUnitaryGroup E s) : ℂ :=
  ∫ h, Θ.θ (Θ.ω (g, h) φ) ∂ν

theorem thetaIntegral_def (φ : X) (g : adelicUnitaryGroup E s) :
    Θ.thetaIntegral ν φ g = ∫ h, Θ.θ (Θ.ω (g, h) φ) ∂ν :=
  (rfl)

/-- The theta integral is the theta lift of the constant function $`1` for the kernel with the two
groups exchanged. -/
theorem thetaIntegral_eq_swap_lift (φ : X) : Θ.thetaIntegral ν φ = Θ.swap.lift ν φ 1 := by
  ext g
  simp [thetaIntegral_def, lift_def]

/-- The theta integral of the datum $`0` is zero. -/
@[simp]
theorem thetaIntegral_zero : Θ.thetaIntegral ν 0 = 0 := by
  ext g
  simp [thetaIntegral_def]

/-- The theta integral is homogeneous in the datum. -/
theorem thetaIntegral_smul (c : ℂ) (φ : X) :
    Θ.thetaIntegral ν (c • φ) = c • Θ.thetaIntegral ν φ := by
  ext g
  rw [thetaIntegral_eq_swap_lift, thetaIntegral_eq_swap_lift, Pi.smul_apply, smul_eq_mul]
  exact Θ.swap.lift_smul_datum ν c φ 1 g

/-- The theta integral is additive in the datum, for integrable kernels. -/
theorem thetaIntegral_add {φ φ' : X} {g : adelicUnitaryGroup E s}
    (hφ : Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ)) ν)
    (hφ' : Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ')) ν) :
    Θ.thetaIntegral ν (φ + φ') g = Θ.thetaIntegral ν φ g + Θ.thetaIntegral ν φ' g := by
  simp only [thetaIntegral_eq_swap_lift]
  exact Θ.swap.lift_add_datum ν (by simpa [swap_omega_apply, swap_theta] using hφ)
    (by simpa [swap_omega_apply, swap_theta] using hφ')

/-- *Translation law.* Over $`\Gamma_T \backslash G(t)`, for the cutoff measure of a right invariant
measure {lean}`μ`, acting on the datum by $`(k, k')` translates the theta integral on the right by
{lean}`k`: $`I(\omega (k, k') \varphi)(g) = I(\varphi)(g k)`. -/
theorem thetaIntegral_omega [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    [MeasurableMul₂ (adelicUnitaryGroup E t)] [Countable T.rationalPoints]
    {μ : Measure (adelicUnitaryGroup E t)} [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure T.rationalPoints (adelicUnitaryGroup E t) μ]
    [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t)]
    (φ : X) (k : adelicUnitaryGroup E s) (k' : adelicUnitaryGroup E t)
    (g : adelicUnitaryGroup E s) :
    Θ.thetaIntegral (T.rationalPoints.cutoffMeasure μ) (Θ.ω (k, k') φ) g =
      Θ.thetaIntegral (T.rationalPoints.cutoffMeasure μ) φ (g * k) := by
  -- The lift of `1` for the exchanged kernel is equivariant, and `1` is unchanged by translation.
  have h := Θ.swap.lift_omega_comp_mul_right (μ := μ) (y := 1) measurable_const
    (fun _ _ _ ↦ rfl) φ k' k g
  simp only [swap_omega_apply] at h
  rw [thetaIntegral_eq_swap_lift, thetaIntegral_eq_swap_lift]
  exact h

section Finite

variable [OpensMeasurableSpace (adelicUnitaryGroup E t)] [IsFiniteMeasure ν]

variable {Θ} in
/-- For a finite measure, the integrand $`h \mapsto \theta (\omega (g, h) \varphi)` of the theta
integral of a target-bounded datum is integrable. -/
theorem IsTargetBounded.integrable {φ : X} (hφ : Θ.IsTargetBounded φ)
    (g : adelicUnitaryGroup E s) : Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ)) ν := by
  obtain ⟨m, -, hb⟩ := hφ
  exact .of_bound (by fun_prop : Continuous fun h ↦ Θ.θ (Θ.ω (g, h) φ)).aestronglyMeasurable _
    (.of_forall fun h ↦ hb g h)

variable {Θ} in
/-- For a finite measure, the theta integral is additive on target-bounded data. -/
theorem IsTargetBounded.thetaIntegral_add {φ φ' : X} (hφ : Θ.IsTargetBounded φ)
    (hφ' : Θ.IsTargetBounded φ') :
    Θ.thetaIntegral ν (φ + φ') = Θ.thetaIntegral ν φ + Θ.thetaIntegral ν φ' := by
  ext g
  exact Θ.thetaIntegral_add ν (hφ.integrable ν g) (hφ'.integrable ν g)

/-- For a finite measure, the theta integral as a linear map on the target-bounded data. -/
def thetaIntegralLinearMap : Θ.targetBounded →ₗ[ℂ] adelicUnitaryGroup E s → ℂ where
  toFun φ := Θ.thetaIntegral ν φ
  map_add' φ φ' := φ.property.thetaIntegral_add ν φ'.property
  map_smul' c φ := by
    simp only [Submodule.coe_smul, thetaIntegral_smul, RingHom.id_apply]

@[simp]
theorem thetaIntegralLinearMap_apply (φ : Θ.targetBounded) :
    Θ.thetaIntegralLinearMap ν φ = Θ.thetaIntegral ν φ :=
  (rfl)

/-- For a finite measure, there is a linear map of the datum that agrees with the theta integral on
the target-bounded data. -/
theorem exists_linearMap_eq_thetaIntegral :
    ∃ Λ : X →ₗ[ℂ] adelicUnitaryGroup E s → ℂ,
      ∀ φ, Θ.IsTargetBounded φ → Λ φ = Θ.thetaIntegral ν φ := by
  obtain ⟨Λ, hΛ⟩ := (Θ.thetaIntegralLinearMap ν).exists_extend
  exact ⟨Λ, fun φ hφ ↦ LinearMap.congr_fun hΛ ⟨φ, hφ⟩⟩

variable {Θ} in
/-- *Automorphy.* For a finite measure, the theta integral of a target-bounded datum is
continuous and left invariant under the rational points of {lean}`S`. -/
theorem IsTargetBounded.isAutomorphicFunction_thetaIntegral {φ : X}
    (hφ : Θ.IsTargetBounded φ) : S.IsAutomorphicFunction (Θ.thetaIntegral ν φ) := by
  obtain ⟨m, hm, hb⟩ := hφ
  obtain ⟨C, hC₀, A, hC⟩ := hm.exists_nonneg
  have : LocallyCompactSpace (adelicUnitaryGroup E s) :=
    (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s).locallyCompactSpace
  refine ⟨continuous_iff_continuousAt.2 fun g₀ ↦ ?_, fun γ hγ g ↦ ?_⟩
  · -- On a compact neighbourhood `K` of `g₀` the height is bounded by some `H`, so the kernel is
    -- dominated by the constant `C * H ^ A`, integrable for the finite measure `ν`.
    obtain ⟨K, hK, hK₀⟩ := exists_compact_mem_nhds g₀
    obtain ⟨H, hH⟩ := S.exists_height_le_of_isCompact hK
    refine continuousAt_of_dominated (bound := fun _ ↦ C * H ^ A)
      (.of_forall fun g ↦
        (by fun_prop : Continuous fun h ↦ Θ.θ (Θ.ω (g, h) φ)).aestronglyMeasurable)
      (eventually_of_mem hK₀ fun g hg ↦ .of_forall fun h ↦
        ((hb g h).trans (Real.le_norm_self _)).trans ((hC g).trans ?_))
      (integrable_const _) (.of_forall fun h ↦ by fun_prop)
    have hpos := (S.height_pos g).le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (hH g hg) A) hC₀
  · simp only [thetaIntegral_def, Θ.theta_omega_rationalPoints_mul hγ]

end Finite

end ThetaKernel

end TauCeti.FramedHermitianSpace
