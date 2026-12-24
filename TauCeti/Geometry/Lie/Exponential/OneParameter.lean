/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# One-parameter subgroups from the Banach algebra exponential

For an element $`x` of a complete normed real algebra, {name}`TauCeti.expUnitHom` bundles
$`t \mapsto \operatorname{expUnit}(t \cdot x)` as a continuous one-parameter subgroup. This file
records the smoothness and initial velocity of its underlying curve, and characterizes the subgroup
by that velocity.

This is the concrete Banach-algebra model for the one-parameter subgroups of the abstract Lie-group
exponential on $`R^x`; {module -checked}`TauCeti.Geometry.Lie.Exponential.Units.Compatibility`
identifies the two.

## Main results

* {forward}`TauCeti.contDiff_exp_smul`: the algebra-valued exponential curve is real analytic.
* {forward}`TauCeti.contMDiff_expUnit_smul`: the corresponding units-valued curve is real analytic.
* {forward}`TauCeti.contMDiff_expUnitHom`: the bundled subgroup's underlying curve is real analytic.
* {forward}`TauCeti.hasDerivAt_expUnitHom_val_zero`: its initial velocity is $`x`.
* {forward}`TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt`: it is the unique continuous
  one-parameter subgroup with that initial velocity.
* {forward}`TauCeti.expUnitHom_injective`: distinct velocities generate distinct one-parameter
  subgroups.
* {forward}`TauCeti.expUnitHom_inj`: the resulting equality normal form.
* {forward}`TauCeti.eq_of_forall_exp_smul_eq`: agreeing exponential lines have equal generators.
* {forward}`TauCeti.mem_of_forall_exp_smul_mem`: a closed real subspace containing a whole
  exponential line contains its generator.
* {forward}`TauCeti.forall_commute_exp_smul_iff`: an element commutes with a whole exponential line
  exactly when it commutes with its generator.
* {forward}`TauCeti.forall_expUnit_smul_mem_range_iff_eq_zero`: an exponential line lies in the
  range of a trivial group exactly when its generator vanishes.
* {forward}`TauCeti.existsUnique_eq_expUnitHom`: a continuous one-parameter subgroup of $`R^x` whose
  underlying curve is differentiable at $`0` is $`\operatorname{expUnitHom}(x)` for a unique
  $`x : R`.
-/

public section

namespace TauCeti

open scoped ContDiff Manifold

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The algebra-valued exponential curve $`t \mapsto \exp (t \cdot x)` is real analytic. -/
@[fun_prop]
theorem contDiff_exp_smul (x : R) :
    ContDiff ℝ ω (fun t : ℝ => NormedSpace.exp (t • x)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have h : AnalyticAt ℝ (fun s : ℝ => s • x) t := by fun_prop
  -- Expose the composition so `AnalyticAt.comp` applies to the scalar-line map.
  change ContDiffAt ℝ ω (NormedSpace.exp ∘ fun s : ℝ => s • x) t
  exact (AnalyticAt.comp (f := fun s : ℝ => s • x)
    (NormedSpace.exp_analytic (𝕂 := ℝ) (t • x)) h).contDiffAt

/-- The units-valued exponential curve {lean}`fun t : ℝ => TauCeti.expUnit (t • x)` is real
analytic. -/
theorem contMDiff_expUnit_smul (x : R) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R) ω (fun t : ℝ => expUnit (t • x)) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  rw [show Units.val ∘ (fun t : ℝ => expUnit (t • x)) =
      fun t : ℝ => NormedSpace.exp (t • x) by
    funext t
    exact expUnit_coe (t • x)]
  exact (contDiff_exp_smul x).contMDiff

/-- The curve underlying {lean}`expUnitHom x` is real analytic. -/
theorem contMDiff_expUnitHom (x : R) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R) ω
      (fun t : ℝ => expUnitHom x (Multiplicative.ofAdd t)) := by
  simpa only [expUnitHom_apply] using contMDiff_expUnit_smul x

/-- After embedding $`R^x` in its model space {lean}`R`, the initial velocity of
{lean}`expUnitHom x` is {lean}`x`.

Since the manifold structure on $`R^x` is induced by this open embedding, this is the concrete
tangent-space statement for the one-parameter subgroup. -/
theorem hasDerivAt_expUnitHom_val_zero (x : R) :
    HasDerivAt (fun t : ℝ => (expUnitHom x (Multiplicative.ofAdd t) : R)) x 0 := by
  simpa only [expUnitHom_apply, expUnit_coe, zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const x (0 : ℝ)

/-- A continuous one-parameter subgroup of $`R^x` is determined by its initial velocity in
{lean}`R`. -/
theorem continuousMonoidHom_eq_expUnitHom_of_hasDerivAt
    (φ : ContinuousMonoidHom (Multiplicative ℝ) Rˣ) (x : R)
    (hφ : HasDerivAt (fun t : ℝ => (φ (Multiplicative.ofAdd t) : R)) x 0) :
    φ = expUnitHom x := by
  let f : ℝ → R := fun t => (φ (Multiplicative.ofAdd t) : R)
  let g : ℝ → R := fun t => NormedSpace.exp (t • x)
  have hφ' : HasDerivAt f x 0 := hφ
  have hf (t : ℝ) : HasDerivAt f (f t * x) t := by
    have hshift : f = fun s => f t * f (s - t) := by
      funext s
      dsimp only [f]
      rw [← Units.val_mul]
      apply congrArg Units.val
      rw [← map_mul]
      rw [← ofAdd_add]
      congr 1
      abel_nf
    have hcomp := hφ'.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
    have hderiv : HasDerivAt (fun s => f t * f (s - t)) (f t * x) t := by
      simpa only [Function.comp_apply, id_eq, one_smul] using hcomp.const_mul (f t)
    rw [← hshift] at hderiv
    exact hderiv
  have hg (t : ℝ) : HasDerivAt g (g t * x) t := hasDerivAt_exp_smul_const x t
  let rightMul : R →L[ℝ] R := ContinuousLinearMap.mulLeftRight ℝ R 1 x
  have hv : ∀ _ : ℝ, LipschitzOnWith ‖rightMul‖₊ rightMul Set.univ :=
    fun _ => rightMul.lipschitzWith.lipschitzOnWith
  have hfg : f = g := ODE_solution_unique_univ (K := ‖rightMul‖₊)
    (v := fun _ => rightMul) (s := fun _ => Set.univ) (t₀ := 0) hv
    (fun t => ⟨by simpa [rightMul] using hf t, Set.mem_univ _⟩)
    (fun t => ⟨by simpa [rightMul] using hg t, Set.mem_univ _⟩) (by simp [f, g])
  apply ContinuousMonoidHom.ext
  intro t
  rw [← ofAdd_toAdd t, expUnitHom_apply]
  apply Units.ext
  rw [expUnit_coe]
  exact congrFun hfg (Multiplicative.toAdd t)

/-- Distinct velocities generate distinct one-parameter subgroups: the generator is recovered from
$`\operatorname{expUnitHom}(x)` as the initial velocity of its underlying curve. -/
@[grind inj]
theorem expUnitHom_injective :
    Function.Injective (expUnitHom : R → ContinuousMonoidHom (Multiplicative ℝ) Rˣ) := by
  intro x y hxy
  have hx := hasDerivAt_expUnitHom_val_zero x
  rw [hxy] at hx
  exact hx.unique (hasDerivAt_expUnitHom_val_zero y)

/-- Two exponential one-parameter subgroups agree exactly when their velocities do. -/
@[simp]
theorem expUnitHom_inj {x y : R} : expUnitHom x = expUnitHom y ↔ x = y :=
  expUnitHom_injective.eq_iff

/-- *Exponential lines determine their generators.* If $`\exp (t \cdot x) = \exp (t \cdot y)` for
every real $`t` then $`x = y`. Comparing an exponential line with a known one therefore identifies
its generator. -/
theorem eq_of_forall_exp_smul_eq {x y : R}
    (h : ∀ t : ℝ, NormedSpace.exp (t • x) = NormedSpace.exp (t • y)) : x = y := by
  apply expUnitHom_injective
  apply ContinuousMonoidHom.ext
  intro t
  apply Units.ext
  rw [← ofAdd_toAdd t]
  simpa only [expUnitHom_apply, expUnit_coe] using h (Multiplicative.toAdd t)

/-- *A closed subspace containing an exponential line contains its generator.* If a closed real
subspace {lean}`S` contains $`\exp (t \cdot x)` for every real $`t`, then it contains {lean}`x`, the
velocity of the line at $`0`. -/
theorem mem_of_forall_exp_smul_mem {S : Submodule ℝ R} (hS : IsClosed (S : Set R)) {x : R}
    (h : ∀ t : ℝ, NormedSpace.exp (t • x) ∈ S) : x ∈ S := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const x (0 : ℝ)
  simpa using hderiv.hasFDerivAt.apply_mem_of_eventually_sub_mem hS
    (.of_forall fun t ↦ S.sub_mem (h t) (h 0)) 1

/-- *An element commutes with an exponential line exactly when it commutes with its generator.* The
elements commuting with {lean}`a` form a closed real subspace, which contains the generator of every
exponential line it contains. -/
theorem forall_commute_exp_smul_iff {a x : R} :
    (∀ t : ℝ, Commute a (NormedSpace.exp (t • x))) ↔ Commute a x := by
  refine ⟨fun h ↦ ?_, fun h t ↦ (h.smul_right t).exp_right⟩
  have hS : IsClosed ((Subalgebra.centralizer ℝ {a}).toSubmodule : Set R) := by
    simpa using Set.isClosed_centralizer {a}
  simpa [Subalgebra.mem_centralizer_iff, Commute, SemiconjBy] using
    mem_of_forall_exp_smul_mem hS fun t ↦ by
      simpa [Subalgebra.mem_centralizer_iff, Commute, SemiconjBy] using h t

/-- *An exponential line lies in the range of a trivial group exactly when it is constant.* For a
homomorphism {lean}`f` from a trivial group into $`R^x`, the line
{lean}`fun t : ℝ => TauCeti.expUnit (t • x)` lies in the range of {lean}`f` exactly when $`x = 0`.
-/
theorem forall_expUnit_smul_mem_range_iff_eq_zero {G : Type*} [Group G] [Subsingleton G]
    (f : G →* Rˣ) (x : R) : (∀ t : ℝ, expUnit (t • x) ∈ f.range) ↔ x = 0 := by
  refine ⟨fun h ↦ eq_of_forall_exp_smul_eq fun t ↦ ?_, by rintro rfl t; exact ⟨1, by simp⟩⟩
  obtain ⟨s, hs⟩ := h t
  rw [Subsingleton.elim s 1, map_one] at hs
  simpa only [expUnit_coe, Units.val_one, smul_zero, NormedSpace.exp_zero] using
    (congrArg Units.val hs).symm

/-- *The differentiable one-parameter subgroups of $`R^x` are exactly the exponentials.* A
continuous one-parameter subgroup whose underlying curve is differentiable at $`0` is
$`\operatorname{expUnitHom}(x)` for a unique $`x : R`. Together with {name}`expUnitHom_injective`
this identifies the one-parameter subgroups satisfying that differentiability hypothesis with
{lean}`R`, the Lie algebra of $`R^x`. The unrestricted bijection between all of
{lean}`ContinuousMonoidHom (Multiplicative ℝ) Rˣ` and {lean}`R` needs the automatic-smoothness
theorem that a merely continuous one-parameter subgroup is already differentiable, which is not
proved here. The differentiability hypothesis is stated for the {lean}`R`-valued curve, since that
is where the Banach-space derivative lives. -/
theorem existsUnique_eq_expUnitHom (φ : ContinuousMonoidHom (Multiplicative ℝ) Rˣ)
    (hφ : DifferentiableAt ℝ (fun t : ℝ => (φ (Multiplicative.ofAdd t) : R)) 0) :
    ∃! x : R, φ = expUnitHom x := by
  refine ⟨deriv (fun t : ℝ => (φ (Multiplicative.ofAdd t) : R)) 0,
    continuousMonoidHom_eq_expUnitHom_of_hasDerivAt φ _ hφ.hasDerivAt, fun y hy => ?_⟩
  exact expUnitHom_injective (hy.symm.trans
    (continuousMonoidHom_eq_expUnitHom_of_hasDerivAt φ _ hφ.hasDerivAt))

end TauCeti
