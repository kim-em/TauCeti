/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Interval.OneEndpoint
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The interval domain

This file realizes the open interval $`(a, b)` as the open subset
{forward_lean}`TauCeti.PDE.intervalDomain a b` of the Euclidean line
{lean}`EuclideanSpace ℝ (Fin 1)`, the setting of the Sobolev spaces and the energy forms of the PDE
library. Composition with the isometry {forward}`TauCeti.PDE.lineEquiv`, $`t \mapsto t e_0`,
identifies its Sobolev spaces with those of the real interval $`(a, b)`
({forward}`TauCeti.PDE.intervalDomainEquivL`), where functions have continuous representatives and
endpoint values.

## Main declarations

* {forward}`TauCeti.PDE.intervalDomain`: the interval $`(a, b)` as an open subset of the Euclidean
  line.
* {forward}`TauCeti.PDE.lineEquiv`: the isometry $`t \mapsto t e_0` of $`\mathbb{R}` onto the
  Euclidean line.
* {forward}`TauCeti.PDE.isBounded_intervalDomain`: the interval domain is bounded, so it has finite
  volume.
* {forward}`TauCeti.PDE.coe_intervalDomain_eq_ball`: the interval domain is a ball of the line, and
  {forward}`TauCeti.PDE.coe_intervalDomain_sub_add_eq_ball` writes every ball of the line as an
  interval domain.
* {forward}`TauCeti.PDE.forall_starConvex_intervalDomain`,
  {forward}`TauCeti.PDE.closure_intervalDomain`: the interval domain is star-shaped with respect to
  every point of that ball, and its closure is the closed ball.
* {forward}`TauCeti.PDE.gradient_comp_apply_zero`: the gradient of $`x \mapsto g (x 0)` is
  $`g'(x(0))` along the unit vector.
* {forward}`TauCeti.PDE.holderOnWith_lineEquiv_comp_ofLp_zero`: a Hölder function of the reals, read
  at the coordinate and embedded in the line, is Hölder on the line with the same constant.
* {forward}`TauCeti.PDE.volume_intervalDomain`,
  {forward}`TauCeti.PDE.volume_real_intervalDomain_of_le`: the interval domain $`(a, b)` has length
  $`b - a`.
* {forward}`TauCeti.PDE.setIntegral_intervalDomain`: integrals over the interval domain are
  integrals over the real interval.
* {forward}`TauCeti.PDE.exists_testFunction_eq_comp_apply_zero`: a test function on the real
  interval, composed with the coordinate, is a test function on every open set containing the
  interval domain.
* {forward}`TauCeti.PDE.setIntegral_mul_gradient_mul_deriv_eq_sub`: a weak solution of
  $`-(a u')' = f - G'` on an open set of the line, restricted and transferred to an interval domain
  inside it, solves the same equation on the real interval in the sense of distributions.
* {forward}`TauCeti.PDE.measurePreserving_lineEquiv_restrict`: {forward}`TauCeti.PDE.lineEquiv`
  carries Lebesgue measure on $`(a, b)` to Lebesgue measure on the interval domain.
* {forward}`TauCeti.PDE.setIntegral_mul_eq_neg_setIntegral_inner_primitive`: integration by parts
  $`\int f \varphi = -\int \langle \Phi, \nabla \varphi \rangle` against the primitive
  $`\Phi(x) = \int_a^x f`, for test functions $`\varphi` on the interval domain.
* {forward}`TauCeti.PDE.holderOnWith_lineEquiv_primitive`: the primitive of $`g \in L^q(a, b)`,
  $`q \ge 1`, is $`(1 - 1/q)`-Hölder on the interval domain with constant $`\|g\|_q`.
* {forward}`TauCeti.PDE.intervalDomainEquivL`: $`W^{1,p}` of the interval domain is $`W^{1,p}` of
  the real interval, with the value, derivative, integral, boundary part and Dirichlet form
  transferred by {forward}`TauCeti.PDE.value_intervalDomainEquivL_ae`,
  {forward}`TauCeti.PDE.gradient_intervalDomainEquivL_ae`, their inverse forms
  {forward}`TauCeti.PDE.value_intervalDomainEquivL_symm_ae` and
  {forward}`TauCeti.PDE.gradient_intervalDomainEquivL_symm_ae`, the derivative of the transfer of a
  restriction {forward}`TauCeti.PDE.gradient_intervalDomainEquivL_restrictL_ae`, the transfers of an
  a.e. formula for the value {forward}`TauCeti.PDE.value_intervalDomainEquivL_ae_comp` and
  {forward}`TauCeti.PDE.value_intervalDomainEquivL_symm_ae_comp`,
  {forward}`TauCeti.PDE.setIntegral_value_intervalDomainEquivL`,
  {forward}`TauCeti.PDE.intervalDomainEquivL_mem_w1p0Submodule_iff`,
  {forward}`TauCeti.PDE.intervalDomainEquivL_mem_w1pVanishingOnSubmodule_iff`,
  {forward}`TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_intervalDomainEquivL` and
  {forward}`TauCeti.PDE.inner_value_eq_setIntegral_intervalDomainEquivL`.
* {forward}`TauCeti.PDE.w1pVanishingOnSubmodule_empty_intervalDomain_eq_top`: for finite $`p`,
  $`W^{1,p}_\emptyset(a, b)` is all of $`W^{1,p}(a, b)`, so with no Dirichlet part the mixed problem
  on the interval domain is the Neumann problem. Its membership form is
  {forward}`TauCeti.PDE.mem_w1pVanishingOnSubmodule_empty_intervalDomain`.
* {forward}`TauCeti.PDE.norm_value_le_mul_norm_gradient_intervalDomain`: the Poincaré–Friedrichs
  inequality $`\|u\| \le (b - a) \|u'\|` on $`W^{1,p}_{\{a\}}(a, b)`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Bornology _root_.MeasureTheory Set TopologicalSpace

/-- The open interval $`(a, b)`, as an open subset of the Euclidean line
{lean}`EuclideanSpace ℝ (Fin 1)`.
-/
def intervalDomain (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Ioo a b}, isOpen_Ioo.preimage (by fun_prop)⟩

@[simp]
theorem mem_intervalDomain {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ intervalDomain a b ↔ x 0 ∈ Ioo a b :=
  Iff.rfl

/-- As a set, the interval domain consists of the points of the line whose coordinate lies in
$`(a, b)`. -/
theorem coe_intervalDomain (a b : ℝ) :
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Ioo a b} := by
  ext x
  exact mem_intervalDomain

/-- The interval domain $`(a, b)` is preconnected. -/
theorem isPreconnected_intervalDomain (a b : ℝ) :
    IsPreconnected (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) :=
  ((convex_Ioo a b).linear_preimage (EuclideanSpace.projₗ (0 : Fin 1))).isPreconnected

variable {a b : ℝ}

/-- The Euclidean line is isometric to $`\mathbb{R}`, through $`t \mapsto t e_0`, with inverse
$`x \mapsto x 0`. -/
def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- The inverse of {name}`TauCeti.PDE.lineEquiv` is the coordinate $`x \mapsto x 0`. -/
@[simp] theorem lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

/-- {name}`TauCeti.PDE.lineEquiv` preserves Lebesgue measure. -/
theorem measurePreserving_lineEquiv : MeasurePreserving lineEquiv volume volume :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr

/-- The inverse of {name}`TauCeti.PDE.lineEquiv` preserves Lebesgue measure. -/
theorem measurePreserving_lineEquiv_symm :
    MeasurePreserving lineEquiv.symm volume volume :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm

/-- The coordinate of {lean}`TauCeti.PDE.lineEquiv t` is {lean}`t`. -/
@[simp] theorem lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- A point of the Euclidean line is {name}`TauCeti.PDE.lineEquiv` of its coordinate. Together with
the simp lemma {name}`TauCeti.PDE.lineEquiv_symm_apply`, this lets {tactic}`simp` close
{lean}`lineEquiv (lineEquiv.symm x) = x`. -/
@[simp] theorem lineEquiv_ofLp_zero (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv (x 0) = x := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.apply_symm_apply]

open scoped Gradient in
/-- The gradient of $`x \mapsto g (x 0)` on the Euclidean line is $`g'(x(0))` along the unit vector.
-/
theorem gradient_comp_apply_zero (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) => g (y 0)) x = lineEquiv (deriv g (x 0)) := by
  have h : (fun y : EuclideanSpace ℝ (Fin 1) => g (y 0)) = g ∘ lineEquiv.symm := by
    funext y
    simp [lineEquiv_symm_apply]
  rw [h, gradient_comp_linearIsometryEquiv_right, LinearIsometryEquiv.symm_symm,
    gradient_eq_deriv', lineEquiv_symm_apply]

open scoped NNReal in
/-- A Hölder bound for {lean}`g` on {lean}`s` gives one with the same constant and exponent for any
{lean}`h` on a set {lean}`t` that {name}`TauCeti.PDE.lineEquiv` maps into {lean}`s`, provided
{lean}`h` varies on {lean}`t` at most as much as {lean}`g ∘ lineEquiv`. -/
theorem holderOnWith_of_dist_le_comp_lineEquiv {Y : Type*} [PseudoMetricSpace Y]
    {C α : ℝ≥0} {g : EuclideanSpace ℝ (Fin 1) → Y} {s : Set (EuclideanSpace ℝ (Fin 1))}
    (hg : HolderOnWith C α g s) {t : Set ℝ} (hts : MapsTo lineEquiv t s) {Z : Type*}
    [PseudoMetricSpace Z] {h : ℝ → Z}
    (hh : ∀ τ ∈ t, ∀ σ ∈ t, dist (h τ) (h σ) ≤ dist (g (lineEquiv τ)) (g (lineEquiv σ))) :
    HolderOnWith C α h t :=
  HolderOnWith.of_dist_le fun τ hτ σ hσ => (hh τ hτ σ hσ).trans
    (by simpa only [lineEquiv.dist_map] using hg.dist_le (hts hτ) (hts hσ))

open scoped NNReal in
/-- A function {lean}`β`-Hölder on a set {lean}`T` of reals gives, read at the coordinate and
embedded in the line by {name}`TauCeti.PDE.lineEquiv`, a function {lean}`β`-Hölder with the same
constant on every set {lean}`S` of the line whose points have their coordinate in {lean}`T`. -/
theorem holderOnWith_lineEquiv_comp_ofLp_zero {S : Set (EuclideanSpace ℝ (Fin 1))} {T : Set ℝ}
    {g : ℝ → ℝ} {K β : ℝ≥0} (hg : HolderOnWith K β g T) (hST : ∀ x ∈ S, x 0 ∈ T) :
    HolderOnWith K β (fun x => lineEquiv (g (x 0))) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [LinearIsometryEquiv.dist_map, EuclideanSpace.dist_fin_one]
  exact hg.dist_le (hST x hx) (hST y hy)

/-- The interval domain is the preimage of the real interval under the coordinate. -/
theorem coe_intervalDomain_eq_preimage :
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = lineEquiv.symm ⁻¹' Ioo a b := by
  ext x
  simp

/-- The real interval is the preimage of the interval domain under {name}`TauCeti.PDE.lineEquiv`. -/
@[simp] theorem preimage_lineEquiv_intervalDomain :
    lineEquiv ⁻¹' (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = Ioo a b := by
  rw [coe_intervalDomain_eq_preimage, ← preimage_comp]
  simp

/-- {name}`TauCeti.PDE.lineEquiv` carries Lebesgue measure on the real interval $`(a, b)` to
Lebesgue measure on the interval domain. -/
theorem measurePreserving_lineEquiv_restrict :
    MeasurePreserving lineEquiv (volume.restrict (Ioo a b))
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have := measurePreserving_lineEquiv.restrict_preimage (intervalDomain a b).isOpen.measurableSet
  rwa [preimage_lineEquiv_intervalDomain] at this

/-- The inverse of {name}`TauCeti.PDE.lineEquiv` carries Lebesgue measure on the interval domain to
Lebesgue measure on the real interval $`(a, b)`. -/
theorem measurePreserving_lineEquiv_symm_restrict :
    MeasurePreserving lineEquiv.symm
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))
      (volume.restrict (Ioo a b)) := by
  have := measurePreserving_lineEquiv_symm.restrict_preimage (measurableSet_Ioo (a := a) (b := b))
  rwa [← coe_intervalDomain_eq_preimage] at this

open scoped ENNReal in
/-- The $`L^q` norm of {lean}`f ∘ lineEquiv` on $`(a, b)` is at most that of {lean}`f` on any set
containing the interval domain $`(a, b)`, on which {lean}`f` is in $`L^q`. -/
theorem toReal_eLpNorm_comp_lineEquiv_le {s : Set (EuclideanSpace ℝ (Fin 1))}
    (hs : (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) ⊆ s)
    {E : Type*} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin 1) → E} {q : ℝ≥0∞}
    (hf : MemLp f q (volume.restrict s)) :
    (eLpNorm (fun t => f (lineEquiv t)) q (volume.restrict (Ioo a b))).toReal ≤
      (eLpNorm f q (volume.restrict s)).toReal := by
  rw [← Function.comp_def, eLpNorm_comp_measurePreserving
    (hf.mono_measure (Measure.restrict_mono hs le_rfl)).aestronglyMeasurable
    measurePreserving_lineEquiv_restrict]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))

/-- The interval domain $`(a, b)` is bounded. -/
theorem isBounded_intervalDomain :
    IsBounded (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [coe_intervalDomain_eq_preimage]
  exact lineEquiv.symm.antilipschitzWith.isBounded_preimage (Metric.isBounded_Ioo a b)

/-- The interval domain $`(a, b)` is the ball of radius $`(b - a) / 2` about the midpoint. -/
theorem coe_intervalDomain_eq_ball :
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.ball (lineEquiv ((a + b) / 2)) ((b - a) / 2) := by
  ext x
  rw [Metric.mem_ball, ← lineEquiv.symm.dist_map]
  simp only [LinearIsometryEquiv.symm_apply_apply, Real.dist_eq, abs_sub_lt_iff, SetLike.mem_coe,
    mem_intervalDomain, mem_Ioo, lineEquiv_symm_apply]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The ball $`B(x_0, r)` of the line is the interval domain {lean}`(x₀ 0 - r, x₀ 0 + r)`. -/
theorem coe_intervalDomain_sub_add_eq_ball (x₀ : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.ball x₀ r := by
  rw [coe_intervalDomain_eq_ball, show (x₀ 0 - r + (x₀ 0 + r)) / 2 = x₀ 0 by ring,
    show (x₀ 0 + r - (x₀ 0 - r)) / 2 = r by ring, lineEquiv_ofLp_zero]

/-- The interval domain $`(a, b)` is star-shaped with respect to every point of the ball of radius
$`(b - a) / 2` about the midpoint, since it is that ball. -/
theorem forall_starConvex_intervalDomain :
    ∀ y ∈ Metric.ball (lineEquiv ((a + b) / 2)) ((b - a) / 2),
      StarConvex ℝ y (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [coe_intervalDomain_eq_ball]
  exact fun y hy => (convex_ball _ _).starConvex hy

/-- For $`a < b`, the closure of the interval domain $`(a, b)` is the closed ball of radius
$`(b - a) / 2` about the midpoint. -/
theorem closure_intervalDomain (hab : a < b) :
    closure (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.closedBall (lineEquiv ((a + b) / 2)) ((b - a) / 2) := by
  rw [coe_intervalDomain_eq_ball, closure_ball _ (half_pos (sub_pos.2 hab)).ne']

/-- {name}`TauCeti.PDE.lineEquiv` maps {lean}`[x₀ 0 - r, x₀ 0 + r]` into $`B(x_0, \rho)` when
$`r < \rho`. -/
theorem mapsTo_lineEquiv_Icc_ball (x₀ : EuclideanSpace ℝ (Fin 1)) {r ρ : ℝ} (hrρ : r < ρ) :
    MapsTo lineEquiv (Icc (x₀ 0 - r) (x₀ 0 + r)) (Metric.ball x₀ ρ) := fun t ht => by
  rw [Metric.mem_ball, ← lineEquiv_ofLp_zero x₀, lineEquiv.dist_map, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- The interval domain $`(a, b)` has finite volume. -/
instance instIsFiniteMeasureRestrictIntervalDomain :
    IsFiniteMeasure (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_restrict.2 isBounded_intervalDomain.measure_lt_top.ne

/-- The interval domain $`(a, b)` has volume $`b - a`. -/
@[simp]
theorem volume_intervalDomain :
    volume (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = ENNReal.ofReal (b - a) := by
  rw [coe_intervalDomain_eq_preimage,
    measurePreserving_lineEquiv_symm.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

/-- The interval domain $`(a, b)` with $`a \le b` has length $`b - a`. -/
theorem volume_real_intervalDomain_of_le (hab : a ≤ b) :
    volume.real (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = b - a := by
  rw [measureReal_def, volume_intervalDomain, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- Integrals over the interval domain are integrals over the real interval: for
$`f : \mathbb{R} \to E`, the integral of $`x \mapsto f (x 0)` over
{lean}`TauCeti.PDE.intervalDomain a b` is {lean}`∫ t in Ioo a b, f t`. -/
theorem setIntegral_intervalDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x in (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))), f (x 0) =
      ∫ t in Ioo a b, f t := by
  have h := measurePreserving_lineEquiv.setIntegral_preimage_emb
    lineEquiv.toHomeomorph.measurableEmbedding (fun x => f (x 0))
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))
  rw [preimage_lineEquiv_intervalDomain] at h
  simp only [lineEquiv_apply_zero] at h
  exact h.symm

/-! ### Test functions and primitives on the interval domain -/

section Primitive

open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-- *Integration by parts against a primitive on the line.* For a test function {lean}`φ` on the
interval domain $`(s_0, s_1)` and {lean}`f` integrable along it,
$`\int f \varphi = -\int \langle \Phi, \nabla \varphi \rangle`, where $`\Phi(x) = \int_{s_0}^x f`
along the unit vector. -/
theorem setIntegral_mul_eq_neg_setIntegral_inner_primitive {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : IntervalIntegrable (fun t => f (lineEquiv t)) volume s₀ s₁)
    (φ : 𝓓(intervalDomain s₀ s₁, ℝ)) :
    ∫ x in intervalDomain s₀ s₁, f x * φ x =
      -∫ x in intervalDomain s₀ s₁, ⟪lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
  set ψ : ℝ → ℝ := fun t => φ (lineEquiv t) with hψ
  have hψd : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).comp lineEquiv.contDiff
  have hφ : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) = fun y => ψ (y 0) := by
    funext x
    simp [hψ]
  have hgrad : ∀ x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = lineEquiv (deriv ψ (x 0)) :=
    fun x => by rw [hφ, gradient_comp_apply_zero]
  -- `φ` vanishes at the right endpoint, which lies outside the interval domain.
  have hψ₁ : ψ s₁ = 0 :=
    image_eq_zero_of_notMem_tsupport (f := (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) fun h => by
      simpa using φ.tsupport_subset h
  have key := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hs hψd hf
  rw [hψ₁, zero_smul, zero_sub] at key
  have hIoo {g : ℝ → ℝ} : ∫ t in Ioo s₀ s₁, g t = ∫ t in s₀..s₁, g t := by
    rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  calc ∫ x in intervalDomain s₀ s₁, f x * φ x
      = ∫ (x : EuclideanSpace ℝ (Fin 1)) in intervalDomain s₀ s₁,
          (fun t => ψ t • f (lineEquiv t)) (x 0) :=
        setIntegral_congr_fun (intervalDomain s₀ s₁).isOpen.measurableSet fun x _ => by
          simp [hψ, mul_comm]
    _ = -∫ t in s₀..s₁, deriv ψ t • ∫ s in s₀..t, f (lineEquiv s) := by
        rw [key, neg_neg, ← hIoo]
        exact setIntegral_intervalDomain fun t => ψ t • f (lineEquiv t)
    _ = -∫ (x : EuclideanSpace ℝ (Fin 1)) in intervalDomain s₀ s₁,
          (fun t => deriv ψ t • ∫ s in s₀..t, f (lineEquiv s)) (x 0) := by
        rw [← hIoo]
        exact congrArg Neg.neg
          (setIntegral_intervalDomain fun t => deriv ψ t • ∫ s in s₀..t, f (lineEquiv s)).symm
    _ = _ := by
        congr 1
        refine setIntegral_congr_fun (intervalDomain s₀ s₁).isOpen.measurableSet fun x _ => ?_
        simp only [hgrad, LinearIsometryEquiv.inner_map_map, smul_eq_mul]
        simp [mul_comm]

/-- The primitive $`\Phi(x) = \int_{s_0}^x g` of $`g \in L^q(s_0, s_1)`, $`q \ge 1`, along the unit
vector of the line is $`(1 - 1/q)`-Hölder on the interval domain $`(s_0, s_1)` with constant
$`\|g\|_q`. -/
theorem holderOnWith_lineEquiv_primitive {s₀ s₁ : ℝ} (hs : s₀ < s₁) {g : ℝ → ℝ}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hg : MemLp g q (volume.restrict (Ioo s₀ s₁))) :
    HolderOnWith (eLpNorm g q (volume.restrict (Ioo s₀ s₁))).toNNReal
      (1 - 1 / q.toReal).toNNReal
      (fun x : EuclideanSpace ℝ (Fin 1) => lineEquiv (∫ t in s₀..x 0, g t))
      (intervalDomain s₀ s₁) := by
  have : IsFiniteMeasure (volume.restrict (Ioo s₀ s₁)) := Real.isFiniteMeasure_restrict_Ioo s₀ s₁
  have hgi : IntegrableOn g (Ioo s₀ s₁) := hg.integrable hq
  have hγ : 0 ≤ 1 - 1 / q.toReal := ENNReal.one_sub_one_div_toReal_nonneg hq
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hd : dist x y = |x 0 - y 0| := by
    rw [← lineEquiv.symm.dist_map, lineEquiv_symm_apply, lineEquiv_symm_apply, Real.dist_eq]
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, Real.coe_toNNReal _ hγ,
    ENNReal.coe_toNNReal_eq_toReal, hd, mul_comm]
  exact (hasWeakLineDerivOn_intervalIntegral_left hgi).norm_sub_le_rpow_mul_eLpNorm hq hg
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hgi
      (left_mem_Icc.2 hs.le)) Filter.EventuallyEq.rfl
    (Ioo_subset_Icc_self (mem_intervalDomain.1 hy)) (Ioo_subset_Icc_self (mem_intervalDomain.1 hx))

end Primitive

/-! ### Sobolev functions on the interval domain and on the real interval -/

section Sobolev

open scoped ENNReal InnerProductSpace

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem coe_Ioo_eq_preimage_intervalDomain :
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) =
      lineEquiv.toAffineIsometryEquiv ⁻¹'
        (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  exact preimage_lineEquiv_intervalDomain.symm

private theorem coe_intervalDomain_eq_preimage_Ioo :
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) =
      lineEquiv.toAffineIsometryEquiv.symm ⁻¹' ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) := by
  rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv_symm]
  exact coe_intervalDomain_eq_preimage

/-- *Sobolev functions on the interval domain are Sobolev functions on the real interval.*
Composition with {name}`TauCeti.PDE.lineEquiv` identifies $`W^{1,p}` of the interval domain
$`(a, b)` of the Euclidean line with $`W^{1,p}` of the real interval $`(a, b)`. -/
def intervalDomainEquivL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p volume (intervalDomain a b) p ≃L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  .ofContinuousLinearMap
    (W1p.compAffineIsometryEquivL lineEquiv.toAffineIsometryEquiv
      coe_Ioo_eq_preimage_intervalDomain)
    (W1p.compAffineIsometryEquivL lineEquiv.toAffineIsometryEquiv.symm
      coe_intervalDomain_eq_preimage_Ioo)
    (ContinuousLinearMap.ext fun w => W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      lineEquiv.toAffineIsometryEquiv.symm coe_intervalDomain_eq_preimage_Ioo
      coe_Ioo_eq_preimage_intervalDomain w)
    (ContinuousLinearMap.ext fun u => W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      lineEquiv.toAffineIsometryEquiv coe_Ioo_eq_preimage_intervalDomain
      coe_intervalDomain_eq_preimage_Ioo u)

private theorem intervalDomainEquivL_apply (u : W1p volume (intervalDomain a b) p) :
    intervalDomainEquivL a b p u = W1p.compAffineIsometryEquivL lineEquiv.toAffineIsometryEquiv
      coe_Ioo_eq_preimage_intervalDomain u :=
  rfl

private theorem intervalDomainEquivL_symm_apply (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (intervalDomainEquivL a b p).symm w = W1p.compAffineIsometryEquivL
      lineEquiv.toAffineIsometryEquiv.symm coe_intervalDomain_eq_preimage_Ioo w :=
  rfl

/-- The value of the transfer of {lean}`u` to the real interval is the value of {lean}`u` along
{name}`TauCeti.PDE.lineEquiv`. -/
theorem value_intervalDomainEquivL_ae (u : W1p volume (intervalDomain a b) p) :
    W1p.value (intervalDomainEquivL a b p u) =ᵐ[volume.restrict (Ioo a b)]
      fun t => W1p.value u (lineEquiv t) := by
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae _
    coe_Ioo_eq_preimage_intervalDomain u] with t ht
  rw [intervalDomainEquivL_apply, ht, LinearIsometryEquiv.coe_toAffineIsometryEquiv]

/-- If the value of {lean}`u` is {lean}`f` almost everywhere on the interval domain, then the value
of its transfer to the real interval is {lean}`f ∘ TauCeti.PDE.lineEquiv` almost everywhere on
$`(a, b)`. -/
theorem value_intervalDomainEquivL_ae_comp {u : W1p volume (intervalDomain a b) p}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : W1p.value u =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] f) :
    W1p.value (intervalDomainEquivL a b p u) =ᵐ[volume.restrict (Ioo a b)]
      fun t => f (lineEquiv t) := by
  filter_upwards [value_intervalDomainEquivL_ae u,
    measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae hu] with t h1 h2
  rw [h1, h2]

/-- The weak derivative of the transfer of {lean}`u` to the real interval is the coordinate of the
weak gradient of {lean}`u` along {name}`TauCeti.PDE.lineEquiv`. -/
theorem gradient_intervalDomainEquivL_ae (u : W1p volume (intervalDomain a b) p) :
    W1p.gradient (intervalDomainEquivL a b p u) =ᵐ[volume.restrict (Ioo a b)]
      fun t => W1p.gradient u (lineEquiv t) 0 := by
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae _
    coe_Ioo_eq_preimage_intervalDomain u] with t ht
  rw [intervalDomainEquivL_apply, ht,
    LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, lineEquiv_symm_apply]

/-- The weak derivative of the transfer to $`(a, b)` of the restriction of {lean}`u` to the interval
domain is the coordinate of the weak gradient of {lean}`u` along {name}`TauCeti.PDE.lineEquiv`. -/
theorem gradient_intervalDomainEquivL_restrictL_ae {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hU : intervalDomain a b ≤ Ω) (u : W1p volume Ω p) :
    W1p.gradient (intervalDomainEquivL a b p (W1p.restrictL hU u))
      =ᵐ[volume.restrict (Ioo a b)] fun t => W1p.gradient u (lineEquiv t) 0 := by
  filter_upwards [gradient_intervalDomainEquivL_ae (W1p.restrictL hU u),
    measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
      (W1p.gradient_restrictL_ae hU u)] with t h1 h2
  rw [h1, h2]

/-- The value of the transfer of {lean}`w` back to the interval domain is the value of {lean}`w` at
the coordinate $`x(0)`. -/
theorem value_intervalDomainEquivL_symm_ae (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.value ((intervalDomainEquivL a b p).symm w)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => W1p.value w (x 0) := by
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae _
    coe_intervalDomain_eq_preimage_Ioo w] with x hx
  rw [intervalDomainEquivL_symm_apply, hx, LinearIsometryEquiv.coe_toAffineIsometryEquiv_symm,
    lineEquiv_symm_apply]

/-- If the value of {lean}`w` is {lean}`f` almost everywhere on $`(a, b)`, then the value of its
transfer back to the interval domain is $`f(x(0))` almost everywhere. -/
theorem value_intervalDomainEquivL_symm_ae_comp {w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    {f : ℝ → ℝ} (hw : W1p.value w =ᵐ[volume.restrict (Ioo a b)] f) :
    W1p.value ((intervalDomainEquivL a b p).symm w)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => f (x 0) := by
  filter_upwards [value_intervalDomainEquivL_symm_ae w,
    measurePreserving_lineEquiv_symm_restrict.quasiMeasurePreserving.ae hw] with x h1 h2
  rw [h1]
  simpa using h2

/-- The weak gradient of the transfer of {lean}`w` back to the interval domain is the weak
derivative of {lean}`w` at the coordinate $`x(0)`, embedded in the line by
{name}`TauCeti.PDE.lineEquiv`. -/
theorem gradient_intervalDomainEquivL_symm_ae (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.gradient ((intervalDomainEquivL a b p).symm w)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => lineEquiv (W1p.gradient w (x 0)) := by
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae _
    coe_intervalDomain_eq_preimage_Ioo w] with x hx
  rw [intervalDomainEquivL_symm_apply, hx, AffineIsometryEquiv.linearIsometryEquiv_symm,
    LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv_symm, lineEquiv_symm_apply]

/-- The transfer to the real interval preserves the $`L^p` norm of the value. -/
theorem norm_value_intervalDomainEquivL (u : W1p volume (intervalDomain a b) p) :
    ‖W1p.value (intervalDomainEquivL a b p u)‖ = ‖W1p.value u‖ :=
  W1p.norm_value_compAffineIsometryEquivL _ _ u

/-- The transfer to the real interval preserves the $`L^p` norm of the weak gradient. -/
theorem norm_gradient_intervalDomainEquivL (u : W1p volume (intervalDomain a b) p) :
    ‖W1p.gradient (intervalDomainEquivL a b p u)‖ = ‖W1p.gradient u‖ :=
  W1p.norm_gradient_compAffineIsometryEquivL _ _ u

/-- *Boundary parts under the transfer to the real interval.* The transfer of {lean}`u` vanishes on
$`\operatorname{lineEquiv}^{-1}(\Gamma)` exactly when {lean}`u` vanishes on {lean}`Γ`. -/
theorem intervalDomainEquivL_mem_w1pVanishingOnSubmodule_iff
    {Γ : Set (EuclideanSpace ℝ (Fin 1))} {u : W1p volume (intervalDomain a b) p} :
    intervalDomainEquivL a b p u ∈
        w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ p (lineEquiv ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule volume (intervalDomain a b) p Γ := by
  have h : lineEquiv ⁻¹' Γ = lineEquiv.toAffineIsometryEquiv ⁻¹' Γ := by
    rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  rw [h, intervalDomainEquivL_apply]
  exact W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff
    lineEquiv.toAffineIsometryEquiv coe_Ioo_eq_preimage_intervalDomain

/-- *Zero boundary values under the transfer to the real interval.* The transfer of {lean}`u` lies
in $`W^{1,p}_0(a, b)` exactly when {lean}`u` lies in $`W^{1,p}_0` of the interval domain. -/
theorem intervalDomainEquivL_mem_w1p0Submodule_iff {u : W1p volume (intervalDomain a b) p} :
    intervalDomainEquivL a b p u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p ↔
      u ∈ w1p0Submodule volume (intervalDomain a b) p := by
  rw [intervalDomainEquivL_apply]
  exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff _ _

/-- The transfer of {lean}`u` to the real interval vanishes at {lean}`c` exactly when {lean}`u`
vanishes at the point {lean}`TauCeti.PDE.lineEquiv c` of the Euclidean line. -/
theorem intervalDomainEquivL_mem_w1pVanishingOnSubmodule_singleton_iff {c : ℝ}
    {u : W1p volume (intervalDomain a b) p} :
    intervalDomainEquivL a b p u ∈ w1pVanishingOnSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ p {c} ↔
      u ∈ w1pVanishingOnSubmodule volume (intervalDomain a b) p {lineEquiv c} := by
  have h : lineEquiv ⁻¹' {lineEquiv c} = {c} := by
    ext t
    simp
  rw [← intervalDomainEquivL_mem_w1pVanishingOnSubmodule_iff, h]

/-- *$`W^{1,p}_\emptyset` of the interval domain is all of $`W^{1,p}`.* For $`1 \le p < \infty`,
every Sobolev function on the interval domain $`(a, b)` lies in the space $`W^{1,p}_\emptyset(a, b)`
of the mixed problem with no Dirichlet part, as on the real interval
({name}`TauCeti.W1p.w1pVanishingOnSubmodule_empty_Ioo_eq_top`). -/
theorem w1pVanishingOnSubmodule_empty_intervalDomain_eq_top (hp : p ≠ ⊤) :
    w1pVanishingOnSubmodule volume (intervalDomain a b) p ∅ = ⊤ :=
  eq_top_iff.2 fun u _ => intervalDomainEquivL_mem_w1pVanishingOnSubmodule_iff.1 <| by
    rw [preimage_empty, W1p.w1pVanishingOnSubmodule_empty_Ioo_eq_top hp]
    exact ClosedSubmodule.mem_top

/-- For $`1 \le p < \infty`, every $`u \in W^{1,p}(a, b)` lies in $`W^{1,p}_\emptyset(a, b)`
({name}`TauCeti.PDE.w1pVanishingOnSubmodule_empty_intervalDomain_eq_top`). -/
@[simp]
theorem mem_w1pVanishingOnSubmodule_empty_intervalDomain (hp : p ≠ ⊤)
    (u : W1p volume (intervalDomain a b) p) :
    u ∈ w1pVanishingOnSubmodule volume (intervalDomain a b) p ∅ := by
  rw [w1pVanishingOnSubmodule_empty_intervalDomain_eq_top hp]
  exact ClosedSubmodule.mem_top

/-- *The Poincaré–Friedrichs inequality on the interval domain with $`\Gamma = \{a\}`*: every
$`u \in W^{1,p}_{\{a\}}(a, b)` satisfies $`\|u\|_{L^p} \le (b - a) \|u'\|_{L^p}`. -/
theorem norm_value_le_mul_norm_gradient_intervalDomain (hab : a < b)
    {u : W1p volume (intervalDomain a b) p}
    (hu : u ∈ w1pVanishingOnSubmodule volume (intervalDomain a b) p {lineEquiv a}) :
    ‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖ := by
  rw [← norm_value_intervalDomainEquivL, ← norm_gradient_intervalDomainEquivL]
  exact W1p.norm_value_le_mul_norm_gradient_of_intervalTraceL_fst_eq_zero hab
    (W1p.intervalTraceL_fst_eq_zero_of_mem_w1pVanishingOnSubmodule_singleton hab
      (intervalDomainEquivL_mem_w1pVanishingOnSubmodule_singleton_iff.2 hu))

/-- Integrals over the interval domain are integrals over the real interval along
{name}`TauCeti.PDE.lineEquiv`. -/
theorem setIntegral_intervalDomain_eq_setIntegral_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ x in (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))), F x =
      ∫ t in Ioo a b, F (lineEquiv t) := by
  rw [← setIntegral_intervalDomain]
  simp_rw [← lineEquiv_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- An integral over a measurable set {lean}`s` of a function {lean}`g` vanishing off an interval
domain $`(a, b) \subseteq s` is the integral of {lean}`g ∘ lineEquiv` over the real interval
$`(a, b)`. -/
theorem setIntegral_eq_setIntegral_Ioo_of_forall_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : MeasurableSet s)
    (hB : (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) ⊆ s)
    {g : EuclideanSpace ℝ (Fin 1) → E} (hg : ∀ x, x 0 ∉ Ioo a b → g x = 0) :
    ∫ x in s, g x = ∫ t in Ioo a b, g (lineEquiv t) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs hB
    fun x hx => hg x (by simpa using hx.2), setIntegral_intervalDomain_eq_setIntegral_Ioo]

open scoped Distributions in
/-- A test function {lean}`φ` on the real interval $`(a, b)` gives the test function
$`x \mapsto \varphi (x 0)` on every open set {lean}`Ω` of the line containing the interval domain
$`(a, b)`. -/
theorem exists_testFunction_eq_comp_apply_zero {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hU : intervalDomain a b ≤ Ω) (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    ∃ ψ : 𝓓(Ω, ℝ), (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) = fun y => φ (y 0) := by
  have hmaps : MapsTo (lineEquiv.toContinuousLinearEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
      (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) Ω := fun t ht =>
    hU (mem_intervalDomain.2 (by simpa using ht))
  refine ⟨lineEquiv.toContinuousLinearEquiv.transportTestFunction ℝ hmaps φ, funext fun y => ?_⟩
  simp

/-- The integral of {lean}`u` over the interval domain is the integral of its transfer over the real
interval. -/
theorem setIntegral_value_intervalDomainEquivL (u : W1p volume (intervalDomain a b) p) :
    ∫ x in (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))), W1p.value u x =
      ∫ t in Ioo a b, W1p.value (intervalDomainEquivL a b p u) t := by
  rw [setIntegral_intervalDomain_eq_setIntegral_Ioo]
  exact integral_congr_ae (value_intervalDomainEquivL_ae u).symm

/-- The Dirichlet form of $`-\Delta` on the interval domain is $`\int_a^b v' u'`, computed on the
real interval. -/
theorem energyFormH1_one_zero_zero_eq_setIntegral_intervalDomainEquivL
    (u v : W1p volume (intervalDomain a b) 2) :
    energyFormH1 (fun _ => 1) 0 0 u v =
      ∫ t in Ioo a b, W1p.gradient (intervalDomainEquivL a b 2 v) t *
        W1p.gradient (intervalDomainEquivL a b 2 u) t := by
  rw [energyFormH1_one_zero_zero_apply, setIntegral_intervalDomain_eq_setIntegral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [gradient_intervalDomainEquivL_ae u, gradient_intervalDomainEquivL_ae v]
    with t hu hv
  simp [hu, hv, dotProduct]

/-- The $`L^2` pairing on the interval domain is $`\int_a^b u v`, computed on the real interval. -/
theorem inner_value_eq_setIntegral_intervalDomainEquivL
    (u v : W1p volume (intervalDomain a b) 2) :
    ⟪W1p.value u, W1p.value v⟫_ℝ =
      ∫ t in Ioo a b, W1p.value (intervalDomainEquivL a b 2 u) t *
        W1p.value (intervalDomainEquivL a b 2 v) t := by
  rw [W1p.inner_value_eq_setIntegral, setIntegral_intervalDomain_eq_setIntegral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_intervalDomainEquivL_ae u, value_intervalDomainEquivL_ae v] with t hu hv
  rw [hu, hv]

open scoped Distributions Gradient in
/-- *The weak equation on the line, restricted to an interval.* Let $`u \in H^1(\Omega)` solve
$`-(a u')' = f - G'` weakly on an open set $`\Omega` of the Euclidean line, tested against test
functions on $`\Omega`, and let the interval domain $`(c_0, c_1)` lie in $`\Omega`. Then the
transfer $`v` of {lean}`u` to the real interval $`(c_0, c_1)` solves $`-(a_{00} v')' = f + F'` there
in the sense of distributions, with the coefficient, the field and the datum read along
{name}`TauCeti.PDE.lineEquiv` and $`F = -G_0`. -/
theorem setIntegral_mul_gradient_mul_deriv_eq_sub
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c₀ c₁ : ℝ} (hB : intervalDomain c₀ c₁ ≤ Omega)
    {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (φ : 𝓓(⟨Ioo c₀ c₁, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo c₀ c₁, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t * deriv φ t =
      (∫ t in Ioo c₀ c₁, f (lineEquiv t) * φ t) -
        ∫ t in Ioo c₀ c₁, -G (lineEquiv t) 0 * deriv φ t := by
  -- The test function `x ↦ φ (x 0)` on `Ω`, supported in the interval domain.
  obtain ⟨ψ, hψ⟩ := exists_testFunction_eq_comp_apply_zero hB φ
  have hgψ : ∀ x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x 0 = deriv φ (x 0) := fun x => by
    rw [hψ, gradient_comp_apply_zero, lineEquiv_apply_zero]
  have hφ0 : ∀ t ∉ Ioo c₀ c₁, φ t = 0 ∧ deriv φ t = 0 := fun t ht => by
    have ht' : t ∉ tsupport (φ : ℝ → ℝ) := fun h => ht (φ.tsupport_subset h)
    exact ⟨image_eq_zero_of_notMem_tsupport ht',
      Function.notMem_support.1 fun h => ht' (support_deriv_subset h)⟩
  have h := hu ψ
  rw [energyFormH1_zero_zero_eq_setIntegral] at h
  have hL : ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ) x) (W1p.gradient u x) =
      ∫ t in Ioo c₀ c₁, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t * deriv φ t := by
    calc _ = ∫ x in Omega, deriv φ (x 0) * (a x 0 0 * W1p.gradient u x 0) := by
          refine integral_congr_ae ?_
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
          rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_fin_one_apply, hgψ]
          ring
      _ = ∫ t in Ioo c₀ c₁, deriv φ t * (a (lineEquiv t) 0 0 * W1p.gradient u (lineEquiv t) 0) := by
          rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
            Omega.isOpen.measurableSet hB fun x hx => by simp [(hφ0 _ hx).2]]
          simp
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [gradient_intervalDomainEquivL_restrictL_ae hB u] with t h
          rw [h]
          ring
  have hG : ∫ x in Omega, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
      ∫ t in Ioo c₀ c₁, G (lineEquiv t) 0 * deriv φ t := by
    have hin : ∀ x, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = G x 0 * deriv φ (x 0) :=
      fun x => by simp only [PiLp.inner_apply, Fin.sum_univ_one, hgψ, Real.inner_apply]
    simp_rw [hin]
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
      Omega.isOpen.measurableSet hB fun x hx => by simp [(hφ0 _ hx).2]]
    simp
  have hf : ∫ x in Omega, f x * ψ x = ∫ t in Ioo c₀ c₁, f (lineEquiv t) * φ t := by
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
      Omega.isOpen.measurableSet hB fun x hx => by simp [hψ, (hφ0 _ hx).1]]
    simp [hψ]
  rw [hL, hG, hf] at h
  simp only [neg_mul, integral_neg, sub_neg_eq_add, h, add_comm]

end Sobolev

end PDE

end TauCeti
