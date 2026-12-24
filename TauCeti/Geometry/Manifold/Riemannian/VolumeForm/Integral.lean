/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ZeroDim
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrating functions and top forms against the Riemannian volume form

On an oriented Riemannian manifold $`M`, a function $`f : M \to \mathbb{R}` is integrated as the top
form $`f \operatorname{vol}`, where $`\operatorname{vol}` =
{forward_lean (ns := TauCeti)}`TauCeti.riemannianVolumeForm o` is the Riemannian volume form of the
orientation $`o`:
$`\int_M f \operatorname{vol} = \operatorname{integralTopForm}(o, x \mapsto f(x) \cdot \operatorname{vol}(x))`.
This file records the basic properties of this integral that pointwise estimates need: it is
nonnegative on nonnegative functions, it commutes with constant factors, and on a compact manifold
it is additive and monotone on continuous functions. Thus a pointwise inequality $`f \le g` between
continuous functions integrates to $`\int_M f \operatorname{vol} \le \int_M g \operatorname{vol}`.

In every dimension $`m : \mathbb{N}` (including $`m = 0`), the integral of $`\operatorname{vol}`
itself is nonnegative, forces compactness of $`M` when integrable, is strictly positive on nonempty
compact $`M` for a continuous metric, and is independent of the choice of orientation $`o`.
Moreover, on a compact manifold with a continuous Riemannian metric, any rough top form $`\eta`
bounded by $`1` in absolute value on orthonormal frames satisfies
$`\int_M \eta \le \int_M \operatorname{vol}` and $`|\int_M \eta| \le \int_M \operatorname{vol}`, and
for continuous $`\eta` equality holds if and only if $`\eta = \operatorname{vol}`.

## Main results

* {forward}`TauCeti.compactSpace_of_integrableTopForm_riemannianVolumeForm` and
  {forward}`TauCeti.integrableTopForm_riemannianVolumeForm_iff_compactSpace`: integrability of
  $`\operatorname{vol}` characterizes compactness of $`M`.
* {forward}`TauCeti.integralTopForm_riemannianVolumeForm_nonneg`,
  {forward}`TauCeti.integralTopForm_riemannianVolumeForm_pos`, and
  {forward}`TauCeti.integralTopForm_riemannianVolumeForm_congr`: nonnegativity, strict positivity on
  nonempty compact manifolds, and orientation independence of $`\int_M \operatorname{vol}` in all
  dimensions.
* {forward}`TauCeti.integralTopForm_le_riemannianVolumeForm`,
  {forward}`TauCeti.abs_integralTopForm_le_riemannianVolumeForm`, and
  {forward}`TauCeti.integralTopForm_eq_riemannianVolumeForm_iff`: integrated comass bounds and
  equality characterization against $`\operatorname{vol}` on compact manifolds.
* {forward}`TauCeti.integralTopForm_smul_riemannianVolumeForm_nonneg`: $`0 \le f` gives
  $`0 \le \int_M f \operatorname{vol}`.
* {forward}`TauCeti.integralTopForm_mul_smul_riemannianVolumeForm`:
  $`\int_M c f \operatorname{vol} = c \int_M f \operatorname{vol}`.
* {forward}`TauCeti.integralTopForm_sub_smul_riemannianVolumeForm`:
  $`\int_M (f - g) \operatorname{vol} = \int_M f \operatorname{vol} - \int_M g \operatorname{vol}`
  when $`f \operatorname{vol}` and $`g \operatorname{vol}` are integrable.
* {forward}`TauCeti.isSmoothForm_zero_riemannianVolumeForm`,
  {forward}`TauCeti.isSmoothForm_smul_riemannianVolumeForm`: for a continuous metric,
  $`\operatorname{vol}` is a continuous top form, and so is $`f \operatorname{vol}` when $`f` is
  continuous.
* {forward}`TauCeti.integralTopForm_add_smul_riemannianVolumeForm`: on a compact manifold,
  $`\int_M (f + g) \operatorname{vol} = \int_M f \operatorname{vol} + \int_M g \operatorname{vol}`
  for continuous $`f` and $`g`.
* {forward}`TauCeti.integralTopForm_smul_riemannianVolumeForm_mono`: on a compact manifold,
  $`f \le g` gives $`\int_M f \operatorname{vol} \le \int_M g \operatorname{vol}` for continuous
  $`f` and $`g`.
* {forward}`TauCeti.abs_integralTopForm_inner_smul_riemannianVolumeForm_le`: on a compact manifold,
  the $`L^2` pairing of continuous forms satisfies
  $`|\int_M \langle\alpha, \beta\rangle \operatorname{vol}| \le K \int_M |\beta| \operatorname{vol}`
  when $`|\alpha| \le K` pointwise.
* {forward}`TauCeti.abs_integralTopForm_le_integralTopForm_smul_riemannianVolumeForm`: on a compact
  manifold, a top form $`\eta` with comass $`\|\eta\| \le \rho` pointwise, for a continuous function
  $`\rho`, satisfies $`|\int_M \eta| \le \int_M \rho \operatorname{vol}`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013),
  Proposition 16.6 and Proposition 15.29.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {m : ℕ} (o : Manifold.Orientation I M (Fin m))

/-- Because {lean}`riemannianVolumeForm o` vanishes nowhere, its integrability forces compactness of
the manifold. -/
theorem compactSpace_of_integrableTopForm_riemannianVolumeForm
    (h : IntegrableTopForm (riemannianVolumeForm o)) : CompactSpace M :=
  ⟨by simpa using h.isCompact⟩

/-- On a noncompact manifold, {lean}`riemannianVolumeForm o` is not compactly supported, so its
{name}`integralTopForm` evaluates to $`0`. -/
theorem integralTopForm_riemannianVolumeForm_eq_zero_of_not_compactSpace
    (h : ¬ CompactSpace M) :
    integralTopForm o (riemannianVolumeForm o) = 0 :=
  integralTopForm_eq_zero_of_not_integrable o _ fun hi ↦
    h (compactSpace_of_integrableTopForm_riemannianVolumeForm o hi)

/-- In every dimension $`m : \mathbb{N}` (including $`m = 0`), the integral of the Riemannian volume
form is nonnegative. -/
theorem integralTopForm_riemannianVolumeForm_nonneg :
    0 ≤ integralTopForm o (riemannianVolumeForm o) := by
  classical
  by_cases hi : IntegrableTopForm (riemannianVolumeForm o)
  · have : CompactSpace M := compactSpace_of_integrableTopForm_riemannianVolumeForm o hi
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    let σ : Fin (Module.finrank ℝ E) ≃ Fin m := finCongr (by simpa using o.card_eq.symm)
    let b := (Module.finBasis ℝ E).reindex σ
    obtain ⟨l, rfl, hl⟩ := o.exists_lift_modelOrientation_eq b.orientation
    obtain ⟨_, α, s, _, _, _, _, hform⟩ := exists_chart_partition_integralTopForm l b
    rw [hform _ hi, hl, _root_.Orientation.signBasis_orientation, Units.val_one, Int.cast_one,
      one_mul]
    refine Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ ?_
    by_cases hy : y ∈ (extChartAt I (α i)).target
    · have h := signBasis_mul_signedInChartAt_smul_riemannianVolumeForm l σ (fun _ ↦ (1 : ℝ))
        (α i) ((extChartAt I (α i)).map_target hy)
      simp only [hl, b, _root_.Orientation.signBasis_orientation, Units.val_one, Int.cast_one,
        one_mul, one_smul, (extChartAt I (α i)).right_inv hy, mul_one] at h
      rw [h]
      exact chartVolumeDensity_nonneg _ _
    · rw [RoughForm.signedInChartAt_apply, dite_eq_right hy, Pi.zero_apply]
  · rw [integralTopForm_eq_zero_of_not_integrable _ _ hi]

private theorem zeroDim_summand_le (o : Manifold.Orientation I M (Fin 0))
    (b : Module.Basis (Fin 0) ℝ E) {η : RoughForm I M ℝ 0} (x : M)
    (hcomass : ∀ v : Fin 0 → TangentSpace I x, Orthonormal ℝ v → |η x v| ≤ 1) :
    (Orientation.signBasis (o.orientationAt x) b : ℝ) * η x ![] ≤
      (Orientation.signBasis (o.orientationAt x) b : ℝ) * riemannianVolumeForm o x ![] := by
  have hbdd : |η x ![]| ≤ 1 := hcomass ![] (orthonormal_iff_ite.2 fun i ↦ i.elim0)
  rw [riemannianVolumeForm_zeroDim_apply_eq_signBasis o b x ![]]
  rcases Int.units_eq_one_or (Orientation.signBasis (o.orientationAt x) b) with hs | hs
  · rw [hs, Units.val_one, Int.cast_one, one_mul, one_mul]
    exact (le_abs_self _).trans hbdd
  · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul,
      neg_neg]
    exact (neg_le_abs _).trans hbdd

/-- The dimension-zero case of
{forward}`TauCeti.abs_integralTopForm_le_integralTopForm_smul_riemannianVolumeForm`: there {lean}`M`
is finite, both integrals are sums over its points with the signs $`\pm1` of {lean}`o`, and
$`\operatorname{vol}` is that sign at each point. -/
private theorem abs_integralTopForm_le_integralTopForm_smul_riemannianVolumeForm_zeroDim
    [CompactSpace M] (o : Manifold.Orientation I M (Fin 0)) {η : RoughForm I M ℝ 0} {ρ : M → ℝ}
    (hηρ : ∀ x, ‖η x‖ ≤ ρ x) :
    |integralTopForm o η| ≤ integralTopForm o (fun x ↦ ρ x • riemannianVolumeForm o x) := by
  have hcard : Module.finrank ℝ E = 0 := by simpa using o.card_eq.symm
  have : Subsingleton E := Module.finrank_zero_iff.mp hcard
  have : DiscreteTopology M := I.discreteTopology M
  have : Finite M := finite_of_compact_of_discrete
  let : Fintype M := Fintype.ofFinite M
  let b := Module.finBasisOfFinrankEq ℝ E hcard
  rw [integralTopForm_finite_zeroDim o b, integralTopForm_finite_zeroDim o b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hη : |η x ![]| ≤ ρ x := ((η x).le_opNorm ![]).trans (by simpa using hηρ x)
  rcases Int.units_eq_one_or (Orientation.signBasis (o.orientationAt x) b) with h | h <;>
    simpa [h, riemannianVolumeForm_zeroDim_apply_eq_signBasis o b x] using hη

section ContinuousMetric

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For a continuous Riemannian metric, {lean}`riemannianVolumeForm o` is integrable if and only if
the manifold is compact. -/
theorem integrableTopForm_riemannianVolumeForm_iff_compactSpace :
    IntegrableTopForm (riemannianVolumeForm o) ↔ CompactSpace M := by
  refine ⟨compactSpace_of_integrableTopForm_riemannianVolumeForm o, fun h ↦ ?_⟩
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  exact (isSmoothForm_riemannianVolumeForm (n := 0) o).integrableTopForm
    (by simp [h.isCompact_univ])
    (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm))

/-- On a nonempty compact oriented Riemannian manifold of any dimension $`m : \mathbb{N}`, the
integral of the Riemannian volume form is strictly positive. -/
theorem integralTopForm_riemannianVolumeForm_pos [CompactSpace M] [Nonempty M] :
    0 < integralTopForm o (riemannianVolumeForm o) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [integralTopForm_riemannianVolumeForm o]
  exact riemannianTotalVolume_pos

/-- For a continuous Riemannian metric, the integral of the Riemannian volume form does not depend
on the choice of orientation (even across disconnected components or noncompact manifolds). -/
theorem integralTopForm_riemannianVolumeForm_congr
    (o₁ o₂ : Manifold.Orientation I M (Fin m)) :
    integralTopForm o₁ (riemannianVolumeForm o₁) =
      integralTopForm o₂ (riemannianVolumeForm o₂) := by
  by_cases hc : CompactSpace M
  · let : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    rw [integralTopForm_riemannianVolumeForm o₁, integralTopForm_riemannianVolumeForm o₂]
  · rw [integralTopForm_riemannianVolumeForm_eq_zero_of_not_compactSpace o₁ hc,
      integralTopForm_riemannianVolumeForm_eq_zero_of_not_compactSpace o₂ hc]

/-- *Integrated comass inequality* on a compact oriented Riemannian manifold: in every dimension
$`m : \mathbb{N}`, if a rough top form {lean}`η` has absolute value at most $`1` on orthonormal
frames everywhere, then $`\int_M \eta \le \int_M \operatorname{dvol}_g`. When {lean}`η` is not
integrable, the left-hand side evaluates to $`0` by {name}`integralTopForm`'s compact-support
fallback and the bound holds by nonnegativity of $`\int_M \operatorname{dvol}_g`. -/
theorem integralTopForm_le_riemannianVolumeForm [CompactSpace M] {η : RoughForm I M ℝ m}
    (hcomass : ∀ x (v : Fin m → TangentSpace I x), Orthonormal ℝ v → |η x v| ≤ 1) :
    integralTopForm o η ≤ integralTopForm o (riemannianVolumeForm o) := by
  by_cases hηi : IntegrableTopForm η
  · rcases m with - | m
    · have hcard : Module.finrank ℝ E = 0 := by simpa using o.card_eq.symm
      have : Subsingleton E := Module.finrank_zero_iff.mp hcard
      have : DiscreteTopology M := I.discreteTopology M
      have : Finite M := finite_of_compact_of_discrete
      let : Fintype M := Fintype.ofFinite M
      let b := Module.finBasisOfFinrankEq ℝ E hcard
      rw [integralTopForm_finite_zeroDim o b, integralTopForm_finite_zeroDim o b]
      exact Finset.sum_le_sum fun x _ ↦ zeroDim_summand_le o b x (hcomass x)
    · have hvi : IntegrableTopForm (riemannianVolumeForm o) :=
        (integrableTopForm_riemannianVolumeForm_iff_compactSpace o).2 inferInstance
      have hnonneg : 0 ≤ integralTopForm o (riemannianVolumeForm o - η) :=
        integralTopForm_nonneg o fun x c hc ↦ by
          rw [Pi.sub_apply, _root_.sub_apply, sub_nonneg]
          exact apply_le_riemannianVolumeForm o x (η x) (hcomass x) c hc
      rwa [integralTopForm_sub_of_integrable o hvi hηi, sub_nonneg] at hnonneg
  · rw [integralTopForm_eq_zero_of_not_integrable o _ hηi]
    exact integralTopForm_riemannianVolumeForm_nonneg o

/-- Absolute integrated comass inequality on a compact oriented Riemannian manifold: in every
dimension $`m : \mathbb{N}`, if $`|\eta(v)| \le 1` on orthonormal frames everywhere, then
$`|\int_M \eta| \le \int_M \operatorname{dvol}_g`. -/
theorem abs_integralTopForm_le_riemannianVolumeForm [CompactSpace M] {η : RoughForm I M ℝ m}
    (hcomass : ∀ x (v : Fin m → TangentSpace I x), Orthonormal ℝ v → |η x v| ≤ 1) :
    |integralTopForm o η| ≤ integralTopForm o (riemannianVolumeForm o) := by
  refine abs_le.2 ⟨?_, integralTopForm_le_riemannianVolumeForm o hcomass⟩
  have hneg := integralTopForm_le_riemannianVolumeForm o (η := -η)
    fun x v hv ↦ by simpa [abs_neg] using hcomass x v hv
  rw [← neg_one_smul ℝ η, integralTopForm_smul, neg_one_mul] at hneg
  linarith

/-- *Equality case of the integrated comass inequality* on a compact oriented Riemannian manifold:
for a continuous top form {lean}`η` ({lean}`IsSmoothForm I 0 η`) bounded by $`1` in absolute value
on orthonormal frames everywhere, $`\int_M \eta = \int_M \operatorname{dvol}_g` holds if and only if
$`\eta = \operatorname{dvol}_g`. -/
theorem integralTopForm_eq_riemannianVolumeForm_iff [CompactSpace M] {η : RoughForm I M ℝ m}
    (hη : IsSmoothForm I 0 η)
    (hcomass : ∀ x (v : Fin m → TangentSpace I x), Orthonormal ℝ v → |η x v| ≤ 1) :
    integralTopForm o η = integralTopForm o (riemannianVolumeForm o) ↔
      η = riemannianVolumeForm o := by
  refine ⟨fun hint ↦ ?_, fun h ↦ by rw [h]⟩
  rcases m with - | m
  · have hcard : Module.finrank ℝ E = 0 := by simpa using o.card_eq.symm
    have : Subsingleton E := Module.finrank_zero_iff.mp hcard
    have : DiscreteTopology M := I.discreteTopology M
    have : Finite M := finite_of_compact_of_discrete
    let : Fintype M := Fintype.ofFinite M
    let b := Module.finBasisOfFinrankEq ℝ E hcard
    rw [integralTopForm_finite_zeroDim o b, integralTopForm_finite_zeroDim o b] at hint
    ext x v
    have hterm := (Finset.sum_eq_sum_iff_of_le fun y _ ↦
      zeroDim_summand_le o b y (hcomass y)).1 hint x (Finset.mem_univ x)
    have hsign_ne : ((Orientation.signBasis (o.orientationAt x) b : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (Orientation.signBasis (o.orientationAt x) b).ne_zero
    rw [Subsingleton.elim v ![]]
    exact mul_left_cancel₀ hsign_ne hterm
  · have : IsContMDiffRiemannianBundle I 0 E (fun y : M ↦ TangentSpace I y) :=
      Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    let b₀ := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
    have hsm1 : IsSmoothForm I 0 (riemannianVolumeForm o) :=
      isSmoothForm_riemannianVolumeForm (n := 0) o
    have hvi : IntegrableTopForm (riemannianVolumeForm o) :=
      (integrableTopForm_riemannianVolumeForm_iff_compactSpace o).2 inferInstance
    have hηi : IntegrableTopForm η :=
      hη.integrableTopForm (isClosed_tsupport _).isCompact b₀
    have hdiff_zero : integralTopForm o (riemannianVolumeForm o - η) = 0 := by
      rw [integralTopForm_sub_of_integrable o hvi hηi, hint, sub_self]
    ext x v
    obtain ⟨b, hb, hb_orth⟩ := o.exists_basis_orientationAt_eq_and_orthonormal x
    suffices hval : η x b = 1 from
      DFunLike.congr_fun
        (eq_riemannianVolumeForm_of_apply_of_orthonormal o x (η x) b hb hb_orth hval) v
    by_contra hne
    have hlt : η x b < 1 := lt_of_le_of_ne ((le_abs_self _).trans (hcomass x b hb_orth)) hne
    have hpos_val : 0 < (riemannianVolumeForm o - η) x b := by
      rw [Pi.sub_apply, _root_.sub_apply,
        riemannianVolumeForm_apply_of_orthonormal o x b hb hb_orth]
      exact sub_pos.2 hlt
    have hsm : IsSmoothForm I 0 (riemannianVolumeForm o - η) := by
      rw [sub_eq_add_neg]
      exact hsm1.add hη.neg
    have hpos_int : 0 < integralTopForm o (riemannianVolumeForm o - η) :=
      integralTopForm_pos o hsm (isClosed_tsupport _).isCompact
        (fun y c hc ↦ by
          rw [Pi.sub_apply, _root_.sub_apply, sub_nonneg]
          exact apply_le_riemannianVolumeForm o y (η y) (hcomass y) c hc)
        ⟨x, b, hb, hpos_val⟩
    linarith

end ContinuousMetric

/-- The integral $`\int_M f \operatorname{vol}` of a nonnegative function against the Riemannian
volume form is nonnegative, on an oriented Riemannian manifold of positive dimension. -/
theorem integralTopForm_smul_riemannianVolumeForm_nonneg [NeZero m] {f : M → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) :=
  integralTopForm_smul_nonneg o (fun x c hc ↦ (riemannianVolumeForm_apply_pos o x c hc).le) hf

/-- Constant factors come out of the integral against the Riemannian volume form:
$`\int_M c f \operatorname{vol} = c \int_M f \operatorname{vol}`. -/
theorem integralTopForm_mul_smul_riemannianVolumeForm (c : ℝ) (f : M → ℝ) :
    integralTopForm o (fun x ↦ (c * f x) • riemannianVolumeForm o x) =
      c * integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) :=
  integralTopForm_mul_smul o c f _

/-- The integral against the Riemannian volume form respects subtraction of integrable integrands:
$`\int_M (f - g) \operatorname{vol} = \int_M f \operatorname{vol} - \int_M g \operatorname{vol}`
when $`f \operatorname{vol}` and $`g \operatorname{vol}` are integrable. -/
theorem integralTopForm_sub_smul_riemannianVolumeForm {f g : M → ℝ}
    (hf : IntegrableTopForm fun x ↦ f x • riemannianVolumeForm o x)
    (hg : IntegrableTopForm fun x ↦ g x • riemannianVolumeForm o x) :
    integralTopForm o (fun x ↦ (f x - g x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) -
        integralTopForm o (fun x ↦ g x • riemannianVolumeForm o x) := by
  rw [← integralTopForm_sub_of_integrable o hf hg]
  congr 1
  funext x
  exact sub_smul (f x) (g x) (riemannianVolumeForm o x)

section Continuous

variable [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- For a continuous metric, the Riemannian volume form is a continuous top form. -/
theorem isSmoothForm_zero_riemannianVolumeForm : IsSmoothForm I 0 (riemannianVolumeForm o) := by
  -- `isSmoothForm_riemannianVolumeForm` asks for a `C^(n + 1)` manifold; at `n = 0` instance
  -- search does not reduce `0 + 1` to the `1` of the ambient `IsManifold I 1 M`.
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  exact isSmoothForm_riemannianVolumeForm o

/-- For a continuous function {lean}`f`, the top form $`f \operatorname{vol}` is continuous. -/
theorem isSmoothForm_smul_riemannianVolumeForm {f : M → ℝ} (hf : Continuous f) :
    IsSmoothForm I 0 (fun x ↦ f x • riemannianVolumeForm o x) :=
  (isSmoothForm_zero_riemannianVolumeForm o).fun_smul_of_continuous hf

variable [CompactSpace M]

/-- On a compact oriented Riemannian manifold, the integral against the Riemannian volume form is
additive on continuous functions:
$`\int_M (f + g) \operatorname{vol} = \int_M f \operatorname{vol} + \int_M g \operatorname{vol}`. -/
theorem integralTopForm_add_smul_riemannianVolumeForm {f g : M → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    integralTopForm o (fun x ↦ (f x + g x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) +
        integralTopForm o (fun x ↦ g x • riemannianVolumeForm o x) :=
  integralTopForm_add_smul_of_compactSpace o (isSmoothForm_zero_riemannianVolumeForm o) hf hg

/-- *Monotonicity of the integral against the Riemannian volume form*: on a compact oriented
Riemannian manifold of positive dimension, continuous functions with $`f \le g` satisfy
$`\int_M f \operatorname{vol} \le \int_M g \operatorname{vol}`. -/
theorem integralTopForm_smul_riemannianVolumeForm_mono [NeZero m] {f g : M → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x ≤ g x) :
    integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ g x • riemannianVolumeForm o x) :=
  integralTopForm_smul_mono_of_compactSpace o (isSmoothForm_zero_riemannianVolumeForm o)
    (fun x c hc ↦ (riemannianVolumeForm_apply_pos o x c hc).le) hf hg hfg

/-- *The $`L^2` pairing against a bounded form.* On a compact oriented Riemannian manifold, if a
continuous {lean}`k`-form {lean}`α` has pointwise norm
$`|\alpha| = \sqrt{\langle}\alpha, \alpha\rangle \le K`, then its $`L^2` pairing with a continuous
{lean}`k`-form {lean}`β` satisfies
$`|\int_M \langle\alpha, \beta\rangle \operatorname{vol}| \le K \int_M |\beta| \operatorname{vol}`.
This is the fibrewise Cauchy–Schwarz inequality
$`|\langle\alpha, \beta\rangle| \le |\alpha| |\beta|`, integrated against the Riemannian measure. -/
theorem abs_integralTopForm_inner_smul_riemannianVolumeForm_le {k : ℕ}
    {α β : RoughForm I M ℝ k} (hα : IsSmoothForm I 0 α) (hβ : IsSmoothForm I 0 β) {K : ℝ}
    (hαK : ∀ x, √(alternatingFormInner (TangentSpace I x) k (α x) (α x)) ≤ K) :
    |integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α x) (β x) • riemannianVolumeForm o x)| ≤
      K * integralTopForm o (fun x ↦
        √(alternatingFormInner (TangentSpace I x) k (β x) (β x)) • riemannianVolumeForm o x) := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have hαβ := (hα.contMDiff_alternatingFormInner hβ).continuous
  have hg : Continuous fun x ↦ K * √(alternatingFormInner (TangentSpace I x) k (β x) (β x)) :=
    continuous_const.mul (hβ.contMDiff_alternatingFormInner hβ).continuous.sqrt
  -- Fibrewise Cauchy–Schwarz: `|⟨α, β⟩| ≤ |α| |β| ≤ K |β|`.
  have hpt (x : M) : |alternatingFormInner (TangentSpace I x) k (α x) (β x)| ≤
      K * √(alternatingFormInner (TangentSpace I x) k (β x) (β x)) :=
    (α x).abs_alternatingFormInner_le_sqrt_mul_sqrt (β x) |>.trans
      (mul_le_mul_of_nonneg_right (hαK x) (Real.sqrt_nonneg _))
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  rw [← integralTopForm_mul_smul_riemannianVolumeForm,
    integralTopForm_smul_riemannianVolumeForm o hαβ (.of_compactSpace _),
    integralTopForm_smul_riemannianVolumeForm o hg (.of_compactSpace _), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ hpt)

/-- *The integral of a top form bounded by a function.* On a compact oriented Riemannian manifold,
if a top form {lean}`η` has comass $`\|\eta x\| \le \rho x` at every point, for a continuous
function {lean}`ρ`, then $`|\int_M \eta| \le \int_M \rho \operatorname{vol}`. No continuity or
integrability hypothesis on {lean}`η` is needed. -/
theorem abs_integralTopForm_le_integralTopForm_smul_riemannianVolumeForm
    {η : RoughForm I M ℝ m} {ρ : M → ℝ} (hρ : Continuous ρ) (hηρ : ∀ x, ‖η x‖ ≤ ρ x) :
    |integralTopForm o η| ≤ integralTopForm o (fun x ↦ ρ x • riemannianVolumeForm o x) := by
  by_cases hm : m = 0
  · subst hm
    exact abs_integralTopForm_le_integralTopForm_smul_riemannianVolumeForm_zeroDim o hηρ
  have : NeZero m := ⟨hm⟩
  by_cases hiη : IntegrableTopForm η
  swap
  · rw [integralTopForm_eq_zero_of_not_integrable o _ hiη, abs_zero]
    exact integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦
      le_trans (by positivity) (hηρ x)
  set ν : RoughForm I M ℝ m := fun x ↦ ρ x • riemannianVolumeForm o x
  -- Pointwise, `±η ≤ ρ vol` on positive bases: `(ρ + ε)⁻¹ η` has comass less than one.
  have hpt (s : ℝ) (hs : |s| = 1) (x : M) (c : Module.Basis (Fin m) ℝ (TangentSpace I x))
      (hc : c.orientation = o.orientationAt x) : s * η x c ≤ ν x c := by
    have hρ₀ : 0 ≤ ρ x := le_trans (by positivity) (hηρ x)
    have hvol := riemannianVolumeForm_apply_pos o x c hc
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := δ / riemannianVolumeForm o x c
    have hε : 0 < ε := div_pos hδ hvol
    have h := apply_le_riemannianVolumeForm o x ((ρ x + ε)⁻¹ • (s • η x)) (fun v hv ↦ by
      have hv₁ : ∏ i, ‖v i‖ = 1 := Finset.prod_eq_one fun i _ ↦ hv.1 i
      have hηv := ((η x).le_opNorm v).trans_eq (by rw [hv₁, mul_one])
      simp only [smul_apply, smul_eq_mul, abs_mul, abs_inv, hs, one_mul]
      rw [abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity), ← Real.norm_eq_abs]
      linarith [hηρ x]) c hc
    simp only [smul_apply, smul_eq_mul] at h
    rw [inv_mul_le_iff₀ (by positivity)] at h
    have hν : ν x c = ρ x * riemannianVolumeForm o x c := by simp [ν]
    rw [hν]
    calc s * η x c ≤ (ρ x + ε) * riemannianVolumeForm o x c := h
      _ = ρ x * riemannianVolumeForm o x c + δ := by
          rw [add_mul, div_mul_cancel₀ _ hvol.ne']
  have hcν : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) ν) :=
    (isClosed_tsupport _).isCompact
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hiν := (isSmoothForm_smul_riemannianVolumeForm o hρ).integrableTopForm hcν b
  have h₁ := integralTopForm_nonneg o (φ := ν - η) fun x c hc ↦ by
    have := hpt 1 (by simp) x c hc
    simp only [Pi.sub_apply, sub_apply] at this ⊢
    linarith
  have h₂ := integralTopForm_nonneg o (φ := ν - (-1 : ℝ) • η) fun x c hc ↦ by
    have := hpt (-1) (by simp) x c hc
    simp only [Pi.sub_apply, Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul] at this ⊢
    linarith
  rw [integralTopForm_sub_of_integrable o hiν hiη] at h₁
  rw [integralTopForm_sub_of_integrable o hiν (hiη.smul (-1)), integralTopForm_smul] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Continuous

end TauCeti
