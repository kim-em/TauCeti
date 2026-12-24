/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.Coordinates
public import TauCeti.Analysis.Calculus.WittenLaplacian.Gap
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Euclidean
import TauCeti.Analysis.InnerProductSpace.Euclidean.Basis
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# The harmonic-oscillator model of the Witten Laplacian of a Euclidean space

Let $`V` be a finite-dimensional real inner product space of dimension $`n`, regarded as a
manifold with its standard Riemannian metric and the constant orientation of an orientation $`o`
of $`V`, and let $`b = (e_i)` be an orthonormal basis of $`V`, indexed by a finite linearly ordered
type $`\iota`. A form $`\alpha` on $`V` has the coordinate form

$`\varphi(y) = \operatorname{alternatingFormCoeffs}_b(k, \alpha(\textstyle\sum_i y_i e_i))`

on $`\mathbb{R}^{\iota}`, and a function $`f` on $`V` the coordinate function $`f(\sum_i y_i e_i)`.
This file reads the Witten Laplacian $`\Delta_t` of $`V` ({name}`TauCeti.wittenLaplacian`) and the
$`L^2` pairing of forms on $`V` in these coordinates:

* in every degree, the coordinate form of $`\Delta_t \alpha` is the coordinate Witten Laplacian
  {name}`TauCeti.euclideanWittenLaplacian` of the coordinate form of $`\alpha`
  ({forward}`OrthonormalBasis.euclideanWittenLaplacian_alternatingFormCoeffs_model`);
* the $`L^2` pairing $`\int_V \langle\beta, \alpha\rangle \operatorname{vol}` of a form $`\beta`
  with a compactly supported form $`\alpha` is the integral over $`\mathbb{R}^{\iota}` of the
  standard pairing of their coordinate forms
  ({forward}`OrthonormalBasis.integralTopForm_alternatingFormInner_model_eq_integral`), since the
  linear coordinates of an orthonormal basis carry the volume of $`V` to Lebesgue measure;
* hence the quadratic form $`\int_V \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol}` is
  that of the coordinate Witten Laplacian
  ({forward}`OrthonormalBasis.integralTopForm_inner_wittenLaplacian_model_eq_integral`).

Through these identities the harmonic-oscillator estimates of
{module}`TauCeti.Analysis.Calculus.WittenLaplacian.Gap` hold for the Witten Laplacian of $`V`. Let
$`f` be, near every point where a compactly supported form $`\alpha` does not vanish, the quadratic
model $`f_0 + \sum_i a_i \langle e_i, x - p\rangle^2 / 2` centred at $`p`, with every
$`|a_i| \ge c`, whose Morse index at $`p` is the number of negative $`a_i`. For $`t \ge 0`:

* if the degree of $`\alpha` is not the Morse index, then
  $`2 t c \int_V |\alpha|^2 \operatorname{vol} \le \int_V \langle \Delta_t \alpha, \alpha\rangle \operatorname{vol}`
  ({forward}`OrthonormalBasis.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model`);
* in every degree, the same bound holds when $`\alpha` is orthogonal to the Gaussian ground state of
  the model in the degree of the Morse index (the variant {name}`OrthonormalBasis` of the previous
  theorem).

This is the local model of Witten's proof of the Morse inequalities near a critical point at which
the metric is Euclidean. There the quadratic form of the Witten Laplacian of a Riemannian manifold
is split along a partition of unity by the IMS formula
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Localization")}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`),
and a piece supported in an isometric chart has the quadratic form of its pullback
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Isometry")}`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback`);
on $`V` the bounds above estimate it.

## Main results

* {forward}`OrthonormalBasis.euclideanWittenLaplacian_alternatingFormCoeffs_model`: the Witten
  Laplacian of $`V` in coordinates, in every degree.
* {forward}`OrthonormalBasis.integralTopForm_alternatingFormInner_model_eq_integral`,
  {forward}`OrthonormalBasis.integralTopForm_inner_wittenLaplacian_model_eq_integral`: the $`L^2`
  pairing and the quadratic form of the Witten Laplacian in coordinates.
* {forward}`OrthonormalBasis.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model`
  and its variant {name}`OrthonormalBasis`: the harmonic-oscillator gap.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, _Schrödinger Operators_, Springer, 1987,
  Chapter 11.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] {k l : ℕ}

namespace OrthonormalBasis

open TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℝ V)
  (o : _root_.Orientation ℝ V (Fin n))

/-- *The Witten Laplacian of a Euclidean space in coordinates*, in every degree: the coordinate
Witten Laplacian {name}`TauCeti.euclideanWittenLaplacian` of the coordinate form of {lean}`α`, for
the coordinate function of {lean}`f`, is the coordinate form of the Witten Laplacian
$`\Delta_t \alpha` of {lean}`V`, for the constant orientation {lean}`o` and the standard Riemannian
metric. -/
theorem euclideanWittenLaplacian_alternatingFormCoeffs_model
    (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + l = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ k)
    (y : ι → ℝ) :
    euclideanWittenLaplacian (fun z ↦ f (b.toBasis.equivFunL.symm z)) t
        (fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z))) y =
      b.alternatingFormCoeffs k ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val
          (b.toBasis.equivFunL.symm y)) := by
  have hV : finrank ℝ V = n := Fact.out
  -- Split into dimension `0`, degree `0`, the top degree and the intermediate degrees.
  rcases k with _ | k <;> rcases l with _ | l
  · -- In dimension `0` there are no coordinates, and both Witten Laplacians vanish.
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by
      rw [← finrank_eq_card_basis b.toBasis]; omega)
    simp only [euclideanWittenLaplacian_def, euclideanWittenExtDeriv_apply,
      euclideanWittenCodifferential_apply, Finset.univ_eq_empty, Finset.sum_empty, Pi.add_apply,
      add_zero, wittenLaplacian_zero_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (map_zero _).symm
  · rw [wittenLaplacian_model_zero_add_one_apply o f t hkl α]
    exact b.euclideanWittenLaplacian_alternatingFormCoeffs_of_degree_zero o (by omega) f t α.val y
  · rw [wittenLaplacian_model_add_one_zero_apply o f t hkl α]
    exact b.euclideanWittenLaplacian_alternatingFormCoeffs_of_eq_finrank o (by omega) f t α.val y
  · rw [wittenLaplacian_model_add_one_add_one_apply o f t hkl α]
    exact b.euclideanWittenLaplacian_alternatingFormCoeffs o (by omega) (by omega) f t α.val y

/-- *The $`L^2` pairing of forms on a Euclidean space in coordinates.* For a smooth form {lean}`β`
and a compactly supported smooth form {lean}`α` on {lean}`V`, the integral
$`\int_V \langle\beta, \alpha\rangle \operatorname{vol}`, for the constant orientation {lean}`o` and
the standard Riemannian metric, is the integral over $`\mathbb{R}^{\iota}` of the standard pairing
of the coordinate forms of {lean}`β` and {lean}`α`. -/
theorem integralTopForm_alternatingFormInner_model_eq_integral
    {α β : SmoothForm 𝓘(ℝ, V) V ℝ k} (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k) :
    integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (β.val x) (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) =
      ∫ y, ∑ s, b.alternatingFormCoeffs k (β.val (b.toBasis.equivFunL.symm y)) s *
        b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s := by
  borelize V
  set g : V → ℝ := fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (β.val x) (α.val x)
  -- The integrand is continuous and vanishes wherever `α` does.
  have hg : Continuous g :=
    (β.isSmoothForm.contMDiff_alternatingFormInner α.isSmoothForm).continuous
  have hgc : HasCompactSupport g := by
    refine ((mem_compactlySupportedForms 𝓘(ℝ, V)).1 hα).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx h ↦ hx ?_)
    simp only [g, h]
    exact LinearMap.map_zero _
  have : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V)) (n := ∞)
  -- Integrate against the Riemannian volume, which is Lebesgue measure, and change variables
  -- along the linear coordinates, which preserve it.
  rw [integralTopForm_smul_riemannianVolumeForm _ hg hgc, riemannianVolume_eq_volume,
    ← b.measurePreserving_toBasis_equivFunL_symm.integral_comp
      b.toBasis.equivFunL.symm.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [g, alternatingFormInner_tangentSpace_model]
  exact (b.sum_alternatingFormCoeffs_mul _ _).symm

/-- *The quadratic form of the Witten Laplacian of a Euclidean space in coordinates.* For a
compactly supported smooth form {lean}`α` on {lean}`V`, the integral
$`\int_V \langle\Delta_t \alpha, \alpha\rangle \operatorname{vol}`, for the constant orientation
{lean}`o` and the standard Riemannian metric, is the integral over $`\mathbb{R}^{\iota}` of the
standard pairing of the coordinate Witten Laplacian of the coordinate form $`\varphi` of {lean}`α`
with $`\varphi`. -/
theorem integralTopForm_inner_wittenLaplacian_model_eq_integral
    (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + l = n)
    {α : SmoothForm 𝓘(ℝ, V) V ℝ k} (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k) :
    integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
          ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x)
          (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) =
      ∫ y, ∑ s, euclideanWittenLaplacian (fun z ↦ f (b.toBasis.equivFunL.symm z)) t
          (fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z))) y s *
        b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s := by
  simp only [b.integralTopForm_alternatingFormInner_model_eq_integral o hα,
    b.euclideanWittenLaplacian_alternatingFormCoeffs_model o f t hkl α]

/-! ### The harmonic-oscillator gap -/

/-- The coordinate form of a smooth form on {lean}`V` is smooth. -/
private theorem contDiff_alternatingFormCoeffs_comp (α : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    ContDiff ℝ 2 fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z)) :=
  (LinearMap.toContinuousLinearMap (b.alternatingFormCoeffs k)).contDiff.comp
    (((isSmoothForm_modelSpace_iff.1 α.isSmoothForm).of_le (by simp)).comp
      b.toBasis.equivFunL.symm.contDiff)

/-- The coordinate form of a compactly supported form on {lean}`V` is compactly supported. -/
private theorem hasCompactSupport_alternatingFormCoeffs_comp {α : SmoothForm 𝓘(ℝ, V) V ℝ k}
    (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k) :
    HasCompactSupport fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z)) :=
  (HasCompactSupport.comp_left (g := b.alternatingFormCoeffs k)
    ((mem_compactlySupportedForms 𝓘(ℝ, V)).1 hα) (map_zero _)).comp_homeomorph
      b.toBasis.equivFunL.symm.toHomeomorph

/-- If {lean}`f` is the quadratic model $`f_0 + \sum_i a_i \langle e_i, x - p\rangle^2 / 2` near
every point where {lean}`α` does not vanish, then its coordinate function is the translated diagonal
model near every point where the coordinate form of {lean}`α` does not vanish. -/
private theorem eventuallyEq_diagonalQuadratic_comp {f : V → ℝ} {α : SmoothForm 𝓘(ℝ, V) V ℝ k}
    {a : ι → ℝ} {p : V} {f₀ : ℝ}
    (hf : ∀ x, α.val x ≠ 0 →
      f =ᶠ[𝓝 x] fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)))
    (y : ι → ℝ) (hy : b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) ≠ 0) :
    (fun z ↦ f (b.toBasis.equivFunL.symm z)) =ᶠ[𝓝 y]
      fun z ↦ f₀ + diagonalQuadratic a (z - b.toBasis.equivFunL p) := by
  have hα : α.val (b.toBasis.equivFunL.symm y) ≠ 0 := fun h ↦ hy (by rw [h]; exact map_zero _)
  filter_upwards [(hf _ hα).comp_tendsto (b.toBasis.equivFunL.symm.continuous.tendsto y)]
    with z hz
  simp only [Function.comp_apply] at hz
  rw [hz, map_sub, ContinuousLinearEquiv.apply_symm_apply]

/-- *The harmonic-oscillator gap of the Witten Laplacian of a Euclidean space.* Let {lean}`α` be a
compactly supported smooth {lean}`k`-form on {lean}`V` such that, near every point where {lean}`α`
does not vanish, {lean}`f` is the quadratic model
$`f_0 + \sum_i a_i \langle e_i, x - p\rangle^2 / 2` in the orthonormal basis $`(e_i)`, with
$`c \le |a_i|` for every $`i`. If {lean}`k` is not the Morse index $`\#\{i \mid a_i < 0\}` of the
model and $`t \ge 0`, then
$`2 t c \int_V |\alpha|^2 \operatorname{vol} \le \int_V \langle \Delta_t \alpha, \alpha\rangle \operatorname{vol}`,
for the Witten Laplacian $`\Delta_t` of {lean}`V` with the constant orientation {lean}`o` and the
standard Riemannian metric. -/
theorem two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model
    {f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} {a : ι → ℝ} {p : V}
    {f₀ t c : ℝ} (ht : 0 ≤ t) (hc : ∀ i, c ≤ |a i|) (hkl : k + l = n)
    (hk : (Finset.univ.filter fun i ↦ a i < 0).card ≠ k) {α : SmoothForm 𝓘(ℝ, V) V ℝ k}
    (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k)
    (hf : ∀ x, α.val x ≠ 0 →
      (f : V → ℝ) =ᶠ[𝓝 x] fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p))) :
    2 * t * c * integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (α.val x) (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) ≤
      integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
          ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x)
          (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) := by
  rw [b.integralTopForm_alternatingFormInner_model_eq_integral o hα,
    b.integralTopForm_inner_wittenLaplacian_model_eq_integral o f t hkl hα]
  -- The coordinate form has degree `k`, so its component at the multi-index of the Morse index
  -- vanishes, and the harmonic-oscillator gap in coordinates applies to all of it.
  refine le_of_eq_of_le ?_
    (two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_eventuallyEq ht hc
      (b.contDiff_alternatingFormCoeffs_comp α) (b.hasCompactSupport_alternatingFormCoeffs_comp hα)
      (b.eventuallyEq_diagonalQuadratic_comp hf))
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  exact ((Finset.sum_erase Finset.univ
    (f := fun s ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s ^ 2)
    ((pow_eq_zero_iff two_ne_zero).2 (b.alternatingFormCoeffs_apply_of_card_ne _ hk))).trans
      (Finset.sum_congr rfl fun s _ ↦ sq _)).symm

/-- *The harmonic-oscillator gap above the ground state, for the Witten Laplacian of a Euclidean
space.* Let {lean}`α` be a compactly supported smooth form on {lean}`V` such that, near every point
where {lean}`α` does not vanish, {lean}`f` is the quadratic model
$`f_0 + \sum_i a_i \langle e_i, x - p\rangle^2 / 2` in the orthonormal basis $`(e_i)`, with
$`c \le |a_i|` for every $`i`. If $`t \ge 0` and the coordinate form of {lean}`α` is orthogonal to
the Gaussian ground state $`\Psi_{0,s_0}` of the model
({name}`TauCeti.diagonalQuadraticWittenEigenform`), centred at {lean}`p`, in the degree
{forward_lean}`s₀ = {i | aᵢ < 0}` of its Morse index, then
$`2 t c \int_V |\alpha|^2 \operatorname{vol} \le \int_V \langle \Delta_t \alpha, \alpha\rangle \operatorname{vol}`,
for the Witten Laplacian $`\Delta_t` of {lean}`V` with the constant orientation {lean}`o` and the
standard Riemannian metric. -/
theorem two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model_of_orthogonal
    [MeasurableSpace V] [BorelSpace V] {f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} {a : ι → ℝ} {p : V}
    {f₀ t c : ℝ} (ht : 0 ≤ t) (hc : ∀ i, c ≤ |a i|) (hkl : k + l = n)
    {α : SmoothForm 𝓘(ℝ, V) V ℝ k} (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k)
    (hf : ∀ x, α.val x ≠ 0 →
      (f : V → ℝ) =ᶠ[𝓝 x] fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)))
    (horth : ∫ x, ∑ s, diagonalQuadraticWittenEigenform a t 0
      (Finset.univ.filter fun i ↦ a i < 0) (b.toBasis.equivFunL (x - p)) s *
        b.alternatingFormCoeffs k (α.val x) s = 0) :
    2 * t * c * integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (α.val x) (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) ≤
      integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
          ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x)
          (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) := by
  rw [b.integralTopForm_alternatingFormInner_model_eq_integral o hα,
    b.integralTopForm_inner_wittenLaplacian_model_eq_integral o f t hkl hα]
  -- Read the orthogonality in the linear coordinates, which preserve the volume.
  have horth' : ∫ y, ∑ s, diagonalQuadraticWittenEigenform a t 0
      (Finset.univ.filter fun i ↦ a i < 0) (y - b.toBasis.equivFunL p) s *
        b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s = 0 := by
    refine Eq.trans ?_ horth
    rw [← b.measurePreserving_toBasis_equivFunL_symm.integral_comp
      b.toBasis.equivFunL.symm.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  refine le_of_eq_of_le ?_
    (two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal
      ht hc (b.contDiff_alternatingFormCoeffs_comp α)
      (b.hasCompactSupport_alternatingFormCoeffs_comp hα)
      (b.eventuallyEq_diagonalQuadratic_comp hf) horth')
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ Finset.sum_congr rfl fun s _ ↦
    (sq _).symm))

end OrthonormalBasis
