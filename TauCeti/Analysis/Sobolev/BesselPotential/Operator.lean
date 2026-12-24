/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Power
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import scripts.DocRoles

set_option doc.verso true

/-!
# The directional derivative on Bessel-potential spaces, and real-valued elements

A continuous linear operator $`A` on tempered distributions that maps $`H^{s,p}(E, F)` into
$`H^{r,p}(E, G)` is automatically bounded between these Banach spaces, by the closed graph theorem;
{name}`BesselPotentialSpace.mapCLM` bundles such restrictions. This file applies the construction to
the directional derivative $`\partial_v : H^{s+1,p}(E, F) \to H^{s,p}(E, F)` for $`1 < p < \infty`
({forward}`BesselPotentialSpace.lineDerivCLM`), and to the Laplacian
$`\Delta : H^{s+2}(E, F) \to H^s(E, F)` ({forward}`BesselPotentialSpace.laplacianCLM`). Combined
with
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.SmoothMultiplier")}`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le`,
{name (full := BesselPotentialSpace.mapCLM)}`mapCLM` likewise yields multiplication by a function
with bounded derivatives as a bounded operator on $`H^{k,p}`; these are the linear building blocks
of differential operators with nondecaying smooth coefficients on the Sobolev scale.

For an order $`s \ge -1`, the norm of $`H^{s+1,p}` is controlled by the $`L^p` norm and the
$`H^{s,p}` norms of the first derivatives along an orthonormal basis
({forward}`BesselPotentialSpace.exists_norm_le_mul_norm_inclusionLp_add_sum_norm_lineDerivCLM`). The
map $`u \mapsto (u, (\partial_{b_i} u)_i)` into $`H^{0,p} \times \prod_i H^{s,p}` is injective with
closed range, because a distribution in $`H^{0,p}` whose derivatives lie in $`H^{s,p}` lies in
$`H^{s+1,p}` ({name}`TemperedDistribution.memSobolev_add_one_of_lineDerivOp`, applied one order at a
time); the open mapping theorem bounds its inverse. In particular elements of $`H^{s+1,p}` converge
as soon as they converge in $`L^p` and their first derivatives converge in $`H^{s,p}`
({forward}`BesselPotentialSpace.tendsto_of_tendsto_inclusionLp_of_tendsto_lineDerivCLM`). For
$`p = 2` the same holds for smooth families: a family that is $`C^n` in $`H^s` together with its
first derivatives is $`C^n` in $`H^{s+1}`
({forward}`BesselPotentialSpace.exists_contDiff_inclusion_eq_of_lineDerivOp_eq`), since
$`u = (1 - \Delta)^{-1} (u - \sum_i \partial_{b_i} \partial_{b_i} u)`. If the $`L^p` function of
$`u \in H^{s+1,p}(E, F)` is almost everywhere a $`C^1` function $`f`, then that of $`\partial_v u`
is almost everywhere the classical derivative
$`x \mapsto \operatorname{fderiv}(\mathbb{R}, f, x)(v)`
({forward}`BesselPotentialSpace.coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv`). Writing
$`\Delta = \sum_i \partial_{b_i} \partial_{b_i}` along an orthonormal basis
({forward}`BesselPotentialSpace.laplacianCLM_eq_sum_lineDerivCLM`), if the $`L^2` function of
$`u \in H^{s+2}(E, F)` is almost everywhere a $`C^2` function $`f`, then that of $`\Delta u` is
almost everywhere the classical Laplacian $`\Delta f`
({forward}`BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian`). For every $`s`,
the $`L^p` function $`J^s \partial_v u` of $`\partial_v u \in H^{s,p}` is the weak derivative along
$`v` of the $`L^p` function $`J^s u` of $`u \in H^{s,p}`
({forward}`BesselPotentialSpace.hasWeakLineDerivOn_toLp_inclusion`).

For $`s \ge 0` an element $`u` of $`H^{s,p}(E)` is an $`L^p` function,
{name}`BesselPotentialSpace.inclusionLp`. The second part of the file describes the operators on
these functions when $`u` is real-valued:

* a real function $`f` lies in $`\operatorname{realSobolevFunctions}(E, s, p)` exactly when $`f`,
  viewed as a complex function, is almost everywhere the $`L^p` function of some $`u \in H^{s,p}(E)`
  ({forward}`TemperedDistribution.mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq`), which
  {forward}`BesselPotentialSpace.ofRealSobolevFunction` chooses;
* if moreover $`f` is $`C^1`, $`1 < p < \infty` and $`u \in H^{s+1,p}(E)`, then the $`L^p` function
  of $`\partial_v u` is almost everywhere the classical derivative
  $`x \mapsto \operatorname{fderiv}(\mathbb{R}, f, x)(v)`
  ({forward}`BesselPotentialSpace.coeFn_inclusionLp_lineDerivCLM_ae_eq`);
* if $`f` is $`C^2` and $`u \in H^{s+2}(E)`, then the $`L^2` function of $`\Delta u` is almost
  everywhere the classical Laplacian $`\Delta f`
  ({forward}`BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq`), the case $`F = \mathbb{C}`
  of {forward}`BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian`;
* if $`w` has the tempered distribution $`g u` for a bounded function $`g` of temperate growth, then
  the $`L^p` function of $`w` is almost everywhere $`g` times that of $`u`
  ({forward}`BesselPotentialSpace.coeFn_inclusionLp_ae_eq_smul_of_toDistr_eq_smulLeftCLM`).

## Main declarations

* {forward}`BesselPotentialSpace.lineDerivCLM`: the directional derivative as a continuous
  $`\mathbb{C}`-linear map from $`H^{s+1,p}(E, F)` to $`H^{s,p}(E, F)` for $`1 < p < \infty`.
* {forward}`BesselPotentialSpace.laplacianCLM`: the Laplacian as a continuous $`\mathbb{C}`-linear
  map from $`H^{s+2}(E, F)` to $`H^s(E, F)`.
* {forward}`BesselPotentialSpace.ofRealSobolevFunction`: the element of $`H^{s,p}(E)` of a real
  function in $`\operatorname{realSobolevFunctions}(E, s, p)`.
* {forward}`BesselPotentialSpace.exists_norm_le_mul_norm_inclusionLp_add_sum_norm_lineDerivCLM` and
  {forward}`BesselPotentialSpace.tendsto_of_tendsto_inclusionLp_of_tendsto_lineDerivCLM`: the norm
  of $`H^{s+1,p}` is controlled by the $`L^p` norm and the first derivatives.
* {forward}`BesselPotentialSpace.exists_contDiff_inclusion_eq_of_lineDerivOp_eq`: a family that is
  $`C^n` in $`H^s` together with its first derivatives is $`C^n` in $`H^{s+1}`.
-/

public section

noncomputable section

open Filter MeasureTheory TemperedDistribution Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace LineDeriv Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace BesselPotentialSpace

section lineDerivCLM

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- *The directional derivative on the Sobolev scale.* For $`1 < p < \infty`, the derivative
$`\partial_v` in the direction {lean}`v`, as a bounded operator
{lean}`H^{s+1,p}(E, F) →L[ℂ] H^{s,p}(E, F)`
({name}`TemperedDistribution.MemSobolev.lineDerivOp_of_one_lt`). -/
def lineDerivCLM (hp : 1 < p) (hp_top : p ≠ ∞) (v : E) :
    H^{s + 1, p}(E, F) →L[ℂ] H^{s, p}(E, F) :=
  mapCLM (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) v) fun u ↦ by
    simpa using u.memSobolev_toDistr.lineDerivOp_of_one_lt hp hp_top (m := v)

/-- {name}`BesselPotentialSpace.lineDerivCLM` applied to {lean}`hp`, {lean}`hp_top` and {lean}`v`
acts on the underlying tempered distributions by $`\partial_v`. -/
@[simp]
theorem toDistr_lineDerivCLM (hp : 1 < p) (hp_top : p ≠ ∞) (v : E) (u : H^{s + 1, p}(E, F)) :
    (lineDerivCLM hp hp_top v u).toDistr = ∂_{v} u.toDistr := by
  simp [lineDerivCLM]

/-- *Classical derivatives of elements of $`H^{s+1,p}`.* For $`1 < p < \infty` and $`s \ge 0`, if
the $`L^p` function of $`u \in H^{s+1,p}(E, F)` is almost everywhere a $`C^1` function {lean}`f`,
then the $`L^p` function of the derivative $`\partial_v u \in H^{s,p}(E, F)` is almost everywhere
its classical derivative $`x \mapsto \operatorname{fderiv}(\mathbb{R}, f, x)(v)`. -/
theorem coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 0 ≤ s)
    {f : E → F} (hf : ContDiff ℝ 1 f) {u : H^{s + 1, p}(E, F)}
    (hu : ⇑(inclusionLp (by linarith) u) =ᵐ[volume] f) (v : E) :
    ⇑(inclusionLp hs (lineDerivCLM hp hp_top v u)) =ᵐ[volume] fun x ↦ fderiv ℝ f x v := by
  -- Both functions are weak derivatives of `f` along `v`, so they agree almost everywhere.
  have hcont : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : TauCeti.HasWeakLineDerivOn volume ⊤ f (fun x ↦ fderiv ℝ f x v) v :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hf.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hcont.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
  have h₂ : TauCeti.HasWeakLineDerivOn volume ⊤ f (inclusionLp hs (lineDerivCLM hp hp_top v u)) v :=
    ((TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq
      (inclusionLp (by linarith) u) (inclusionLp hs (lineDerivCLM hp hp_top v u)) v).2 (by
      rw [toTemperedDistribution_inclusionLp, toTemperedDistribution_inclusionLp,
        toDistr_lineDerivCLM])).congr_ae
      (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hu)
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using h₂.ae_eq h₁

/-- *Derivatives of Bessel potentials.* For $`1 < p < \infty` and $`u \in H^{s+1,p}(E, F)`, the
$`L^p` function $`J^s \partial_v u` of $`\partial_v u \in H^{s,p}(E, F)` is the weak derivative
along {lean}`v` of the $`L^p` function $`J^s u` of $`u \in H^{s,p}(E, F)`. -/
theorem hasWeakLineDerivOn_toLp_inclusion (hp : 1 < p) (hp_top : p ≠ ∞) (v : E)
    (u : H^{s + 1, p}(E, F)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (inclusion (r := s) (by linarith) u).toLp
      (lineDerivCLM hp hp_top v u).toLp v := by
  refine TauCeti.hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq ?_
  rw [← bessel_toDistr_eq_toLp, ← bessel_toDistr_eq_toLp, toDistr_inclusion,
    toDistr_lineDerivCLM, lineDerivOp_besselPotential]

end lineDerivCLM

section laplacianCLM

open scoped Laplacian

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *The Laplacian on the Sobolev scale.* The Laplacian $`\Delta`, as a bounded operator
{lean}`H^{s+2}(E, F) →L[ℂ] H^{s}(E, F)` ({name}`TemperedDistribution.MemSobolev.laplacian`). -/
def laplacianCLM (s : ℝ) : H^{s + 2}(E, F) →L[ℂ] H^{s}(E, F) :=
  mapCLM (LineDeriv.laplacianCLM ℂ E 𝓢'(E, F)) fun u ↦ by
    simpa using u.memSobolev_toDistr.laplacian

/-- {name}`BesselPotentialSpace.laplacianCLM` at {lean}`s` acts on the underlying tempered
distributions by $`\Delta`. -/
@[simp]
theorem toDistr_laplacianCLM (s : ℝ) (u : H^{s + 2}(E, F)) :
    (laplacianCLM s u).toDistr = Δ u.toDistr := by
  simp [laplacianCLM]

/-- *The Laplacian as a sum of second derivatives.* For an orthonormal basis {lean}`b` and
$`u \in H^{s+2}(E, F)`, $`\Delta u = \sum_i \partial_{b_i} \partial_{b_i} u`, where the inner
derivative maps $`H^{s+1+1} = H^{s+2}` to $`H^{s+1}`. -/
theorem laplacianCLM_eq_sum_lineDerivCLM {s : ℝ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : H^{s + 2}(E, F)) :
    laplacianCLM s u = ∑ i, lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
      (lineDerivCLM (s := s + 1) ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
        (u.copy (s + 1 + 1) (by ring))) := by
  refine ext ?_
  rw [toDistr_sum, toDistr_laplacianCLM, TemperedDistribution.laplacian_eq_sum b]
  simp only [toDistr_lineDerivCLM, toDistr_copy u (by ring : s + 2 = s + 1 + 1)]

/-- *The classical Laplacian of elements of $`H^{s+2}`.* For $`s \ge 0`, if the $`L^2` function of
$`u \in H^{s+2}(E, F)` is almost everywhere a $`C^2` function {lean}`f`, then the $`L^2` function of
$`\Delta u \in H^s(E, F)` is almost everywhere the classical Laplacian $`\Delta f`. In particular
$`\Delta f` is square integrable. -/
theorem coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian {s : ℝ} (hs : 0 ≤ s) {f : E → F}
    (hf : ContDiff ℝ 2 f) {u : H^{s + 2}(E, F)}
    (hu : ⇑(inclusionLp (p := 2) (by linarith) u) =ᵐ[volume] f) :
    ⇑(inclusionLp hs (laplacianCLM s u)) =ᵐ[volume] Δ f := by
  set b := stdOrthonormalBasis ℝ E
  set u' : H^{s + 1 + 1}(E, F) := u.copy (s + 1 + 1) (by ring)
  set D : E → H^{s + 1}(E, F) →L[ℂ] H^{s}(E, F) :=
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
  set D' : E → H^{s + 1 + 1}(E, F) →L[ℂ] H^{s + 1}(E, F) :=
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top
  have hu' : ⇑(inclusionLp (p := 2) (by linarith : (0 : ℝ) ≤ s + 1 + 1) u') =ᵐ[volume] f := by
    rwa [inclusionLp_copy]
  -- Each second derivative `∂_{b i} ∂_{b i} u` is the classical one.
  have hd (i : _) : ⇑(inclusionLp hs (D (b i) (D' (b i) u'))) =ᵐ[volume]
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) :=
    coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv ENNReal.one_lt_two ENNReal.ofNat_ne_top hs
      ((hf.fderiv_right le_rfl).clm_apply contDiff_const)
      (coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv ENNReal.one_lt_two ENNReal.ofNat_ne_top
        (by linarith) (hf.of_le one_le_two) hu' (b i)) (b i)
  rw [laplacianCLM_eq_sum_lineDerivCLM b, map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i ↦ inclusionLp hs (D (b i) (D' (b i) u')),
    ae_all_iff.2 hd] with x h₁ h₂
  rw [h₁, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hf.fderiv_right le_rfl).differentiable one_ne_zero x)]
  exact Finset.sum_congr rfl fun i _ ↦ h₂ i

end laplacianCLM

section Gradient

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- The map $`u \mapsto (u, (\partial_{b_i} u)_i)` from $`H^{s+1,p}` to
$`H^{0,p} \times \prod_i H^{s,p}`. -/
private def gradientCLM (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 0 ≤ s + 1)
    (b : OrthonormalBasis ι ℝ E) :
    H^{s + 1, p}(E, F) →L[ℂ] H^{0, p}(E, F) × (ι → H^{s, p}(E, F)) :=
  (inclusion hs).prod (ContinuousLinearMap.pi fun i ↦ lineDerivCLM hp hp_top (b i))

private theorem injective_gradientCLM (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 0 ≤ s + 1)
    (b : OrthonormalBasis ι ℝ E) : Function.Injective (gradientCLM (F := F) hp hp_top hs b) :=
  fun _ _ h ↦ inclusion_injective _ (congrArg Prod.fst h)

/-- The range of $`u \mapsto (u, (\partial_{b_i} u)_i)` consists of the pairs whose second entry is
the distributional gradient of the first: a distribution in $`H^{0,p}` whose derivatives along an
orthonormal basis lie in $`H^{s,p}` lies in $`H^{s+1,p}`. -/
private theorem range_gradientCLM (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 0 ≤ s + 1)
    (b : OrthonormalBasis ι ℝ E) : Set.range (gradientCLM (F := F) hp hp_top hs b) =
      {q | ∀ i, ∂_{b i} q.1.toDistr = (q.2 i).toDistr} := by
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨u, rfl⟩ i
    simp [gradientCLM, toDistr_inclusion]
  -- Raise the order of `q.1` one step at a time, through `min (s + 1) n` for `n = 0, 1, …`.
  have hmem (n : ℕ) : MemSobolev (min (s + 1) n) p q.1.toDistr := by
    induction n with
    | zero => exact q.1.memSobolev_toDistr.mono_of_one_lt hp hp_top (by simp)
    | succ n ih =>
      have h := memSobolev_add_one_of_lineDerivOp hp hp_top b
        (ih.mono_of_one_lt hp hp_top (min_le_min (by linarith) le_rfl)) fun i ↦ by
          rw [hq i]
          exact (q.2 i).memSobolev_toDistr.mono_of_one_lt hp hp_top (min_le_left s n)
      rwa [← min_add_add_right, ← Nat.cast_succ] at h
  have hk := hmem ⌈s + 1⌉₊
  rw [min_eq_left (Nat.le_ceil _)] at hk
  refine ⟨hk.toBesselPotentialSpace, Prod.ext (ext ?_) (funext fun i ↦ ext ?_)⟩
  · simp [gradientCLM, toDistr_inclusion, MemSobolev.toBesselPotentialSpace_toDistr]
  · simp [gradientCLM, MemSobolev.toBesselPotentialSpace_toDistr, hq i]

private theorem isClosed_range_gradientCLM (hp : 1 < p) (hp_top : p ≠ ∞) (hs : 0 ≤ s + 1)
    (b : OrthonormalBasis ι ℝ E) :
    IsClosed (Set.range (gradientCLM (F := F) hp hp_top hs b)) := by
  rw [range_gradientCLM, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_eq
    ((LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) (b i)).continuous.comp
      (continuous_toDistr.comp continuous_fst))
    (continuous_toDistr.comp ((continuous_apply i).comp continuous_snd))

/-- *The $`H^{s+1,p}` norm is controlled by the $`L^p` norm and the first derivatives.* For
$`1 < p < \infty`, an order $`s \ge -1` and an orthonormal basis {lean}`b`, there is a constant $`C`
with $`\|u\|_{H^{s+1,p}} \le C (\|u\|_{L^p} + \sum_i \|\partial_{b_i} u\|_{H^{s,p}})` for every
$`u \in H^{s+1,p}(E, F)`.
-/
theorem exists_norm_le_mul_norm_inclusionLp_add_sum_norm_lineDerivCLM (hp : 1 < p)
    (hp_top : p ≠ ∞) (hs : 0 ≤ s + 1) (b : OrthonormalBasis ι ℝ E) :
    ∃ C, ∀ u : H^{s + 1, p}(E, F), ‖u‖ ≤ C * (‖inclusionLp hs u‖ +
      ∑ i, ‖lineDerivCLM hp hp_top (b i) u‖) := by
  obtain ⟨K, hK⟩ :=
    (gradientCLM (F := F) hp hp_top hs b).antilipschitz_of_injective_of_isClosed_range
      (injective_gradientCLM hp hp_top hs b) (isClosed_range_gradientCLM hp hp_top hs b)
  refine ⟨K, fun u ↦ ?_⟩
  have h := hK.le_mul_dist u 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ K.val_nonneg)
  rw [gradientCLM, ContinuousLinearMap.prod_apply, Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_)
  · rw [← norm_toLp_eq, toLp_inclusion]
    exact le_add_of_nonneg_right (by positivity)
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

/-- *Convergence in $`H^{s+1,p}` from convergence of the function and its first derivatives.* For
$`1 < p < \infty` and $`s \ge -1`, elements $`u(a)` of $`H^{s+1,p}(E, F)` converge to {lean}`u₀` as
soon as they converge in $`L^p` and their derivatives along an orthonormal basis converge in
$`H^{s,p}`. -/
theorem tendsto_of_tendsto_inclusionLp_of_tendsto_lineDerivCLM (hp : 1 < p) (hp_top : p ≠ ∞)
    (hs : 0 ≤ s + 1) (b : OrthonormalBasis ι ℝ E) {α : Type*} {l : Filter α}
    {u : α → H^{s + 1, p}(E, F)} {u₀ : H^{s + 1, p}(E, F)}
    (h₀ : Tendsto (fun a ↦ inclusionLp hs (u a)) l (𝓝 (inclusionLp hs u₀)))
    (hd : ∀ i, Tendsto (fun a ↦ lineDerivCLM hp hp_top (b i) (u a)) l
      (𝓝 (lineDerivCLM hp hp_top (b i) u₀))) :
    Tendsto u l (𝓝 u₀) := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_inclusionLp_add_sum_norm_lineDerivCLM (F := F)
    hp hp_top hs b
  rw [tendsto_iff_norm_sub_tendsto_zero] at h₀ ⊢
  have hd' (i : ι) := tendsto_iff_norm_sub_tendsto_zero.1 (hd i)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) (by
    simpa using (h₀.add (tendsto_finsetSum Finset.univ fun i _ ↦ hd' i)).const_mul C)
  simpa only [map_sub] using hC (u a - u₀)

end Gradient

section ContDiff

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}
  {ι : Type*} [Fintype ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

/-- *Smooth families in $`H^{s+1}` from their first derivatives.* Let {lean}`b` be an orthonormal
basis of {lean}`E`, and let {lean}`w` be a $`C^n` map into $`H^s(E, F)` whose distributional
derivatives $`\partial_{b_i} w` are given by $`C^n` maps $`w'(i)` into $`H^s(E, F)`. Then {lean}`w`
is a $`C^n` map into $`H^{s+1}(E, F)`: there is a $`C^n` map $`u` into $`H^{s+1}(E, F)` with
$`u(x) = w(x)` in $`H^s(E, F)`. Indeed $`u = (1 - \Delta)^{-1} (w - \sum_i \partial_{b_i} w'(i))`,
where $`(1 - \Delta)^{-1}` maps $`H^{s-1}` boundedly to $`H^{s+1}`. -/
theorem exists_contDiff_inclusion_eq_of_lineDerivOp_eq (b : OrthonormalBasis ι ℝ E)
    {w : X → H^{s}(E, F)} {w' : ι → X → H^{s}(E, F)} (hw : ContDiff ℝ n w)
    (hw' : ∀ i, ContDiff ℝ n (w' i)) (hd : ∀ x i, ∂_{b i} (w x).toDistr = (w' i x).toDistr) :
    ∃ u : X → H^{s + 1}(E, F), ContDiff ℝ n u ∧
      ∀ x, inclusion (by linarith : s ≤ s + 1) (u x) = w x := by
  -- `(1 - Δ)⁻¹ : H^s → H^{s+1}`, and `(1 - Δ)⁻¹ ∂_{b i} : H^s → H^{s+1}`.
  set R₀ : H^{s}(E, F) →L[ℂ] H^{s + 1}(E, F) :=
    mapCLM (laplacianResolvent F 1) fun v ↦
      (v.memSobolev_toDistr.laplacianResolvent one_pos).mono (by linarith)
  set R : ι → H^{s}(E, F) →L[ℂ] H^{s + 1}(E, F) := fun i ↦
    mapCLM ((laplacianResolvent F 1).comp (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) (b i))) fun v ↦ by
      have h := (v.memSobolev_toDistr.lineDerivOp_of_one_lt ENNReal.one_lt_two
        ENNReal.ofNat_ne_top (m := b i)).laplacianResolvent one_pos
      rw [show s - 1 + 2 = s + 1 by ring] at h
      simpa using h
  refine ⟨fun x ↦ R₀ (w x) - ∑ i, R i (w' i x), ((R₀.restrictScalars ℝ).contDiff.comp hw).sub
    (ContDiff.sum fun i _ ↦ ((R i).restrictScalars ℝ).contDiff.comp (hw' i)), fun x ↦ ext ?_⟩
  simp only [toDistr_inclusion, toDistr_sub, toDistr_sum, R₀, R, toDistr_mapCLM,
    ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply, ← hd, ← map_sum, ← map_sub,
    ← laplacian_eq_sum b]
  exact laplacianResolvent_one_sub_laplacian _

end ContDiff

end BesselPotentialSpace

/-! ### Real-valued elements -/

namespace TemperedDistribution

/-- *Real Sobolev functions are elements of $`H^{s,p}(E)`.* For $`s \ge 0`, a real function
{lean}`f` lies in {lean}`realSobolevFunctions E s p` exactly when the complex function
$`x \mapsto (f x : \mathbb{C})` is almost everywhere the $`L^p` function of an element of
$`H^{s,p}(E)`. -/
theorem mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hs : 0 ≤ s) {f : E → ℝ} :
    f ∈ realSobolevFunctions E s p ↔
      ∃ u : H^{s, p}(E), ⇑(BesselPotentialSpace.inclusionLp hs u) =ᵐ[volume]
        fun x ↦ (f x : ℂ) := by
  constructor
  · rintro hf
    obtain ⟨u, huf, hu⟩ := mem_realSobolevFunctions.1 hf
    refine ⟨hu.toBesselPotentialSpace, ?_⟩
    rw [(BesselPotentialSpace.inclusionLp_eq_iff hs (f := Complex.ofRealCLM.compLp u)).2 (by simp)]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := p) (μ := volume) u, huf]
      with x h h'
    rw [h, Complex.ofRealCLM_apply, h']
  · rintro ⟨u, hu⟩
    refine mem_realSobolevFunctions_of_ae_eq_ofReal ?_ hu
    rw [BesselPotentialSpace.toTemperedDistribution_inclusionLp]
    exact u.memSobolev_toDistr

end TemperedDistribution

namespace BesselPotentialSpace

/-- *The element of $`H^{s,p}(E)` of a real Sobolev function.* For $`s \ge 0` and a real function
{lean}`f ∈ realSobolevFunctions E s p`, the element of $`H^{s,p}(E)` whose $`L^p` function is
$`x \mapsto (f x : \mathbb{C})`
({forward}`BesselPotentialSpace.coeFn_inclusionLp_ofRealSobolevFunction`). -/
def ofRealSobolevFunction {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) {f : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) : H^{s, p}(E) :=
  ((mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq hs).1 hf).choose

/-- The $`L^p` function of {lean}`ofRealSobolevFunction hs hf` is $`x \mapsto (f x : \mathbb{C})`.
-/
theorem coeFn_inclusionLp_ofRealSobolevFunction {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s)
    {f : E → ℝ} (hf : f ∈ realSobolevFunctions E s p) :
    ⇑(inclusionLp hs (ofRealSobolevFunction hs hf)) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  ((mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq hs).1 hf).choose_spec

/-- An element of $`H^{s,p}(E)` whose $`L^p` function is almost everywhere
$`x \mapsto (f x : \mathbb{C})` is {lean}`ofRealSobolevFunction hs hf`. -/
theorem eq_ofRealSobolevFunction_of_ae {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) {f : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) {w : H^{s, p}(E)}
    (hw : ⇑(inclusionLp hs w) =ᵐ[volume] fun x ↦ (f x : ℂ)) :
    w = ofRealSobolevFunction hs hf :=
  inclusionLp_injective hs <| Lp.ext <|
    hw.trans (coeFn_inclusionLp_ofRealSobolevFunction hs hf).symm

/-- {name}`ofRealSobolevFunction` is additive. -/
theorem ofRealSobolevFunction_add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) {f g : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) (hg : g ∈ realSobolevFunctions E s p) :
    ofRealSobolevFunction hs (add_mem hf hg) =
      ofRealSobolevFunction hs hf + ofRealSobolevFunction hs hg := by
  refine (eq_ofRealSobolevFunction_of_ae hs _ ?_).symm
  filter_upwards [Lp.coeFn_add (inclusionLp hs (ofRealSobolevFunction hs hf))
      (inclusionLp hs (ofRealSobolevFunction hs hg)),
    coeFn_inclusionLp_ofRealSobolevFunction hs hf,
    coeFn_inclusionLp_ofRealSobolevFunction hs hg] with x h h₁ h₂
  rw [map_add, h, Pi.add_apply, h₁, h₂]
  simp

/-- {name}`ofRealSobolevFunction` is homogeneous for real scalars. -/
theorem ofRealSobolevFunction_smul {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (t : ℝ)
    {f : E → ℝ} (hf : f ∈ realSobolevFunctions E s p) :
    ofRealSobolevFunction hs (Submodule.smul_mem _ t hf) =
      (t : ℂ) • ofRealSobolevFunction hs hf := by
  refine (eq_ofRealSobolevFunction_of_ae hs _ ?_).symm
  filter_upwards [Lp.coeFn_smul (t : ℂ) (inclusionLp hs (ofRealSobolevFunction hs hf)),
    coeFn_inclusionLp_ofRealSobolevFunction hs hf] with x h h₁
  rw [map_smul, h, Pi.smul_apply, h₁]
  simp

/-- *Classical derivatives of real elements of $`H^{s+1,p}`.* For $`1 < p < \infty` and $`s \ge 0`,
if the $`L^p` function of $`u \in H^{s+1,p}(E)` is almost everywhere a real $`C^1` function
{lean}`f`, then the $`L^p` function of the derivative $`\partial_v u \in H^{s,p}(E)` is almost
everywhere its classical derivative $`x \mapsto \operatorname{fderiv}(\mathbb{R}, f, x)(v)`. -/
theorem coeFn_inclusionLp_lineDerivCLM_ae_eq {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (hs : 0 ≤ s) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {u : H^{s + 1, p}(E)}
    (hu : ⇑(inclusionLp (by linarith) u) =ᵐ[volume] fun x ↦ (f x : ℂ)) (v : E) :
    ⇑(inclusionLp hs (lineDerivCLM hp hp_top v u)) =ᵐ[volume] fun x ↦ (fderiv ℝ f x v : ℂ) := by
  -- The complexification `x ↦ (f x : ℂ)` is `C¹`, with derivative `x ↦ (Df(x) v : ℂ)`.
  refine (coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv hp hp_top hs
    (Complex.ofRealCLM.contDiff.comp hf) hu v).trans
    (.of_forall fun x ↦ TauCeti.fderiv_ofReal_comp_apply f x v)

/-- *The classical Laplacian of real elements of $`H^{s+2}`.* For $`s \ge 0`, if the $`L^2` function
of $`u \in H^{s+2}(E)` is almost everywhere a real $`C^2` function {lean}`f`, then the $`L^2`
function of $`\Delta u \in H^s(E)` is almost everywhere the classical Laplacian $`\Delta f`. In
particular $`\Delta f` is square integrable. -/
theorem coeFn_inclusionLp_laplacianCLM_ae_eq {s : ℝ} (hs : 0 ≤ s) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {u : H^{s + 2}(E)}
    (hu : ⇑(inclusionLp (by linarith) u) =ᵐ[volume] fun x ↦ (f x : ℂ)) :
    ⇑(inclusionLp hs (laplacianCLM s u)) =ᵐ[volume] fun x ↦ (Δ f x : ℂ) :=
  -- The complexification `x ↦ (f x : ℂ)` is `C²`, with Laplacian `x ↦ (Δf(x) : ℂ)`.
  (coeFn_inclusionLp_laplacianCLM_ae_eq_laplacian hs (Complex.ofRealCLM.contDiff.comp hf)
    hu).trans (.of_forall fun _ ↦ hf.contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM))

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {r s : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- *Multiplication by a bounded function on $`L^p` functions.* For $`r, s \ge 0`, if
$`w \in H^{r,p}(E, F)` has the tempered distribution $`g u` of $`u \in H^{s,p}(E, F)`, for a bounded
function {lean}`g` of temperate growth, then the $`L^p` function of {lean}`w` is almost everywhere
{lean}`g` times that of {lean}`u`. -/
theorem coeFn_inclusionLp_ae_eq_smul_of_toDistr_eq_smulLeftCLM (hr : 0 ≤ r) (hs : 0 ≤ s)
    {g : E → ℂ} (hg : g.HasTemperateGrowth) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    {u : H^{s, p}(E, F)} {w : H^{r, p}(E, F)} (hw : w.toDistr = smulLeftCLM F g u.toDistr) :
    ⇑(inclusionLp hr w) =ᵐ[volume] fun x ↦ g x • inclusionLp hs u x := by
  have hmem : MemLp g ⊤ (volume : Measure E) :=
    memLp_top_of_bound hg.1.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  have h : inclusionLp hr w = hmem.toLp g • inclusionLp hs u := by
    rw [inclusionLp_eq_iff, Lp.toTemperedDistribution_smul_eq hg hmem, hw,
      toTemperedDistribution_inclusionLp]
  filter_upwards [Lp.coeFn_lpSMul (p := ⊤) (q := p) (r := p) (hmem.toLp g) (inclusionLp hs u),
    hmem.coeFn_toLp] with x h₁ h₂
  rw [h, h₁, Pi.smul_apply', h₂]

end BesselPotentialSpace
