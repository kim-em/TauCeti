/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.Normed.Operator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic constructions: products, finite sums, and one-variable Cauchy products

Mathlib's {name}`AnalyticAt.curry_right` says that a function analytic at $`p` on a product has an
analytic slice $`y \mapsto f(p_1, y)` at $`p_2`. Since the analytic locus is open, the same holds
for the slices $`y \mapsto f (x, y)` with $`x` near $`p_1`
({forward}`AnalyticAt.eventually_analyticAt_curry_right`).

Concatenating two finite families of vectors,
{lean}`fun {ι ι' E : Type} (p : (ι → E) × (ι' → E)) ↦ Sum.elim p.1 p.2`, is analytic
({forward}`TauCeti.analyticAt_sumElim`, {forward}`TauCeti.analyticOnNhd_sumElim`), as is the slice
{lean}`fun {ι ι' E : Type} (x : ι → E) (ζ : E) ↦ Sum.elim x (fun _ : ι' ↦ ζ)` in $`\zeta` fixing
the first block $`x` ({forward}`TauCeti.analyticAt_sumElim_const`).
An updated finite family is analytic exactly when its replacement and its retained components are
analytic. The pointwise criteria are {forward}`TauCeti.analyticWithinAt_update_iff` and
{forward}`TauCeti.analyticAt_update_iff`, and the setwise criteria are
{forward}`TauCeti.analyticOn_update_iff` and {forward}`TauCeti.analyticOnNhd_update_iff`. The
component replacement rules are {forward}`AnalyticWithinAt.update`, {forward}`AnalyticAt.update`,
{forward}`AnalyticOn.update`, and {forward}`AnalyticOnNhd.update`. The restriction of a function to
a fixed coordinate value is analytic at the original point if the function is analytic at the
updated point ({forward}`AnalyticAt.comp_update`).

Finite sums of functions admitting power series on a common ball admit the summed power series on
that ball ({forward}`Finset.hasFPowerSeriesOnBall_sum`,
{forward}`Finset.hasFPowerSeriesWithinOnBall_sum`), and precomposing by a linear isometry preserves
the exact convergence radius $`r` without dividing by an operator norm
({forward}`HasFPowerSeriesOnBall.compLinearIsometry`,
{forward}`HasFPowerSeriesWithinOnBall.compLinearIsometry`).

In one variable, pointwise evaluation $`z \mapsto A(z)(v(z))` of a continuous-linear-map-valued
series on a vector-valued series, scalar multiplication $`f \cdot g` over a normed algebra, and
multiplication $`f \cdot g` in a normed algebra admit the explicit Cauchy-product formal power
series on the same ball ({forward}`HasFPowerSeriesWithinOnBall.clm_apply`,
{forward}`HasFPowerSeriesOnBall.clm_apply`, {forward}`HasFPowerSeriesWithinOnBall.smul`,
{forward}`HasFPowerSeriesOnBall.smul`, {forward}`HasFPowerSeriesWithinOnBall.mul`,
{forward}`HasFPowerSeriesOnBall.mul`).

Evaluating an analytic family of continuous linear maps on an analytic vector field preserves
analyticity ({forward}`AnalyticAt.clm_apply`).

For a fixed pole $`w`, the reciprocal kernel $`z \mapsto (w - z)^{-1}` is analytic near $`s` if and
only if $`w \notin s` ({forward}`TauCeti.analyticOnNhd_sub_inv_iff`).
-/

public section

open Filter Topology

/-- An analytic family of continuous linear maps applied to an analytic vector field is analytic. -/
theorem AnalyticAt.clm_apply {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {x : D} {B : D → E →L[𝕜] F} {v : D → E}
    (hB : AnalyticAt 𝕜 B x) (hv : AnalyticAt 𝕜 v x) : AnalyticAt 𝕜 (fun z ↦ B z (v z)) x :=
  ((ContinuousLinearMap.apply 𝕜 F : E →L[𝕜] (E →L[𝕜] F) →L[𝕜] F).analyticAt_bilinear _).comp
    (hv.prod hB)

section Products

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The slices $`y \mapsto f (x, y)` of a function analytic at {lean}`p` are analytic at {lean}`p.2`
for every $`x` near {lean}`p.1`. -/
theorem AnalyticAt.eventually_analyticAt_curry_right {f : E × E' → F} {p : E × E'}
    (hf : AnalyticAt 𝕜 f p) : ∀ᶠ x in 𝓝 p.1, AnalyticAt 𝕜 (fun y ↦ f (x, y)) p.2 :=
  ((continuous_id.prodMk continuous_const).tendsto p.1).eventually hf.eventually_analyticAt
    |>.mono fun _ hx ↦ hx.curry_right

namespace TauCeti

/-- Multiplying two coordinates while retaining an additional parameter is analytic. -/
theorem analyticAt_mul_prod {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    {z : R × R} {t : E} :
    AnalyticAt 𝕜 (fun w : (R × R) × E ↦ (w.1.1 * w.1.2, w.2)) (z, t) :=
  ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_snd.comp analyticAt_fst)).prod
    analyticAt_snd

/-- Concatenating two finite families of vectors,
{lean}`fun p : (ι → E) × (ι' → E) ↦ Sum.elim p.1 p.2`, is analytic. -/
theorem analyticAt_sumElim {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : (ι → E) × (ι' → E)} :
    AnalyticAt 𝕜 (fun p : (ι → E) × (ι' → E) ↦ Sum.elim p.1 p.2) p := by
  refine analyticAt_pi_iff.2 fun i ↦ ?_
  cases i with
  | inl i => exact (analyticAt_pi_iff.1 analyticAt_fst) i
  | inr i => exact (analyticAt_pi_iff.1 analyticAt_snd) i

/-- Concatenating two finite families of vectors,
{lean}`fun p : (ι → E) × (ι' → E) ↦ Sum.elim p.1 p.2`, is analytic. -/
theorem analyticOnNhd_sumElim {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {s : Set ((ι → E) × (ι' → E))} :
    AnalyticOnNhd 𝕜 (fun p : (ι → E) × (ι' → E) ↦ Sum.elim p.1 p.2) s :=
  fun _ _ ↦ analyticAt_sumElim

/-- Fixing the first block $`x : \iota \to E` and varying a constant second block gives an analytic
slice {lean}`fun ζ ↦ Sum.elim x (fun _ : ι' ↦ ζ)` into $`\iota \oplus \iota' \to E`. -/
theorem analyticAt_sumElim_const {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (x : ι → E) (w : E) :
    AnalyticAt 𝕜 (fun ζ : E ↦ Sum.elim x (fun _ : ι' ↦ ζ)) w :=
  analyticAt_pi_iff.2 fun j ↦ by
    cases j with
    | inl _ => exact analyticAt_const
    | inr _ => exact analyticAt_id

end TauCeti

end Products

section Update

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
  {f : E → ∀ i, G i} {x : E} {i : ι} {g : E → G i}

/-- An updated family is analytic within {lean}`s` exactly when the replacement and all retained
components are analytic within {lean}`s`. -/
theorem TauCeti.analyticWithinAt_update_iff {s : Set E} :
    AnalyticWithinAt 𝕜 (fun z ↦ Function.update (f z) i (g z)) s x ↔
      AnalyticWithinAt 𝕜 g s x ∧ ∀ j ≠ i, AnalyticWithinAt 𝕜 (fun z ↦ f z j) s x := by
  have h j : (fun z ↦ Function.update (f z) i (g z) j) =
      Function.update (fun j z ↦ f z j) i g j :=
    funext fun z ↦ (Function.apply_update (fun j (h : E → G j) ↦ h z) (fun j z ↦ f z j) i g j).symm
  simp_rw [analyticWithinAt_pi_iff, h]
  exact Function.forall_update_iff (fun j z ↦ f z j) fun _ h ↦ AnalyticWithinAt 𝕜 h s x

/-- Updating one component of a finite family analytic within {lean}`s` by a function analytic
within {lean}`s` preserves analyticity within {lean}`s`. -/
theorem AnalyticWithinAt.update {s : Set E} (hf : AnalyticWithinAt 𝕜 f s x)
    (hg : AnalyticWithinAt 𝕜 g s x) :
    AnalyticWithinAt 𝕜 (fun z ↦ Function.update (f z) i (g z)) s x :=
  TauCeti.analyticWithinAt_update_iff.2 ⟨hg, fun j _ ↦ analyticWithinAt_pi_iff.mp hf j⟩

/-- An updated family is analytic at {lean}`x` exactly when the replacement and all retained
components are analytic at {lean}`x`. -/
theorem TauCeti.analyticAt_update_iff :
    AnalyticAt 𝕜 (fun z ↦ Function.update (f z) i (g z)) x ↔
      AnalyticAt 𝕜 g x ∧ ∀ j ≠ i, AnalyticAt 𝕜 (fun z ↦ f z j) x := by
  simpa only [analyticWithinAt_univ] using
    (analyticWithinAt_update_iff (f := f) (g := g) (s := Set.univ) (x := x))

/-- Updating one component of a finite analytic family by an analytic function is analytic. -/
@[fun_prop]
theorem AnalyticAt.update (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
    AnalyticAt 𝕜 (fun z ↦ Function.update (f z) i (g z)) x := by
  simpa only [analyticWithinAt_univ] using
    (hf.analyticWithinAt (s := Set.univ)).update hg.analyticWithinAt

/-- An updated family is analytic on {lean}`s` exactly when the replacement and all retained
components are analytic on {lean}`s`. -/
theorem TauCeti.analyticOn_update_iff {s : Set E} :
    AnalyticOn 𝕜 (fun z ↦ Function.update (f z) i (g z)) s ↔
      AnalyticOn 𝕜 g s ∧ ∀ j ≠ i, AnalyticOn 𝕜 (fun z ↦ f z j) s := by
  simp only [AnalyticOn, analyticWithinAt_update_iff, forall₂_and]
  exact and_congr_right fun _ ↦ forall₂_comm

/-- An updated family is analytic near {lean}`s` exactly when the replacement and all retained
components are analytic near {lean}`s`. -/
theorem TauCeti.analyticOnNhd_update_iff {s : Set E} :
    AnalyticOnNhd 𝕜 (fun z ↦ Function.update (f z) i (g z)) s ↔
      AnalyticOnNhd 𝕜 g s ∧ ∀ j ≠ i, AnalyticOnNhd 𝕜 (fun z ↦ f z j) s := by
  simp only [AnalyticOnNhd, analyticAt_update_iff, forall₂_and]
  exact and_congr_right fun _ ↦ forall₂_comm

/-- Updating one component of a finite family analytic on {lean}`s` by a function analytic on
{lean}`s` preserves analyticity on {lean}`s`. -/
protected theorem AnalyticOn.update {s : Set E} (hf : AnalyticOn 𝕜 f s)
    (hg : AnalyticOn 𝕜 g s) :
    AnalyticOn 𝕜 (fun z ↦ Function.update (f z) i (g z)) s :=
  fun z hz ↦ (hf z hz).update (hg z hz)

/-- Updating one component of a finite family analytic near {lean}`s` by a function analytic near
{lean}`s` preserves analyticity near {lean}`s`. -/
@[fun_prop]
protected theorem AnalyticOnNhd.update {s : Set E} (hf : AnalyticOnNhd 𝕜 f s)
    (hg : AnalyticOnNhd 𝕜 g s) :
    AnalyticOnNhd 𝕜 (fun z ↦ Function.update (f z) i (g z)) s :=
  fun z hz ↦ (hf z hz).update (hg z hz)

/-- Fixing coordinate {lean}`i` at {lean}`a` gives an analytic restriction at {lean}`y` if the
original function is analytic at the updated point. -/
theorem AnalyticAt.comp_update {u : (∀ j, G j) → E} {y : ∀ j, G j} {a : G i}
    (hu : AnalyticAt 𝕜 u (Function.update y i a)) :
    AnalyticAt 𝕜 (fun z ↦ u (Function.update z i a)) y :=
  hu.fun_comp_of_eq (analyticAt_id.update analyticAt_const) rfl

end Update

section FinsetSum

open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Finite sums of functions admitting power series on a common ball within {lean}`s` admit the
summed power series on the same ball. -/
@[to_fun Finset.hasFPowerSeriesWithinOnBall_fun_sum]
theorem Finset.hasFPowerSeriesWithinOnBall_sum {ι : Type*} {f : ι → E → F}
    {p : ι → FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ℝ≥0∞}
    (I : Finset ι) (hr : 0 < r)
    (h : ∀ i ∈ I, HasFPowerSeriesWithinOnBall (f i) (p i) s x r) :
    HasFPowerSeriesWithinOnBall (∑ i ∈ I, f i) (∑ i ∈ I, p i) s x r := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨by simp, hr, fun _ _ ↦ hasSum_zero⟩
  | insert a I haI ih =>
    rw [Finset.sum_insert haI, Finset.sum_insert haI]
    exact (h a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite sums of functions admitting power series on a common ball admit the summed power series
on the same ball. -/
@[to_fun Finset.hasFPowerSeriesOnBall_fun_sum]
theorem Finset.hasFPowerSeriesOnBall_sum {ι : Type*} {f : ι → E → F}
    {p : ι → FormalMultilinearSeries 𝕜 E F} {x : E} {r : ℝ≥0∞}
    (I : Finset ι) (hr : 0 < r)
    (h : ∀ i ∈ I, HasFPowerSeriesOnBall (f i) (p i) x r) :
    HasFPowerSeriesOnBall (∑ i ∈ I, f i) (∑ i ∈ I, p i) x r := by
  simp_rw [← hasFPowerSeriesWithinOnBall_univ] at h ⊢
  exact I.hasFPowerSeriesWithinOnBall_sum hr h

end FinsetSum

section LinearIsometry

open scoped ENNReal NNReal

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Precomposing a power series within {lean}`s` by a linear isometry preserves the convergence
radius {lean}`r` without dividing by an operator norm. -/
theorem HasFPowerSeriesWithinOnBall.compLinearIsometry {v : E →ₗᵢ[𝕜] F} {f : F → G}
    {pf : FormalMultilinearSeries 𝕜 F G} {s : Set F} {x : E} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesWithinOnBall f pf s (v x) r) :
    HasFPowerSeriesWithinOnBall (f ∘ v)
      (pf.compContinuousLinearMap v.toContinuousLinearMap) (v ⁻¹' s) x r := by
  have hu_le : ‖v.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe]
    exact v.norm_toContinuousLinearMap_le
  have hr_le : r ≤ r / ‖v.toContinuousLinearMap‖ₑ :=
    (ENNReal.le_div_iff_mul_le (Or.inr hf.r_pos.ne') (Or.inl eNorm_ne_top)).2
      (mul_le_of_le_one_right' hu_le)
  rw [← LinearIsometry.coe_toContinuousLinearMap] at hf ⊢
  exact (hf.compContinuousLinearMap (u := v.toContinuousLinearMap)).of_le hf.r_pos hr_le

/-- Precomposing a power series on a ball by a linear isometry preserves the convergence radius
{lean}`r` without dividing by an operator norm. -/
theorem HasFPowerSeriesOnBall.compLinearIsometry {v : E →ₗᵢ[𝕜] F} {f : F → G}
    {pf : FormalMultilinearSeries 𝕜 F G} {x : E} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f pf (v x) r) :
    HasFPowerSeriesOnBall (f ∘ v) (pf.compContinuousLinearMap v.toContinuousLinearMap) x r := by
  rw [← hasFPowerSeriesWithinOnBall_univ] at hf ⊢
  exact hf.compLinearIsometry

end LinearIsometry

section CauchyProduct

open scoped BigOperators ENNReal NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise evaluation {lean}`fun z ↦ A z (v z)` of a continuous-linear-map-valued function
{lean}`A` and a vector-valued function {lean}`v` admitting one-variable power series {lean}`p` and
{lean}`q` on {lean}`Metric.eball z₀ r` within {lean}`s` admits the Cauchy-product power series on
{lean}`Metric.eball z₀ r` within {lean}`s`. -/
theorem HasFPowerSeriesWithinOnBall.clm_apply
    {A : 𝕜 → E →L[𝕜] F} {v : 𝕜 → E}
    {p : FormalMultilinearSeries 𝕜 𝕜 (E →L[𝕜] F)} {q : FormalMultilinearSeries 𝕜 𝕜 E}
    {s : Set 𝕜} {z₀ : 𝕜} {r : ℝ≥0∞}
    (hA : HasFPowerSeriesWithinOnBall A p s z₀ r) (hv : HasFPowerSeriesWithinOnBall v q s z₀ r) :
    HasFPowerSeriesWithinOnBall (fun z ↦ A z (v z))
      (TauCeti.mkPiRingSeries 𝕜 fun n ↦ ∑ k ∈ Finset.range (n + 1), p.coeff (n - k) (q.coeff k))
      s z₀ r := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun R hRr ↦ ?_, hA.r_pos, fun {y} h'y hy ↦ ?_⟩
  · have hsumA : Summable fun n ↦ ‖p.coeff n‖ * (R : ℝ) ^ n := by
      simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef] using
        p.summable_norm_mul_pow (hRr.trans_le hA.r_le)
    have hsumv : Summable fun n ↦ ‖q.coeff n‖ * (R : ℝ) ^ n := by
      simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef] using
        q.summable_norm_mul_pow (hRr.trans_le hv.r_le)
    have hconv := summable_sum_mul_range_of_summable_mul
      (f := fun k ↦ ‖q.coeff k‖ * (R : ℝ) ^ k) (g := fun m ↦ ‖p.coeff m‖ * (R : ℝ) ^ m)
      (hsumv.mul_of_nonneg hsumA (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hconv
    rw [TauCeti.norm_mkPiRingSeries]
    exact (TauCeti.norm_sum_range_clm_apply_mul_pow_le p.coeff q.coeff R.val_nonneg n).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  · have hyA := Metric.eball_subset_eball hA.r_le hy
    have hyv := Metric.eball_subset_eball hv.r_le hy
    have hprod := (hA.hasSum h'y hy).sum_clm_apply_range_of_summable_norm (hv.hasSum h'y hy)
      (p.summable_norm_apply hyA) (q.summable_norm_apply hyv)
    refine hprod.congr_fun fun n ↦ ?_
    rw [TauCeti.mkPiRingSeries_apply, Finset.smul_sum,
      ← Finset.sum_range_reflect (fun j ↦ (p j fun _ ↦ y) (q (n - j) fun _ ↦ y))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkle,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_apply, map_smul, smul_smul]
    rw [← pow_add, Nat.add_sub_of_le hkle]

/-- Pointwise evaluation {lean}`fun z ↦ A z (v z)` of a continuous-linear-map-valued function
{lean}`A` and a vector-valued function {lean}`v` admitting one-variable power series {lean}`p` and
{lean}`q` on {lean}`Metric.eball z₀ r` admits the Cauchy-product power series on
{lean}`Metric.eball z₀ r`. -/
theorem HasFPowerSeriesOnBall.clm_apply
    {A : 𝕜 → E →L[𝕜] F} {v : 𝕜 → E}
    {p : FormalMultilinearSeries 𝕜 𝕜 (E →L[𝕜] F)} {q : FormalMultilinearSeries 𝕜 𝕜 E}
    {z₀ : 𝕜} {r : ℝ≥0∞}
    (hA : HasFPowerSeriesOnBall A p z₀ r) (hv : HasFPowerSeriesOnBall v q z₀ r) :
    HasFPowerSeriesOnBall (fun z ↦ A z (v z))
      (TauCeti.mkPiRingSeries 𝕜 fun n ↦ ∑ k ∈ Finset.range (n + 1), p.coeff (n - k) (q.coeff k))
      z₀ r := by
  rw [← hasFPowerSeriesWithinOnBall_univ] at hA hv ⊢
  exact hA.clm_apply hv

/-- Pointwise scalar multiplication $`f \cdot g` of a normed-{lean}`𝕜`-algebra-valued function
{lean}`f` and a module-valued function {lean}`g` admitting formal power series {lean}`p` and
{lean}`q` on {lean}`Metric.eball z₀ r` within {lean}`s` admits the Cauchy-product power series on
{lean}`Metric.eball z₀ r` within {lean}`s`. -/
@[to_fun]
theorem HasFPowerSeriesWithinOnBall.smul
    {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [Module A E] [IsBoundedSMul A E] [IsScalarTower 𝕜 A E]
    {f : 𝕜 → A} {g : 𝕜 → E} {p : FormalMultilinearSeries 𝕜 𝕜 A}
    {q : FormalMultilinearSeries 𝕜 𝕜 E} {s : Set 𝕜} {z₀ : 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesWithinOnBall f p s z₀ r)
    (hg : HasFPowerSeriesWithinOnBall g q s z₀ r) :
    HasFPowerSeriesWithinOnBall (f • g)
      (TauCeti.mkPiRingSeries 𝕜 fun n ↦ ∑ k ∈ Finset.range (n + 1), p.coeff (n - k) • q.coeff k)
      s z₀ r := by
  simpa [Pi.smul_def'] using
    ((ContinuousLinearMap.lsmul 𝕜 A).comp_hasFPowerSeriesWithinOnBall hf).clm_apply hg

/-- Pointwise scalar multiplication $`f \cdot g` of a normed-{lean}`𝕜`-algebra-valued function
{lean}`f` and a module-valued function {lean}`g` admitting formal power series {lean}`p` and
{lean}`q` on {lean}`Metric.eball z₀ r` admits the Cauchy-product power series on
{lean}`Metric.eball z₀ r`. -/
@[to_fun]
theorem HasFPowerSeriesOnBall.smul
    {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [Module A E] [IsBoundedSMul A E] [IsScalarTower 𝕜 A E]
    {f : 𝕜 → A} {g : 𝕜 → E} {p : FormalMultilinearSeries 𝕜 𝕜 A}
    {q : FormalMultilinearSeries 𝕜 𝕜 E} {z₀ : 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p z₀ r) (hg : HasFPowerSeriesOnBall g q z₀ r) :
    HasFPowerSeriesOnBall (f • g)
      (TauCeti.mkPiRingSeries 𝕜 fun n ↦ ∑ k ∈ Finset.range (n + 1), p.coeff (n - k) • q.coeff k)
      z₀ r := by
  rw [← hasFPowerSeriesWithinOnBall_univ] at hf hg ⊢
  exact hf.smul hg

/-- The product of two functions from {lean}`𝕜` into a normed {lean}`𝕜`-algebra admitting formal
power series {lean}`p` and {lean}`q` on {lean}`Metric.eball z₀ r` within {lean}`s` admits the
Cauchy-product power series on {lean}`Metric.eball z₀ r` within {lean}`s`. -/
@[to_fun]
theorem HasFPowerSeriesWithinOnBall.mul
    {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : 𝕜 → A} {p q : FormalMultilinearSeries 𝕜 𝕜 A} {s : Set 𝕜} {z₀ : 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesWithinOnBall f p s z₀ r)
    (hg : HasFPowerSeriesWithinOnBall g q s z₀ r) :
    HasFPowerSeriesWithinOnBall (f * g)
      (TauCeti.mkPiRingSeries 𝕜 fun n ↦ ∑ k ∈ Finset.range (n + 1), p.coeff (n - k) * q.coeff k)
      s z₀ r :=
  hf.smul hg

/-- The product of two functions from {lean}`𝕜` into a normed {lean}`𝕜`-algebra admitting formal
power series {lean}`p` and {lean}`q` on {lean}`Metric.eball z₀ r` admits the Cauchy-product power
series on {lean}`Metric.eball z₀ r`. -/
@[to_fun]
theorem HasFPowerSeriesOnBall.mul
    {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : 𝕜 → A} {p q : FormalMultilinearSeries 𝕜 𝕜 A} {z₀ : 𝕜} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p z₀ r) (hg : HasFPowerSeriesOnBall g q z₀ r) :
    HasFPowerSeriesOnBall (f * g)
      (TauCeti.mkPiRingSeries 𝕜 fun n ↦ ∑ k ∈ Finset.range (n + 1), p.coeff (n - k) * q.coeff k)
      z₀ r :=
  hf.smul hg

end CauchyProduct

namespace TauCeti

/-- The reciprocal kernel $`z \mapsto (w - z)^{-1}` is analytic near {lean}`s` if and only if
$`w \notin s`. -/
@[simp]
theorem analyticOnNhd_sub_inv_iff {𝕜 𝕝 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕝] [NormedAlgebra 𝕜 𝕝] {s : Set 𝕝} {w : 𝕝} :
    AnalyticOnNhd 𝕜 (fun z ↦ (w - z)⁻¹) s ↔ w ∉ s := by
  constructor
  · intro hf hws
    have hcont : ContinuousAt (fun z : 𝕝 ↦ (w - z)⁻¹) (w - 0) := by
      rw [sub_zero]
      exact (hf w hws).continuousAt
    have h0 : ContinuousAt (Inv.inv : 𝕝 → 𝕝) 0 := by
      simpa only [Function.comp_def, sub_sub_cancel] using
        hcont.comp (continuousAt_const.sub continuousAt_id)
    exact NormedField.continuousAt_inv.mp h0 rfl
  · intro hws
    exact (analyticOnNhd_const.sub analyticOnNhd_id).inv fun z hz (h : w - z = 0) ↦
      hws (sub_eq_zero.mp h ▸ hz)

end TauCeti
