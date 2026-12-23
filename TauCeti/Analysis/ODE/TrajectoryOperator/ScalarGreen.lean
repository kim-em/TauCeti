/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.GreenIntegral.Scalar
public import TauCeti.Analysis.ODE.TrajectoryOperator.APriori
public import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Data.ENNReal.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# The trajectory operator of an expanding scalar coefficient

Let $`b : \mathbb{R} \to \mathbb{R}` be a continuous essentially bounded scalar coefficient whose
equation $`v' = b v` has a positive solution $`g` that grows at a uniform exponential rate: for
constants $`K` and $`\alpha > 0`,

$`g s \le K \exp (-\alpha (t - s)) g t` whenever $`s \le t`.

This file studies the trajectory operator
$`d/ds - b(s) : W^{1,p}(\mathbb{R}, E) \to L^p(\mathbb{R}, E)`
({name}`TauCeti.WeakDerivStep.trajectoryOperator` of the $`L^\infty` class $`AL` of
$`-b(s) \cdot id`, which exists because $`b` is essentially bounded) through the Green integral
$`G f (s) = -g s \int_{t > s} f t / g t dt` of {module}`TauCeti.Analysis.ODE.GreenIntegral.Scalar`.

On every real Banach space $`E` and for every $`1 \le p \le \infty` the operator is injective: a
solution of $`u' = b u` is a multiple of $`g`, and $`g` is not in $`L^p`. For $`1 \le p < \infty`,
it moreover satisfies $`\|u\|_{L^p} \le 2 K / \alpha \|u' - b u\|_{L^p}`, is bijective, and its
inverse is the Green integral: $`u = G(u' - b u)` almost everywhere for every
$`u \in W^{1,p}(\mathbb{R}, E)`. A typical coefficient is $`b \to 1` at both ends, as for the
operator on a neck glued from $`d/ds + \tanh` and $`d/ds - \tanh`
({module -checked}`TauCeti.Analysis.ODE.TrajectoryOperator.Neck`).

## Main declarations

* {forward}`TauCeti.WeakDerivStep.injective_trajectoryOperator_of_scalarGrowth`: $`d/ds - b` is
  injective on $`W^{1,p}(\mathbb{R}, E)` for every real Banach space $`E` and every
  $`1 \le p \le \infty`.
* {forward}`TauCeti.WeakDerivStep.norm_prev_le_mul_norm_trajectoryOperator_of_scalarGrowth` and
  {forward}`TauCeti.WeakDerivStep.norm_le_mul_norm_trajectoryOperator_of_scalarGrowth`: the a priori
  estimates for $`d/ds - b` on $`W^{1,p}(\mathbb{R}, E)`, for $`1 \le p < \infty`.
* {forward}`TauCeti.WeakDerivStep.bijective_trajectoryOperator_of_scalarGrowth`: $`d/ds - b` is
  bijective, for $`1 \le p < \infty`.
* {forward}`TauCeti.WeakDerivStep.prev_ae_eq_scalarGreenIntegral_of_trajectoryOperator_ae_eq`: its
  inverse is the Green integral on all of $`L^p(\mathbb{R}, E)`, for $`1 \le p < \infty`.

## References

* W. A. Coppel, _Dichotomies in Stability Theory_, Lecture Notes in Mathematics *629*,
  Springer (1978) (exponential dichotomies and the Green function of $`u' = A(t) u + f`).
* K. J. Palmer, _Exponential dichotomies and transversal homoclinic points_, J. Differential
  Equations *55* (1984), 225--256 (the operator $`u \mapsto u' - A(t) u` under exponential
  dichotomies).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal

namespace TauCeti.WeakDerivStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {g b : ℝ → ℝ} {K α : ℝ}
  {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}

section Growth

variable (hg : ∀ s, HasDerivAt g (b s * g s) s) (hpos : ∀ s, 0 < g s)
  (hK : ∀ s t, s ≤ t → g s ≤ K * Real.exp (-α * (t - s)) * g t) (hα : 0 < α)
  (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
    fun s ↦ -b s • ContinuousLinearMap.id ℝ E)
include hg hpos hK hα hAL

/-- *The Green integral is a $`W^{1,p}` solution.* If {lean}`g` is a positive solution of
$`v' = b v` with $`g s \le K \exp (-\alpha (t - s)) g t` for $`s \le t` and $`\alpha > 0`, then for
every continuous compactly supported {lean}`f` with values in a real Banach space and
$`1 \le p \le \infty`, some $`u \in W^{1,p}(\mathbb{R}, E)` represented by the Green integral of
{lean}`f` solves $`u' - b u = f`. The coefficient of the trajectory operator is any $`L^\infty`
class {lean}`AL` of $`-b(s) \cdot id`. -/
theorem exists_prev_ae_eq_scalarGreenIntegral_and_trajectoryOperator_ae_eq [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ u : WeakDerivStep volume ⊤ p
        (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      ⇑(prev _ u) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] scalarGreenIntegral g f ∧
        ⇑(trajectoryOperator AL u) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] f := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  have hfp : MemLp f p volume := hf.memLp_of_hasCompactSupport hfc
  have hvp : MemLp (scalarGreenIntegral g f) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2 <|
    (eLpNorm_scalarGreenIntegral_le hgc.aemeasurable hpos hK hα hf.aestronglyMeasurable
      Fact.out).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top)
  obtain ⟨u, hu, hux⟩ := exists_trajectoryOperator_ae_eq_of_hasDerivAt hAL
    (fun s ↦ by simpa [add_comm] using hasDerivAt_scalarGreenIntegral hg hpos hK hα hf hM s)
    hvp hfp
  exact ⟨u, hux, hu⟩

/-- *$`d/ds - b` is injective.* Let {lean}`b` be continuous and essentially bounded, so that
$`-b(s) \cdot id` has an $`L^\infty` class {lean}`AL`, and let {lean}`g` be a positive solution of
$`v' = b v` with $`g s \le K \exp (-\alpha (t - s)) g t` for $`s \le t` and $`\alpha > 0`. Then on
every real Banach space {lean}`E` and for every $`1 \le p \le \infty`, $`u' = b u` has no nonzero
solution in $`W^{1,p}(\mathbb{R}, E)`: a solution is a multiple $`g \cdot x` of {lean}`g`, and
$`t \mapsto (g t)^{-1} \cdot (g t \cdot x) = x` would be integrable on $`(0, \infty)`. -/
theorem injective_trajectoryOperator_of_scalarGrowth [CompleteSpace E] (hb : Continuous b) :
    Function.Injective (trajectoryOperator (p := p) AL) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu0 ↦ norm_le_zero_iff.1 ?_
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  obtain ⟨v, hv, huv⟩ := exists_hasDerivAt_of_trajectoryOperator_eq_zero
    (hb.neg.smul continuous_const) hAL hu0
  -- The classical solution `v` is a multiple of `g`.
  have hB : Continuous fun s ↦ b s • ContinuousLinearMap.id ℝ E := hb.smul continuous_const
  have heq : v = fun s ↦ (g s / g 0) • v 0 :=
    hB.eq_of_hasDerivAt_clm_apply (fun s ↦ by simpa using hv s)
      (fun s ↦ by
        convert ((hg s).div_const (g 0)).smul_const (v 0) using 1
        rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_div_assoc])
      (t₀ := 0) (by simp [(hpos 0).ne'])
  have hvp : MemLp v p (volume.restrict (Ioi 0)) := by
    have h := (Lp.memLp (prev _ u)).ae_eq huv
    rw [Opens.coe_top, Measure.restrict_univ] at h
    exact h.restrict _
  -- So `t ↦ (g t)⁻¹ • v t` is the constant `(g 0)⁻¹ • v 0`, integrable on `(0, ∞)` only if zero.
  have hint : IntegrableOn (fun _ : ℝ ↦ (g 0)⁻¹ • v 0) (Ioi 0) := by
    refine (integrableOn_inv_smul_Ioi hgc.aemeasurable hpos hK hα hvp).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [congrFun heq t, smul_smul, ← mul_div_assoc, inv_mul_cancel₀ (hpos t).ne', one_div]
  have hv0 : v 0 = 0 := by
    rcases (integrableOn_const_iff (C := (g 0)⁻¹ • v 0)).1 hint with h | h
    · simpa [(hpos 0).ne'] using h
    · simp at h
  have hprev : prev _ u = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine huv.trans (Eventually.of_forall fun s ↦ ?_)
    rw [congrFun heq s, hv0, smul_zero, Pi.zero_apply]
  have h := norm_le_mul_norm_trajectoryOperator_of_norm_prev_le (A := AL) (C := 0) u
    (by rw [hprev, norm_zero, zero_mul])
  rwa [hu0, norm_zero, mul_zero] at h

variable [CompleteSpace E]

/-- *The a priori estimate for $`d/ds - b`.* Let {lean}`E` be a real Banach space, let {lean}`b` be
continuous and essentially bounded, so that $`-b(s) \cdot id` has an $`L^\infty` class {lean}`AL`,
and let {lean}`g` be a positive solution of $`v' = b v` with $`g s \le K \exp (-\alpha (t - s)) g t`
for $`s \le t` and $`\alpha > 0`. Then for $`1 \le p < \infty` every $`u \in W^{1,p}(\mathbb{R}, E)`
satisfies $`\|u\|_{L^p} \le 2 K / \alpha \|u' - b u\|_{L^p}`. -/
theorem norm_prev_le_mul_norm_trajectoryOperator_of_scalarGrowth (hb : Continuous b)
    (hp : p ≠ ∞)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    ‖prev _ u‖ ≤ 2 * K / α * ‖trajectoryOperator AL u‖ := by
  have hK0 : 0 ≤ 2 * K / α :=
    div_nonneg (mul_nonneg zero_le_two (zero_le_one.trans (one_le_of_scalarGrowth hpos hK))) hα.le
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  -- On smooth compactly supported paths this is the `Lᵖ` bound for the Green integral.
  refine norm_prev_le_mul_norm_trajectoryOperator_of_forall_contDiff hp hAL hK0
    (fun φ hφ hφc ↦ ?_) u
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  set f : ℝ → E := fun s ↦ deriv φ s - b s • φ s with f_def
  have hfc : Continuous f := (hφ1.continuous_deriv le_rfl).sub (hb.smul hφ1.continuous)
  have hG : scalarGreenIntegral g f = φ :=
    funext (scalarGreenIntegral_deriv_sub_eq hb hg hpos hφ1 hφc)
  have key := eLpNorm_scalarGreenIntegral_le hgc.aemeasurable hpos hK hα hfc.aestronglyMeasurable
    (p := p) Fact.out
  have hf : (fun s ↦ deriv φ s + (-b s • ContinuousLinearMap.id ℝ E) (φ s)) = f := by
    funext s
    rw [f_def, smul_apply, ContinuousLinearMap.id_apply, neg_smul,
      ← sub_eq_add_neg]
  rwa [hG, ← hf] at key

/-- *The graph-norm estimate for $`d/ds - b`.* Under the hypotheses of
{name}`TauCeti.WeakDerivStep.norm_prev_le_mul_norm_trajectoryOperator_of_scalarGrowth`, every
$`u \in W^{1,p}(\mathbb{R}, E)` satisfies
$`\|u\| \le (1 + (1 + \|AL\|) 2 K / \alpha) \|u' - b u\|_{L^p}`, where {lean}`AL` is the $`L^\infty`
class of $`-b(s) \cdot id`. -/
theorem norm_le_mul_norm_trajectoryOperator_of_scalarGrowth (hb : Continuous b) (hp : p ≠ ∞)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    ‖u‖ ≤ (1 + (1 + ‖AL‖) * (2 * K / α)) * ‖trajectoryOperator AL u‖ :=
  norm_le_mul_norm_trajectoryOperator_of_norm_prev_le u
    (norm_prev_le_mul_norm_trajectoryOperator_of_scalarGrowth hg hpos hK hα hAL hb hp u)

/-- *$`d/ds - b` is surjective.* Under the hypotheses of
{name}`TauCeti.WeakDerivStep.norm_prev_le_mul_norm_trajectoryOperator_of_scalarGrowth`, the equation
$`u' - b u = f` has a solution $`u \in W^{1,p}(\mathbb{R}, E)` for every
$`f \in L^p(\mathbb{R}, E)`.
-/
theorem surjective_trajectoryOperator_of_scalarGrowth (hb : Continuous b) (hp : p ≠ ∞) :
    Function.Surjective (trajectoryOperator (p := p) AL) :=
  surjective_trajectoryOperator_of_forall_norm_le hp
    (norm_le_mul_norm_trajectoryOperator_of_scalarGrowth hg hpos hK hα hAL hb hp) fun _ hf hfc ↦
      (exists_prev_ae_eq_scalarGreenIntegral_and_trajectoryOperator_ae_eq hg hpos hK hα hAL
        hf.continuous hfc).imp fun _ h ↦ h.2

/-- *$`d/ds - b` is bijective.* Let {lean}`E` be a real Banach space, let {lean}`b` be continuous
and essentially bounded, so that $`-b(s) \cdot id` has an $`L^\infty` class {lean}`AL`, and let
{lean}`g` be a positive solution of $`v' = b v` with $`g s \le K \exp (-\alpha (t - s)) g t` for
$`s \le t` and $`\alpha > 0`. Then for $`1 \le p < \infty` the trajectory operator
$`u \mapsto u' - b u` with coefficient {lean}`AL` is a bijection from $`W^{1,p}(\mathbb{R}, E)` onto
$`L^p(\mathbb{R}, E)`. -/
theorem bijective_trajectoryOperator_of_scalarGrowth (hb : Continuous b) (hp : p ≠ ∞) :
    Function.Bijective (trajectoryOperator (p := p) AL) :=
  ⟨injective_trajectoryOperator_of_scalarGrowth hg hpos hK hα hAL hb,
    surjective_trajectoryOperator_of_scalarGrowth hg hpos hK hα hAL hb hp⟩

/-- The density step of
{forward}`TauCeti.WeakDerivStep.prev_ae_eq_scalarGreenIntegral_of_trajectoryOperator_ae_eq`:
comparing {lean}`u` with the solution for a continuous compactly supported forcing term
{lean}`ε`-close to {lean}`f` in $`L^p` bounds the $`L^p` distance between {lean}`u` and the Green
integral of {lean}`f` by $`4 K / \alpha \varepsilon`. -/
private theorem eLpNorm_prev_sub_scalarGreenIntegral_le (hb : Continuous b) (hp : p ≠ ∞)
    {f : ℝ → E} (hfp : MemLp f p volume)
    {u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (hu : ⇑(trajectoryOperator AL u) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] f)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    eLpNorm (⇑(prev _ u) - scalarGreenIntegral g f) p volume ≤
      (ENNReal.ofReal (2 * K / α) + ENNReal.ofReal (2 * K / α)) * ε := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  have hC := norm_prev_le_mul_norm_trajectoryOperator_of_scalarGrowth hg hpos hK hα hAL hb hp
  -- On the whole line the restricted measure is `volume`.
  have hae {F G : ℝ → E} (h : F =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] G) : F =ᵐ[volume] G :=
    by simpa using h
  have hnorm {F : ℝ → E} :
      eLpNorm F p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) = eLpNorm F p volume := by simp
  set c := ENNReal.ofReal (2 * K / α)
  -- Compare with the solution `v` for a continuous compactly supported `φ` close to `f`.
  obtain ⟨φ, hφc, hfφ, hφ, hφp⟩ := hfp.exists_hasCompactSupport_eLpNorm_sub_le hp hε
  obtain ⟨v, hv, hTv⟩ :=
    exists_prev_ae_eq_scalarGreenIntegral_and_trajectoryOperator_ae_eq (p := p) hg hpos hK hα
      hAL hφ hφc
  have hTuv : eLpNorm (⇑(trajectoryOperator AL (u - v))) p volume = eLpNorm (f - φ) p volume :=
    eLpNorm_congr_ae <| by
      rw [map_sub]
      filter_upwards [hae (Lp.coeFn_sub (trajectoryOperator AL u) (trajectoryOperator AL v)),
        hae hu, hae hTv] with s hs hus hvs
      rw [hs, Pi.sub_apply, hus, hvs, Pi.sub_apply]
  -- The value part: the a priori estimate for `u - v`.
  have h₁ : eLpNorm (⇑(prev _ (u - v))) p volume ≤ c * ε := by
    rw [← hnorm, ← Lp.eNorm_def, ← ofReal_norm]
    calc ENNReal.ofReal ‖prev _ (u - v)‖
        ≤ ENNReal.ofReal (2 * K / α * ‖trajectoryOperator AL (u - v)‖) :=
          ENNReal.ofReal_le_ofReal (hC (u - v))
      _ = c * eLpNorm (f - φ) p volume := by
        rw [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm, Lp.eNorm_def, hnorm,
          hTuv]
      _ ≤ c * ε := by gcongr
  -- The forcing part: the Green integral is Lipschitz on `Lᵖ`.
  have h₂ : eLpNorm (scalarGreenIntegral g φ - scalarGreenIntegral g f) p volume ≤ c * ε :=
    (eLpNorm_scalarGreenIntegral_sub_le hgc.aemeasurable hpos hK hα hφp hfp).trans
      (by rw [eLpNorm_sub_comm]; gcongr)
  have hsplit : ⇑(prev _ u) - scalarGreenIntegral g f =ᵐ[volume]
      ⇑(prev _ (u - v)) + (scalarGreenIntegral g φ - scalarGreenIntegral g f) := by
    filter_upwards [hae (Lp.coeFn_sub (prev _ u) (prev _ v)), hae hv] with s hs hvs
    rw [Pi.sub_apply, Pi.add_apply, prev_sub, hs, Pi.sub_apply, hvs, Pi.sub_apply]
    abel
  calc eLpNorm (⇑(prev _ u) - scalarGreenIntegral g f) p volume
      = eLpNorm (⇑(prev _ (u - v)) + (scalarGreenIntegral g φ - scalarGreenIntegral g f))
          p volume :=
        eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm (⇑(prev _ (u - v))) p volume +
          eLpNorm (scalarGreenIntegral g φ - scalarGreenIntegral g f) p volume :=
        eLpNorm_add_le Fact.out
    _ ≤ c * ε + c * ε := add_le_add h₁ h₂
    _ = (c + c) * ε := (add_mul _ _ _).symm

/-- *The inverse of $`d/ds - b` is the Green integral.* Under the hypotheses of
{name}`TauCeti.WeakDerivStep.bijective_trajectoryOperator_of_scalarGrowth`, if
$`u \in W^{1,p}(\mathbb{R}, E)` solves $`u' - b u = f`, then $`u s = -g s \int_{t > s} f t / g t dt`
for almost every $`s`. The forcing term {lean}`f` is any representative of an element of
$`L^p(\mathbb{R}, E)`: the formula holds for continuous compactly supported {lean}`f` by
construction, and extends to all of $`L^p` by density, since both sides are bounded in {lean}`f`. -/
theorem prev_ae_eq_scalarGreenIntegral_of_trajectoryOperator_ae_eq (hb : Continuous b)
    (hp : p ≠ ∞) {f : ℝ → E}
    {u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (hu : ⇑(trajectoryOperator AL u) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] f) :
    ⇑(prev _ u) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] scalarGreenIntegral g f := by
  have hfp : MemLp f p volume := by
    have h := (Lp.memLp (trajectoryOperator AL u)).ae_eq hu
    rwa [Opens.coe_top, Measure.restrict_univ] at h
  -- Letting `ε → 0`, the `Lᵖ` distance between `u` and the Green integral of `f` vanishes.
  have hzero : eLpNorm (⇑(prev _ u) - scalarGreenIntegral g f) p volume = 0 :=
    ENNReal.eq_zero_of_forall_le_mul
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) fun _ hε ↦
        eLpNorm_prev_sub_scalarGreenIntegral_le hg hpos hK hα hAL hb hp hfp hu hε
  exact ae_restrict_of_ae ((sub_ae_eq_zero _ _).1
    ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 hzero))

end Growth

end TauCeti.WeakDerivStep
