/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Complex.IsolatedZero
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# The open-mapping degree

The local mapping theorem: near a point $`z_0` at which $`f - f z_0` vanishes to order $`n`, every
value $`w` close enough to $`f z_0` is attained exactly $`n` times, counted with multiplicity.

This strengthens the open mapping theorem quantitatively. That theorem says the image of an open set
is open — every nearby value is attained _at least_ once. The degree says how many times: exactly
$`n`, so $`f` is locally an $`n`-to-one branched cover, behaving like $`z \mapsto z^n` up to a
change of coordinates. Nothing here is derived from Mathlib's
{name (scope := "Mathlib.Analysis.Complex.OpenMapping")}`Complex.AnalyticOnNhd.is_constant_or_isOpenMap`;
the relationship is one of strength, not dependency.

The proof is a Rouché comparison. On a circle small enough that $`z_0` is the only solution of
$`f z = f z_0` inside, $`\|f - f z_0\|` attains a positive minimum $`\delta`; for
$`\|w - f z_0\| < \delta` the difference $`(f - f z_0) - (f - w) = w - f z_0` is smaller than
$`\|f - f z_0\|` there, so Rouché equates the zero counts of $`f - w` and $`f - f z_0` inside. The
latter count collapses to the single order at $`z_0`, because $`z_0` is its only zero in the disc.

Adding the hypothesis that $`f'` is zero-free on the punctured disc upgrades the count with
multiplicity to the sharper classical statement: for $`w \ne f z_0` the $`n` solutions are
_distinct_ and each is a _simple_ zero of $`f - w`.

That refinement yields the *local injectivity criterion*: an analytic function is injective on some
neighbourhood of $`z_0` exactly when $`\operatorname{deriv}(f, z_0) \ne 0`. The forward direction is
proved here — a critical point makes the degree at least $`2`, so a nearby value is attained twice —
and needs no non-constancy hypothesis, since a function constant near $`z_0` is not injective there
either. The converse is Mathlib's inverse function theorem
({name}`HasStrictDerivAt.eventually_left_inverse`), consumed rather than reproved.

## Main results

* {forward}`TauCeti.localDegree` — the count form, with the radius supplied by the caller.
* {forward}`TauCeti.localDegree_card` — the distinct-and-simple form.
* {forward}`TauCeti.exists_localDegree` — the textbook form: for $`f` analytic at $`z_0`, suitable
  radii exist; the degree count is meaningful when $`z_0` is an isolated solution of $`f z = f z_0`.
* {forward}`TauCeti.not_injOn_of_deriv_eq_zero` — a critical point destroys injectivity on _every_
  neighbourhood of $`z_0`.
* {forward}`TauCeti.exists_injOn_nhds_iff_deriv_ne_zero` — the local injectivity criterion.
* {forward}`TauCeti.deriv_ne_zero_of_injOn` — the derivative of a holomorphic injection of
  an open set vanishes nowhere on it.

## References

* L. Ahlfors, _Complex Analysis_, Ch. 4 §3.
* J. B. Conway, _Functions of One Complex Variable I_ (GTM 11), Ch. IV §7.
-/

public section

open Complex Metric Filter Topology

namespace TauCeti

/-- If {lean}`z₀` is the only zero of {lean}`f` in the open disc, the total zero count collapses to
the order of vanishing at {lean}`z₀`. -/
private lemma count_eq_single {f : ℂ → ℂ} {c z₀ : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hz₀ : z₀ ∈ ball c R)
    (hone : ∀ z ∈ ball c R, z ≠ z₀ → f z ≠ 0) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) = analyticOrderNatAt f z₀ := by
  classical
  have hsub : (({z₀} : Finset ℂ) : Set ℂ) ⊆ ball c R := by simpa using hz₀
  have h1 : ball c R ∩ Function.support (fun z => analyticOrderNatAt f z)
      ⊆ (({z₀} : Finset ℂ) : Set ℂ) := by
    rintro z ⟨hzb, hzs⟩
    simp only [Function.mem_support, ne_eq] at hzs
    by_contra hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hne
    exact hzs (by
      simp [analyticOrderNatAt,
        (hf z (ball_subset_closedBall hzb)).analyticOrderAt_eq_zero.2 (hone z hzb hne)])
  rw [finsum_mem_eq_sum_of_subset _ h1 hsub, Finset.sum_singleton]

/-- *The open-mapping degree*, count form. If {lean}`f` is holomorphic on the closed disc
$`C(z_0, r)` and {lean}`z₀` is the only solution there of $`f z = f z_0`, then every $`w` close
enough to {lean}`f z₀` is attained in the open disc exactly as often as {lean}`f z₀` is — that is,
{name}`analyticOrderNatAt` of $`f - f z_0` at {lean}`z₀` times, counted with multiplicity. -/
theorem localDegree {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ r))
    (hisol : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → f z ≠ f z₀) :
    ∃ δ > 0, ∀ w : ℂ, ‖w - f z₀‖ < δ →
      (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (fun ζ => f ζ - w) z)
        = analyticOrderNatAt (fun ζ => f ζ - f z₀) z₀ := by
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_of_mem_sphere (f := fun ζ => f ζ - f z₀)
    ((hf.continuousOn.mono sphere_subset_closedBall).sub continuousOn_const)
    fun z hz => sub_ne_zero.mpr
      (hisol z (sphere_subset_closedBall hz) (Metric.ne_of_mem_sphere hz hr.ne'))
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hA0 : AnalyticOnNhd ℂ (fun ζ => f ζ - f z₀) (closedBall z₀ r) :=
    hf.sub analyticOnNhd_const
  have hAw : AnalyticOnNhd ℂ (fun ζ => f ζ - w) (closedBall z₀ r) :=
    hf.sub analyticOnNhd_const
  have hs : ∀ z ∈ sphere z₀ r, ‖(f z - f z₀) - (f z - w)‖ < ‖f z - f z₀‖ := by
    intro z hz
    have he : (f z - f z₀) - (f z - w) = w - f z₀ := by ring
    rw [he]
    exact lt_of_lt_of_le hw (hδle z hz)
  refine (rouche hA0 hAw hs).symm.trans
    (count_eq_single hA0 (mem_ball_self hr) (fun z hz hzn => ?_))
  exact sub_ne_zero.mpr (hisol z (ball_subset_closedBall hz) hzn)

/-- When every zero in the disc is simple, the count with multiplicity is the number of _distinct_
zeros. -/
private lemma count_eq_ncard {A : ℂ → ℂ} {c : ℂ} {R : ℝ} (hA : AnalyticOnNhd ℂ A (closedBall c R))
    (hsimple : ∀ z ∈ ball c R, A z = 0 → analyticOrderNatAt A z = 1) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt A z) = {z ∈ ball c R | A z = 0}.ncard := by
  have hAb : AnalyticOnNhd ℂ A (ball c R) := hA.mono ball_subset_closedBall
  -- on the disc the summand is `1` exactly at the zeros and `0` elsewhere
  have hsupp : ball c R ∩ Function.support (fun z => analyticOrderNatAt A z)
      = {z ∈ ball c R | A z = 0} := by
    ext z
    constructor
    · rintro ⟨hzb, hzs⟩
      refine ⟨hzb, ?_⟩
      by_contra h
      exact hzs (by
        simp [analyticOrderNatAt, (hAb z hzb).analyticOrderAt_eq_zero.2 h])
    · rintro ⟨hzb, hz0⟩
      exact ⟨hzb, by simp [Function.mem_support, hsimple z hzb hz0]⟩
  rw [← finsum_mem_inter_support, hsupp,
    finsum_mem_congr rfl (fun z (hz : z ∈ {z ∈ ball c R | A z = 0}) => hsimple z hz.1 hz.2)]
  exact finsum_one

/-- The fiber counted by {name}`count_eq_ncard` is finite, which is what makes its cardinality
statement mean "exactly this many preimages". -/
private lemma zeros_finite {A : ℂ → ℂ} {c : ℂ} {R : ℝ} (hA : AnalyticOnNhd ℂ A (closedBall c R))
    (hsimple : ∀ z ∈ ball c R, A z = 0 → analyticOrderNatAt A z = 1) :
    {z ∈ ball c R | A z = 0}.Finite := by
  refine Set.Finite.subset (MeromorphicOn.divisor_ball_support_finite hA.meromorphicOn)
    (fun z hz => ?_)
  obtain ⟨hzb, hz0⟩ := hz
  have hAb : AnalyticOnNhd ℂ A (ball c R) := hA.mono ball_subset_closedBall
  have h1 : analyticOrderNatAt A z = 1 := hsimple z hzb hz0
  have hord : analyticOrderAt A z = 1 := by
    cases h : analyticOrderAt A z with
    | top => simp [analyticOrderNatAt, h] at h1
    | coe n =>
        simp only [analyticOrderNatAt, h, ENat.toNat_natCast] at h1
        simp [h1]
  simp [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hAb hzb, hord]

/-- *The open-mapping degree*, distinct-and-simple form. Under the additional hypothesis that $`f'`
is zero-free on the punctured disc, every $`w \ne f z_0` close enough to {lean}`f z₀` has exactly
$`n` _distinct_ preimages in the open disc, each of them a simple zero of $`f - w`. -/
theorem localDegree_card {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ r))
    (hisol : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → f z ≠ f z₀)
    (hderiv : ∀ z ∈ ball z₀ r, z ≠ z₀ → deriv f z ≠ 0) :
    ∃ δ > 0, ∀ w : ℂ, w ≠ f z₀ → ‖w - f z₀‖ < δ →
      {z ∈ ball z₀ r | f z = w}.Finite ∧
        {z ∈ ball z₀ r | f z = w}.ncard = analyticOrderNatAt (fun ζ => f ζ - f z₀) z₀ ∧
        ∀ z ∈ ball z₀ r, f z = w → analyticOrderNatAt (fun ζ => f ζ - w) z = 1 := by
  obtain ⟨δ, hδ, hcount⟩ := localDegree hr hf hisol
  refine ⟨δ, hδ, fun w hw hwδ => ?_⟩
  have hA : AnalyticOnNhd ℂ (fun ζ => f ζ - w) (closedBall z₀ r) := hf.sub analyticOnNhd_const
  have hsimple : ∀ z ∈ ball z₀ r, f z - w = 0 → analyticOrderNatAt (fun ζ => f ζ - w) z = 1 := by
    intro z hz hz0
    have hzne : z ≠ z₀ := by
      rintro rfl
      exact hw (sub_eq_zero.mp hz0).symm
    have hd : deriv (fun ζ => f ζ - w) z ≠ 0 := by
      rw [deriv_sub_const]
      exact hderiv z hz hzne
    simp [analyticOrderNatAt,
      (hA z (ball_subset_closedBall hz)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz0 hd]
  have hset : {z ∈ ball z₀ r | (fun ζ => f ζ - w) z = 0} = {z ∈ ball z₀ r | f z = w} := by
    ext z
    simp [sub_eq_zero]
  refine ⟨hset ▸ zeros_finite hA hsimple, ?_,
    fun z hz hfz => hsimple z hz (by rw [hfz, sub_self])⟩
  rw [← hcount w hwδ, count_eq_ncard hA hsimple, hset]

/-- *The open-mapping degree*, textbook form. If {lean}`f` is analytic at {lean}`z₀`, then there are
radii $`r` and $`\delta` such that, for every $`w` with $`\|w - f z_0\| < \delta`, the sum of the
orders of $`f - w` over $`\operatorname{ball}(z_0, r)` equals the order of $`f - f z_0` at
{lean}`z₀`. If {lean}`z₀` is an isolated solution of $`f z = f z_0` — equivalently, {lean}`f` is not
constant near {lean}`z₀` — then {name}`localDegree` applies and this is the degree count; if
{lean}`f` is constant near {lean}`z₀`, every order involved is $`0` by convention. -/
theorem exists_localDegree {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    ∃ r > 0, AnalyticOnNhd ℂ f (closedBall z₀ r) ∧
      ∃ δ > 0, ∀ w : ℂ, ‖w - f z₀‖ < δ →
        (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (fun ζ => f ζ - w) z)
          = analyticOrderNatAt (fun ζ => f ζ - f z₀) z₀ := by
  by_cases hisol : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ f z₀
  swap
  · -- `f` is constant near `z₀`, so all the orders vanish by convention.
    have hc : ∀ᶠ z in 𝓝 z₀, f z = f z₀ :=
      (hf.eventually_eq_or_eventually_ne analyticAt_const).resolve_right hisol
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hc
    have hev (w z : ℂ) (hz : z ∈ ball z₀ ε) :
        (fun ζ => f ζ - w) =ᶠ[𝓝 z] fun _ => f z₀ - w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      simp [hball (mem_ball.mp hζ)]
    have hord (w z : ℂ) (hz : z ∈ ball z₀ ε) : analyticOrderNatAt (fun ζ => f ζ - w) z = 0 := by
      by_cases h0 : f z₀ - w = 0
      · have : analyticOrderAt (fun ζ => f ζ - w) z = ⊤ :=
          analyticOrderAt_eq_top.2 ((hev w z hz).mono fun ζ h ↦ by simp [h, h0])
        simp [analyticOrderNatAt, this]
      · have : analyticOrderAt (fun ζ => f ζ - w) z = 0 :=
          (analyticAt_const.congr (hev w z hz).symm).analyticOrderAt_eq_zero.2
            (by simpa [(hev w z hz).self_of_nhds] using h0)
        simp [analyticOrderNatAt, this]
    refine ⟨ε / 2, half_pos hε, fun z hz ↦ ?_, 1, one_pos, fun w _ ↦ ?_⟩
    · have hz' : z ∈ ball z₀ ε := lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hε)
      exact analyticAt_const.congr (by
        filter_upwards [isOpen_ball.mem_nhds hz'] with ζ hζ using
          (hball (mem_ball.mp hζ)).symm)
    · rw [hord (f z₀) z₀ (mem_ball_self hε)]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun z hz ↦
        hord w z (ball_subset_ball (half_le_self hε.le) hz)
  obtain ⟨ε₁, hε₁, hA₁⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨ε₂, hε₂, hI₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hisol)
  refine ⟨min (ε₁ / 2) (ε₂ / 2), lt_min (by linarith) (by linarith), fun z hz => ?_, ?_⟩
  · exact hA₁ (lt_of_le_of_lt (mem_closedBall.mp hz)
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  · refine localDegree (lt_min (by linarith) (by linarith)) (fun z hz => ?_) (fun z hz hzn => ?_)
    · exact hA₁ (lt_of_le_of_lt (mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    · refine hI₂ (lt_of_le_of_lt (mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))) ?_
      simpa using hzn

/-- Non-injectivity on a disc that has already been chosen small enough for the fiber of
{lean}`f z₀` to be a singleton and for $`f'` to be zero-free off {lean}`z₀`. The public statement
{forward}`not_injOn_of_deriv_eq_zero` produces such a disc from analyticity alone; this is the step
that uses the degree. -/
private lemma not_injOn_ball_of_deriv_eq_zero {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ r))
    (hisol : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → f z ≠ f z₀)
    (hderiv : ∀ z ∈ ball z₀ r, z ≠ z₀ → deriv f z ≠ 0)
    (hd₀ : deriv f z₀ = 0) :
    ¬ Set.InjOn f (ball z₀ r) := by
  obtain ⟨δ, hδ, hcard⟩ := localDegree_card hr hf hisol hderiv
  -- the degree is at least two: both `f - f z₀` and its derivative vanish at `z₀`
  have hA : AnalyticAt ℂ (fun ζ => f ζ - f z₀) z₀ :=
    (hf.sub analyticOnNhd_const) z₀ (mem_closedBall_self hr.le)
  have htop : analyticOrderAt (fun ζ => f ζ - f z₀) z₀ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_forall_ne_zero hr fun z hz hzn =>
      sub_ne_zero.mpr (hisol z (ball_subset_closedBall hz) hzn)
  have h2 : 2 ≤ analyticOrderNatAt (fun ζ => f ζ - f z₀) z₀ := by
    have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun ζ => f ζ - f z₀) z₀ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
      intro i hi
      interval_cases i
      · simp
      · simpa [iteratedDeriv_one, deriv_sub_const] using hd₀
    simpa [analyticOrderNatAt] using (ENat.toNat_le_toNat hle htop)
  -- a value just off `f z₀` therefore has two distinct preimages
  set w : ℂ := f z₀ + (δ / 2 : ℝ) with hw_def
  have hwne : w ≠ f z₀ := by
    simp [hw_def, ne_eq, add_eq_left, Complex.ofReal_eq_zero]
    linarith
  have hwlt : ‖w - f z₀‖ < δ := by
    simp only [hw_def, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0:ℝ) < δ / 2)]
    linarith
  obtain ⟨hfin, hncard, _⟩ := hcard w hwne hwlt
  have hnontriv : {z ∈ ball z₀ r | f z = w}.Nontrivial := by
    have hgt : 1 < {z ∈ ball z₀ r | f z = w}.ncard := by rw [hncard]; omega
    have := hfin.to_subtype
    exact Set.one_lt_ncard_iff_nontrivial.mp hgt
  obtain ⟨a, ha, b, hb, hab⟩ := hnontriv
  exact fun hinj => hab (hinj ha.1 hb.1 (ha.2.trans hb.2.symm))

/-- *Local injectivity fails at a critical point.* An analytic function whose derivative vanishes
at {lean}`z₀` is not injective on _any_ neighbourhood of {lean}`z₀`.

No non-constancy hypothesis is needed: if {lean}`f` is constant near {lean}`z₀` the conclusion is
immediate, and otherwise $`f - f z_0` vanishes at {lean}`z₀` to finite order $`n`, which
{lean}`deriv f z₀ = 0` forces to be at least $`2`, so {name}`localDegree_card` produces two distinct
preimages of a nearby value. -/
theorem not_injOn_of_deriv_eq_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hd₀ : deriv f z₀ = 0)
    {V : Set ℂ} (hV : V ∈ 𝓝 z₀) :
    ¬ Set.InjOn f V := by
  intro hinj
  have hz₀V : z₀ ∈ V := mem_of_mem_nhds hV
  rcases (hf.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero with hconst | hisol
  · -- `f` is constant near `z₀`, so it repeats the value `f z₀` at a nearby point
    have hpunct : ∀ᶠ z in 𝓝[≠] z₀, z ∈ V ∧ z ≠ z₀ ∧ f z = f z₀ := by
      filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin, nhdsWithin_le_nhds hconst]
        with z h1 h2 h3
      exact ⟨h1, by simpa using h2, by simpa [sub_eq_zero] using h3⟩
    obtain ⟨a, haV, hane, haeq⟩ := hpunct.exists
    exact hane (hinj haV hz₀V haeq)
  · -- `f` is non-constant near `z₀`; find a disc inside `V` where the degree argument applies
    obtain ⟨r, hrV, ⟨hfr, hisolr, hderivr⟩, hr⟩ :=
      (((eventually_closedBall_subset hV).filter_mono nhdsWithin_le_nhds).and
        ((hf.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero
          (hisol.mono fun _ h => sub_ne_zero.mp h)).and
          self_mem_nhdsWithin)).exists
    exact not_injOn_ball_of_deriv_eq_zero hr hfr hisolr hderivr hd₀
      (hinj.mono (ball_subset_closedBall.trans hrV))

/-- *The local injectivity criterion.* An analytic function is injective on some neighbourhood of
{lean}`z₀` exactly when its derivative there is nonzero.

The forward direction is {name}`not_injOn_of_deriv_eq_zero`; the reverse is Mathlib's inverse
function theorem, consumed rather than reproved. -/
theorem exists_injOn_nhds_iff_deriv_ne_zero {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    (∃ V ∈ 𝓝 z₀, Set.InjOn f V) ↔ deriv f z₀ ≠ 0 := by
  constructor
  · rintro ⟨V, hV, hinj⟩ hd₀
    exact not_injOn_of_deriv_eq_zero hf hd₀ hV hinj
  · intro hd₀
    obtain ⟨W, hW, hWeq⟩ :=
      Filter.eventually_iff_exists_mem.mp (hf.hasStrictDerivAt.eventually_left_inverse hd₀)
    exact ⟨W, hW, fun a ha b hb hab => by rw [← hWeq a ha, ← hWeq b hb, hab]⟩

/-- *The derivative of a holomorphic injection of an open set vanishes nowhere on it.* The pointwise
form of {name}`TauCeti.exists_injOn_nhds_iff_deriv_ne_zero`: injectivity on the open set is
injectivity on a neighbourhood of each of its points. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : Set.InjOn f U) {z : ℂ}
    (hz : z ∈ U) :
    deriv f z ≠ 0 :=
  (exists_injOn_nhds_iff_deriv_ne_zero (hf.analyticAt (hU.mem_nhds hz))).mp
    ⟨U, hU.mem_nhds hz, hinj⟩

end TauCeti
