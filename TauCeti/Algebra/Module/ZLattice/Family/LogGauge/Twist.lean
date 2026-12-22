/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.Regluing
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the lattice vector of a logarithmic gauge

Let $`P`, a map from $`D_t` to the $`\mathbb{Z}`-linear maps from $`\Lambda` to $`E`, be a family of
periods over the disc $`D_t` of radius $`r^m`, with family of tori $`Y = (D_t \times E)/\Lambda`,
and let $`X` be its pullback along $`z \mapsto z^m`. A pure translation of order dividing $`m` on
$`X` determines its lattice vector $`l : \Lambda` only modulo $`m\Lambda`: another vector lift of
the translation changes $`l` by an element of $`m\Lambda`
({name (scope := "TauCeti.Algebra.Module.ZLattice.Family.Normalization")}`TauCeti.eq_add_nsmul_of_birkhoffSum_eq_period`).
This file compares the constructions of the logarithmic transform for $`l` and for
$`l + m \cdot \mu`.

The normalized pure translation actions of $`l` and of $`l + m \cdot \mu` on $`X` are equal
({forward}`TauCeti.logTranslationMulAction_add_nsmul`): the rotation by $`\zeta` translates by
$`\frac{\log \zeta}{2\pi i} \cdot P(z^m)(l + m \cdot \mu)`, which differs from the translation for
$`l` by $`\frac{m \log \zeta}{2\pi i} \cdot P(z^m)(\mu)`, an integer multiple of a period since
$`\zeta^m = 1`. So the cyclic quotient $`Q = X / C_m`, its freeness and its atlas do not depend on
the representative of $`l` modulo $`m\Lambda`.

The logarithmic gauges $`Q^* \simeq Y^*` of $`l` and $`l + m \cdot \mu` do depend on it. They differ
by the _logarithmic twist_ {forward}`TauCeti.torusFamilyLogTwist`,
$`\tau_{\mu}[t, e] = [t, e - \frac{\log t}{2\pi i} \cdot P(t)(\mu)]`, a fibre-preserving bijection
of $`Y` over $`D_t` which over $`t \ne 0` does not depend on the branch of the logarithm
({forward}`TauCeti.torusFamilyLogTwist_mk_of_exp_eq`). It need not be continuous across the central
fibre, since $`\log t` is unbounded as $`t \to 0`; its regularity is proved only on the punctured
family $`Y^*` (see below). The gauge of $`l + m \cdot \mu` is the gauge of $`l` followed by
$`\tau_{\mu}` ({forward}`TauCeti.torusFamilyLogGauge_add_nsmul`,
{forward}`TauCeti.torusFamilyLogGaugeEquiv_add_nsmul_mk`), since $`m \log z` is a logarithm of
$`t = z^m`. The twists form an action of $`\Lambda` on $`Y`
({forward}`TauCeti.torusFamilyLogTwist_trans`, {forward}`TauCeti.torusFamilyLogTwist_symm`), and for
$`C^n` periods each restricts to a $`C^n` diffeomorphism of the punctured family $`Y^*`
({forward}`TauCeti.torusFamilyLogTwistDiffeomorph`), a biholomorphism for holomorphic periods.
Accordingly, on the class of a point $`(z, e)` with $`z \ne 0`, the regluing map of the logarithmic
transform built from $`l + m \cdot \mu` is $`\iota \circ \tau_{\mu}` applied to the logarithmic
gauge of $`l` ({forward}`TauCeti.coe_torusFamilyLogTransformPartialDiffeomorph_add_nsmul_mk`).

## Main definitions

* {forward}`TauCeti.torusFamilyLogTwist`: the logarithmic twist
  $`[t, e] \mapsto [t, e - \frac{\log t}{2\pi i} \cdot P(t)(\mu)]`.
* {forward}`TauCeti.torusFamilyLogTwistDiffeomorph`: the logarithmic twist as a $`C^n`
  diffeomorphism of the punctured family.

## Main results

* {forward}`TauCeti.logTranslationMulAction_add_nsmul`: the normalized actions of $`l` and
  $`l + m \cdot \mu` agree.
* {forward}`TauCeti.torusFamilyLogGauge_add_nsmul`,
  {forward}`TauCeti.torusFamilyLogGaugeEquiv_add_nsmul_mk`: the logarithmic gauges of $`l` and
  $`l + m \cdot \mu` differ by the twist $`\tau_{\mu}`.
* {forward}`TauCeti.coe_torusFamilyLogTransformPartialDiffeomorph_add_nsmul_mk`: away from the
  central fibre, the regluing map of the logarithmic transform for $`l + m \cdot \mu` is
  $`\iota \circ \tau_{\mu}` applied to the logarithmic gauge of $`l`.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, _Compact Complex Surfaces_, second
  edition, Springer (2004), Chapter V, section _Logarithmic transformations_.
-/

public section

open MulAction Complex Function TopologicalSpace
open scoped Manifold ContDiff Real

namespace TauCeti

section Twist

variable {s : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E] [Module ℂ E]
  (P : Metric.ball (0 : ℂ) s → Λ →ₗ[ℤ] E)

/-- *The logarithmic twist* by $`\mu : \Lambda` of a family of tori over a disc:
$`[t, e] \mapsto [t, e - \frac{\log t}{2\pi i} \cdot P(t)(\mu)]`. It is the translation gauge
{name}`TauCeti.torusFamilyGauge` by $`-\frac{\log t}{2\pi i} \cdot P(t)(\mu)`, so a fibre-preserving
bijection over the disc. Over $`t \ne 0` it may be computed with any logarithm of $`t`
({forward}`TauCeti.torusFamilyLogTwist_mk_of_exp_eq`); over $`t = 0` it uses {lean}`log 0 = 0`, so
it need not be continuous across the central fibre. Its regularity is proved only on the punctured
family ({forward}`TauCeti.torusFamilyLogTwistDiffeomorph`). -/
noncomputable def torusFamilyLogTwist (μ : Λ) :
    letI := periodAddAction P
    AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) ≃
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) :=
  torusFamilyGauge P fun t ↦ -((log (t : ℂ) / (2 * π * I)) • P t μ)

/-- The logarithmic twist by {lean}`μ` is the translation gauge by
$`-\frac{\log t}{2\pi i} \cdot P(t)(\mu)`, so the API of {name}`TauCeti.torusFamilyGauge` applies to
it. -/
theorem torusFamilyLogTwist_eq_torusFamilyGauge (μ : Λ) :
    torusFamilyLogTwist P μ = torusFamilyGauge P fun t ↦ -((log (t : ℂ) / (2 * π * I)) • P t μ) :=
  (rfl)

/-- The logarithmic twist on representatives, with the principal logarithm. -/
@[simp] theorem torusFamilyLogTwist_mk (μ : Λ) (t : Metric.ball (0 : ℂ) s) (e : E) :
    letI := periodAddAction P
    torusFamilyLogTwist P μ (Quotient.mk _ (t, e)) =
      Quotient.mk _ (t, e - (log (t : ℂ) / (2 * π * I)) • P t μ) := by
  rw [torusFamilyLogTwist_eq_torusFamilyGauge, torusFamilyGauge_mk, sub_eq_add_neg, add_comm e]

/-- *Independence of the branch.* Over $`t \ne 0` the logarithmic twist may be computed with any
logarithm {lean}`L` of {lean}`t`: replacing {lean}`L` by $`L + 2\pi i k` changes the representative
by the period $`-k \cdot P t \mu`. -/
theorem torusFamilyLogTwist_mk_of_exp_eq (μ : Λ) {t : Metric.ball (0 : ℂ) s} {L : ℂ}
    (hL : exp L = (t : ℂ)) (e : E) :
    letI := periodAddAction P
    torusFamilyLogTwist P μ (Quotient.mk _ (t, e)) =
      Quotient.mk _ (t, e - (L / (2 * π * I)) • P t μ) := by
  rw [torusFamilyLogTwist_mk]
  exact torusFamily_mk_sub_smul_eq_of_exp_eq μ P ((exp_log (hL ▸ exp_ne_zero L)).trans hL.symm) t e

/-- The logarithmic twist lies over the identity of the disc. -/
@[simp] theorem torusFamilyProjection_torusFamilyLogTwist (μ : Λ)
    (y : letI := periodAddAction P
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)) :
    torusFamilyProjection P (torusFamilyLogTwist P μ y) = torusFamilyProjection P y :=
  torusFamilyProjection_gauge _ _ y

/-- The twist by $`0` is the identity. -/
@[simp] theorem torusFamilyLogTwist_zero : torusFamilyLogTwist P 0 = Equiv.refl _ := by
  simp only [torusFamilyLogTwist_eq_torusFamilyGauge, map_zero, smul_zero, neg_zero]
  exact torusFamilyGauge_zero P

/-- Successive logarithmic twists add their lattice vectors. -/
@[simp] theorem torusFamilyLogTwist_trans (μ ν : Λ) :
    (torusFamilyLogTwist P μ).trans (torusFamilyLogTwist P ν) = torusFamilyLogTwist P (μ + ν) := by
  rw [torusFamilyLogTwist_eq_torusFamilyGauge, torusFamilyLogTwist_eq_torusFamilyGauge,
    torusFamilyGauge_trans, torusFamilyLogTwist_eq_torusFamilyGauge]
  congr 1
  ext t
  simp only [Pi.add_apply, map_add, smul_add, neg_add]

/-- The inverse of the twist by {lean}`μ` is the twist by $`-\mu`. -/
@[simp] theorem torusFamilyLogTwist_symm (μ : Λ) :
    (torusFamilyLogTwist P μ).symm = torusFamilyLogTwist P (-μ) := by
  rw [torusFamilyLogTwist_eq_torusFamilyGauge, torusFamilyGauge_symm,
    torusFamilyLogTwist_eq_torusFamilyGauge]
  congr 1
  ext t
  simp only [Pi.neg_apply, map_neg, smul_neg]

end Twist

section ChangeOfLatticeVector

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  [Module ℂ E] (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l μ : Λ)

/-- *The normalized action depends on {lean}`l` only modulo $`m\Lambda`.* The normalized pure
translation actions of {lean}`l` and of $`l + m \cdot \mu` on the pulled-back family are equal:
their translations by the rotation $`\zeta` differ by
$`\frac{m \log \zeta}{2\pi i} \cdot P(z^m)(\mu)`, an integer multiple of a period since
$`\zeta^m = 1`. -/
theorem logTranslationMulAction_add_nsmul :
    logTranslationMulAction P (l + m • μ) = logTranslationMulAction P l := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  refine MulAction.ext <| funext₂ fun ζ x ↦ ?_
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨z, e⟩ := p
    have hζ : exp (log ((ζ : ℂˣ) : ℂ) * m) = exp 0 := by
      rw [mul_comm, exp_natCast_mul, exp_log (ζ : ℂˣ).ne_zero, exp_zero,
        ← Units.val_pow_eq_pow_val, (_root_.mem_rootsOfUnity m _).1 ζ.property, Units.val_one]
    have h := torusFamily_mk_add_smul_eq_of_exp_eq μ (powPullbackPeriod m r P) hζ (ζ • z)
      (e + (log ((ζ : ℂˣ) : ℂ) / (2 * π * I)) • P (rootsOfUnityBall.powMap m r z) l)
    rw [zero_div, zero_smul, add_zero] at h
    refine (logTranslationMulAction_smul_mk P (l + m • μ) ζ z e).trans
      (Eq.trans ?_ ((logTranslationMulAction_smul_mk P l ζ z e).trans h.symm).symm)
    congr 2
    simp only [powPullbackPeriod_apply, rootsOfUnityBall.powMap_smul, map_add, map_nsmul]
    module

/-- *Changing the lattice vector changes the gauge by a twist.* The logarithmic gauge of
$`l + m \cdot \mu` is the logarithmic gauge of {lean}`l` followed by the logarithmic twist by
{lean}`μ`: over $`z \ne 0` the extra term $`\frac{\log z}{2\pi i} \cdot P(z^m)(m \cdot \mu)` is
$`\frac{L}{2\pi i} \cdot P(t)(\mu)` for the logarithm $`L = m \log z` of $`t = z^m`, and over
$`z = 0` all three maps are the identity on representatives, through {lean}`log 0 = 0`. -/
theorem torusFamilyLogGauge_add_nsmul
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    torusFamilyLogGauge P (l + m • μ) x = torusFamilyLogTwist P μ (torusFamilyLogGauge P l x) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨z, e⟩ := p
    rcases eq_or_ne (z : ℂ) 0 with hz | hz
    · have ht : ((rootsOfUnityBall.powMap m r z : _) : ℂ) = 0 := by
        rw [rootsOfUnityBall.coe_powMap, hz, zero_pow (NeZero.ne m)]
      simp only [torusFamilyLogGauge_mk, torusFamilyLogTwist_mk, hz, ht, log_zero, zero_div,
        zero_smul, sub_zero]
    have hL : exp (log (z : ℂ) * m) = ((rootsOfUnityBall.powMap m r z : _) : ℂ) := by
      rw [mul_comm, exp_natCast_mul, exp_log hz, rootsOfUnityBall.coe_powMap]
    rw [torusFamilyLogGauge_mk, torusFamilyLogGauge_mk, torusFamilyLogTwist_mk_of_exp_eq P μ hL]
    congr 2
    simp only [map_add, map_nsmul]
    module

variable (hr : 0 ≤ r)

/-- *Changing the lattice vector changes the gauge equivalence by a twist.* On the class of a point
over $`z \ne 0`, the logarithmic gauge $`Q^* \simeq Y^*` of $`l + m \cdot \mu` is that of {lean}`l`
followed by the logarithmic twist by {lean}`μ`. Both cyclic quotients are the quotient by the same
action ({name}`TauCeti.logTranslationMulAction_add_nsmul`). -/
theorem torusFamilyLogGaugeEquiv_add_nsmul_mk
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) (hx hx') :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    (torusFamilyLogGaugeEquiv P (l + m • μ) hr ⟨Quotient.mk _ x, hx⟩ :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) =
      torusFamilyLogTwist P μ (torusFamilyLogGaugeEquiv P l hr ⟨Quotient.mk _ x, hx'⟩) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [torusFamilyLogGaugeEquiv_mk, torusFamilyLogGaugeEquiv_mk, torusFamilyLogGauge_add_nsmul]

end ChangeOfLatticeVector

section Regularity

variable {s : ℝ} {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) s → Λ →ₗ[ℤ] E) {n : ℕ∞ω}
  (hP : ∀ l, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) n fun t ↦ P t l)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Function.Injective (P t))

/-- The logarithmic twist is $`C^n` at every point over $`t \ne 0`, hence holomorphic there for
holomorphic periods, including on the branch cut of the principal logarithm. -/
theorem contMDiffAt_torusFamilyLogTwist (μ : Λ)
    {y : letI := periodAddAction P
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)}
    (hy : ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E)) n (torusFamilyLogTwist P μ) y := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  obtain ⟨⟨t₀, e₀⟩, rfl⟩ := Quotient.exists_rep y
  have ht₀ : (t₀ : ℂ) ≠ 0 := by rwa [torusFamilyProjection_mk] at hy
  have hq := isLocalDiffeomorph_torusFamily_mk P hinj hP
  rw [← (hq (t₀, e₀)).contMDiffAt_comp_iff le_rfl]
  -- A branch centred at `t₀` is holomorphic even if `t₀` lies on the principal branch cut.
  have hLc : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ) n
      (fun p : Metric.ball (0 : ℂ) s × E ↦ log (t₀ : ℂ) + log (p.1 / t₀)) (t₀, e₀) :=
    (contDiffAt_log_add_log_div ht₀).contMDiffAt.comp_of_eq
      (contMDiff_subtypeVal_ball.comp contMDiff_fst).contMDiffAt rfl
  have hs := hq.contMDiff.contMDiffAt.comp (t₀, e₀)
    (contMDiffAt_fst.prodMk
      (contMDiffAt_snd.sub ((hLc.div_const (2 * π * I)).smul
        ((hP μ).comp contMDiff_fst).contMDiffAt)))
  apply hs.congr_of_eventuallyEq
  have hopen : IsOpen {p : Metric.ball (0 : ℂ) s × E | (p.1 : ℂ) ≠ 0} :=
    isOpen_ne_fun (continuous_subtypeVal.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds ht₀] with p hp
  exact torusFamilyLogTwist_mk_of_exp_eq P μ (exp_log_add_log_div ht₀ hp) p.2

/-- The logarithmic twist as an equivalence of the punctured family $`Y^* = \{t \ne 0\}`. -/
private noncomputable def torusFamilyLogTwistPunctured (μ : Λ) :
    letI := periodAddAction P
    {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} ≃
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
  (torusFamilyLogTwist P μ).subtypeEquiv fun y ↦ by
    rw [torusFamilyProjection_torusFamilyLogTwist]

/-- The restriction of the logarithmic twist to the punctured family is $`C^n`. -/
private theorem contMDiff_torusFamilyLogTwistPunctured (μ : Λ) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E)) n
      (torusFamilyLogTwistPunctured P μ) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let U : Opens (AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)) :=
    ⟨{y | ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0},
      isOpen_ne_fun (continuous_subtypeVal.comp (continuous_torusFamilyProjection P))
        continuous_const⟩
  let _ : ChartedSpace (ModelProd ℂ E) U := Opens.instChartedSpace U
  refine (ContMDiff.subtypeVal_comp_iff U _).1 fun y ↦ ?_
  exact (contMDiffAt_subtype_iff (U := U) (x := y)).2
    (contMDiffAt_torusFamilyLogTwist P hP hinj μ y.property)

/-- *The logarithmic twist is a diffeomorphism of the punctured family.* For a $`C^n` family of full
lattices over a disc, the logarithmic twist
$`[t, e] \mapsto [t, e - \frac{\log t}{2\pi i} \cdot P(t)(\mu)]` restricts to a $`C^n`
diffeomorphism of the punctured family $`Y^* = \{t \ne 0\}`, for its open-subset atlas, with inverse
the twist by $`-\mu`. For holomorphic periods and $`n = \omega` it is a biholomorphism over the
punctured disc. -/
noncomputable def torusFamilyLogTwistDiffeomorph (μ : Λ) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    Diffeomorph (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E))
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0}
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} n :=
  letI := periodAddAction P
  letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  letI : ChartedSpace (ModelProd ℂ E)
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
    Opens.instChartedSpace ⟨_, isOpen_ne_fun
      (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
  { toEquiv := torusFamilyLogTwistPunctured P μ
    contMDiff_toFun := contMDiff_torusFamilyLogTwistPunctured P hP hinj μ
    contMDiff_invFun := by
      convert contMDiff_torusFamilyLogTwistPunctured P hP hinj (-μ) using 1
      ext y
      exact congrArg (· y.val) (torusFamilyLogTwist_symm P μ) }

/-- The diffeomorphism is the logarithmic twist on underlying points. -/
@[simp] theorem coe_torusFamilyLogTwistDiffeomorph_apply (μ : Λ)
    (y : letI := periodAddAction P
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0}) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    (torusFamilyLogTwistDiffeomorph P hP hinj μ y :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)) =
      torusFamilyLogTwist P μ y :=
  (rfl)

/-- The inverse of the twist diffeomorphism by {lean}`μ` is the twist diffeomorphism by $`-\mu`. -/
@[simp] theorem torusFamilyLogTwistDiffeomorph_symm (μ : Λ) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    (torusFamilyLogTwistDiffeomorph P hP hinj μ).symm =
      torusFamilyLogTwistDiffeomorph P hP hinj (-μ) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let _ : ChartedSpace (ModelProd ℂ E)
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
    Opens.instChartedSpace ⟨_, isOpen_ne_fun
      (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
  refine Diffeomorph.ext fun y ↦ Subtype.ext ?_
  exact congrArg (· y.val) (torusFamilyLogTwist_symm P μ)

end Regularity

section Regluing

universe u

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l μ : Λ) (hr : 0 < r) {n : ℕ∞ω}
  (hP : ∀ l, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) n fun t ↦ P t l)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Injective (P t))
  (hfree : letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P (l + m • μ)
    IsCancelSMul (rootsOfUnity m ℂ) (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))
  {M : Type u} [TopologicalSpace M] [ChartedSpace (ModelProd ℂ E) M] [T2Space M]
  (ι : letI := periodAddAction P
    AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) → M)
  (hι : letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    IsLocalDiffeomorph (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E)) n ι)
  (hιinj : Injective ι)

/-- *The regluing map after changing the lattice vector.* On the class of a point $`(z, e)` with
$`z \ne 0`, the regluing map of the logarithmic transform built from $`l + m \cdot \mu` is
$`\iota \circ \tau_{\mu}` applied to the logarithmic gauge of {lean}`l`, where $`\tau_{\mu}` is the
logarithmic twist. The cyclic quotient it is defined on is the same for {lean}`l` and for
$`l + m \cdot \mu` ({name}`TauCeti.logTranslationMulAction_add_nsmul`). -/
theorem coe_torusFamilyLogTransformPartialDiffeomorph_add_nsmul_mk {z : rootsOfUnityBall m r}
    (hz : (z : ℂ) ≠ 0) (e : E) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P (l + m • μ)
    letI := torusFamilyCyclicQuotientChartedSpace P hP hinj (l + m • μ) hfree
    (torusFamilyLogTransformPartialDiffeomorph P (l + m • μ) hr hP hinj hfree ι hι hιinj
        (Quotient.mk _ (Quotient.mk _ (z, e))) : M) =
      ι (torusFamilyLogTwist P μ (torusFamilyLogGauge P l (Quotient.mk _ (z, e)))) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  rw [coe_torusFamilyLogTransformPartialDiffeomorph_mk P (l + m • μ) hr hP hinj hfree ι hι hιinj
    hz e, ← torusFamilyLogGauge_mk, torusFamilyLogGauge_add_nsmul]

end Regluing

end TauCeti
