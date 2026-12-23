/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.Sobolev.EvolutionSpace.MaximumPrinciple
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak maximum principle for parabolic equations in divergence form

Let $`\Omega \subseteq \mathbb{R}^n` be open and let

$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`

have bounded measurable coefficients, uniformly elliptic for almost every $`t`, under the standing
hypotheses of the parabolic Dirichlet problem
({name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`). A function
$`u \in L^2(t_0, t_1; H^1_0(\Omega))` whose image in $`H^{-1}(\Omega)` has a weak time derivative
$`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` is a *weak subsolution* of $`\partial_t u + L(t) u = f`,
$`u = 0` on $`(t_0, t_1) \times \partial\Omega`, when

$`u'(t)(v) + a_t(u(t), v) \le f(t)(v)` for every $`v \in H^1_0(\Omega)` with $`v \ge 0`, for almost
every $`t`,

where $`a_t` is the energy form of $`L(t)`; it is a weak supersolution when the reverse inequality
holds. The *weak maximum principle*
({forward}`TauCeti.PDE.nonpos_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`) says that a weak
subsolution with $`f = 0` whose continuous $`L^2(\Omega)`-valued representative $`w` satisfies
$`w(t_0) \le 0` has $`w(t) \le 0` almost everywhere in $`\Omega` for every $`t \in [t_0, t_1]`. The
*weak comparison principle*
({forward}`TauCeti.PDE.le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`) says that a weak
subsolution and a weak supersolution of the same equation with ordered initial values stay ordered.
No sign condition on $`c` and no smallness of the drift $`b` is needed, and $`\Omega` need not be
bounded or regular. A nonpositive forcing term is covered by comparison with the solution $`0`.

At a positive level the sign of $`c` matters. If $`c \ge 0` and $`k \ge 0`, a weak subsolution with
$`w(t_0) \le k` almost everywhere has $`w(t) \le k` almost everywhere for every $`t \in [t_0, t_1]`
({forward}`TauCeti.PDE.ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`), and a weak
supersolution with $`-k \le w(t_0)` has $`-k \le w(t)`
({forward}`TauCeti.PDE.ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`). Since $`u`
vanishes on the lateral boundary, this bounds $`u` above by the larger of $`0` and its supremum on
the parabolic boundary. For a weak solution the two give the $`L^{\infty}` bound
$`\|w(t)\|_{\infty} \le \|w(t_0)\|_{\infty}`
({forward}`TauCeti.PDE.ae_abs_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`). Without the sign
condition the bound fails: on $`\Omega = (0, \pi)` with $`a = 1`, $`b = 0` and $`c = -2`, the
function $`u(t, x) = e^t \sin x` solves $`\partial_t u - \partial_x^2 u - 2 u = 0` with
$`u(0) \le 1`, but $`u(t, \pi/2) = e^t > 1` for $`t > 0`.

The principle at a level allows *nonzero values on the lateral boundary*. Let
$`u \in L^2(t_0, t_1; H^1(\Omega))` have image in $`H^{-1}(\Omega)` with weak time derivative
$`u' \in L^2(t_0, t_1; H^{-1}(\Omega))`, and let $`u` be a weak subsolution, the inequality being
tested on $`v \in H^1_0(\Omega)` with $`v \ge 0` as before. If $`c \ge 0`, $`u \le k` on
$`(t_0, t_1) \times \partial\Omega` in the sense that $`(u(t) - k)^+ \in H^1_0(\Omega)` for almost
every $`t`, and $`w(t_0) \le k`, then $`w(t) \le k` for every $`t \in [t_0, t_1]`
({forward}`TauCeti.PDE.ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem`); a
weak supersolution with $`(-u(t) - k)^+ \in H^1_0(\Omega)` and $`-k \le w(t_0)` has $`-k \le w(t)`
({forward}`TauCeti.PDE.ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem`).
So a weak subsolution is bounded above by the larger of $`0` and its supremum on the parabolic
boundary, whatever its lateral boundary values. The principles for
$`u \in L^2(t_0, t_1; H^1_0(\Omega))` at a level are the case of zero lateral values.

All of these are specializations of the abstract principles in a Gelfand triple
$`V \hookrightarrow L^2(\nu) \hookrightarrow V^*` with a truncation on $`V` compatible with that of
$`L^2(\nu)` ({name}`TauCeti.HasWeakLineDerivOn.nonpos_of_gelfandDual`,
{name}`TauCeti.HasWeakLineDerivOn.le_of_gelfandDual`,
{name}`TauCeti.HasWeakLineDerivOn.ae_le_of_gelfandDual`,
{name}`TauCeti.HasWeakLineDerivOn.ae_neg_le_of_gelfandDual`), for a family of operators
$`A(t) : V \to V^*` with $`A(t)(v)((v - k)^+) \ge -\beta \|(v - k)^+\|^2_{L^2}` for some constant
$`\beta`. With lateral values the triple is
$`H^1_0(\Omega) \subseteq H^1(\Omega) \hookrightarrow L^2(\Omega)`, with the orthogonal projection
onto $`H^1_0(\Omega)` ({name}`TauCeti.HasWeakLineDerivOn.ae_le_of_gelfandDual_comp`,
{name}`TauCeti.HasWeakLineDerivOn.ae_neg_le_of_gelfandDual_comp`), and the boundary bound places the
truncation in $`H^1_0(\Omega)`.

## The argument

The abstract principles test the inequality with $`(u(t) - k)^+` and close the estimate with
Grönwall's inequality, so it remains to verify the lower bound on $`A(t)`. For the energy form,
$`a_t(u, u^+) = a_t(u^+, u^+)` ({name}`TauCeti.PDE.energyFormH1_posPart_right`), since the integrand
vanishes where $`u \le 0`, and Gårding's inequality bounds $`a_t(u^+, u^+)` below by
$`-\beta \|u^+\|^2_{L^2}`. A negative $`c` only enters through $`\beta`, which is why no sign
condition is needed at the level zero. At a level $`k > 0`,
$`a_t(u, (u - k)^+) = a_t((u - k)^+, (u - k)^+) + k \int c (u - k)^+`, and the last term is
nonnegative because $`c \ge 0` ({name}`TauCeti.PDE.energyFormH1_posPartAbove_self_le`). Gårding's
inequality holds on all of $`H^1(\Omega)`, so the same bound holds for $`u \in H^1(\Omega)`, which
is what the case of lateral values uses.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §7.1, for weak solutions of the
  parabolic Dirichlet problem.
* G. M. Lieberman, _Second Order Parabolic Differential Equations_, World Scientific, 1996,
  Chapter VI, for weak solutions of parabolic equations and their maximum principle.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace

namespace TauCeti

/-! ### Divergence-form operators on $`H^1_0(\Omega)` -/

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {t₀ t₁ lam Lam beta gamma : ℝ}

/-- The orthogonal projection onto $`H^1_0(\Omega)` fixes its elements. -/
private theorem subtypeL_orthogonalProjectionOnto_of_mem {v : W1p mu Omega 2}
    (hv : v ∈ w1p0Submodule mu Omega 2) :
    (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
      ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto v) = v := by
  rw [Submodule.subtypeL_apply, ← Submodule.starProjection_apply]
  exact Submodule.starProjection_eq_self_iff.2 hv

/-- A truncation $`(v - k)^+` of $`v \in H^1(\Omega)` below an element of $`H^1_0(\Omega)` lies in
$`H^1_0(\Omega)`, so the orthogonal projection onto $`H^1_0(\Omega)` fixes it. -/
private theorem subtypeL_orthogonalProjectionOnto_posPartAbove_of_le {k : ℝ} (hk : 0 ≤ k)
    (v : W1p mu Omega 2) (v₀ : (w1p0Submodule mu Omega 2).toSubmodule)
    (hle : W1p.value (W1p.posPartAbove (by norm_num) hk v) ≤
      W1p.value ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL v₀)) :
    (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
        ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto
          (W1p.posPartAbove (by norm_num) hk v)) =
      W1p.posPartAbove (by norm_num) hk v := by
  simp only [Submodule.subtypeL_apply] at hle
  exact subtypeL_orthogonalProjectionOnto_of_mem
    (W1p.mem_w1p0Submodule_of_nonneg_of_le (by norm_num) v₀.property
      (W1p.value_posPartAbove_nonneg_ae _ hk v) ((Lp.coeFn_le _ _).2 hle))

section StandingHypotheses

variable [DecidableEq ι]
  (ha : AEStronglyMeasurable (Function.uncurry a)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hb : AEStronglyMeasurable (Function.uncurry b)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hc : AEStronglyMeasurable (Function.uncurry c)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hell : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
  (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
  (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)

include ha hb hc hell hb_bound hc_bound

/-- Under the standing hypotheses on a nondegenerate interval, the energy forms of $`L(t)` are the
values of a family of bounded operators $`A(t) : H^1_0(\Omega) \to H^{-1}(\Omega)` satisfying the
lower bound $`-K \|u^+\|^2_{L^2} \le A(t)(u)(u^+)` of
{name}`TauCeti.HasWeakLineDerivOn.nonpos_of_gelfandDual`, where
$`K = \lambda/2 + |\gamma| + \beta^2/(2\lambda)` is the Gårding constant and $`\beta`, $`\gamma`
bound the drift and the potential. -/
private theorem exists_ae_neg_mul_le_energyFormH1_posPart (ht : t₀ < t₁) :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        -(lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) *
            ‖W1p0.valueL (W1p0.posPart (by norm_num) v)‖ ^ 2 ≤
          A t v (W1p0.posPart (by norm_num) v) := by
  -- `have` then `obtain`: destructuring the application directly times out in elaboration.
  have hA := exists_ae_apply_eq_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  obtain ⟨hlam, -, A, hA_apply⟩ := hA
  refine ⟨A, hA_apply, ?_⟩
  filter_upwards [hA_apply, ae_garding_energyFormH1 hb hc hell hb_bound hc_bound ha.prodMk_left]
    with t hAt hgt v
  -- `a_t(v, v⁺) = a_t(v⁺, v⁺)`, which Gårding's inequality bounds below.
  have hg := hgt (W1p0.posPart (by norm_num) v)
  rw [W1p0.coe_posPart, ← energyFormH1_posPart_right] at hg
  rw [hAt, W1p0.coe_posPart]
  have : 0 ≤ lam / 2 * ‖W1p0.posPart (mu := mu) (Omega := Omega) (p := 2) (by norm_num) v‖ ^ 2 :=
    by positivity
  linarith

/-- *The weak maximum principle for the parabolic Dirichlet problem.* Under the standing hypotheses
on the coefficients of {name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, let
$`u \in L^2(t_0, t_1; H^1_0(\Omega))` have weak time derivative
$`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` and be a weak subsolution of $`\partial_t u + L(t) u = 0`:
$`u'(t)(v) + a_t(u(t), v) \le 0` for every $`v \in H^1_0(\Omega)` with $`v \ge 0`, for almost every
{lean}`t`. If the continuous $`L^2(\Omega)`-valued representative {lean}`w` of {lean}`u` satisfies
$`w(t_0) \le 0`, then $`w(t) \le 0` for every $`t \in [t_0, t_1]`. No sign condition on {lean}`c` is
needed. -/
theorem nonpos_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) ≤ 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w) (h₀ : w t₀ ≤ 0)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    w t ≤ 0 := by
  rcases le_or_gt t₁ t₀ with h10 | h01
  · rw [le_antisymm (ht.2.trans h10) ht.1]
    exact h₀
  obtain ⟨A, hA_apply, hA⟩ :=
    exists_ae_neg_mul_le_energyFormH1_posPart ha hb hc hell hb_bound hc_bound h01
  refine h.nonpos_of_gelfandDual (W1p0.continuous_posPart _) (W1p0.norm_posPart_le _)
    (W1p0.valueL_posPart _) hu hu' hA ?_ hw hae h₀ ht
  filter_upwards [hsub, hA_apply] with r hsubr hAr v hv
  rw [hAr (u r) v]
  exact hsubr v hv

/-- *The weak comparison principle for the parabolic Dirichlet problem.* Under the standing
hypotheses on the coefficients of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, let
$`u_1, u_2 \in L^2(t_0, t_1; H^1_0(\Omega))` have weak time derivatives
$`u_1', u_2' \in L^2(t_0, t_1; H^{-1}(\Omega))`, with {lean}`u₁` a weak subsolution and {lean}`u₂` a
weak supersolution of $`\partial_t u + L(t) u = f`: for almost every {lean}`t` and every
$`v \in H^1_0(\Omega)` with $`v \ge 0`,

$`u_1'(t)(v) + a_t(u_1(t), v) \le f(t)(v) \le u_2'(t)(v) + a_t(u_2(t), v)`.

If their continuous $`L^2(\Omega)`-valued representatives satisfy $`w_1(t_0) \le w_2(t_0)`, then
$`w_1(t) \le w_2(t)` for every $`t \in [t_0, t_1]`. No sign condition on {lean}`c` is needed. -/
theorem le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u₁ u₂ : ℝ → W1p0 mu Omega 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w₁ w₂ : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u₁' t v + energyFormH1 (a t) (b t) (c t) (u₁ t : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
        f t v)
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      f t v ≤
        u₂' t v + energyFormH1 (a t) (b t) (c t) (u₂ t : W1p mu Omega 2) (v : W1p mu Omega 2))
    (hw₁ : ContinuousOn w₁ (Icc t₀ t₁))
    (hae₁ : (fun t => W1p0.valueL (u₁ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc t₀ t₁))
    (hae₂ : (fun t => W1p0.valueL (u₂ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₂)
    (h₀ : w₁ t₀ ≤ w₂ t₀) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    w₁ t ≤ w₂ t := by
  rcases le_or_gt t₁ t₀ with h10 | h01
  · rw [le_antisymm (ht.2.trans h10) ht.1]
    exact h₀
  obtain ⟨A, hA_apply, hA⟩ :=
    exists_ae_neg_mul_le_energyFormH1_posPart ha hb hc hell hb_bound hc_bound h01
  have hsub' : ∀ᵐ r ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u₁' r v + A r (u₁ r) v ≤ f r v := by
    filter_upwards [hsub, hA_apply] with r hsubr hAr v hv
    rw [hAr (u₁ r) v]
    exact hsubr v hv
  have hsup' : ∀ᵐ r ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      f r v ≤ u₂' r v + A r (u₂ r) v := by
    filter_upwards [hsup, hA_apply] with r hsupr hAr v hv
    rw [hAr (u₂ r) v]
    exact hsupr v hv
  -- The implicit arguments are given explicitly: inferring them by unification times out.
  exact h₁.le_of_gelfandDual (f := f) (A := A) (P := W1p0.posPart (by norm_num))
    (β := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) (W1p0.continuous_posPart _)
    (W1p0.norm_posPart_le _) (W1p0.valueL_posPart _) h₂ hu₁ hu₁' hu₂ hu₂' hA hsub' hsup' hw₁ hae₁
    hw₂ hae₂ h₀ ht

/-- Under the standing hypotheses, if moreover $`c \ge 0` and $`k \ge 0`, the energy forms of
$`L(t)` satisfy $`-K \|(v - k)^+\|^2_{L^2} \le a_t(v, (v - k)^+)` for every $`v \in H^1(\Omega)`
with $`(v - k)^+ \in H^1_0(\Omega)` and almost every $`t`, with the Gårding constant
$`K = \lambda/2 + |\gamma| + \beta^2/(2\lambda)`. This is the lower bound of
{name}`TauCeti.HasWeakLineDerivOn.ae_le_of_gelfandDual_comp` for
$`H^1_0(\Omega) \subseteq H^1(\Omega)`. -/
private theorem ae_neg_mul_le_energyFormH1_posPartAbove
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p mu Omega 2,
      (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
          ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto
            (W1p.posPartAbove (by norm_num) hk v)) = W1p.posPartAbove (by norm_num) hk v →
      -(lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) *
          ‖W1p.value (W1p.posPartAbove (by norm_num) hk v)‖ ^ 2 ≤
        energyFormH1 (a t) (b t) (c t) v
          ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto
            (W1p.posPartAbove (by norm_num) hk v) : W1p mu Omega 2) := by
  filter_upwards [ha.prodMk_left, hb.prodMk_left, hc.prodMk_left, hell, hb_bound, hc_bound,
    ae_memLp_energyIntegrand hb hc hell hb_bound hc_bound ha.prodMk_left, hc_nonneg]
    with t hat hbt hct hellt hbt' hct' hint hcnt v hv
  rw [Submodule.subtypeL_apply] at hv
  rw [hv]
  -- `a_t((v - k)⁺, (v - k)⁺) ≤ a_t(v, (v - k)⁺)` since `c ≥ 0` and `k ≥ 0`, and Gårding's
  -- inequality on `H¹(Ω)` bounds the left side below.
  have hg := hellt.garding_energyFormH1_self_norm_of_norm_le hat hbt hct hbt'
    (fun x hx => (hct' x hx).trans (le_abs_self _)) (W1p.posPartAbove (by norm_num) hk v)
  simp only [Function.uncurry_apply_pair] at hg
  have hle := energyFormH1_posPartAbove_self_le hint hcnt hk v
  have : 0 ≤ lam / 2 *
      ‖W1p.posPartAbove (mu := mu) (Omega := Omega) (p := 2) (by norm_num) hk v‖ ^ 2 :=
    mul_nonneg (by linarith [hellt.pos]) (by positivity)
  linarith

/-- *The weak maximum principle at a level $`k \ge 0` with nonzero lateral boundary values.* Under
the standing hypotheses on the coefficients of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that
$`c \ge 0`. Let $`u \in L^2(t_0, t_1; H^1(\Omega))` be such that its image in $`H^{-1}(\Omega)` has
a weak time derivative $`u' \in L^2(t_0, t_1; H^{-1}(\Omega))`, and let {lean}`u` be a weak
subsolution of $`\partial_t u + L(t) u = 0`: $`u'(t)(v) + a_t(u(t), v) \le 0` for every
$`v \in H^1_0(\Omega)` with $`v \ge 0`, for almost every {lean}`t`. Suppose that $`u \le k` on the
lateral boundary $`(t_0, t_1) \times \partial\Omega`, in the sense that
$`(u(t) - k)^+ \in H^1_0(\Omega)` for almost every {lean}`t`. If the continuous
$`L^2(\Omega)`-valued representative {lean}`w` of {lean}`u` satisfies $`w(t_0) \le k` almost
everywhere in $`\Omega`, then $`w(t) \le k` almost everywhere in $`\Omega` for every
$`t \in [t_0, t_1]`. -/
theorem ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p.value (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hbdry : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      W1p.posPartAbove (by norm_num) hk (u t) ∈ w1p0Submodule mu Omega 2)
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u' t v + energyFormH1 (a t) (b t) (c t) (u t) (v : W1p mu Omega 2) ≤ 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p.value (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, w t₀ x ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, w t x ≤ k := by
  -- `H¹₀(Ω) ⊆ H¹(Ω)` with the orthogonal projection, and the truncation `(v - k)⁺` on `H¹(Ω)`.
  refine HasWeakLineDerivOn.ae_le_of_gelfandDual_comp (ι := W1p.value)
    (j := (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)
    (π := (w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto)
    (A := fun t v v₀ => energyFormH1 (a t) (b t) (c t) v (v₀ : W1p mu Omega 2))
    (P := W1p.posPartAbove (by norm_num) hk)
    (β := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) hk (W1p.continuous_posPartAbove _ hk)
    (W1p.norm_posPartAbove_le _ hk) (fun v => by simp [W1p.value_posPartAbove]) ?_
    (by rwa [← W1p0.valueL_eq_comp]) hu hu' ?_ ?_ ?_ hw hae h₀ ht
  · exact subtypeL_orthogonalProjectionOnto_posPartAbove_of_le hk
  · exact hbdry.mono fun r hr => subtypeL_orthogonalProjectionOnto_of_mem hr
  · exact ae_neg_mul_le_energyFormH1_posPartAbove ha hb hc hell hb_bound hc_bound hc_nonneg hk
  · filter_upwards [hsub] with r hr v₀ hv₀
    exact hr v₀ (by simpa using hv₀)

/-- *The weak minimum principle at a level $`-k \le 0` with nonzero lateral boundary values.* Under
the standing hypotheses on the coefficients of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that
$`c \ge 0`. Let $`u \in L^2(t_0, t_1; H^1(\Omega))` be such that its image in $`H^{-1}(\Omega)` has
a weak time derivative $`u' \in L^2(t_0, t_1; H^{-1}(\Omega))`, and let {lean}`u` be a weak
supersolution of $`\partial_t u + L(t) u = 0`: $`0 \le u'(t)(v) + a_t(u(t), v)` for every
$`v \in H^1_0(\Omega)` with $`v \ge 0`, for almost every {lean}`t`. Suppose that $`-k \le u` on the
lateral boundary $`(t_0, t_1) \times \partial\Omega`, in the sense that
$`(-u(t) - k)^+ \in H^1_0(\Omega)` for almost every {lean}`t`. If the continuous
$`L^2(\Omega)`-valued representative {lean}`w` of {lean}`u` satisfies $`-k \le w(t_0)` almost
everywhere in $`\Omega`, then $`-k \le w(t)` almost everywhere in $`\Omega` for every
$`t \in [t_0, t_1]`. -/
theorem ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p.value (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hbdry : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      W1p.posPartAbove (by norm_num) hk (-u t) ∈ w1p0Submodule mu Omega 2)
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      0 ≤ u' t v + energyFormH1 (a t) (b t) (c t) (u t) (v : W1p mu Omega 2))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p.value (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t x := by
  -- `H¹₀(Ω) ⊆ H¹(Ω)` with the orthogonal projection, and the truncation `(v - k)⁺` on `H¹(Ω)`.
  refine HasWeakLineDerivOn.ae_neg_le_of_gelfandDual_comp (ι := W1p.value)
    (j := (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)
    (π := (w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto)
    (A := fun t v v₀ => energyFormH1 (a t) (b t) (c t) v (v₀ : W1p mu Omega 2))
    (P := W1p.posPartAbove (by norm_num) hk)
    (β := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) hk (W1p.continuous_posPartAbove _ hk)
    (W1p.norm_posPartAbove_le _ hk) (fun v => by simp [W1p.value_posPartAbove]) ?_
    (by rwa [← W1p0.valueL_eq_comp]) hu hu' ?_ (fun t v v₀ => energyFormH1_neg_left _ _ _ v _) ?_
    ?_ hw hae h₀ ht
  · exact subtypeL_orthogonalProjectionOnto_posPartAbove_of_le hk
  · exact hbdry.mono fun r hr => subtypeL_orthogonalProjectionOnto_of_mem hr
  · exact ae_neg_mul_le_energyFormH1_posPartAbove ha hb hc hell hb_bound hc_bound hc_nonneg hk
  · filter_upwards [hsup] with r hr v₀ hv₀
    exact hr v₀ (by simpa using hv₀)

/-- *The weak maximum principle for the parabolic Dirichlet problem at a level $`k \ge 0`.* Under
the standing hypotheses on the coefficients of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that
$`c \ge 0`. Let $`u \in L^2(t_0, t_1; H^1_0(\Omega))` have weak time derivative
$`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` and be a weak subsolution of $`\partial_t u + L(t) u = 0`:
$`u'(t)(v) + a_t(u(t), v) \le 0` for every $`v \in H^1_0(\Omega)` with $`v \ge 0`, for almost every
{lean}`t`. If the continuous $`L^2(\Omega)`-valued representative {lean}`w` of {lean}`u` satisfies
$`w(t_0) \le k` almost everywhere in $`\Omega`, then $`w(t) \le k` almost everywhere in $`\Omega`
for every $`t \in [t_0, t_1]`. That is, {lean}`u` is bounded above by the larger of $`0` and its
supremum on the parabolic boundary. -/
theorem ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) ≤ 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, w t₀ x ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, w t x ≤ k :=
  -- A function with zero boundary values is at most `k` on the lateral boundary.
  ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem ha hb hc hell hb_bound
    hc_bound hc_nonneg hk (u := fun t => (u t : W1p mu Omega 2))
    (by simpa only [W1p0.valueL_apply] using h)
    ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp_memLp' hu) hu'
    (Eventually.of_forall fun r => W1p.posPartAbove_mem_w1p0Submodule _ hk (u r).property) hsub hw
    (by simpa only [W1p0.valueL_apply] using hae) h₀ ht

/-- *The weak minimum principle for the parabolic Dirichlet problem at a level $`-k \le 0`.* Under
the standing hypotheses on the coefficients of
{name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that
$`c \ge 0`. Let $`u \in L^2(t_0, t_1; H^1_0(\Omega))` have weak time derivative
$`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` and be a weak supersolution of $`\partial_t u + L(t) u = 0`:
$`0 \le u'(t)(v) + a_t(u(t), v)` for every $`v \in H^1_0(\Omega)` with $`v \ge 0`, for almost every
{lean}`t`. If the continuous $`L^2(\Omega)`-valued representative {lean}`w` of {lean}`u` satisfies
$`-k \le w(t_0)` almost everywhere in $`\Omega`, with $`k \ge 0`, then $`-k \le w(t)` almost
everywhere in $`\Omega` for every $`t \in [t_0, t_1]`. -/
theorem ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      0 ≤ u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t x :=
  -- A function with zero boundary values is at least `-k` on the lateral boundary.
  ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem ha hb hc hell
    hb_bound hc_bound hc_nonneg hk (u := fun t => (u t : W1p mu Omega 2))
    (by simpa only [W1p0.valueL_apply] using h)
    ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp_memLp' hu) hu'
    (Eventually.of_forall fun r => W1p.posPartAbove_mem_w1p0Submodule _ hk (-(u r)).property)
    hsup hw
    (by simpa only [W1p0.valueL_apply] using hae) h₀ ht

/-- *The $`L^{\infty}` bound for the parabolic Dirichlet problem.* Under the standing hypotheses on
the coefficients of {name}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose
moreover that $`c \ge 0`. Let $`u \in L^2(t_0, t_1; H^1_0(\Omega))` have weak time derivative
$`u' \in L^2(t_0, t_1; H^{-1}(\Omega))` and be a weak solution of $`\partial_t u + L(t) u = 0`. If
the continuous $`L^2(\Omega)`-valued representative {lean}`w` of {lean}`u` satisfies
$`|w(t_0)| \le k` almost everywhere in $`\Omega`, then $`|w(t)| \le k` almost everywhere in
$`\Omega` for every $`t \in [t_0, t_1]`: the solution operator does not increase the essential
supremum. -/
theorem ae_abs_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsol : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, |w t₀ x| ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, |w t x| ≤ k := by
  -- The essential bound `k` is nonnegative unless `Ω` is null, in which case there is nothing to
  -- prove.
  rcases eq_zero_or_neZero (mu.restrict Omega) with hμ | hμ
  · simp [hμ]
  have hk : 0 ≤ k := by
    obtain ⟨x, hx⟩ := h₀.exists
    exact (abs_nonneg _).trans hx
  filter_upwards [ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 ha hb hc hell hb_bound
      hc_bound hc_nonneg hk h hu hu' (hsol.mono fun r hr v _ => (hr v).le) hw hae
      (h₀.mono fun x hx => (abs_le.1 hx).2) ht,
    ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 ha hb hc hell hb_bound hc_bound
      hc_nonneg hk h hu hu' (hsol.mono fun r hr v _ => (hr v).ge) hw hae
      (h₀.mono fun x hx => (abs_le.1 hx).1) ht] with x h₁ h₂
  exact abs_le.2 ⟨h₂, h₁⟩

end StandingHypotheses

end PDE

end TauCeti
