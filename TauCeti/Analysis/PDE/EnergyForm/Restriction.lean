/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy form under restriction to a smaller domain

Let $`U \subseteq \Omega` be open sets. Testing the restriction $`u|_U \in H^1(U)` of
$`u \in H^1(\Omega)` against $`v \in H^1_0(U)` is the same as testing $`u` against the zero
extension of $`v` to $`\Omega`: both jets of the extension vanish off $`U`, and on $`U` the jets of
$`u` and $`u|_U` agree. Consequently a weak subsolution or supersolution on $`\Omega` restricts to
one on $`U`, and a weak solution of $`L(u) = f` on $`\Omega` restricts to a weak solution of
$`L(u) = f` on $`U`. This lets local estimates for weak subsolutions and supersolutions be proved on
a ball, which has finite measure, without global integrability hypotheses on $`\Omega`.

## Main declarations

* {forward}`TauCeti.PDE.energyFormH1_restrictL`: $`a(u|_U, v) = a(u, v_0)` for $`v \in H^1_0(U)`
  with zero extension $`v_0 \in H^1_0(\Omega)`.
* {forward}`TauCeti.PDE.energyFormH1_extendByZeroL`: $`a(u_0, v_0) = a(u, v)` for
  $`u, v \in H^1_0(U)` with zero extensions $`u_0, v_0 \in H^1_0(\Omega)`.
* {forward}`TauCeti.PDE.energyFormH1_extendByZeroL_left`: $`a(u_0, w) = a(u, w|_U)` for
  $`u \in H^1_0(U)` with zero extension $`u_0 \in H^1_0(\Omega)` and any $`w \in H^1(\Omega)`.
* {forward}`TauCeti.PDE.isCoercive_energyFormH1L0_of_domain_le`: coercivity passes to smaller
  domains.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_nonpos`: weak subsolutions restrict to weak
  subsolutions.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_nonneg`: weak supersolutions restrict to weak
  supersolutions.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_add_setIntegral_flux_nonneg`: the same for weak
  supersolutions of an equation with a flux term $`-\partial_i(e^i u)` inside the divergence.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_max_nonneg`: a weak supersolution that is nonnegative
  on $`U` restricts to a weak supersolution with the mass coefficient $`c` replaced by
  {forward_lean}`max c 0`.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_add_const_nonpos`,
  {forward}`TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg`: the restriction of a weak
  subsolution or supersolution with no mass term, shifted by a constant, is again one.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg_of_mul_nonneg`: with a mass term
  $`c`, the same for a weak supersolution and a shift $`\delta` with $`c \delta \ge 0`.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg_mass`: with a mass term, the
  restriction of a nonnegative weak supersolution shifted by $`\delta > 0` is a weak supersolution
  of the equation with the modified mass coefficient $`c u^+ / (u^+ + \delta)`, still bounded by
  $`|c|`.
* {forward}`TauCeti.PDE.aestronglyMeasurable_mass_add_const`,
  {forward}`TauCeti.PDE.norm_mass_add_const_le`: that mass coefficient is measurable, and bounded by
  $`|c|`.
* {forward}`TauCeti.PDE.exists_energyFormH1_restrictL_add_const_nonneg`: the same shift with the
  mass coefficient packaged existentially, as a measurable coefficient bounded by $`|c|`.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral`: weak solutions restrict to weak
  solutions.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_restrictL`: the same for data in
  $`W^{k,2}(\Omega)`, restricted with it.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_of_eqOn`: the same after replacing the
  principal coefficient by one that agrees with it on the subdomain.
* {forward}`TauCeti.PDE.exists_energyFormH1_restrictL_eq_setIntegral`: a weak solution with data in
  $`W^{k,2}(\Omega)` restricts to a weak solution on an open set between a compactly contained $`V`
  and $`\Omega`, with compact closure in $`\Omega`.
* {forward}`TauCeti.PDE.exists_forcing_restrictL_of_eqOn`: for $`b, c \in L^\infty(\Omega)`, the
  restriction of a weak solution to a set where the principal coefficient is replaced by an
  essentially bounded one solves the equation without lower-order terms, with an $`L^2` forcing
  bounded by $`\|f\|_2 + \|b\|_\infty \|\nabla u\|_2 + \|c\|_\infty \|u\|_2`
  ({name}`TauCeti.PDE.eLpNorm_sub_inner_gradient_sub_mul_value_le`).
* {forward}`TauCeti.PDE.energyFormH1_restrictL_eq_neg_setIntegral_inner`: weak solutions of
  $`L(u) = \operatorname{div}(F)` restrict to weak solutions of the same equation.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner`: weak solutions
  of $`L(u) = f + \operatorname{div}(F)` restrict to weak solutions of the same equation.
* {forward}`TauCeti.PDE.setIntegral_sub_setIntegral_inner_le_energyFormH1_restrictL`: weak
  supersolutions of $`L(u) \ge f + \operatorname{div}(F)` restrict to weak supersolutions of the
  same inequality.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_eq_of_forall_testFunction`: if a continuous
  functional $`\mathcal{l}` on $`H^1(B)` agrees with $`a(u, \cdot)` on test functions on
  $`B \subseteq \Omega`, then $`a(u|_B, v) = \mathcal{l}(v)` for every $`v \in H^1_0(B)`.
* {forward}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner`: if $`u` solves
  $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div}(G)` weakly on $`\Omega`, tested against
  test functions, then on every open $`B \subseteq \Omega` on which $`a` is essentially bounded it
  satisfies $`a(u, v) = \langle G - c, \nabla v\rangle_{L^2(B)}` for every $`v \in H^1_0(B)` and
  every constant $`c` with $`G - c \in L^2(B)`, since constants have zero divergence. This is the
  hypothesis of the energy estimate for the replacement on a ball.
* {forward}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner_add_inner`: the same for
  $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div}(G)` with $`f \in L^2(B)`, which gives
  $`a(u, v) = \langle G - c, \nabla v\rangle_{L^2(B)} + \langle f, v\rangle_{L^2(B)}`.
* {forward}`TauCeti.PDE.energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral`:
  the same equation for the restriction of $`u` to $`B`, tested against test functions on $`B`.
* {forward (full := TauCeti.PDE.energyFormH1_restrictL_extendByZeroL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral)}`energyFormH1_restrictL_extendByZeroL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral`:
  the zero extension of a weak solution $`u \in H^1_0(\Omega)` of
  $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div}(G)` to an open $`W \supseteq \Omega`,
  restricted to $`W \cap \Omega`, solves the same equation there, tested against test functions.
* {forward}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral`: if $`u` solves
  $`-\partial_i(a^{ij} \partial_j u) = f` weakly on $`\Omega`, tested against test functions, then
  on every open $`B \subseteq \Omega` on which $`a` is essentially bounded and $`f` is square
  integrable it satisfies $`a(u, v) = \int_B f v` for every $`v \in H^1_0(B)`, with no integrability
  of $`f` on all of $`\Omega`.
* {forward}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner`: the
  same for $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div}(G)` with
  $`f, G - c \in L^2(B)` for a constant $`c`, in the integral form
  $`a(u, v) = \int_B f v - \int_B \langle -(G - c), \nabla v\rangle`.
* {forward}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_of_eqOn`: if $`u` solves
  $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div}(G)` on $`\Omega`, tested against test
  functions, then $`u|_B` solves $`-\partial_i({a'}^{ij} \partial_j u) = -\operatorname{div}(G)` on
  an open $`B \subseteq \Omega`, tested against test functions, for every $`a'` equal to $`a` on
  $`B`.
* {forward}`TauCeti.PDE.inner_toLp_gradient_ofTestFunctionₗ`: the test-function case,
  $`\langle G - c, \nabla\varphi\rangle_{L^2(B)} = \int_B \langle G, \nabla\varphi\rangle`.
* {forward}`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0`: an
  equation $`a(u, v) = \int_B \langle G, \nabla v\rangle` tested against $`H^1_0(B)` holds for test
  functions on $`B`.
* {forward}`TauCeti.PDE.setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq`: an equation
  $`a(u, \varphi) = \int_{\Omega} \langle G, \nabla\varphi\rangle + \int_{\Omega} f \varphi` at a
  test function $`\varphi`, in the integral form
  $`\int_{\Omega} \langle\nabla\varphi, a \nabla u\rangle = \int_{\Omega} f \varphi + \int_{\Omega} \langle G, \nabla\varphi\rangle`.
* {forward}`TauCeti.PDE.forall_energyFormH1_restrictL_top_eq_setIntegral`: if
  $`v \in H^1(\mathbb{R}^n)` solves $`\Delta v = G` weakly, tested against compactly supported
  smooth functions, and $`G = -F` on an open $`\Omega` with $`F \in L^2(\Omega)`, then
  $`v|_{\Omega}` solves $`-\Delta v = F` weakly on $`\Omega`, tested against $`H^1_0(\Omega)`.
* {forward}`TauCeti.PDE.energyFormH1_one_zero_zero_restrictL_eq_restrictL`: the Dirichlet forms of
  the restrictions of two functions whose weak gradients agree almost everywhere on $`U` coincide.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega U : Opens (EuclideanSpace ℝ ι)}

/-- The jet field of the zero extension of $`v \in H^1_0(U)` to $`\Omega \supseteq U` is the zero
extension of the jet field of {lean}`v`. -/
private theorem jetField_extendByZeroL_ae (hU : U ≤ Omega) (v : W1p0 mu U 2) :
    jetField (W1p0.extendByZeroL hU v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
      (U : Set (EuclideanSpace ℝ ι)).indicator (jetField (v : W1p mu U 2)) := by
  have hUn := U.isOpen.nullMeasurableSet (μ := mu)
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hUn hUO (W1p.value (v : W1p mu U 2)),
    coeFn_extendByZeroLpₗᵢ ℝ hUn hUO (W1p.gradient (v : W1p mu U 2))] with x hx hy
  rw [jetField_apply, W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL, hx, hy]
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU, jetField_apply]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, indicator_of_notMem hxU]
    rfl

/-- On $`U \subseteq \Omega`, the jet field of the restriction $`w|_U` of $`w \in H^1(\Omega)` is
that of {lean}`w`. -/
private theorem jetField_restrictL_ae (hU : U ≤ Omega) (w : W1p mu Omega 2) :
    jetField (W1p.restrictL hU w) =ᵐ[mu.restrict U] jetField w := by
  filter_upwards [W1p.value_restrictL_ae hU w, W1p.gradient_restrictL_ae hU w] with x hx hy
  rw [jetField_apply, jetField_apply, hx, hy]

/-- *The energy form of a restriction.* For open sets $`U \subseteq \Omega`, $`u \in H^1(\Omega)`
and $`v \in H^1_0(U)`, the energy form on {lean}`U` of the restriction $`u|_U` against {lean}`v`
equals the energy form on $`\Omega` of {lean}`u` against the zero extension of {lean}`v`. -/
theorem energyFormH1_restrictL (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (hU : U ≤ Omega)
    (u : W1p mu Omega 2) (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      energyFormH1 a b c u (W1p0.extendByZeroL hU v : W1p mu Omega 2) := by
  have hUm := U.isOpen.measurableSet
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  have hjet := jetField_extendByZeroL_ae (mu := mu) hU v
  have hjetU := jetField_restrictL_ae hU u
  rw [energyFormH1_def, energyFormH1_def]
  calc ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField (W1p.restrictL hU u) x)
          (jetField (v : W1p mu U 2) x) ∂mu
      = ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField u x)
          (jetField (v : W1p mu U 2) x) ∂mu :=
        integral_congr_ae (by filter_upwards [hjetU] with x hx; rw [hx])
    _ = ∫ x in Omega, (U : Set (EuclideanSpace ℝ ι)).indicator (fun x => energyIntegrand (a x)
          (b x) (c x) (jetField u x) (jetField (v : W1p mu U 2) x)) x ∂mu := by
        rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.2 hUO]
    _ = ∫ x in Omega, energyIntegrand (a x) (b x) (c x) (jetField u x)
          (jetField (W1p0.extendByZeroL hU v : W1p mu Omega 2) x) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hjet] with x hx
        by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
        · rw [hx, indicator_of_mem hxU, indicator_of_mem hxU]
        · rw [hx, indicator_of_notMem hxU, indicator_of_notMem hxU, map_zero]

/-- *The energy form of zero extensions.* For open sets $`U \subseteq \Omega` and
$`u, v \in H^1_0(U)`, the energy form on $`\Omega` of the zero-extensions of {lean}`u` and {lean}`v`
equals the energy form of {lean}`u` and {lean}`v` on {lean}`U`. -/
theorem energyFormH1_extendByZeroL (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (hU : U ≤ Omega)
    (u v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p0.extendByZeroL hU u : W1p mu Omega 2)
        (W1p0.extendByZeroL hU v : W1p mu Omega 2) =
      energyFormH1 a b c (u : W1p mu U 2) (v : W1p mu U 2) := by
  have h := energyFormH1_restrictL a b c hU (W1p0.extendByZeroL hU u : W1p mu Omega 2) v
  rw [W1p0.restrictL_extendByZeroL] at h
  exact h.symm

/-- *The energy form of a zero extension against an arbitrary function.* For open sets
$`U \subseteq \Omega`, $`u \in H^1_0(U)` and $`w \in H^1(\Omega)`, the energy form on $`\Omega` of
the zero extension of {lean}`u` against {lean}`w` equals the energy form on {lean}`U` of {lean}`u`
against the restriction $`w|_U`: the jet of the extension vanishes off {lean}`U`, and the energy
density is linear in it. -/
theorem energyFormH1_extendByZeroL_left (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ) (hU : U ≤ Omega)
    (u : W1p0 mu U 2) (w : W1p mu Omega 2) :
    energyFormH1 a b c (W1p0.extendByZeroL hU u : W1p mu Omega 2) w =
      energyFormH1 a b c (u : W1p mu U 2) (W1p.restrictL hU w) := by
  have hUm := U.isOpen.measurableSet
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  have hjet := jetField_extendByZeroL_ae (mu := mu) hU u
  have hjetU := jetField_restrictL_ae hU w
  rw [energyFormH1_def, energyFormH1_def]
  calc ∫ x in Omega, energyIntegrand (a x) (b x) (c x)
          (jetField (W1p0.extendByZeroL hU u : W1p mu Omega 2) x) (jetField w x) ∂mu
      = ∫ x in Omega, (U : Set (EuclideanSpace ℝ ι)).indicator (fun x => energyIntegrand (a x)
          (b x) (c x) (jetField (u : W1p mu U 2) x) (jetField w x)) x ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hjet] with x hx
        by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
        · rw [hx, indicator_of_mem hxU, indicator_of_mem hxU]
        · rw [hx, indicator_of_notMem hxU, indicator_of_notMem hxU, map_zero, zero_apply]
    _ = ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField (u : W1p mu U 2) x)
          (jetField w x) ∂mu := by
        rw [integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.2 hUO]
    _ = ∫ x in U, energyIntegrand (a x) (b x) (c x) (jetField (u : W1p mu U 2) x)
          (jetField (W1p.restrictL hU w) x) ∂mu :=
        integral_congr_ae (by filter_upwards [hjetU] with x hx; rw [hx])

/-- *Coercivity passes to smaller domains.* Zero extension preserves both the Sobolev norm
and the energy, so the same coercivity constant works on every smaller open set. -/
theorem isCoercive_energyFormH1L0_of_domain_le {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hU : U ≤ Omega)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    IsCoercive (energyFormH1L0
      (hcoeff.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU) le_rfl))) := by
  obtain ⟨C, hC, hbound⟩ := hcoercive
  refine ⟨C, hC, fun u ↦ ?_⟩
  simpa only [W1p0.norm_extendByZeroL, energyFormH1L0_apply, energyFormH1_extendByZeroL]
    using hbound (W1p0.extendByZeroL hU u)

/-- *Weak subsolutions restrict to weak subsolutions.* If $`u \in H^1(\Omega)` satisfies
$`a(u, v) \le 0` for every nonnegative $`v \in H^1_0(\Omega)`, then for every open
$`U \subseteq \Omega` its restriction $`u|_U` satisfies $`a(u|_U, v) \le 0` for every nonnegative
$`v \in H^1_0(U)`. -/
theorem energyFormH1_restrictL_nonpos {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) ≤ 0 := by
  rw [energyFormH1_restrictL]
  exact hu _ (W1p0.ae_nonneg_value_extendByZeroL hU hv)

/-- *Weak supersolutions restrict to weak supersolutions.* If $`u \in H^1(\Omega)` satisfies
$`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`, then for every open
$`U \subseteq \Omega` its restriction $`u|_U` satisfies $`a(u|_U, v) \ge 0` for every nonnegative
$`v \in H^1_0(U)`. -/
theorem energyFormH1_restrictL_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) := by
  have hneg := energyFormH1_restrictL_nonpos hU (u := (-1 : ℝ) • u)
    (fun v hv => by rw [energyFormH1_smul_left]; linarith [hu v hv]) v hv
  rw [map_smul, energyFormH1_smul_left] at hneg
  linarith

open scoped InnerProductSpace in
/-- *Weak supersolutions with a flux term restrict.* If $`u \in H^1(\Omega)` is a weak supersolution
of $`-\partial_i(a^{ij} \partial_j u + e^i u) + b^i \partial_i u + c u \ge 0` on $`\Omega`, that is,
$`a(u, v) + \int_\Omega u \langle e, \nabla v\rangle \ge 0` for every nonnegative
$`v \in H^1_0(\Omega)`, then for every open $`U \subseteq \Omega` its restriction $`u|_U` is one on
{lean}`U`: a nonnegative $`v \in H^1_0(U)` is tested through its zero extension to $`\Omega`. -/
theorem energyFormH1_restrictL_add_setIntegral_flux_nonneg
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2) +
          ∫ x in Omega, W1p.value u x * ⟪e x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) +
      ∫ x in U, W1p.value (W1p.restrictL hU u) x *
        ⟪e x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
  have hUm : MeasurableSet (U : Set (EuclideanSpace ℝ ι)) := U.isOpen.measurableSet
  have hv₀ : ∀ᵐ x ∂mu.restrict Omega,
      0 ≤ W1p.value (W1p0.extendByZeroL hU v : W1p mu Omega 2) x := by
    filter_upwards [W1p0.value_extendByZeroL_ae hU v,
      ae_restrict_of_ae ((ae_restrict_iff' hUm).1 hv)] with x h1 h2
    rw [h1]
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
    · rw [indicator_of_mem hxU]
      exact h2 hxU
    · rw [indicator_of_notMem hxU]
  have hflux : ∫ x in Omega, W1p.value u x *
      ⟪e x, W1p.gradient (W1p0.extendByZeroL hU v : W1p mu Omega 2) x⟫_ℝ ∂mu =
        ∫ x in U, W1p.value (W1p.restrictL hU u) x *
          ⟪e x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
    have h := W1p0.setIntegral_gradient_restrictL_extendByZeroL hU le_rfl v
      (fun x g => W1p.value u x * ⟪e x, g⟫_ℝ) fun x => by rw [inner_zero_right, mul_zero]
    rw [W1p.restrictL_self, inter_eq_right.2 (SetLike.coe_subset_coe.2 hU)] at h
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [W1p.value_restrictL_ae hU u] with x hx
    rw [hx]
  rw [energyFormH1_restrictL a b c hU u v, ← hflux]
  exact hu _ hv₀

/-- *Dropping the negative part of the mass coefficient.* Let $`u \in H^1(\Omega)` be a weak
supersolution, $`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`, with an essentially
bounded energy density for the principal and drift coefficients and an essentially bounded mass
coefficient {lean}`c` on an open $`U \subseteq \Omega`. If $`u \ge 0` almost everywhere on
{lean}`U`, then the restriction $`u|_U` is a weak supersolution in {lean}`U` of the equation with
mass coefficient {lean}`c⁺ = max c 0`. -/
theorem energyFormH1_restrictL_max_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict U))
    (hc : MemLp c ⊤ (mu.restrict U)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (hu0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value u x)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b (fun x => max (c x) 0) (W1p.restrictL hU u) (v : W1p mu U 2) := by
  have hc' : MemLp (fun x => max (c x) 0) ⊤ (mu.restrict U) :=
    hc.mono (hc.aestronglyMeasurable.sup aestronglyMeasurable_const) (.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have h := energyFormH1_restrictL_nonneg hU hu v hv
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc] at h
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc']
  have hint {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f ⊤ (mu.restrict U)) :
      Integrable (fun x => f x * W1p.value (W1p.restrictL hU u) x *
        W1p.value (v : W1p mu U 2) x) (mu.restrict U) :=
    (show MemLp (fun x => f x * W1p.value (W1p.restrictL hU u) x) 2 (mu.restrict U) from
      hf.fun_mul (Lp.memLp _)).integrable_mul (Lp.memLp _)
  refine h.trans (add_le_add_right (integral_mono_ae (hint hc) (hint hc') ?_) _)
  filter_upwards [W1p.value_restrictL_ae hU u, hu0, hv] with x h1 h2 h3
  rw [h1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h2) h3

/-- *Shifted weak subsolutions.* If $`u \in H^1(\Omega)` satisfies $`a(u, v) \le 0` for every
nonnegative $`v \in H^1_0(\Omega)`, for an energy form with no mass term, then for every open
$`U \subseteq \Omega` of finite measure and every constant {lean}`δ`, the shifted restriction
$`u|_U + \delta \in H^1(U)` satisfies $`a(u|_U + \delta, v) \le 0` for every nonnegative
$`v \in H^1_0(U)`. -/
theorem energyFormH1_restrictL_add_const_nonpos {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b 0 u (v : W1p mu Omega 2) ≤ 0)
    (δ : ℝ) (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    energyFormH1 a b 0 (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) ≤ 0 := by
  rw [energyFormH1_add_const_left]
  exact energyFormH1_restrictL_nonpos hU hu v hv

/-- *Shifted weak supersolutions.* If $`u \in H^1(\Omega)` satisfies $`a(u, v) \ge 0` for every
nonnegative $`v \in H^1_0(\Omega)`, for an energy form with no mass term, then for every open
$`U \subseteq \Omega` of finite measure and every constant {lean}`δ`, the shifted restriction
$`u|_U + \delta \in H^1(U)` satisfies $`a(u|_U + \delta, v) \ge 0` for every nonnegative
$`v \in H^1_0(U)`. -/
theorem energyFormH1_restrictL_add_const_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b 0 u (v : W1p mu Omega 2))
    (δ : ℝ) (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b 0 (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) := by
  rw [energyFormH1_add_const_left]
  exact energyFormH1_restrictL_nonneg hU hu v hv

/-- *Shifted weak supersolutions with a mass term.* Let $`u \in H^1(\Omega)` satisfy
$`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`, for an energy form with drift
{lean}`b` and mass coefficient {lean}`c`, and let $`U \subseteq \Omega` be open of finite measure,
with an essentially bounded energy density for {lean}`a` and {lean}`b` and a bounded {lean}`c` on
{lean}`U`. Then for every constant {lean}`δ` with $`c \delta \ge 0` almost everywhere on {lean}`U`,
the shifted restriction $`u|_U + \delta \in H^1(U)` satisfies $`a(u|_U + \delta, v) \ge 0` for every
nonnegative $`v \in H^1_0(U)`, since $`a(u|_U + \delta, v) = a(u|_U, v) + \int_U c \delta v`.
Without a mass term this is {name}`TauCeti.PDE.energyFormH1_restrictL_add_const_nonneg`, for every
{lean}`δ`. -/
theorem energyFormH1_restrictL_add_const_nonneg_of_mul_nonneg
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) [IsFiniteMeasure (mu.restrict U)]
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict U))
    (hc : MemLp c ⊤ (mu.restrict U)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    {δ : ℝ} (hcδ : ∀ᵐ x ∂mu.restrict U, 0 ≤ c x * δ) (v : W1p0 mu U 2)
    (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b c (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) := by
  rw [energyFormH1_add_const_left_eq_add_setIntegral hab hc]
  refine add_nonneg (energyFormH1_restrictL_nonneg hU hu v hv) (integral_nonneg_of_ae ?_)
  filter_upwards [hcδ, hv] with x hxc hx
  exact mul_nonneg hxc hx

/-- *Shifted nonnegative supersolutions with a mass coefficient.* Let {lean}`u` be a weak
supersolution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge 0` on $`\Omega`,
let $`U \subseteq \Omega` be open of finite measure with $`u \ge 0` almost everywhere on {lean}`U`,
and let $`\delta > 0`. Then $`u|_U + \delta` is a weak supersolution on {lean}`U` of the equation
with the mass coefficient $`c u^+ / (u^+ + \delta)`, whose product with $`u + \delta` is $`c u`.
Unlike {lean}`c`, this coefficient depends on {lean}`u`, but it is bounded by $`|c|`. -/
theorem energyFormH1_restrictL_add_const_nonneg_mass
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (hu0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value u x) {δ : ℝ} (hδ : 0 < δ)
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    0 ≤ energyFormH1 a b (fun x => c x * (max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ)))
      (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) := by
  refine (energyFormH1_restrictL_nonneg hU hu v hv).trans_eq
    (energyFormH1_add_const_left_eq_of_ae_mul_eq _ _ ?_).symm
  filter_upwards [W1p.value_restrictL_ae hU u, hu0] with x h2 h3
  have hne : W1p.value u x + δ ≠ 0 := by linarith
  rw [h2, max_eq_left h3]
  field_simp

/-- The mass coefficient $`c u^+ / (u^+ + \delta)` of
{name}`energyFormH1_restrictL_add_const_nonneg_mass` is almost everywhere strongly measurable on
every open $`U \subseteq \Omega` when {lean}`c` is on $`\Omega`. -/
theorem aestronglyMeasurable_mass_add_const {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    (u : W1p mu Omega 2) (hc : AEStronglyMeasurable c (mu.restrict Omega)) (δ : ℝ) :
    AEStronglyMeasurable (fun x => c x * (max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ)))
      (mu.restrict U) := by
  have hum : AEMeasurable (W1p.value u) (mu.restrict Omega) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  exact (hc.mul ((hum.max aemeasurable_const).div ((hum.max aemeasurable_const).add_const δ)
    ).aestronglyMeasurable).mono_measure (Measure.restrict_mono hU le_rfl)

/-- The mass coefficient $`c u^+ / (u^+ + \delta)` of
{name}`energyFormH1_restrictL_add_const_nonneg_mass`, $`\delta \ge 0`, is bounded by $`|c|`
everywhere. -/
theorem norm_mass_add_const_le (c : EuclideanSpace ℝ ι → ℝ) (u : W1p mu Omega 2) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ ι) :
    ‖c x * (max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ))‖ ≤ ‖c x‖ := by
  have hq : ‖max (W1p.value u x) 0 / (max (W1p.value u x) 0 + δ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [le_max_right (W1p.value u x) 0]) (by positivity)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hq

/-- *Shifted nonnegative weak supersolutions with a mass term.* Let $`u \in H^1(\Omega)` satisfy
$`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`, for an energy form with drift
{lean}`b` and a measurable mass coefficient {lean}`c` of either sign, and let $`U \subseteq \Omega`
be open of finite measure with $`u \ge 0` almost everywhere on {lean}`U`. Then for every
$`\delta > 0` the shifted restriction $`u|_U + \delta \in H^1(U)` is again a weak supersolution on
{lean}`U`, for the same {lean}`a` and {lean}`b` and a measurable mass coefficient $`c'` with
$`|c'| \le |c|` everywhere ({name}`energyFormH1_restrictL_add_const_nonneg_mass` names $`c'`). -/
theorem exists_energyFormH1_restrictL_add_const_nonneg {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    [IsFiniteMeasure (mu.restrict U)] (hc : AEStronglyMeasurable c (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    (hu0 : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value u x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' : EuclideanSpace ℝ ι → ℝ, AEStronglyMeasurable c' (mu.restrict U) ∧
      (∀ x, ‖c' x‖ ≤ ‖c x‖) ∧ ∀ v : W1p0 mu U 2,
        (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) →
          0 ≤ energyFormH1 a b c' (W1p.restrictL hU u + W1p.const δ) (v : W1p mu U 2) :=
  ⟨_, aestronglyMeasurable_mass_add_const hU u hc δ, norm_mass_add_const_le c u hδ.le,
    energyFormH1_restrictL_add_const_nonneg_mass hU hu hu0 hδ⟩

/-- *Weak solutions restrict to weak solutions.* If $`u \in H^1(\Omega)` satisfies
$`a(u, v) = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`, then for every open
$`U \subseteq \Omega` its restriction $`u|_U` satisfies $`a(u|_U, v) = \int_U f v` for every
$`v \in H^1_0(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_restrictL, hu, W1p0.value_extendByZeroL]
  exact setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _) _

/-- *Weak solutions restrict to weak solutions for a coefficient field agreeing on the subdomain.*
If $`u \in H^1(\Omega)` satisfies $`a(u, v) = \int_{\Omega} f v` for every $`v \in H^1_0(\Omega)`
and {lean}`a'` agrees with {lean}`a` on an open $`U \subseteq \Omega`, then
$`a'(u|_U, v) = \int_U f v` for every $`v \in H^1_0(U)`, where $`a'(\cdot, \cdot)` is the energy
form with principal coefficient {lean}`a'` and the same lower-order coefficients. -/
theorem energyFormH1_restrictL_eq_setIntegral_of_eqOn {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    (haa' : EqOn a' a U) {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a' b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_congr_ae (ae_restrict_of_forall_mem U.isOpen.measurableSet haa') .rfl .rfl]
  exact energyFormH1_restrictL_eq_setIntegral hU hu v

/-- Restrict a weak solution to an open subdomain where the principal coefficients agree.
The restricted scalar L² forcing is the restriction of the original forcing, so its norm is at
most the norm of the original forcing. -/
theorem exists_forcing_restrictL_and_norm_le_of_eqOn {W : Opens (EuclideanSpace ℝ ι)}
    {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hW : W ≤ Omega) (haa' : EqOn a' a W)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ f' : Lp ℝ 2 (mu.restrict W), f' =ᵐ[mu.restrict W] f ∧ ‖f'‖ ≤ ‖f‖ ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a' b c (W1p.restrictL hW u) (v : W1p mu W 2) =
        ∫ x in W, f' x * W1p.value (v : W1p mu W 2) x ∂mu := by
  have hWΩ : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hW
  have hf := Lp.coeFn_restrictOfSubsetL hWΩ f
  refine ⟨Lp.restrictOfSubsetL hWΩ f, hf, ?_, fun v => ?_⟩
  · exact ((Lp.restrictOfSubsetL hWΩ).le_of_opNorm_le (Lp.norm_restrictOfSubsetL_le hWΩ)
      f).trans_eq (one_mul _)
  · rw [energyFormH1_restrictL_eq_setIntegral_of_eqOn hW haa' hu v]
    exact integral_congr_ae (hf.mono fun x hx => congrArg (· * _) hx.symm)

/-- *Weak solutions with Sobolev data restrict to weak solutions.* If $`u \in H^1(\Omega)` satisfies
$`a(u, v) = \int_{\Omega} F v` for every $`v \in H^1_0(\Omega)`, with $`F \in W^{k,2}(\Omega)`, then
for every open $`U \subseteq \Omega` its restriction $`u|_U` satisfies $`a(u|_U, v) = \int_U F|_U v`
for every $`v \in H^1_0(U)`, with the restricted datum $`F|_U \in W^{k,2}(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral_restrictL {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {k : ℕ} {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, Wkp.value k (Wkp.restrictL hU k F) x * W1p.value (v : W1p mu U 2) x ∂mu := by
  rw [energyFormH1_restrictL_eq_setIntegral hU hu v]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.value_restrictL_ae hU k F] with x hx
  rw [hx]

/-- A weak solution restricts to an intermediate open set: for {lean}`V` with compact closure inside
$`\Omega` there is an open $`W` with $`\operatorname{closure}(V) \subseteq W`,
$`\operatorname{closure}(W)` compact and contained in $`\Omega`, on which the restriction of
{lean}`u` solves the same equation with the restricted data. -/
theorem exists_energyFormH1_restrictL_eq_setIntegral
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {k : ℕ} {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value k F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ (W : Opens (EuclideanSpace ℝ ι)) (hWΩ : W ≤ Omega),
      closure (V : Set (EuclideanSpace ℝ ι)) ⊆ W ∧
      closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega ∧
      IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a b c (W1p.restrictL hWΩ u) (v : W1p mu W 2) =
        ∫ x in W, Wkp.value k (Wkp.restrictL hWΩ k F) x * W1p.value (v : W1p mu W 2) x ∂mu := by
  obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
    exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
  have hWΩ : (⟨W₀, hW₀⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega :=
    SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
  exact ⟨⟨W₀, hW₀⟩, hWΩ, hVW₀, hWΩ₀, hWc, energyFormH1_restrictL_eq_setIntegral_restrictL hWΩ hu⟩

/-- If {lean}`a'` agrees with {lean}`a` on an open $`U \le \Omega`, is essentially bounded on
{lean}`U`, $`b, c \in L^\infty(\Omega)`, and $`u \in H^1(\Omega)` solves the equation with
coefficients $`a, b, c` and right-hand side {lean}`f`, then the restriction of {lean}`u` to
{lean}`U` solves the equation with principal part {lean}`a'` and no lower-order terms, with a
forcing $`g \in L^2(U)` bounded by

$`\|g\|_{L^2(U)} \le \|f\|_{L^2(U)} + \|b\|_{L^\infty(U)} \|\nabla u\|_{L^2(U)} + \|c\|_{L^\infty(U)} \|u\|_{L^2(U)}`.

The forcing is $`f - \langle b, \nabla u\rangle - c u`. -/
theorem exists_forcing_restrictL_of_eqOn {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hU : U ≤ Omega) (haa' : EqOn a' a U)
    (ha' : MemLp (fun x => energyIntegrand (a' x) 0 0) ⊤ (mu.restrict U))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ g : Lp ℝ 2 (mu.restrict U), (∀ v : W1p0 mu U 2,
      energyFormH1 a' 0 0 (W1p.restrictL hU u) (v : W1p mu U 2) =
        ∫ x in U, g x * W1p.value (v : W1p mu U 2) x ∂mu) ∧
      ‖g‖ ≤ (eLpNorm f 2 (mu.restrict U)).toReal +
        (eLpNorm b ⊤ (mu.restrict U)).toReal * ‖W1p.gradient (W1p.restrictL hU u)‖ +
        (eLpNorm c ⊤ (mu.restrict U)).toReal * ‖W1p.value (W1p.restrictL hU u)‖ := by
  set uU := W1p.restrictL hU u
  have hle : mu.restrict U ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU) le_rfl
  have hbU := hb.mono_measure hle
  have hcU := hc.mono_measure hle
  obtain ⟨f', hf', -, hu₁⟩ := exists_forcing_restrictL_and_norm_le_of_eqOn hU haa' hu
  obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq ha' hbU hcU hu₁
  exact ⟨g, hg, hgle.trans_eq (by rw [Lp.norm_def, eLpNorm_congr_ae hf'])⟩

open scoped InnerProductSpace in
/-- *Weak solutions with a datum in divergence form restrict to weak solutions.* If
$`u \in H^1(\Omega)` satisfies $`a(u, v) = -\int_\Omega \langle F, \nabla v\rangle` for every
$`v \in H^1_0(\Omega)`, that is, {lean}`u` solves $`L(u) = \operatorname{div}(F)` weakly, then for
every open $`U \subseteq \Omega` its restriction $`u|_U` satisfies
$`a(u|_U, v) = -\int_U \langle F, \nabla v\rangle` for every $`v \in H^1_0(U)`. -/
theorem energyFormH1_restrictL_eq_neg_setIntegral_inner {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega)
    {u : W1p mu Omega 2} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      -∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
  rw [energyFormH1_restrictL, hu, W1p0.gradient_extendByZeroL, neg_inj]
  exact setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => ⟪F x, y⟫_ℝ) (fun _ => inner_zero_right _) _

open scoped InnerProductSpace in
/-- *Weak solutions with a datum $`f + \operatorname{div}(F)` restrict to weak solutions.* If
$`u \in H^1(\Omega)` satisfies $`a(u, v) = \int_\Omega f v - \int_\Omega \langle F, \nabla v\rangle`
for every $`v \in H^1_0(\Omega)`, that is, {lean}`u` solves $`L(u) = f + \operatorname{div}(F)`
weakly, then for every open $`U \subseteq \Omega` its restriction $`u|_U` satisfies
$`a(u|_U, v) = \int_U f v - \int_U \langle F, \nabla v\rangle` for every $`v \in H^1_0(U)`. -/
theorem energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) {u : W1p mu Omega 2}
    {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu := by
  rw [energyFormH1_restrictL, hu, W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL,
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _),
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => ⟪F x, y⟫_ℝ) (fun _ => inner_zero_right _)]

open scoped InnerProductSpace in
/-- *Weak supersolutions with a datum $`f + \operatorname{div}(F)` restrict to weak supersolutions.*
If $`u \in H^1(\Omega)` satisfies
$`\int_\Omega f v - \int_\Omega \langle F, \nabla v\rangle \le a(u, v)` for every nonnegative
$`v \in H^1_0(\Omega)`, that is, $`L(u) \ge f + \operatorname{div}(F)` weakly, then for every open
$`U \subseteq \Omega` its restriction $`u|_U` satisfies
$`\int_U f v - \int_U \langle F, \nabla v\rangle \le a(u|_U, v)` for every nonnegative
$`v \in H^1_0(U)`. -/
theorem setIntegral_sub_setIntegral_inner_le_energyFormH1_restrictL
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hU : U ≤ Omega) {u : W1p mu Omega 2}
    {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
            energyFormH1 a b c u (v : W1p mu Omega 2))
    (v : W1p0 mu U 2) (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    ∫ x in U, f x * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu ≤
      energyFormH1 a b c (W1p.restrictL hU u) (v : W1p mu U 2) := by
  have h := hu _ (W1p0.ae_nonneg_value_extendByZeroL hU hv)
  rwa [W1p0.value_extendByZeroL, W1p0.gradient_extendByZeroL,
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => f x * y) (fun _ => mul_zero _),
    setIntegral_extendByZeroLpₗᵢ ℝ _ _ (fun x y => ⟪F x, y⟫_ℝ) (fun _ => inner_zero_right _),
    ← energyFormH1_restrictL] at h

/-- *The Dirichlet form of restrictions only sees the gradients.* If $`f \in H^1(\Omega)` and
$`g \in H^1(\Omega')` have weak gradients agreeing almost everywhere on an open set {lean}`U`
contained in both, then their restrictions to {lean}`U` have the same Dirichlet form
$`\int_U \langle\nabla\cdot, \nabla v\rangle` against every $`v \in H^1(U)`. -/
theorem energyFormH1_one_zero_zero_restrictL_eq_restrictL [DecidableEq ι]
    {Omega' : Opens (EuclideanSpace ℝ ι)} (hU : U ≤ Omega) (hU' : U ≤ Omega')
    {f : W1p mu Omega 2} {g : W1p mu Omega' 2}
    (hfg : W1p.gradient f =ᵐ[mu.restrict U] W1p.gradient g) (v : W1p mu U 2) :
    energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hU f) v =
      energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hU' g) v := by
  rw [energyFormH1_one_zero_zero_apply, energyFormH1_one_zero_zero_apply]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae hU f, W1p.gradient_restrictL_ae hU' g, hfg]
    with x h1 h2 h3
  rw [h1, h2, h3]

section Transfer

open InnerProductSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

/-- Subtracting a constant {lean}`c` from a square-integrable field {lean}`G` on {lean}`B` does not
change its pairing with gradients of test functions on {lean}`B`. -/
theorem inner_toLp_gradient_ofTestFunctionₗ {B : Opens (EuclideanSpace ℝ ι)}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι}
    (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B)) (φ : 𝓓(B, ℝ)) :
    ⟪hGc.toLp, W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ)⟫_ℝ =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  -- The constant `c` integrates to zero against `∇φ`.
  have hpt : ∀ x, ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ = lineDeriv ℝ (φ : _ → ℝ) x c :=
    fun x => by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hcint : IntegrableOn (fun x => ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) B mu := by
    simpa [hpt] using (integrable_lineDeriv_smul_of_locallyIntegrableOn
      (locallyIntegrableOn_const (1 : ℝ) (μ := mu) (s := B)) φ c).integrableOn
  have hc : ∫ x in B, ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu = 0 := by
    rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
    simpa only [hpt] using TestFunction.integral_lineDeriv_eq_zero (μ := mu) φ le_top c
  have hGint : IntegrableOn (fun x => ⟪G x - c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) B mu := by
    refine (L2.integrable_inner hGc.toLp
      (gradientTestFunctionLp (mu := mu) (Omega := B) 2 φ)).congr ?_
    filter_upwards [hGc.coeFn_toLp,
      gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx hφx
    rw [hx, hφx]
  rw [L2.inner_def]
  calc ∫ x in B, ⟪MemLp.toLp _ hGc x, W1p.gradient (W1p.ofTestFunctionₗ mu B 2 φ) x⟫_ℝ ∂mu
      = ∫ x in B, (⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ -
          ⟪c, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hGc.coeFn_toLp,
          gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx hφx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hφx, inner_sub_left]
    _ = ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
        rw [integral_sub ((hGint.add hcint).congr (ae_of_all _ fun x => by simp)) hcint, hc,
          sub_zero]

/-- An equation $`a(u, v) = \int_B \langle G, \nabla v\rangle` tested against $`v \in H^1_0(B)`
holds in particular for test functions {lean}`φ` on {lean}`B`, with the classical gradient
$`\nabla\varphi`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0
    {B : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu B 2}
    (hu : ∀ v : W1p0 mu B 2, energyFormH1 a b c u (v : W1p mu B 2) =
      ∫ x in B, ⟪G x, W1p.gradient (v : W1p mu B 2) x⟫_ℝ ∂mu) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a b c u (W1p.ofTestFunctionₗ mu B 2 φ) =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  rw [hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- An equation
$`a(u, \varphi) = \int_{\Omega} \langle G, \nabla\varphi\rangle + \int_{\Omega} f \varphi` for the
drift- and mass-free energy form at a test function {lean}`φ` on $`\Omega`, written as integrals
over $`\Omega` with the classical gradient $`\nabla\varphi`:
$`\int_{\Omega} \langle\nabla\varphi, a \nabla u\rangle = \int_{\Omega} f \varphi + \int_{\Omega} \langle G, \nabla\varphi\rangle`.
-/
theorem setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} {u : W1p mu Omega 2} {φ : 𝓓(Omega, ℝ)}
    (hu : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu) :
    ∫ x in Omega, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) ∂mu =
      (∫ x in Omega, f x * φ x ∂mu) + ∫ x in Omega, ⟪G x, ∇ φ x⟫_ℝ ∂mu := by
  rw [add_comm, ← hu, energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- The $`L^2` pairing on {lean}`B` of a square-integrable {lean}`f` with a test function {lean}`φ`
on {lean}`B` is $`\int_B f \varphi`. -/
private theorem inner_toLp_value_ofTestFunctionₗ {B : Opens (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 (mu.restrict B)) (φ : 𝓓(B, ℝ)) :
    ⟪hf.toLp, W1p.value (W1p.ofTestFunctionₗ mu B 2 φ)⟫_ℝ = ∫ x in B, f x * φ x ∂mu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ]
    with x hx hφx
  rw [hx, hφx]
  simp [mul_comm]

/-- *Weak equations restrict to smaller domains.* Let $`B \subseteq \Omega` be open, let the
coefficients be essentially bounded on {lean}`B`, and let {lean}`ℓ` be a continuous linear
functional on $`H^1(B)`. If $`a(u, \psi) = \mathcal{l}(\varphi)` whenever the test function $`\psi`
on $`\Omega` is a test function $`\varphi` on {lean}`B`, then $`a(u|_B, v) = \mathcal{l}(v)` for
every $`v \in H^1_0(B)`. -/
theorem energyFormH1_restrictL_eq_of_forall_testFunction {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    (ℓ : W1p mu B 2 →L[ℝ] ℝ)
    (hℓ : ∀ (φ : 𝓓(B, ℝ)) (ψ : 𝓓(Omega, ℝ)), (ψ : EuclideanSpace ℝ ι → ℝ) = φ →
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 ψ) = ℓ (W1p.ofTestFunctionₗ mu B 2 φ))
    (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) = ℓ v := by
  set L : W1p mu B 2 →L[ℝ] ℝ := energyFormH1L ha (W1p.restrictL hB u) - ℓ
  have hL : ∀ w, L w = energyFormH1 a 0 0 (W1p.restrictL hB u) w - ℓ w := fun w => by
    simp only [L, sub_apply, energyFormH1L_apply, Pi.zero_def]
  -- The functional `L` is continuous, so it suffices that it vanishes on test functions.
  suffices hzero : (w1p0Submodule mu B 2 : Set (W1p mu B 2)) ⊆ {w | L w = 0} by
    have := hzero v.property
    simp only [mem_ofPred_eq, hL] at this
    linarith
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) fun φ => ?_
  simp only [mem_ofPred_eq, hL, sub_eq_zero]
  -- The zero extension of `φ` from `B` to `Ω` is `φ` regarded as a test function on `Ω`, so
  -- `a(u|_B, φ) = a(u, φ)`.
  have hext : ((W1p0.extendByZeroL hB
      (⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : W1p0 mu B 2) : W1p0 mu Omega 2) :
      W1p mu Omega 2) = W1p.ofTestFunctionₗ mu Omega 2 (TestFunction.monoCLM ℝ φ) := by
    apply Subtype.ext
    rw [W1p0.coe_extendByZeroL]
    exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hB φ
  have hφ := energyFormH1_restrictL a 0 0 hB u ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [hext] at hφ
  rw [hφ]
  exact hℓ φ _ (by rw [TestFunction.monoCLM_apply]; simp [hB])

/-- The weak equation $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div}(G)` on $`\Omega`,
tested against test functions, holds on every open $`B \subseteq \Omega` against all of $`H^1_0(B)`
once {lean}`G` is replaced by $`G - c` for a constant {lean}`c`, provided $`G - c` and {lean}`f` are
square integrable on {lean}`B` and the coefficients are essentially bounded on {lean}`B`: constants
have zero divergence.
-/
theorem forall_energyFormH1_restrictL_eq_inner_add_inner {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (hf : MemLp f 2 (mu.restrict B)) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ⟪hGc.toLp, W1p.gradient (v : W1p mu B 2)⟫_ℝ + ⟪hf.toLp, W1p.value (v : W1p mu B 2)⟫_ℝ := by
  refine (energyFormH1_restrictL_eq_of_forall_testFunction hB ha
    ((innerSL ℝ hGc.toLp).comp W1p.gradient + (innerSL ℝ hf.toLp).comp W1p.value)
    (fun φ ψ hψ => ?_) v).trans (by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply])
  -- A test function on an open set `U` vanishes off `U`, so `∫_U f χ = ∫ f χ`.
  have hfint {U : Opens (EuclideanSpace ℝ ι)} (χ : 𝓓(U, ℝ)) :
      ∫ x in U, f x * χ x ∂mu = ∫ x, f x * χ x ∂mu := by
    simpa only [smul_eq_mul, mul_comm] using setIntegral_smul_eq_integral_smul (μ := mu) (w := f) χ
  -- `a(u, φ) = ∫_Ω ⟪G, ∇φ⟫ + ∫_Ω f φ = ∫_B ⟪G, ∇φ⟫ + ∫_B f φ`.
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_toLp_gradient_ofTestFunctionₗ hGc φ, inner_toLp_value_ofTestFunctionₗ hf φ]
  rw [hu, hfint ψ, hfint φ, hψ, φ.setIntegral_inner_gradient_eq_integral_inner_gradient G
    (φ.tsupport_subset.trans hB),
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient G φ.tsupport_subset]

/-- *Restricting a weak solution, tested against test functions.* The weak equation
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div}(G)` on $`\Omega`, tested against test
functions, holds for the restriction of {lean}`u` to every open $`B \subseteq \Omega`, tested
against test functions on {lean}`B`, provided $`G - c` (for some constant {lean}`c`) and {lean}`f`
are square integrable on {lean}`B` and the coefficients are essentially bounded on {lean}`B`. -/
theorem energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral
    {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (hf : MemLp f 2 (mu.restrict B)) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (W1p.ofTestFunctionₗ mu B 2 φ) =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in B, f x * φ x ∂mu := by
  rw [← inner_toLp_gradient_ofTestFunctionₗ hGc φ, ← inner_toLp_value_ofTestFunctionₗ hf φ]
  exact forall_energyFormH1_restrictL_eq_inner_add_inner hB ha hu hGc hf
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

/-- *Zero extensions of weak solutions.* The zero extension of a weak solution
$`u \in H^1_0(\Omega)` of $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div}(G)` to an open
$`W \supseteq \Omega`, restricted to $`W \cap \Omega`, solves the same equation there, tested
against test functions: it is the restriction of {lean}`u` itself. Only the integrability of the
coefficients, of $`G - c` (for some constant {lean}`c`) and of {lean}`f` on $`W \cap \Omega` is
assumed. This is the form of a zero boundary condition, a function vanishing off $`\Omega` and
solving the equation on $`\Omega`, that boundary regularity estimates take. -/
theorem energyFormH1_restrictL_extendByZeroL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral
    {W : Opens (EuclideanSpace ℝ ι)} (hΩW : Omega ≤ W) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict (W ⊓ Omega)))
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict (W ⊓ Omega)))
    (hf : MemLp f 2 (mu.restrict (W ⊓ Omega))) {u : W1p0 mu Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 (u : W1p mu Omega 2)
        (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu +
        ∫ x in Omega, f x * φ x ∂mu)
    (φ : 𝓓(W ⊓ Omega, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL inf_le_left (W1p0.extendByZeroL hΩW u : W1p mu W 2))
        (W1p.ofTestFunctionₗ mu (W ⊓ Omega) 2 φ) =
      ∫ x in W ⊓ Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu +
        ∫ x in W ⊓ Omega, f x * φ x ∂mu := by
  have hres : W1p.restrictL (inf_le_left : W ⊓ Omega ≤ W)
      (W1p0.extendByZeroL hΩW u : W1p mu W 2) =
      W1p.restrictL inf_le_right (u : W1p mu Omega 2) := by
    conv_rhs => rw [← W1p0.restrictL_extendByZeroL hΩW u]
    rw [W1p.restrictL_restrictL]
  rw [hres]
  exact energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral_inner_add_setIntegral inf_le_right
    ha hu hGc hf φ

/-- The weak equation $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div}(G)` on $`\Omega`,
tested against test functions, holds on every open $`B \subseteq \Omega` against all of $`H^1_0(B)`
once {lean}`G` is replaced by $`G - c` for a constant {lean}`c`, provided $`G - c` is square
integrable on {lean}`B` and the coefficients are essentially bounded on {lean}`B`: constants have
zero divergence. This is the case $`f = 0` of
{name}`forall_energyFormH1_restrictL_eq_inner_add_inner`. -/
theorem forall_energyFormH1_restrictL_eq_inner {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ⟪hGc.toLp, W1p.gradient (v : W1p mu B 2)⟫_ℝ := by
  simpa [MemLp.toLp_zero] using forall_energyFormH1_restrictL_eq_inner_add_inner hB ha (f := 0)
    (fun φ => by simp [hu φ]) hGc MemLp.zero v

/-- The weak equation $`-\partial_i(a^{ij} \partial_j u) = f` on $`\Omega`, tested against test
functions, holds on every open $`B \subseteq \Omega` against all of $`H^1_0(B)`, provided {lean}`f`
is square integrable on {lean}`B` and the coefficients are essentially bounded on {lean}`B`. Nothing
is assumed about {lean}`f` outside {lean}`B`, so this applies to right-hand sides that are only
locally integrable on $`\Omega`. This is the case $`G = 0` of
{name}`forall_energyFormH1_restrictL_eq_inner_add_inner`. -/
theorem forall_energyFormH1_restrictL_eq_setIntegral {B : Opens (EuclideanSpace ℝ ι)}
    (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    (hf : MemLp f 2 (mu.restrict B)) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ∫ x in B, f x * W1p.value (v : W1p mu B 2) x ∂mu := by
  have hGc : MemLp (fun x => (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x - 0) 2
      (mu.restrict B) := MemLp.zero.ae_eq (ae_of_all _ fun x => by simp)
  have hG0 : hGc.toLp = 0 :=
    (hGc.toLp_congr MemLp.zero (ae_of_all _ fun x => by simp)).trans (MemLp.toLp_zero _)
  rw [forall_energyFormH1_restrictL_eq_inner_add_inner hB ha (fun φ => by simp [hu φ]) hGc hf v,
    hG0, inner_zero_left, zero_add, L2.inner_def]
  -- On `B`, the `L²` inner product with `f` is the integral against `f`.
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by
    simp [hx, RCLike.inner_apply, mul_comm])

/-- The weak equation $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div}(G)` on $`\Omega`,
tested against test functions, holds on every open $`B \subseteq \Omega` against all of $`H^1_0(B)`
in integral form, with {lean}`G` shifted by any constant {lean}`c`:
$`a(u, v) = \int_B f v - \int_B \langle -(G - c), \nabla v\rangle`, provided $`G - c` and {lean}`f`
are square integrable on {lean}`B` and the coefficients are essentially bounded on {lean}`B`. This
is the equation $`L(u) = f + \operatorname{div}(-(G - c))` (constants have zero divergence), and
{name}`forall_energyFormH1_restrictL_eq_inner_add_inner` written with integrals. -/
theorem forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner
    {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict B)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu + ∫ x in Omega, f x * φ x ∂mu)
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict B))
    (hf : MemLp f 2 (mu.restrict B)) (v : W1p0 mu B 2) :
    energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p mu B 2) =
      ∫ x in B, f x * W1p.value (v : W1p mu B 2) x ∂mu -
        ∫ x in B, ⟪-(G x - c), W1p.gradient (v : W1p mu B 2) x⟫_ℝ ∂mu := by
  rw [forall_energyFormH1_restrictL_eq_inner_add_inner hB ha hu hGc hf v, L2.inner_def,
    L2.inner_def, sub_eq_add_neg, ← integral_neg, add_comm]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [hGc.coeFn_toLp] with x hx
    rw [hx, inner_neg_left, neg_neg]

/-- On an open $`B \subseteq \Omega`, the restriction of a weak solution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div}(G)` in $`\Omega` solves
$`-\partial_i({a'}^{ij} \partial_j u) = -\operatorname{div}(G)` weakly in {lean}`B` for every
coefficient {lean}`a'` equal to {lean}`a` on {lean}`B`, provided {lean}`a` is bounded on {lean}`B`
and $`G \in L^2(B)`. -/
theorem forall_energyFormH1_restrictL_eq_of_eqOn {B : Opens (EuclideanSpace ℝ ι)} (hB : B ≤ Omega)
    {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (haa' : EqOn a' a B) {M : ℝ} (hM : 0 ≤ M)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hbd : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), ‖matrixBilinearForm (a x)‖ ≤ M)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hG : MemLp G 2 (mu.restrict B)) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a' 0 0 (W1p.restrictL hB u) (W1p.ofTestFunctionₗ mu B 2 φ) =
      ∫ x in B, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  rw [energyFormH1_congr_ae (ae_restrict_of_forall_mem B.isOpen.measurableSet haa') .rfl .rfl,
    forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner hB
      (memLp_energyIntegrand_zero_zero_of_norm_le hM ha hbd) (G := G) (f := 0)
      (fun φ => by simp [hu φ]) (c := 0) (by simp only [sub_zero]; exact hG) MemLp.zero
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
  simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero, inner_neg_left, integral_neg,
    neg_neg, zero_sub]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := B) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- *Global weak solutions of Poisson's equation restrict to weak solutions.* If
$`v \in H^1(\mathbb{R}^n)` solves $`\Delta v = G` weakly, tested against compactly supported smooth
functions, and {lean}`G` agrees on an open set $`\Omega` with $`-F` for some $`F \in L^2(\Omega)`,
then the restriction of {lean}`v` to $`\Omega` is a weak solution of $`-\Delta v = F` on $`\Omega`,
tested against $`H^1_0(\Omega)`. -/
theorem forall_energyFormH1_restrictL_top_eq_setIntegral [DecidableEq ι] {v : W1p mu ⊤ 2}
    {G F : EuclideanSpace ℝ ι → ℝ} (hF : MemLp F 2 (mu.restrict Omega))
    (hGF : G =ᵐ[mu.restrict Omega] fun x => -F x)
    (hv : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪W1p.gradient v x, ∇ φ x⟫_ℝ ∂mu) + ∫ x, G x * φ x ∂mu = 0) :
    ∀ w : W1p0 mu Omega 2, energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL le_top v)
      (w : W1p mu Omega 2) = ∫ x in Omega, F x * W1p.value (w : W1p mu Omega 2) x ∂mu := by
  have hcoeff := memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) 1
  intro w
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (hF.toLp F)
    (W1p.restrictL le_top v)).2 (fun φ => ?_) w).trans (integral_congr_ae ?_)
  · -- Both sides vanish off the support of `φ`, which lies in `Ω`.
    have hglob := hv φ φ.contDiff φ.hasCompactSupport
    have e2 : ∫ x in Omega, G x * φ x ∂mu = ∫ x, G x * φ x ∂mu :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [φ.zero_on_compl hx]
    rw [← φ.setIntegral_inner_gradient_eq_integral_inner_gradient (W1p.gradient v)
      φ.tsupport_subset, ← e2] at hglob
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have h1 : ∫ x in Omega, (matrixBilinearForm ((fun _ => (1 : Matrix ι ι ℝ)) x))
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x)
        (W1p.gradient (W1p.restrictL (show Omega ≤ ⊤ from le_top) v) x) ∂mu =
        ∫ x in Omega, ⟪W1p.gradient v x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ,
        W1p.gradient_restrictL_ae (show Omega ≤ ⊤ from le_top) v] with x hx hx'
      rw [W1p.gradient_ofTestFunctionₗ, hx, hx', matrixBilinearForm_one_apply,
        real_inner_comm]
      exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
    have h2 : ∫ x in Omega, G x * φ x ∂mu = -∫ x in Omega, (hF.toLp F) x * φ x ∂mu := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hGF, hF.coeFn_toLp] with x hx hx'
      rw [hx, hx']
      ring
    rw [h1]
    linarith
  · filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]

end Transfer

end PDE

end TauCeti
