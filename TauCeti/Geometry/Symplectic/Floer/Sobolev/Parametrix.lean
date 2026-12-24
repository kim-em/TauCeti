/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Parametrix
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator on the cylinder is Fredholm in a unitary trivialization

Let $`F` be a finite-dimensional complex inner product space with symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, let $`2 \le p < \infty`, and let
$`D_u : W^{1,p}(\mathbb{R} \times S^1, F) \to L^p(\mathbb{R} \times S^1, F)` be the Sobolev
realization ({name}`TauCeti.SymplecticForm.floerSobolevOperator` at $`p`) of the linearized Floer
operator along a map $`u : \mathbb{R} \times \mathbb{R} \to F`, for Floer data $`(i, K_s, K_t)` with
the complex structure $`i` of $`F` and Hamiltonian perturbations that are cylindrical near the ends:
$`(K_s, K_t) = (0, {H_-}_t)` for $`s \le -R` and $`(0, {H_+}_t)` for $`s \ge R`
({name}`TauCeti.Floer.IsCylindricalNearEnds`). This file proves that $`D_u` is Fredholm whenever the
loops $`u(s, \cdot)` converge uniformly to nondegenerate one-periodic orbits $`x_-` of $`H_-` as
$`s \to -\infty` and $`x_+` of $`H_+` as $`s \to +\infty`
({forward}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical`). The two orbits
may be different, and $`u` need not solve the Floer equation: only its asymptotics matter. Floer
trajectories, with the $`s`-independent data $`(i, 0, H_t)`, are the case $`R = 0`
({forward}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator`); continuation cylinders are the
case of an $`s`-dependent $`K_t` interpolating between $`H_-` and $`H_+`.

The Fredholm property is what makes the Floer moduli spaces finite-dimensional, and its index is
their expected dimension. The case $`p > 2` is the one in which the nonlinear Floer section is
formed, since $`W^{1,p}` embeds into the continuous sections. For $`p = 2` the theorem complements
the finite-dimensional kernel and closed range of
{name}`TauCeti.SymplecticForm.finiteDimensional_ker_floerSobolevOperator_of_cylindrical` and
{name}`TauCeti.SymplecticForm.isClosed_range_floerSobolevOperator_of_cylindrical` with the
finiteness of the cokernel.

The result is an instance of the parametrix theorem on the cylinder,
{name}`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`, whose models
at the ends are the operators at the stationary cylinders over $`x_-` and $`x_+`. These are
invertible from $`W^{1,p}` onto $`L^p` at nondegenerate orbits
({name}`TauCeti.SymplecticForm.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt`), and
the coefficient field of $`D_u` is asymptotic to theirs because $`u(s, \cdot) \to x\pm` uniformly;
the estimates involved do not depend on $`p`.

For $`p = 2` the same parametrix argument is also carried out on Sobolev spaces with an exponential
weight $`e^{\kappa(s)}` whose slope $`c = \kappa'` is continuous and equal to constants $`\delta\pm`
near $`\pm\infty`, where $`D_u` becomes the operator $`D_u - c(s)` on the unweighted spaces
({name}`TauCeti.SymplecticForm.floerWeightedSobolevOperator`); $`D_u` itself is the case $`c = 0`.
The models at the ends are the weighted operators at the stationary cylinders over $`x_-` and $`x_+`
with the constant slopes $`\delta\pm`. These are the stationary cylinder operators
$`\partial s + i (\partial t - (S_t - \delta\pm i))`, $`S_t = dX_{{H\pm}_t}(x\pm(t))`, which are
invertible on $`W^{1,2}` as soon as the shifted fields $`S_t - \delta\pm i` have nondegenerate
return maps ({name}`TauCeti.SymplecticForm.isInvertible_floerWeightedSobolevOperator_comp_snd`);
along an orbit this says that $`\delta\pm` is not an eigenvalue of the asymptotic operator, and at a
nondegenerate orbit it holds for $`\delta\pm = 0`. Because the complex structure is the constant
$`i`, the operator and its models have the same principal part $`\partial s + i \partial t`, and the
derivative of the complex structure does not enter the zeroth-order part. On the ends the
zeroth-order parts are $`-i\, dX_{{H\pm}_t}(u(s, t)) - \delta\pm` and
$`-i\, dX_{{H\pm}_t}(x\pm(t)) - \delta\pm`, which are uniformly close far out because
$`u(s, \cdot) \to x\pm` uniformly and $`dX_{{H\pm}_t}` is uniformly continuous on compact sets. For
the same reason the coefficient field of $`D_u - c(s)` is bounded for any continuous $`u` with these
asymptotics; no condition on the derivatives of $`u` is needed.

For the weighted operator this completes the finite-dimensional kernel and closed range of
{name}`TauCeti.SymplecticForm.finiteDimensional_ker_floerWeightedSobolevOperator_of_cylindrical` and
{name}`TauCeti.SymplecticForm.isClosed_range_floerWeightedSobolevOperator_of_cylindrical` with the
finiteness of the cokernel, in a unitary trivialization. There the asymptotic loops need only be
one-periodic and $`C^1`; the nondegeneracy condition is on the shifted fields at the ends. The index
of the weighted operator is not computed here.

## Main results

* {forward}`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_of_cylindrical`: for data
  $`(i, K_s, K_t)` cylindrical near the ends and a weight slope equal to $`\delta\pm` near
  $`\pm\infty`, $`D_u - c(s)` is Fredholm along any continuous map asymptotic to loops at which the
  shifted fields have nondegenerate return maps;
  {forward}`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator` is the case of a Floer
  trajectory.
* {forward}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical`: for data
  $`(i, K_s, K_t)` cylindrical near the ends and every $`2 \le p < \infty`, $`D_u` is Fredholm on
  $`W^{1,p}` along any continuous map asymptotic to nondegenerate orbits at both ends.
* {forward}`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator`: the case of a Floer trajectory,
  with data $`(i, 0, H_t)`, between nondegenerate orbits of $`H`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm property of
  $`\partial s + J_0 \partial t + S(s, t)` along a Floer trajectory between nondegenerate orbits.
* R. B. Lockhart and R. C. McOwen, _Elliptic differential operators on noncompact manifolds_,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409–447, on the Fredholm property on
  exponentially weighted spaces when the weights avoid the spectra of the asymptotic operators.
-/

public section

noncomputable section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure)

section Constant

/-! ### The coefficient field for a constant complex structure -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a constant complex structure {lean}`J₀`, at a point where the data are those $`(0, H_t)` of
a Floer trajectory, the coefficient field of the linearized Floer operator is that of
$`\partial s + J_0 \partial t - J_0\, dX_{H_t}(u)`. -/
private theorem floerJetCoeff_const_of_eq (ω : SymplecticForm V) (J₀ : V →L[ℝ] V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {H : ℝ → V → ℝ} (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hKs : Ks z = 0)
    (hKt : Kt z = H z.2) :
    ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u z =
      firstOrderJetCoeff J₀ (-J₀.comp (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (u z))) := by
  rw [floerJetCoeff_const, hKs, hKt, Pi.zero_def, hamiltonianVectorField_const]
  simp

/-- Along maps whose loops converge uniformly to a continuous loop {lean}`x`, the maps
$`J_0\, dX_{H_t}(u(s, t))` converge uniformly to $`J_0\, dX_{H_t}(x(t))` for $`t \in [0, 1]`. -/
private theorem tendstoUniformlyOn_comp_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (J₀ : V →L[ℝ] V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V}
    (hx : Continuous x) {u : ℝ × ℝ → V} {l : Filter ℝ}
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1)) :
    TendstoUniformlyOn
      (fun s t ↦ J₀.comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) (u (s, t))))
      (fun t ↦ J₀.comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t))) l (Icc 0 1) := by
  have hP : Continuous fun p : ℝ × V ↦
      J₀.comp (fderiv ℝ (ω.hamiltonianVectorField (H p.1)) p.2) :=
    continuous_const.clm_comp
      (ContDiff.fderiv (f := fun (p : ℝ × V) y ↦ ω.hamiltonianVectorField (H p.1) y)
        ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (K := H) hH).comp
          (contDiff_fst.fst.prodMk contDiff_snd)) (contDiff_snd (n := 0)) (by simp)).continuous
  exact (isCompact_Icc.image (continuous_id.prodMk hx)).comp_tendstoUniformlyOn
    (fun _ _ ↦ hP.continuousAt) hu.graph

/-- *The coefficient field is asymptotic to the model at an end.* For a constant complex structure
{lean}`J₀`, if the data are eventually those $`(0, H_t)` of a Floer trajectory along {lean}`l` and
the loops of {lean}`u` converge uniformly to a continuous loop {lean}`x` along {lean}`l`, then the
coefficient field of the linearized Floer operator along {lean}`u` is eventually uniformly close, on
the strip, to that along the stationary cylinder over {lean}`x`. -/
theorem eventually_norm_floerJetCoeff_sub_lt (ω : SymplecticForm V) (J₀ : V →L[ℝ] V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V}
    (hx : Continuous x) {u : ℝ × ℝ → V} {l : Filter ℝ}
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hK : ∀ᶠ s in l, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = H t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u (s, t) -
        ω.floerJetCoeff (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) (s, t)‖ <
          ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_comp_fderiv_hamiltonianVectorField ω J₀ hH hx hu) ε hε, hK]
    with s hs hKs t ht
  rw [floerJetCoeff_const_of_eq ω J₀ u (hKs t).1 (hKs t).2,
    floerJetCoeff_const_of_eq ω J₀ _ (H := H) rfl rfl]
  refine (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans_lt ?_
  rw [neg_sub_neg, ← dist_eq_norm]
  exact hs t ht

/-- For a constant complex structure {lean}`J₀`, the coefficient field of the linearized Floer
operator along a continuous map {lean}`u` is essentially bounded on the cylinder when the data are
$`C^2` along the graph of {lean}`u` and equal to those $`(0, {H\pm}_t)` of Floer trajectories far
out on the ends, and the loops of {lean}`u` converge uniformly to continuous loops at both ends. -/
theorem memLp_floerJetCoeff_const (ω : SymplecticForm V) (J₀ : V →L[ℝ] V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} (hu : Continuous u)
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    {Hm : ℝ → V → ℝ} (hHm : ContDiff ℝ 2 (uncurry Hm)) {xm : ℝ → V} (hxm : Continuous xm)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hm : ∀ᶠ s in atBot, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = Hm t)
    {Hp : ℝ → V → ℝ} (hHp : ContDiff ℝ 2 (uncurry Hp)) {xp : ℝ → V} (hxp : Continuous xp)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hp : ∀ᶠ s in atTop, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = Hp t) :
    MemLp (ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u) ∞ stripMeasure := by
  set M := ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u
  -- `M` is continuous: it is a continuous function of `dX_{K_s(z)}(u z)` and `dX_{K_t(z)}(u z)`.
  have hM : Continuous M := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    have hu₀ : ContDiffAt ℝ 0 u z := (contDiff_zero.2 hu).contDiffAt
    have hdXs : ContinuousAt (fun z ↦ fderiv ℝ (ω.hamiltonianVectorField (Ks z)) (u z)) z :=
      ((ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) (hKs z)).fderiv
        (f := fun z y ↦ ω.hamiltonianVectorField (Ks z) y) hu₀ le_rfl).continuousAt
    have hdXt : ContinuousAt (fun z ↦ fderiv ℝ (ω.hamiltonianVectorField (Kt z)) (u z)) z :=
      ((ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) (hKt z)).fderiv
        (f := fun z y ↦ ω.hamiltonianVectorField (Kt z) y) hu₀ le_rfl).continuousAt
    rw [show M = _ from funext (floerJetCoeff_const ω J₀ Ks Kt u)]
    exact continuousAt_firstOrderJetCoeff continuousAt_const
      (hdXs.neg.sub (continuousAt_const.clm_comp hdXt))
  -- Far out on each end, `M` converges uniformly to the coefficient field of the model, which
  -- depends only on `t`; so `M` is bounded on the strip.
  have hlim {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V} (hx : Continuous x)
      {l : Filter ℝ} (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
      (hl : ∀ᶠ s in l, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = H t) :
      TendstoUniformlyOn (fun s t ↦ M (s, t)) (fun t ↦ firstOrderJetCoeff J₀
        (-J₀.comp (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)))) l (Icc 0 1) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (eventually_norm_floerJetCoeff_sub_lt ω J₀ hH hx hux hl hε).mono fun s hs t ht ↦ by
        have h := hs t ht
        rwa [floerJetCoeff_const_of_eq ω J₀ (fun w ↦ x w.2) (Ks := fun _ _ ↦ 0)
          (Kt := fun w ↦ H w.2) (H := H) rfl rfl, ← dist_eq_norm, dist_comm] at h
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc hM.continuousOn
    (hlim hHm hxm huxm hm) (hlim hHp hxp huxp hp)
  refine memLp_top_of_bound hM.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with ⟨s, t⟩ hz
  exact hC s t hz.2

end Constant

section Unitary

/-! ### The Fredholm property in a unitary trivialization -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The shifted linearized Floer operator on the cylinder is Fredholm when its end models are
invertible.* Let {lean}`F` be a finite-dimensional complex inner product space, and let the Floer
data $`(i, K_s, K_t)` be cylindrical near the ends, equal to $`(i, 0, {H\pm}_t)` far out, with
$`K_s`, $`K_t` of class $`C^2` along the graph of {lean}`u` and $`H\pm` jointly $`C^2`. Let
{lean}`c` be continuous and equal to $`\delta_-` for $`s \le -R` and to $`\delta_+` for $`s \ge R`,
and let the loops of the continuous map {lean}`u` converge uniformly on $`[0, 1]` to continuous
loops $`x\pm` at the ends. If, for some $`p < \infty`, the operators $`D - \delta\pm` at the
stationary cylinders over $`x\pm` are invertible from $`W^{1,p}` to $`L^p`, then
$`D_u - c(s) : W^{1,p} \to L^p` is Fredholm, by
{name}`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`.
-/
private theorem isFredholm_jetOperator_floerJetCoeff_sub_smul_fst_of_isInvertible
    (ω : SymplecticForm F) {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Ks
      Kt (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Hm Hp R u)
    (hu : Continuous u) {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) (hHm : ContDiff ℝ 2 (uncurry Hm)) {xm : ℝ → F}
    (hxm : Continuous xm) (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hHp : ContDiff ℝ 2 (uncurry Hp)) {xp : ℝ → F} (hxp : Continuous xp)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hDm : ((jetOperator p stripMeasure fun z ↦ ω.floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ Hm w.2) (fun w ↦ xm w.2) z - δm • fst ℝ F (F × F)).comp
          (W1p F p).subtypeL).IsInvertible)
    (hDp : ((jetOperator p stripMeasure fun z ↦ ω.floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ Hp w.2) (fun w ↦ xp w.2) z - δp • fst ℝ F (F × F)).comp
          (W1p F p).subtypeL).IsInvertible) :
    ((jetOperator p stripMeasure fun z ↦ ω.floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt u z - c z.1 • fst ℝ F (F × F)).comp (W1p F p).subtypeL).IsFredholm := by
  set J₀ := (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
  -- Far out on the ends the data are those of the Floer trajectories of `H₋` and `H₊`.
  have hm := hcyl.eventually_atBot_hamiltonian_eq
  have hp := hcyl.eventually_atTop_hamiltonian_eq
  -- The model coefficients are those of stationary cylinder operators, so they are bounded.
  have hmodel {H : ℝ → F → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → F} (hx : Continuous x)
      (δ : ℝ) : MemLp (fun z ↦ ω.floerJetCoeff (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ x w.2) z - δ • fst ℝ F (F × F)) ∞ stripMeasure := by
    simp only [J₀, floerJetCoeff_sub_smul_fst_eq_stationaryJetCoeff]
    exact Floer.memLp_stationaryJetCoeff continuous_const
      ((ω.continuous_fderiv_hamiltonianVectorField_comp hH hx).sub continuous_const)
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_eventually_eq hc
    (eventually_atBot.2 ⟨-R, hcm⟩) (eventually_atTop.2 ⟨R, hcp⟩)
  -- All three operators have the principal part `∂s + i ∂t`.
  have hprin {Ks' Kt' : ℝ × ℝ → F → ℝ} {u' : ℝ × ℝ → F} (z : ℝ × ℝ) (r : ℝ) (a b : F) :
      (ω.floerJetCoeff (fun _ _ ↦ J₀) Ks' Kt' u' z - r • fst ℝ F (F × F)) (0, a, b) =
        a + J₀ b := by
    simp [floerJetCoeff_apply]
  refine isFredholm_jetOperator_comp_subtypeL_of_isInvertible hp_top
    (memLp_floerJetCoeff_sub_smul_fst ω (memLp_floerJetCoeff_const ω J₀ hu
      hcyl.contDiffAt_hamiltonianS hcyl.contDiffAt_hamiltonianT hHm hxm huxm hm hHp
      hxp huxp hp) hc.measurable hB)
    (hmodel hHm hxm δm) (hmodel hHp hxp δp) hDm hDp
    (.of_forall fun z a b ↦ by rw [hprin, hprin]) (.of_forall fun z a b ↦ by rw [hprin, hprin])
    (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  -- Where the slope is constant, the coefficient field is asymptotic to the models at the ends.
  · obtain ⟨S, hS⟩ := eventually_atBot.1
      (eventually_norm_floerJetCoeff_sub_lt ω J₀ hHm hxm huxm hm hε)
    refine ⟨max (-S) R, ?_⟩
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzS
    rw [hcm z.1 (by linarith [le_max_right (-S) R]), sub_sub_sub_cancel_right]
    exact (hS z.1 (by linarith [le_max_left (-S) R]) z.2 hz.2).le
  · obtain ⟨S, hS⟩ := eventually_atTop.1
      (eventually_norm_floerJetCoeff_sub_lt ω J₀ hHp hxp huxp hp hε)
    refine ⟨max S R, ?_⟩
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzS
    rw [hcp z.1 (by linarith [le_max_right S R]), sub_sub_sub_cancel_right]
    exact (hS z.1 (by linarith [le_max_left S R]) z.2 hz.2).le

/-- *The weighted linearized Floer operator on the cylinder is Fredholm in a unitary
trivialization.* Let {lean}`F` be a finite-dimensional complex inner product space whose symplectic
form {lean}`ω` is $`\operatorname{Im} \langle \cdot, \cdot \rangle`, and let the Floer data
$`(i, K_s, K_t)`, with the complex structure $`i` of {lean}`F`, be cylindrical near the ends: equal
to $`(i, 0, {H_-}_t)` for $`s \le -R` and to $`(i, 0, {H_+}_t)` for $`s \ge R`, with $`K_s`, $`K_t`
of class $`C^2` along the graph of {lean}`u`. Let $`H\pm` be one-periodic, jointly $`C^3`
time-dependent Hamiltonians and $`x\pm` one-periodic $`C^1` loops, and let the slope {lean}`c` of
the weight be continuous and equal to $`\delta_-` for $`s \le -R` and to $`\delta_+` for $`s \ge R`,
where the shifted fields $`dX_{{H\pm}_t}(x\pm(t)) - \delta\pm i` have nondegenerate return maps; for
orbits $`x\pm` of $`H\pm` this says that $`\delta\pm` are not eigenvalues of the asymptotic
operators at $`x\pm`. If {lean}`u` is a continuous map whose loops $`u(s, \cdot)` converge uniformly
on $`[0, 1]` to $`x_-` as $`s \to -\infty` and to $`x_+` as $`s \to +\infty`, then the realization
$`D_u - c(s) : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the
linearized Floer operator conjugated by the weight $`e^{\kappa(s)}`, $`\kappa' = c`, is Fredholm. -/
theorem isFredholm_floerWeightedSobolevOperator_of_cylindrical (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {R : ℝ}
    {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Ks
      Kt (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Hm Hp R u)
    (hu : Continuous u) {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp)
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ContDiff ℝ 1 xm) (hxmper : Periodic xm 1)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) 1 :
          F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ContDiff ℝ 1 xp) (hxpper : Periodic xp 1)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) 1 :
          F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1)) :
    (ω.floerWeightedSobolevOperator
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt u c).IsFredholm := by
  -- The models at the ends, the weighted operators at the stationary cylinders over `x₋` and `x₊`
  -- with the constant slopes `δ₋` and `δ₊`, are invertible.
  have hDm := ω.isInvertible_floerWeightedSobolevOperator_comp_snd hω hHm hHmper hxm hxmper hdetm
  have hDp := ω.isInvertible_floerWeightedSobolevOperator_comp_snd hω hHp hHpper hxp hxpper hdetp
  simp only [floerWeightedSobolevOperator_def] at hDm hDp ⊢
  exact isFredholm_jetOperator_floerJetCoeff_sub_smul_fst_of_isInvertible ω hcyl hu hc hcm hcp
    (hHm.of_le (by norm_num)) hxm.continuous huxm (hHp.of_le (by norm_num)) hxp.continuous huxp
    ENNReal.ofNat_ne_top hDm hDp

/-- *The weighted linearized Floer operator along a Floer trajectory is Fredholm in a unitary
trivialization.* Let {lean}`F` be a finite-dimensional complex inner product space whose symplectic
form {lean}`ω` is $`\operatorname{Im} \langle \cdot, \cdot \rangle`, let {lean}`H` be a
one-periodic, jointly $`C^3` time-dependent Hamiltonian and $`x\pm` one-periodic $`C^1` loops, and
let the slope {lean}`c` of the weight be continuous and equal to $`\delta_-` for $`s \le -R` and to
$`\delta_+` for $`s \ge R`, where the shifted fields $`dX_{H_t}(x\pm(t)) - \delta\pm i` have
nondegenerate return maps. For the $`s`-independent Floer data $`(i, 0, H_t)` and a continuous map
{lean}`u` whose loops converge uniformly on $`[0, 1]` to $`x_-` as $`s \to -\infty` and to $`x_+` as
$`s \to +\infty`, the realization
$`D_u - c(s) : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the
linearized Floer operator conjugated by the weight $`e^{\kappa(s)}`, $`\kappa' = c`, is Fredholm. -/
theorem isFredholm_floerWeightedSobolevOperator (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : ℝ → F → ℝ} (hH : ContDiff ℝ 3 (uncurry H))
    (hHper : Periodic H 1) {xm xp : ℝ → F} (hxm : ContDiff ℝ 1 xm) (hxmper : Periodic xm 1)
    (hxp : ContDiff ℝ 1 xp) (hxpper : Periodic xp 1) {u : ℝ × ℝ → F} (hu : Continuous u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    {c : ℝ → ℝ} (hc : Continuous c) {R δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xm t) -
        δm • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) 1 :
          F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t) -
        δp • (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) 1 :
          F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    (ω.floerWeightedSobolevOperator
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u c).IsFredholm :=
  ω.isFredholm_floerWeightedSobolevOperator_of_cylindrical hω
    (Floer.isCylindricalNearEnds_comp_snd (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      contDiff_const (hH.of_le (by norm_num)) (R := R) u) hu hc hcm hcp hH hHper hxm hxmper hdetm
    huxm hH hHper hxp hxpper hdetp huxp

/-- *The linearized Floer operator on the cylinder is Fredholm on $`W^{1,p}` in a unitary
trivialization.* Let {lean}`F` be a finite-dimensional complex inner product space whose symplectic
form {lean}`ω` is $`\operatorname{Im} \langle \cdot, \cdot \rangle`, and let the Floer data
$`(i, K_s, K_t)`, with the complex structure $`i` of {lean}`F`, be cylindrical near the ends: equal
to $`(i, 0, {H_-}_t)` for $`s \le -R` and to $`(i, 0, {H_+}_t)` for $`s \ge R`, with $`K_s`, $`K_t`
of class $`C^2` along the graph of {lean}`u`. Let $`H\pm` be one-periodic, jointly $`C^3`
time-dependent Hamiltonians whose suspended vector fields are globally Lipschitz, and let $`x\pm` be
one-periodic orbits of $`H\pm` with $`x\pm(0)` a nondegenerate fixed point of the time-one map. If
{lean}`u` is a continuous map whose loops $`u(s, \cdot)` converge uniformly on $`[0, 1]` to $`x_-`
as $`s \to -\infty` and to $`x_+` as $`s \to +\infty`, then for every $`2 \le p < \infty` the
realization $`D_u : W^{1,p}(\mathbb{R} \times S^1, F) \to L^p(\mathbb{R} \times S^1, F)` of the
linearized Floer operator is Fredholm. -/
theorem isFredholm_floerSobolevOperator_of_cylindrical (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {R : ℝ}
    {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Ks
      Kt (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Hm Hp R u)
    (hu : Continuous u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        Ks Kt u).IsFredholm := by
  -- The models: the operators at the stationary cylinders over `x₋` and `x₊`, invertible on
  -- `W^{1,p}` since the orbits are nondegenerate.
  have hDm := ω.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt hXm hHm hHmper hxm
    hxmper hω hndm hp hpt
  have hDp := ω.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt hXp hHp hHpper hxp
    hxpper hω hndp hp hpt
  simp only [floerSobolevOperator_def] at hDm hDp ⊢
  -- This is the case of the zero slope.
  simpa only [zero_smul, sub_zero] using
    isFredholm_jetOperator_floerJetCoeff_sub_smul_fst_of_isInvertible ω hcyl hu (c := fun _ ↦ 0)
      continuous_const (δm := 0) (δp := 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (hHm.of_le (by norm_num)) (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
        (hHm.of_le (by norm_num)) hxm).continuous huxm (hHp.of_le (by norm_num))
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHp.of_le (by norm_num))
        hxp).continuous huxp hpt (by simpa only [zero_smul, sub_zero] using hDm)
      (by simpa only [zero_smul, sub_zero] using hDp)

/-- *The linearized Floer operator along a Floer trajectory is Fredholm on $`W^{1,p}` in a unitary
trivialization.* Let {lean}`F` be a finite-dimensional complex inner product space whose symplectic
form {lean}`ω` is $`\operatorname{Im} \langle \cdot, \cdot \rangle`, and let {lean}`H` be a
one-periodic, jointly $`C^3` time-dependent Hamiltonian whose suspended vector field is globally
Lipschitz, with one-periodic orbits $`x_-` and $`x_+` whose initial points are nondegenerate fixed
points of the time-one map. For the $`s`-independent Floer data $`(i, 0, H_t)` and a continuous map
{lean}`u` whose loops converge uniformly on $`[0, 1]` to $`x_-` as $`s \to -\infty` and to $`x_+` as
$`s \to +\infty`, the realization
$`D_u : W^{1,p}(\mathbb{R} \times S^1, F) \to L^p(\mathbb{R} \times S^1, F)` of the linearized Floer
operator is Fredholm for every $`2 \le p < \infty`. -/
theorem isFredholm_floerSobolevOperator (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : ℝ → F → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : Continuous u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm :=
  ω.isFredholm_floerSobolevOperator_of_cylindrical hω
    (Floer.isCylindricalNearEnds_comp_snd (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      contDiff_const (hH.of_le (by norm_num)) (R := 0) u) hu hX hH
    hHper hxm hxmper hndm huxm hX hH hHper hxp hxpper hndp huxp hp hpt

end Unitary

end TauCeti.SymplecticForm
