/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Giada Franz
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import scripts.DocRoles

set_option doc.verso true

/-!
# Integration in polar coordinates

Let $`E` be a nontrivial finite-dimensional real normed space of dimension $`d` with an additive
Haar measure $`\mu`. Mathlib's
{name}`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` identifies $`\mu` on
$`E \setminus \{0\}` with the product of the surface measure
{name (full := MeasureTheory.Measure.toSphere)}`Measure.toSphere` of $`\mu` on the unit sphere and
the radial measure $`r^{d - 1} dr` on $`(0, \infty)`, but upstream only integrates radial functions
against it ({name}`MeasureTheory.integral_fun_norm_addHaar`). This file records the integral formula
for an arbitrary integrable function, in both orders of integration,

$`\int f(x) \, d\mu(x) = \int_{u \in S} \int_{r \in (0, \infty)} r^{d - 1} \cdot f(r \cdot u) \, dr \, d\operatorname{toSphere}(\mu)(u)`
$`= \int_{r \in (0, \infty)} r^{d - 1} \cdot \int_{u \in S} f(r \cdot u) \, d\operatorname{toSphere}(\mu)(u) \, dr`,

and uses the first for a radial fundamental theorem of calculus: for a $`C^1` function $`f` with
compact support,

$`\int \|x\|^{-d} \cdot f'(x)(x) \, d\mu(x) = -(d \cdot \mu(\operatorname{ball}(0, 1))) \cdot f(0)`.

In the language of distributions the second formula says that the vector field $`x / \|x\|^d` has
divergence $`d \, \mu(\operatorname{ball}(0, 1)) \, \delta_0`; it is the flux computation behind the
fundamental solution of the Laplacian.

Measurable sets with null positive-ray slices are Haar-null; radial graphs are a special case.
Haar almost-everywhere predicates also transfer to sphere directions and positive radii.

Public formalization references:
[lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).

## Main declarations

* {forward}`TauCeti.integral_volumeIoiPow`: integration against Mathlib's radial measure
  {forward_lean}`MeasureTheory.Measure.volumeIoiPow k` is integration on $`(0, \infty)` against the
  weight $`r^k`.
* {forward}`TauCeti.integral_eq_integral_toSphere_integral_Ioi`: integration in polar coordinates,
  with the sphere variable outermost.
* {forward}`TauCeti.integral_eq_integral_Ioi_integral_toSphere`: integration in polar coordinates,
  with the radial variable outermost.
* {forward}`TauCeti.integrable_iff_integrable_prod_toSphere`: a function is integrable if and only
  if its transport to the product of the unit sphere and the positive half-line is integrable.
* {forward}`TauCeti.lintegral_volumeIoiPow`,
  {forward}`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`: the analogues of the first two
  for nonnegative functions, with no integrability hypothesis.
* {forward}`TauCeti.lintegral_fun_norm_addHaar`: the lower integral of a radial function
  $`x \mapsto f \|x\|` is
  $`d \, \mu(\operatorname{ball}(0, 1)) \int^{-}_{r \in (0, \infty)} r^{d-1} f(r)`;
  {forward}`TauCeti.setLIntegral_preimage_norm_Ioo_le` bounds its integral over an annulus.
* {forward}`TauCeti.quasiMeasurePreserving_norm`: the norm maps $`\mu` to a measure absolutely
  continuous with respect to Lebesgue measure on $`\mathbb{R}`, so almost-everywhere properties of
  radii hold at almost every point; {forward}`TauCeti.ae_restrict_preimage_norm` is the restricted
  form.
* {forward}`TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self`: the radial fundamental
  theorem of calculus.
* {forward}`ContinuousOn.integral_toSphere_smul`: the sphere integrals
  $`r \mapsto \int_{u \in S} f(r \cdot u)` depend continuously on the radius $`r \in [0, R]` when
  $`f` is continuous on the closed ball of radius $`R`;
  {forward}`ContinuousOn.integral_toSphere_smul_uncurry` allows the integrand to depend on the
  direction $`u` as well, and the radius to range over $`[a, R]` for $`f` continuous on a shell.
* {forward}`ContinuousOn.integrable_toSphere_comp_add_smul`: a function continuous on
  $`\operatorname{closedBall}(x, r)` is integrable over the sphere of radius $`r` about $`x`,
  parametrized by the unit sphere.
* {forward}`TauCeti.setIntegral_ball_zero_eq_integral_Ioo`,
  {forward}`TauCeti.integral_Ioo_pow_mul_toSphere_real_univ`: integration over a ball about the
  origin in polar coordinates, and the corresponding formula for the measure of the ball.
* {forward}`TauCeti.mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere`,
  {forward}`TauCeti.setIntegral_ball_zero_le_mul_of_forall_integral_toSphere_le`: a lower or upper
  bound on the sphere integrals at every smaller radius gives the same bound on the ball integral.
* {forward}`TauCeti.setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo`: integration over a
  spherical shell about the origin in polar coordinates.
* {forward}`TauCeti.integrableOn_fun_norm_sub_addHaar`: a function of the distance to a point $`c`
  is integrable on a ball about $`c` if and only if its radial integrand is integrable.
* {forward}`TauCeti.setIntegral_ball_fun_norm_addHaar`: the integral of a radial function over a
  ball about the origin in polar coordinates.
* {forward}`MeasureTheory.LocallyIntegrable.locallyIntegrableOn_Ioi_of_comp_norm`: the profile of a
  locally integrable radial function is locally integrable on $`(0, \infty)`.
* {forward}`TauCeti.integrable_iff_integrableOn_Ioi_of_radial`,
  {forward}`TauCeti.integral_eq_smul_integral_Ioi_of_radial`,
  {forward}`TauCeti.integral_eq_mul_integral_Ioi_of_radial`: integrability and polar-coordinate
  integral of a radial function along a unit ray.
* {forward}`LinearIsometryEquiv.map_toSphere`: a linear isometric equivalence carries the surface
  measure of $`\mu` to the surface measure of the image of $`\mu`.
* {forward}`MeasureTheory.Measure.isNegInvariant_toSphere`,
  {forward}`MeasureTheory.Measure.integral_coe_toSphere`,
  {forward}`MeasureTheory.Measure.integral_inner_coe_toSphere`: the sphere measure is antipodally
  invariant and has barycentre zero.
* {forward}`MeasureTheory.Measure.toSphere_singleton`: points are null in dimension at least two.
* {forward}`ContinuousOn.hasDerivAt_setIntegral_ball`: the derivative in the radius of the integral
  of a continuous function over a ball is its integral over the sphere of that radius.
* {forward}`ContDiff.hasDerivAt_integral_toSphere_add_smul`: the derivative in the radius of the
  integral of a $`C^1` function over a sphere is the integral of its radial derivative.

The antipodal-invariance and singleton lemmas are adapted from Giada Franz's local
formalization of Hersch's balancing lemma.
-/

public section

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reconstruct a nonzero vector from its unit direction and positive radius. -/
theorem homeomorphUnitSphereProd_snd_smul_fst (x : ({0}ᶜ : Set E)) :
    ((homeomorphUnitSphereProd E x).2 : ℝ) •
      ((homeomorphUnitSphereProd E x).1 : E) = (x : E) := by
  simpa only [homeomorphUnitSphereProd_symm_apply_coe] using
    congrArg (fun y : ({0}ᶜ : Set E) ↦ (y : E))
      ((homeomorphUnitSphereProd E).symm_apply_apply x)

end TauCeti

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integration against {lean}`MeasureTheory.Measure.volumeIoiPow k` is integration on
$`(0, \infty)` against the weight $`r^k`. -/
theorem integral_volumeIoiPow (k : ℕ) (h : ℝ → F) :
    ∫ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow k) = ∫ r in Ioi (0 : ℝ), r ^ k • h r := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
      (measurable_subtypeVal.pow_const k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_subtype_comap measurableSet_Ioi fun r ↦ (ENNReal.ofReal (r ^ k)).toReal • h r]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]

/-- Lower Lebesgue integration against {lean}`MeasureTheory.Measure.volumeIoiPow k` is integration
on $`(0, \infty)` against the weight $`r^k`. No measurability hypothesis is needed. -/
theorem lintegral_volumeIoiPow (k : ℕ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow k) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) * h r := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_subtypeVal.pow_const k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_subtype_comap measurableSet_Ioi (fun r ↦ ENNReal.ofReal (r ^ k) * h r)]
  simp only [Pi.mul_apply]

/-- Radial-weight almost everywhere agrees with Lebesgue almost everywhere on positive radii. -/
theorem ae_volumeIoiPow_iff (k : ℕ) (P : ℝ → Prop) :
    (∀ᵐ t : Ioi (0 : ℝ) ∂Measure.volumeIoiPow k, P t) ↔
      ∀ᵐ t : ℝ, 0 < t → P t := by
  rw [Measure.volumeIoiPow, ae_withDensity_iff (by fun_prop)]
  -- The density `ENNReal.ofReal (t ^ k)` is positive at every positive radius `t`.
  refine (eventually_congr (ae_of_all _ fun t : Ioi (0 : ℝ) ↦
    imp_iff_right (ENNReal.ofReal_pos.mpr (pow_pos t.property _)).ne')).trans ?_
  exact (ae_restrict_iff_subtype measurableSet_Ioi).symm.trans (ae_restrict_iff' measurableSet_Ioi)

/-- *Integration in polar coordinates*, for nonnegative functions. A measurable function
$`f : E \to \mathbb{R}\ge0\infty` on a finite-dimensional real normed space is integrated by first
integrating along each ray $`r \mapsto r \cdot u`, against the radial Jacobian $`r^{d - 1}`, and
then over the unit sphere against {lean}`μ.toSphere`. No integrability hypothesis is needed. -/
theorem lintegral_eq_lintegral_toSphere_lintegral_Ioi {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E))) ∂μ.toSphere := by
  calc ∫⁻ x, f x ∂μ = ∫⁻ x : ({0}ᶜ : Set E), f x ∂(μ.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
          ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
        rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (homeomorphUnitSphereProd E).measurableEmbedding]
        refine lintegral_congr fun x ↦ ?_
        exact (congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)).symm
    _ = _ := by
        have hm : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ (p.2 : ℝ) • (p.1 : E) := by
          fun_prop
        refine (lintegral_prod _ (hf.comp hm).aemeasurable).trans (lintegral_congr fun u ↦ ?_)
        exact lintegral_volumeIoiPow _ fun r ↦ f (r • (u : E))

/-- *Integration of a radial function in polar coordinates*, for nonnegative functions: for a
measurable $`f : \mathbb{R} \to \mathbb{R}\ge0\infty`,
$`\int^{-} f(\|x\|) \, d\mu(x) = d \, \mu(\operatorname{ball}(0, 1)) \int^{-}_{r \in (0, \infty)} r^{d - 1} f(r)`.
This is the lower-integral analogue of Mathlib's {name}`MeasureTheory.integral_fun_norm_addHaar`,
which stays meaningful (possibly $`\infty`) when $`f \circ \|\cdot\|` is not integrable. -/
theorem lintegral_fun_norm_addHaar {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = Module.finrank ℝ E * μ (ball 0 1) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun x ↦ f ‖x‖)
    (hf.comp measurable_norm)]
  -- Along every unit ray the integrand is `r ^ (d - 1) f r`, independently of the direction.
  have hray (u : sphere (0 : E) 1) :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f ‖r • (u : E)‖ =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
  simp_rw [hray, lintegral_const, μ.toSphere_apply_univ]
  exact mul_comm _ _

/-- *The polar bound on an annulus.* For measurable $`f : \mathbb{R} \to \mathbb{R}\ge0\infty`, the
integral of $`f \|x\|` over the annulus $`a < \|x\| < b` is at most
$`d \, \mu(\operatorname{ball}(0, 1)) \, b^{d-1} \int_a^b f`. -/
theorem setLIntegral_preimage_norm_Ioo_le {a b : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, f ‖x‖ ∂μ ≤
      Module.finrank ℝ E * μ (ball 0 1) * ENNReal.ofReal (b ^ (Module.finrank ℝ E - 1)) *
        ∫⁻ r in Ioo a b, f r := by
  rw [← lintegral_indicator (measurableSet_Ioo.preimage measurable_norm)]
  simp only [← Function.comp_apply (f := f), indicator_comp_right]
  rw [lintegral_fun_norm_addHaar (hf.indicator measurableSet_Ioo), mul_assoc _ (ENNReal.ofReal _),
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr _ * ?_
  -- On `(0, ∞)` the weight `rᵈ⁻¹` is at most `bᵈ⁻¹` wherever the integrand is nonzero.
  refine (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  by_cases hrab : r ∈ Ioo a b
  · simp only [indicator_of_mem hrab]
    gcongr ?_ * _
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mem_Ioi.1 hr).le hrab.2.le _)
  · simp [indicator_of_notMem hrab]

/-- *The norm is quasi-measure-preserving* from an additive Haar measure on a nontrivial
finite-dimensional space to Lebesgue measure on $`\mathbb{R}`: the points whose norm lies in a null
set of radii form a {lean}`μ`-null set. So an almost-everywhere property of radii holds at almost
every point of {lean}`E` through $`\|x\|`. -/
theorem quasiMeasurePreserving_norm : QuasiMeasurePreserving (fun x : E ↦ ‖x‖) μ volume := by
  refine ⟨measurable_norm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply measurable_norm hs, ← lintegral_indicator_one (measurable_norm hs)]
  simp only [← Pi.one_comp (fun x : E ↦ ‖x‖), indicator_comp_right]
  rw [lintegral_fun_norm_addHaar (measurable_one.indicator hs)]
  -- The radial integrand vanishes off the null set `s`.
  have h0 : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * s.indicator 1 r = 0 :=
    (lintegral_congr_ae ((ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hs0)).mono
      fun r hr ↦ by simp [Set.indicator_of_notMem hr])).trans lintegral_zero
  rw [h0, mul_zero]

/-- *Almost-everywhere properties of radii lift through the norm.* If $`P(r)` holds for almost every
$`r \in S`, then $`P \|x\|` holds for {lean}`μ`-almost every $`x` with $`\|x\| \in S`. This is the
restricted form of {name}`TauCeti.quasiMeasurePreserving_norm`. -/
theorem ae_restrict_preimage_norm {S : Set ℝ} (hS : MeasurableSet S) {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂volume.restrict S, P r) :
    ∀ᵐ x ∂μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' S), P ‖x‖ :=
  (ae_restrict_iff' (measurable_norm hS)).2
    (quasiMeasurePreserving_norm.ae ((ae_restrict_iff' hS).1 hP))

omit [NormedSpace ℝ F] [Nontrivial E] in
/-- *Polar coordinates for integrability.* A function is integrable for {lean}`μ` if and only if its
transport $`(u, r) \mapsto f (r \cdot u)` is integrable for the product of {lean}`μ.toSphere` and
the radial measure. -/
theorem integrable_iff_integrable_prod_toSphere (f : E → F) :
    Integrable f μ ↔
      Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E)))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : E) 0] using norm_eq_of_mem_sphere θ⟩
    exact iff_of_true .of_subsingleton .of_isEmpty
  have hg : (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E))) ∘
      homeomorphUnitSphereProd E = f ∘ Subtype.val :=
    funext fun x ↦ congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd E).measurableEmbedding, hg,
    ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl, IntegrableOn,
    restrict_compl_singleton]

/-- The polar-coordinate identification of {lean}`μ` with the product of {lean}`μ.toSphere` and the
radial measure, for an integrable function: the transported integrand is integrable for the product
measure, and integrates to {lean}`∫ x, f x ∂μ`. -/
theorem integrable_and_integral_eq_integral_prod_toSphere (f : E → F)
    (hf : Integrable f μ) :
    Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E)))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) ∧
      ∫ x, f x ∂μ = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  set k := Module.finrank ℝ E - 1
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  set g : sphere (0 : E) 1 × Ioi (0 : ℝ) → F := fun p ↦ f ((p.2 : ℝ) • (p.1 : E))
  refine ⟨(integrable_iff_integrable_prod_toSphere f).1 hf, ?_⟩
  calc ∫ x, f x ∂μ = ∫ x : ({0}ᶜ : Set E), f x ∂(μ.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f,
          restrict_compl_singleton]
    _ = ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow k)) := by
        rw [← hmp.integral_comp hemb g]
        exact integral_congr_ae (ae_of_all _ fun x ↦
          (congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)).symm)

/-- *Integration in polar coordinates.* An integrable function on a finite-dimensional real normed
space is integrated by first integrating along each ray $`r \mapsto r \cdot u`, against the radial
Jacobian $`r^{d - 1}`, and then over the unit sphere against {lean}`μ.toSphere`. -/
theorem integral_eq_integral_toSphere_integral_Ioi (f : E → F) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ u : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ E - 1) • f (r • (u : E))) ∂μ.toSphere := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_toSphere f hf
  rw [heq, integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun u ↦
    integral_volumeIoiPow (Module.finrank ℝ E - 1) fun r ↦ f (r • (u : E)))

/-- *Integration in polar coordinates, radial variable outermost.* An integrable function on a
finite-dimensional real normed space is integrated by first integrating over the sphere of radius
$`r` (parametrized by the unit sphere against {lean}`μ.toSphere`), and then in $`r` against the
radial Jacobian $`r^{d - 1}`. -/
theorem integral_eq_integral_Ioi_integral_toSphere (f : E → F) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_toSphere f hf
  rw [heq, integral_prod_symm _ hint]
  exact integral_volumeIoiPow (Module.finrank ℝ E - 1)
    fun r ↦ ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere

omit [Nontrivial E] in
/-- The integral over the sphere of radius $`r` about the origin, parametrized by the unit sphere,
of a function $`g (r \cdot u) u` of the point and of the direction depends continuously on
$`r \in [a, R]`, $`0 \le a`, when {lean}`g` is jointly continuous on
{lean}`(closedBall 0 R \ ball 0 a) ×ˢ sphere 0 1`. -/
theorem _root_.ContinuousOn.integral_toSphere_smul_uncurry {g : E → E → F} {a R : ℝ} (ha : 0 ≤ a)
    (hg : ContinuousOn (Function.uncurry g)
      ((closedBall (0 : E) R \ ball 0 a) ×ˢ sphere (0 : E) 1)) :
    ContinuousOn (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, g (r • (u : E)) u ∂μ.toSphere)
      (Icc a R) := by
  obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : E) R).diff isOpen_ball).prod
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hg
  have hmem : ∀ r ∈ Icc a R, ∀ u : sphere (0 : E) 1,
      (r • (u : E), (u : E)) ∈ (closedBall (0 : E) R \ ball 0 a) ×ˢ sphere (0 : E) 1 := by
    intro r hr u
    have hn : ‖r • (u : E)‖ = r := norm_smul_of_mem_sphere (ha.trans hr.1) u
    exact ⟨⟨mem_closedBall_zero_iff.2 (hn.trans_le hr.2),
      fun h ↦ (mem_ball_zero_iff.1 h).not_ge (hn.symm ▸ hr.1)⟩, u.property⟩
  refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (integrable_const C) (ae_of_all _ fun u ↦ ?_)
  · exact (hg.comp_continuous ((continuous_const.smul continuous_subtypeVal).prodMk
      continuous_subtypeVal) (hmem r hr)).aestronglyMeasurable
  · exact ae_of_all _ fun u ↦ hC _ (hmem r hr u)
  · exact hg.comp ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
      fun r hr ↦ hmem r hr u

omit [Nontrivial E] in
/-- The integral of {lean}`f` over the sphere of radius $`r` about the origin, parametrized by the
unit sphere, depends continuously on $`r \in [0, R]` when {lean}`f` is continuous on the closed ball
of radius {lean}`R`. -/
theorem _root_.ContinuousOn.integral_toSphere_smul {f : E → F} {R : ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) R)) :
    ContinuousOn (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere) (Icc 0 R) :=
  ContinuousOn.integral_toSphere_smul_uncurry le_rfl (g := fun x _ ↦ f x)
    (hf.comp continuousOn_fst fun _ hp ↦ hp.1.1)

omit [Nontrivial E] [NormedSpace ℝ F] in
/-- A function continuous on {lean}`closedBall x r`, $`0 \le r`, is integrable over the sphere of
radius {lean}`r` about {lean}`x`, parametrized by the unit sphere through
$`\theta \mapsto x + r \cdot \theta`. -/
theorem _root_.ContinuousOn.integrable_toSphere_comp_add_smul {f : E → F} {x : E} {r : ℝ}
    (hf : ContinuousOn f (closedBall x r)) (hr : 0 ≤ r) :
    Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))) μ.toSphere :=
  (hf.comp_continuous (by fun_prop) fun θ ↦ by
    simp [dist_eq_norm, norm_smul_of_mem_sphere hr θ]).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- *Integration over a ball in polar coordinates.* For {lean}`f` integrable on the ball
{lean}`ball 0 R`, the integral of {lean}`f` over {lean}`ball 0 R` is the integral over the radii
$`s \in (0, R)` of the sphere integrals, against the radial Jacobian $`s^{d - 1}`. -/
theorem setIntegral_ball_zero_eq_integral_Ioo {f : E → F} {R : ℝ}
    (hf : IntegrableOn f (ball (0 : E) R) μ) :
    ∫ x in ball (0 : E) R, f x ∂μ = ∫ s in Ioo 0 R, s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere := by
  have hint : Integrable ((ball (0 : E) R).indicator f) μ :=
    hf.integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball, integral_eq_integral_Ioi_integral_toSphere _ hint]
  -- The sphere integrals of the truncation: those of `f` below the radius `R`, zero above.
  have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, (ball (0 : E) R).indicator f (s • (θ : E)) ∂μ.toSphere =
        (Iio R).indicator (fun s ↦ s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) s := by
    intro s hs
    have hs : 0 < s := hs
    have hmem : ∀ θ : sphere (0 : E) 1, s • (θ : E) ∈ ball (0 : E) R ↔ s < R := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_smul_of_mem_sphere hs.le θ]
    by_cases hsR : s < R
    · rw [indicator_of_mem (mem_Iio.mpr hsR)]
      simp_rw [indicator_of_mem ((hmem _).mpr hsR)]
    · rw [indicator_of_notMem (by simpa using hsR)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hsR)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

/-- *Integration over a spherical shell in polar coordinates.* For $`0 \le r` and {lean}`f`
integrable on the open shell {lean}`ball 0 R \ closedBall 0 r`, the integral of {lean}`f` over the
shell is the integral over the radii $`s \in (r, R)` of the sphere integrals, against the radial
Jacobian $`s^{d - 1}`. -/
theorem setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo {f : E → F} {r R : ℝ} (hr : 0 ≤ r)
    (hf : IntegrableOn f (ball (0 : E) R \ closedBall 0 r) μ) :
    ∫ x in ball (0 : E) R \ closedBall 0 r, f x ∂μ = ∫ s in Ioo r R,
      s ^ (Module.finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere := by
  -- Apply the ball formula to the truncation of `f` outside `closedBall 0 r`.
  have hA : MeasurableSet (closedBall (0 : E) r)ᶜ := measurableSet_closedBall.compl
  have h := setIntegral_ball_zero_eq_integral_Ioo (μ := μ) (R := R)
    (f := (closedBall (0 : E) r)ᶜ.indicator f) <| (integrable_indicator_iff hA).2 <| by
      rwa [IntegrableOn, Measure.restrict_restrict hA, inter_comm, ← sdiff_eq]
  rw [setIntegral_indicator hA, ← sdiff_eq] at h
  rw [h]
  -- The sphere integrals of the truncation: those of `f` above the radius `r`, zero below.
  have hinner : ∀ s ∈ Ioo 0 R, s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, (closedBall (0 : E) r)ᶜ.indicator f (s • (θ : E)) ∂μ.toSphere =
        (Ioi r).indicator (fun s ↦ s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) s := by
    intro s hs
    have hmem : ∀ θ : sphere (0 : E) 1, s • (θ : E) ∈ (closedBall (0 : E) r)ᶜ ↔ r < s := fun θ ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_smul_of_mem_sphere hs.1.le θ, not_le]
    by_cases hrs : r < s
    · rw [indicator_of_mem (mem_Ioi.mpr hrs)]
      simp_rw [indicator_of_mem ((hmem _).mpr hrs)]
    · rw [indicator_of_notMem (by simpa using hrs)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hrs)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_indicator measurableSet_Ioi,
    Ioo_inter_Ioi, max_eq_right hr]

/-- The radial Jacobian integrates against the total surface measure to the measure of the ball:
$`\left(\int_{s \in (0, R)} s^{d - 1}\right) \cdot \operatorname{toSphere}(\mu)(S) = \mu(\operatorname{ball}(0, R))`.
-/
theorem integral_Ioo_pow_mul_toSphere_real_univ {R : ℝ} :
    (∫ s in Ioo 0 R, s ^ (Module.finrank ℝ E - 1)) * μ.toSphere.real univ =
      μ.real (ball (0 : E) R) := by
  have h := setIntegral_ball_zero_eq_integral_Ioo (μ := μ) (f := fun _ : E ↦ (1 : ℝ)) (R := R)
    (integrableOn_const measure_ball_lt_top.ne)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [h, ← integral_mul_const]

/-- *From spheres to balls.* If {lean}`f` is continuous on {lean}`closedBall 0 R` and its integral
over the sphere of every radius $`s \in (0, R)` about the origin is at least the total surface
measure times {lean}`c`, then its integral over {lean}`ball 0 R` is at least the measure of the ball
times {lean}`c`. -/
theorem mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere {f : E → ℝ} {R c : ℝ}
    (hfc : ContinuousOn f (closedBall (0 : E) R))
    (h : ∀ s ∈ Ioo 0 R,
      μ.toSphere.real univ * c ≤ ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) :
    μ.real (ball (0 : E) R) * c ≤ ∫ x in ball (0 : E) R, f x ∂μ := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) *
      ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) (Icc 0 R) :=
    (continuousOn_pow _).mul hfc.integral_toSphere_smul
  rw [setIntegral_ball_zero_eq_integral_Ioo ((hfc.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
    ← integral_Ioo_pow_mul_toSphere_real_univ, mul_assoc, ← integral_mul_const]
  have hpow : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1)) (Ioo 0 R) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact setIntegral_mono_on (hpow.mul_const _)
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun s hs ↦ mul_le_mul_of_nonneg_left (h s hs) (pow_nonneg hs.1.le _)

/-- *From spheres to balls, upper bound.* If {lean}`f` is continuous on {lean}`closedBall 0 R` and
its integral over the sphere of every radius $`s \in (0, R)` about the origin is at most the total
surface measure times {lean}`c`, then its integral over {lean}`ball 0 R` is at most the measure of
the ball times {lean}`c`. -/
theorem setIntegral_ball_zero_le_mul_of_forall_integral_toSphere_le {f : E → ℝ} {R c : ℝ}
    (hfc : ContinuousOn f (closedBall (0 : E) R))
    (h : ∀ s ∈ Ioo 0 R,
      ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere ≤ μ.toSphere.real univ * c) :
    ∫ x in ball (0 : E) R, f x ∂μ ≤ μ.real (ball (0 : E) R) * c := by
  -- Apply the lower bound to `-f` and `-c`.
  have h' := mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere (μ := μ) (c := -c)
    hfc.neg fun s hs ↦ by
      simpa only [Pi.neg_apply, integral_neg, mul_neg, neg_le_neg_iff] using h s hs
  simpa only [Pi.neg_apply, integral_neg, mul_neg, neg_le_neg_iff] using h'

/-- *Integrability of a radial function about a point.* A function $`x \mapsto f \|x - c\|` of the
distance to {lean}`c` is integrable on {lean}`ball c r` if and only if
$`y \mapsto y^{d - 1} \cdot f y` is integrable on $`(0, r)`. This translates Mathlib's
{name}`MeasureTheory.integrableOn_fun_norm_addHaar` from the origin to an arbitrary center. -/
theorem integrableOn_fun_norm_sub_addHaar {f : ℝ → F} {c : E} {r : ℝ} :
    IntegrableOn (fun x ↦ f ‖x - c‖) (ball c r) μ ↔
      IntegrableOn (fun y ↦ y ^ (Module.finrank ℝ E - 1) • f y) (Ioo 0 r) := by
  rw [← integrableOn_fun_norm_addHaar μ,
    ← (measurePreserving_add_right μ c).integrableOn_comp_preimage
      (measurableEmbedding_addRight c), preimage_add_right_ball, sub_self]
  simp only [Function.comp_def, add_sub_cancel_right]

/-- *A radial function over a ball in polar coordinates.* The integral of $`x \mapsto f \|x\|` over
{lean}`ball 0 R` is $`d \, \mu(\operatorname{ball}(0, 1)) \int_{(0, R)} r^{d - 1} f(r) \, dr`. No
integrability is assumed. This restricts Mathlib's {name}`MeasureTheory.integral_fun_norm_addHaar`
to a ball. -/
theorem setIntegral_ball_fun_norm_addHaar (f : ℝ → F) (R : ℝ) :
    ∫ x in ball (0 : E) R, f ‖x‖ ∂μ = Module.finrank ℝ E • μ.real (ball (0 : E) 1) •
      ∫ r in Ioo 0 R, r ^ (Module.finrank ℝ E - 1) • f r := by
  have hind : (ball (0 : E) R).indicator (fun x ↦ f ‖x‖) = fun x ↦ (Iio R).indicator f ‖x‖ := by
    ext x
    simp only [indicator, mem_ball_zero_iff, mem_Iio]
  rw [← integral_indicator measurableSet_ball, hind, integral_fun_norm_addHaar μ]
  simp_rw [← indicator_smul_apply (Iio R) (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1)) f]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]

/-- The profile of a locally integrable radial function is locally integrable on $`(0, \infty)`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.locallyIntegrableOn_Ioi_of_comp_norm {V : ℝ → F}
    (hw : LocallyIntegrable (fun x : E ↦ V ‖x‖) μ) : LocallyIntegrableOn V (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hK hKc ↦ ?_
  obtain ⟨b, hb⟩ := hKc.bddAbove
  have hKb : K ⊆ Ioo 0 (b + 1) := fun r hr ↦ ⟨hK hr, (hb hr).trans_lt (lt_add_one b)⟩
  -- By polar integration, `r ^ (n - 1) • V r` is integrable on `(0, b + 1)`.
  have hball : IntegrableOn (fun r ↦ r ^ (Module.finrank ℝ E - 1) • V r) K :=
    ((integrableOn_fun_norm_addHaar μ).1
      ((hw.integrableOn_isCompact (isCompact_closedBall (0 : E) (b + 1))).mono_set
        ball_subset_closedBall)).mono_set hKb
  refine (hball.continuousOn_smul (((continuous_pow (Module.finrank ℝ E - 1)).continuousOn).inv₀
    fun r hr ↦ pow_ne_zero _ (hK hr).ne') hKc).congr_fun (fun r hr ↦ ?_) hKc.measurableSet
  simp only [Pi.inv_apply, inv_smul_smul₀ (pow_ne_zero _ (hK hr).ne')]

omit [Nontrivial E] in
/-- A radial function $`g : E \to F` is Haar-integrable if and only if its restriction along a unit
ray $`r \mapsto r^{d - 1} \cdot g (r \cdot e_0)` is integrable on $`(0, \infty)`. -/
theorem integrable_iff_integrableOn_Ioi_of_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → F} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    Integrable g μ ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • g (r • e₀)) (Ioi 0) := by
  have : Nontrivial E := ⟨⟨e₀, 0, fun h ↦ by simp [h] at he₀⟩⟩
  have hgx : g = fun x ↦ g (‖x‖ • e₀) := funext fun x ↦
    hg x (‖x‖ • e₀) (by rw [norm_smul, Real.norm_eq_abs, abs_norm, he₀, mul_one])
  conv_lhs => rw [hgx]
  exact integrable_fun_norm_addHaar μ (f := fun r : ℝ ↦ g (r • e₀))

omit [Nontrivial E] in
/-- *Polar-coordinate integral of a radial function along a unit ray.* For a radial function
$`g : E \to F` and a unit vector $`e_0 : E`,
$`\int g(x) \, d\mu(x) = d \cdot \mu(\operatorname{ball}(0, 1)) \cdot \int_{r \in (0, \infty)} r^{d - 1} \cdot g(r \cdot e_0)`.
-/
theorem integral_eq_smul_integral_Ioi_of_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → F} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    ∫ x, g x ∂μ = Module.finrank ℝ E • μ.real (ball (0 : E) 1) •
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • g (r • e₀) := by
  have : Nontrivial E := ⟨⟨e₀, 0, fun h ↦ by simp [h] at he₀⟩⟩
  have hgx : g = fun x ↦ g (‖x‖ • e₀) := funext fun x ↦
    hg x (‖x‖ • e₀) (by rw [norm_smul, Real.norm_eq_abs, abs_norm, he₀, mul_one])
  conv_lhs => rw [hgx]
  exact integral_fun_norm_addHaar μ (f := fun r : ℝ ↦ g (r • e₀))

omit [Nontrivial E] in
/-- *Polar-coordinate integral of a real radial function along a unit ray.* For a radial function
$`g : E \to \mathbb{R}` and a unit vector $`e_0 : E`,
$`\int g(x) \, d\mu(x) = d \cdot \left(\mu(\operatorname{ball}(0, 1)) \cdot \int_{r \in (0, \infty)} r^{d - 1} \cdot g(r \cdot e_0)\right)`.
-/
theorem integral_eq_mul_integral_Ioi_of_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → ℝ} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    ∫ x, g x ∂μ = (Module.finrank ℝ E : ℝ) * (μ.real (ball (0 : E) 1) *
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * g (r • e₀)) := by
  simpa only [nsmul_eq_mul, smul_eq_mul] using integral_eq_smul_integral_Ioi_of_radial μ hg he₀

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Along the ray through a point {lean}`u` of the unit sphere, the radially weighted integrand of
the radial fundamental theorem of calculus is the derivative of $`r \mapsto f (r \cdot u)`, so its
integral over $`(0, \infty)` is {lean}`-f 0`. -/
theorem integral_Ioi_ray_fderiv_apply_smul_eq_neg
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (u : sphere (0 : E) 1) :
    ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      (‖r • (u : E)‖ ^ (-(Module.finrank ℝ E : ℝ)) *
        fderiv ℝ f (r • (u : E)) (r • (u : E))) = -f 0 := by
  set d := Module.finrank ℝ E
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hu0 : (u : E) ≠ 0 := fun h ↦ by simp [h] at hu
  have : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
  have hd : 1 ≤ d := Module.finrank_pos
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r ↦ fderiv ℝ f (r • (u : E)) u)
    fun r (hr : 0 < r) ↦ ?_]
  · simpa only [zero_add] using hc.integral_Ioi_fderiv_apply_ray hf 0 hu0
  · have hpow : r ^ (d - 1) * r ^ (-(d : ℝ)) * r = 1 := by
      rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hd, ← Real.rpow_natCast,
        ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, hpow, one_mul]

/-- *Radial fundamental theorem of calculus.* For a $`C^1` function {lean}`f` with compact support
on a nontrivial finite-dimensional real normed space of dimension $`d`,
$`\int \|x\|^{-d} \cdot f'(x)(x) \, d\mu(x) = -(d \cdot \mu(\operatorname{ball}(0, 1))) \cdot f(0)`.

In the language of distributions,
$`\operatorname{div}(x / \|x\|^d) = d \, \mu(\operatorname{ball}(0, 1)) \, \delta_0`. -/
theorem integral_norm_rpow_neg_finrank_mul_fderiv_apply_self {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ x, ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) * fderiv ℝ f x x ∂μ =
      -((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1)) * f 0 := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  -- The integrand is dominated by `‖x‖ ^ (1 - d) * ‖f' x‖`, a locally integrable singularity
  -- against a compactly supported continuous function.
  have hint : Integrable (fun x ↦ ‖x‖ ^ (-(d : ℝ)) * fderiv ℝ f x x) μ := by
    have hsing : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (1 - (d : ℝ))) μ := by
      refine locallyIntegrable_of_norm_le_rpow (μ := μ) hd (C := 1) (α := (d : ℝ) - 1)
        (by linarith) (ae_of_all _ fun x ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul, neg_sub]
      · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    refine (hsing.integrable_smul_right_of_hasCompactSupport hf'.norm
      (hc.fderiv ℝ).norm).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((continuous_norm.measurable.pow_const _).aestronglyMeasurable).mul
        (hf'.clm_apply continuous_id).aestronglyMeasurable
    · rcases eq_or_ne x 0 with rfl | hx
      · simp only [map_zero, mul_zero, norm_zero, smul_eq_mul]
        positivity
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hx'.ne', mul_assoc]
      gcongr
      rw [mul_comm]
      exact (fderiv ℝ f x).le_opNorm x
  rw [integral_eq_integral_toSphere_integral_Ioi _ hint]
  -- Along each ray, the weighted integrand is the derivative of `r ↦ f (r • u)`.
  have hray := integral_Ioi_ray_fderiv_apply_smul_eq_neg hf hc
  rw [integral_congr_ae (ae_of_all _ hray), integral_const, smul_eq_mul,
    Measure.toSphere_real_apply_univ]
  ring

end TauCeti

namespace LinearIsometryEquiv

open MeasureTheory Metric Set
open scoped Pointwise

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A linear isometric equivalence {lean}`f` carries the surface measure {lean}`μ.toSphere` to the
surface measure of the image measure {lean}`μ.map f`, through the restriction of {lean}`f` to the
unit spheres. -/
theorem map_toSphere (f : E ≃ₗᵢ[ℝ] F) (μ : Measure E) :
    μ.toSphere.map (Subtype.map f fun x hx ↦ by simpa using hx) = (μ.map f).toSphere := by
  set g : sphere (0 : E) 1 → sphere (0 : F) 1 := Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  ext s hs
  -- The cone over `g ⁻¹' s` is the preimage under `f` of the cone over `s`.
  have hcone : Ioo (0 : ℝ) 1 • ((↑) '' (g ⁻¹' s) : Set E) =
      f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set F)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨r, hr, u, hu, rfl⟩
      exact ⟨r, hr, g u, hu, by simp [g]⟩
    · rintro ⟨r, hr, v, hv, hx⟩
      refine ⟨r, hr, ⟨f.symm v, by simp⟩, ?_, ?_⟩
      · simpa [g, Subtype.map] using hv
      · simpa using congrArg f.symm hx
  -- Pushing forward along `f` evaluates any set through its preimage, measurable or not.
  have hmap : ∀ t : Set F, μ.map f t = μ (f ⁻¹' t) := fun t ↦ by
    simpa using f.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) t
  rw [Measure.map_apply hg hs, Measure.toSphere_apply' _ (hg hs), Measure.toSphere_apply' _ hs,
    hmap, hcone, f.toLinearEquiv.finrank_eq]

end Isometry

end LinearIsometryEquiv

namespace MeasureTheory.Measure

open Metric Set Module
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The sphere measure of a negation-invariant measure is invariant under $`x \mapsto -x`. -/
instance isNegInvariant_toSphere [μ.IsNegInvariant] : μ.toSphere.IsNegInvariant := by
  constructor
  rw [Measure.neg_def]
  have hneg :
      (Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) (fun x hx ↦ by simpa using hx) :
        sphere (0 : E) 1 → sphere (0 : E) 1) = Neg.neg :=
    funext fun x ↦ Subtype.ext (by simp)
  have h := (LinearIsometryEquiv.neg ℝ (E := E)).map_toSphere μ
  rw [hneg] at h
  simpa using h

/-- The sphere measure of a negation-invariant measure has barycentre zero. -/
theorem integral_coe_toSphere [μ.IsNegInvariant] :
    ∫ x : sphere (0 : E) 1, (x : E) ∂μ.toSphere = 0 := by
  exact integral_eq_zero_of_odd (Filter.Eventually.of_forall coe_neg_sphere)

/-- In dimension at least two, the points of the sphere are null for the sphere measure. -/
theorem toSphere_singleton [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hE : 1 < finrank ℝ E) (p : sphere (0 : E) 1) :
    μ.toSphere {p} = 0 := by
  rw [μ.toSphere_apply' (measurableSet_singleton p), image_singleton]
  have hp : (p : E) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hspan : (ℝ ∙ (p : E)) ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_singleton (K := ℝ) hp
    rw [htop, finrank_top] at h1
    omega
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (Measure.addHaar_submodule μ _ hspan))
  rw [Set.smul_singleton]
  rintro _ ⟨r, -, rfl⟩
  exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)

/-- In a nontrivial space, the unit sphere has positive surface measure. -/
theorem toSphere_real_univ_pos [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] :
    0 < μ.toSphere.real univ := by
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  exact measureReal_univ_pos

end MeasureTheory.Measure

namespace MeasureTheory.Measure

open Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The sphere measure of a negation-invariant measure on an inner product space has vanishing first
moments: $`\int \langle v, x \rangle \, d\operatorname{toSphere}(\mu)(x) = 0` for every {lean}`v`.
-/
theorem integral_inner_coe_toSphere [μ.IsNegInvariant] (v : E) :
    ∫ x : sphere (0 : E) 1, ⟪v, (x : E)⟫ ∂μ.toSphere = 0 :=
  integral_eq_zero_of_odd (Filter.Eventually.of_forall fun x ↦ by
    rw [coe_neg_sphere, inner_neg_right])

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Measure Metric Set Module Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A set meets each positive unit ray in at most one point. This imposes no condition at the
origin. -/
def IsRadialGraph (A : Set E) : Prop :=
  ∀ u ∈ sphere (0 : E) 1, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
    r₁ • u ∈ A → r₂ • u ∈ A → r₁ = r₂

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Characterize radial graphs by uniqueness of positive ray parameters. -/
theorem isRadialGraph_iff {A : Set E} : IsRadialGraph A ↔
    ∀ u ∈ sphere (0 : E) 1, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      r₁ • u ∈ A → r₂ • u ∈ A → r₁ = r₂ := Iff.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A subset of a radial graph is a radial graph. -/
theorem IsRadialGraph.mono {A B : Set E} (hA : IsRadialGraph A) (h : B ⊆ A) :
    IsRadialGraph B :=
  fun u hu r₁ r₂ h₁ h₂ hr₁ hr₂ ↦ hA u hu r₁ r₂ h₁ h₂ (h hr₁) (h hr₂)

/-- In a nontrivial space, a measurable set with almost-everywhere volume-null positive-ray
slices is Haar-null. -/
theorem _root_.MeasureTheory.Measure.addHaar_eq_zero_of_ae_ray_notMem
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hAmeas : MeasurableSet A)
    (hslice : ∀ᵐ ω : sphere (0 : E) 1 ∂μ.toSphere,
      volume {t : ℝ | 0 < t ∧ t • (ω : E) ∈ A} = 0) :
    μ A = 0 := by
  rw [← lintegral_indicator_one hAmeas,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hAmeas)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hslice] with ω hω
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hω),
    ae_restrict_mem measurableSet_Ioi] with t ht htpos
  simp only [indicator_of_notMem fun h ↦ ht ⟨htpos, h⟩, mul_zero, Pi.zero_apply]

/-- In a nontrivial space, a measurable radial graph has zero additive Haar measure. -/
theorem _root_.MeasureTheory.Measure.addHaar_eq_zero_of_isRadialGraph
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hAmeas : MeasurableSet A) (hray : IsRadialGraph A) :
    μ A = 0 := by
  refine μ.addHaar_eq_zero_of_ae_ray_notMem hAmeas (.of_forall fun ω ↦ ?_)
  -- Each positive-ray slice of a radial graph has at most one point.
  have hslice : {t : ℝ | 0 < t ∧ t • (ω : E) ∈ A}.Subsingleton :=
    fun s hs t ht ↦ hray ω ω.property s t hs.1 ht.1 hs.2 ht.2
  exact hslice.measure_zero volume

/-- An arbitrary Haar almost-everywhere predicate transports to the polar product measure; no
measurability of its truth set is required. -/
theorem _root_.MeasureTheory.Measure.ae_toSphere_prod_volumeIoiPow_of_ae
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)
      ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)),
      P ((p.2 : ℝ) • (p.1 : E)) := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.map_eq,
    (Homeomorph.measurableEmbedding _).ae_map_iff]
  simpa only [homeomorphUnitSphereProd_snd_smul_fst] using
    (ae_restrict_iff_subtype (measurableSet_singleton (0 : E)).compl).mp
      (ae_restrict_of_ae hP)

/-- Almost every unit direction and almost every positive radius inherit an arbitrary Haar
almost-everywhere predicate. -/
theorem _root_.MeasureTheory.Measure.ae_toSphere_ae_Ioi_of_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μ.toSphere,
      ∀ᵐ t : ℝ, 0 < t → P (t • (θ : E)) := by
  have hp := Measure.ae_ae_of_ae_prod (μ.ae_toSphere_prod_volumeIoiPow_of_ae hP)
  filter_upwards [hp] with θ hθ
  exact (ae_volumeIoiPow_iff _ (fun t ↦ P (t • (θ : E)))).mp hθ

/-! ### The radial derivative of ball integrals -/

section Radial

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- *The derivative of a ball integral in the radius.* If {lean}`f` is continuous on the closed ball
$`\operatorname{closedBall}(c, R)` and $`0 < \sigma < R`, the integral of {lean}`f` over
$`\operatorname{ball}(c, s)` has derivative
$`\sigma^{d - 1} \int f(c + \sigma \theta) \, d\operatorname{toSphere}(\mu)(\theta)` in $`s` at
{lean}`σ`, where $`d = \operatorname{finrank}(\mathbb{R}, E)`: the integral of {lean}`f` over the
sphere of radius {lean}`σ` about {lean}`c`. -/
theorem _root_.ContinuousOn.hasDerivAt_setIntegral_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {c : E} {R σ : ℝ}
    (hf : ContinuousOn f (closedBall c R)) (hσ : σ ∈ Ioo 0 R) :
    HasDerivAt (fun s ↦ ∫ x in ball c s, f x ∂μ)
      (σ ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, f (c + σ • (θ : E)) ∂μ.toSphere) σ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the sphere is empty, and every ball of positive radius is `univ`.
    simp only [integral_of_isEmpty, smul_zero]
    refine (hasDerivAt_const σ (∫ x, f x ∂μ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hσ.1] with s hs
    rw [show ball c s = univ from eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x c, hs],
      Measure.restrict_univ]
  -- Translate to the origin and integrate in polar coordinates.
  set g : ℝ → F := fun t ↦
    t ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, f (c + t • (θ : E)) ∂μ.toSphere
  have hf₀ : ContinuousOn (fun y ↦ f (y + c)) (closedBall (0 : E) R) :=
    hf.comp (continuous_id.add continuous_const).continuousOn fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  have hg : ContinuousOn g (Icc 0 R) := by
    refine ((continuous_pow _).continuousOn).smul ?_
    simpa [add_comm] using hf₀.integral_toSphere_smul (μ := μ)
  -- The ball integrals are the primitive of `g` on `[0, R]`.
  have heq : ∀ s ∈ Icc 0 R, ∫ x in ball c s, f x ∂μ = ∫ t in (0 : ℝ)..s, g t := fun s hs ↦ by
    rw [setIntegral_ball_eq_setIntegral_ball_zero_add,
      setIntegral_ball_zero_eq_integral_Ioo (((hf₀.mono (closedBall_subset_closedBall hs.2))
        |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
      intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
    simp [g, add_comm]
  refine (hg.integral_hasDerivAt_of_mem_Ioo hσ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hσ] with s hs
  exact heq s (Ioo_subset_Icc_self hs)

/-- *The radial derivative of sphere integrals.* For {lean}`u` of class $`C^1`, the integral of
{lean}`u` over the sphere of radius $`r` about {lean}`c`, parametrized by the unit sphere with the
surface measure {lean}`μ.toSphere`, has derivative $`\int_S Du(c + R \theta) \, \theta \, d\theta`
in $`r` at every {lean}`R`. -/
theorem _root_.ContDiff.hasDerivAt_integral_toSphere_add_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} (hu : ContDiff ℝ 1 u) (c : E) (R : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ θ : sphere (0 : E) 1, u (c + r • (θ : E)) ∂μ.toSphere)
      (∫ θ : sphere (0 : E) 1, fderiv ℝ u (c + R • (θ : E)) θ ∂μ.toSphere) R := by
  have hu' : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall c (|R| + 1)).exists_bound_of_continuousOn
    hu'.continuousOn
  have hmem : ∀ r ∈ ball R 1, ∀ θ : sphere (0 : E) 1, c + r • (θ : E) ∈ closedBall c (|R| + 1) :=
    fun r hr θ ↦ by
      simp only [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub r R, Real.dist_eq r R ▸ mem_ball.1 hr]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (F' := fun r (θ : sphere (0 : E) 1) ↦ fderiv ℝ u (c + r • (θ : E)) θ) (ball_mem_nhds R one_pos)
    (Eventually.of_forall fun r ↦ (hu.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((hu.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hu'.comp (f := fun θ : sphere (0 : E) 1 ↦ c + R • (θ : E)) (by fun_prop)).clm_apply
      (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun θ r hr ↦ ?_) (integrable_const C)
    (ae_of_all _ fun θ r _ ↦ ?_)).2
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_eq_of_mem_sphere θ, mul_one]
    exact hC _ (hmem r hr θ)
  · simpa [Function.comp_def] using
      ((hu.differentiable one_ne_zero (c + r • (θ : E))).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id r).smul_const (θ : E)).const_add c))

end Radial

end TauCeti
