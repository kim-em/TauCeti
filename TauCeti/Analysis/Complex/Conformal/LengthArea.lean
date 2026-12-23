/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral
public import TauCeti.MeasureTheory.Integral.Lebesgue.MeasurableHull
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import scripts.DocRoles

set_option doc.verso true

/-!
# The length–area inequality for a holomorphic map

The *length–area method* converts the finiteness of the Dirichlet integral
$`\int_{s} \|\operatorname{deriv} f(z)\|^2 \, dz` — which
{module}`TauCeti.Analysis.Complex.Conformal.Area` identifies with the area of $`f '' s` — into a
statement about _lengths_: among the circles $`\|z - \zeta\| = \rho` with $`r < \rho < R`, at least
one has a short image. This file is the holomorphic half of that method. The measure-theoretic half
is {module}`TauCeti.MeasureTheory.Integral.Circle.LIntegral`, which proves the length–area
inequality and Wolff's lemma for an arbitrary measurable weight
$`g : \mathbb{C} \to \mathbb{R}\ge0\infty` on the plane, out of Cauchy–Schwarz on each circle and
polar Fubini. All this file does is instantiate that weight at the *length density of $`f`*, namely
$`\|\operatorname{deriv} f\|` cut off outside $`s`, and identify what the two sides of the general
estimates then mean:

* the circle integral {name}`TauCeti.circleLIntegral` of that weight is
  {forward_lean}`TauCeti.circleImageLength f s ζ ρ`, which for $`\rho > 0`, measurable $`s` and
  holomorphic $`f` is the arc length of the parametrised curve {forward_lean}`f ∘ circleMap ζ ρ`
  over the angles landing in $`s` (for $`\rho \le 0` it is $`0` by the
  {forward_lean}`ENNReal.ofReal ρ` convention of {name}`TauCeti.circleLIntegral`, and carries no
  geometric reading);
* its plane integral of squares is the Dirichlet integral of $`f` over $`s`, hence by
  {module}`TauCeti.Analysis.Complex.Conformal.Area` the area of $`f '' s`.

So the length–area inequality reads
$`\int_{(0, \infty)} \mathcal{l}(\rho)^2 / \rho \, d\rho \le 2 \pi \operatorname{volume}(f '' s)`,
and Wolff's lemma reads: on every annulus, and for every $`c` strictly above the average
$`2 \pi A / \log (R / r)`, there is a radius with $`\mathcal{l} \rho^2 < c` — a threshold that falls
without limit as the annulus is made longer. Letting it fall below an arbitrary $`c \ne 0`, which a
finite Dirichlet integral allows, gives the form the crosscut estimates consume:
$`\mathcal{l} \rho < c` at some radius below every prescribed bound
({forward}`TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top`), equivalently $`\mathcal{l}`
has lower limit $`0` at the centre ({forward}`TauCeti.liminf_circleImageLength_nhdsGT_eq_zero`). A
_limit_ is not available and is false in general; only some arbitrarily small radii carry a short
circle.

The genuinely holomorphic content added here is the *chord bound*
{forward}`TauCeti.ofReal_dist_le_circleImageLength`, which is what makes $`\mathcal{l}` a length:
the fundamental theorem of calculus along the arc bounds the distance between the images of the
endpoints of a sub-arc by $`\mathcal{l} \rho`. That is the form in which Wolff's lemma is used, and
it is the analytic engine of Carathéodory's boundary correspondence. Only that quantitative input is
proved here: a radius whose circle has short image, and a bound on the chords of its arcs. The
crosscuts of a Riemann map at a boundary point $`\zeta` are not constructed here, nor is the bound
on their diameter that {module -checked}`TauCeti.Analysis.Complex.Conformal.ShortCrosscut` draws
from these estimates in order to force the cluster set at $`\zeta` to degenerate to a point.

## Main results

* {forward}`TauCeti.circleImageLength` — the circle integral of the length density of $`f` cut off
  outside $`s`; for $`\rho > 0`, measurable $`s` and holomorphic $`f` this is the arc length of
  {forward_lean}`f ∘ circleMap ζ ρ` over the angles landing in $`s`, a length along the
  parametrisation, counted with multiplicity, rather than a measure of the image set.
* {forward}`TauCeti.edist_comp_le_lintegral_Ioc` — the chord bound along any $`C^1` curve: the
  images of its endpoints are at distance at most the length of its image under $`f`.
* {forward}`TauCeti.ofReal_dist_le_mul_lintegral_Ioc` — the chord bound in its primitive, set-free
  form: the images of the endpoints of an arc of angles are at distance at most $`|\rho|` times the
  angular integral of $`\|\operatorname{deriv} f\|` over that arc, for a radius $`\rho` of either
  sign.
* {forward}`TauCeti.ofReal_dist_le_circleImageLength` — the chord bound justifying the name, and the
  only claim made here about lengths that is actually proved: an arc of angles, of any width, that
  stays in $`s` and in a set on which $`f` is holomorphic has the distance between the images of its
  endpoints bounded by that quantity.
* {forward}`TauCeti.circleImageLength_eq_lintegral_Ioc` — the angular integral may be taken over any
  period, so the branch cut chosen in the definition is immaterial.
* {forward}`TauCeti.lintegral_circleImageLength_sq_div_le_lintegral_enorm_deriv_sq` — the
  *length–area inequality*, and
  {forward}`TauCeti.lintegral_circleImageLength_sq_div_le_volume_image` its form with the area of
  $`f '' s` on the right, through the area formula of
  {module}`TauCeti.Analysis.Complex.Conformal.Area`.
* {forward}`TauCeti.exists_circleImageLength_sq_lt` and
  {forward}`TauCeti.exists_circleImageLength_sq_lt_of_volume_image` — *Wolff's lemma*: a radius with
  $`\mathcal{l} \rho^2 < c` exists in every annulus $`r < \rho < R` on which
  $`2 \pi A < c \log(R / r)`.
* {forward}`TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top` — its limiting form, the one a
  crosscut estimate consumes: for a finite Dirichlet integral, below every bound $`R` there is a
  radius at which $`\mathcal{l} \rho` is smaller than any prescribed $`c \ne 0`.
* {forward}`TauCeti.liminf_circleImageLength_nhdsGT_eq_zero` — the same statement as a lower limit
  at the centre, which is the exact sense in which the method makes arcs short.

Complex differentiability is used in exactly two places: through
{module}`TauCeti.Analysis.Complex.Conformal.Area`, where differentiability at each point of $`s`
replaces the Dirichlet integral by the area of the image, and in the chord bound, where holomorphy
on a neighbourhood of the arc lets the fundamental theorem of calculus be applied along it. The
estimates themselves hold for the measurable function $`\operatorname{deriv}(f)` whatever it is,
which is why they are proved for a general weight one file down.

## References

* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, §2.2 (the length–area method and
  Wolff's lemma).
* J. B. Conway, _Functions of One Complex Variable I_ (GTM 11), Ch. IX.
-/

public section

namespace TauCeti

open Complex MeasureTheory Metric Set Topology
open scoped ENNReal Real

variable {U s t : Set ℂ} {f : ℂ → ℂ} {ζ : ℂ}

/-! ### The length density of a holomorphic map, and its circle integrals -/

/-- The *derivative-weighted angular integral* over a circle: the circle integral
{name}`TauCeti.circleLIntegral` of the length density $`\|\operatorname{deriv} f\|` — the factor by
which {lean}`f` stretches lengths, whose _square_ is the area distortion — with the part of the
circle outside {lean}`s` discarded by an indicator.

Nothing is assumed of {lean}`s`, so this is a lower integral of a possibly non-measurable integrand,
and the angles {lean}`s` selects need not form a single arc, or any arc at all; for such an
{lean}`s` the quantity carries no geometric meaning. What is proved of it here is
{forward}`TauCeti.ofReal_dist_le_circleImageLength`, which for {lean}`f` holomorphic bounds the
chord across an arc of angles lying in {lean}`s` by this quantity, and that is what justifies the
name.

For $`0 < \rho`, measurable {lean}`s` and holomorphic {lean}`f` the informal reading is the arc
length of the parametrised curve {lean}`f ∘ circleMap ζ ρ` restricted to the angles whose points lie
in {lean}`s`, whose speed at angle $`\theta` is
{lean}`fun θ : ℝ => ρ * ‖deriv f (circleMap ζ ρ θ)‖`. For $`\rho \le 0` the quantity is $`0` by the
{lean}`ENNReal.ofReal ρ` convention of {name}`TauCeti.circleLIntegral`, so no arc-length reading
applies there. Even for $`0 < \rho` it is length along the _parametrisation_, so points covered
several times are counted with multiplicity, and it is a length of the image _set_ only when
{lean}`f` is in addition injective on that part of the circle; neither reading is formalised here.
For a map with no complex derivative the reading fails outright, since {name}`deriv` is then the
junk value $`0`: for $`f = \operatorname{conj}` the quantity is $`0` while the image circle still
has length $`2 \pi \rho`. -/
noncomputable def circleImageLength (f : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) (ρ : ℝ) : ℝ≥0∞ :=
  circleLIntegral (s.indicator fun z => ‖deriv f z‖ₑ) ζ ρ

/-- The defining circle integral. The body of {name}`TauCeti.circleImageLength` is not
{attr}`@[expose]`d, so this is the form in which downstream files — and the lemmas below — reach the
definition; unfolding it directly fails outside this module with
{lit}`Expected a definition with an exposed body`. Through it the whole API of
{name}`TauCeti.circleLIntegral` applies to the length density of {lean}`f`. -/
theorem circleImageLength_def (f : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) (ρ : ℝ) :
    circleImageLength f s ζ ρ = circleLIntegral (s.indicator fun z => ‖deriv f z‖ₑ) ζ ρ := by
  rw [circleImageLength]

/-- Enlarging the set can only increase the arc length measured inside it. -/
theorem circleImageLength_mono (f : ℂ → ℂ) (ζ : ℂ) (ρ : ℝ) (hst : s ⊆ t) :
    circleImageLength f s ζ ρ ≤ circleImageLength f t ζ ρ := by
  rw [circleImageLength_def, circleImageLength_def]
  refine circleLIntegral_mono_on ζ ρ (fun _ z _ => ?_)
  by_cases hz : z ∈ s
  · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hst hz)]
  · simp [Set.indicator_of_notMem hz]

/-- The quantity vanishes at a nonpositive radius, inheriting the {lean}`ENNReal.ofReal ρ`
convention of {name}`TauCeti.circleLIntegral`: it is that convention rather than a statement about
lengths. -/
@[simp]
theorem circleImageLength_of_nonpos (f : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    circleImageLength f s ζ ρ = 0 := by
  rw [circleImageLength_def]
  exact circleLIntegral_of_nonpos _ ζ hρ

/-- Measuring inside the empty set gives no length: the indicator kills the whole integrand. -/
@[simp]
theorem circleImageLength_empty (f : ℂ → ℂ) (ζ : ℂ) (ρ : ℝ) :
    circleImageLength f ∅ ζ ρ = 0 := by
  rw [circleImageLength_def, Set.indicator_empty]
  exact circleLIntegral_zero ζ ρ

/-- *The angular integral may be taken over any period.* The interval {forward_lean}`Ioo (-π) π`
fixed in the definition of {name}`TauCeti.circleLIntegral` can be replaced by any
{forward_lean}`Ioc t (t + 2 * π)`, so nothing about the quantity depends on the branch cut at
$`\pm\pi`; in particular an arc of the circle that crosses the seam is handled by choosing {lean}`t`
beyond its far endpoint. -/
theorem circleImageLength_eq_lintegral_Ioc (f : ℂ → ℂ) (s : Set ℂ) (ζ : ℂ) (ρ : ℝ) (t : ℝ) :
    circleImageLength f s ζ ρ =
      ENNReal.ofReal ρ *
        ∫⁻ θ in Ioc t (t + 2 * π), s.indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) := by
  rw [circleImageLength_def]
  exact circleLIntegral_eq_lintegral_Ioc _ ζ ρ t

/-! ### The length–area inequality and Wolff's lemma -/

/-- The length density of {lean}`f` cut off outside a measurable hull of {lean}`s` is measurable, so
the estimates of {module}`TauCeti.MeasureTheory.Integral.Circle.LIntegral` apply to it. -/
private theorem measurable_indicator_toMeasurable_enorm_deriv (f : ℂ → ℂ) (s : Set ℂ) :
    Measurable ((toMeasurable volume s).indicator fun z => ‖deriv f z‖ₑ) :=
  (measurable_deriv f).eNorm.indicator (measurableSet_toMeasurable volume s)

/-- *The length–area inequality.* The integral of $`\mathcal{l} \rho^2 / \rho` over all radii, where
$`\mathcal{l} \rho` is {forward_lean}`TauCeti.circleImageLength f s ζ ρ` — the derivative-weighted
angular integral over the part inside {lean}`s` of the circle of radius $`\rho` about {lean}`ζ`, an
arc length counted with multiplicity when {lean}`f` is holomorphic there — is at most $`2 \pi` times
the Dirichlet integral of {lean}`f` over {lean}`s`.

This is {name}`TauCeti.lintegral_circleLIntegral_sq_div_le_lintegral_sq` at the weight
$`\|\operatorname{deriv} f\|` cut off outside {lean}`s`. Nothing is assumed of {lean}`f` or
{lean}`s`; the holomorphic content of the method is the identification of the right-hand side with
the area of $`f '' s` in {forward}`TauCeti.lintegral_circleImageLength_sq_div_le_volume_image`. -/
theorem lintegral_circleImageLength_sq_div_le_lintegral_enorm_deriv_sq (f : ℂ → ℂ) (ζ : ℂ) :
    ∫⁻ ρ in Ioi (0 : ℝ), circleImageLength f s ζ ρ ^ 2 / ENNReal.ofReal ρ ≤
      ENNReal.ofReal (2 * π) * ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 := by
  calc ∫⁻ ρ in Ioi (0 : ℝ), circleImageLength f s ζ ρ ^ 2 / ENNReal.ofReal ρ
      ≤ ∫⁻ ρ in Ioi (0 : ℝ), circleImageLength f (toMeasurable volume s) ζ ρ ^ 2 /
          ENNReal.ofReal ρ :=
        lintegral_mono fun ρ => by
          gcongr
          exact circleImageLength_mono f ζ ρ (subset_toMeasurable volume s)
    _ ≤ ENNReal.ofReal (2 * π) * ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 := by
        simp only [circleImageLength_def]
        rw [← lintegral_indicator_toMeasurable_pow volume (fun z => ‖deriv f z‖ₑ) s two_ne_zero]
        exact lintegral_circleLIntegral_sq_div_le_lintegral_sq
          (measurable_indicator_toMeasurable_enorm_deriv f s) ζ

/-- *The length–area inequality, area form.* On a null-measurable set {lean}`s` at every point of
which {lean}`f` is complex differentiable, and on which {lean}`f` is injective, the Dirichlet
integral is the area of $`f '' s`, so the total weighted length
$`\int \mathcal{l}(\rho)^2 / \rho \, d\rho` is at most $`2 \pi` times that area. -/
theorem lintegral_circleImageLength_sq_div_le_volume_image
    (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) (hs : NullMeasurableSet s volume)
    (hinj : Set.InjOn f s) (ζ : ℂ) :
    ∫⁻ ρ in Ioi (0 : ℝ), circleImageLength f s ζ ρ ^ 2 / ENNReal.ofReal ρ ≤
      ENNReal.ofReal (2 * π) * volume (f '' s) := by
  rw [volume_image_eq_lintegral_enorm_deriv_sq hf hs hinj]
  exact lintegral_circleImageLength_sq_div_le_lintegral_enorm_deriv_sq f ζ

/-- *Wolff's lemma.* If $`2 \pi` times the Dirichlet integral of {lean}`f` over {lean}`s` is smaller
than $`c \cdot \log (R / r)`, then some circle of radius $`\rho` between {lean}`r` and {lean}`R` has
$`\mathcal{l} \rho^2 < c`.

Since {lean}`log (R / r)` grows without bound as the annulus is made longer while the Dirichlet
integral stays fixed, this makes $`\mathcal{l}` arbitrarily small at arbitrarily small radii; for a
holomorphic {lean}`f` that is the geometric statement that a map of finite Dirichlet integral cannot
keep every circular arc about {lean}`ζ` long. -/
theorem exists_circleImageLength_sq_lt (f : ℂ → ℂ) (ζ : ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {c : ℝ≥0∞}
    (hc : ENNReal.ofReal (2 * π) * (∫⁻ z in s, ‖deriv f z‖ₑ ^ 2) <
      c * ENNReal.ofReal (Real.log (R / r))) :
    ∃ ρ ∈ Ioo r R, circleImageLength f s ζ ρ ^ 2 < c := by
  obtain ⟨ρ, hρ, h⟩ : ∃ ρ ∈ Ioo r R,
      circleImageLength f (toMeasurable volume s) ζ ρ ^ 2 < c := by
    simp only [circleImageLength_def]
    refine exists_circleLIntegral_sq_lt (measurable_indicator_toMeasurable_enorm_deriv f s) ζ hr
      hrR ?_
    rwa [lintegral_indicator_toMeasurable_pow volume (fun z => ‖deriv f z‖ₑ) s two_ne_zero]
  refine ⟨ρ, hρ, lt_of_le_of_lt ?_ h⟩
  gcongr
  exact circleImageLength_mono f ζ ρ (subset_toMeasurable volume s)

/-- *Wolff's lemma, area form.* On a null-measurable set {lean}`s` at every point of which {lean}`f`
is complex differentiable, and on which {lean}`f` is injective, the Dirichlet integral is the area
of $`f '' s`, so a radius with $`\mathcal{l} \rho^2 < c` exists as soon as
$`2 \pi \operatorname{area}(f '' s) < c \log(R / r)`. -/
theorem exists_circleImageLength_sq_lt_of_volume_image
    (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) (hs : NullMeasurableSet s volume)
    (hinj : Set.InjOn f s)
    (ζ : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {c : ℝ≥0∞}
    (hc : ENNReal.ofReal (2 * π) * volume (f '' s) < c * ENNReal.ofReal (Real.log (R / r))) :
    ∃ ρ ∈ Ioo r R, circleImageLength f s ζ ρ ^ 2 < c := by
  refine exists_circleImageLength_sq_lt f ζ hr hrR ?_
  rwa [volume_image_eq_lintegral_enorm_deriv_sq hf hs hinj] at hc

/-! ### Short circles at arbitrarily small radii -/

/-- *A finite Dirichlet integral makes the circles about any point short at arbitrarily small
radii.* If {lean}`∫⁻ z in s, ‖deriv f z‖ₑ ^ 2` is finite, then below every bound $`R > 0` there is a
radius $`\rho` at which {forward_lean}`TauCeti.circleImageLength f s ζ ρ` is smaller than any
prescribed $`c \ne 0`.

This is the limiting form {name}`TauCeti.exists_circleLIntegral_lt_of_lintegral_sq_ne_top` of
Wolff's lemma at the length density of {lean}`f`: the annulus in which
{name}`TauCeti.exists_circleImageLength_sq_lt` is applied is chosen there, logarithmically long
enough that its average is beaten, and shrunk against {lean}`R`. It is the statement the crosscut
estimate of {module -checked}`TauCeti.Analysis.Complex.Conformal.ShortCrosscut` runs on, the bound
{lean}`R` being what confines the radius to a genuine crosscut. -/
theorem exists_circleImageLength_lt_of_lintegral_ne_top (f : ℂ → ℂ) (ζ : ℂ)
    (hfin : (∫⁻ z in s, ‖deriv f z‖ₑ ^ 2) ≠ ⊤) {c : ℝ≥0∞} (hc : c ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ ρ ∈ Ioo 0 R, circleImageLength f s ζ ρ < c := by
  obtain ⟨ρ, hρ, h⟩ : ∃ ρ ∈ Ioo 0 R, circleImageLength f (toMeasurable volume s) ζ ρ < c := by
    simp only [circleImageLength_def]
    refine exists_circleLIntegral_lt_of_lintegral_sq_ne_top
      (measurable_indicator_toMeasurable_enorm_deriv f s) ?_ ζ hc hR
    rwa [lintegral_indicator_toMeasurable_pow volume (fun z => ‖deriv f z‖ₑ) s two_ne_zero]
  exact ⟨ρ, hρ, (circleImageLength_mono f ζ ρ (subset_toMeasurable volume s)).trans_lt h⟩

/-- *The circles about any point have lower limit $`0` in length.* The sharp form of
{name}`TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top`, and the exact sense in which the
length–area method makes arcs short: only _some_ arbitrarily small radii carry a short circle, not
all of them. -/
theorem liminf_circleImageLength_nhdsGT_eq_zero (f : ℂ → ℂ) (ζ : ℂ)
    (hfin : (∫⁻ z in s, ‖deriv f z‖ₑ ^ 2) ≠ ⊤) :
    Filter.liminf (fun ρ => circleImageLength f s ζ ρ) (𝓝[>] (0 : ℝ)) = 0 := by
  refine le_antisymm ?_ zero_le
  calc Filter.liminf (fun ρ => circleImageLength f s ζ ρ) (𝓝[>] (0 : ℝ))
      ≤ Filter.liminf (fun ρ => circleImageLength f (toMeasurable volume s) ζ ρ)
          (𝓝[>] (0 : ℝ)) :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun ρ =>
          circleImageLength_mono f ζ ρ (subset_toMeasurable volume s))
    _ = 0 := by
        simp only [circleImageLength_def]
        refine liminf_circleLIntegral_nhdsGT_eq_zero
          (measurable_indicator_toMeasurable_enorm_deriv f s) ?_ ζ
        rwa [lintegral_indicator_toMeasurable_pow volume (fun z => ‖deriv f z‖ₑ) s two_ne_zero]

/-! ### The chord bound -/


/-- *The chord bound along a $`C^1` curve.* If {lean}`γ` is $`C^1` on {lean}`Icc a b` and maps it
into an open set on which {lean}`f` is holomorphic, the images under {lean}`f` of the endpoints of
{lean}`γ` are at distance at most {lean}`∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ`, the
length of the curve $`f \circ \gamma`. -/
theorem edist_comp_le_lintegral_Ioc (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ}
    {a b : ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hab : a ≤ b)
    (hmemU : ∀ t ∈ Icc a b, γ t ∈ U) :
    edist (f (γ a)) (f (γ b)) ≤ ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ := by
  -- Apply the fundamental theorem of calculus to `f ∘ γ`, which is `C¹` on `Icc a b` because `f`
  -- is analytic on `U`. The chain rule identifies the derivative of the composite at the interior
  -- parameters; the endpoints are null.
  have hcd : ContDiffOn ℝ 1 (fun t => f (γ t)) (Icc a b) := fun t ht =>
    ContDiffAt.comp_contDiffWithinAt t
      ((hf.analyticAt (hUo.mem_nhds (hmemU t ht))).contDiffAt.restrict_scalars ℝ) (hγ t ht)
  have hderiv : ∀ t ∈ Ioo a b,
      ‖deriv (fun t => f (γ t)) t‖ₑ = ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ := by
    intro t ht
    have hmem := hmemU t (Ioo_subset_Icc_self ht)
    have hγt : HasDerivAt γ (deriv γ t) t :=
      ((hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
    have h : HasDerivAt (fun t => f (γ t)) (deriv γ t • deriv f (γ t)) t :=
      ((hf _ hmem).differentiableAt (hUo.mem_nhds hmem)).hasDerivAt.scomp t hγt
    rw [h.deriv, smul_eq_mul, eNorm_mul]
  calc edist (f (γ a)) (f (γ b))
      = ‖f (γ b) - f (γ a)‖ₑ := by rw [edist_comm, eDist_eq_eNorm_sub]
    _ ≤ ∫⁻ t in Icc a b, ‖deriv (fun t => f (γ t)) t‖ₑ :=
        eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd hab
    _ = ∫⁻ t in Ioo a b, ‖deriv (fun t => f (γ t)) t‖ₑ := by rw [restrict_Ioo_eq_restrict_Icc]
    _ = ∫⁻ t in Ioo a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ :=
        setLIntegral_congr_fun measurableSet_Ioo hderiv
    _ = ∫⁻ t in Ioc a b, ‖deriv γ t‖ₑ * ‖deriv f (γ t)‖ₑ := by rw [restrict_Ioo_eq_restrict_Ioc]

/-- *The chord bound over a sub-arc.* For {lean}`f` holomorphic on an open {lean}`U` containing the
piece of the circle of radius {lean}`ρ` about {lean}`ζ` cut out by the angles {lean}`Icc a b`, the
distance between the images of the two endpoints of that arc is at most $`|\rho|` times the angular
integral of $`\|\operatorname{deriv} f\|` over it.

This is the fundamental theorem of calculus along the arc, and it is the primitive form of the chord
bound: the right-hand side is the length of the image of _this_ arc, with no reference to any set
$`s`, no restriction on the angular width and none on the sign of the radius — a negative {lean}`ρ`
traces the same circle in the other sense, and $`\rho = 0` makes both sides $`0`. Enlarging the arc
to a whole period and inserting the indicator of $`s` gives
{forward}`TauCeti.ofReal_dist_le_circleImageLength`, which is the form the length–area estimates
chain with and which does need $`0 < \rho`, since {name}`TauCeti.circleImageLength` vanishes at a
nonpositive radius; the form here is what a _local_ estimate near one end of the arc needs, since
there the arc is shrunk rather than the radius.

It is {name}`TauCeti.edist_comp_le_lintegral_Ioc` for the curve {lean}`circleMap ζ ρ`, whose
velocity {forward_lean}`circleMap 0 ρ θ * I` has norm $`|\rho|`. -/
theorem ofReal_dist_le_mul_lintegral_Ioc (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) (ζ : ℂ)
    {ρ : ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmemU : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ U) :
    ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b))) ≤
      ENNReal.ofReal |ρ| * ∫⁻ θ in Ioc a b, ‖deriv f (circleMap ζ ρ θ)‖ₑ := by
  have hspeed (θ : ℝ) : ‖deriv (circleMap ζ ρ) θ‖ₑ = ENNReal.ofReal |ρ| := by
    simp [(hasDerivAt_circleMap ζ ρ θ).deriv, ← ofReal_norm, norm_circleMap_zero]
  rw [← edist_dist, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa only [hspeed] using
    edist_comp_le_lintegral_Ioc hUo hf (contDiff_circleMap ζ ρ).contDiffOn hab hmemU

/-- *The chord bound.* If the piece of the circle of radius {lean}`ρ` cut out by the closed arc of
angles {lean}`Icc a b` lies both in {lean}`s` and in an open set {lean}`U` on which {lean}`f` is
holomorphic, then the distance between the images of its endpoints is at most
{lean}`TauCeti.circleImageLength f s ζ ρ`.

Both hypotheses are arc-local: {lean}`s` is constrained only along the arc, so the rest of it — the
rest of the circle included — may lie outside the domain of holomorphy, and {lean}`U` need only be a
neighbourhood of the arc rather than of {lean}`s`. That is what chains with
{name}`TauCeti.exists_circleImageLength_sq_lt`, whose conclusion is a bound on
{lean}`TauCeti.circleImageLength f s ζ ρ` for a {lean}`s` chosen for the area estimate rather than
for this arc; when $`s \subseteq U` the containment along the arc is immediate from membership in
{lean}`s`.

The arc is unrestricted: it may start anywhere, cross the branch cut at $`\pm\pi` fixed in the
definition, and even wind several times around the circle, since by
{name}`TauCeti.circleImageLength_eq_lintegral_Ioc` the period of integration can be moved to
{forward_lean}`Ioc a (a + 2 * π)`, and an endpoint can be moved back by whole periods.

This is what makes {name}`TauCeti.circleImageLength` a length rather than an abstract integral, and
it is the form in which Wolff's lemma is used: a short image arc has small chords. Turning that into
a crosscut of small diameter at a boundary point is
{module -checked}`TauCeti.Analysis.Complex.Conformal.ShortCrosscut`. -/
theorem ofReal_dist_le_circleImageLength (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) (ζ : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ s)
    (hmemU : ∀ θ ∈ Icc a b, circleMap ζ ρ θ ∈ U) :
    ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b))) ≤
      circleImageLength f s ζ ρ := by
  -- Replace `b` by the point `b' = toIcoMod _ a b` of `[a, a + 2 * π)` on the same circle point,
  -- below `b`.
  obtain ⟨b', hab', hb'b, hb', hcm⟩ : ∃ b', a ≤ b' ∧ b' ≤ b ∧ b' ≤ a + 2 * π ∧
      circleMap ζ ρ b' = circleMap ζ ρ b := by
    have h2π := Real.two_pi_pos
    have hdiv : 0 ≤ toIcoDiv h2π a b := by
      rw [toIcoDiv_eq_floor]
      exact Int.floor_nonneg.2 (div_nonneg (sub_nonneg.2 hab) h2π.le)
    refine ⟨toIcoMod h2π a b, left_le_toIcoMod h2π a b, ?_, (toIcoMod_lt_right h2π a b).le, ?_⟩
    · rw [← self_sub_toIcoDiv_zsmul h2π a b]
      exact sub_le_self _ (zsmul_nonneg h2π.le hdiv)
    · rw [← self_sub_toIcoDiv_zsmul h2π a b]
      exact (periodic_circleMap ζ ρ).sub_zsmul_eq _
  have hmem' : ∀ θ ∈ Icc a b', circleMap ζ ρ θ ∈ s := fun θ hθ =>
    hmem θ (Icc_subset_Icc_right hb'b hθ)
  have hmemU' : ∀ θ ∈ Icc a b', circleMap ζ ρ θ ∈ U := fun θ hθ =>
    hmemU θ (Icc_subset_Icc_right hb'b hθ)
  rw [← hcm]
  calc ENNReal.ofReal (dist (f (circleMap ζ ρ a)) (f (circleMap ζ ρ b')))
      ≤ ENNReal.ofReal |ρ| * ∫⁻ θ in Ioc a b', ‖deriv f (circleMap ζ ρ θ)‖ₑ :=
        ofReal_dist_le_mul_lintegral_Ioc hUo hf ζ hab' hmemU'
    _ = ENNReal.ofReal ρ * ∫⁻ θ in Ioc a b', ‖deriv f (circleMap ζ ρ θ)‖ₑ := by
        rw [abs_of_pos hρ]
    _ = ENNReal.ofReal ρ *
          ∫⁻ θ in Ioc a b', s.indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        rw [Set.indicator_of_mem (hmem' θ (Set.Ioc_subset_Icc_self hθ))]
    _ ≤ ENNReal.ofReal ρ *
          ∫⁻ θ in Ioc a (a + 2 * π), s.indicator (fun z => ‖deriv f z‖ₑ) (circleMap ζ ρ θ) :=
        by gcongr
    _ = circleImageLength f s ζ ρ := (circleImageLength_eq_lintegral_Ioc f s ζ ρ a).symm

end TauCeti
