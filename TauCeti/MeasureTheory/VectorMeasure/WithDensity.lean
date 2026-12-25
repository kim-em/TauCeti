/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Integral.Bochner.RelativelyCompact
import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Integration against a vector measure with density

For a measure $`\nu` and an integrable $`g : X \to F`, Mathlib's the vector measure with density
$`g` with respect to $`\nu` ({name}`MeasureTheory.Measure.withDensityᵥ`) is the vector measure
$`s \mapsto \int_{s} g(x) \, d\nu(x)`. For every $`g`, its variation is at most the measure with
density $`\|g\|_e` with respect to $`\nu`, so it is at most $`C \cdot \nu` whenever $`\|g\|_e \le C`
holds $`\nu`-almost everywhere, and in particular at most
$`\operatorname{eLpNorm}(g, \infty, \nu) \cdot \nu`. Here $`\operatorname{eLpNorm}(g, \infty, \nu)`
is Mathlib's extended $`L^{\infty}` seminorm: it is the $`\nu`-essential supremum of $`\|g\|_e` when
$`g` is $`\nu`-a.e. strongly measurable, and $`\infty` otherwise. When $`F` is a Banach space and
$`g` is integrable, the variation equals the measure with density $`\|g\|_e` with respect to $`\nu`
({name}`MeasureTheory.Measure.variation_withDensityᵥ`), and conversely a bound by $`C \cdot \nu`
gives $`\|g\|_e \le C` $`\nu`-almost everywhere, for an arbitrary measure $`\nu`. The textbook form
of these bounds assumes a σ-finite $`\nu`; the converse here reduces to that case through
{name}`MeasureTheory.withDensity_le_withDensity_iff`, since an integrable density vanishes off a set
on which $`\nu` is σ-finite.

This file computes integrals against the vector measure with density $`g` with respect to $`\nu`
({name}`MeasureTheory.Measure.withDensityᵥ`) through a continuous bilinear pairing $`B`, a
continuous $`\mathbb{R}`-linear map from $`E` to the continuous $`\mathbb{R}`-linear maps from $`F`
to $`G`:

$`\int f(x) \, d[B; \operatorname{withDensity}_v(\nu, g)](x) = \int B(f(x), g(x)) \, d\nu(x)`

for every $`f` integrable against the variation of $`\operatorname{withDensity}_v(\nu, g)`. Every
$`\nu`-a.e. strongly measurable, essentially bounded $`f` is such a function. So integration
against a measure given by a density reduces to Bochner integration against the underlying
positive measure.

Over an {name}`RCLike` field $`\mathbb{k}` with the multiplication pairing, a finite positive
measure $`\nu` is regarded as the scalar measure $`\operatorname{withDensity}_v(\nu, x \mapsto 1)`.
It takes the value $`\nu(s)`, as a real number ({name}`MeasureTheory.Measure.real`), on a
measurable set $`s` and has variation $`\nu`, and integration against it is Bochner integration
against $`\nu`. A change of $`g` on a $`\nu`-null set does not change
$`\operatorname{withDensity}_v(\nu, g)` (Mathlib's {name}`MeasureTheory.WithDensityᵥEq.congr_ae`).
A change of $`f` on a $`\nu`-null set does not change the integral
({forward}`MeasureTheory.VectorMeasure.integral_withDensityᵥ_congr_ae`).

The density may also be taken with respect to a vector measure $`\mu`: Mathlib's
{name}`MeasureTheory.VectorMeasure.withDensity`, $`\operatorname{withDensity}(\mu, g, B)`, is the
vector measure $`s \mapsto \int_{s} g(x) \, d[B; \mu](x)` when $`g` is integrable against $`\mu`,
and $`0` otherwise. Its variation is at most $`\|B\|` times
$`\operatorname{withDensity}(|\mu|, \|g\|_e)`, so it is finite and absolutely continuous with
respect to $`|\mu|`. For a scalar measure $`\mu`, consider the weighted measure $`g \cdot \mu` =
$`\operatorname{withDensity}(\mu, g, \operatorname{mul}_{\mathbb{R}, \mathbb{k}})`. Its variation
is at most $`M \cdot |\mu|` when $`\|g\| \le M` holds $`|\mu|`-a.e. For a density $`g` integrable
against $`\mu`, $`g \cdot \mu` has variation exactly $`\operatorname{withDensity}(|\mu|, \|g\|_e)`
and satisfies the change-of-density formula

$`\int f(x) \, d[\operatorname{mul}_{\mathbb{R}, \mathbb{k}}; g \cdot \mu](x) = \int f(x) g(x) \, d[\operatorname{mul}_{\mathbb{R}, \mathbb{k}}; \mu](x)`.

Consequently $`h \cdot (g \cdot \mu) = (h \cdot g) \cdot \mu` for such $`g`, and, when $`|\mu|` is
finite, a constant density $`c` gives $`c \cdot \mu`. A change of $`g` on a $`|\mu|`-null set does
not change $`g \cdot \mu` (Mathlib's {name}`MeasureTheory.VectorMeasure.withDensity_congr`).
Weighted measures of this kind describe the matrix elements of a Borel functional calculus: the
scalar measure of $`\langle \xi, g(a) \psi \rangle` is $`g` times that of
$`\langle \xi, \psi \rangle`.

Densities glue along countable measurable covers. If a vector measure $`m` restricted to a
measurable set $`s` is
$`\operatorname{withDensity}_v(\nu|_{s}, f)` for an $`f`
integrable on $`s`, then $`m(t) = \int_{t} f(x) \, d\nu(x)` and
$`|m|(t) = \int^{-}_{t} \|f(x)\|_e \, d\nu(x)` for measurable $`t \subseteq s`. Consequently, a
vector measure of finite variation that has a density on each set $`S(n)` of a countable measurable
cover of $`X` has a single integrable density on $`X`. A local density that is not integrable on
$`S(n)` gives the zero vector measure there, so it is first replaced by $`0`. The resulting
integrable local densities are glued on the disjoint pieces
$`S(n) \setminus (S(0) \cup \cdots \cup S(n - 1))`, and the norm of the glued density integrates to
the total variation of $`m`. This is how densities obtained on pieces of finite measure combine on a
σ-finite measure space.

## Main declarations

* {forward}`MeasureTheory.Measure.variation_withDensityᵥ_le_smul`,
  {forward}`MeasureTheory.Measure.variation_withDensityᵥ_le_eLpNorm_top_smul` and
  {forward}`MeasureTheory.Measure.variation_withDensityᵥ_le_smul_iff`: a density with
  $`\|g\|_e \le C` $`\nu`-almost everywhere gives a vector measure of variation at most
  $`C \cdot \nu`, in particular at most $`\operatorname{eLpNorm}(g, \infty, \nu) \cdot \nu`;
  conversely for an integrable density with values in a Banach space.
* {forward}`MeasureTheory.VectorMeasure.integral_withDensityᵥ`: integration against
  $`\operatorname{withDensity}_v(\nu, g)` through a bilinear pairing
  is the Bochner integral of the pairing against $`\nu`.
* {forward}`MeasureTheory.VectorMeasure.integral_mul_withDensityᵥ`: the scalar form
  $`\int f(x) \, d[\operatorname{mul}_{\mathbb{R}, \mathbb{k}}; \operatorname{withDensity}_v(\nu, g)](x) = \int f(x) g(x) \, d\nu(x)`
  for every $`f`.
* {forward}`MeasureTheory.withDensityᵥ_of_not_integrable`: the junk value of
  $`\operatorname{withDensity}_v(\nu, g)`.
* {forward}`MeasureTheory.Integrable.range_withDensityᵥ`: for integrable $`g`, the values of
  $`\operatorname{withDensity}_v(\nu, g)` are exactly the set
  integrals of $`g` over all sets.
* {forward}`MeasureTheory.Measure.totallyBounded_range_withDensityᵥ` and
  {forward}`MeasureTheory.Measure.isCompact_closure_range_withDensityᵥ`: a vector measure with a
  density has relatively norm compact range.
* {forward}`MeasureTheory.withDensityᵥ_one_apply`,
  {forward}`MeasureTheory.Measure.variation_withDensityᵥ_one` and
  {forward}`MeasureTheory.VectorMeasure.integral_mul_withDensityᵥ_one`: a finite positive measure as
  a scalar measure, its values, its variation, and integration against it.
* {forward}`MeasureTheory.VectorMeasure.withDensity_of_not_integrable`,
  {forward}`MeasureTheory.VectorMeasure.variation_withDensity_le_smul`,
  {forward}`MeasureTheory.VectorMeasure.variation_withDensity_absolutelyContinuous` and the instance
  {forward}`MeasureTheory.VectorMeasure.isFiniteMeasure_variation_withDensity`: the junk value of
  $`\operatorname{withDensity}(\mu, g, B)` and control of its
  variation.
* {forward}`MeasureTheory.VectorMeasure.variation_withDensity_mul` and
  {forward}`MeasureTheory.VectorMeasure.variation_withDensity_mul_le_smul`: the variation of
  $`g \cdot \mu` and its bound.
* {forward}`MeasureTheory.VectorMeasure.integrable_withDensity_mul_iff` and
  {forward}`MeasureTheory.VectorMeasure.integral_withDensity_mul`: integrability and integration
  against $`g \cdot \mu`.
* {forward}`MeasureTheory.VectorMeasure.withDensity_withDensity_mul` and
  {forward}`MeasureTheory.VectorMeasure.withDensity_const_mul`: composition of densities and
  constant densities.
* {forward}`MeasureTheory.VectorMeasure.apply_eq_setIntegral_of_restrict_eq_withDensityᵥ` and
  {forward}`MeasureTheory.VectorMeasure.variation_apply_eq_setLIntegral_of_restrict_eq_withDensityᵥ`:
  values and variation of a vector measure on subsets of a set on which it has a density.
* {forward}`MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict`: gluing of
  densities along a countable measurable cover.

## References

* W. Rudin, _Real and Complex Analysis_, 3rd ed., McGraw–Hill, 1987, Chapter 6.
* J. Diestel and J. J. Uhl, Jr., _Vector Measures_, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §2: Theorem 4, the variation of an indefinite Bochner
  integral is the integral of the norm of the density, and the compactness of the range.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 1.3: vector measures given
  by Bochner integrable densities and their variation; proof of Theorem 1.3.10, for gluing
  densities along an exhaustion.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X E F G : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A density that is not integrable against {lean}`ν` gives the zero vector measure. -/
@[simp]
theorem withDensityᵥ_of_not_integrable {g : X → F} (hg : ¬Integrable g ν) :
    ν.withDensityᵥ g = 0 := by
  rw [Measure.withDensityᵥ, dite_eq_right hg]

/-- The variation of a vector measure with density {lean}`g` with respect to {lean}`ν` is at most
the measure with density $`\|g\|_e` with respect to {lean}`ν`. This is an equality when the space is
complete and {lean}`g` is integrable with respect to {lean}`ν`, see
{name}`MeasureTheory.Measure.variation_withDensityᵥ`. -/
theorem Measure.variation_withDensityᵥ_le (ν : Measure X) (g : X → F) :
    (ν.withDensityᵥ g).variation ≤ ν.withDensity fun x => ‖g x‖ₑ := by
  by_cases hg : Integrable g ν
  · refine VectorMeasure.variation_le_of_forall_eNorm_le fun s hs => ?_
    rw [withDensityᵥ_apply hg hs, withDensity_apply _ hs]
    exact eNorm_integral_le_lintegral_eNorm _
  · simp only [Measure.withDensityᵥ, hg, dite_false, VectorMeasure.variation_zero]
    exact Measure.zero_le _

/-- The variation of a vector measure with density with respect to {lean}`ν` is absolutely
continuous with respect to {lean}`ν`. -/
theorem Measure.variation_withDensityᵥ_absolutelyContinuous (ν : Measure X) (g : X → F) :
    (ν.withDensityᵥ g).variation ≪ ν :=
  (Measure.absolutelyContinuous_of_le (Measure.variation_withDensityᵥ_le ν g)).trans
    (withDensity_absolutelyContinuous _ _)

/-- If $`\|g\|_e \le C` holds {lean}`ν`-almost everywhere, the variation of the vector measure with
density {lean}`g` with respect to {lean}`ν` is at most $`C \cdot \nu`. Neither integrability of
{lean}`g` nor completeness is needed. -/
theorem Measure.variation_withDensityᵥ_le_smul {g : X → F} {C : ℝ≥0∞}
    (hg : ∀ᵐ x ∂ν, ‖g x‖ₑ ≤ C) : (ν.withDensityᵥ g).variation ≤ C • ν := by
  refine (Measure.variation_withDensityᵥ_le ν g).trans ?_
  rw [← withDensity_const]
  exact withDensity_mono hg

/-- The variation of the vector measure with density {lean}`g` with respect to {lean}`ν` is at most
{lean}`eLpNorm g ∞ ν • ν`. The coefficient is Mathlib's extended $`L^{\infty}` seminorm: the
{lean}`ν`-essential supremum of $`\|g\|_e` when {lean}`g` is {lean}`ν`-a.e. strongly measurable, and
$`\infty` otherwise. This is the bound $`|m|(A) \le \|g\|_{\infty} \nu(A)` that follows from
Diestel–Uhl, Chapter II, §2, Theorem 4. -/
theorem Measure.variation_withDensityᵥ_le_eLpNorm_top_smul (ν : Measure X) (g : X → F) :
    (ν.withDensityᵥ g).variation ≤ eLpNorm g ∞ ν • ν :=
  Measure.variation_withDensityᵥ_le_smul <|
    ae_le_eLpNormEssSup.mono fun _ hx => hx.trans eLpNormEssSup_le_eLpNorm_top

/-- For an integrable density {lean}`g` with values in a Banach space, the variation of the vector
measure with density {lean}`g` with respect to {lean}`ν` is at most $`C \cdot \nu` exactly when
$`\|g\|_e \le C` holds {lean}`ν`-almost everywhere. The measure {lean}`ν` is arbitrary: the textbook
argument for σ-finite {lean}`ν` (Diestel–Uhl, Chapter II, §2, Theorem 4) extends through
{name}`MeasureTheory.withDensity_le_withDensity_iff`. -/
theorem Measure.variation_withDensityᵥ_le_smul_iff [CompleteSpace F] {g : X → F}
    (hg : Integrable g ν) {C : ℝ≥0∞} :
    (ν.withDensityᵥ g).variation ≤ C • ν ↔ ∀ᵐ x ∂ν, ‖g x‖ₑ ≤ C := by
  rw [Measure.variation_withDensityᵥ hg, ← withDensity_const]
  exact withDensity_le_withDensity_iff <|
    ENNReal.aefinStronglyMeasurable_of_aemeasurable hg.hasFiniteIntegral.ne
      hg.aestronglyMeasurable.eNorm

/-- The total variation mass of an integrable Banach-valued density is its integral norm. -/
theorem Measure.variation_real_univ_withDensityᵥ [CompleteSpace F] {g : X → F}
    (hg : Integrable g ν) : (ν.withDensityᵥ g).variation.real Set.univ = ∫ x, ‖g x‖ ∂ν := by
  simp [Measure.variation_withDensityᵥ hg, measureReal_def,
    integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable]

namespace VectorMeasure

variable [CompleteSpace F] {g : X → F} {f : X → E}

omit [NormedSpace ℝ E] [CompleteSpace F] in
/-- A {lean}`ν`-a.e. strongly measurable, essentially bounded function is integrable against the
vector measure with density with respect to {lean}`ν`. -/
theorem integrable_withDensityᵥ_of_bound (hf : AEStronglyMeasurable f ν)
    (C : ℝ) (hfC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) : (ν.withDensityᵥ g).Integrable f := by
  have hac := Measure.variation_withDensityᵥ_absolutelyContinuous ν g
  by_cases hg : Integrable g ν
  swap
  · simp [VectorMeasure.Integrable, Measure.withDensityᵥ, hg]
  have : IsFiniteMeasure (ν.withDensity fun x => ‖g x‖ₑ) := isFiniteMeasure_withDensity hg.2.ne
  have : IsFiniteMeasure (ν.withDensityᵥ g).variation :=
    isFiniteMeasure_of_le _ (Measure.variation_withDensityᵥ_le ν g)
  exact Integrable.of_bound (hf.mono_ac hac) C (hac.ae_le hfC)

omit [CompleteSpace F] in
/-- A change of the integrand on a {lean}`ν`-null set does not change its integral against a vector
measure with density with respect to {lean}`ν`. -/
theorem integral_withDensityᵥ_congr_ae (B : E →L[ℝ] F →L[ℝ] G) {f₁ f₂ : X → E}
    (h : f₁ =ᵐ[ν] f₂) :
    ∫ᵛ x, f₁ x ∂[B; ν.withDensityᵥ g] = ∫ᵛ x, f₂ x ∂[B; ν.withDensityᵥ g] :=
  integral_congr_ae ((Measure.variation_withDensityᵥ_absolutelyContinuous ν g).ae_le h)

/-- The Bochner integral of {lean}`fun x => B (f x) (g x)` against {lean}`ν` is the integral,
against the variation the measure with density $`\|g\|_e` with respect to $`\nu` of
{lean}`ν.withDensityᵥ g`, of the pairing of {lean}`f` with the direction of {lean}`g`. -/
private theorem integral_eq_integral_variation_withDensityᵥ (B : E →L[ℝ] F →L[ℝ] G)
    (hg : Integrable g ν) (f : X → E) :
    ∫ x, B (f x) (g x) ∂ν = ∫ x, B (f x) (‖g x‖⁻¹ • g x) ∂(ν.withDensityᵥ g).variation := by
  rw [Measure.variation_withDensityᵥ hg, integral_withDensity_eq_integral_toReal_smul₀
    hg.aestronglyMeasurable.eNorm (ae_of_all _ fun _ => eNorm_lt_top)]
  congr with x
  rcases eq_or_ne (g x) 0 with hx | hx
  · simp [hx]
  · rw [toReal_eNorm, ← (B (f x)).map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),
      one_smul]

/-- *Integration against a vector measure with density.* For an integrable density {lean}`g` with
respect to {lean}`ν` and a function {lean}`f` integrable against the variation of
{lean}`ν.withDensityᵥ g`, the integral of {lean}`f` against {lean}`ν.withDensityᵥ g` through a
bilinear pairing {lean}`B` is the Bochner integral of {lean}`fun x => B (f x) (g x)` against
{lean}`ν`. -/
theorem integral_withDensityᵥ (B : E →L[ℝ] F →L[ℝ] G) (hg : Integrable g ν)
    (hf : (ν.withDensityᵥ g).Integrable f) :
    ∫ᵛ x, f x ∂[B; ν.withDensityᵥ g] = ∫ x, B (f x) (g x) ∂ν := by
  by_cases hG : CompleteSpace G; swap
  · simp [integral_of_not_completeSpace hG, MeasureTheory.integral_of_not_completeSpace hG]
  -- We prove the equality with the right-hand side written as an integral against the variation
  -- `ρ`, by induction on `f ∈ L¹(ρ)`.
  set ρ := (ν.withDensityᵥ g).variation
  set u : X → F := fun x => ‖g x‖⁻¹ • g x
  have hrhs := integral_eq_integral_variation_withDensityᵥ B hg
  have hu : AEStronglyMeasurable u ρ :=
    (hg.aestronglyMeasurable.norm.inv₀.smul hg.aestronglyMeasurable).mono_ac
      (Measure.variation_withDensityᵥ_absolutelyContinuous ν g)
  have hnorm (f : X → E) (x : X) : ‖B (f x) (u x)‖ ≤ ‖B‖ * ‖f x‖ :=
    (B.le_opNorm₂ _ _).trans (mul_le_of_le_one_right (by positivity)
      (by simp [u, norm_smul, inv_mul_le_one]))
  have hint {f : X → E} (hf : Integrable f ρ) : Integrable (fun x => B (f x) (u x)) ρ :=
    (hf.norm.const_mul ‖B‖).mono' (B.aestronglyMeasurable_comp₂ hf.1 hu)
      (ae_of_all _ (hnorm f))
  rw [hrhs]
  refine Integrable.induction (μ := ρ)
    (fun f => ∫ᵛ x, f x ∂[B; ν.withDensityᵥ g] = ∫ x, B (f x) (u x) ∂ρ) ?_ ?_ ?_ ?_ hf
  · intro c s hs hsρ
    have : IsFiniteMeasure (ρ.restrict s) := ⟨by simpa [hs] using hsρ⟩
    rw [integral_indicator_const _ hs, ← hrhs, withDensityᵥ_apply hg hs,
      ← (B c).integral_comp_comm hg.integrableOn, ← MeasureTheory.integral_indicator hs]
    congr with x
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
    simp only [Pi.add_apply, ContinuousLinearMap.map_add₂]
    rw [integral_fun_add hf₁ hf₂, h₁, h₂, MeasureTheory.integral_add (hint hf₁) (hint hf₂)]
  · -- Both sides are continuous on `L¹(ρ)`; the right-hand side is `‖B‖`-Lipschitz.
    refine isClosed_eq continuous_integral
      (LipschitzWith.of_dist_le_mul (K := ‖B‖₊) fun f₁ f₂ => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, L1.norm_eq_integral_norm, coe_nnNorm,
      ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub (hint (L1.integrable_coeFn f₁)) (hint (L1.integrable_coeFn f₂))]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub f₁ f₂] with x hx
    rw [← ContinuousLinearMap.map_sub₂, hx]
    exact hnorm (f₁ - f₂ : X → E) x
  · intro f₁ f₂ h _ h₁
    rw [← integral_congr_ae h, h₁]
    exact MeasureTheory.integral_congr_ae (h.mono fun x hx => by simp [hx])

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *Integration against a scalar measure with density.* For an integrable scalar density {lean}`g`
with respect to {lean}`ν`,
$`\int f(x) \, d[\operatorname{mul}_{\mathbb{R}, \mathbb{k}}; \operatorname{withDensity}_v(\nu, g)](x) = \int f(x) g(x) \, d\nu(x)`.
Both sides vanish when {lean}`f` is not integrable against the variation of
{lean}`ν.withDensityᵥ g`. -/
theorem integral_mul_withDensityᵥ {g : X → 𝕜} (hg : Integrable g ν) {f : X → 𝕜} :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν.withDensityᵥ g] = ∫ x, f x * g x ∂ν := by
  by_cases hf : (ν.withDensityᵥ g).Integrable f
  · simp [integral_withDensityᵥ _ hg hf]
  rw [integral_undef hf, eq_comm]
  refine MeasureTheory.integral_undef fun hfg ↦ hf ?_
  rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hg,
    integrable_withDensity_iff_integrable_smul₀' hg.aestronglyMeasurable.eNorm
      (ae_of_all _ fun _ => eNorm_lt_top)]
  simp only [toReal_eNorm]
  refine hfg.norm.mono' ?_ (ae_of_all _ fun x => ?_)
  · have : (fun x => ‖g x‖ • f x) = fun x => (f x * g x) * ((‖g x‖ : 𝕜) * (g x)⁻¹) := by
      ext x
      by_cases hx : g x = 0
      · simp [hx]
      · simp [RCLike.real_smul_eq_coe_mul]
        field_simp
    rw [this]
    exact hfg.1.mul ((RCLike.continuous_ofReal.comp_aestronglyMeasurable hg.1.norm).mul
      hg.1.inv₀)
  · simp [norm_smul, norm_mul, mul_comm]

end VectorMeasure

section Range

/-! # The range of a vector measure with density -/

/-- Every value of the vector measure {lean}`ν.withDensityᵥ g` is a set integral of {lean}`g`. -/
theorem Measure.range_withDensityᵥ_subset (ν : Measure X) (g : X → F) :
    Set.range (ν.withDensityᵥ g) ⊆ Set.range fun A : Set X ↦ ∫ x in A, g x ∂ν := by
  rintro - ⟨A, rfl⟩
  by_cases hA : MeasurableSet A
  · by_cases hg : Integrable g ν
    · exact ⟨A, (withDensityᵥ_apply hg hA).symm⟩
    · exact ⟨∅, by simp [withDensityᵥ_of_not_integrable hg]⟩
  · exact ⟨∅, by simp [VectorMeasure.not_measurable _ hA]⟩

/-- For an integrable density {lean}`g`, the values of the vector measure {lean}`ν.withDensityᵥ g`
are exactly the set integrals of {lean}`g` over all sets, measurable or not. -/
theorem Integrable.range_withDensityᵥ {g : X → F} (hg : Integrable g ν) :
    Set.range (ν.withDensityᵥ g) = Set.range fun A : Set X ↦ ∫ x in A, g x ∂ν := by
  refine (ν.range_withDensityᵥ_subset g).antisymm (Set.range_subset_iff.2 fun A ↦ ?_)
  -- `g` vanishes off a measurable set `t` on which `ν` is σ-finite, and there `A` may be
  -- replaced by a measurable hull.
  set t := hg.aefinStronglyMeasurable.sigmaFiniteSet
  have ht : MeasurableSet t := hg.aefinStronglyMeasurable.measurableSet
  have hB : MeasurableSet (toMeasurable (ν.restrict t) A ∩ t) :=
    (measurableSet_toMeasurable _ _).inter ht
  refine ⟨toMeasurable (ν.restrict t) A ∩ t, ?_⟩
  have hdiff : ∫ x in A \ t, g x ∂ν = 0 := integral_eq_zero_of_ae
    (ae_mono (Measure.restrict_mono (Set.sdiff_subset_compl A t) le_rfl)
      hg.aefinStronglyMeasurable.ae_eq_zero_compl)
  rw [withDensityᵥ_apply hg hB, ← integral_inter_add_sdiff (s := A) ht hg.integrableOn, hdiff,
    add_zero, ← Measure.restrict_restrict' ht, ← Measure.restrict_restrict' ht,
    Measure.restrict_toMeasurable_of_sfinite]

/-- The range of the vector measure {lean}`ν.withDensityᵥ g` is totally bounded. -/
theorem Measure.totallyBounded_range_withDensityᵥ (ν : Measure X) (g : X → F) :
    TotallyBounded (Set.range (ν.withDensityᵥ g)) := by
  by_cases hg : Integrable g ν
  · exact hg.range_withDensityᵥ ▸ hg.totallyBounded_range_setIntegral
  · simp [withDensityᵥ_of_not_integrable hg]

/-- The range of the vector measure {lean}`ν.withDensityᵥ g` is relatively compact. -/
theorem Measure.isCompact_closure_range_withDensityᵥ (ν : Measure X) (g : X → F) :
    IsCompact (closure (Set.range (ν.withDensityᵥ g))) := by
  by_cases hg : Integrable g ν
  · exact hg.range_withDensityᵥ ▸ hg.isCompact_closure_range_setIntegral
  · simp [withDensityᵥ_of_not_integrable hg]

end Range

variable {𝕜 : Type*} [RCLike 𝕜] [IsFiniteMeasure ν]

/-- A finite positive measure, regarded as a scalar measure with constant density $`1`, takes the
value {lean}`ν.real s` on a measurable set {lean}`s`. -/
@[simp]
theorem withDensityᵥ_one_apply {s : Set X} (hs : MeasurableSet s) :
    ν.withDensityᵥ (fun _ => (1 : 𝕜)) s = (ν.real s : 𝕜) := by
  rw [withDensityᵥ_apply (integrable_const _) hs, setIntegral_const, RCLike.real_smul_eq_coe_mul,
    mul_one]

/-- A finite positive measure, regarded as a scalar measure with constant density $`1`, has
variation the measure itself. -/
@[simp]
theorem Measure.variation_withDensityᵥ_one :
    (ν.withDensityᵥ fun _ => (1 : 𝕜)).variation = ν := by
  simp [Measure.variation_withDensityᵥ (integrable_const _)]

/-- Integration against a finite positive measure, regarded as a scalar measure with constant
density $`1`, is Bochner integration against the measure. Both sides vanish when {lean}`f` is not
integrable. -/
@[simp]
theorem VectorMeasure.integral_mul_withDensityᵥ_one (f : X → 𝕜) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν.withDensityᵥ fun _ => (1 : 𝕜)] =
      ∫ x, f x ∂ν := by
  by_cases hf : Integrable f ν
  · rw [integral_withDensityᵥ _ (integrable_const _)
      (by rwa [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one])]
    simp
  · rw [integral_undef (by rwa [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one]),
      MeasureTheory.integral_undef hf]

/-! # Vector measures with density with respect to a vector measure -/

namespace VectorMeasure

section General

variable {μ : VectorMeasure X F} {g : X → E} {B : E →L[ℝ] F →L[ℝ] G}

/-- A density that is not integrable against {lean}`μ` gives the zero vector measure. -/
theorem withDensity_of_not_integrable (hg : ¬μ.Integrable g) : μ.withDensity g B = 0 := by
  rw [withDensity, dite_eq_right hg]

/-- The variation of the vector measure {lean}`μ.withDensity g B` is at most $`\|B\|` times the
measure with density $`\|g\|_e` with respect to the variation of {lean}`μ`. -/
theorem variation_withDensity_le_smul (μ : VectorMeasure X F) (g : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) :
    (μ.withDensity g B).variation ≤ ‖B‖₊ • μ.variation.withDensity fun x => ‖g x‖ₑ := by
  refine variation_WithDensity_le.trans (Measure.le_iff.2 fun s hs => ?_)
  rw [MeasureTheory.withDensity_apply _ hs, smul_apply,
    MeasureTheory.withDensity_apply _ hs, ← lintegral_smul_measure, ← Measure.restrict_smul]
  exact lintegral_mono' (Measure.restrict_mono le_rfl (variation_transpose_le μ B)) le_rfl

/-- The variation of a vector measure with density with respect to {lean}`μ` is absolutely
continuous with respect to the variation of {lean}`μ`. -/
theorem variation_withDensity_absolutelyContinuous (μ : VectorMeasure X F) (g : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) : (μ.withDensity g B).variation ≪ μ.variation :=
  (Measure.absolutelyContinuous_of_le variation_WithDensity_le).trans
    ((withDensity_absolutelyContinuous _ _).trans (absolutelyContinuous_variation_transpose μ B))

/-- A vector measure with density with respect to a vector measure has finite variation. This
holds for every density: a non-integrable density gives the zero vector measure. -/
instance isFiniteMeasure_variation_withDensity :
    IsFiniteMeasure (μ.withDensity g B).variation := by
  by_cases hg : μ.Integrable g
  · have := isFiniteMeasure_withDensity (μ := μ.variation) hg.2.ne
    exact isFiniteMeasure_of_le _ (variation_withDensity_le_smul μ g B)
  · rw [withDensity_of_not_integrable hg, variation_zero]
    infer_instance

end General

section Scalar

variable {μ : VectorMeasure X 𝕜} {f g : X → 𝕜}

/-- *The variation of a scalar measure with density.* For a density {lean}`g` integrable against a
scalar measure {lean}`μ`, the variation of $`g \cdot \mu`, given by
{name}`MeasureTheory.VectorMeasure.withDensity` with the pairing {name}`ContinuousLinearMap.mul` is
the measure with density $`\|g\|_e` with respect to the variation of {lean}`μ`. -/
theorem variation_withDensity_mul (hg : μ.Integrable g) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).variation =
      μ.variation.withDensity fun x => ‖g x‖ₑ := by
  rw [variation_withDensity hg fun x y => by simp, variation_transpose_eq _ _ fun x y => by simp]

/-- If a scalar density {lean}`g` is bounded by {lean}`M` almost everywhere for the variation of
{lean}`μ`, then the variation of $`g \cdot \mu` is at most {lean}`M` times the variation of
{lean}`μ`. -/
theorem variation_withDensity_mul_le_smul {M : ℝ} (hgM : ∀ᵐ x ∂μ.variation, ‖g x‖ ≤ M) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).variation ≤
      ENNReal.ofReal M • μ.variation := by
  refine (variation_withDensity_le_smul μ g _).trans ?_
  rw [ContinuousLinearMap.opNNNorm_mul, one_smul, ← withDensity_const]
  exact withDensity_mono (hgM.mono fun x hx => by
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx)

/-- A function {lean}`f` is integrable against the scalar measure $`g \cdot \mu` exactly when
$`f \cdot g` is integrable against {lean}`μ`. -/
theorem integrable_withDensity_mul_iff (hg : μ.Integrable g) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).Integrable f ↔
      μ.Integrable fun x => f x * g x := by
  have hgm : AEStronglyMeasurable g μ.variation := hg.1
  rw [VectorMeasure.Integrable, variation_withDensity_mul hg,
    integrable_withDensity_iff_integrable_smul₀' hgm.eNorm (ae_of_all _ fun _ => eNorm_lt_top)]
  -- The direction `‖g x‖⁻¹ • g x` of `g` has norm at most one and is a.e. strongly measurable.
  -- Multiplying by it, or by its conjugate, converts `‖g‖ • f` into `f * g` and back.
  have hu : AEStronglyMeasurable (fun x => ‖g x‖⁻¹ • g x) μ.variation :=
    hgm.norm.inv₀.smul hgm
  have hub : ∀ᵐ x ∂μ.variation, ‖‖g x‖⁻¹ • g x‖ ≤ 1 :=
    ae_of_all _ fun x => by simp [norm_smul, inv_mul_le_one]
  constructor
  · intro hf
    refine (hf.mul_bdd hu hub).congr (ae_of_all _ fun x => ?_)
    rcases eq_or_ne (g x) 0 with hx | hx
    · simp [hx]
    · have hn : (‖g x‖ : 𝕜) ≠ 0 := by simpa using hx
      simp only [toReal_eNorm, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv]
      field_simp
  · intro hf
    refine (hf.mul_bdd (c := 1) hu.star (hub.mono fun x hx => ?_)).congr
      (ae_of_all _ fun x => ?_)
    · simpa only [Pi.star_apply, star_smul, star_trivial, RCLike.star_def, norm_smul,
        RCLike.norm_conj] using hx
    rcases eq_or_ne (g x) 0 with hx | hx
    · simp [hx]
    · have hn : (‖g x‖ : 𝕜) ≠ 0 := by simpa using hx
      simp only [toReal_eNorm, RCLike.real_smul_eq_coe_mul, Pi.star_apply, star_mul',
        RCLike.star_def, map_inv₀, RCLike.conj_ofReal]
      rw [mul_assoc, mul_left_comm (g x), RCLike.mul_conj]
      field_simp

/-- *Change of density for scalar measures.* For a density {lean}`g` integrable against a scalar
measure {lean}`μ`, integrating {lean}`f` against $`g \cdot \mu`, given by
{name}`MeasureTheory.VectorMeasure.withDensity` with the pairing {name}`ContinuousLinearMap.mul` is
integrating $`f \cdot g` against {lean}`μ`:

$`\int f(x) \, d[\operatorname{mul}_{\mathbb{R}, \mathbb{k}}; g \cdot \mu](x) = \int f(x) g(x) \, d[\operatorname{mul}_{\mathbb{R}, \mathbb{k}}; \mu](x)`.

No hypothesis on {lean}`f` is needed: when {lean}`f` is not integrable against $`g \cdot \mu`, both
sides vanish. -/
theorem integral_withDensity_mul (hg : μ.Integrable g) (f : X → 𝕜) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)] =
      ∫ᵛ x, f x * g x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ] := by
  set η := μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)
  have hρ : η.variation = μ.variation.withDensity fun x => ‖g x‖ₑ := variation_withDensity_mul hg
  have hmul {f : X → 𝕜} (hf : η.Integrable f) : μ.Integrable fun x => f x * g x :=
    (integrable_withDensity_mul_iff hg).1 hf
  by_cases hf : η.Integrable f; swap
  · rw [integral_undef hf, integral_undef (mt (integrable_withDensity_mul_iff hg).2 hf)]
  have hlint (u : X → 𝕜) :
      ∫⁻ x, ‖u x‖ₑ ∂η.variation = ∫⁻ x, ‖u x‖ₑ * ‖g x‖ₑ ∂μ.variation := by
    rw [hρ, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hg.1.eNorm
      (ae_of_all _ fun _ => eNorm_lt_top)]
    simp_rw [Pi.mul_apply, mul_comm]
  refine Integrable.induction (μ := η.variation)
    (fun f => ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; η] =
      ∫ᵛ x, f x * g x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ]) ?_ ?_ ?_ ?_ hf
  · -- On an indicator `c • 1_s`, both sides are `c * ∫ᵛ x in s, g x ∂[mul ℝ 𝕜; μ]`.
    intro c s hs _
    rw [integral_indicator_const _ hs, withDensity_apply hg, ContinuousLinearMap.mul_apply',
      ← integral_const_mul, ← integral_indicator hs]
    congr with x
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
    simp only [Pi.add_apply, add_mul]
    rw [integral_fun_add hf₁ hf₂, h₁, h₂, integral_fun_add (hmul hf₁) (hmul hf₂)]
  · -- Both sides are continuous on `L¹(|g · μ|)`; the right-hand side is `1`-Lipschitz.
    refine isClosed_eq continuous_integral (LipschitzWith.of_edist_le fun f₁ f₂ => ?_).continuous
    rw [eDist_eq_eNorm_sub, ← integral_fun_sub (hmul (L1.integrable_coeFn f₁))
      (hmul (L1.integrable_coeFn f₂)), L1.edist_def]
    simp_rw [← sub_mul, eDist_eq_eNorm_sub, hlint, ← eNorm_mul]
    refine eNorm_integral_le_lintegral_eNorm.trans ?_
    rw [eNorm_eq_nnNorm, ContinuousLinearMap.opNNNorm_mul, ENNReal.coe_one, one_mul]
  · -- A `|g · μ|`-null set meets `{g ≠ 0}` in a `|μ|`-null set, where `f * g` does not see `f`.
    intro f₁ f₂ hae _ h₁
    rw [← integral_congr_ae hae, h₁]
    refine integral_congr_ae ?_
    rw [hρ, EventuallyEq, ae_withDensity_iff' hg.1.eNorm] at hae
    filter_upwards [hae] with x hx
    rcases eq_or_ne (g x) 0 with hgx | hgx
    · simp [hgx]
    · rw [hx (by simpa using hgx)]

/-- *Composition of scalar densities.* Taking density {lean}`h` with respect to $`g \cdot \mu` is
taking density $`h \cdot g` with respect to {lean}`μ`:
$`h \cdot (g \cdot \mu) = (h \cdot g) \cdot \mu`. When {lean}`h` is not integrable against
$`g \cdot \mu`, both sides are $`0`. -/
theorem withDensity_withDensity_mul (hg : μ.Integrable g) (h : X → 𝕜) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).withDensity h
        (ContinuousLinearMap.mul ℝ 𝕜) =
      μ.withDensity (fun x => h x * g x) (ContinuousLinearMap.mul ℝ 𝕜) := by
  by_cases hh : (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).Integrable h; swap
  · rw [withDensity_of_not_integrable hh,
      withDensity_of_not_integrable (mt (integrable_withDensity_mul_iff hg).2 hh)]
  ext s _ : 1
  rw [withDensity_apply hh, withDensity_apply ((integrable_withDensity_mul_iff hg).1 hh),
    restrict_withDensity hg, integral_withDensity_mul hg.restrict]

/-- A constant density {lean}`c` with respect to a scalar measure multiplies the measure by
{lean}`c`. -/
@[simp]
theorem withDensity_const_mul (c : 𝕜) :
    μ.withDensity (fun _ => c) (ContinuousLinearMap.mul ℝ 𝕜) = c • μ := by
  ext s _ : 1
  rw [withDensity_apply (integrable_const c), setIntegral_const, ContinuousLinearMap.mul_apply',
    smul_apply, smul_eq_mul]

end Scalar

section Gluing

omit [IsFiniteMeasure ν]

variable {m : VectorMeasure X F} {s t : Set X} {f : X → F}

/-- If a vector measure {lean}`m` restricted to a measurable set {lean}`s` has density {lean}`f`
with respect to {lean}`ν`, where {lean}`f` is integrable on {lean}`s`, then
{lean}`m t = ∫ x in t, f x ∂ν` for every measurable $`t \subseteq s`. -/
theorem apply_eq_setIntegral_of_restrict_eq_withDensityᵥ (hs : MeasurableSet s)
    (hm : m.restrict s = (ν.restrict s).withDensityᵥ f) (hf : IntegrableOn f s ν)
    (ht : MeasurableSet t) (hts : t ⊆ s) : m t = ∫ x in t, f x ∂ν := by
  rw [← Set.inter_eq_left.2 hts, ← restrict_apply m hs ht, hm, withDensityᵥ_apply hf ht,
    Measure.restrict_restrict ht]

/-- If a vector measure {lean}`m` restricted to a measurable set {lean}`s` has the integrable
density {lean}`f` with respect to {lean}`ν`, then the variation of {lean}`m` on every measurable
$`t \subseteq s` is {lean}`∫⁻ x in t, ‖f x‖ₑ ∂ν`. -/
theorem variation_apply_eq_setLIntegral_of_restrict_eq_withDensityᵥ [CompleteSpace F]
    (hs : MeasurableSet s) (hm : m.restrict s = (ν.restrict s).withDensityᵥ f)
    (hf : IntegrableOn f s ν) (ht : MeasurableSet t) (hts : t ⊆ s) :
    m.variation t = ∫⁻ x in t, ‖f x‖ₑ ∂ν := by
  calc m.variation t = m.variation.restrict s t := by
        rw [Measure.restrict_apply ht, Set.inter_eq_left.2 hts]
    _ = ∫⁻ x in t, ‖f x‖ₑ ∂ν := by
        rw [← variation_restrict hs, hm, Measure.variation_withDensityᵥ hf,
          MeasureTheory.withDensity_apply _ ht,
          Measure.restrict_restrict ht, Set.inter_eq_left.2 hts]

/-- {forward}`MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict` for
densities that are integrable on their pieces. -/
private theorem exists_integrable_eq_withDensityᵥ_of_restrict_of_integrableOn [CompleteSpace F]
    [IsFiniteMeasure m.variation]
    {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n)) (hcover : ⋃ n, S n = Set.univ)
    {f : ℕ → X → F} (hf : ∀ n, IntegrableOn (f n) (S n) ν)
    (hm : ∀ n, m.restrict (S n) = (ν.restrict (S n)).withDensityᵥ (f n)) :
    ∃ g : X → F, Integrable g ν ∧ m = ν.withDensityᵥ g := by
  -- Glue the densities along the disjoint pieces `D n = S n \ (S 0 ∪ ⋯ ∪ S (n - 1))`.
  set D := disjointed S
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hS n
  have hDS (n : ℕ) : D n ⊆ S n := disjointed_subset S n
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed S
  have hDcover : ⋃ n, D n = Set.univ := iUnion_disjointed.trans hcover
  set g : X → F := fun x ↦ ∑' n, (D n).indicator (f n) x
  have hg (n : ℕ) : Set.EqOn g (f n) (D n) := fun x hx ↦ by
    simp only [g]
    rw [tsum_eq_single n fun k hk ↦
        Set.indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hDd hk) hxk hx) _,
      Set.indicator_of_mem hx]
  have hgm : AEStronglyMeasurable g ν := by
    rw [← Measure.restrict_univ (μ := ν), ← hDcover, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ ((hf n).aestronglyMeasurable.mono_set (hDS n)).congr
      ((ae_restrict_mem (hD n)).mono fun x hx ↦ (hg n hx).symm)
  -- The norm of `g` integrates to the total variation of `m`.
  have hlint : ∫⁻ x, ‖g x‖ₑ ∂ν = m.variation Set.univ := by
    rw [← setLIntegral_univ, ← hDcover, lintegral_iUnion hD hDd, measure_iUnion hDd hD]
    refine tsum_congr fun n ↦ ?_
    rw [setLIntegral_congr_fun (hD n) fun x hx ↦ by rw [hg n hx],
      variation_apply_eq_setLIntegral_of_restrict_eq_withDensityᵥ (hS n) (hm n) (hf n) (hD n)
        (hDS n)]
  have hgi : Integrable g ν :=
    ⟨hgm, by rw [hasFiniteIntegral_def, hlint]; exact measure_lt_top _ _⟩
  -- Both vector measures are countably additive over the pieces `A ∩ D n`.
  refine ⟨g, hgi, ext fun A hA ↦ ?_⟩
  have hAD (n : ℕ) : MeasurableSet (A ∩ D n) := hA.inter (hD n)
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ D n) := fun i j hij ↦
    (hDd hij).mono Set.inter_subset_right Set.inter_subset_right
  have hA_eq : A = ⋃ n, A ∩ D n := by rw [← Set.inter_iUnion, hDcover, Set.inter_univ]
  rw [hA_eq, m.of_disjoint_iUnion hAD hdisj, (ν.withDensityᵥ g).of_disjoint_iUnion hAD hdisj]
  refine tsum_congr fun n ↦ ?_
  rw [apply_eq_setIntegral_of_restrict_eq_withDensityᵥ (hS n) (hm n) (hf n) (hAD n)
    (Set.inter_subset_right.trans (hDS n)), withDensityᵥ_apply hgi (hAD n)]
  exact MeasureTheory.setIntegral_congr_fun (hAD n) fun x hx ↦ (hg n hx.2).symm

/-- *Gluing of densities.* Let $`S(n)` be measurable sets covering {lean}`X`. If a vector measure
{lean}`m` of finite variation has a density $`f(n)` with respect to {lean}`ν` on each $`S(n)`, then
it has a single integrable density with respect to {lean}`ν` on all of {lean}`X`. -/
theorem exists_integrable_eq_withDensityᵥ_of_restrict [CompleteSpace F]
    [IsFiniteMeasure m.variation]
    {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n)) (hcover : ⋃ n, S n = Set.univ)
    {f : ℕ → X → F} (hm : ∀ n, m.restrict (S n) = (ν.restrict (S n)).withDensityᵥ (f n)) :
    ∃ g : X → F, Integrable g ν ∧ m = ν.withDensityᵥ g := by
  classical
  -- A density that is not integrable on `S n` gives the zero vector measure there, which also has
  -- the density `0`.
  refine exists_integrable_eq_withDensityᵥ_of_restrict_of_integrableOn hS hcover
    (f := fun n ↦ if Integrable (f n) (ν.restrict (S n)) then f n else 0) (fun n ↦ ?_) fun n ↦ ?_
  · split_ifs with h
    exacts [h, integrable_zero _ _ _]
  · split_ifs with h
    · exact hm n
    · rw [hm n, withDensityᵥ_zero]
      simp only [Measure.withDensityᵥ, h, dite_false]

end Gluing

end VectorMeasure

end MeasureTheory
