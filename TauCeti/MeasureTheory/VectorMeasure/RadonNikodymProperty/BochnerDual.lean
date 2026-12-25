/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.FunctionalLocalization
import TauCeti.MeasureTheory.Measure.Decomposition.Exhaustion
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.LpDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SeparableDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality of Bochner spaces and the Radon–Nikodým property of the dual

Let $`X` be a normed space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, let $`\mu` be a
σ-finite measure and let $`p, q` be Hölder conjugate exponents. The integral pairing

{name}`TauCeti.bochnerDualMap` (with explicit arguments $`\mathbb{k}, X, \mu, p, q`), a continuous
$`\mathbb{k}`-linear map $`L^q(\mu; X^\star) \to (L^p(\mu; X))^\star`,
$`g \mapsto (f \mapsto \int g(s)(f(s))\, d\mu)`,

is an isometry, so it identifies $`L^q(\mu; X^\star)` with a closed subspace of the dual of
$`L^p(\mu; X)`. This file proves that for $`1 \le p < \infty` it is onto exactly when the dual
$`X^\star` has the Radon–Nikodým property with respect to $`\mu`
({forward}`TauCeti.bochnerDualMap_surjective_iff`); $`X` need not be complete. In that case the
pairing is a linear isometric equivalence $`L^q(\mu; X^\star) \simeq (L^p(\mu; X))^\star`
({forward}`TauCeti.bochnerDualEquivOfHasRNPWith`). The implication from surjectivity to the
Radon–Nikodým property also holds at $`p = \infty`.

_Surjectivity gives the Radon–Nikodým property._ The proof turns a vector measure into a functional.
Let $`m` be an $`X^\star`-valued vector measure of finite variation $`|m| \ll \mu`. Since $`|m|` and
$`\mu` are σ-finite, the space is exhausted by measurable sets $`U(n)` of finite measure on which
$`|m| \le n \cdot \mu` ({name}`MeasureTheory.Measure.exists_monotone_restrict_le_smul_restrict`). On
such a set $`s`, with $`|m| \le C \cdot \mu` there, the set function $`t \mapsto m (t \cap s)` is
dominated by $`C \cdot \mu`, so {name}`MeasureTheory.L1.setToL1'` extends
$`𝟙_t x \mapsto m (t \cap s) x` to a bounded functional on $`L^1(\mu|_s; X)`. Composing with the
restriction $`L^p(\mu; X) \to L^p(\mu|_s; X)` and the inclusion
$`L^p(\mu|_s; X) \subseteq L^1(\mu|_s; X)`, valid because $`\mu s < \infty`, gives a functional
$`\Phi` on $`L^p(\mu; X)`. If $`\Phi = \operatorname{bochnerDualMap}(g)`, then
$`m (t \cap s) x = \int_{t \cap s} g(\cdot) x \, d\mu` for all $`t` and $`x`, so $`g` is a density
of $`m` on $`s`. The densities on the sets $`U(n)` glue to a single integrable density
({name}`MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict`).

_The Radon–Nikodým property gives surjectivity._ This direction is
{name}`TauCeti.HasRNPWith.bochnerDualMap_surjective`, which represents each functional on
$`L^p(\mu; X)` by a density obtained from the Radon–Nikodým property on sets of finite measure.

The σ-finiteness of $`\mu` cannot be dropped for $`p < \infty`: if $`\mu` gives a single point
infinite mass, then $`L^p(\mu; X) = 0` and the pairing is onto, but a vector measure on that point
with a nonzero value has no integrable density.

_The intrinsic property and arbitrary measures._ If $`X^\star` has the intrinsic Radon–Nikodým
property {name}`TauCeti.HasRNP`, then it has the property with respect to every σ-finite measure, so
the pairing is onto for σ-finite $`\mu` and $`1 \le p < \infty`. For $`1 < p < \infty` the measure
may be arbitrary ({forward}`TauCeti.HasRNP.bochnerDualMap_surjective`): a functional $`\Phi` on
$`L^p(\mu; X)` is carried by a set $`s` on which $`\mu` is σ-finite, so it is the pairing with the
extension by zero of a density representing $`\Phi` on $`L^p(\mu|_s; X)`
({name}`TauCeti.bochnerDualMap_surjective_of_forall_sigmaFinite_restrict`).

## Main results

* {forward}`MeasureTheory.VectorMeasure.exists_strongDual_apply_indicatorConstLp_eq`: an
  $`X^\star`-valued vector measure dominated by $`C \cdot \mu` on a set $`s` of finite measure
  defines a functional on $`L^p(\mu; X)` sending $`𝟙_t x` to $`m (t \cap s) x`.
* {forward}`TauCeti.hasRNPWith_strongDual_of_bochnerDualMap_surjective`: for a σ-finite measure
  $`\mu`, surjectivity of the integral pairing $`L^q(\mu; X^\star) \to (L^p(\mu; X))^\star` implies
  that $`X^\star` has the Radon–Nikodým property with respect to $`\mu`.
* {forward}`TauCeti.bochnerDualMap_surjective_iff`: for $`1 \le p < \infty` and σ-finite $`\mu`, the
  integral pairing is onto if and only if $`X^\star` has the Radon–Nikodým property with respect to
  $`\mu`.
* {forward}`TauCeti.bochnerDualEquivOfHasRNPWith`: the resulting linear isometric equivalence
  $`L^q(\mu; X^\star) \simeq_{li} (L^p(\mu; X))^\star`, with its integral formulas
  {forward}`TauCeti.bochnerDualEquivOfHasRNPWith_apply` and
  {forward}`TauCeti.integral_bochnerDualEquivOfHasRNPWith_symm_apply`.
* {forward}`TauCeti.HasRNP.bochnerDualMap_surjective`: if $`X^\star` has the intrinsic Radon–Nikodým
  property and $`1 \le p < \infty`, the pairing is onto, for an arbitrary measure when $`1 < p` and
  for a σ-finite measure when $`p = 1`.
* {forward}`TauCeti.bochnerDualMap_surjective_of_separable`: the pairing is onto when the dual of a
  real or complex normed space is separable, under the same conditions on $`p` and $`\mu`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Theorem 1.3.10 and Corollary 1.3.13.
* J. Diestel and J. J. Uhl, Jr., _Vector Measures_, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter IV, §1.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace MeasureTheory.VectorMeasure

/-- An $`X^\star`-valued vector measure {lean}`m` with $`\|m (t \cap s)\| \le C \mu (t \cap s)` for
every measurable $`t`, on a measurable set {lean}`s` of finite measure, defines a functional $`\Phi`
on $`L^p(\mu; X)` with $`\Phi (𝟙_t x) = m (t \cap s) x` for every measurable set $`t` of finite
measure and every $`x`. -/
theorem exists_strongDual_apply_indicatorConstLp_eq
    (m : VectorMeasure S (StrongDual 𝕜 X)) {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    {C : ℝ≥0} (hC : ∀ t, MeasurableSet t → ‖m (t ∩ s)‖ₑ ≤ C * μ (t ∩ s)) :
    ∃ Φ : StrongDual 𝕜 (Lp X p μ), ∀ (t : Set S) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (x : X),
      Φ (indicatorConstLp p ht hμt x) = m (t ∩ s) x := by
  -- `MeasureTheory.L1.setToL1'` extends real-linear set functions, so view `X` as a real space.
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  -- The set function `t ↦ m (t ∩ s)`, as real-linear maps `X → 𝕜`, is dominated by `C • μ|_s`.
  set T : Set S → X →L[ℝ] 𝕜 := fun t ↦ (m.restrict s t).restrictScalars ℝ with hT_def
  have hT : DominatedFinMeasAdditive (μ.restrict s) T C := by
    refine ⟨fun t u ht hu _ _ htu ↦ ?_, fun t ht _ ↦ ?_⟩
    · simp [hT_def, (m.restrict s).of_union htu ht hu]
    · have hle : ‖m.restrict s t‖ₑ ≤ C * μ.restrict s t := by
        rw [VectorMeasure.restrict_apply _ hs ht, Measure.restrict_apply ht]
        exact hC t ht
      rw [ContinuousLinearMap.norm_restrictScalars, ← toReal_eNorm, measureReal_def,
        ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hle
  have h_smul : ∀ (c : 𝕜) (t : Set S) (x : X), T t (c • x) = c • T t x := fun c t x ↦ by
    simp [hT_def]
  -- Restrict to `s`, lower the exponent to `1`, and apply the extension of `T`.
  refine ⟨(L1.setToL1' 𝕜 hT h_smul).comp ((Lp.ofExponentLEL 𝕜 X (Fact.out : 1 ≤ p)).comp
    (LpToLpRestrictCLM S X 𝕜 μ p s)), fun t ht hμt x ↦ ?_⟩
  have hμt' : μ.restrict s t ≠ ∞ := measure_ne_top _ _
  have hind : Lp.ofExponentLEL 𝕜 X (Fact.out : 1 ≤ p)
      (LpToLpRestrictCLM S X 𝕜 μ p s (indicatorConstLp p ht hμt x)) =
      indicatorConstLp 1 ht hμt' x := by
    refine Lp.ext ?_
    rw [Lp.coeFn_ofExponentLEL]
    exact ((LpToLpRestrictCLM_coeFn 𝕜 s _).trans (ae_restrict_of_ae indicatorConstLp_coeFn)).trans
      indicatorConstLp_coeFn.symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hind,
    ← L1.setToL1_eq_setToL1' hT h_smul, L1.setToL1_indicatorConstLp hT ht hμt' x]
  simp [hT_def, VectorMeasure.restrict_apply _ hs ht]

end MeasureTheory.VectorMeasure

namespace TauCeti

variable [q.HolderConjugate p]

/-- If the integral pairing with $`g \in L^q(\mu; X^\star)` takes $`𝟙_t x` to $`m (t \cap s) x` for
every measurable set $`t` of finite measure and every $`x`, for a measurable set {lean}`s` of finite
measure, then {lean}`g` is a density of the restriction of {lean}`m` to {lean}`s`. -/
private theorem restrict_eq_withDensityᵥ_of_bochnerDualMap_apply_indicatorConstLp
    (m : VectorMeasure S (StrongDual 𝕜 X)) {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (g : Lp (StrongDual 𝕜 X) q μ)
    (hg : ∀ (t : Set S) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (x : X),
      bochnerDualMap 𝕜 X μ p q g (indicatorConstLp p ht hμt x) = m (t ∩ s) x) :
    m.restrict s = (μ.restrict s).withDensityᵥ g := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  have hgi : IntegrableOn g s μ := ((Lp.memLp g).restrict s).integrable Fact.out
  refine VectorMeasure.ext fun t ht ↦ ?_
  have hts : MeasurableSet (t ∩ s) := ht.inter hs
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hgi ht, Measure.restrict_restrict ht]
  ext x
  have hμts : μ (t ∩ s) ≠ ∞ := measure_inter_ne_top_of_right_ne_top hμs
  have hgx := hg (t ∩ s) hts hμts x
  rw [inter_assoc, inter_self,
    bochnerDualMap_apply_of_ae_eq (Filter.EventuallyEq.refl _ _) indicatorConstLp_coeFn] at hgx
  rw [ContinuousLinearMap.integral_apply (hgi.mono_set inter_subset_right) x, ← hgx,
    ← integral_indicator hts]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ t ∩ s <;> simp [hy]

/-- *Duality of Bochner spaces gives the Radon–Nikodým property of the dual.* If, for a σ-finite
measure {lean}`μ` and Hölder conjugate exponents $`p, q`, every functional on $`L^p(\mu; X)` is the
integral pairing with some $`g \in L^q(\mu; X^\star)`, then $`X^\star` has the Radon–Nikodým
property with respect to {lean}`μ`. -/
theorem hasRNPWith_strongDual_of_bochnerDualMap_surjective [SigmaFinite μ]
    (hJ : Function.Surjective (bochnerDualMap 𝕜 X μ p q)) :
    HasRNPWith (StrongDual 𝕜 X) μ := by
  rw [hasRNPWith_def]
  intro m _ hac
  -- Exhaust the space by sets `U n` of finite measure on which `|m| ≤ n • μ`.
  obtain ⟨U, -, hU, hcover, hμU, -, hle⟩ :=
    Measure.exists_monotone_restrict_le_smul_restrict (μ := μ) (ν := m.variation) hac
  have hbound (n : ℕ) (t : Set S) (ht : MeasurableSet t) :
      ‖m (t ∩ U n)‖ₑ ≤ (n : ℝ≥0) * μ (t ∩ U n) := by
    calc ‖m (t ∩ U n)‖ₑ ≤ m.variation (t ∩ U n) := m.eNorm_measure_le_variation _
      _ = m.variation.restrict (U n) t := (Measure.restrict_apply ht).symm
      _ ≤ ((n : ℝ≥0∞) • μ.restrict (U n)) t := hle n t
      _ = (n : ℝ≥0) * μ (t ∩ U n) := by simp [Measure.restrict_apply ht]
  -- On each `U n`, the vector measure gives a functional, represented by some `g n`.
  choose Φ hΦ using fun n ↦ m.exists_strongDual_apply_indicatorConstLp_eq (p := p) (hU n)
    (hμU n).ne (hbound n)
  choose g hg using fun n ↦ hJ (Φ n)
  -- Each `g n` is a density of `m` on `U n`, and these densities glue.
  exact VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict hU hcover fun n ↦
    restrict_eq_withDensityᵥ_of_bochnerDualMap_apply_indicatorConstLp m (hU n) (hμU n).ne (g n)
      fun t ht hμt x ↦ by rw [hg n, hΦ n]

/-! ### Duality of Bochner spaces -/

/-- *Duality of Bochner spaces and the Radon–Nikodým property.* For a σ-finite measure {lean}`μ`,
$`1 \le p < \infty` and the Hölder conjugate exponent {lean}`q`, the integral pairing
$`L^q(\mu; X^\star) \to (L^p(\mu; X))^\star` is onto if and only if $`X^\star` has the Radon–Nikodým
property with respect to {lean}`μ`. -/
theorem bochnerDualMap_surjective_iff [SigmaFinite μ] (hp : p ≠ ∞) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) ↔ HasRNPWith (StrongDual 𝕜 X) μ :=
  ⟨hasRNPWith_strongDual_of_bochnerDualMap_surjective, (·.bochnerDualMap_surjective hp)⟩

variable (𝕜 X μ p q) in
/-- *Duality of Bochner spaces.* If {lean}`μ` is σ-finite, $`1 \le p < \infty` and $`X^\star` has
the Radon–Nikodým property with respect to {lean}`μ`, the integral pairing
$`g \mapsto (f \mapsto \int g(s)(f(s))\, d\mu)` identifies $`L^q(\mu; X^\star)` linearly and
isometrically with the dual of $`L^p(\mu; X)`, where {lean}`q` is the Hölder conjugate exponent of
{lean}`p`. -/
noncomputable def bochnerDualEquivOfHasRNPWith [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) :
    Lp (StrongDual 𝕜 X) q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp X p μ) :=
  LinearIsometryEquiv.ofSurjective ⟨(bochnerDualMap 𝕜 X μ p q).toLinearMap, norm_bochnerDualMap⟩
    (hX.bochnerDualMap_surjective hp)

/-- The duality equivalence pairs $`g \in L^q(\mu; X^\star)` with $`f \in L^p(\mu; X)` by
integration. -/
@[simp]
theorem bochnerDualEquivOfHasRNPWith_apply [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    bochnerDualEquivOfHasRNPWith 𝕜 X μ p q hp hX g f = ∫ s, g s (f s) ∂μ := by
  rw [bochnerDualEquivOfHasRNPWith, LinearIsometryEquiv.coe_ofSurjective]
  exact bochnerDualMap_apply g f

/-- The density in $`L^q(\mu; X^\star)` representing a functional {lean}`Φ` on $`L^p(\mu; X)`
integrates to {lean}`Φ f` against every $`f \in L^p(\mu; X)`. -/
@[simp]
theorem integral_bochnerDualEquivOfHasRNPWith_symm_apply [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (Φ : StrongDual 𝕜 (Lp X p μ)) (f : Lp X p μ) :
    ∫ s, (bochnerDualEquivOfHasRNPWith 𝕜 X μ p q hp hX).symm Φ s (f s) ∂μ = Φ f := by
  rw [← bochnerDualEquivOfHasRNPWith_apply hp hX, LinearIsometryEquiv.apply_symm_apply]

/-- *Duality of Bochner spaces under the intrinsic Radon–Nikodým property.* If the dual $`X^\star`
has the Radon–Nikodým property, $`1 \le p < \infty` and {lean}`q` is the Hölder conjugate exponent,
then every functional on $`L^p(\mu; X)` is the integral pairing with some
$`g \in L^q(\mu; X^\star)`, provided $`1 < p` or {lean}`μ` is σ-finite. For $`1 < p` the measure
{lean}`μ` is arbitrary. -/
theorem HasRNP.bochnerDualMap_surjective (h : HasRNP (StrongDual 𝕜 X))
    (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) := by
  obtain hp1 | hμ := hμ
  · exact bochnerDualMap_surjective_of_forall_sigmaFinite_restrict
      ((Fact.out : 1 ≤ p).lt_of_ne' hp1) hp fun s _ _ ↦
        (h.hasRNPWith (μ.restrict s)).bochnerDualMap_surjective hp
  · exact (h.hasRNPWith μ).bochnerDualMap_surjective hp

/-- *Duality of Bochner spaces with separable dual.* If the dual of a real or complex normed space
{lean}`X` is separable, then for $`1 \le p < \infty` every functional on $`L^p(\mu; X)` is the
integral pairing with some $`g \in L^q(\mu; X^\star)`, {lean}`q` the Hölder conjugate exponent of
{lean}`p`, provided $`1 < p` or {lean}`μ` is σ-finite. -/
theorem bochnerDualMap_surjective_of_separable
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)] (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) :=
  hasRNP_strongDual_of_separable.bochnerDualMap_surjective hp hμ

end TauCeti
