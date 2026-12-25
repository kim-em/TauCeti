/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.Stable.Isotropic
import TauCeti.Analysis.Normed.Lp.Summation
import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator
import TauCeti.Probability.Distributions.Gaussian.HilbertEmbedding
import TauCeti.Probability.Distributions.Stable.LinearCombination
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Independence.Atomless
import scripts.DocRoles

set_option doc.verso true

/-!
# Sequence spaces $`\mathcal{l}^q` inside $`L^p` through stable variables

Let $`1 \le p < q \le 2` and let $`(g_i)` be independent real symmetric $`q`-stable variables of
unit scale in $`L^p`. Every finite combination has norm
$`\|\sum_i a_i \cdot g_i\|_p = c \left(\sum_i |a_i|^q\right)^{1/q}` with $`c` the $`L^p` norm of a
single $`g_i` ({name}`TauCeti.Probability.norm_sum_smul_stableMeasure`), so $`c^{-1} \cdot g` spans
an isometric copy of $`\mathcal{l}^q`
({forward}`TauCeti.Probability.exists_linearIsometry_lp_stableMeasure`). Over $`\mathbb{C}` the same
holds for $`q < 2` with isotropic complex symmetric stable variables
({forward}`TauCeti.Probability.exists_linearIsometry_lp_isotropicComplexStableMeasure`).

On an atomless standard Borel probability space $`(\Omega, P)`, for instance the unit interval with
Lebesgue measure, such independent families exist. Together with the disjoint indicators for
$`p = q` and the Gaussian span for $`q = 2`, this embeds the sequence space $`\mathcal{l}^q`
linearly and isometrically into $`L^p(P)` whenever $`1 \le p \le q \le 2`, and for $`q = 2` and
every finite $`p \ge 1`, over the real and the complex scalars
({forward}`MeasureTheory.Measure.exists_linearIsometry_lp_Lp_real_of_nullSingleton` and
{forward}`MeasureTheory.Measure.exists_linearIsometry_lp_Lp_complex_of_nullSingleton`).

## Main results

* {forward}`TauCeti.Probability.exists_linearIsometry_lp_stableMeasure`: independent real symmetric
  $`q`-stable variables in $`L^p`, $`1 \le p < q \le 2`, span an isometric copy of real
  $`\mathcal{l}^q`.
* {forward}`TauCeti.Probability.exists_linearIsometry_lp_isotropicComplexStableMeasure`: independent
  isotropic complex symmetric $`q`-stable variables in $`L^p`, $`1 \le p < q < 2`, span an isometric
  copy of complex $`\mathcal{l}^q`.
* {forward}`MeasureTheory.Measure.exists_linearIsometry_lp_Lp_real_of_nullSingleton`,
  {forward}`MeasureTheory.Measure.exists_linearIsometry_lp_Lp_complex_of_nullSingleton`:
  $`\mathcal{l}^q` embeds isometrically into $`L^p` of an atomless standard Borel probability space.

## References

* F. Albiac, N. J. Kalton, _Topics in Banach Space Theory_, Graduate Texts in Mathematics 233,
  Springer, 2006, chapter 6.
* G. Samorodnitsky, M. S. Taqqu, _Stable Non-Gaussian Random Processes_, Chapman & Hall, 1994,
  sections 1.2 and 2.5.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℝ≥0∞}

/-- A stability exponent $`1 \le q \le 2` lies in $`(0, 2]` as a real number. -/
private theorem toReal_mem_Ioc_zero_two [Fact (1 ≤ q)] (hq : q ≤ 2) : q.toReal ∈ Set.Ioc 0 2 :=
  ⟨ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
    (hq.trans_lt ENNReal.ofNat_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hq)⟩

/-- A stability exponent $`1 \le q < 2` lies in $`(0, 2)` as a real number. -/
private theorem toReal_mem_Ioo_zero_two [Fact (1 ≤ q)] (hq : q < 2) : q.toReal ∈ Set.Ioo 0 2 :=
  ⟨(toReal_mem_Ioc_zero_two hq.le).1,
    by simpa using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hq⟩

/-- An integrability exponent below a stability exponent $`q \le 2` stays below it as a real
number. -/
private theorem toReal_lt_toReal_of_le_two (hpq : p < q) (hq : q ≤ 2) : p.toReal < q.toReal :=
  ENNReal.toReal_strict_mono (hq.trans_lt ENNReal.ofNat_lt_top).ne hpq

/-- *Independent stable variables span $`\mathcal{l}^q`.* Let $`1 \le p < q \le 2`, let {lean}`g` be
an independent family in real $`L^p` of symmetric {lean}`q`-stable variables of unit scale, and let
$`c = \|\gamma\|_p` be the $`L^p` norm of their common law
{forward_lean}`γ = stableMeasure q 0 1 0`. Then sending the $`i`-th unit vector to
$`c^{-1} \cdot g i` extends to a linear isometry from real $`\mathcal{l}^q(\iota)` onto the closed
linear span of {lean}`g`. -/
theorem exists_linearIsometry_lp_stableMeasure [Fact (1 ≤ p)] [Fact (1 ≤ q)] [DecidableEq ι]
    (hpq : p < q) (hq : q ≤ 2) (g : ι → Lp ℝ p P) (hInd : iIndepFun (fun i ↦ (g i : Ω → ℝ)) P)
    (hLaw : ∀ i, HasLaw (g i) (stableMeasure q.toReal 0 1 0) P) :
    ∃ J : lp (fun _ : ι ↦ ℝ) q →ₗᵢ[ℝ] Lp ℝ p P,
      (∀ i, J (lp.single q i 1) = (eLpNorm id p (stableMeasure q.toReal 0 1 0)).toReal⁻¹ • g i) ∧
        Set.range J = closure (Submodule.span ℝ (Set.range g)) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpq' := toReal_lt_toReal_of_le_two hpq hq
  have hα := toReal_mem_Ioc_zero_two hq
  have hc := toReal_eLpNorm_id_stableMeasure_pos (β := 0) hα (by simp) 0 one_ne_zero hp₀
    hpq.ne_top hpq'
  -- Over `ℝ`, `RCLike.ofReal` is the identity, so the unit-vector clause of the general statement
  -- is the stated one.
  exact exists_linearIsometry_lp_of_norm_sum_smul (𝕜 := ℝ)
    (c := (eLpNorm id p (stableMeasure q.toReal 0 1 0)).toReal) g hc fun s a ↦ by
    rw [norm_sum_smul_stableMeasure hα g hInd hLaw s a, one_div]
    simp only [NNReal.coe_one, mul_one, Real.norm_eq_abs]

/-- *Independent isotropic complex stable variables span complex $`\mathcal{l}^q`.* Let
$`1 \le p < q < 2`, let {lean}`g` be an independent family in complex $`L^p` of isotropic complex
symmetric {lean}`q`-stable variables of unit scale, and let $`c` be the $`L^p` norm of their common
law. Then sending the $`i`-th unit vector to $`c^{-1} \cdot g i` extends to a linear isometry from
complex $`\mathcal{l}^q(\iota)` onto the closed linear span of {lean}`g`. -/
theorem exists_linearIsometry_lp_isotropicComplexStableMeasure [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [DecidableEq ι] (hpq : p < q) (hq : q < 2) (g : ι → Lp ℂ p P)
    (hInd : iIndepFun (fun i ↦ (g i : Ω → ℂ)) P)
    (hLaw : ∀ i, HasLaw (g i) (isotropicComplexStableMeasure q.toReal) P) :
    ∃ J : lp (fun _ : ι ↦ ℂ) q →ₗᵢ[ℂ] Lp ℂ p P,
      (∀ i, J (lp.single q i 1) =
        ((eLpNorm id p (isotropicComplexStableMeasure q.toReal)).toReal⁻¹ : ℂ) • g i) ∧
        Set.range J = closure (Submodule.span ℂ (Set.range g)) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpq' := toReal_lt_toReal_of_le_two hpq hq.le
  have hα := toReal_mem_Ioo_zero_two hq
  have hc := toReal_eLpNorm_id_isotropicComplexStableMeasure_pos hα hp₀ hpq.ne_top hpq'
  -- `RCLike.ofReal` on `ℂ` is the coercion `ℝ → ℂ`, so the general statement applies verbatim.
  exact exists_linearIsometry_lp_of_norm_sum_smul (𝕜 := ℂ)
    (c := (eLpNorm id p (isotropicComplexStableMeasure q.toReal)).toReal) g hc fun s a ↦ by
    rw [norm_sum_smul_isotropicComplexStableMeasure hα (σ := 1) g s (hInd.restrict s)
      (fun i _ ↦ by simpa using hLaw i) a, one_div]
    simp only [Pi.one_apply, NNReal.coe_one, mul_one]

end TauCeti.Probability

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] [NullSingletonClass P] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- *Real $`\mathcal{l}^q` inside real $`L^p` of an atomless space.* On an atomless standard Borel
probability space, for instance the unit interval with Lebesgue measure, the real sequence space
$`\mathcal{l}^q(\iota)` over a countable index type embeds linearly and isometrically into $`L^p(P)`
when $`1 \le p \le q \le 2`, and when $`q = 2` and $`1 \le p < \infty`. The embedding uses
normalized disjoint indicators for $`p = q`, independent symmetric {lean}`q`-stable variables for
$`p < q`, and independent Gaussians for $`q = 2`. -/
theorem exists_linearIsometry_lp_Lp_real_of_nullSingleton (ι : Type*) [Countable ι]
    (h : (p ≤ q ∧ q ≤ 2) ∨ (q = 2 ∧ p ≠ ∞)) :
    Nonempty (lp (fun _ : ι ↦ ℝ) q →ₗᵢ[ℝ] Lp ℝ p P) := by
  classical
  rcases h with ⟨hpq, hq⟩ | ⟨rfl, hp⟩
  · rcases hpq.lt_or_eq with hpq | rfl
    · have hα := toReal_mem_Ioc_zero_two hq
      have := isProbabilityMeasure_stableMeasure (β := 0) hα (by simp) 1 0
      obtain ⟨g, hind, hlaw⟩ := exists_hasLaw_iIndepFun_Lp_of_nullSingleton P ι
        (stableMeasure q.toReal 0 1 0) (p := p)
        ((memLp_id_stableMeasure_iff hα (by simp) hpq.ne_top).2
          (Or.inr (Or.inr (toReal_lt_toReal_of_le_two hpq hq))))
      exact ⟨(exists_linearIsometry_lp_stableMeasure hpq hq g hind hlaw).choose⟩
    · exact exists_linearIsometry_lp_Lp_of_nullSingleton ℝ ι ℝ
        (hq.trans_lt ENNReal.ofNat_lt_top).ne
  · exact exists_linearIsometry_lpTwo_Lp_real_of_nullSingleton P ι hp

/-- *Complex $`\mathcal{l}^q` inside complex $`L^p` of an atomless space.* On an atomless standard
Borel probability space, for instance the unit interval with Lebesgue measure, the complex sequence
space $`\mathcal{l}^q(\iota)` over a countable index type embeds linearly and isometrically into
$`L^p(P)` when $`1 \le p \le q \le 2`, and when $`q = 2` and $`1 \le p < \infty`. The embedding uses
normalized disjoint indicators for $`p = q`, independent isotropic complex symmetric
{lean}`q`-stable variables for $`p < q < 2`, and independent proper complex Gaussians for $`q = 2`.
-/
theorem exists_linearIsometry_lp_Lp_complex_of_nullSingleton (ι : Type*) [Countable ι]
    (h : (p ≤ q ∧ q ≤ 2) ∨ (q = 2 ∧ p ≠ ∞)) :
    Nonempty (lp (fun _ : ι ↦ ℂ) q →ₗᵢ[ℂ] Lp ℂ p P) := by
  classical
  rcases h with ⟨hpq, hq⟩ | ⟨rfl, hp⟩
  · rcases hpq.lt_or_eq with hpq | rfl
    · rcases hq.lt_or_eq with hq | rfl
      · have hα := toReal_mem_Ioo_zero_two hq
        have := isProbabilityMeasure_isotropicComplexStableMeasure hα
        obtain ⟨g, hind, hlaw⟩ := exists_hasLaw_iIndepFun_Lp_of_nullSingleton P ι
          (isotropicComplexStableMeasure q.toReal) (p := p)
          (memLp_id_isotropicComplexStableMeasure hα hpq.ne_top
            (toReal_lt_toReal_of_le_two hpq hq.le))
        exact ⟨(exists_linearIsometry_lp_isotropicComplexStableMeasure hpq hq g hind
          hlaw).choose⟩
      · exact exists_linearIsometry_lpTwo_Lp_complex_of_nullSingleton P ι hpq.ne_top
    · exact exists_linearIsometry_lp_Lp_of_nullSingleton ℂ ι ℂ
        (hq.trans_lt ENNReal.ofNat_lt_top).ne
  · exact exists_linearIsometry_lpTwo_Lp_complex_of_nullSingleton P ι hp

end MeasureTheory.Measure
