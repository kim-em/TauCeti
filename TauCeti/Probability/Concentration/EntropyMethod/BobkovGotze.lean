/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.EntropyMethod.T1
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Concentration.EntropyMethod.Transportation
import TauCeti.Probability.Moments.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bobkov–Götze theorem

A probability measure $`\mu` on a metric space satisfies the transportation inequality $`T_1(C)`
({name}`TauCeti.SatisfiesT1`) when $`W_1(\nu, \mu) \le \sqrt{2 C D(\nu \| \mu)}` for every
probability measure $`\nu` of finite relative entropy with respect to $`\mu`. The Bobkov–Götze
theorem identifies this with a concentration property: on a second-countable pseudometric space
whose measurable structure is standard Borel and contains the open sets, a probability measure
$`\mu` with finite first moment satisfies $`T_1(C)` exactly when every $`1`-Lipschitz function is
sub-Gaussian about its mean with variance proxy $`C`.

By the weak half of Kantorovich–Rubinstein duality, $`T_1(C)` gives
$`E_\nu f - E_\mu f \le \sqrt{2 C D(\nu \| \mu)}` for every $`1`-Lipschitz $`f` integrable under
both $`\mu` and $`\nu` and every probability measure $`\nu` of finite relative entropy with respect
to $`\mu`; by the transportation lemma {name}`TauCeti.hasSubgammaMGF_zero_iff_forall_klDiv` this is
the one-sided sub-Gaussian bound for $`f`, and applied to $`f` and to $`-f` it gives the two-sided
bound. This direction holds on every extended pseudometric space with any measurable structure, with
no compatibility between the two required. For the converse, the sub-Gaussian bound for the distance
to a point makes it exponentially integrable under $`\mu`, so every $`\nu` of finite relative
entropy has a finite first moment; the duality theorem {name}`TauCeti.wassersteinEDist_one_eq_iSup`,
which needs finite first moments of both measures, then turns the mean bounds into $`T_1(C)`.

## Main results

* {forward}`TauCeti.satisfiesT1_iff`: the Bobkov–Götze theorem.
* {forward}`TauCeti.SatisfiesT1.integral_sub_le_sqrt_klDiv`: under $`T_1(C)`, the mean bound for a
  $`1`-Lipschitz function integrable under both measures.
* {forward}`TauCeti.SatisfiesT1.hasSubgaussianMGF`: under $`T_1(C)`, integrable $`1`-Lipschitz
  functions are sub-Gaussian about their mean, on any extended pseudometric space.

## References

* S. G. Bobkov and F. Götze, *Exponential integrability and transportation cost related to
  logarithmic Sobolev inequalities*, J. Funct. Anal. 163 (1999), 1–28.
* R. van Handel, _Probability in High Dimension_, lecture notes, Princeton University (2016),
  Theorem 4.8.
* M. Ledoux, _The Concentration of Measure Phenomenon_, American Mathematical Society (2001),
  Proposition 6.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {X : Type*}

section
variable [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0}

/-- Under $`T_1(C)`, a change of measure of finite relative entropy increases the mean of a
$`1`-Lipschitz function integrable under both measures by at most $`\sqrt{2 C D(\nu \| \mu)}`. This
is the weak half of Kantorovich–Rubinstein duality, and needs no measurability of the distance. -/
theorem SatisfiesT1.integral_sub_le_sqrt_klDiv (h : SatisfiesT1 μ C) {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfμ : Integrable f μ) {ν : Measure X} [IsProbabilityMeasure ν]
    (hfν : Integrable f ν) (hν : klDiv ν μ ≠ ∞) :
    ∫ x, f x ∂ν - ∫ x, f x ∂μ ≤ √(2 * (C : ℝ) * (klDiv ν μ).toReal) := by
  have h1 := (ofReal_integral_sub_integral_le_wassersteinEDist_one hf hfν hfμ).trans
    (satisfiesT1_iff_le_sqrt.1 h ν inferInstance hν)
  exact (ENNReal.ofReal_le_ofReal_iff (sqrt_nonneg _)).1 h1

/-- Under $`T_1(C)`, a {lean}`μ`-integrable $`1`-Lipschitz function is sub-Gaussian on the right
about its mean, with variance proxy {lean}`C`. -/
theorem SatisfiesT1.hasSubgammaMGF [IsProbabilityMeasure μ] (h : SatisfiesT1 μ C) {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfμ : Integrable f μ) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂μ) C 0 μ :=
  (hasSubgammaMGF_zero_iff_forall_klDiv hfμ).2 fun _ _ hν hfν ↦
    h.integral_sub_le_sqrt_klDiv hf hfμ hfν hν

/-- Under $`T_1(C)`, a {lean}`μ`-integrable $`1`-Lipschitz function is sub-Gaussian about its mean
with variance proxy {lean}`C`. This direction of the Bobkov–Götze theorem does not use strong
duality: it works on any extended pseudometric space equipped with any measurable structure, with no
compatibility between the two required. -/
theorem SatisfiesT1.hasSubgaussianMGF [IsProbabilityMeasure μ] (h : SatisfiesT1 μ C) {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfμ : Integrable f μ) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) C μ := by
  refine hasSubgaussianMGF_iff_hasSubgammaMGF.2 ⟨h.hasSubgammaMGF hf hfμ,
    (h.hasSubgammaMGF (f := fun x ↦ -f x) hf.neg hfμ.neg).congr (ae_of_all _ fun x ↦ ?_)⟩
  simp only [integral_neg, Pi.neg_apply]
  ring

end

/-- *The Bobkov–Götze theorem.* On a second-countable pseudometric space whose measurable
structure is standard Borel and contains the open sets, a probability measure {lean}`μ` with finite
first moment satisfies the transportation inequality $`T_1(C)` exactly when every $`1`-Lipschitz
function is sub-Gaussian about its mean with variance proxy {lean}`C`. -/
theorem satisfiesT1_iff [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 1 μ) (C : ℝ≥0) :
    SatisfiesT1 μ C ↔
      ∀ f : X → ℝ, LipschitzWith 1 f → HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) C μ := by
  refine ⟨fun h f hf ↦ h.hasSubgaussianMGF hf (hμ.integrable_of_lipschitzWith hf),
    fun h ↦ satisfiesT1_iff_le_sqrt.2 fun ν _ hν ↦ ?_⟩
  obtain ⟨x₀, -⟩ := hasFiniteMoment_def.1 hμ
  have hd : LipschitzWith 1 fun x ↦ dist x x₀ := LipschitzWith.dist_left x₀
  have hνm : HasFiniteMoment 1 ν := by
    have he : Integrable (fun x ↦ exp (dist x x₀)) μ :=
      (integrable_exp_mul_sub_const_iff (t := 1) (c := ∫ y, dist y x₀ ∂μ)).1
        ((h _ hd).integrable_exp_mul 1) |>.congr (ae_of_all _ fun x ↦ by simp only [one_mul])
    exact hasFiniteMoment_def.2 ⟨x₀, memLp_dist_iff_memLp_edist.1 (memLp_one_iff_integrable.2
      (integrable_of_integrable_exp_of_klDiv_ne_top (ae_of_all _ fun x ↦ dist_nonneg) he hν))⟩
  rw [wassersteinEDist_one_eq_iSup hνm hμ]
  exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal <|
    (h f hf).hasSubgammaMGF.integral_sub_le_sqrt_klDiv (hνm.integrable_of_lipschitzWith hf) hν

end TauCeti
