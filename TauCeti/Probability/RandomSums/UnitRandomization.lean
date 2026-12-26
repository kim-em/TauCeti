/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import scripts.DocRoles

set_option doc.verso true

/-!
# Random norms after multiplication by independent units

Let $`g` be a field-symmetric coefficient law, that is, a law on $`\mathbb{k}` invariant under
multiplication by every scalar of norm one, and let $`u` be a law of scalars of norm one.
Multiplying independent $`g`-distributed coefficients $`z_i` by independent $`u`-distributed
coefficients $`w_i` does not change their joint law
({name}`ProbabilityTheory.iIndepFun.randomize_joint`). Conditioning on the $`z_i` then expresses the
random norm with law $`g` as an iterated norm: $`\operatorname{lawNorm}(g, p, y)` is the $`L^p(g)`
norm of $`z \mapsto \operatorname{lawNorm}(u, p, (i \mapsto z_i \cdot y_i))`
({forward}`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_smul`). This holds at every exponent,
including $`p = \infty`, and for every finite family of vectors in a normed space.

Typical choices are a standard real or complex Gaussian law for $`g` and the law of a uniform
sign or a uniform phase for $`u`. The identity lets estimates for unit coefficients, applied for
each fixed value of the $`z_i`, be integrated into estimates for Gaussian coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces II_,
  Springer, 2017, §6.1, pp. 2–8, and §8.1.a, pp. 165–167.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- Conditioning on field-symmetric coefficients: the random norm with a field-symmetric law
{lean}`g` is the $`L^p(g)` norm of the random norms, with an almost surely unimodular law {lean}`u`,
of the tuples rescaled by the {lean}`g`-coefficients. -/
theorem lawNorm_eq_eLpNorm_lawNorm_smul (hg : TauCeti.SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (y : ι → E) :
    lawNorm g p y = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm u p (fun i ↦ z i • y i)) p
      (Measure.pi fun _ : ι ↦ g) := by
  set P := (Measure.pi fun _ : ι ↦ g).prod (Measure.pi fun _ : ι ↦ u)
  have hfst (i : ι) : MeasurePreserving (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.1 i) P g :=
    (measurePreserving_eval _ i).comp measurePreserving_fst
  have hsnd (i : ι) : MeasurePreserving (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.2 i) P u :=
    (measurePreserving_eval _ i).comp measurePreserving_snd
  -- The `g`-coordinates on the product space are independent and field-symmetric.
  have hind : iIndepFun (fun i (ω : (ι → 𝕜) × (ι → 𝕜)) ↦ ω.1 i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hfst i).measurable.aemeasurable]
    simp only [(hfst _).map_eq]
    exact measurePreserving_fst.map_eq
  have hsym (i : ι) : TauCeti.SymmetricLaw 𝕜 (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.1 i) P :=
    hg.of_identDistrib ((hfst i).hasLaw.identDistrib (MeasurePreserving.id g).hasLaw)
  -- The unit coordinates are independent of the `g`-coordinates.
  have hindU : IndepFun (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.2) (fun ω ↦ ω.1) P :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm
  have hrand := hind.randomize_joint (U := fun i ω ↦ ω.2 i) hsym hindU
    (fun i ↦ (hsnd i).measurable.aemeasurable) fun i ↦ (hsnd i).quasiMeasurePreserving.ae hu
  -- Compare the norms of the two random sums through their common law.
  have hΦ : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • y i := by fun_prop
  have hlaw := (hrand.comp hΦ.norm.measurable).eLpNorm_eq p
  simp only [Function.comp_def] at hlaw
  rw [eLpNorm_norm _ (by fun_prop), eLpNorm_norm _ (by fun_prop)] at hlaw
  rw [lawNorm_def, ← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable
    (measurePreserving_fst (μ := Measure.pi fun _ : ι ↦ g) (ν := Measure.pi fun _ : ι ↦ u)),
    Function.comp_def, ← hlaw,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (by fun_prop)]
  simp only [lawNorm_def, smul_eq_mul, mul_smul]

end MeasureTheory.Measure
