/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.RadonNikodym

import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import scripts.DocRoles

set_option doc.verso true

/-!
# The conditional chain rule for relative entropy

Mathlib's chain rule {name}`InformationTheory.klDiv_compProd_eq_add` writes the relative entropy of
two composition-products as
$`\operatorname{klDiv}(\mu \otimes_m \kappa, \nu \otimes_m \eta) = \operatorname{klDiv}(\mu, \nu) + \operatorname{klDiv}(\mu \otimes_m \kappa, \mu \otimes_m \eta)`,
leaving the conditional term as the relative entropy of two measures on the product. This file
identifies that term with the average of the relative entropies of the kernels,
$`\operatorname{klDiv}(\mu \otimes_m \kappa, \mu \otimes_m \eta) = \int^{-} \operatorname{klDiv}(\kappa(a), \eta(a)) \, \partial\mu(a)`,
which gives the conditional chain rule
$`\operatorname{klDiv}(\mu \otimes_m \kappa, \nu \otimes_m \eta) = \operatorname{klDiv}(\mu, \nu) + \int^{-} \operatorname{klDiv}(\kappa(a), \eta(a)) \, \partial\mu(a)`.

The obstruction is measurability of $`a \mapsto \operatorname{klDiv}(\kappa(a), \eta(a))`. When the
target $`\beta` is countably generated (or the source $`\alpha` is countable), Mathlib's kernel
Radon–Nikodym derivative {name}`ProbabilityTheory.Kernel.rnDeriv` of $`\kappa` with respect to
$`\eta` is jointly measurable and is a version of each $`\partial(\kappa a)/\partial(\eta a)`,
and the set of $`a` with $`\kappa a \ll \eta a` is measurable. Writing
{name}`InformationTheory.klDiv` as the integral of
{name}`InformationTheory.klFun` of that derivative gives the measurability. The identification of
the conditional term holds for finite kernels, since the mass corrections built into
{name}`InformationTheory.klDiv` are carried along by {name}`InformationTheory.klFun`; the chain rule
itself inherits the Markov-kernel hypothesis of Mathlib's
{name}`InformationTheory.klDiv_compProd_eq_add`.

Disintegrating a finite measure on $`\alpha \times \Omega` with standard Borel $`\Omega` along its
first marginal gives the form used for laws of pairs: the relative entropy of $`\rho` against
$`\sigma` is that of their first marginals plus the averaged relative entropy of their conditional
laws, and, when the first term is finite, it equals that term exactly when the conditional laws
agree almost everywhere. In entropic optimal transport this is the step that reduces an entropy
minimization over laws of paths, or of triples, to one over their endpoint couplings.

Relative entropy also tensorizes: for finite measures with
$`\mu_2(\operatorname{univ}) = \nu_2(\operatorname{univ})`,
$`\operatorname{klDiv}(\operatorname{prod}(\mu_1, \mu_2), \operatorname{prod}(\nu_1, \nu_2)) = \mu_2(\operatorname{univ}) \cdot \operatorname{klDiv}(\mu_1, \nu_1) + \mu_1(\operatorname{univ}) \cdot \operatorname{klDiv}(\mu_2, \nu_2)`.
For probability second factors the first coefficient is one. These identities need no hypothesis on
the measurable spaces.

## Main statements

* {forward}`ProbabilityTheory.Kernel.measurable_klDiv`:
  $`a \mapsto \operatorname{klDiv}(\kappa(a), \eta(a))` is measurable for finite kernels into a
  countably generated space.
* {forward}`TauCeti.klDiv_compProd_right`:
  $`\operatorname{klDiv}(\mu \otimes_m \kappa, \mu \otimes_m \eta) = \int^{-} \operatorname{klDiv}(\kappa(a), \eta(a)) \, \partial\mu(a)`.
* {forward}`TauCeti.klDiv_compProd_comap`: when both kernels read their input through the same map
  $`f`,
  $`\operatorname{klDiv}(\rho \otimes_m \operatorname{comap}(\kappa, f), \rho \otimes_m \operatorname{comap}(\eta, f)) = \operatorname{klDiv}(\operatorname{map}(f, \rho) \otimes_m \kappa, \operatorname{map}(f, \rho) \otimes_m \eta)`.
* {forward}`TauCeti.klDiv_compProd_eq_add_lintegral`: the conditional chain rule
  $`\operatorname{klDiv}(\mu \otimes_m \kappa, \nu \otimes_m \eta) = \operatorname{klDiv}(\mu, \nu) + \int^{-} \operatorname{klDiv}(\kappa(a), \eta(a)) \, \partial\mu(a)`.
* {forward}`TauCeti.klDiv_compProd_eq_klDiv_iff`: when $`\operatorname{klDiv}(\mu, \nu)` is finite,
  the chain rule loses nothing exactly when $`\kappa a = \eta a` for $`\mu`-almost every $`a`.
* {forward}`TauCeti.klDiv_comp_le_lintegral`: the relative entropy of a mixture
  $`\kappa \circ_m \mu` against a fixed finite measure is at most the average of the relative
  entropies of its components, by data processing along the second projection.
* {forward}`TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel` and
  {forward}`TauCeti.klDiv_eq_klDiv_fst_iff`: the same two statements for finite measures on
  $`\alpha \times \Omega`, through their conditional kernels.
* {forward}`TauCeti.klDiv_compProd_prodMkLeft_eq_add`: if $`\operatorname{rev}` is the conditional
  law of $`g` given $`b` under $`\rho \otimes_m \operatorname{post}`, where $`\rho` is the law of
  $`(a, b)`, then for every Markov kernel $`\kappa`,
  $`\operatorname{klDiv}(\rho \otimes_m \operatorname{post}, \rho \otimes_m \operatorname{prodMkLeft}(\kappa))`
  is
  $`\operatorname{klDiv}(\operatorname{snd}(\rho) \otimes_m \operatorname{rev}, \operatorname{snd}(\rho) \otimes_m \kappa)`
  plus the same divergence with $`\kappa = \operatorname{rev}`, which does not depend on $`\kappa`.
* {forward}`TauCeti.klDiv_prod_prod_eq_add` and {forward}`TauCeti.klDiv_prod_prod`: tensorization of
  relative entropy over products.

## Implementation notes

The computation of $`\operatorname{klDiv}(\mu \otimes_m \kappa, \mu \otimes_m \eta)` follows
Mathlib's proof of {name}`InformationTheory.klDiv_compProd_left`, with
{name}`ProbabilityTheory.rnDeriv_measure_compProd_right` in place of its left-hand analogue.

## References

* T. M. Cover and J. A. Thomas, _Elements of Information Theory_, 2nd ed., Wiley, 2006,
  Theorem 2.5.3, for the chain rule for relative entropy.
* C. Léonard, *A survey of the Schrödinger problem and some of its connections with optimal
  transport*, Discrete Contin. Dyn. Syst. 34 (2014), for the disintegration of relative entropy
  along the endpoint marginal, which reduces the dynamic Schrödinger problem to the static one.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {κ η : Kernel α β}
  [MeasurableSpace.CountableOrCountablyGenerated α β] [IsFiniteKernel κ] [IsFiniteKernel η]

/-- Where {lean}`κ a ≪ η a`, the relative entropy of {lean}`κ a` against {lean}`η a` is the integral
of {name}`klFun` of the jointly measurable kernel Radon–Nikodym derivative {lean}`κ.rnDeriv η`. -/
theorem klDiv_eq_lintegral_klFun_of_ac {a : α} (h : κ a ≪ η a) :
    klDiv (κ a) (η a) = ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a := by
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h]
  refine lintegral_congr_ae ?_
  filter_upwards [rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
  rw [hb]

variable (κ η) in
/-- The relative entropy $`a \mapsto \operatorname{klDiv}(\kappa(a), \eta(a))` of two finite kernels
is measurable when the target is countably generated or the source is countable. -/
@[fun_prop]
theorem measurable_klDiv : Measurable fun a ↦ klDiv (κ a) (η a) := by
  classical
  have h : (fun a ↦ klDiv (κ a) (η a)) = fun a ↦
      if κ a ≪ η a then ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a else ∞ := by
    ext a
    split_ifs with ha
    · exact klDiv_eq_lintegral_klFun_of_ac ha
    · exact klDiv_of_not_ac ha
  rw [h]
  refine Measurable.ite (measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  exact Measurable.lintegral_kernel_prod_right
    (measurable_klFun.comp (measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal

end ProbabilityTheory.Kernel

namespace TauCeti

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ ν : Measure α}
  {κ η : Kernel α β}

section CompProd

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- The relative entropy of two composition-products with the same first marginal is the
average of the relative entropies of the two kernels. -/
theorem klDiv_compProd_right [IsFiniteMeasure μ] [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases h : ∀ᵐ a ∂μ, κ a ≪ η a
  · rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.2 h)]
    calc ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
      _ = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
        rw [hp]
      _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a ∂μ :=
        Measure.lintegral_compProd
          (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
      _ = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h] with a ha
        rw [Kernel.klDiv_eq_lintegral_klFun_of_ac ha]
  · -- Both sides are infinite: the kernels fail to be absolutely continuous on a set of
    -- positive `μ`-measure, where the integrand is `∞`.
    rw [klDiv_of_not_ac (mt Measure.absolutelyContinuous_compProd_right_iff.1 h), eq_comm]
    exact lintegral_eq_top_of_measure_eq_top_ne_zero (Kernel.measurable_klDiv κ η).aemeasurable
      fun h0 ↦ h (ae_iff.2 (measure_mono_null (fun a ha ↦ klDiv_of_not_ac ha) h0))

/-- The relative entropy of two composition-products whose kernels read their input through the
same measurable map {lean}`f` is computed on the image of the base measure under {lean}`f`. -/
theorem klDiv_compProd_comap {γ : Type*} {mγ : MeasurableSpace γ}
    [MeasurableSpace.CountableOrCountablyGenerated γ β] {ρ : Measure γ} [IsFiniteMeasure ρ]
    [IsFiniteKernel κ] [IsFiniteKernel η] {f : γ → α} (hf : Measurable f) :
    klDiv (ρ ⊗ₘ κ.comap f hf) (ρ ⊗ₘ η.comap f hf) = klDiv (ρ.map f ⊗ₘ κ) (ρ.map f ⊗ₘ η) := by
  rw [klDiv_compProd_right, klDiv_compProd_right,
    lintegral_map (Kernel.measurable_klDiv κ η) hf]
  simp only [Kernel.comap_apply]

/-- *Chain rule* for relative entropy, with the conditional term written as the average of the
relative entropies of the two kernels:
{lean}`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ`. -/
theorem klDiv_compProd_eq_add_lintegral [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ]
    [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_right]

/-- When {lean}`klDiv μ ν` is finite, the relative entropy of {lean}`μ ⊗ₘ κ` against {lean}`ν ⊗ₘ η`
reduces to {lean}`klDiv μ ν` exactly when the kernels agree {lean}`μ`-almost everywhere. -/
theorem klDiv_compProd_eq_klDiv_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ]
    [IsMarkovKernel η] (h : klDiv μ ν ≠ ∞) :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν ↔ ∀ᵐ a ∂μ, κ a = η a := by
  rw [klDiv_compProd_eq_add_lintegral]
  nth_rw 2 [← add_zero (klDiv μ ν)]
  rw [ENNReal.add_right_inj h, lintegral_eq_zero_iff (Kernel.measurable_klDiv κ η)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, klDiv_eq_zero_iff]

/-- *Convexity of relative entropy along a mixture.* The relative entropy of the mixture
{lean}`κ ∘ₘ μ` against a fixed finite measure {lean}`ν` is at most the average of the relative
entropies of its components $`\kappa a`. -/
theorem klDiv_comp_le_lintegral [IsProbabilityMeasure μ] [IsFiniteKernel κ] (ν : Measure β)
    [IsFiniteMeasure ν] : klDiv (κ ∘ₘ μ) ν ≤ ∫⁻ a, klDiv (κ a) ν ∂μ := by
  have hν : (μ ⊗ₘ Kernel.const α ν).snd = ν := by simp
  have h := klDiv_map_le (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const α ν) measurable_snd
  rwa [← Measure.snd, ← Measure.snd, hν, Measure.snd_compProd, klDiv_compProd_right] at h

end CompProd

section CondKernel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [Nonempty Ω]
  {ρ σ : Measure (α × Ω)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]

/-- *Disintegration of relative entropy*: for finite measures on $`\alpha \times \Omega` with
{lean}`Ω` standard Borel, the relative entropy is that of the first marginals plus the averaged
relative entropy of the conditional laws. -/
theorem klDiv_eq_klDiv_fst_add_lintegral_condKernel :
    klDiv ρ σ = klDiv ρ.fst σ.fst + ∫⁻ a, klDiv (ρ.condKernel a) (σ.condKernel a) ∂ρ.fst := by
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel, ← σ.disintegrate σ.condKernel]
  exact klDiv_compProd_eq_add_lintegral

/-- When the first marginals have finite relative entropy, the relative entropy of finite measures
on $`\alpha \times \Omega` equals that of their first marginals exactly when their conditional laws
agree almost everywhere. -/
theorem klDiv_eq_klDiv_fst_iff (h : klDiv ρ.fst σ.fst ≠ ∞) :
    klDiv ρ σ = klDiv ρ.fst σ.fst ↔ ∀ᵐ a ∂ρ.fst, ρ.condKernel a = σ.condKernel a := by
  have key := klDiv_compProd_eq_klDiv_iff (κ := ρ.condKernel) (η := σ.condKernel) h
  rwa [ρ.disintegrate ρ.condKernel, σ.disintegrate σ.condKernel] at key

variable {γ : Type*} {mγ : MeasurableSpace γ}

/-- *The posterior-conditioned chain rule.* Let {lean}`ρ` be the law of a pair $`(a, b)`, let
{lean}`post` be a kernel drawing $`g` given $`(a, b)`, and let {lean}`rev` be the conditional law of
$`g` given $`b` alone under {lean}`ρ ⊗ₘ post`. Then, for every Markov kernel {lean}`κ` from $`b` to
$`g`, the relative entropy of {lean}`ρ ⊗ₘ post` against the law in which $`g` is drawn from
$`\kappa b` exceeds the relative entropy of the reverse step,
{lean}`klDiv (ρ.snd ⊗ₘ rev) (ρ.snd ⊗ₘ κ)`, by a term that does not depend on {lean}`κ`: the
conditional mutual information of $`a` and $`g` given $`b`, which is the case {lean}`κ = rev`. -/
theorem klDiv_compProd_prodMkLeft_eq_add (ρ : Measure (Ω × α)) [IsFiniteMeasure ρ]
    (post : Kernel (Ω × α) γ) [IsFiniteKernel post] (rev κ : Kernel α γ) [IsMarkovKernel rev]
    [IsMarkovKernel κ] (hrev : (ρ ⊗ₘ post).map (fun p ↦ (p.1.2, p.2)) = ρ.snd ⊗ₘ rev) :
    klDiv (ρ ⊗ₘ post) (ρ ⊗ₘ Kernel.prodMkLeft Ω κ) =
      klDiv (ρ.snd ⊗ₘ rev) (ρ.snd ⊗ₘ κ) + klDiv (ρ ⊗ₘ post) (ρ ⊗ₘ Kernel.prodMkLeft Ω rev) := by
  -- Reorder the coordinates as `((b, g), a)` and disintegrate over `(b, g)`.
  set e := (MeasurableEquiv.prodAssoc (α := Ω) (β := α) (γ := γ)).trans MeasurableEquiv.prodComm
  have hρ : (ρ.snd ⊗ₘ (ρ.map Prod.swap).condKernel).map Prod.swap = ρ := by
    rw [← Measure.fst_map_swap, Measure.disintegrate, Measure.map_map measurable_swap
      measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  generalize hXe : (ρ ⊗ₘ post).map e = X
  have : IsFiniteMeasure X := by rw [← hXe]; infer_instance
  have hX : X.fst = ρ.snd ⊗ₘ rev := by
    -- `Prod.fst ∘ e` sends `((a, b), g)` to `(b, g)`. Mathlib has no apply lemmas for
    -- `MeasurableEquiv.prodAssoc` and `MeasurableEquiv.prodComm`, so unfold them.
    have he : Prod.fst ∘ e = fun p ↦ (p.1.2, p.2) := by
      funext p
      simp [e, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodComm]
    rw [← hXe, Measure.fst, Measure.map_map measurable_fst e.measurable, he, hrev]
  have key : ∀ (η : Kernel α γ) [IsMarkovKernel η],
      klDiv (ρ ⊗ₘ post) (ρ ⊗ₘ Kernel.prodMkLeft Ω η) =
        klDiv (ρ.snd ⊗ₘ rev) (ρ.snd ⊗ₘ η) +
          klDiv X (X.fst ⊗ₘ Kernel.prodMkRight γ (ρ.map Prod.swap).condKernel) := by
    intro η _
    -- Given `b`, `a` is drawn from a conditional kernel `c b` and `g` from `η b`, in either order.
    rw [← Measure.klDiv_map_measurableEquiv _ _ e]
    conv_lhs => enter [2, 2, 1]; rw [← hρ]
    rw [Measure.map_map_swap_compProd_prodMkLeft, hXe]
    conv_lhs => rw [← X.disintegrate X.condKernel, hX]
    rw [klDiv_compProd_eq_add, ← hX, X.disintegrate X.condKernel]
  rw [key κ, key rev, klDiv_self, zero_add]

end CondKernel

section Prod

variable {μ' ν' : Measure β}

/-- Taking the product with a common finite measure on the right scales relative entropy by the
mass of that measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.klDiv_prod_left [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ρ : Measure β) [IsFiniteMeasure ρ] : klDiv (μ.prod ρ) (ν.prod ρ) = ρ univ * klDiv μ ν := by
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp
  -- Write `ρ` as a multiple of a probability measure, for which this is Mathlib's
  -- `klDiv_compProd_left` with a constant kernel.
  obtain ⟨c, ρ₁, _, rfl⟩ : ∃ (c : ℝ≥0) (ρ₁ : Measure β), IsProbabilityMeasure ρ₁ ∧ ρ = c • ρ₁ :=
    ⟨(ρ univ).toNNReal, (ρ univ)⁻¹ • ρ, inferInstance, by
      rw [← smul_assoc, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top ρ univ),
        ENNReal.mul_inv_cancel (NeZero.ne (ρ univ)) (measure_ne_top ρ univ), one_smul]⟩
  rw [Measure.prod_smul_right, Measure.prod_smul_right, klDiv_smul_same, ← Measure.compProd_const,
    ← Measure.compProd_const, klDiv_compProd_left]
  simp

/-- Taking the product with a common finite measure on the left scales relative entropy by the
mass of that measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.klDiv_prod_right (ρ : Measure α) [IsFiniteMeasure ρ]
    [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] :
    klDiv (ρ.prod μ') (ρ.prod ν') = ρ univ * klDiv μ' ν' := by
  rw [← Measure.klDiv_prod_left (μ := μ') (ν := ν') ρ]
  -- Swapping the factors is a measurable involution, so data processing applies both ways.
  refine le_antisymm ?_ ?_
  · simpa [Measure.prod_swap] using klDiv_map_le (μ'.prod ρ) (ν'.prod ρ) measurable_swap
  · simpa [Measure.prod_swap] using klDiv_map_le (ρ.prod μ') (ρ.prod ν') measurable_swap

/-- *Tensorization* of relative entropy for finite measures whose second factors have the
same mass. The common mass scales the relative entropy of the first factors. -/
theorem klDiv_prod_prod_eq_add [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ']
    [IsFiniteMeasure ν'] (hmass : μ' univ = ν' univ) :
    klDiv (μ.prod μ') (ν.prod ν') = μ' univ * klDiv μ ν + μ univ * klDiv μ' ν' := by
  rcases eq_zero_or_neZero μ' with rfl | hμ'
  · have hν' : ν' = 0 := by simpa using hmass.symm
    simp [hν']
  have : NeZero ν' := ⟨fun h ↦ (NeZero.ne μ') (by simpa [h] using hmass)⟩
  -- Normalize both second factors by their common mass, then use the Markov chain rule.
  let μ₀ := (μ' univ)⁻¹ • μ'
  let ν₀ := (ν' univ)⁻¹ • ν'
  have hμ : μ' = (μ' univ).toNNReal • μ₀ := by
    simp [μ₀, ← smul_assoc, ENNReal.smul_def, ENNReal.coe_toNNReal,
      ENNReal.mul_inv_cancel (NeZero.ne (μ' univ)) (measure_ne_top μ' univ)]
  have hν : ν' = (μ' univ).toNNReal • ν₀ := by
    rw [hmass]
    simp [ν₀, ← smul_assoc, ENNReal.smul_def, ENNReal.coe_toNNReal,
      ENNReal.mul_inv_cancel (NeZero.ne (ν' univ)) (measure_ne_top ν' univ)]
  have hchain : klDiv (μ.prod μ₀) (ν.prod ν₀) =
      klDiv μ ν + μ univ * klDiv μ₀ ν₀ := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add,
      Measure.compProd_const, Measure.compProd_const, Measure.klDiv_prod_right]
  rw [hμ, hν, Measure.prod_smul_right, Measure.prod_smul_right (μ := ν),
    klDiv_smul_same, hchain, klDiv_smul_same]
  simp [mul_add, mul_left_comm]

/-- *Tensorization* with probability first law and probability second factors; the first
reference measure may be any finite measure:
{lean}`klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν'`. -/
theorem klDiv_prod_prod [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν'] : klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' := by
  rw [klDiv_prod_prod_eq_add (by simp), measure_univ, measure_univ, one_mul, one_mul]

end Prod

end TauCeti
