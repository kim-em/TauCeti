/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
import scripts.DocRoles

set_option doc.verso true

/-!
# Minkowski's first theorem over the adeles

Let $`K` be a number field with $`r_1` real and $`r_2` complex places and discriminant $`d_K`, let
$`\iota` be a finite type and $`y \in \operatorname{GL}_{\iota}(\mathbb{A}_K)`. Let
$`U \subseteq \mathbb{A}_K` be the _box of radius $`1`_
({name}`TauCeti.GlobalNumberFields.adeleBox`): the adeles whose components at the infinite places
have absolute value less than $`1` and whose finite part lies in the integral finite adeles
{forward_lean}`Ô`. Minkowski's first theorem, in the counting form, bounds the idele norm of
$`\det y` by the number of rational vectors $`\xi \in K^{\iota}` with $`y^{-1} \xi \in U^{\iota}`:
$`|\det y|_{\mathbb{A}} \le (2^{r_1 + r_2} \sqrt{|d_K|})^{\#\iota} \cdot \#\{\xi \in K^{\iota} \mid y^{-1} \xi \in U^{\iota}\}`.
In particular a nonzero such $`\xi` exists as soon as
$`|\det y|_{\mathbb{A}} > (2^{r_1 + r_2} \sqrt{|d_K|})^{\#\iota}`. For a totally complex field with
$`f = r_2` places the constant is $`(2^{f} \sqrt{|d_K|})^{\#\iota} = (2\, rd_K)^{f \#\iota}`, with
$`rd_K = |d_K|^{1 / [K : \mathbb{Q}]}` the root discriminant.

The proof is Blichfeldt's argument. For a Haar measure $`\mu` on $`\mathbb{A}_K^{\iota}` and a
measurable set $`S`, some translate $`S - v` contains at least
$`|\det y|\, \mu(S) / \operatorname{covol}(K^{\iota})` points of $`y^{-1} K^{\iota}`
({forward}`Matrix.GeneralLinearGroup.exists_ideleNorm_det_mul_measure_le_mul_encard`), by
Blichfeldt's principle with multiplicity for the fundamental domain $`(F \times \hat{O})^{\iota}` of
$`K^{\iota}` ({name}`MeasureTheory.IsAddFundamentalDomain.exists_measure_le_mul_encard`) and the
scaling of Haar measure by $`y` ({name}`MeasureTheory.Measure.addHaar_smul_adeleRing`). For $`S` the
power of the box of radius $`1 / 2`, two such points differ by a point of $`y^{-1} K^{\iota}` in the
box of radius $`1`. The box of radius $`1 / 2` has volume at least
$`2^{-(r_1 + r_2)} / \sqrt{|d_K|}` times the covolume of $`K`
({forward}`TauCeti.GlobalNumberFields.measure_adeleFundamentalDomain_le`), computed from Mathlib's
volume of {name}`NumberField.mixedEmbedding.convexBodyLT`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.measure_adeleBox`: the measure of the box of radius $`r`.
* {forward}`Matrix.GeneralLinearGroup.exists_ideleNorm_det_mul_measure_le_mul_encard`: Blichfeldt's
  principle for the rational vectors in the adeles.
* {forward}`Matrix.GeneralLinearGroup.ideleNorm_det_le_mul_encard`: Minkowski's first theorem as a
  count.
* {forward}`Matrix.GeneralLinearGroup.exists_ne_zero_inv_mulVec_mem`: Minkowski's first theorem.

## References

* E. Bombieri and J. Vaaler, _On Siegel's lemma_, Invent. Math. 73 (1983), 11–32.
* H. F. Blichfeldt, _A new principle in the geometry of numbers, with some applications_,
  Trans. Amer. Math. Soc. 15 (1914), 227–235.
* The counting form and its proof by Blichfeldt's argument for the box of radius $`1 / 2` follow the
  source's statement of Minkowski's first theorem, its lemma integrating the count of rational
  points and its lemma giving a nonzero rational vector in
  [src/Lib/Adelic/Reduction/MinkowskiTheorems.lean][MinkowskiTheorems] of \[ShortProof\], the folder
  grh of https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
  PBC), stated there for CM fields with a constant involving $`\pi`. Here the unfolding goes through
  a fundamental domain rather than a quotient measure, and the statement holds for every number
  field.

[MinkowskiTheorems]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/MinkowskiTheorems.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open IsDedekindDomain NumberField MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise

namespace NumberField.InfiniteAdeleRing

variable {K : Type*} [Field K]

/-- An infinite adele lies in the box $`\operatorname{convexBodyLT}(K, f)` of the mixed space
exactly when its component at every infinite place $`w` has absolute value less than $`f(w)`. -/
@[simp↓]
theorem ringEquiv_mixedSpace_mem_convexBodyLT_iff (f : InfinitePlace K → ℝ≥0) (x : K∞) :
    ringEquiv_mixedSpace K x ∈ mixedEmbedding.convexBodyLT K f ↔ ∀ w, ‖x w‖ < f w := by
  simp only [ringEquiv_mixedSpace_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    mem_ball_zero_iff, forall_const, Subtype.forall,
    Real.norm_eq_abs, InfinitePlace.Completion.abs_extensionEmbeddingOfIsReal,
    InfinitePlace.Completion.norm_extensionEmbedding]
  refine ⟨fun ⟨hr, hc⟩ w ↦ ?_, fun h ↦ ⟨fun w _ ↦ h w, fun w _ ↦ h w⟩⟩
  by_cases hw : w.IsReal
  · exact hr w hw
  · exact hc w (InfinitePlace.not_isReal_iff_isComplex.mp hw)

open scoped Classical in
/-- Every component of an infinite adele has absolute value at most the norm of the adele in the
mixed space, the largest absolute value of its components. -/
theorem norm_apply_le_norm_ringEquiv_mixedSpace [NumberField K] (x : K∞) (w : InfinitePlace K) :
    ‖x w‖ ≤ ‖ringEquiv_mixedSpace K x‖ := by
  by_cases hw : w.IsReal
  · calc ‖x w‖ = ‖(ringEquiv_mixedSpace K x).1 ⟨w, hw⟩‖ := by
          simp [InfinitePlace.Completion.abs_extensionEmbeddingOfIsReal]
      _ ≤ ‖ringEquiv_mixedSpace K x‖ := (norm_le_pi_norm _ _).trans (norm_fst_le _)
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    calc ‖x w‖ = ‖(ringEquiv_mixedSpace K x).2 ⟨w, hw'⟩‖ := by
          simp [InfinitePlace.Completion.norm_extensionEmbedding]
      _ ≤ ‖ringEquiv_mixedSpace K x‖ := (norm_le_pi_norm _ _).trans (norm_snd_le _)

end NumberField.InfiniteAdeleRing

namespace TauCeti.GlobalNumberFields

open InfiniteAdeleRing

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- *The measure of the box of radius {lean}`r`.* For Lebesgue measure on the mixed space,
transported to the infinite adeles, and any s-finite measure {lean}`μ` on the finite adeles, the
adeles whose components at the infinite places have absolute value less than {lean}`r` and whose
finite part is integral form a set of measure
$`2^{r_1} \pi^{r_2} r^{[K : \mathbb{Q}]} \mu(\hat{O})`. -/
theorem measure_adeleBox (μ : Measure 𝔸ᶠ[K]) [SFinite μ] (r : ℝ≥0) :
    ((volume.map (ringEquiv_mixedSpace K).symm).prod μ) (adeleBox K r) =
      mixedEmbedding.convexBodyLTFactor K * r ^ Module.finrank ℚ K *
        μ (FiniteAdeleRing.integralAdeles (𝓞 K) K) := by
  have hbox : adeleBox K r =
      (ringEquiv_mixedSpace K ⁻¹' mixedEmbedding.convexBodyLT K fun _ ↦ r) ×ˢ
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
    ext a
    rw [mem_adeleBox]
    exact (and_congr_left' (ringEquiv_mixedSpace_mem_convexBodyLT_iff _ a.1)).symm
  have hC : MeasurableSet (mixedEmbedding.convexBodyLT K fun _ ↦ r) :=
    ((isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).prod
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball)).measurableSet
  rw [hbox, Measure.prod_prod, Measure.map_apply (continuous_ringEquiv_mixedSpace_symm K).measurable
    (hC.preimage (continuous_ringEquiv_mixedSpace K).measurable), Set.preimage_preimage]
  simp only [RingEquiv.apply_symm_apply, Set.preimage_id', mixedEmbedding.convexBodyLT_volume,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ENNReal.coe_pow]

open scoped Classical in
/-- *The covolume of {lean}`K` against the box of radius $`1 / 2`.* For Lebesgue measure on the
mixed space, transported to the infinite adeles, and any s-finite measure on the finite adeles, the
fundamental domain {forward_lean}`F × Ô` of {lean}`K` has measure at most
$`2^{r_1 + r_2} \sqrt{|}d_K|` times that of the box of radius $`1 / 2`. -/
theorem measure_adeleFundamentalDomain_le (μ : Measure 𝔸ᶠ[K]) [SFinite μ] :
    ((volume.map (ringEquiv_mixedSpace K).symm).prod μ) (adeleFundamentalDomain K) ≤
      2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ *
        ((volume.map (ringEquiv_mixedSpace K).symm).prod μ) (adeleBox K 2⁻¹) := by
  -- `[K : ℚ] = (r₁ + r₂) + r₂`, so `2 ^ (r₁ + r₂) 2⁻¹ ^ [K : ℚ] = 2⁻¹ ^ r₂`
  have key : (2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) * 2⁻¹ ^ Module.finrank ℚ K =
      2⁻¹ ^ InfinitePlace.nrComplexPlaces K := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, two_mul, ← add_assoc,
      ← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  rw [measure_adeleFundamentalDomain, measure_adeleBox, ENNReal.coe_inv_two, ← key]
  -- and `convexBodyLTFactor K ≥ 1`
  calc _ = 2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ *
        (2⁻¹ ^ Module.finrank ℚ K * μ (FiniteAdeleRing.integralAdeles (𝓞 K) K)) := by ring
    _ ≤ 2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ *
        (2⁻¹ ^ Module.finrank ℚ K * (mixedEmbedding.convexBodyLTFactor K *
          μ (FiniteAdeleRing.integralAdeles (𝓞 K) K))) := by
      gcongr
      exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.mpr
        (mixedEmbedding.one_le_convexBodyLTFactor K))
    _ = _ := by ring

end TauCeti.GlobalNumberFields

namespace Matrix.GeneralLinearGroup

open TauCeti.GlobalNumberFields InfiniteAdeleRing

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Blichfeldt's principle for the rational vectors in the adeles.* For a Haar measure {lean}`μ` on
$`\mathbb{A}_K^{\iota}`, $`y \in \operatorname{GL}_{\iota}(\mathbb{A}_K)` and a measurable set
{lean}`S` of finite measure, some translate by $`v \in \mathbb{A}_K^{\iota}` satisfies
$`|\det y|\, \mu(S) \le \mu((F \times \hat{O})^{\iota}) \cdot \#\{\xi \in K^{\iota} \mid y^{-1} (\xi + v) \in S\}`,
where $`(F \times \hat{O})^{\iota}` is the fundamental domain of $`K^{\iota}` of
{name}`TauCeti.GlobalNumberFields.adeleFundamentalDomain`. -/
theorem exists_ideleNorm_det_mul_measure_le_mul_encard (μ : Measure (ι → 𝔸[K]))
    [μ.IsAddHaarMeasure] (y : GL ι 𝔸[K]) {S : Set (ι → 𝔸[K])} (hS : MeasurableSet S)
    (hS' : μ S ≠ ∞) :
    ∃ v : ι → 𝔸[K], ((ideleNorm (det y) : ℝ≥0) : ℝ≥0∞) * μ S ≤
      μ (Set.univ.pi fun _ ↦ adeleFundamentalDomain K) *
        {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v) ∈
          S}.encard := by
  -- the translate `y S`, of measure `|det y| μ(S)`
  set t : Set (ι → 𝔸[K]) := (fun v ↦ ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ v) ⁻¹' S
  have hμt : μ t = ideleNorm (det y) * μ S := by
    have : t = y • S := by
      rw [← Set.preimage_smul_inv]
      simp only [Units.smul_def, Matrix.smul_eq_mulVec, t]
    rw [this, Measure.addHaar_smul_adeleRing]
  have ht : MeasurableSet t :=
    hS.preimage (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  -- the lattice `K^ι` and its fundamental domain `(F × Ô)^ι`
  set Γ := AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K
  have hΓ (g : Γ) : ∃ ξ : ι → K, algebraMap K 𝔸[K] ∘ ξ = g := by
    choose ξ hξ using fun i ↦ RingHom.mem_range.mp (g.property i (Set.mem_univ i))
    exact ⟨ξ, funext hξ⟩
  choose c hc using hΓ
  have hc_inj : Function.Injective c := fun g g' h ↦ Subtype.ext (by rw [← hc g, ← hc g', h])
  have : Countable Γ := hc_inj.countable
  have hF := isAddFundamentalDomain_pi_adeleFundamentalDomain K μ
  obtain ⟨v, -, hv⟩ := hF.exists_measure_le_mul_encard ht.nullMeasurableSet
    (hF.measure_ne_zero (NeZero.ne μ))
    (by rw [hμt]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hS')
  refine ⟨v, hμt ▸ hv |>.trans ?_⟩
  -- a point `g` of `Γ` with `g + v ∈ y S` is `ξ ∈ K^ι` with `y⁻¹ (ξ + v) ∈ S`
  gcongr
  refine Set.encard_le_encard_of_injOn (fun g hg ↦ ?_) hc_inj.injOn
  simpa only [Set.mem_ofPred_eq, hc, AddSubgroup.vadd_def, vadd_eq_add, t, Set.mem_preimage]
    using hg

/-- Two rational vectors $`\xi, \xi_0` with $`y^{-1} (\xi + v)` and $`y^{-1} (\xi_0 + v)` in the box
of radius $`1 / 2` differ by a rational vector $`\xi - \xi_0` with $`y^{-1} (\xi - \xi_0)` in the
box of radius $`1`; so the first set of rational vectors is no larger than the second. -/
private lemma encard_setOf_inv_mulVec_add_mem_halfBox_le (y : GL ι 𝔸[K]) (v : ι → 𝔸[K]) :
    {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v) ∈
      Set.univ.pi fun _ ↦ adeleBox K 2⁻¹}.encard ≤
    {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
      Set.univ.pi fun _ ↦ adeleBox K 1}.encard := by
  by_contra! hlt
  obtain ⟨ξ₀, hξ₀⟩ := Set.nonempty_of_encard_ne_zero (zero_le.trans_lt hlt).ne'
  refine hlt.not_ge (Set.encard_le_encard_of_injOn (f := (· - ξ₀)) (fun ξ hξ i _ ↦ ?_)
    sub_left_injective.injOn)
  have hdiff : algebraMap K 𝔸[K] ∘ (ξ - ξ₀) =
      (algebraMap K 𝔸[K] ∘ ξ + v) - (algebraMap K 𝔸[K] ∘ ξ₀ + v) := by
    rw [add_sub_add_right_eq_sub]
    ext1 j
    simp
  rw [hdiff, Matrix.mulVec_sub, Pi.sub_apply]
  simpa only [show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by norm_num] using
    sub_mem_adeleBox (hξ i (Set.mem_univ i)) (hξ₀ i (Set.mem_univ i))

/-- *Minkowski's first theorem over the adeles, as a count.* For
$`y \in \operatorname{GL}_{\iota}(\mathbb{A}_K)`, the idele norm $`|\det y|_{\mathbb{A}}` is at most
$`(2^{r_1 + r_2} \sqrt{|d_K|})^{\#\iota}` times the number of $`\xi \in K^{\iota}` such that every
entry of $`y^{-1} \xi` has absolute value less than $`1` at every infinite place and is integral at
every finite place. -/
theorem ideleNorm_det_le_mul_encard (y : GL ι 𝔸[K]) :
    ((ideleNorm (det y) : ℝ≥0) : ℝ≥0∞) ≤
      ((2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊) ^ Fintype.card ι *
        {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
          Set.univ.pi fun _ ↦ adeleBox K 1}.encard := by
  classical
  set N := {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
    Set.univ.pi fun _ ↦ adeleBox K 1}.encard
  -- a Haar measure on `𝔸^ι`: Lebesgue measure at infinity, any Haar measure at the finite places
  set μf : Measure 𝔸ᶠ[K] := Measure.addHaar
  have : SigmaFinite ((volume.map (ringEquiv_mixedSpace K).symm).prod μf) := inferInstance
  have : (Measure.pi fun _ : ι ↦
      (volume.map (ringEquiv_mixedSpace K).symm).prod μf).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  set μA : Measure 𝔸[K] := (volume.map (ringEquiv_mixedSpace K).symm).prod μf
  -- the box `B` of radius `1 / 2` and its power `B^ι`
  have hS : MeasurableSet (Set.univ.pi fun _ : ι ↦ adeleBox K 2⁻¹) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_adeleBox K _).measurableSet
  have hB : μA (adeleBox K 2⁻¹) ≠ 0 ∧ μA (adeleBox K 2⁻¹) ≠ ∞ := by
    rw [measure_adeleBox]
    have hÔ := FiniteAdeleRing.isCompact_integralAdeles.measure_lt_top (μ := μf)
    refine ⟨mul_ne_zero (mul_ne_zero
      (ENNReal.coe_ne_zero.mpr (mixedEmbedding.convexBodyLTFactor_ne_zero K)) (by simp))
      ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).measure_ne_zero μf ⟨0, zero_mem _⟩),
      by finiteness⟩
  obtain ⟨v, hv⟩ := exists_ideleNorm_det_mul_measure_le_mul_encard _ y hS (by
    rw [Measure.pi_pi (fun _ : ι ↦ μA), Finset.prod_const]
    exact ENNReal.pow_ne_top hB.2)
  -- cancel `μ(B^ι) = μA(B) ^ #ι` from `|det y| μ(B^ι) ≤ μA(F × Ô) ^ #ι · #{ξ | y⁻¹ (ξ + v) ∈ B^ι}`
  refine (ENNReal.mul_le_mul_iff_left (pow_ne_zero (Fintype.card ι) hB.1)
    (ENNReal.pow_ne_top hB.2)).mp ?_
  rw [Measure.pi_pi (fun _ : ι ↦ μA), Measure.pi_pi (fun _ : ι ↦ μA), Finset.prod_const,
    Finset.prod_const, Finset.card_univ] at hv
  calc _ ≤ _ := hv
    _ ≤ (2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ * μA (adeleBox K 2⁻¹)) ^
        Fintype.card ι *
        N := by
      gcongr
      · exact measure_adeleFundamentalDomain_le K μf
      · exact encard_setOf_inv_mulVec_add_mem_halfBox_le y v
    _ = _ := by ring

/-- *Minkowski's first theorem over the adeles.* If
$`|\det y|_{\mathbb{A}} > (2^{r_1 + r_2} \sqrt{|d_K|})^{\#\iota}`, there is a nonzero
$`\xi \in K^{\iota}` such that every entry of $`y^{-1} \xi` has absolute value less than $`1` at
every infinite place and is integral at every finite place. -/
theorem exists_ne_zero_inv_mulVec_mem (y : GL ι 𝔸[K])
    (h : (2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊) ^ Fintype.card ι <
      (ideleNorm (det y) : ℝ≥0)) :
    ∃ ξ : ι → K, ξ ≠ 0 ∧ ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
      Set.univ.pi fun _ ↦ adeleBox K 1 := by
  -- more than one `ξ`, among them `0`, has `y⁻¹ ξ` in the box
  have h1 : 1 < {ξ : ι → K | ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ) ∈
      Set.univ.pi fun _ ↦ adeleBox K 1}.encard := by
    by_contra! hN
    refine (ENNReal.coe_lt_coe.mpr h).not_ge ?_
    calc _ ≤ _ := ideleNorm_det_le_mul_encard y
      _ ≤ ((2 : ℝ≥0∞) ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊) ^
          Fintype.card ι * 1 := by gcongr; exact_mod_cast hN
      _ = _ := by push_cast; rw [mul_one]
  obtain ⟨ξ, hξ, hne⟩ := Set.exists_ne_of_one_lt_encard h1 0
  exact ⟨ξ, hne, hξ⟩

end Matrix.GeneralLinearGroup
