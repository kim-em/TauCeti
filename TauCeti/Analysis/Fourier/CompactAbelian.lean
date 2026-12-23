/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.Topology.Algebra.AddChar

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.MeasureTheory.Integral.ContinuousMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier analysis for separating character families on compact abelian groups

When $`G` is a compact topological additive group and
$`\chi : \operatorname{AddChar}(I, \operatorname{AddChar}(G, \mathrm{Circle}))` is a family of
continuous characters that separates points of $`G` (which forces $`G` to be Hausdorff and abelian),
the characters form a {name}`star`-closed submonoid of $`C(G, \mathbb{C})` separating points. By the
complex Stone–Weierstrass theorem their linear span is dense in $`C(G, \mathbb{C})`
({forward}`AddChar.dense_span_range_addCharContinuousMap`). Consequently:

* For any nonzero finite right-invariant measure $`\mu` on $`G`, a continuous Banach-space-valued
  function whose Fourier coefficients vanish at all characters respecting its quasi-periods must
  vanish identically ({forward}`AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero`).
* If $`\mu` is a right-invariant probability measure and $`\chi` is injective, any continuous
  function $`f : C(G, \mathbb{C})` with summable Fourier coefficients is the uniform (and pointwise)
  sum of its Fourier series ({forward}`AddChar.hasSum_addChar_smul_continuousMap`,
  {forward}`AddChar.hasSum_addChar_mul`), proved via term-by-term extraction
  ({name}`AddChar.tsum_eq_integral_tsum_smul`).

## Main definitions and results

* {name}`AddChar.toContinuousMapCircle`: the complex-valued continuous lift of a single character.
* {name}`AddChar.addCharContinuousMap`: the bundled $`\operatorname{AddChar}(I, C(G, \mathbb{C}))`
  of a continuous character family, with conjugation law
  {name (full := AddChar.star_addCharContinuousMap)}`star_addCharContinuousMap`.
* {forward}`AddChar.dense_span_range_addCharContinuousMap`: Stone–Weierstrass density of the linear
  span of a point-separating family of continuous characters in $`C(G, \mathbb{C})`.
* {forward}`AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero`: a continuous function into a
  complex Banach space vanishes if its Fourier coefficients vanish at every character respecting its
  quasi-periods.
* {forward}`AddChar.hasSum_addChar_smul_continuousMap` and {forward}`AddChar.hasSum_addChar_mul`:
  uniform and pointwise Fourier inversion for continuous functions with summable Fourier
  coefficients.

## Provenance

Adapted from the source's Stone–Weierstrass span lemma, its lemma computing a quotient mean as an
if-then-else, its lemma expressing the coefficient sum as a quotient mean, its Fourier inversion
theorem for dual families, and its vanishing criterion from vanishing quotient means of products in
[src/Lib/General/Analysis/FourierTransforms.lean][FourierTransforms] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

## References

* G. B. Folland, _A Course in Abstract Harmonic Analysis_, 2nd ed., CRC Press, 2016, Chapter 4.
* W. Rudin, _Fourier Analysis on Groups_, Wiley, 1962, Chapter 1.

[FourierTransforms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Analysis/FourierTransforms.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open MeasureTheory ContinuousMap Set Submodule Complex
open scoped Pointwise

namespace AddChar

/-! ### Continuous character maps and Stone–Weierstrass density -/

section CompactAbelian

variable {G I : Type*} [AddGroup G] [TopologicalSpace G]

/-- *Stone–Weierstrass density for a separating character family.* On a compact topological additive
group {lean}`G`, if an additive family {lean}`χ : AddChar I (AddChar G Circle)` of continuous
characters separates points of {lean}`G`, then the $`\mathbb{C}`-linear span of
$`\{x \mapsto (\chi(i)(x) : \mathbb{C}) \mid i \in I\}` is dense in $`C(G, \mathbb{C})`. -/
theorem dense_span_range_addCharContinuousMap [CompactSpace G] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) :
    Dense (span ℂ (range (addCharContinuousMap χ hcont)) : Set C(G, ℂ)) := by
  let c := addCharContinuousMap χ hcont
  have hstar : star (range c) ⊆ range c := by
    rintro f ⟨i, hi⟩
    refine ⟨-i, ?_⟩
    have hci : c (-i) = star (c i) := (star_addCharContinuousMap χ hcont i).symm
    rw [hci, hi, star_star]
  have hrange : range c = range c.toMonoidHom := by
    ext f
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Multiplicative.ofAdd i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Multiplicative.toAdd i, hi⟩⟩
  have hsep_alg : (StarAlgebra.adjoin ℂ (range c)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := AddChar.exists_ne_of_separates hsep hxy
    exact ⟨c i, ⟨c i, StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩, rfl⟩,
      fun h ↦ hi (Circle.ext (by simpa [c] using h))⟩
  have htop : (StarAlgebra.adjoin ℂ (range c)).topologicalClosure = ⊤ :=
    starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep_alg
  intro f
  have hmem : f ∈ closure (StarAlgebra.adjoin ℂ (range c) : Set C(G, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]
    trivial
  have hcoe : (StarAlgebra.adjoin ℂ (range c) : Set C(G, ℂ)) =
      (span ℂ (range (addCharContinuousMap χ hcont)) : Set C(G, ℂ)) := by
    rw [← StarSubalgebra.coe_toSubalgebra, ← Subalgebra.coe_toSubmodule,
      StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right hstar]
    rw [hrange, MonoidHom.mclosure_range, MonoidHom.coe_mrange, ← hrange]
  rwa [hcoe] at hmem

/-! ### Quasi-period vanishing and Fourier inversion -/

variable [MeasurableSpace G]

/-- *Quasi-period vanishing criterion.* Let $`f : G \to E` be a continuous function from a compact
topological additive group {lean}`G` (with a nonzero finite right-invariant measure {lean}`μ`) into
a complex Banach space {lean}`E`, and let {lean}`χ : AddChar I (AddChar G Circle)` be a separating
family of continuous characters. If $`\int (\chi(i)(y) : \mathbb{C}) \cdot f(y) \, d\mu(y) = 0` for
every $`i : I` that respects all quasi-periods of {lean}`f` (meaning $`(\chi i a : \mathbb{C}) = c`
whenever $`\forall x,\ c \cdot f(x + a) = f(x)`), then $`f = 0`. In particular, if all Fourier
coefficients $`\int (\chi(i)(y) : \mathbb{C}) \cdot f(y) \, d\mu(y)` vanish, then $`f = 0`. -/
theorem eq_zero_of_forall_integral_addChar_smul_eq_zero [CompactSpace G] [OpensMeasurableSpace G]
    [MeasurableAdd G] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (μ : Measure G)
    [μ.IsAddRightInvariant] [IsFiniteMeasure μ] [NeZero μ]
    (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : G → E}
    (hf : Continuous f)
    (hmean : ∀ i : I, (∀ (a : G) (c : ℂ), (∀ x : G, c • f (x + a) = f x) → (χ i a : ℂ) = c) →
      ∫ y, (χ i y : ℂ) • f y ∂μ = 0) :
    f = 0 := by
  have hall (i : I) : ∫ y, (χ i y : ℂ) • f y ∂μ = 0 := by
    by_cases hq : ∀ (a : G) (c : ℂ), (∀ x : G, c • f (x + a) = f x) → (χ i a : ℂ) = c
    · exact hmean i hq
    · push Not at hq
      obtain ⟨a, c, hper, hne⟩ := hq
      exact (χ i).integral_smul_eq_zero_of_smul_comp_add μ hper hne
  have htop : (span ℂ (range (addCharContinuousMap χ hcont))).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_range_addCharContinuousMap χ hcont hsep)
  have : ContinuousAdd G :=
    (AddChar.isClosedEmbedding_pi_toAddMonoidHom_of_separates hcont hsep).isInducing.continuousAdd
  have : μ.IsOpenPosMeasure := by
    have hsupp : μ.support.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : μ univ = 0 :=
        Measure.measure_eq_zero_of_isCompact_subset_compl_support isCompact_univ (by simp [hne])
      exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp h0)
    obtain ⟨x₀, hx₀⟩ := hsupp
    refine ⟨fun U hU ⟨y, hy⟩ ↦ ?_⟩
    have hpre : (· + (-x₀ + y)) ⁻¹' U ∈ nhds x₀ :=
      (hU.preimage (continuous_add_const (-x₀ + y))).mem_nhds (by simpa [← add_assoc] using hy)
    have hpos : 0 < μ ((· + (-x₀ + y)) ⁻¹' U) :=
      (Measure.mem_support_iff_forall x₀).mp hx₀ _ hpre
    rw [measure_preimage_add_right] at hpos
    exact hpos.ne'
  funext x
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun L ↦ ?_
  have hint_f (i : I) : Integrable (fun y : G ↦ (χ i y : ℂ) • f y) μ :=
    ((continuous_subtypeVal.comp (hcont i)).smul hf).integrable_of_compactSpace
  have hLf_int : Integrable (fun y : G ↦ L (f y)) μ :=
    (L.continuous.comp hf).integrable_of_compactSpace
  have hLf_zero : ∀ φ ∈ range (addCharContinuousMap χ hcont), ∫ y, φ y • L (f y) ∂μ = 0 := by
    rintro _ ⟨i, rfl⟩
    have hL := L.integral_comp_comm (hint_f i)
    simp only [map_smul] at hL
    simp only [addCharContinuousMap_apply, AddChar.toContinuousMapCircle_apply]
    rw [hL, hall i, map_zero]
  have hLf_eq : (fun y : G ↦ L (f y)) = 0 :=
    (L.continuous.comp hf).eq_zero_of_forall_integral_smul_eq_zero
      (hLf_int.integral_smul_eq_zero_of_span_closure_eq_top htop hLf_zero)
  exact congrFun hLf_eq x

/-- *Uniform Fourier inversion on a compact additive group.* Let $`f : C(G, \mathbb{C})` be a
continuous function on a compact topological additive group {lean}`G` with a right-invariant
probability measure {lean}`μ`, and let {lean}`χ : AddChar I (AddChar G Circle)` be a separating
injective family of continuous characters. If the Fourier coefficients
$`a(i) = \int (\chi(-i)(y) : \mathbb{C}) \cdot f(y) \, d\mu(y)` are summable, then
{lean}`fun i ↦ a i • addCharContinuousMap χ hcont i` converges unconditionally to {lean}`f` in
$`C(G, \mathbb{C})`. -/
theorem hasSum_addChar_smul_continuousMap [CompactSpace G] [OpensMeasurableSpace G]
    [MeasurableAdd G] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (μ : Measure G)
    [μ.IsAddRightInvariant] [IsProbabilityMeasure μ]
    (hcont : ∀ i : I, Continuous (χ i))
    (hinj : Function.Injective χ) (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    (f : C(G, ℂ)) {a : I → ℂ} (ha : Summable a)
    (hcoef : ∀ i : I, a i = ∫ y, (χ (-i) y : ℂ) * f y ∂μ) :
    HasSum (fun i : I ↦ a i • addCharContinuousMap χ hcont i) f := by
  have hsum_C : Summable fun i : I ↦ a i • addCharContinuousMap χ hcont i :=
    Summable.of_norm <| by
      simpa only [norm_smul, addCharContinuousMap_apply, AddChar.norm_toContinuousMapCircle,
        mul_one] using ha.norm
  set g : C(G, ℂ) := ∑' i : I, a i • addCharContinuousMap χ hcont i
  have hcoeff_eq (k : I) : ∫ y, (χ (-k) y : ℂ) * (g y - f y) ∂μ = 0 := by
    have hgy (y : G) : (χ (-k) y : ℂ) * g y = ∑' i : I, (χ (i - k) y : ℂ) • a i := by
      have hg_eval : g y = ∑' i : I, a i * (χ i y : ℂ) := by
        simpa only [g, smul_apply, smul_eq_mul, addCharContinuousMap_apply,
          AddChar.toContinuousMapCircle_apply] using
          tsum_apply hsum_C y
      rw [hg_eval, ← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      rw [smul_eq_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, _root_.mul_apply, Circle.coe_mul]
      ring
    have hS (i : I) : χ (i - k) = 1 ↔ i ∈ ({k} : Set I) := by
      rw [mem_singleton_iff, hinj.eq_iff' χ.map_zero_eq_one, sub_eq_zero]
    have hmeas (i : I) : AEStronglyMeasurable (fun y : G ↦ (χ (i - k) y : ℂ)) μ :=
      (continuous_subtypeVal.comp (hcont (i - k))).aestronglyMeasurable
    have hga : a k = ∫ y, (χ (-k) y : ℂ) * g y ∂μ := by
      simpa only [hgy, tsum_singleton] using
        AddChar.tsum_eq_integral_tsum_smul μ hmeas ha.norm hS
    have hint (h : C(G, ℂ)) : Integrable (fun y : G ↦ (χ (-k) y : ℂ) * h y) μ :=
      ((continuous_subtypeVal.comp (hcont (-k))).mul h.continuous).integrable_of_compactSpace
    simp_rw [mul_sub]
    rw [integral_sub (hint g) (hint f), ← hga, ← hcoef k, sub_self]
  have hgf : (fun y : G ↦ g y - f y) = 0 :=
    χ.eq_zero_of_forall_integral_addChar_smul_eq_zero μ hcont hsep (g.continuous.sub f.continuous)
      fun k _ ↦ by simpa only [smul_eq_mul, neg_neg] using hcoeff_eq (-k)
  have heq : g = f := DFunLike.ext _ _ fun y ↦ sub_eq_zero.mp (congrFun hgf y)
  exact heq ▸ hsum_C.hasSum

/-- *Pointwise Fourier inversion on a compact additive group.* Under the hypotheses of
{name}`AddChar.hasSum_addChar_smul_continuousMap`, {lean}`fun i ↦ (χ i x : ℂ) * a i` has sum
{lean}`f x` for every $`x : G`. -/
theorem hasSum_addChar_mul [CompactSpace G] [OpensMeasurableSpace G] [MeasurableAdd G]
    [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (μ : Measure G)
    [μ.IsAddRightInvariant] [IsProbabilityMeasure μ]
    (hcont : ∀ i : I, Continuous (χ i))
    (hinj : Function.Injective χ) (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    {f : G → ℂ} (hf : Continuous f) {a : I → ℂ} (ha : Summable a)
    (hcoef : ∀ i : I, a i = ∫ y, (χ (-i) y : ℂ) * f y ∂μ) (x : G) :
    HasSum (fun i : I ↦ (χ i x : ℂ) * a i) (f x) := by
  have h := χ.hasSum_addChar_smul_continuousMap μ hcont hinj hsep ⟨f, hf⟩ ha hcoef
  simpa only [smul_apply, smul_eq_mul, addCharContinuousMap_apply,
    AddChar.toContinuousMapCircle_apply, ContinuousMap.coe_mk, mul_comm] using
    hasSum_apply h x

end CompactAbelian

end AddChar

end
