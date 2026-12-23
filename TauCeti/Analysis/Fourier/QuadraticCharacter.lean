/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.MeasureTheory.Group.Coset.Average
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of a character of a quadratic map over growing subgroups

Let $`\psi`, an additive character {name}`AddChar` from $`R` to {name}`Circle`, let
$`Q : \operatorname{QuadraticMap}(R, V, R)` with polar form $`B`, given by
{name}`QuadraticMap.polarBilin` applied to $`Q`, so that $`Q(v + m) = Q(v) + Q(m) + B(v, m)`, and
let $`\mu` be a translation-invariant measure on $`V`. This file shows that the integral of
$`\psi \circ Q` over a subgroup $`L` stops changing once $`L` contains the character annihilator of
a subgroup $`M` on which $`\psi \circ Q` is trivial.

The reason is that on a coset $`v + M` the phase is $`\psi(Q(v + m)) = \psi(Q(v))\,\psi(B(v, m))`,
and the character $`m \mapsto \psi(B(v, m))` of $`M` is nontrivial, so has integral zero over $`M`,
as soon as $`v` lies outside the annihilator
$`M\bot = \{w \mid \psi(B(m, w)) = 1 \text{ for all } m \in M\}`. Averaging over $`M` therefore
kills the integral of $`\psi \circ Q` over $`L_2 \setminus L_1` whenever $`M \le L_1 \le L_2` and
$`M\bot \le L_1`.

Over a nonarchimedean local field this is the stabilization of the quadratic Gauss integrals
$`\int_L \psi(Q(x))\,dx` for large lattices $`L`, whose limit defines the Weil index of $`Q`
({module -checked}`TauCeti.NumberTheory.LocalField.AddChar.WeilIndex`). No topology, nondegeneracy
or Haar normalization is assumed here beyond what each statement uses.

## Main results

* {forward}`QuadraticMap.le_characterAnnihilator_polarBilin`: $`L \le L\bot` when $`\psi \circ Q` is
  trivial on $`L`.
* {forward}`QuadraticMap.char_apply_add_of_mem_characterAnnihilator`: $`\psi \circ Q` is invariant
  under $`L` on $`L\bot` when it is trivial on $`L`.
* {forward}`QuadraticMap.setIntegral_char_polar_eq_zero`: $`\int_M \psi(B(v, m))\,dm = 0` for
  $`v \notin M\bot`.
* {forward}`QuadraticMap.setIntegral_char_polar_eq_indicator`: $`\int_M \psi(B(v, m))\,dm` is
  $`\operatorname{vol} M` for $`v \in M\bot` and $`0` otherwise.
* {forward}`QuadraticMap.setIntegral_char_add_eq_zero`: $`\int_{v + M} \psi \circ Q = 0` for
  $`v \notin M\bot` when $`\psi \circ Q` is trivial on $`M`.
* {forward}`QuadraticMap.setIntegral_char_eq_of_le`:
  $`\int_{L_2} \psi \circ Q = \int_{L_1} \psi \circ Q` for $`M \le L_1 \le L_2` with
  $`\psi \circ Q = 1` on $`M` and $`M\bot \le L_1`.
* {forward}`QuadraticMap.normSq_setIntegral_char_eq`:
  $`\left|\int_L \psi \circ Q\right|^2 = \operatorname{vol} L \cdot \operatorname{vol} L\bot` when
  $`L\bot \le L` and $`\psi \circ Q = 1` on $`L\bot`.

-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace QuadraticMap

section CommGroup

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [CommGroup M]
  {ψ : AddChar R M} {Q : QuadraticMap R V R} {L : AddSubgroup V}

/-- If $`\psi \circ Q` is trivial on a subgroup {lean}`L`, then {lean}`L` lies in its annihilator
for $`\psi \circ B_Q`. -/
theorem le_characterAnnihilator_polarBilin (hQL : ∀ x ∈ L, ψ (Q x) = 1) :
    L ≤ L.characterAnnihilator ψ (polarBilin Q) := fun x hx ↦ by
  refine AddSubgroup.mem_characterAnnihilator.mpr fun u hu ↦ ?_
  simp [polar, AddChar.map_sub_eq_div, hQL _ (L.add_mem hu hx), hQL u hu, hQL x hx]

/-- If $`\psi \circ Q` is trivial on a subgroup {lean}`L`, then on the annihilator of {lean}`L` for
the polar form, $`\psi \circ Q` is invariant under translation by {lean}`L`. -/
theorem char_apply_add_of_mem_characterAnnihilator (hQL : ∀ l ∈ L, ψ (Q l) = 1) {x l : V}
    (hx : x ∈ L.characterAnnihilator ψ (polarBilin Q)) (hl : l ∈ L) :
    ψ (Q (x + l)) = ψ (Q x) := by
  have hlx := AddSubgroup.mem_characterAnnihilator.mp hx l hl
  rw [polarBilin_apply_apply, polar_comm] at hlx
  simp [QuadraticMap.map_add, AddChar.map_add_eq_mul, hQL l hl, hlx]

end CommGroup

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [MeasurableSpace V]
  (ψ : AddChar R Circle) (Q : QuadraticMap R V R) (μ : Measure V)

omit [MeasurableSpace V] in
/-- The character of a quadratic map at a sum:
$`\psi(Q(v + m)) = \psi(Q(v))\,\psi(Q(m))\,\psi(B(v, m))`. -/
theorem char_apply_add (v m : V) :
    (ψ (Q (v + m)) : ℂ) = ψ (Q v) * ψ (Q m) * ψ (polar Q v m) := by
  have h : Q (v + m) = Q v + Q m + polar Q v m := by rw [polar]; ring
  rw [h, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  push_cast
  ring

variable [MeasurableAdd V] [μ.IsAddRightInvariant]

/-- The character $`m \mapsto \psi(B(v, m))` of {lean}`M` integrates over {lean}`M` to the volume of
{lean}`M` when {lean}`v` lies in the annihilator of {lean}`M` for the polar form of {lean}`Q`, and
to zero otherwise. -/
theorem setIntegral_char_polar_eq_indicator {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    (v : V) :
    ∫ m in M, (ψ (polar Q v m) : ℂ) ∂μ =
      (M.characterAnnihilator ψ (polarBilin Q) : Set V).indicator (fun _ ↦ (μ.real M : ℂ)) v := by
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ μ (polarBilin Q) hM
    (1 : ℂ)) (-v)
  have hneg : (-v ∈ (M.characterAnnihilator ψ (polarBilin Q) : Set V)) ↔
      v ∈ (M.characterAnnihilator ψ (polarBilin Q) : Set V) := neg_mem_iff
  rw [VectorFourier.fourierIntegral] at h
  rw [← integral_indicator hM]
  convert h using 1
  · congr 1 with m
    by_cases hm : m ∈ (M : Set V)
    · rw [indicator_of_mem hm, indicator_of_mem hm, polarBilin_apply_apply, polar_neg_right,
        neg_neg, polar_comm, Circle.smul_def, smul_eq_mul, mul_one]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, smul_zero]
  · by_cases hv : v ∈ (M.characterAnnihilator ψ (polarBilin Q) : Set V)
    · rw [indicator_of_mem hv, indicator_of_mem (hneg.mpr hv), Complex.real_smul, mul_one]
    · rw [indicator_of_notMem hv, indicator_of_notMem (hneg.not.mpr hv)]

/-- *A nontrivial character integrates to zero.* If {lean}`v` lies outside the annihilator of
{lean}`M` for the polar form of {lean}`Q`, the character $`m \mapsto \psi(B(v, m))` of {lean}`M` has
integral zero over {lean}`M`. -/
theorem setIntegral_char_polar_eq_zero {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    {v : V} (hv : v ∉ M.characterAnnihilator ψ (polarBilin Q)) :
    ∫ m in M, (ψ (polar Q v m) : ℂ) ∂μ = 0 := by
  rw [setIntegral_char_polar_eq_indicator ψ Q μ hM, indicator_of_notMem hv]

/-- On a coset $`v + M` with {lean}`v` outside the annihilator of {lean}`M`, $`\psi \circ Q` has
integral zero when it is trivial on {lean}`M`. -/
theorem setIntegral_char_add_eq_zero {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    (hQM : ∀ m ∈ M, ψ (Q m) = 1) {v : V} (hv : v ∉ M.characterAnnihilator ψ (polarBilin Q)) :
    ∫ m in M, (ψ (Q (v + m)) : ℂ) ∂μ = 0 := by
  calc ∫ m in M, (ψ (Q (v + m)) : ℂ) ∂μ = ∫ m in M, (ψ (Q v) : ℂ) * ψ (polar Q v m) ∂μ := by
        refine setIntegral_congr_fun hM fun m hm ↦ ?_
        rw [char_apply_add, hQM m hm]
        simp
    _ = 0 := by rw [integral_const_mul, setIntegral_char_polar_eq_zero ψ Q μ hM hv, mul_zero]

/-- *Stabilization of quadratic Gauss integrals.* Let $`M \le L_1 \le L_2` be measurable subgroups
with $`\psi \circ Q` trivial on {lean}`M`, the annihilator of {lean}`M` for the polar form contained
in {lean}`L₁`, {lean}`M` of positive measure and {lean}`L₂` of finite measure. Then $`\psi \circ Q`
has the same integral over {lean}`L₁` and over {lean}`L₂`. -/
theorem setIntegral_char_eq_of_le [MeasurableAdd₂ V] [SFinite μ] {M L₁ L₂ : AddSubgroup V}
    (hM : MeasurableSet (M : Set V)) (hL₁ : MeasurableSet (L₁ : Set V))
    (hL₂ : MeasurableSet (L₂ : Set V)) (hML₁ : M ≤ L₁) (hL₁₂ : L₁ ≤ L₂)
    (hQM : ∀ m ∈ M, ψ (Q m) = 1) (hann : M.characterAnnihilator ψ (polarBilin Q) ≤ L₁)
    (hμM : μ M ≠ 0) (hμL₂ : μ L₂ ≠ ∞) (hmeas : Measurable fun v ↦ (ψ (Q v) : ℂ)) :
    ∫ v in L₂, (ψ (Q v) : ℂ) ∂μ = ∫ v in L₁, (ψ (Q v) : ℂ) ∂μ := by
  have hint : IntegrableOn (fun v ↦ (ψ (Q v) : ℂ)) L₂ μ :=
    Measure.integrableOn_of_bounded (M := 1) hμL₂ hmeas.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by simp)
  have hL₁₂' : (L₁ : Set V) ⊆ L₂ := SetLike.coe_subset_coe.mpr hL₁₂
  rw [← union_sdiff_cancel hL₁₂', setIntegral_union disjoint_sdiff_right (hL₂.diff hL₁)
    (hint.mono_set hL₁₂') (hint.mono_set sdiff_subset), add_eq_left]
  refine setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero μ hM (hL₂.diff hL₁)
    (fun m hm v ↦ ?_) hμM (ne_top_of_le_ne_top hμL₂ (measure_mono (hML₁.trans hL₁₂)))
    hmeas.stronglyMeasurable (hint.mono_set sdiff_subset)
    fun v hv ↦ setIntegral_char_add_eq_zero ψ Q μ hM hQM fun h ↦ hv.2 (hann h)
  simp only [Set.mem_sdiff, SetLike.mem_coe]
  rw [L₂.add_mem_cancel_right (hL₁₂ (hML₁ hm)), L₁.add_mem_cancel_right (hML₁ hm)]


omit [μ.IsAddRightInvariant] in
/-- *The squared integral of $`\psi \circ Q` as a double integral.* For a subgroup {lean}`L` of
finite measure,
$`\left|\int_L \psi(Q(x))\,dx\right|^2 = \int_L \psi(Q(z)) \int_L \psi(B(z, y))\,dy\,dz`. -/
private theorem normSq_setIntegral_char_eq_setIntegral [MeasurableAdd₂ V] [μ.IsAddLeftInvariant]
    {L : AddSubgroup V} (hL : MeasurableSet (L : Set V)) (hμL : μ L ≠ ∞)
    (hmeas : Measurable fun v ↦ (ψ (Q v) : ℂ)) :
    Complex.normSq (∫ x in L, (ψ (Q x) : ℂ) ∂μ) =
      (∫ z in L, (ψ (Q z) : ℂ) * ∫ y in L, (ψ (polar Q z y) : ℂ) ∂μ ∂μ).re := by
  set S : Set V := (L : Set V)
  set f : V → ℂ := fun x ↦ (ψ (Q x) : ℂ)
  set G := ∫ x in S, f x ∂μ
  -- `conj (f y) * f (y + z) = f z * ψ (B z y)`, since `|f y| = 1`.
  have hf (y z : V) : (starRingEnd ℂ) (f y) * f (y + z) = f z * ψ (polar Q z y) := by
    have hy1 : (starRingEnd ℂ) (f y) * f y = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [f]
    simp only [f, char_apply_add, polar_comm Q y z]
    linear_combination (f z * ψ (polar Q z y)) * hy1
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμL.lt_top⟩
  have hint : Integrable (Function.uncurry fun y z ↦ f z * ψ (polar Q z y))
      ((μ.restrict S).prod (μ.restrict S)) := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hm : Measurable fun p : V × V ↦ (starRingEnd ℂ) (f p.1) * f (p.1 + p.2) :=
        (Complex.continuous_conj.measurable.comp (hmeas.comp measurable_fst)).mul
          (hmeas.comp (measurable_fst.add measurable_snd))
      rw [show (Function.uncurry fun y z ↦ f z * ψ (polar Q z y)) = _ from
        funext fun p ↦ (hf p.1 p.2).symm]
      exact hm.aestronglyMeasurable
    · simp [f, Function.uncurry]
  calc Complex.normSq G = ((starRingEnd ℂ) G * G).re := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    _ = (∫ y in S, (starRingEnd ℂ) (f y) * G ∂μ).re := by
        rw [← integral_conj, integral_mul_const]
    _ = (∫ y in S, ∫ z in S, f z * ψ (polar Q z y) ∂μ ∂μ).re := by
        congr 1
        refine setIntegral_congr_fun hL fun y hy ↦ ?_
        rw [show G = _ from (setIntegral_add_left_eq_self_of_mem (μ := μ) f hy).symm,
          ← integral_const_mul]
        congr 1 with z
        exact hf y z
    _ = _ := by
        rw [integral_integral_swap hint]
        simp_rw [integral_const_mul]
        simp only [f]

omit [μ.IsAddRightInvariant] in
/-- *The squared integral of $`\psi \circ Q` over a large subgroup.* Let {lean}`L` be a measurable
subgroup of finite measure whose annihilator $`L\bot` for the polar form of {lean}`Q` is measurable
and lies in {lean}`L`, with $`\psi \circ Q` trivial on $`L\bot`. Then
$`\left|\int_L \psi \circ Q\right|^2 = \operatorname{vol} L \cdot \operatorname{vol} L\bot`. -/
theorem normSq_setIntegral_char_eq [MeasurableAdd₂ V] [μ.IsAddLeftInvariant] {L : AddSubgroup V}
    (hL : MeasurableSet (L : Set V))
    (hN : MeasurableSet (L.characterAnnihilator ψ (polarBilin Q) : Set V)) (hμL : μ L ≠ ∞)
    (hann : L.characterAnnihilator ψ (polarBilin Q) ≤ L)
    (hQ : ∀ z ∈ L.characterAnnihilator ψ (polarBilin Q), ψ (Q z) = 1)
    (hmeas : Measurable fun v ↦ (ψ (Q v) : ℂ)) :
    Complex.normSq (∫ x in L, (ψ (Q x) : ℂ) ∂μ) =
      μ.real L * μ.real (L.characterAnnihilator ψ (polarBilin Q)) := by
  set S : Set V := (L : Set V)
  set N := L.characterAnnihilator ψ (polarBilin Q)
  rw [normSq_setIntegral_char_eq_setIntegral ψ Q μ hL hμL hmeas]
  simp_rw [setIntegral_char_polar_eq_indicator ψ Q μ hL]
  calc (∫ z in S, (ψ (Q z) : ℂ) * (N : Set V).indicator (fun _ ↦ ((μ.real S : ℝ) : ℂ)) z ∂μ).re =
        (∫ _ in (N : Set V), ((μ.real S : ℝ) : ℂ) ∂μ).re := by
        congr 1
        rw [← integral_indicator hL, ← integral_indicator hN]
        congr 1 with z
        by_cases hz : z ∈ (N : Set V)
        · rw [indicator_of_mem (hann hz), indicator_of_mem hz, hQ z hz, Circle.coe_one, one_mul]
        · rw [indicator_of_notMem hz]
          by_cases hzS : z ∈ S
          · rw [indicator_of_mem hzS, indicator_of_notMem hz, mul_zero]
          · rw [indicator_of_notMem hzS]
    _ = μ.real S * μ.real N := by
        rw [setIntegral_const, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
          mul_comm]

end QuadraticMap
