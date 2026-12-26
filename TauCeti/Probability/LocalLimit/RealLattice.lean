/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Lattice
import Mathlib.MeasureTheory.Function.Floor
import scripts.DocRoles

set_option doc.verso true

/-!
# The lattice local limit theorem for real lattice laws of any span

Let $`X 0, X 1, \ldots` be independent identically distributed real random variables whose common
law is carried by a coset $`b + h\mathbb{Z}` with $`h > 0`, and by no coset $`b' + h'\mathbb{Z}`
with $`h' > h`: $`h` is the maximal span of the law. Gnedenko's local limit theorem in this setting
says that, uniformly in the integer $`k`,

$`(\sqrt{n} / h) \cdot P(S_n = n b + h k) - (2\pi\sigma^2)^{-1/2} \exp(-(n b + h k - n m)^2 / (2 n \sigma^2)) \to 0`,

where $`S_n = X 0 + \cdots + X (n - 1)`, $`m` is the mean and $`\sigma^2` the variance of $`X 0`.
The points $`n b + h k` are exactly the values that $`S_n` can take, and $`h / \sqrt{n}` is the
spacing of the lattice $`(n b + h\mathbb{Z}) / \sqrt{n}` on which the normalized sum
$`S_n / \sqrt{n}` lives. No moment is assumed: when $`X 0` is not square integrable, its variance is
$`0` by the convention of {name}`ProbabilityTheory.variance`, the normal term vanishes, and the
theorem says that $`(\sqrt{n} / h) \cdot P(S_n = n b + h k) \to 0` uniformly in $`k`.

The theorem is reduced to the integer case ({name}`TauCeti.Probability.localLimit_lattice`) by the
affine change of variable $`Y = (X - b) / h`. Almost surely $`Y` is an integer, namely
$`\lfloor(X - b) / h\rfloor`, and its law has maximal span one, because a coset $`c + d\mathbb{Z}`
with $`d \ge 2` carrying it would make $`b + h c + h d\mathbb{Z}` carry the law of $`X`, with
$`h d > h` ({forward}`MeasureTheory.Measure.hasMaximalSpanOne_map_floor_sub_div`). The local
probabilities of the two partial sums agree, the mean and variance of $`Y` are $`(m - b) / h` and
$`\sigma^2 / h^2`, and the normal densities rescale accordingly, so the absolute errors of the two
local approximations differ by the factor $`h^{-1}` at every $`n` and $`k`
({forward}`TauCeti.Probability.abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq`). This
identity holds whatever the moments of $`X 0` are: without a finite second moment both variances are
$`0` and both normal terms vanish.

## Main results

* {forward}`MeasureTheory.Measure.pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero`: a law on
  $`\mathbb{R}` carried by $`b + h\mathbb{Z}` and by no $`b' + h'\mathbb{Z}` with $`h' > h` has
  $`h > 0`.
* {forward}`MeasureTheory.Measure.hasMaximalSpanOne_map_floor_sub_div`: a law on $`\mathbb{R}` with
  maximal span $`h` on the coset $`b + h\mathbb{Z}` is sent by
  $`x \mapsto \lfloor(x - b) / h\rfloor` to an integer law of maximal span one.
* {forward}`TauCeti.Probability.abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq`: if
  $`X i = b + h Y i` almost surely for integer variables $`Y i`, the absolute error of the local
  approximation for $`X` at $`n b + h k` is $`h^{-1}` times that for $`Y` at $`k`.
* {forward}`TauCeti.Probability.localLimit_lattice_real`: the lattice local limit theorem for real
  lattice laws of maximal span $`h`, with no moment hypothesis; when the second moment is
  infinite, $`(\sqrt{n} / h) \cdot P(S_n = n b + h k) \to 0` uniformly in $`k`.

## References

* R. Durrett, _Probability: Theory and Examples_, fifth edition, the definitions of a lattice law
  and its span before Example 3.5.1 (p. 161) and Theorem 3.5.3 (p. 162).
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {b h : ℝ}

/-- A measure carried by $`b + h\mathbb{Z}` and by no $`b' + h'\mathbb{Z}` with $`h' > h` has
$`h > 0`: for $`h < 0` the coset $`b + (-h)\mathbb{Z}` is the same as $`b + h\mathbb{Z}`, and for
$`h = 0` the coset $`b + \mathbb{Z}` contains {lean}`b`. -/
theorem pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero
    (hcarrier : μ {x | ¬ ∃ j : ℤ, x = b + h * j} = 0)
    (hspan : ∀ b' h' : ℝ, h < h' → μ {x | ¬ ∃ j : ℤ, x = b' + h' * j} ≠ 0) : 0 < h := by
  by_contra! hh
  rcases hh.lt_or_eq with hh | rfl
  · refine hspan b (-h) (by linarith) (measure_mono_null ?_ hcarrier)
    rintro x hx ⟨j, rfl⟩
    exact hx ⟨-j, by push_cast; ring⟩
  · refine hspan b 1 one_pos (measure_mono_null ?_ hcarrier)
    rintro x hx ⟨j, rfl⟩
    exact hx ⟨0, by simp⟩

/-- A law on $`\mathbb{R}` carried by the coset $`b + h\mathbb{Z}` and by no coset
$`b' + h'\mathbb{Z}` with $`h' > h` (which forces $`h > 0`) is sent by
$`x \mapsto \lfloor(x - b) / h\rfloor` to an integer law of maximal span one. -/
theorem hasMaximalSpanOne_map_floor_sub_div
    (hcarrier : μ {x | ¬ ∃ j : ℤ, x = b + h * j} = 0)
    (hspan : ∀ b' h' : ℝ, h < h' → μ {x | ¬ ∃ j : ℤ, x = b' + h' * j} ≠ 0) :
    (μ.map fun x ↦ ⌊(x - b) / h⌋).HasMaximalSpanOne := by
  have hh := pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero hcarrier hspan
  rw [hasMaximalSpanOne_iff]
  intro c d hd hzero
  have hf : Measurable fun x : ℝ ↦ ⌊(x - b) / h⌋ := ((measurable_id.sub_const b).div_const h).floor
  rw [map_apply hf (MeasurableSet.of_discrete)] at hzero
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- A point of `b + hℤ` whose coordinate lies in `c + dℤ` lies in `b + h c + h dℤ`.
  refine hspan (b + h * c) (h * d) (by nlinarith) (measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null hzero hcarrier))
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
  by_contra! H
  obtain ⟨⟨i, hi⟩, j, rfl⟩ := H
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne', Int.floor_intCast] at hi
  exact hx ⟨i, by rw [show j = c + d * i by omega]; push_cast; ring⟩

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If $`X i = b + h Y i` almost surely with $`h \ne 0`, the partial sum of the $`X i` equals
$`n b + h k` exactly when the partial sum of the $`Y i` equals {lean}`k`, up to a null set. -/
private theorem measureReal_sum_eq_add_mul_eq {X : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℤ} {b h : ℝ}
    (hh : h ≠ 0) (hXY : ∀ i, X i =ᵐ[P] fun ω ↦ b + h * Y i ω) (n : ℕ) (k : ℤ) :
    P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * b + h * k} =
      P.real {ω | ∑ i ∈ Finset.range n, Y i ω = k} := by
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_all_iff.2 hXY] with ω hω
  have hsum : ∑ i ∈ Finset.range n, X i ω =
      n * b + h * ((∑ i ∈ Finset.range n, Y i ω : ℤ) : ℝ) := by
    simp [hω, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [hsum, add_right_inj, mul_right_inj' hh, Int.cast_inj]

/-- *The affine change of variable in the lattice local limit theorem.* Let $`Y i` be integer random
variables and $`X i = b + h Y i` almost surely, with $`h \ge 0`. Then for every {lean}`n` and every
integer {lean}`k`, the absolute value of the error
$`(\sqrt{n} / h) \cdot P(S_n = n b + h k) - n_{\sigma^2}((n b + h k - n m) / \sqrt{n})` of the local
approximation for the $`X i`, with $`m` and $`\sigma^2` the mean and variance of {lean}`X 0`, is
$`h^{-1}` times the absolute value of the error
$`\sqrt{n} \cdot P(T_n = k) - n_{\tau^2}((k - n m') / \sqrt{n})` for the $`Y i`, with $`T_n` the
partial sums of the $`Y i` and $`m'`, $`\tau^2` the mean and variance of {lean}`Y 0`. No moment is
assumed. -/
theorem abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℤ} {b h : ℝ} (hh : 0 ≤ h) (hY : AEMeasurable (Y 0) P)
    (hXY : ∀ i, X i =ᵐ[P] fun ω ↦ b + h * Y i ω) (n : ℕ) (k : ℤ) :
    |√(n : ℝ) / h * P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * b + h * k} -
        gaussianPDFReal 0 (Var[X 0; P]).toNNReal ((n * b + h * k - n * P[X 0]) / √(n : ℝ))| =
      h⁻¹ * |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, Y i ω = k} -
        gaussianPDFReal 0 (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal
          ((k - n * P[fun ω ↦ (Y 0 ω : ℝ)]) / √(n : ℝ))| := by
  have hY₀ : AEStronglyMeasurable (fun ω ↦ (Y 0 ω : ℝ)) P :=
    ((measurable_of_countable _).comp_aemeasurable hY).aestronglyMeasurable
  have hVar : Var[X 0; P] = h ^ 2 * Var[fun ω ↦ (Y 0 ω : ℝ); P] := by
    rw [variance_congr (hXY 0), variance_const_add (hY₀.const_mul h), variance_const_mul]
  rcases hh.eq_or_lt with rfl | hh
  · simp [hVar]
  rw [measureReal_sum_eq_add_mul_eq hh.ne' hXY, hVar,
    show ∀ p : ℝ, √(n : ℝ) / h * p = h⁻¹ * (√(n : ℝ) * p) from fun p ↦ by ring]
  by_cases hmem : MemLp (fun ω ↦ (Y 0 ω : ℝ)) 2 P
  · have hmean : P[X 0] = b + h * P[fun ω ↦ (Y 0 ω : ℝ)] := by
      rw [integral_congr_ae (hXY 0),
        integral_add (integrable_const _) ((hmem.integrable one_le_two).const_mul h),
        integral_const_mul]
      simp
    -- The normal density rescales as `n_{h² τ²}(h y) = h⁻¹ n_{τ²}(y)`.
    have hG (y : ℝ) : gaussianPDFReal 0 (h ^ 2 * Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal (h * y) =
        h⁻¹ * gaussianPDFReal 0 (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal y := by
      rw [gaussianPDFReal_mul hh.ne', mul_zero, abs_of_pos (inv_pos.2 hh)]
      congr 2
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (variance_nonneg _ _),
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg h) (variance_nonneg _ _))]
      field_simp
    rw [hmean, show ((n * b + h * k - n * (b + h * P[fun ω ↦ (Y 0 ω : ℝ)])) / √(n : ℝ)) =
        h * ((k - n * P[fun ω ↦ (Y 0 ω : ℝ)]) / √(n : ℝ)) by ring,
      hG, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hh)]
  · rw [variance_of_not_memLp hY₀ hmem]
    simp [abs_mul, abs_of_pos hh]

/-- *The lattice local limit theorem for real lattice laws.* Let $`X 0, X 1, \ldots` be independent,
identically distributed and real, with the law of {lean}`X 0` carried by $`b + h\mathbb{Z}` and by
no $`b' + h'\mathbb{Z}` with $`h' > h` (so $`h > 0` is the maximal span), and let $`m` =
{lean}`P[X 0]` and $`\sigma^2` = {lean}`Var[X 0; P]`. Then, uniformly in $`k : \mathbb{Z}`,
$`(\sqrt{n} / h) \cdot P(X 0 + \cdots + X (n - 1) = n b + h k) - (2\pi\sigma^2)^{-1/2} \exp(-(n b + h k - n m)^2 / (2n\sigma^2))`
tends to $`0`; the second term is the normal density with mean $`0` and variance $`\sigma^2` at
$`(n b + h k - n m) / \sqrt{n}`. No moment is assumed: if {lean}`X 0` is not square integrable, then
$`\sigma^2 = 0` by the convention of {name}`variance`, the normal term is the zero function, and the
statement says that $`(\sqrt{n} / h) \cdot P(S_n = n b + h k) \to 0` uniformly in $`k`. -/
theorem localLimit_lattice_real [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (b h : ℝ)
    (hcarrier : P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = b + h * j} = 0)
    (hspan : ∀ b' h' : ℝ, h < h' → P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = b' + h' * j} ≠ 0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) / h * P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * b + h * k} -
          gaussianPDFReal 0 (Var[X 0; P]).toNNReal
            ((n * b + h * k - n * P[X 0]) / √(n : ℝ))| ≤ ε := by
  have hh := Measure.pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero hcarrier hspan
  set f : ℝ → ℤ := fun x ↦ ⌊(x - b) / h⌋ with hf_def
  have hf : Measurable f := ((measurable_id.sub_const b).div_const h).floor
  -- The integer variables `Y i = ⌊(X i - b) / h⌋` satisfy `X i = b + h Y i` almost surely.
  have hXY (i : ℕ) : X i =ᵐ[P] fun ω ↦ b + h * (f ∘ X i) ω := by
    have hlat : ∀ᵐ x ∂P.map (X i), ∃ j : ℤ, x = b + h * j := by
      rw [(hident i).map_eq]
      exact ae_iff.2 hcarrier
    filter_upwards [ae_of_ae_map (hident i).aemeasurable_fst hlat] with ω ⟨j, hj⟩
    simp [hf_def, hj, hh.ne']
  have hspanY : (P.map (f ∘ X 0)).HasMaximalSpanOne := by
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hident 0).aemeasurable_fst]
    exact Measure.hasMaximalSpanOne_map_floor_sub_div hcarrier hspan
  intro ε hε
  filter_upwards [localLimit_lattice (fun i ↦ f ∘ X i) (hindep.comp _ fun _ ↦ hf)
    (fun i ↦ (hident i).comp hf) hspanY (h * ε) (by positivity)] with n hn k
  rw [abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq hh.le
    (hf.comp_aemeasurable (hident 0).aemeasurable_fst) hXY]
  calc h⁻¹ * _ ≤ h⁻¹ * (h * ε) := by gcongr; exact hn k
    _ = ε := by field_simp

end TauCeti.Probability
