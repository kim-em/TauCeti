/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.StronglyMeasurable.BoundedFn
public import TauCeti.Probability.Martingale.MaximalInequality.Family
import TauCeti.Probability.Martingale.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Doob's inequality in the Bochner spaces $`L^p(\Omega; \ell^{\infty})`

Let $`f` be a process with values in $`\ell^{\infty}(T)` = {name}`TauCeti.BoundedFn` $`T`, for an
arbitrary coordinate set $`T`, on a σ-finite filtration indexed by a countable linear order. Suppose
that each coordinate process $`j \mapsto |f j \cdot t|` is dominated by its value at time $`n` in
set integrals over the sets measurable at time $`j`, as it is when the coordinates are nonnegative
submartingales or martingales. The coordinatewise running maximum
$`\omega \mapsto (t \mapsto \sup_{j \le n} |f(j, \omega, t)|)` need not be strongly measurable, but
it is when almost every path has a totally bounded past
({name}`TauCeti.BoundedFn.aestronglyMeasurable_iSupAbs_of_totallyBounded`). Under that condition it
satisfies Doob's inequality in the Bochner space $`L^p(\Omega; \ell^{\infty}(T))`:

$`\|(\sup_{j \le n} |f(j, \cdot, t)|)_t\|_{L^p(\ell^{\infty})} \le p / (p - 1) \, \|f(n)\|_{L^p(\ell^{\infty})}`
for $`1 < p < \infty`,

with constant one for $`p = \infty`. In particular the coordinatewise running maximum lies in the
Bochner space $`L^p(\Omega; \ell^{\infty}(T))` whenever the terminal value does, for
$`1 < p \le \infty`. The constants do not depend on $`T`, on the filtration or on the length of the
past before $`n`. This is the $`q = \infty` endpoint of Doob's inequality for sequences, in the
Bochner form.

The $`L^p` seminorm of the coordinatewise running maximum is that of the scalar running maximum
$`\omega \mapsto \sup_{j \le n} \|f(j, \omega)\|`. Countably many coordinates $`T_0 \subseteq T`
compute the norms of all the levels almost everywhere
({name}`TauCeti.BoundedFn.exists_countable_ae_eNorm_eq_iSup`), so the scalar running maximum is the
supremum over $`t \in T_0` of the running maxima of the coordinates, and Doob's inequality for
countable families ({name}`TauCeti.eLpNorm_iSup_biSup_le`) applies.

## Main results

* {forward}`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le`: Doob's inequality with constant
  $`p / (p - 1)` for the coordinatewise running maximum in $`L^p(\Omega; \ell^{\infty}(T))`,
  $`1 < p < \infty`.
* {forward}`TauCeti.BoundedFn.eLpNorm_top_iSupAbs_Iic_le`: the same estimate with constant one at
  $`p = \infty`.
* {forward}`TauCeti.BoundedFn.memLp_iSupAbs_Iic`: the coordinatewise running maximum lies in
  $`L^p(\Omega; \ell^{\infty}(T))` whenever the terminal value does, $`1 < p \le \infty`.
* {forward}`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le_of_submartingale`,
  {forward}`TauCeti.BoundedFn.eLpNorm_top_iSupAbs_Iic_le_of_submartingale` and
  {forward}`TauCeti.BoundedFn.memLp_iSupAbs_Iic_of_submartingale`: the three results when the
  coordinates are nonnegative submartingales.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.BoundedFn

variable {Ω ι T : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι] [Countable ι]
  {ℱ : Filtration ι m0} {f : ι → Ω → BoundedFn T} {n : ι}

/-- *Reduction to countably many coordinates.* If the levels up to time {lean}`n` are almost
everywhere strongly measurable and almost every path has a totally bounded past, then for some
countable set $`T_0` of coordinates the $`L^p` seminorms of the coordinatewise running maximum and
of the value at time {lean}`n` are those of the suprema over $`t \in T_0` of the running maxima and
of the values at {lean}`n` of the coordinates. -/
private theorem exists_countable_eLpNorm_iSupAbs_Iic_eq
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) :
    ∃ T₀ : Set T, T₀.Countable ∧
      (∀ p, eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ =
        eLpNorm (fun ω ↦ ⨆ t : T₀, ⨆ j ≤ n, ‖f j ω t‖ₑ) p μ) ∧
      ∀ p, eLpNorm (f n) p μ = eLpNorm (fun ω ↦ ⨆ t : T₀, ‖f n ω t‖ₑ) p μ := by
  have hf' (j : Iic n) : AEStronglyMeasurable (f j) μ := hf j j.property
  obtain ⟨T₀, hT₀, hnorm⟩ := exists_countable_ae_eNorm_eq_iSup (x := fun j : Iic n ↦ f j) hf'
  refine ⟨T₀, hT₀, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [← eLpNorm_eNorm _ (aestronglyMeasurable_iSupAbs_of_totallyBounded hf' htb)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [htb, hnorm] with ω hω hωn
    rw [eNorm_iSupAbs (bddAbove_range_norm_of_totallyBounded hω), iSup_congr hωn, iSup_comm]
    exact iSup_congr fun t ↦ (iSup_subtype' (p := (· ∈ Iic n)) (f := fun j _ ↦ ‖f j ω t‖ₑ)).symm
  · rw [← eLpNorm_eNorm _ (hf n le_rfl)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hnorm] with ω hωn
    exact hωn ⟨n, mem_Iic.2 le_rfl⟩

variable [SigmaFiniteFiltration μ ℱ]

/-- *Doob's $`L^p` inequality in $`L^p(\Omega; \ell^{\infty})`.* On a σ-finite filtration indexed by
a countable linear order, let {lean}`f` be a process with values in $`\mathcal{l}^{\infty}(T)` whose
levels up to time {lean}`n` are almost everywhere strongly measurable, whose coordinates
$`j \mapsto \|f(j, \cdot, t)\|_{e}` are measurable at each time $`j \le n` and dominated by their
values at {lean}`n` in set integrals over the sets measurable at time $`j`, and whose past is
totally bounded on almost every path. For $`1 < p < \infty`, the coordinatewise running maximum
$`\omega \mapsto (t \mapsto \sup_{j \le n} |f(j, \omega, t)|)` has $`L^p(\Omega; \ell^{\infty}(T))`
norm at most $`p / (p - 1)` times that of {lean}`f n`. -/
theorem eLpNorm_iSupAbs_Iic_le (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ := by
  obtain ⟨T₀, hT₀, hmax, hterm⟩ := exists_countable_eLpNorm_iSupAbs_Iic_eq hf htb
  have := hT₀.to_subtype
  rw [hmax, hterm]
  exact eLpNorm_iSup_biSup_le (X := fun (t : T₀) j ω ↦ ‖f j ω t‖ₑ) (fun t ↦ hmeas t)
    (fun t ↦ hsub t) hp

/-- *Doob's $`L^{\infty}` inequality in $`L^{\infty}(\Omega; \ell^{\infty})`.* In the setting of
{name}`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le`, the coordinatewise running maximum
$`\omega \mapsto (t \mapsto \sup_{j \le n} |f(j, \omega, t)|)` has
$`L^{\infty}(\Omega; \ell^{\infty}(T))` norm at most that of {lean}`f n`. -/
theorem eLpNorm_top_iSupAbs_Iic_le (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) ∞ μ ≤ eLpNorm (f n) ∞ μ := by
  obtain ⟨T₀, hT₀, hmax, hterm⟩ := exists_countable_eLpNorm_iSupAbs_Iic_eq hf htb
  have := hT₀.to_subtype
  rw [hmax, hterm]
  exact eLpNorm_top_iSup_biSup_le (X := fun (t : T₀) j ω ↦ ‖f j ω t‖ₑ) (fun t ↦ hmeas t)
    (fun t ↦ hsub t)

/-- *The coordinatewise running maximum lies in $`L^p(\Omega; \ell^{\infty})`.* In the setting of
{name}`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le`, if {lean}`f n` lies in the Bochner space
$`L^p(\Omega; \ell^{\infty}(T))` for some $`1 < p \le \infty`, then so does the coordinatewise
running maximum $`\omega \mapsto (t \mapsto \sup_{j \le n} |f(j, \omega, t)|)`. -/
theorem memLp_iSupAbs_Iic (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hmeas : ∀ t, ∀ j ≤ n, Measurable[ℱ j] fun ω ↦ ‖f j ω t‖ₑ)
    (hsub : ∀ t, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, ‖f j ω t‖ₑ ∂μ ≤ ∫⁻ ω in s, ‖f n ω t‖ₑ ∂μ)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ≥0∞} (hp : 1 < p)
    (hfn : MemLp (f n) p μ) : MemLp (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ := by
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)] at hfn ⊢
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact (eLpNorm_top_iSupAbs_Iic_le hf hmeas hsub htb).trans_lt hfn
  · have hp' : 1 < p.toReal := by
      rwa [← ENNReal.ofReal_lt_iff_lt_toReal zero_le_one hp_top, ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_toReal hp_top] at hfn ⊢
    exact (eLpNorm_iSupAbs_Iic_le hf hmeas hsub htb hp').trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfn)

/-- *Doob's $`L^p` inequality in $`L^p(\Omega; \ell^{\infty})` for submartingale coordinates.* On a
σ-finite filtration indexed by a countable linear order, let {lean}`f` be a process with values in
$`\mathcal{l}^{\infty}(T)` whose levels up to time {lean}`n` are almost everywhere strongly
measurable, whose coordinates are nonnegative submartingales, and whose past is totally bounded on
almost every path. For $`1 < p < \infty`, the coordinatewise running maximum
$`\omega \mapsto (t \mapsto \sup_{j \le n} |f(j, \omega, t)|)` has $`L^p(\Omega; \ell^{\infty}(T))`
norm at most $`p / (p - 1)` times that of {lean}`f n`. -/
theorem eLpNorm_iSupAbs_Iic_le_of_submartingale (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, Submartingale (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j ≤ n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (f n) (ENNReal.ofReal p) μ :=
  eLpNorm_iSupAbs_Iic_le hf
    (fun t j _ ↦ measurable_eNorm.comp ((hu t).stronglyAdapted j).measurable)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (hnn t j hj) hs) htb hp

/-- *Doob's $`L^{\infty}` inequality in $`L^{\infty}(\Omega; \ell^{\infty})` for submartingale
coordinates.* In the setting of {name}`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le_of_submartingale`,
the coordinatewise running maximum $`\omega \mapsto (t \mapsto \sup_{j \le n} |f(j, \omega, t)|)`
has $`L^{\infty}(\Omega; \ell^{\infty}(T))` norm at most that of {lean}`f n`. -/
theorem eLpNorm_top_iSupAbs_Iic_le_of_submartingale
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, Submartingale (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j ≤ n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) :
    eLpNorm (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) ∞ μ ≤ eLpNorm (f n) ∞ μ :=
  eLpNorm_top_iSupAbs_Iic_le hf
    (fun t j _ ↦ measurable_eNorm.comp ((hu t).stronglyAdapted j).measurable)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (hnn t j hj) hs) htb

/-- *The coordinatewise running maximum lies in $`L^p(\Omega; \ell^{\infty})` for submartingale
coordinates.* In the setting of {name}`TauCeti.BoundedFn.eLpNorm_iSupAbs_Iic_le_of_submartingale`,
if {lean}`f n` lies in the Bochner space $`L^p(\Omega; \ell^{\infty}(T))` for some
$`1 < p \le \infty`, then so does the coordinatewise running maximum
$`\omega \mapsto (t \mapsto \sup_{j \le n} |f(j, \omega, t)|)`. -/
theorem memLp_iSupAbs_Iic_of_submartingale (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ)
    (hu : ∀ t, Submartingale (fun j ω ↦ f j ω t) ℱ μ)
    (hnn : ∀ t, ∀ j ≤ n, 0 ≤ᵐ[μ] fun ω ↦ f j ω t)
    (htb : ∀ᵐ ω ∂μ, TotallyBounded (range fun j : Iic n ↦ f j ω)) {p : ℝ≥0∞} (hp : 1 < p)
    (hfn : MemLp (f n) p μ) : MemLp (fun ω ↦ iSupAbs fun j : Iic n ↦ f j ω) p μ :=
  memLp_iSupAbs_Iic hf (fun t j _ ↦ measurable_eNorm.comp ((hu t).stronglyAdapted j).measurable)
    (fun t j hj _ hs ↦ (hu t).setLIntegral_eNorm_le hj (hnn t j hj) hs) htb hp hfn

end TauCeti.BoundedFn
