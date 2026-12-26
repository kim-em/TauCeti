/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.Valuation.AddValuation
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Topology.Algebra.Valued.Nonarchimedean
import scripts.DocRoles

set_option doc.verso true

/-!
# The real order valuation on Laurent series

For a domain $`R`, the order of vanishing $`\operatorname{ord}` = {name}`HahnSeries.orderTop` on
$`R(\!(X)\!)`, with $`\operatorname{ord}(0) = \top` and $`\operatorname{ord}(X) = 1`, becomes a real
additive valuation {forward}`LaurentSeries.realAddVal` of $`R` after the inclusion
$`\mathbb{Z} \to \mathbb{R}`. Real values are what the general Newton-polygon API expects of
coefficient heights, so this lets it apply to polynomials over $`R(\!(X)\!)`.

## Main definitions

* {forward}`LaurentSeries.realAddVal` of $`R`: the real additive valuation $`\operatorname{ord}` on
  $`R(\!(X)\!)`.
* {forward}`LaurentSeries.embReal` of $`R`: $`R(\!(X)\!)` read in the Hahn series with real
  exponents.

## Main results

* {forward}`LaurentSeries.realAddVal_apply`: $`\operatorname{realAddVal}(R, f)` is
  {name}`HahnSeries.orderTop` of $`f` cast to the reals.
* {forward}`LaurentSeries.realAddVal_eq_top_iff`: only zero has infinite valuation.
* {forward}`LaurentSeries.realAddVal_le_of_coeff_ne_zero`: a nonzero coefficient at $`k` bounds the
  valuation by $`k`.
* {forward}`LaurentSeries.realAddVal_expand`: the ramification $`X \mapsto X^d` multiplies the
  valuation by $`d`.
* {forward}`LaurentSeries.isSeqComplete_realAddVal`: sequential completeness of $`k(\!(X)\!)` with
  respect to {forward}`LaurentSeries.realAddVal` of $`k`.

The valuation can also be read in the Hahn series with real exponents, through the embedding
{forward}`LaurentSeries.embReal` of $`R`, which is {name}`HahnSeries.embDomainRingHom` along
$`\mathbb{Z} \to \mathbb{R}`: $`\operatorname{realAddVal}(R, f)` is the order of the image of $`f`
({forward}`LaurentSeries.realAddVal_eq_orderTop_embReal`), and it is at least $`s` exactly when
every real exponent of that image is
({forward}`LaurentSeries.le_realAddVal_iff_forall_mem_support`).
{forward}`LaurentSeries.coeff_embReal_intCast` reads its coefficients at integers, and
{forward}`LaurentSeries.coeff_embReal_of_notMem_range` says they vanish elsewhere.
-/

public section

open HahnSeries
open scoped LaurentSeries

namespace LaurentSeries

section embReal

variable (R : Type*) [NonAssocSemiring R]

/-- A Laurent series read in the Hahn series with real exponents: the embedding
{name}`HahnSeries.embDomainRingHom` along the inclusion $`\mathbb{Z} \to \mathbb{R}`. -/
noncomputable def embReal : R⸨X⸩ →+* HahnSeries ℝ R :=
  embDomainRingHom (Int.castAddHom ℝ) Int.cast_injective (fun _ _ => Int.cast_le)

variable {R}

/-- {lean}`embReal R` is {name}`HahnSeries.embDomain` along $`\mathbb{Z} \to \mathbb{R}`, as an
order embedding. -/
theorem embReal_apply (f : R⸨X⸩) :
    embReal R f = embDomain ⟨⟨Int.castAddHom ℝ, Int.cast_injective⟩, Int.cast_le⟩ f :=
  -- The ring homomorphism `HahnSeries.embDomainRingHom` has this `embDomain` as its underlying
  -- function.
  embDomainRingHom_apply _ _ _ f

/-- Read in the Hahn series with real exponents, a Laurent series has its coefficients at the
integers. -/
@[simp]
theorem coeff_embReal_intCast (f : R⸨X⸩) (k : ℤ) : (embReal R f).coeff (k : ℝ) = f.coeff k := by
  rw [embReal_apply]
  -- The order embedding `ℤ ↪o ℝ` above sends `k` to `(k : ℝ)` by definition.
  exact embDomain_coeff (a := k)

/-- Read in the Hahn series with real exponents, a Laurent series has zero coefficients away from
the integers. -/
theorem coeff_embReal_of_notMem_range {f : R⸨X⸩} {r : ℝ} (hr : r ∉ Set.range ((↑) : ℤ → ℝ)) :
    (embReal R f).coeff r = 0 := by
  rw [embReal_apply]
  -- The order embedding `ℤ ↪o ℝ` above coerces to `Int.cast` by definition.
  exact embDomain_of_notMem_range hr

end embReal

variable (R : Type*) [Ring R] [IsDomain R]

/-- The order of vanishing $`\operatorname{ord}` = {name}`orderTop` on {lean}`R⸨X⸩` as a real
additive valuation: a nonzero Laurent series of order $`n` has valuation $`n`, and zero has
valuation {lean}`(⊤ : WithTop ℝ)`. -/
noncomputable def realAddVal : AddValuation R⸨X⸩ (WithTop ℝ) :=
  (HahnSeries.addVal ℤ R).map
    { (Int.castAddHom ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h => Int.cast_le.mpr h }
    rfl

variable {R}

/-- The real valuation of a Laurent series is its order, cast to the reals. -/
@[simp]
theorem realAddVal_apply (f : R⸨X⸩) :
    realAddVal R f = f.orderTop.map ((↑) : ℤ → ℝ) := by
  rw [← HahnSeries.addVal_apply (Γ := ℤ)]
  -- By construction, `realAddVal R` is `HahnSeries.addVal ℤ R` followed by `WithTop.map`.
  rfl

/-- The real valuation of a nonzero Laurent series is its order. -/
theorem realAddVal_of_ne_zero {f : R⸨X⸩} (hf : f ≠ 0) :
    realAddVal R f = ((f.order : ℝ) : WithTop ℝ) := by
  rw [realAddVal_apply, ← order_eq_orderTop_of_ne_zero hf, WithTop.map_coe]

/-- Only the zero Laurent series has infinite valuation. -/
theorem realAddVal_eq_top_iff {f : R⸨X⸩} : realAddVal R f = ⊤ ↔ f = 0 := by
  simp

/-- The monomial $`r X^n`, for $`r \ne 0`, has valuation {lean}`n`; in particular $`X` has valuation
one. -/
theorem realAddVal_single (n : ℤ) {r : R} (hr : r ≠ 0) :
    realAddVal R (single n r) = ((n : ℝ) : WithTop ℝ) := by
  rw [realAddVal_apply, orderTop_single hr, WithTop.map_coe]

/-- A Laurent series with a nonzero coefficient at {lean}`k` has valuation at most {lean}`k`. -/
theorem realAddVal_le_of_coeff_ne_zero {f : R⸨X⸩} {k : ℤ} (hk : f.coeff k ≠ 0) :
    realAddVal R f ≤ ((k : ℝ) : WithTop ℝ) := by
  rw [realAddVal_of_ne_zero (ne_zero_of_coeff_ne_zero hk), WithTop.coe_le_coe, Int.cast_le]
  exact order_le_of_coeff_ne_zero hk

/-- The real valuation of a Laurent series is the order of the series read in the Hahn series with
real exponents. -/
theorem realAddVal_eq_orderTop_embReal (f : R⸨X⸩) : realAddVal R f = (embReal R f).orderTop := by
  rw [realAddVal_apply, embReal_apply, orderTop_embDomain]
  -- The order embedding `ℤ ↪o ℝ` above coerces to `Int.cast` by definition.
  rfl

/-- A Laurent series whose reading in the Hahn series with real exponents has a nonzero coefficient
at {lean}`r` has valuation at most {lean}`r`. -/
theorem realAddVal_le_of_coeff_embReal_ne_zero {f : R⸨X⸩} {r : ℝ}
    (hr : (embReal R f).coeff r ≠ 0) : realAddVal R f ≤ (r : WithTop ℝ) := by
  rw [realAddVal_eq_orderTop_embReal]
  exact orderTop_le_of_coeff_ne_zero hr

/-- The real valuation of a Laurent series is at least {lean}`s` exactly when every exponent of the
series, read in the Hahn series with real exponents, is at least {lean}`s`. -/
theorem le_realAddVal_iff_forall_mem_support {f : R⸨X⸩} {s : ℝ} :
    (s : WithTop ℝ) ≤ realAddVal R f ↔
      ∀ r ∈ (embReal R f).support, s ≤ r := by
  refine ⟨fun h r hr => WithTop.coe_le_coe.mp
    (h.trans (realAddVal_le_of_coeff_embReal_ne_zero hr)), fun h => ?_⟩
  rw [realAddVal_eq_orderTop_embReal, le_orderTop_iff_forall]
  exact fun r hr => by_contra fun hne => (WithTop.coe_lt_coe.mp hr).not_ge (h r hne)

/-- The ramification $`X \mapsto X^d` multiplies the valuation by {lean}`d`. -/
theorem realAddVal_expand {R : Type*} [CommRing R] [IsDomain R] (d : ℕ+) (f : R⸨X⸩) :
    realAddVal R (expand R d f) = (realAddVal R f).map ((d : ℝ) * ·) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [realAddVal_of_ne_zero hf, realAddVal_of_ne_zero
    ((map_ne_zero_iff _ (expand_injective d)).mpr hf), order_expand, WithTop.map_coe]
  norm_cast

/-- Formal Laurent series over a field are sequentially complete with respect to
{name}`LaurentSeries.realAddVal`. -/
theorem isSeqComplete_realAddVal (k : Type*) [Field k] :
    (realAddVal k).IsSeqComplete := by
  rw [AddValuation.isSeqComplete_iff]
  intro u hu
  have hdiff : Filter.Tendsto (fun n ↦ u (n + 1) - u n) Filter.atTop (nhds 0) :=
    (TauCeti.tendsto_laurentSeries_iff_orderTop_sub _ 0).mpr fun D ↦ by
      obtain ⟨N, hN⟩ := hu D
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [sub_zero]
      by_cases h0 : u (n + 1) - u n = 0
      · simp [h0]
      simpa [realAddVal_of_ne_zero h0, ← order_eq_orderTop_of_ne_zero h0] using hN n hn
  have hcauchy : CauchySeq u := NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero hdiff
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, fun M ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((TauCeti.tendsto_laurentSeries_iff_orderTop_sub u x).mp hx ⌈M⌉)
  refine ⟨N, fun n hn ↦ ?_⟩
  by_cases h0 : x - u n = 0
  · simp [h0]
  have h := hN n hn
  rw [← neg_sub x (u n), orderTop_neg, ← order_eq_orderTop_of_ne_zero h0,
    WithTop.coe_le_coe] at h
  rw [realAddVal_of_ne_zero h0, WithTop.coe_le_coe]
  exact le_trans (Int.le_ceil M) (Int.cast_le.mpr h)

end LaurentSeries
