/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.RingTheory.Valuation.AbsoluteValue
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
-- Proof-only: a uniformiser of `𝒪[K]` has norm less than one.
import Mathlib.Topology.Algebra.Valued.LocallyCompact
-- Proof-only: a topologically nilpotent element of a normed field has norm less than one.
import TauCeti.Analysis.Normed.Ring.UnitBall
-- Proof-only: integers of a field form a domain, and powers of `ϖ` clear denominators.
import TauCeti.RingTheory.Valuation.Integers
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic completeness of the ring of integers of a complete nonarchimedean field

Let $`K` be a complete nonarchimedean normed field and let $`O` be its ring of integers, in the
sense that $`O` is a ring of integers ({name}`Valuation.Integers`) for the valuation
{name}`NormedField.valuation` given by the norm. Divisibility in $`O` is governed by the norm:
$`\varpi^n` divides $`x` exactly when $`\|x\| \le \|\varpi\|^n`. Consequently, if
$`0 < \|\varpi\| < 1`, the $`\varpi`-adic filtration of $`O` is cofinal with the balls about zero;
and whenever $`\|\varpi\| < 1` (including $`\varpi = 0`), $`O` is $`\varpi`-adically complete and
Hausdorff. Likewise any two pseudouniformisers, nonzero elements of norm less than one, each divide
a power of the other, so the $`\varpi`-adic topology does not depend on the choice of
pseudouniformiser $`\varpi`.

When the maximal ideal of $`O` is principal, for instance when $`O` is a discrete valuation ring,
its generators have norm less than one, so $`O` is complete for its maximal ideal. In particular the
valuation ring $`\mathcal{O}[K]`, the {name}`Valuation.integer` of {name}`NormedField.valuation`,
of a complete discretely valued field carries an {name}`IsAdicComplete` instance for its maximal
ideal, which is the hypothesis of the ideal-adic Weierstrass preparation theorem over a complete
discrete valuation ring.

For a complete perfect nonarchimedean field $`F` of characteristic $`p` with pseudouniformiser
$`\varpi`, this is the completeness input for the ring of integers $`\mathcal{O}_F` required to make
the Witt vectors $`A_{\mathrm{inf}} = W(\mathcal{O}_F)` complete for their $`(p, [\varpi])`-adic
topology.

## Main results

* {forward}`TauCeti.NormedField.v_eq_valuation`: the valuations {name}`Valued.v` and
  {name}`NormedField.valuation` agree on every $`x` for any ultrametric normed field $`K`, without
  requiring the norm to be nontrivial.
* {forward}`Valuation.Integers.norm_algebraMap_le_one` and
  {forward}`Valuation.Integers.norm_algebraMap_lt_one_iff`: $`O` maps into the closed unit ball, and
  its nonunits are exactly the elements of norm less than one.
* {forward}`Valuation.Integers.mem_span_singleton_pow_iff_norm_le`: $`x \in (\varpi)^n` exactly when
  $`\|x\| \le \|\varpi\|^n`.
* {forward}`Valuation.Integers.exists_algebraMap_eq_of_norm_le_one` and
  {forward}`Valuation.Integers.isLocalization_powers`: the closed unit ball of $`K` is the image of
  $`O`, and $`K` is the localization of $`O` at the powers of any $`\varpi` with
  $`0 < \|\varpi\| < 1`.
* {forward}`Valuation.Integers.radical_span_singleton_eq_of_norm_lt_one`: any two
  pseudouniformisers, nonzero elements of norm less than one, generate ideals with the same radical.
* {forward}`Valuation.Integers.isAdicComplete_span_singleton`: if $`\|\varpi\| < 1`, then $`O` is
  $`\varpi`-adically complete.
* {forward}`Valued.integer.isAdicComplete_maximalIdeal`: if $`K` is complete and $`\mathcal{O}[K]`
  is a discrete valuation ring, then $`\mathcal{O}[K]` is complete for its maximal ideal, hence a
  Henselian local ring through
  {name (scope := "TauCeti.RingTheory.Henselian.Basic")}`TauCeti.IsAdicComplete.henselianLocalRing`.
* {forward}`Valuation.Integers.isAdicComplete_maximalIdeal`: if the maximal ideal of $`O` is
  principal, then $`O` is complete for its maximal ideal.
* {forward}`Valued.integer.fact_not_isUnit_natCast`, {forward}`Valued.integer.norm_natCast_lt_one`
  and {forward}`Valued.integer.isAdicComplete_span_natCast`: if $`p` is topologically nilpotent in
  $`K`, then $`p` is not a unit of $`\mathcal{O}[K]`; if $`p` is not a unit of $`\mathcal{O}[K]`,
  then $`\|p\| < 1`, and $`\mathcal{O}[K]` is $`p`-adically complete when $`K` is complete. These
  make available Mathlib's tilt, the
  {name (scope := "Mathlib.RingTheory.Perfection")}`PreTilt`
  of $`\mathcal{O}[K]` at $`p`, and its untilt.
* {forward}`NormedField.fact_valuation_natCast_ne_one`: if $`p` is not a unit of $`\mathcal{O}[K]`,
  then {name}`NormedField.valuation` does not take the value one at $`p`, the hypothesis of
  Mathlib's tilt of $`K` along {name}`NormedField.valuation`,
  {name (scope := "Mathlib.RingTheory.Perfection")}`Tilt`

## Absolute values

* {forward}`NormedField.toValuation_toAbsoluteValue`: {name}`NormedField.valuation` is the valuation
  {name}`AbsoluteValue.toValuation` attached to the norm, viewed as a nonarchimedean absolute value.
* {forward}`Valuation.isNonarchimedean_absoluteValue`: Mathlib's absolute value
  {name}`Valuation.absoluteValue` of a valuation of rank at most one is nonarchimedean.
* {forward}`Valuation.norm_le_norm_iff`, {forward}`Valuation.norm_mul`,
  {forward}`Valuation.norm_one`, {forward}`Valuation.norm_pos_iff` and
  {forward}`Valuation.norm_eq_zero_iff`: Mathlib's norm {name}`Valuation.norm` of a valuation of
  rank at most one reflects the order of the valuation, is multiplicative, and vanishes exactly
  where the valuation does.
-/

public section

open Filter

section NormedField

open scoped NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- On an ultrametric normed field {lean}`K` equipped with {name}`NormedField.toValued`,
{name}`Valued.v` agrees with {name}`NormedField.valuation`, without requiring the norm to be
nontrivial (generalizing Mathlib's {name}`NormedField.v_eq_valuation`). -/
@[simp]
theorem TauCeti.NormedField.v_eq_valuation (x : K) : Valued.v x = NormedField.valuation x := rfl

end NormedField

namespace Valuation.Integers

variable {K O : Type*} [NormedField K] [IsUltrametricDist K] [CommRing O] [Algebra O K]

/-- Elements of the ring of integers of a nonarchimedean normed field have norm at most one. -/
theorem norm_algebraMap_le_one (hv : (NormedField.valuation (K := K)).Integers O) (x : O) :
    ‖algebraMap O K x‖ ≤ 1 := by
  simpa [← NNReal.coe_le_one] using hv.map_le_one x

/-- An element of the ring of integers of a nonarchimedean normed field has norm less than one
exactly when it is not a unit. -/
theorem norm_algebraMap_lt_one_iff (hv : (NormedField.valuation (K := K)).Integers O) {x : O} :
    ‖algebraMap O K x‖ < 1 ↔ ¬IsUnit x := by
  rw [hv.isUnit_iff_valuation_eq_one, NormedField.valuation_apply, ← NNReal.coe_eq_one,
    coe_nnNorm]
  exact ⟨ne_of_lt, (hv.norm_algebraMap_le_one x).lt_of_ne⟩

/-- In the ring of integers of a nonarchimedean normed field, {lean}`x` lies in $`(\varpi)^n`
exactly when $`\|x\| \le \|\varpi\|^n`. -/
theorem mem_span_singleton_pow_iff_norm_le (hv : (NormedField.valuation (K := K)).Integers O)
    {ϖ x : O} {n : ℕ} :
    x ∈ Ideal.span {ϖ} ^ n ↔ ‖algebraMap O K x‖ ≤ ‖algebraMap O K ϖ‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hv.dvd_iff_le, ← NNReal.coe_le_coe]
  simp

/-- A nonzero element of the ring of integers of a nonarchimedean normed field has positive
norm. -/
theorem norm_algebraMap_pos (hv : (NormedField.valuation (K := K)).Integers O) {x : O}
    (hx : x ≠ 0) : 0 < ‖algebraMap O K x‖ :=
  norm_pos_iff.2 ((map_ne_zero_iff _ hv.hom_inj).2 hx)

/-- The elements of norm at most one of a nonarchimedean normed field are the images of its
integers. -/
theorem exists_algebraMap_eq_of_norm_le_one (hv : (NormedField.valuation (K := K)).Integers O)
    {x : K} (hx : ‖x‖ ≤ 1) : ∃ r : O, algebraMap O K r = x :=
  hv.exists_of_le_one (by simpa [NormedField.valuation_apply, ← NNReal.coe_le_coe] using hx)

/-- A nonarchimedean normed field is the localization of its integers at the powers of an element
{lean}`ϖ` with $`0 < \|\varpi\| < 1`. -/
theorem isLocalization_powers (hv : (NormedField.valuation (K := K)).Integers O) {ϖ : O}
    (hϖ : ϖ ≠ 0) (hϖ₁ : ‖algebraMap O K ϖ‖ < 1) : IsLocalization (Submonoid.powers ϖ) K where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (pow_ne_zero n ((map_ne_zero_iff _ hv.hom_inj).2 hϖ)).isUnit
  surj z := by
    obtain ⟨n, hn⟩ := (NormedField.valuation.eventually_pow_mul_mem_integer (π := algebraMap O K ϖ)
      (by simpa [NormedField.valuation_apply, ← NNReal.coe_lt_coe] using hϖ₁) z).exists
    obtain ⟨r, hr⟩ := hv.exists_of_le_one hn
    exact ⟨(r, ⟨ϖ ^ n, n, rfl⟩), by rw [hr, map_pow, mul_comm]⟩
  exists_of_eq h := ⟨1, by simp [hv.hom_inj h]⟩

/-- The powers of a nonzero element of the ring of integers of a nonarchimedean normed field are
non-zero-divisors. -/
theorem powers_le_nonZeroDivisors (hv : (NormedField.valuation (K := K)).Integers O) {ϖ : O}
    (hϖ : ϖ ≠ 0) : Submonoid.powers ϖ ≤ nonZeroDivisors O :=
  haveI := hv.isDomain
  powers_le_nonZeroDivisors_of_noZeroDivisors hϖ

/-- In the ring of integers of a nonarchimedean normed field, an element {lean}`ϖ` of norm less than
one lies in the radical of the principal ideal generated by any nonzero {lean}`ϖ'`: some power of
{lean}`ϖ` has norm at most $`\|\varpi'\|`, so is divisible by {lean}`ϖ'`. -/
theorem mem_radical_span_singleton_of_norm_lt_one
    (hv : (NormedField.valuation (K := K)).Integers O) {ϖ ϖ' : O}
    (hϖ : ‖algebraMap O K ϖ‖ < 1) (hϖ' : ϖ' ≠ 0) : ϖ ∈ (Ideal.span {ϖ'}).radical := by
  have hpos : 0 < ‖algebraMap O K ϖ'‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ hv.hom_inj).mpr hϖ')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hϖ
  exact ⟨n, Ideal.mem_span_singleton.mpr <| hv.dvd_iff_le.mpr <| by
    simpa [← NNReal.coe_le_coe] using hn.le⟩

/-- *Pseudouniformisers generate ideals with the same radical.* In the ring of integers of a
nonarchimedean normed field, two nonzero elements of norm less than one each divide a power of the
other. -/
theorem radical_span_singleton_eq_of_norm_lt_one
    (hv : (NormedField.valuation (K := K)).Integers O) {ϖ ϖ' : O} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖algebraMap O K ϖ‖ < 1) (hϖ'0 : ϖ' ≠ 0) (hϖ' : ‖algebraMap O K ϖ'‖ < 1) :
    (Ideal.span {ϖ}).radical = (Ideal.span {ϖ'}).radical :=
  le_antisymm
    (Ideal.radical_le_radical_iff.mpr <| (Ideal.span_singleton_le_iff_mem _).mpr <|
      hv.mem_radical_span_singleton_of_norm_lt_one hϖ hϖ'0)
    (Ideal.radical_le_radical_iff.mpr <| (Ideal.span_singleton_le_iff_mem _).mpr <|
      hv.mem_radical_span_singleton_of_norm_lt_one hϖ' hϖ0)

variable [CompleteSpace K]

/-- *The ring of integers of a complete nonarchimedean field is {lean}`ϖ`-adically complete* for
every {lean}`ϖ` of norm less than one. -/
theorem isAdicComplete_span_singleton (hv : (NormedField.valuation (K := K)).Integers O)
    {ϖ : O} (hϖ : ‖algebraMap O K ϖ‖ < 1) : IsAdicComplete (Ideal.span {ϖ}) O := by
  have hhaus : IsHausdorff (Ideal.span {ϖ}) O := by
    refine ⟨fun x hx ↦ hv.hom_inj ?_⟩
    -- An element of every `(ϖ) ^ n` has norm at most `‖ϖ‖ ^ n` for all `n`, hence norm zero.
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.zero, hv.mem_span_singleton_pow_iff_norm_le]
      at hx
    rw [map_zero, ← norm_le_zero_iff]
    exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (_root_.norm_nonneg _) hϖ) hx
  have hprec : IsPrecomplete (Ideal.span {ϖ}) O := by
    refine ⟨fun f hf ↦ ?_⟩
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem,
      hv.mem_span_singleton_pow_iff_norm_le] at hf ⊢
    replace hf {m n : ℕ} (h : m ≤ n) :
        dist (algebraMap O K (f m)) (algebraMap O K (f n)) ≤ ‖algebraMap O K ϖ‖ ^ m := by
      simpa [dist_eq_norm] using hf h
    -- The images of `f n` in `K` form a Cauchy sequence, converging to some `L`.
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete <|
      cauchySeq_of_le_geometric _ 1 hϖ fun n ↦ by simpa using hf n.le_succ
    -- Each `f m` lies within `‖ϖ‖ ^ m` of the limit, since all later terms do.
    have hdist (m : ℕ) : dist (algebraMap O K (f m)) L ≤ ‖algebraMap O K ϖ‖ ^ m :=
      le_of_tendsto (tendsto_const_nhds.dist hL) (eventually_atTop.2 ⟨m, fun _ hn ↦ hf hn⟩)
    -- As a limit of elements of norm at most one, `L` is the image of some `l : O`.
    have hL1 : NormedField.valuation L ≤ 1 := by
      rw [NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
      exact le_of_tendsto' hL.norm fun n ↦ by
        simpa [← NNReal.coe_le_one] using hv.map_le_one (f n)
    obtain ⟨l, rfl⟩ := hv.exists_of_le_one hL1
    exact ⟨l, fun n ↦ by simpa [dist_eq_norm] using hdist n⟩
  exact {}

/-- *The ring of integers of a complete nonarchimedean field is complete for a principal maximal
ideal.* This applies in particular when {lean}`O` is a discrete valuation ring. -/
theorem isAdicComplete_maximalIdeal [IsLocalRing O]
    (hv : (NormedField.valuation (K := K)).Integers O)
    (h : (IsLocalRing.maximalIdeal O).IsPrincipal) :
    IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
  -- A generator of the maximal ideal is not a unit, so it has norm less than one.
  rw [← Ideal.span_singleton_generator (IsLocalRing.maximalIdeal O)]
  exact hv.isAdicComplete_span_singleton <| hv.norm_algebraMap_lt_one_iff.2 <|
    (IsLocalRing.mem_maximalIdeal _).1 (Submodule.IsPrincipal.generator_mem _)

end Valuation.Integers

namespace Valued.integer

open scoped NormedField

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing 𝒪[K]]

/-- If {lean}`K` is a complete nonarchimedean field whose ring of integers $`\mathcal{O}[K]` is a
discrete valuation ring, then $`\mathcal{O}[K]` is complete for its maximal ideal: the maximal ideal
is generated by a uniformiser, which has norm less than one. In particular $`\mathcal{O}[K]` is a
Henselian local ring, through
{name (scope := "TauCeti.RingTheory.Henselian.Basic")}`TauCeti.IsAdicComplete.henselianLocalRing`.
-/
instance isAdicComplete_maximalIdeal : IsAdicComplete (IsLocalRing.maximalIdeal 𝒪[K]) 𝒪[K] := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [hϖ.maximalIdeal_eq]
  exact (Valuation.integer.integers (NormedField.valuation (K := K))
    ).isAdicComplete_span_singleton (norm_irreducible_lt_one hϖ)

end Valued.integer

/-- The valuation ring of a complete nonarchimedean field is complete for its maximal ideal when it
is a discrete valuation ring. -/
instance Valuation.integer.isAdicComplete_maximalIdeal {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    [IsDiscreteValuationRing (NormedField.valuation (K := K)).integer] :
    IsAdicComplete (IsLocalRing.maximalIdeal (NormedField.valuation (K := K)).integer)
      (NormedField.valuation (K := K)).integer :=
  (Valuation.integer.integers _).isAdicComplete_maximalIdeal (IsPrincipalIdealRing.principal _)

namespace Valued.integer

open scoped NormedField

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- If {lean}`p` is topologically nilpotent in the nonarchimedean field {lean}`K`, then {lean}`p` is
not a unit of $`\mathcal{O}[K]`, as $`\|p\| < 1`; so for a prime {lean}`p` Mathlib's tilt
{name (scope := "Mathlib.RingTheory.Perfection")}`PreTilt`
of $`\mathcal{O}[K]` at {lean}`p` is a ring of characteristic {lean}`p`. -/
instance fact_not_isUnit_natCast [hp : Fact (IsTopologicallyNilpotent (p : K))] :
    Fact ¬IsUnit (p : 𝒪[K]) :=
  ⟨(Valuation.integer.integers (NormedField.valuation (K := K))).norm_algebraMap_lt_one_iff.mp <| by
    simpa using (TauCeti.isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul
      fun x n _ ↦ norm_pow x n).mp hp.out⟩

/-- If {lean}`p` is not a unit of the valuation ring $`\mathcal{O}[K]` of the nonarchimedean field
{lean}`K`, then $`\|p\| < 1`. -/
theorem norm_natCast_lt_one [h : Fact ¬IsUnit (p : 𝒪[K])] : ‖(p : K)‖ < 1 := by
  simpa using
    (Valuation.integer.integers (NormedField.valuation (K := K))).norm_algebraMap_lt_one_iff.2 h.out

/-- If {lean}`p` is not a unit of the valuation ring $`\mathcal{O}[K]` of the nonarchimedean field
{lean}`K`, then $`\|p\| < 1`, so {lean}`p` does not have valuation one; this is the hypothesis of
Mathlib's tilt of {lean}`K` along {name}`NormedField.valuation`,
{name (scope := "Mathlib.RingTheory.Perfection")}`Tilt`
-/
instance _root_.NormedField.fact_valuation_natCast_ne_one [Fact ¬IsUnit (p : 𝒪[K])] :
    Fact (NormedField.valuation (p : K) ≠ 1) :=
  ⟨fun h ↦ (norm_natCast_lt_one (p := p) (K := K)).ne <| by
    simpa using congrArg ((↑) : NNReal → ℝ) h⟩

/-- If {lean}`K` is complete and {lean}`p` is not a unit of $`\mathcal{O}[K]`, then
$`\mathcal{O}[K]` is {lean}`p`-adically complete, as $`\|p\| < 1`; so for a prime {lean}`p` the
untilt, from
{name (scope := "Mathlib.RingTheory.Perfection")}`PreTilt`
of $`\mathcal{O}[K]` at {lean}`p` to $`\mathcal{O}[K]`, is defined. -/
instance isAdicComplete_span_natCast [CompleteSpace K] [Fact ¬IsUnit (p : 𝒪[K])] :
    IsAdicComplete (Ideal.span {(p : 𝒪[K])}) 𝒪[K] :=
  (Valuation.integer.integers (NormedField.valuation (K := K))).isAdicComplete_span_singleton <| by
    simpa using norm_natCast_lt_one (p := p) (K := K)

end Valued.integer

namespace NormedField

open scoped NNReal

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- Mathlib's valuation of a nonarchimedean normed field is the valuation attached to its norm. -/
theorem toValuation_toAbsoluteValue :
    (toAbsoluteValue K).toValuation (isNonarchimedean_toAbsoluteValue K) = valuation :=
  Valuation.ext fun x ↦ NNReal.eq (by simp [NormedField.valuation_apply])

end NormedField

/-- Mathlib's absolute value of a valuation of rank at most one is nonarchimedean. -/
theorem Valuation.isNonarchimedean_absoluteValue {K Γ₀ : Type*} [DivisionRing K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [RankLeOne v] :
    IsNonarchimedean v.absoluteValue := fun x y ↦ by
  simpa using v.norm_add_le x y

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)
  [RankLeOne v]

/-- The norm attached to a valuation of rank at most one reflects the order of the valuation. -/
theorem norm_le_norm_iff {x y : R} : v.norm x ≤ v.norm y ↔ v x ≤ v y := by
  rw [norm_def, norm_def, NNReal.coe_le_coe, (RankLeOne.strictMono' (v := v)).le_iff_le,
    restrict_le_iff]

/-- The norm attached to a valuation of rank at most one is multiplicative. -/
@[simp]
theorem norm_mul (x y : R) : v.norm (x * y) = v.norm x * v.norm y := by
  simp [norm_def]

/-- The norm attached to a valuation of rank at most one takes the value one at one. -/
@[simp]
theorem norm_one : v.norm 1 = 1 := by
  simp [norm_def]

/-- The norm attached to a valuation of rank at most one is positive exactly where the valuation
is nonzero. -/
theorem norm_pos_iff {x : R} : 0 < v.norm x ↔ v x ≠ 0 :=
  v.norm_pos_iff_valuation_pos.trans pos_iff_ne_zero

/-- The norm attached to a valuation of rank at most one vanishes exactly where the valuation
does. -/
@[simp]
theorem norm_eq_zero_iff {x : R} : v.norm x = 0 ↔ v x = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← v.norm_pos_iff, (v.norm_nonneg x).lt_iff_ne']

end Valuation
