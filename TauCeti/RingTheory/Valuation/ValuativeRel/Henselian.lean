/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.RingTheory.Valuation.ValuativeRel.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Automatic valuation compatibility for Henselian valued fields

Let $`K` be a Henselian valued field with nontrivial valuation
({name}`HenselianRing` $`\mathcal{O}_v[K]` $`\mathcal{m}_v[K]` and
{name}`ValuativeRel.IsNontrivial` $`K`, where $`\mathcal{O}_v[K]` is
{name}`Valuation.integer` of {name (full := ValuativeRel.valuation)}`valuation` $`K` and
$`\mathcal{m}_v[K]` is {name}`IsLocalRing.maximalIdeal` of $`\mathcal{O}_v[K]`) and let $`R` be a
ring carrying a discrete archimedean valuative relation ({name}`ValuativeRel.IsDiscrete` $`R` and
{name}`MulArchimedean` ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`R`),
where {name}`MulArchimedean` ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero`
$`R`) holds in particular whenever {name}`ValuativeRel.IsRankLeOne` $`R` holds). Every ring
homomorphism $`f` from $`K` to $`R` (a {name}`RingHom`) sends $`\mathcal{O}_v[K]` into the subring
of elements of valuation at most 1, {name}`Valuation.integer` of
{name (full := ValuativeRel.valuation)}`valuation` $`R`: for any $`m \in \mathcal{m}_v[K]`, Hensel's
lemma ({name}`TauCeti.HenselianRing.exists_le_pow_eq_one_add`) extracts $`k`-th roots of $`1 + m` in
$`\mathcal{O}_v[K]` for arbitrarily large $`k : \mathbb{N}`, so divisibility rigidity in $`R`
({name}`ValuativeRel.valuation_eq_one_of_forall_exists_le_pow_eq`) forces
$`\operatorname{valuation}(R, f(1 + m)) = 1` and hence $`\operatorname{valuation}(R, f(m)) \le 1` by
ultrametricity. Multiplying any $`x \in \mathcal{O}_v[K]` by a nonzero element
$`m \in \mathcal{m}_v[K]` gives $`x^n \cdot m \in \mathcal{m}_v[K]` for every $`n : \mathbb{N}`, so
the archimedean property of {name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero`
$`R` forces $`\operatorname{valuation}(R, f(x)) \le 1`.

When {name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`K` is also archimedean
({name}`MulArchimedean` ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero`
$`K`)), the pullback {name}`Valuation.comap` $`f` of
{name (full := ValuativeRel.valuation)}`valuation` $`R` is either trivial or equivalent to
$`\operatorname{valuation}(K)`. Consequently, every integral $`K`-algebra $`R` carrying a nontrivial
discrete archimedean valuative relation is automatically a {name}`ValuativeExtension` of $`K`
({forward}`ValuativeExtension.of_isIntegral`). For nonarchimedean local fields $`K` and $`R`, the
nonarchimedean local field class and
{name (scope := "TauCeti.NumberTheory.LocalField.Henselian")}`TauCeti.henselianLocalRing_integer`
supply these hypotheses automatically.

## Main results

* {forward}`RingHom.valuation_map_le_one_of_valuation_lt_one`: for a Henselian valued field $`K` and
  a discrete archimedean valued ring $`R`, $`f` from $`K` to $`R` (a {name}`RingHom`) sends elements
  of valuation strictly less than $`1` in $`K` to elements of valuation at most $`1` in $`R`.
* {forward}`RingHom.valuation_map_le_one_of_valuation_le_one`: when the valuation on $`K` is also
  nontrivial ({name}`ValuativeRel.IsNontrivial` $`K`), $`f` from $`K` to $`R` (a {name}`RingHom`)
  sends elements of valuation at most $`1` in $`K` to elements of valuation at most $`1` in $`R`.
* {forward}`RingHom.valuation_map_eq_one_of_valuation_eq_one`: under the same hypotheses, $`f` from
  $`K` to $`R` (a {name}`RingHom`) sends elements of valuation $`1` in $`K` to elements of valuation
  $`1` in $`R`.
* {forward}`RingHom.isEquiv_comap_valuation_iff_isNontrivial`: when the valuation on $`K` is
  nontrivial ({name}`ValuativeRel.IsNontrivial` $`K`) and
  {name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`K` is archimedean
  ({name}`MulArchimedean` ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero`
  $`K`)), {name}`Valuation.comap` $`f` of {name (full := ValuativeRel.valuation)}`valuation` $`R` is
  equivalent to $`\operatorname{valuation}(K)` if and only if it is nontrivial.
* {forward}`ValuativeExtension.of_isIntegral`: if $`K` is a Henselian valued field with nontrivial
  archimedean valuation ({name}`ValuativeRel.IsNontrivial` $`K` and {name}`MulArchimedean`
  ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`K`)) and $`R` is an
  integral $`K`-algebra carrying a nontrivial discrete archimedean valuative relation, then
  $`R` is a {name}`ValuativeExtension` of $`K`.

## Implementation notes

{forward}`ValuativeExtension.of_isIntegral` is a theorem rather than a global {attr}`instance`,
matching
{name (scope := "TauCeti.RingTheory.Valuation.ValuativeRel.Extension")}`ValuativeExtension.trans`,
to avoid firing global backward typeclass search for {forward_lean}`Field K`, {name}`HenselianRing`,
{name (full := ValuativeRel.IsDiscrete)}`IsDiscrete` $`R`, {name}`MulArchimedean`, and
{name}`Algebra.IsIntegral` on every {name}`ValuativeExtension` query.

## References

* F. K. Schmidt, _Mehrfach perfekte Körper_, Math. Ann. 108 (1933), 1–25.
* {cite "engler2005"}[A. J. Engler and A. Prestel, _Valued Fields_], Corollary 4.1.4.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §4.
-/

public section
noncomputable section

open ValuativeRel

local notation "𝒪ᵥ[" K "]" => Valuation.integer (valuation K)
local notation "𝓂ᵥ[" K "]" => IsLocalRing.maximalIdeal ↥𝒪ᵥ[K]

section RingHom

variable {K R : Type*} [Field K] [ValuativeRel K] [HenselianRing 𝒪ᵥ[K] 𝓂ᵥ[K]]
  [Ring R] [ValuativeRel R] [IsDiscrete R] [MulArchimedean (ValueGroupWithZero R)]

namespace RingHom

/-- Every homomorphism from a Henselian valued field {lean}`K` into a discrete archimedean valued
ring {lean}`R` sends elements of valuation strictly less than $`1` to elements of valuation at most
$`1`. -/
theorem valuation_map_le_one_of_valuation_lt_one (f : K →+* R) {m : K}
    (hm : valuation K m < 1) :
    valuation R (f m) ≤ 1 := by
  have h1m : valuation K (1 + m) = 1 := (valuation K).map_one_add_of_lt hm
  have h1m0 : 1 + m ≠ 0 := by rintro h; simp [h] at h1m
  have hf1m0 : valuation R (f (1 + m)) ≠ 0 := by
    simpa only [Valuation.comap_apply] using ((valuation R).comap f).ne_zero_iff.2 h1m0
  have hm' : (⟨m, hm.le⟩ : 𝒪ᵥ[K]) ∈ 𝓂ᵥ[K] :=
    (IsLocalRing.mem_maximalIdeal _).2 (Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 hm)
  have hf1m : valuation R (f (1 + m)) = 1 :=
    valuation_eq_one_of_forall_exists_le_pow_eq hf1m0 fun n ↦ by
      obtain ⟨k, hkn, a, ha⟩ := TauCeti.HenselianRing.exists_le_pow_eq_one_add hm' n
      have ha' := congrArg ((↑) : 𝒪ᵥ[K] → K) ha
      simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_one] at ha'
      exact ⟨k, hkn, f (a : K), by rw [← map_pow, ha']⟩
  by_contra! hgt
  have hlt : valuation R (1 : R) < valuation R (f m) := by rwa [map_one]
  have hadd : valuation R (1 + f m) = 1 := by simpa only [map_add, map_one] using hf1m
  exact hgt.ne' ((valuation R).map_add_eq_of_lt_right hlt ▸ hadd)

/-- *Integers of a Henselian valued field with nontrivial valuation map into the subring of elements
of valuation at most 1, {lean}`(valuation R).integer`,* under any homomorphism into a discrete
archimedean valued ring: {lean}`valuation K x ≤ 1 → valuation R (f x) ≤ 1`. -/
theorem valuation_map_le_one_of_valuation_le_one [IsNontrivial K] (f : K →+* R) {x : K}
    (hx : valuation K x ≤ 1) :
    valuation R (f x) ≤ 1 := by
  by_contra! hgt
  obtain ⟨γ, hγ0, hγ1⟩ := IsNontrivial.exists_lt_one (R := K)
  obtain ⟨m, rfl⟩ := valuation_surjective γ
  have hm0 : m ≠ 0 := by rintro rfl; simp at hγ0
  have hfm0 : valuation R (f m) ≠ 0 := by
    simpa only [Valuation.comap_apply] using ((valuation R).comap f).ne_zero_iff.2 hm0
  obtain ⟨n, hn⟩ := MulArchimedean.arch (valuation R (f m))⁻¹ hgt
  have hlt : valuation K (x ^ (n + 1) * m) < 1 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans_lt hγ1
  have hle := f.valuation_map_le_one_of_valuation_lt_one hlt
  simp only [map_mul, map_pow] at hle
  have hgt' : 1 < valuation R (f x) ^ (n + 1) * valuation R (f m) :=
    calc (1 : ValueGroupWithZero R)
        = (valuation R (f m))⁻¹ * valuation R (f m) := (inv_mul_cancel₀ hfm0).symm
      _ < valuation R (f x) ^ (n + 1) * valuation R (f m) :=
          mul_lt_mul_of_pos_right (hn.trans_lt (pow_lt_pow_right₀ hgt n.lt_succ_self))
            (pos_iff_ne_zero.2 hfm0)
  exact hgt'.not_ge hle

/-- *Elements of valuation $`1` keep valuation $`1`* under any homomorphism from a Henselian valued
field with nontrivial valuation into a discrete archimedean valued ring:
{lean}`valuation K x = 1 → valuation R (f x) = 1`. -/
theorem valuation_map_eq_one_of_valuation_eq_one [IsNontrivial K] (f : K →+* R) {x : K}
    (hx : valuation K x = 1) :
    valuation R (f x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hx_inv : valuation K x⁻¹ ≤ 1 := by
    rw [map_inv₀, hx, inv_one]
  have h1 := f.valuation_map_le_one_of_valuation_le_one hx.le
  have h2 := f.valuation_map_le_one_of_valuation_le_one hx_inv
  have hmul : valuation R (f x) * valuation R (f x⁻¹) = 1 := by
    have h := mul_inv_cancel₀ (((valuation R).comap f).ne_zero_iff.2 hx0)
    rw [← map_inv₀ ((valuation R).comap f) x] at h
    simpa only [Valuation.comap_apply] using h
  exact le_antisymm h1 (hmul ▸ mul_le_of_le_one_right zero_le h2)

/-- *Dichotomy for discrete archimedean valuations pulled back to a Henselian valued field with
nontrivial archimedean valuation.* The pullback of {lean}`valuation R` along {lean}`f : K →+* R` is
equivalent to {lean}`valuation K` if and only if it is nontrivial. -/
theorem isEquiv_comap_valuation_iff_isNontrivial [IsNontrivial K]
    [MulArchimedean (ValueGroupWithZero K)] (f : K →+* R) :
    ((valuation R).comap f).IsEquiv (valuation K) ↔ ((valuation R).comap f).IsNontrivial := by
  refine ⟨fun heq ↦ heq.isNontrivial_iff.2 inferInstance, fun hnt ↦ ?_⟩
  refine Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦
    ⟨fun hx ↦ ?_, fun hx ↦ by
      simpa only [Valuation.comap_apply] using f.valuation_map_le_one_of_valuation_le_one hx⟩
  rw [Valuation.comap_apply] at hx
  by_contra! hvx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hvx
  obtain ⟨y, hy⟩ := hnt.exists_one_lt
  obtain ⟨n, hn⟩ := MulArchimedean.arch (valuation K y) hvx
  have hdiv : valuation K (y / x ^ n) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_one.trans hvx) n)]
    exact hn
  have hle := f.valuation_map_le_one_of_valuation_le_one hdiv
  have hy_eq : y = y / x ^ n * x ^ n := (div_mul_cancel₀ y (pow_ne_zero n hx0)).symm
  rw [Valuation.comap_apply, hy_eq] at hy
  simp only [map_mul, map_pow] at hy
  exact hy.not_ge (mul_le_one hle (pow_le_one hx n))

end RingHom

end RingHom

/-- *Automatic valuation compatibility along integral extensions of a Henselian rank-one field.* If
{lean}`K` is a Henselian valued field with nontrivial archimedean valuation
({lean}`ValuativeRel.IsNontrivial K` and {lean}`MulArchimedean (ValueGroupWithZero K)`) and
{lean}`R` is an integral {lean}`K`-algebra carrying a nontrivial discrete archimedean valuative
relation, then {lean}`R` is a {name}`ValuativeExtension` of {lean}`K`. Over a field {lean}`K`,
{name (scope := "Mathlib.RingTheory.Algebraic.Defs")}`Algebra.IsAlgebraic` {lean}`K` {lean}`R`
and {lean}`Module.Finite K R` synthesize {lean}`Algebra.IsIntegral K R`;
when both {lean}`K` and {lean}`R` are nonarchimedean local fields, the nonarchimedean local field
class together with
{name (scope := "TauCeti.NumberTheory.LocalField.Henselian")}`TauCeti.henselianLocalRing_integer`
discharges the remaining valuation hypotheses. -/
theorem ValuativeExtension.of_isIntegral (K R : Type*) [Field K] [ValuativeRel K]
    [HenselianRing 𝒪ᵥ[K] 𝓂ᵥ[K]] [IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]
    [Ring R] [ValuativeRel R] [IsDiscrete R] [MulArchimedean (ValueGroupWithZero R)]
    [IsNontrivial R] [Algebra K R] [Algebra.IsIntegral K R] :
    ValuativeExtension K R := by
  have hnt : ((valuation R).comap (algebraMap K R)).IsNontrivial :=
    (valuation R).isNontrivial_comap_algebraMap
  have heq := (algebraMap K R).isEquiv_comap_valuation_iff_isNontrivial.2 hnt
  refine ⟨fun {a b} ↦ ?_⟩
  have hab : valuation R (algebraMap K R a) ≤ valuation R (algebraMap K R b) ↔
      valuation K a ≤ valuation K b := by
    simpa only [Valuation.comap_apply] using heq a b
  exact (valuation R).vle_iff_le.trans (hab.trans (valuation K).vle_iff_le.symm)
