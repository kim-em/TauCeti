/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponents of smooth representations at a compact subgroup

Let $`\rho` be a smooth representation of a topological group $`G` (with separately continuous
multiplication) on a module $`V` over a commutative ring $`A`, let $`C` be a compact subgroup of
$`G` whose pro-order is invertible in $`A`, and let $`e_C` be the averaging projector
$`\operatorname{smoothAverage}(\rho \circ \operatorname{subtype}_C, hC)` onto $`V^C`. Given a
submonoid $`T` of $`G` and a monoid homomorphism $`\xi` from $`T` to $`A`, a linear map $`\ell` from
$`V` to $`W` over $`A` is an *exponent* for $`\xi` ({forward}`Representation.IsExponent`) if
$`\ell(\rho(t)(e_C(v))) = \xi(t) \cdot \ell(v)` for every $`t \in T` and $`v \in V`.

Evaluating at $`t = 1` shows that $`\mathcal{l} \circ e_C = \mathcal{l}` and hence $`\mathcal{l}` is
$`C`-invariant. Whenever every $`c \in C` factors as $`c = a \cdot b` with $`t a t^{-1} \in C` and
$`\rho b v = v` (in particular whenever $`t` normalises $`C`, such as a diagonal matrix with unit
entries normalising the pro-$`p` Iwahori subgroup $`I_1` of $`\operatorname{GL}_N`), the linear map
$`z \mapsto \ell(\rho(t)(z))` is constant on the $`C`-orbit of $`v`, so the averaging projector
$`e_C` drops out and $`\ell(\rho(t)(v)) = \xi(t) \cdot \ell(v)`.

## Main definitions

* {forward}`Representation.IsExponent`: $`\ell(\rho(t)(e_C(v))) = \xi(t) \cdot \ell(v)` for all
  $`t \in T` and $`v \in V`.

## Main results

* {forward}`Representation.isExponent_iff`, {forward}`Representation.IsExponent.apply`:
  characterization and elimination of the exponent identity
  $`\ell(\rho(t)(e_C(v))) = \xi(t) \cdot \ell(v)`.
* {forward}`Representation.IsExponent.map_eq_zero_of_map_apply_pow_smoothAverage_eq_zero`: if
  $`\xi s` acts regularly on $`W` and $`\mathcal{l} (\rho (s^n) (e_C v)) = 0` for some $`n`, then
  $`\mathcal{l} v = 0`.
* {forward}`Representation.IsExponent.map_smoothAverage`,
  {forward}`Representation.IsExponent.comp_smoothAverage`: $`\ell(e_C(v)) = \ell(v)` and
  $`\ell \circ e_C = \ell`.
* {forward}`Representation.IsExponent.map_smoothAverage_of_ker`: if an $`A`-linear map $`S` from
  $`V` to $`W'` satisfies $`S(e_C(z)) = S(z)` on $`\ker \mathcal{l}`, then $`S(e_C(v)) = S(v)` for
  all $`v \in V`.
* {forward}`Representation.IsExponent.map_apply_of_mem`: $`\ell(\rho(c)(v)) = \ell(v)` for
  $`c \in C`.
* {forward}`Representation.IsExponent.map_apply_of_factor`: if every $`c \in C` factors as
  $`c = a \cdot b` with $`t a t^{-1} \in C` and $`\rho b v = v`, then
  $`\ell(\rho(t)(v)) = \xi(t) \cdot \ell(v)`.
* {forward}`Representation.IsExponent.map_apply_of_conj_mem`: if $`t c t^{-1} \in C` for every
  $`c \in C`, then $`\ell(\rho(t)(v)) = \xi(t) \cdot \ell(v)` for every $`v \in V`.
* {forward}`Representation.IsExponent.smul_map_apply_eq_of_conj_mem`:
  $`\xi(t) \cdot \ell(\rho(g)(v)) = a \cdot \ell(\rho(g)(v))` when $`t` normalises $`C`,
  $`t \cdot g = g \cdot s`, and $`\rho s v = a \cdot v`.
* {forward}`Representation.IsExponent.apply_eq_or_map_apply_eq_zero_of_conj_mem`:
  under {name}`NoZeroSMulDivisors` for $`A` acting on $`W`, $`\xi(t) = a \lor \ell(\rho(g)(v)) = 0`.
* {forward}`Representation.IsExponent.smul_eq_self_of_mem`,
  {forward}`Representation.IsExponent.eq_zero_of_apply_ne_one`:
  $`\xi t \cdot \mathcal{l} v = \mathcal{l} v` for $`t \in T` with $`(t : G) \in C`, and under
  {name}`NoZeroSMulDivisors` for $`A` acting on $`W`, $`\xi t \ne 1` forces $`\mathcal{l} = 0`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).

Adapted from [src/Lib/LocalGL/Iwahori/QuadraticRelation.lean][QuadraticRelation] (the source's lemma
on the compact mean, the source's lemma for the pro-Iwahori subgroup, the source's lemma for unit
diagonal matrices) and
[src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
([New.IsExponent.apply\_mulSingle\_eq\_or\_apply\_permGL\_inv\_eq\_zero][SortedExponents-278] and
the averaging-invariance step in the source's existence lemma for sorted exponents) in grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
PBC), generalised from the pro-$`p` Iwahori subgroup of $`\operatorname{GL}_N(F)` to an arbitrary
compact subgroup $`C` of invertible pro-order and submonoid $`T`.

[QuadraticRelation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean
[SortedExponents-278]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean#L278
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Representation

variable {A G V W W' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup W'] [Module A W']
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C}
  {T : Submonoid G} {ξ : T →* A} {ℓ : V →ₗ[A] W}

/-- A linear map {lean}`ℓ : V →ₗ[A] W` is an *exponent* for a smooth representation {lean}`ρ` at a
compact subgroup {lean}`C` and submonoid {lean}`T` with character {lean}`ξ : T →* A` if
$`\ell(\rho(t)(e_C(v))) = \xi(t) \cdot \ell(v)` for every $`t \in T` and $`v \in V`. -/
def IsExponent (ρ : Representation A G V) [IsSmooth ρ]
    (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)
    (T : Submonoid G) (ξ : T →* A) (ℓ : V →ₗ[A] W) : Prop :=
  ∀ (t : T) (v : V), ℓ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v

/-- Characterization of {name}`Representation.IsExponent`. -/
theorem isExponent_iff :
    IsExponent ρ C hC T ξ ℓ ↔
      ∀ (t : T) (v : V), ℓ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v :=
  Iff.rfl

/-- Applying an exponent {lean}`ℓ` to $`\rho(t)(e_C(v))` scales {lean}`ℓ v` by {lean}`ξ t`. -/
theorem IsExponent.apply (hℓ : IsExponent ρ C hC T ξ ℓ) (t : T) (v : V) :
    ℓ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = ξ t • ℓ v :=
  hℓ t v

/-- If {lean}`ℓ` is an exponent for $`(C, T, \xi)` and {lean}`ξ s` acts regularly on {lean}`W`, then
{lean}`ℓ v = 0` whenever $`\mathcal{l} (\rho (s^n) (e_C v)) = 0` for some $`n : \mathbb{N}`. -/
theorem IsExponent.map_eq_zero_of_map_apply_pow_smoothAverage_eq_zero
    (hℓ : IsExponent ρ C hC T ξ ℓ) {s : T} (hs : IsSMulRegular W (ξ s)) {v : V} {n : ℕ}
    (h : ℓ (ρ ((s : G) ^ n) (smoothAverage (ρ.comp C.subtype) hC v)) = 0) :
    ℓ v = 0 := by
  rw [← SubmonoidClass.coe_pow, hℓ.apply (s ^ n) v, map_pow] at h
  exact hs.pow n (h.trans (smul_zero _).symm)

/-- An exponent {lean}`ℓ` is invariant under the averaging projector $`e_C`:
$`\ell(e_C(v)) = \ell(v)`. -/
theorem IsExponent.map_smoothAverage (hℓ : IsExponent ρ C hC T ξ ℓ) (v : V) :
    ℓ (smoothAverage (ρ.comp C.subtype) hC v) = ℓ v := by
  simpa using hℓ.apply 1 v

/-- An exponent {lean}`ℓ` satisfies $`\mathcal{l} \circ e_C = \mathcal{l}` as linear maps. -/
theorem IsExponent.comp_smoothAverage (hℓ : IsExponent ρ C hC T ξ ℓ) :
    ℓ ∘ₗ smoothAverage (ρ.comp C.subtype) hC = ℓ :=
  LinearMap.ext hℓ.map_smoothAverage

/-- If {lean}`ℓ` is an exponent for $`(T, \xi)` and {lean}`S : V →ₗ[A] W'` satisfies
$`S(e_C(z)) = S(z)` on $`\ker \mathcal{l}` (in particular, if {lean}`S` satisfies an exponent
identity on $`\ker \mathcal{l}`), then $`S(e_C(v)) = S(v)` for all $`v \in V`. -/
theorem IsExponent.map_smoothAverage_of_ker (hℓ : IsExponent ρ C hC T ξ ℓ) {S : V →ₗ[A] W'}
    (hS : ∀ z : V, ℓ z = 0 → S (smoothAverage (ρ.comp C.subtype) hC z) = S z) (v : V) :
    S (smoothAverage (ρ.comp C.subtype) hC v) = S v := by
  have hz : ℓ (v - smoothAverage (ρ.comp C.subtype) hC v) = 0 := by
    simp [hℓ.map_smoothAverage]
  have he :
      smoothAverage (ρ.comp C.subtype) hC (v - smoothAverage (ρ.comp C.subtype) hC v) = 0 := by
    rw [map_sub, smoothAverage_smoothAverage, sub_self]
  have h0 : S v - S (smoothAverage (ρ.comp C.subtype) hC v) = 0 := by
    simpa [he] using (hS _ hz).symm
  exact (sub_eq_zero.mp h0).symm

/-- An exponent {lean}`ℓ` is invariant under the compact subgroup {lean}`C`: {lean}`ℓ (ρ c v) = ℓ v`
for $`c \in C`. -/
theorem IsExponent.map_apply_of_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {c : G} (hc : c ∈ C) (v : V) :
    ℓ (ρ c v) = ℓ v := by
  rw [← hℓ.map_smoothAverage (ρ c v), ← hℓ.map_smoothAverage v]
  exact congrArg ℓ (smoothAverage_apply_apply (ρ.comp C.subtype) hC ⟨c, hc⟩ v)

/-- If $`t \in T` and every $`c \in C` factors as $`c = a \cdot b` with $`t a t^{-1} \in C` and
$`\rho b v = v`, then the averaging projector drops out of the exponent identity at $`(t, v)`:
{lean}`ℓ (ρ t v) = ξ t • ℓ v`. -/
theorem IsExponent.map_apply_of_factor (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T} {v : V}
    (ht : ∀ c ∈ C, ∃ a b : G, c = a * b ∧ (t : G) * a * (t : G)⁻¹ ∈ C ∧ ρ b v = v) :
    ℓ (ρ t v) = ξ t • ℓ v := by
  rw [← hℓ.apply t v]
  exact (map_apply_smoothAverage_of_factor ρ C hC ℓ
    (fun c hc w ↦ hℓ.map_apply_of_mem hc w) ht).symm

/-- If $`t \in T` conjugates {lean}`C` into {lean}`C` ($`t c t^{-1} \in C` for all $`c \in C`), then
{lean}`ℓ (ρ t v) = ξ t • ℓ v` for every $`v \in V`, without the averaging projector. -/
theorem IsExponent.map_apply_of_conj_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T}
    (ht : ∀ c ∈ C, (t : G) * c * (t : G)⁻¹ ∈ C) (v : V) :
    ℓ (ρ t v) = ξ t • ℓ v :=
  hℓ.map_apply_of_factor fun c hc ↦ ⟨c, 1, (mul_one c).symm, ht c hc, by simp⟩

/-- If {lean}`ℓ` is an exponent for $`(T, \xi)`, $`t \in T` normalises {lean}`C`,
$`t \cdot g = g \cdot s`, and {lean}`ρ s v = a • v`, then {lean}`ξ t • ℓ (ρ g v) = a • ℓ (ρ g v)`.
-/
theorem IsExponent.smul_map_apply_eq_of_conj_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T}
    (ht : ∀ c ∈ C, (t : G) * c * (t : G)⁻¹ ∈ C) {g s : G} (hgs : (t : G) * g = g * s)
    {v : V} {a : A} (hv : ρ s v = a • v) :
    ξ t • ℓ (ρ g v) = a • ℓ (ρ g v) := by
  calc
    ξ t • ℓ (ρ g v) = ℓ (ρ t (ρ g v)) := (hℓ.map_apply_of_conj_mem ht (ρ g v)).symm
    _ = ℓ (ρ g (ρ s v)) := by
          rw [← mul_apply_eq_comp, ← map_mul, hgs, map_mul, mul_apply_eq_comp]
    _ = a • ℓ (ρ g v) := by rw [hv, map_smul, map_smul]

/-- Under {lean}`NoZeroSMulDivisors A W`, if {lean}`ℓ` is an exponent for $`(T, \xi)`, $`t \in T`
normalises {lean}`C`, $`t \cdot g = g \cdot s`, and {lean}`ρ s v = a • v`, then either
{lean}`ξ t = a` or {lean}`ℓ (ρ g v) = 0`. -/
theorem IsExponent.apply_eq_or_map_apply_eq_zero_of_conj_mem [NoZeroSMulDivisors A W]
    (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T} (ht : ∀ c ∈ C, (t : G) * c * (t : G)⁻¹ ∈ C)
    {g s : G} (hgs : (t : G) * g = g * s) {v : V} {a : A} (hv : ρ s v = a • v) :
    ξ t = a ∨ ℓ (ρ g v) = 0 := by
  have h : (ξ t - a) • ℓ (ρ g v) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact hℓ.smul_map_apply_eq_of_conj_mem ht hgs hv
  exact (eq_zero_or_eq_zero_of_smul_eq_zero h).imp_left sub_eq_zero.mp

/-- For an exponent {lean}`ℓ` of $`(C, T, \xi)`, any $`t \in T` lying in {lean}`C` satisfies
{lean}`ξ t • ℓ v = ℓ v` for all {lean}`v`. -/
theorem IsExponent.smul_eq_self_of_mem (hℓ : IsExponent ρ C hC T ξ ℓ) {t : T}
    (ht : (t : G) ∈ C) (v : V) : ξ t • ℓ v = ℓ v := by
  have hfix : ρ t (smoothAverage (ρ.comp C.subtype) hC v) = smoothAverage (ρ.comp C.subtype) hC v :=
    apply_smoothAverage_apply (ρ.comp C.subtype) hC ⟨t, ht⟩ v
  rw [← hℓ.apply t v, hfix, hℓ.map_smoothAverage]

/-- Under {lean}`NoZeroSMulDivisors A W`, if {lean}`ξ` is nontrivial at some $`t \in T` with
$`(t : G) \in C`, then every exponent {lean}`ℓ : V →ₗ[A] W` for $`(C, T, \xi)` is zero. -/
theorem IsExponent.eq_zero_of_apply_ne_one [NoZeroSMulDivisors A W] (hℓ : IsExponent ρ C hC T ξ ℓ)
    {t : T} (ht : (t : G) ∈ C) (hξ : ξ t ≠ 1) : ℓ = 0 := by
  ext v
  have h : (ξ t - 1) • ℓ v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact hℓ.smul_eq_self_of_mem ht v
  exact (eq_zero_or_eq_zero_of_smul_eq_zero h).resolve_left (sub_ne_zero.mpr hξ)

end Representation
