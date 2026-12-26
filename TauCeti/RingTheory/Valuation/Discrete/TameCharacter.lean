/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Int.WithZero
public import TauCeti.RingTheory.Valuation.Discrete.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Tamely ramified characters of discrete-valued fields

Let
$`v : \operatorname{Valuation}(K, \operatorname{WithZero}(\operatorname{Multiplicative}(\mathbb{Z})))`
be a discrete valuation on a field $`K`, and let $`\xi`, indexed by $`\iota`, of monoid
homomorphisms from $`K^\times` to $`H` be a family of characters killing $`d`-th powers of units
($`v(y) = 1`). We record three structural consequences used in base-change induction for
local-global compatibility:

* given an element $`\varpi : K^x` with $`v(\varpi) = \exp(-1)` and $`d > 0`, the norms
  $`\|(\xi i x : E)\|` at an element $`x : K^x` of valuation {forward_lean}`WithZero.exp (-k : ℤ)`
  equal $`\|(\xi i \varpi : E)\|^k`, preserving antitonicity;
* the $`(k \cdot d)`-th powers of $`K^x` lie in the preimage of $`\operatorname{zpowers}(\Phi(x))`
  under $`\Phi`, the {name}`MonoidHom.prod` of {name}`Valuation.powChar` of $`v` at
  $`\operatorname{ofAdd}(1)` and {name}`MonoidHom.pi` of $`\xi`;
* given an element $`\varpi : K^x` with $`v(\varpi) = \exp(-1)`, if $`\Phi(y)` lies in
  {name}`Subgroup.zpowers` of $`\Phi(x)` for every $`y : K^x` where $`v(x) = \exp(-k)`, then
  $`k = 1` and every $`\xi i` is unramified.

## Main results

* {forward}`Valuation.norm_apply_eq_pow_of_unit_pow_eq_one`,
  {forward}`Valuation.antitone_norm_of_unit_pow_eq_one`: norm scaling and preservation of
  antitonicity at elements of valuation $`\exp (-k)`.
* {forward}`Valuation.powMonoidHom_range_le_comap_zpowers`: containment of $`(k \cdot d)`-th powers
  in the preimage of $`\operatorname{zpowers}(\Phi(x))`.
* {forward}`Valuation.eq_one_and_unramified_of_forall_mem_zpowers`: index-one characterization
  forcing $`k = 1` and unramifiedness of every $`\xi i`.

## Provenance

Adapted and generalized from the source's antitonicity lemma for norms of Iwahori eigencharacters,
the source's finite-index lemma for preimages of cyclic subgroups, and
[IsIwahoriEigen.order\_eq\_one\_and\_unramified][IwahoriCompatibility-266] in
[src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean][IwahoriCompatibility] of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[IwahoriCompatibility]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean
[IwahoriCompatibility-266]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean#L266
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Valuation

variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))

/-- If a character {lean}`ξ : Kˣ →* Eˣ` into a normed division ring kills {lean}`d`-th powers of
units ($`d > 0`), then for any $`\varpi : K^x` with $`v \varpi = \exp (-1)` and any $`x : K^x` with
{lean}`v (x : K) = WithZero.exp (-k : ℤ)`, {lean}`‖(ξ x : E)‖ = ‖(ξ ϖ : E)‖ ^ k`. -/
theorem norm_apply_eq_pow_of_unit_pow_eq_one {E : Type*} [NormedDivisionRing E]
    {ξ : Kˣ →* Eˣ} {d : ℕ} (hd : 0 < d)
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ξ (y ^ d) = 1)
    {ϖ x : Kˣ} {k : ℕ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ))
    (hx : v (x : K) = WithZero.exp (-k : ℤ)) :
    ‖(ξ x : E)‖ = ‖(ξ ϖ : E)‖ ^ k := by
  have hunit : v ((x / ϖ ^ k : Kˣ) : K) = 1 := by
    simp [Units.val_div_eq_div_val, hx, hϖ, ← WithZero.exp_nsmul]
  have hkilled : ξ ((x / ϖ ^ k) ^ d) = 1 := htame _ hunit
  have hpow : (ξ x : E) ^ d = ((ξ ϖ : E) ^ k) ^ d := by
    have h1 : ξ x ^ d / (ξ ϖ ^ k) ^ d = 1 := by
      simpa [div_pow, map_pow, map_div] using hkilled
    exact congrArg Units.val (div_eq_one.mp h1)
  have hnorm : ‖(ξ x : E)‖ ^ d = (‖(ξ ϖ : E)‖ ^ k) ^ d := by
    rw [← norm_pow, hpow, norm_pow, norm_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) hd.ne').mp hnorm

/-- Antitonicity of $`i \mapsto \|(\xi i \varpi : E)\|` passes to $`i \mapsto \|(\xi i x : E)\|` for
every $`x : K^x` with {lean}`v (x : K) = WithZero.exp (-k : ℤ)` when $`v \varpi = \exp (-1)` and
each $`\xi i` kills {lean}`d`-th powers of units ($`d > 0`). -/
theorem antitone_norm_of_unit_pow_eq_one {ι E : Type*} [Preorder ι] [NormedDivisionRing E]
    {ξ : ι → Kˣ →* Eˣ} {d : ℕ} (hd : 0 < d)
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i (y ^ d) = 1)
    {ϖ x : Kˣ} {k : ℕ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ))
    (hx : v (x : K) = WithZero.exp (-k : ℤ))
    (hanti : Antitone fun i : ι ↦ ‖(ξ i ϖ : E)‖) :
    Antitone fun i : ι ↦ ‖(ξ i x : E)‖ := by
  intro i j hij
  dsimp only
  rw [v.norm_apply_eq_pow_of_unit_pow_eq_one hd (fun y hy ↦ htame y hy i) hϖ hx,
    v.norm_apply_eq_pow_of_unit_pow_eq_one hd (fun y hy ↦ htame y hy j) hϖ hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (hanti hij) k

/-- If every $`\xi i` kills {lean}`d`-th powers of units and
{lean}`v (x : K) = WithZero.exp (-k : ℤ)`, then the $`(k \cdot d)`-th power subgroup of $`K^x` is
contained in the preimage of $`\operatorname{zpowers}(\Phi(x))` under $`\Phi`, the
{name}`MonoidHom.prod` of {name}`Valuation.powChar` of $`v` at $`\operatorname{ofAdd}(1)` and
{name}`MonoidHom.pi` of $`\xi`. -/
theorem powMonoidHom_range_le_comap_zpowers {ι H : Type*} [Group H]
    {ξ : ι → Kˣ →* H} {d k : ℕ}
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i (y ^ d) = 1)
    {x : Kˣ} (hx : v (x : K) = WithZero.exp (-k : ℤ)) :
    (powMonoidHom (α := Kˣ) (k * d)).range ≤
      (Subgroup.zpowers
        (((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) x)).comap
        ((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) := by
  rintro _ ⟨y, rfl⟩
  set m : ℤ := WithZero.log (v (y : K))
  refine ⟨-m * d, ?_⟩
  have hy0 : v (y : K) ≠ 0 := v.ne_zero_of_unit y
  have hy_exp : v (y : K) = WithZero.exp m := (WithZero.exp_log hy0).symm
  have hunit : v ((x ^ m * y ^ k : Kˣ) : K) = 1 := by
    simp [hx, hy_exp, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, mul_comm]
  dsimp only
  rw [powMonoidHom_apply, ← map_zpow, MonoidHom.prod_apply, MonoidHom.prod_apply]
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    simp only [map_zpow, map_pow, powChar_apply, hx, WithZero.log_exp, toAdd_zpow, toAdd_pow,
      toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_mul, Int.cast_id, m]
    ring
  · ext i
    have hkill : ξ i x ^ (m * d) * ξ i y ^ (k * d) = 1 := by
      have h := htame _ hunit i
      rw [mul_pow] at h
      simpa [← zpow_natCast, ← _root_.zpow_mul, ← pow_mul] using h
    simpa [map_zpow, map_pow, neg_mul, zpow_neg, inv_eq_iff_mul_eq_one] using hkill

/-- If $`v \varpi = \exp (-1)`, {lean}`v (x : K) = WithZero.exp (-k : ℤ)`, and $`\Phi(y)` lies in
{name}`Subgroup.zpowers` of $`\Phi(x)` for every $`y : K^x`, where $`\Phi`, the
{name}`MonoidHom.prod` of {name}`Valuation.powChar` of $`v` at $`\operatorname{ofAdd}(1)` and
{name}`MonoidHom.pi` of $`\xi`, then $`k = 1` and every $`\xi i` is unramified. -/
theorem eq_one_and_unramified_of_forall_mem_zpowers {ι H : Type*} [Group H]
    {ξ : ι → Kˣ →* H} {ϖ x : Kˣ} {k : ℕ}
    (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ)) (hx : v (x : K) = WithZero.exp (-k : ℤ))
    (hgen : ∀ y : Kˣ,
      ((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) y ∈
        Subgroup.zpowers
          (((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) x)) :
    k = 1 ∧ ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i y = 1 := by
  have hpow (y : Kˣ) :
      ∃ a : ℤ, -(a * (k : ℤ)) = WithZero.log (v (y : K)) ∧ ∀ i : ι, ξ i x ^ a = ξ i y := by
    obtain ⟨a, ha⟩ := hgen y
    refine ⟨a, ?_, fun i ↦ ?_⟩
    · have h1 := congrArg (Multiplicative.toAdd ∘ Prod.fst) ha
      simpa [MonoidHom.prod_apply, powChar_apply, hx, zsmul_eq_mul] using h1
    · exact congrFun (congrArg Prod.snd ha) i
  have hk : k = 1 := by
    obtain ⟨a, ha, -⟩ := hpow ϖ
    rw [hϖ, WithZero.log_exp] at ha
    have hmul : a * (k : ℤ) = 1 := by linarith
    exact_mod_cast Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg k) hmul
  refine ⟨hk, fun y hy i ↦ ?_⟩
  obtain ⟨a, ha, hξ⟩ := hpow y
  have ha0 : a = 0 := by
    rw [hk, hy, WithZero.log_one] at ha
    simpa using ha
  simpa [ha0] using (hξ i).symm

end Valuation
