/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Sparsity

import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois orbits of sparse places above a prime

Let $`P` of type {name}`TauCeti.OneSidedBound.Parameters` and $`s : \mathbb{N}`, with cyclotomic
host field $`E = \operatorname{hostField}(P, s) = \mathbb{Q}(\sqrt{-d})(\zeta)`
($`\zeta = \operatorname{hostRoot}(P, s)` of order $`q_1(s)`), infinite-place labels $`P`'s
{name (full := TauCeti.OneSidedBound.Parameters.hostPlaceEquiv)}`Parameters.hostPlaceEquiv` at $`s`,
an equivalence from {name}`NumberField.InfinitePlace` $`E` to the units of {name}`ZMod` $`q_1(s)`,
and CM signs
{name (full := TauCeti.OneSidedBound.Parameters.hostEmbeddingSign)}`Parameters.hostEmbeddingSign`
at $`s`, sending each ring embedding $`E \to \mathbb{C}` to a unit of $`\mathbb{Z}` (from
{module}`TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host`).

Given a field isomorphism $`\iota : \mathbb{C} \simeq_{+*} K`, a ring embedding $`e` from $`E` to
$`K`, and an automorphism $`g : K \simeq_{+*} K`, we package the pulled-back complex embedding
$`\sigma_e(g) = \iota^{-1} \circ g^{-1} \circ e` as
{forward (full := TauCeti.OneSidedBound.Parameters.orbitEmbedding)}`Parameters.orbitEmbedding`. When
two complex embeddings $`\sigma, \sigma'` satisfy a power relation
$`\sigma (\zeta^c) = \sigma' (\zeta^c)^r` on a primitive $`m`-th root $`\zeta^c` ($`m \mid q_1(s)`),
their place labels modulo $`m` satisfy
$`u(\sigma) \equiv \varepsilon(\sigma) \varepsilon(\sigma') r u(\sigma') \pmod{m}`
({forward (full := TauCeti.OneSidedBound.Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_natCast_mul_of_pow_eq)}`Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_natCast_mul_of_pow_eq`).
For orbit embeddings with
$`(g' \cdot g^{-1})(e(\zeta)^{\mathcal{l}^a}) = (e(\zeta)^{\mathcal{l}^a})^{\mathcal{l}^n}`
($`\mathcal{l}` prime), cancelling the $`\mathcal{l}`-part yields
$`u(\sigma) \equiv \varepsilon(\sigma) \varepsilon(\sigma') \mathcal{l}^n u(\sigma')` modulo
$`\operatorname{ordCompl}[\mathcal{l}](q_1(s))`
({forward (full := TauCeti.OneSidedBound.Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow)}`Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow`).
Sparsity of a set $`S \subseteq (\operatorname{ZMod}(q_1(s)))^\times` up to $`L` then excludes three
places of $`S` along a short $`\mathcal{l}`-power arc $`0 < i < n < l_0(s)` for any prime
$`\mathcal{l} \le L`
({forward (full := TauCeti.OneSidedBound.Parameters.notMem_of_isSparse_of_pow_eq)}`Parameters.notMem_of_isSparse_of_pow_eq`).

Over $`\operatorname{AlgebraicClosure}(\mathbb{Q}_{\mathcal{l}})`, we establish CM-sign equality for
$`\operatorname{orbitEmbedding}(P, s, \iota, e, g)` and
$`\operatorname{orbitEmbedding}(P, s, \iota, e, g')` ($`g, g'` being
$`\mathbb{Q}_{\mathcal{l}}`-algebra automorphisms of {name}`AlgebraicClosure`
$`\mathbb{Q}_{\mathcal{l}}`):
* When $`\mathcal{l} \mid (d + 1) / 4` (in particular whenever $`\mathcal{l} \mid q_1(s)`), the
  ultrametric norm on $`(1 \pm \sqrt{-}d) / 2` forces every $`\mathbb{Q}_{\mathcal{l}}`-automorphism
  to fix $`e` applied to
  {name (full := TauCeti.OneSidedBound.Parameters.baseRoot)}`Parameters.baseRoot` of $`P`, giving
  equal CM signs with no place-label restriction
  ({forward (full := TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_d_add_one_div_four)}`Parameters.hostEmbeddingSign_eq_of_dvd_d_add_one_div_four`).
* When $`\mathcal{l} = d`, $`\gcd(q_1(s), d) = 1` forces $`g' \cdot g^{-1}` to act on $`e(\zeta)` as
  a power of Frobenius $`d^k`; if the two embeddings have equal reduced place labels modulo
  {name (full := TauCeti.OneSidedBound.Parameters.q₀)}`Parameters.q₀` of $`P`, opposite CM signs
  would yield $`d^k \equiv -1 \pmod{q_0}`, contradicting
  {name (full := TauCeti.OneSidedBound.Parameters.d_pow_ne_neg_one)}`Parameters.d_pow_ne_neg_one`
  ({forward (full := TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_eq_d)}`Parameters.hostEmbeddingSign_eq_of_eq_d`).
* Combining both cases yields CM-sign equality for any prime $`\mathcal{l} \mid q_1(s) \cdot d` when
  the two embeddings have equal reduced place labels modulo
  {name (full := TauCeti.OneSidedBound.Parameters.q₀)}`Parameters.q₀` of $`P`
  ({forward (full := TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_q₁_mul_d)}`Parameters.hostEmbeddingSign_eq_of_dvd_q₁_mul_d`).

## Main definitions

* {forward}`TauCeti.OneSidedBound.Parameters.orbitEmbedding`: the pulled-back complex embedding
  $`\iota^{-1} \circ g^{-1} \circ e`, a ring homomorphism from the host field
  {name (full := TauCeti.OneSidedBound.Parameters.hostField)}`Parameters.hostField` of $`P` and $`s`
  to $`\mathbb{C}` associated with $`\iota : \mathbb{C} \simeq_{+*} K`, $`e`, a ring homomorphism
  from $`\operatorname{hostField}(P, s)` to $`K`, and $`g : K \simeq_{+*} K`.

## Main results

* {forward}`TauCeti.OneSidedBound.Parameters.orbitEmbedding_apply`: evaluation rule for
  {forward (full := TauCeti.OneSidedBound.Parameters.orbitEmbedding)}`orbitEmbedding`.
* {forward (full := TauCeti.OneSidedBound.Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_natCast_mul_of_pow_eq)}`Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_natCast_mul_of_pow_eq`:
  intrinsic place-label congruence modulo $`m \mid q_1(s)` from a power relation on a primitive
  $`m`-th root {name (full := TauCeti.OneSidedBound.Parameters.hostRoot)}`Parameters.hostRoot` of
  $`P` and $`s`, raised to the power $`c`.
* {forward (full := TauCeti.OneSidedBound.Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow)}`Parameters.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow`:
  modulo $`\operatorname{ordCompl}[\mathcal{l}](q_1(s))`, the place labels of
  $`\operatorname{orbitEmbedding}(s, \iota, e, g)` and
  $`\operatorname{orbitEmbedding}(s, \iota, e, g')` differ by
  $`\varepsilon(\sigma) \varepsilon(\sigma') \mathcal{l}^n`.
* {forward}`TauCeti.OneSidedBound.Parameters.notMem_of_isSparse_of_pow_eq`: no three places of a
  sparse set lie on a short $`\mathcal{l}`-power arc $`0 < i < n < l_0(s)`.
* {forward}`TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_d_add_one_div_four`:
  equality of CM signs for $`\operatorname{orbitEmbedding}(s, \iota, e, g)` and
  $`\operatorname{orbitEmbedding}(s, \iota, e, g')` above a prime $`\mathcal{l} \mid (d + 1) / 4`
  (no place-label restriction).
* {forward}`TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_eq_d`: equality of CM signs
  above $`\mathcal{l} = d` when both orbit embeddings have the same reduced place label modulo
  {name (full := TauCeti.OneSidedBound.Parameters.q₀)}`Parameters.q₀` of $`P`.
* {forward}`TauCeti.OneSidedBound.Parameters.hostEmbeddingSign_eq_of_dvd_q₁_mul_d`: combined CM-sign
  equality above any prime $`\mathcal{l} \mid q_1(s) \cdot d` when both orbit embeddings have the
  same reduced place label modulo
  {name (full := TauCeti.OneSidedBound.Parameters.q₀)}`Parameters.q₀` of $`P`.

## Provenance

Adapted from the source's place-class lemma (placeClass, equal to cmSign times a power), the
source's short-arc lemma for bPlaces, and the source's CM-sign lemma for members of bPlaces in the
file src/New/Congruences/LocalLoss/Basic.lean of [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over TauCeti's
{name (full := TauCeti.OneSidedBound.Parameters.hostField)}`Parameters.hostField`,
{name (full := TauCeti.OneSidedBound.Parameters.hostPlaceEquiv)}`Parameters.hostPlaceEquiv`,
{name (full := TauCeti.OneSidedBound.Parameters.IsSparse)}`Parameters.IsSparse`, and
{name}`TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`.
-/

public section

noncomputable section

open Complex NumberField
open scoped ValuativeRel

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The complex embedding $`\iota^{-1} \circ g^{-1} \circ e`, a ring homomorphism from the host
field {name (full := TauCeti.OneSidedBound.Parameters.hostField)}`Parameters.hostField` of $`P` and
$`s` to $`\mathbb{C}` obtained by pulling back {lean}`e : P.hostField s →+* K` along
{lean}`g : K ≃+* K` and {lean}`ι : ℂ ≃+* K`. -/
def orbitEmbedding {K : Type*} [Field K] (ι : ℂ ≃+* K) (e : P.hostField s →+* K)
    (g : K ≃+* K) : P.hostField s →+* ℂ :=
  (ι.symm.toRingHom.comp g.symm.toRingHom).comp e

/-- Evaluation of {lean}`P.orbitEmbedding s ι e g` at an element of {lean}`P.hostField s`. -/
@[simp] theorem orbitEmbedding_apply {K : Type*} [Field K] (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) (g : K ≃+* K) (x : P.hostField s) :
    P.orbitEmbedding s ι e g x = ι.symm (g.symm (e x)) := by
  simp [orbitEmbedding]

section GaloisOrbit

variable {s}

private theorem orbitEmbedding_apply_eq_pow_of_mul_inv_apply {K : Type*} [Field K]
    (ι : ℂ ≃+* K) (e : P.hostField s →+* K) {g g' : K ≃+* K} {x : P.hostField s} {r : ℕ}
    (hpow : (g' * g⁻¹) (e x) = e x ^ r) :
    P.orbitEmbedding s ι e g x = P.orbitEmbedding s ι e g' x ^ r := by
  have h1 := congrArg (fun y ↦ ι.symm (g'.symm y)) hpow
  have hcancel : g'.symm ((g' * g⁻¹) (e x)) = g.symm (e x) := by
    simp [RingAut.mul_apply, RingAut.inv_apply]
  rw [hcancel, map_pow, map_pow] at h1
  exact h1

/-- *Intrinsic place-label congruence from a root-power relation.* If {lean}`m ∣ P.q₁ s`,
{lean}`P.hostRoot s ^ c` is a primitive {lean}`m`-th root of unity, and two complex embeddings
$`\sigma, \sigma'` satisfy {lean}`σ (P.hostRoot s ^ c) = σ' (P.hostRoot s ^ c) ^ r`, then modulo
{lean}`m` the place label of {lean}`σ` equals $`\varepsilon(\sigma) \varepsilon(\sigma') r` times
the place label of {lean}`σ'`. -/
theorem unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_natCast_mul_of_pow_eq
    {σ σ' : P.hostField s →+* ℂ}
    {m c r : ℕ} (hm : m ∣ P.q₁ s) (hprim : IsPrimitiveRoot (P.hostRoot s ^ c) m)
    (hrel : σ (P.hostRoot s ^ c) = σ' (P.hostRoot s ^ c) ^ r) :
    (ZMod.unitsMap hm (P.hostPlaceEquiv s (InfinitePlace.mk σ)) : ZMod m) =
      ((P.hostEmbeddingSign s σ * P.hostEmbeddingSign s σ' : ℤˣ) : ℤ) * (r : ZMod m) *
        (ZMod.unitsMap hm (P.hostPlaceEquiv s (InfinitePlace.mk σ')) : ZMod m) := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero (P.q₁_pos s).ne' hm
  have hprimℂ : IsPrimitiveRoot ((P.hostRoot s : ℂ) ^ c) m := by
    simpa [map_pow] using hprim.map_of_injective (algebraMap (P.hostField s) ℂ).injective
  rw [map_pow, map_pow, P.apply_hostRoot_eq_pow s σ, P.apply_hostRoot_eq_pow s σ',
    pow_right_comm _ _ c, pow_right_comm _ _ c, ← pow_mul ((P.hostRoot s : ℂ) ^ c)] at hrel
  have hzmod := (hprimℂ.pow_eq_pow_iff_natCast_eq hm0 _ _).mp hrel
  rw [Nat.cast_mul, ZMod.natCast_val_intCast_mul_eq hm,
    ZMod.natCast_val_intCast_mul_eq hm] at hzmod
  have hεsq : ((P.hostEmbeddingSign s σ : ℤ) : ZMod m) *
      ((P.hostEmbeddingSign s σ : ℤ) : ZMod m) = 1 := by
    norm_cast; simp
  have hfin := congrArg (fun x ↦ ((P.hostEmbeddingSign s σ : ℤ) : ZMod m) * x) hzmod
  simp only [← mul_assoc, hεsq, one_mul, Units.val_mul, Int.cast_mul] at hfin ⊢
  linear_combination hfin

/-- *Place-label ratio along a Galois orbit.* If $`\sigma` = {lean}`P.orbitEmbedding s ι e g` and
$`\sigma'` = {lean}`P.orbitEmbedding s ι e g'` through a field isomorphism {lean}`ι : ℂ ≃+* K` and
$`(g' \cdot g^{-1})(e(\zeta)^{\mathcal{l}^a}) = (e(\zeta)^{\mathcal{l}^a})^{\mathcal{l}^n}` for a
prime {lean}`ℓ`, then modulo {lean}`ordCompl[ℓ] (P.q₁ s)` the place label of $`\sigma` equals
$`\varepsilon(\sigma) \varepsilon(\sigma') \mathcal{l}^n` times the place label of $`\sigma'`. -/
theorem unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow {K : Type*} [Field K] (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) {g g' : K ≃+* K} {ℓ a n : ℕ} (hℓ : ℓ.Prime)
    (hpow : (g' * g⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n) :
    (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g))) :
          ZMod (ordCompl[ℓ] (P.q₁ s))) =
      ((P.hostEmbeddingSign s (P.orbitEmbedding s ι e g) *
          P.hostEmbeddingSign s (P.orbitEmbedding s ι e g') : ℤˣ) : ℤ) *
        (ℓ : ZMod (ordCompl[ℓ] (P.q₁ s))) ^ n *
        (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ)
          (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g'))) :
            ZMod (ordCompl[ℓ] (P.q₁ s))) := by
  let σ := P.orbitEmbedding s ι e g
  let σ' := P.orbitEmbedding s ι e g'
  have hrel : σ (P.hostRoot s ^ ℓ ^ a) = σ' (P.hostRoot s ^ ℓ ^ a) ^ ℓ ^ n :=
    P.orbitEmbedding_apply_eq_pow_of_mul_inv_apply ι e (by simpa [map_pow] using hpow)
  let m := ordCompl[ℓ] (P.q₁ s)
  have hm : m ∣ P.q₁ s := Nat.ordCompl_dvd (P.q₁ s) ℓ
  have hcop : Nat.Coprime (ℓ ^ a) m := (Nat.coprime_ordCompl hℓ (P.q₁_pos s).ne').pow_left a
  let pℓ := ℓ ^ (P.q₁ s).factorization ℓ
  have hrel_c : σ (P.hostRoot s ^ pℓ) ^ ℓ ^ a = (σ' (P.hostRoot s ^ pℓ) ^ ℓ ^ a) ^ ℓ ^ n := by
    have := congrArg (· ^ pℓ) hrel
    simpa [map_pow, pow_right_comm] using this
  have hprim : IsPrimitiveRoot (P.hostRoot s ^ pℓ) m :=
    (P.isPrimitiveRoot_hostRoot s).pow (P.q₁_pos s)
      (Nat.ordProj_mul_ordCompl_eq_self (P.q₁ s) ℓ).symm
  have hprim_pow : IsPrimitiveRoot ((P.hostRoot s ^ pℓ) ^ (ℓ ^ a)) m :=
    hprim.pow_of_coprime (ℓ ^ a) hcop
  have hprim_comb : IsPrimitiveRoot (P.hostRoot s ^ (pℓ * ℓ ^ a)) m := by
    rwa [pow_mul]
  have hrel' : σ (P.hostRoot s ^ (pℓ * ℓ ^ a)) = σ' (P.hostRoot s ^ (pℓ * ℓ ^ a)) ^ (ℓ ^ n) := by
    simpa [pow_mul, map_pow] using hrel_c
  simpa [Nat.cast_pow] using
    P.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_natCast_mul_of_pow_eq hm hprim_comb hrel'

/-- *No three sparse places on a short {lean}`ℓ`-power arc.* Let $`\sigma` =
{lean}`P.orbitEmbedding s ι e g`, $`\sigma'` = {lean}`P.orbitEmbedding s ι e g'`, and $`\sigma_1` =
{lean}`P.orbitEmbedding s ι e g₁`. If $`S \subseteq (\operatorname{ZMod}(q_1(s)))^\times` is sparse
up to {lean}`L`, $`\mathcal{l} \le L` is prime, $`0 < i < n < l_0 s`, $`(g' \cdot g^{-1})` raises
$`e(\zeta)^{\mathcal{l}^a}` to the $`\mathcal{l}^n`-th power, $`(g' \cdot g_1^{-1})` raises it to
the $`\mathcal{l}^i`-th power, and the places of $`\sigma` and $`\sigma'` lie in {lean}`S`, then the
place of $`\sigma_1` does not lie in {lean}`S`. -/
theorem notMem_of_isSparse_of_pow_eq {K : Type*} [Field K] {L : ℕ}
    {S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) (ι : ℂ ≃+* K)
    (e : P.hostField s →+* K) {g g' g₁ : K ≃+* K} {ℓ a i n : ℕ} (hℓ : ℓ.Prime) (hℓL : ℓ ≤ L)
    (hi : 0 < i) (hin : i < n) (hn : n < l₀ s)
    (hpow : (g' * g⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ n)
    (hpow₁ : (g' * g₁⁻¹) (e (P.hostRoot s) ^ ℓ ^ a) = (e (P.hostRoot s) ^ ℓ ^ a) ^ ℓ ^ i)
    (hg : P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g)) ∈ S)
    (hg' : P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g')) ∈ S) :
    P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g₁)) ∉ S := by
  intro hg₁
  have h1 := P.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow ι e hℓ hpow₁
  have h2 := P.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow ι e hℓ hpow
  exact (isSparse_iff.mp hS) hℓ hℓL hi hin hn _ hg' _ hg₁ _ hg ⟨_, _, h1, h2⟩

private theorem aut_baseRoot_eq_neg_of_hostEmbeddingSign_ne {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hne : P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) ≠
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv)) :
    (g * g'⁻¹) (e (algebraMap P.baseField (P.hostField s) P.baseRoot)) =
      -e (algebraMap P.baseField (P.hostField s) P.baseRoot) := by
  have h1 := P.apply_baseRoot_eq_neg_of_hostEmbeddingSign_ne s hne
  have h3 := congrArg (fun x ↦ g (ι x)) h1
  simp only [orbitEmbedding_apply, map_neg, RingEquiv.apply_symm_apply] at h3
  have hl : g (g.toRingEquiv.symm (e (algebraMap P.baseField (P.hostField s) P.baseRoot))) =
      e (algebraMap P.baseField (P.hostField s) P.baseRoot) := by
    rw [AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply]
  have hr : g (g'.toRingEquiv.symm (e (algebraMap P.baseField (P.hostField s) P.baseRoot))) =
      (g * g'⁻¹) (e (algebraMap P.baseField (P.hostField s) P.baseRoot)) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv]
  rw [hl, hr] at h3
  exact neg_eq_iff_eq_neg.mp h3.symm

private theorem norm_half_one_add_baseRoot_mul_conj_lt_one {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ ∣ (P.d + 1) / 4) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]) :
    ‖((1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) *
      ((1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2)‖ < 1 := by
  have hprod :
      ((1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) *
        ((1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2) =
      (((P.d + 1) / 4 : ℕ) : AlgebraicClosure ℚ_[ℓ]) := by
    have hsq : e (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 =
        -(P.d : AlgebraicClosure ℚ_[ℓ]) := by
      rw [← map_pow, ← map_pow, P.baseRoot_sq]; simp
    have h4C : (4 : AlgebraicClosure ℚ_[ℓ]) * (((P.d + 1) / 4 : ℕ) : AlgebraicClosure ℚ_[ℓ]) =
        (P.d : AlgebraicClosure ℚ_[ℓ]) + 1 := by
      exact_mod_cast Nat.mul_div_cancel' P.four_dvd_d_add_one
    field_simp [(two_ne_zero : (2 : AlgebraicClosure ℚ_[ℓ]) ≠ 0)]
    linear_combination -hsq - h4C
  rw [hprod, ← map_natCast (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])), norm_algebraMap']
  exact Padic.norm_natCast_lt_one_iff.mpr hℓ

/-- *Equal CM signs when {lean}`ℓ ∣ (P.d + 1) / 4`.* For any field isomorphism
{lean}`ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]`, embedding
{lean}`e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]`, and {lean}`ℚ_[ℓ]`-automorphisms $`g, g'`, the
orbit embeddings {lean}`P.orbitEmbedding s ι e g.toRingEquiv` and
{lean}`P.orbitEmbedding s ι e g'.toRingEquiv` have the same CM sign (with no place-label
restriction), since the ultrametric norm on $`(1 \pm \sqrt{-}d) / 2` forces $`g \cdot g'^{-1}` to
fix $`e` applied to {name (full := TauCeti.OneSidedBound.Parameters.baseRoot)}`Parameters.baseRoot`
of $`P`. -/
theorem hostEmbeddingSign_eq_of_dvd_d_add_one_div_four {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ ∣ (P.d + 1) / 4) (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ])
    (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) :
    P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) =
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv) := by
  by_contra hne
  have hneg := P.aut_baseRoot_eq_neg_of_hostEmbeddingSign_ne ι e g g' hne
  let α : AlgebraicClosure ℚ_[ℓ] :=
    (1 + e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2
  let α' : AlgebraicClosure ℚ_[ℓ] :=
    (1 - e (algebraMap P.baseField (P.hostField s) P.baseRoot)) / 2
  have hnorm_eq : ‖α'‖ = ‖α‖ := by
    have hmap : (g * g'⁻¹) α = α' := by
      simp only [α, α', map_div₀, map_add, map_one, map_ofNat, hneg, sub_eq_add_neg]
    rw [← hmap, AlgEquiv.norm_apply]
  have hprod_lt : ‖α * α'‖ < 1 := P.norm_half_one_add_baseRoot_mul_conj_lt_one hℓ e
  have hα_lt : ‖α‖ < 1 := by rw [norm_mul, hnorm_eq] at hprod_lt; nlinarith [norm_nonneg α]
  have h1 : (1 : ℝ) ≤ max ‖α‖ ‖α'‖ := by
    calc (1 : ℝ) = ‖(1 : AlgebraicClosure ℚ_[ℓ])‖ := by simp
      _ = ‖α + α'‖ := by congr 1; simp only [α, α']; ring
      _ ≤ max ‖α‖ ‖α'‖ := IsUltrametricDist.norm_add_le_max α α'
  rw [hnorm_eq, max_self] at h1
  linarith

/-- *Equal CM signs when {lean}`ℓ = P.d`.* For {lean}`ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]`,
{lean}`e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]`, and {lean}`ℚ_[ℓ]`-automorphisms $`g, g'`, if
the orbit embeddings {lean}`P.orbitEmbedding s ι e g.toRingEquiv` and
{lean}`P.orbitEmbedding s ι e g'.toRingEquiv` have the same reduced place label modulo {lean}`P.q₀`,
then they have the same CM sign. -/
theorem hostEmbeddingSign_eq_of_eq_d {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ = P.d)
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hplace : ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g.toRingEquiv))) =
      ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g'.toRingEquiv)))) :
    P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) =
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv) := by
  by_contra hne
  have hndvd : ¬ ℓ ∣ P.q₁ s := by
    rw [hℓ]
    exact P.prime_d.coprime_iff_not_dvd.mp (P.coprime_q₁_d s).symm
  obtain ⟨k, hk⟩ :=
    TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one hndvd (g' * g⁻¹)
  have hpow : (g'.toRingEquiv * g.toRingEquiv⁻¹) (e (P.hostRoot s) ^ ℓ ^ 0) =
      (e (P.hostRoot s) ^ ℓ ^ 0) ^ ℓ ^ k := by
    simpa [pow_zero, pow_one] using
      hk (e (P.hostRoot s)) ((P.isPrimitiveRoot_hostRoot s).map_of_injective e.injective).pow_eq_one
  have hratio :=
    P.unitsMap_hostPlaceEquiv_eq_hostEmbeddingSign_mul_pow ι e (Fact.out : ℓ.Prime) hpow
  have hord : ordCompl[ℓ] (P.q₁ s) = P.q₁ s := by
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero, Nat.div_one]
  have hq₀_dvd : P.q₀ ∣ ordCompl[ℓ] (P.q₁ s) := by
    rw [hord]; exact P.q₀_dvd_q₁ s
  have hred := congrArg (ZMod.castHom hq₀_dvd (ZMod P.q₀)) hratio
  have hsign := P.hostEmbeddingSign_mul_eq_neg_one_of_ne s hne
  have hmap (x : (ZMod (P.q₁ s))ˣ) :
      ZMod.castHom hq₀_dvd (ZMod P.q₀)
          (ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ) x : ZMod (ordCompl[ℓ] (P.q₁ s))) =
        (ZMod.unitsMap (P.q₀_dvd_q₁ s) x : ZMod P.q₀) :=
    ZMod.castHom_unitsMap hq₀_dvd (Nat.ordCompl_dvd (P.q₁ s) ℓ) x
  simp only [map_mul, map_pow, map_natCast, hsign, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, map_neg, map_one, hmap, hplace, hℓ] at hred
  set u := ZMod.unitsMap (P.q₀_dvd_q₁ s)
    (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g'.toRingEquiv)))
  have hmul : (u : ZMod P.q₀) * 1 = (u : ZMod P.q₀) * (-(P.d : ZMod P.q₀) ^ k) := by
    linear_combination hred
  have hdk : (P.d : ZMod P.q₀) ^ k = -1 := by
    have h1 := u.isUnit.mul_left_cancel hmul
    exact neg_eq_iff_eq_neg.mp h1.symm
  exact P.d_pow_ne_neg_one k hdk

/-- *Equal CM signs above {lean}`ℓ ∣ P.q₁ s * P.d`.* For {lean}`ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]`,
{lean}`e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ]`, and {lean}`ℚ_[ℓ]`-automorphisms $`g, g'`, if
the orbit embeddings {lean}`P.orbitEmbedding s ι e g.toRingEquiv` and
{lean}`P.orbitEmbedding s ι e g'.toRingEquiv` have the same reduced place label modulo {lean}`P.q₀`,
then they have the same CM sign. -/
theorem hostEmbeddingSign_eq_of_dvd_q₁_mul_d {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ P.q₁ s * P.d)
    (ι : ℂ ≃+* AlgebraicClosure ℚ_[ℓ]) (e : P.hostField s →+* AlgebraicClosure ℚ_[ℓ])
    (g g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ])
    (hplace : ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g.toRingEquiv))) =
      ZMod.unitsMap (P.q₀_dvd_q₁ s)
        (P.hostPlaceEquiv s (InfinitePlace.mk (P.orbitEmbedding s ι e g'.toRingEquiv)))) :
    P.hostEmbeddingSign s (P.orbitEmbedding s ι e g.toRingEquiv) =
      P.hostEmbeddingSign s (P.orbitEmbedding s ι e g'.toRingEquiv) := by
  rcases (Fact.out : ℓ.Prime).dvd_mul.mp hℓ with h | h
  · exact P.hostEmbeddingSign_eq_of_dvd_d_add_one_div_four
      (P.dvd_d_add_one_div_four (Fact.out : ℓ.Prime) h) ι e g g'
  · exact P.hostEmbeddingSign_eq_of_eq_d
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) P.prime_d).mp h) ι e g g' hplace

end GaloisOrbit

end TauCeti.OneSidedBound.Parameters
