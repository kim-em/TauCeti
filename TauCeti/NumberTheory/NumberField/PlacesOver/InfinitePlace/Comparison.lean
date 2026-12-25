/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Inertia
public import TauCeti.NumberTheory.NumberField.PlacesOver.Place
import scripts.DocRoles

set_option doc.verso true

/-!
# Decomposition and inertia groups at infinite places

Let $`L / K` be a field extension with $`L` of characteristic zero, of any degree. An infinite place
of $`L` in the sense of {name}`AbsoluteValue.Place` (an archimedean $`\mathbb{Q}`-normalised
absolute value) is the underlying absolute value of a Mathlib {name}`NumberField.InfinitePlace` of
$`L` ({name}`AbsoluteValue.Place.infinitePlaceEquiv`), and the action of
$`L \simeq_{K\text{-alg}} L` on places restricts to Mathlib's action on infinite places
({name}`NumberField.InfinitePlace.toPlace_smul`). This file transfers Mathlib's stabiliser lemmas
({module}`Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification`) to the decomposition and
inertia groups of {module}`TauCeti.Analysis.AbsoluteValue.Inertia`, where the inertia group of an
infinite place is its whole decomposition group.

For $`v = |\varphi \cdot|` with $`\varphi`, a ring homomorphism from $`L` to $`\mathbb{C}`, an
element $`\sigma` of $`L \simeq_{K\text{-alg}} L` lies in the decomposition (and inertia) group of
$`v` exactly when $`\sigma = 1` or $`\varphi \circ \sigma = \operatorname{conj} \circ \varphi`
({forward}`NumberField.InfinitePlace.mem_inertia_toPlace_mk_iff`): the nontrivial elements are the
complex conjugations at $`v`. If such a $`\sigma` exists, the group is $`\{1, \sigma\}`. For
$`L / K` Galois it is trivial exactly when $`v` is unramified over $`K`, that is, when $`v` is real
or its restriction to $`K` is complex, and otherwise it has order two. None of this needs $`L / K`
to be finite, so it applies to $`L = F^{\mathrm{alg}}` and $`K = F` for a number field $`F`.

The comparison with Mathlib's stabilisers, the membership criterion, the description
$`\{1, \sigma\}` and the triviality criterion also hold for an arbitrary infinite place $`w` of type
{name}`AbsoluteValue.Place` $`L`, not only one given as {name}`NumberField.InfinitePlace.toPlace` of
$`v`: $`w` is the place of the infinite place
{name}`AbsoluteValue.Place.infinitePlaceEquiv` $`L` $`\langle w, hw \rangle`, where $`hw` says
that $`w` is not nonarchimedean, and $`w x = \|\varphi x\|` for an embedding $`\varphi`, a ring
homomorphism from $`L` to $`\mathbb{C}`
({name}`AbsoluteValue.Place.exists_forall_apply_eq_norm`). The inertia group of $`w` is trivial when
{name}`AbsoluteValue.Place.under` of $`w` to $`K` is complex, and for $`L / K` Galois it is
$`\{1, c\}` with $`\varphi \circ c = \operatorname{conj} \circ \varphi` when
{name}`AbsoluteValue.Place.under` of $`w` to $`K` is real.

## Main results

* {forward}`NumberField.InfinitePlace.stabilizer_toPlace`,
  {forward}`NumberField.InfinitePlace.inertia_toPlace`: the decomposition and inertia groups of the
  place of an infinite place $`v` are Mathlib's stabiliser of $`v`.
* {forward}`NumberField.InfinitePlace.mem_inertia_toPlace_mk_iff`,
  {forward}`NumberField.ComplexEmbedding.IsConj.coe_inertia_toPlace_mk`: complex conjugations.
* {forward}`NumberField.InfinitePlace.inertia_toPlace_eq_bot_iff`,
  {forward}`NumberField.InfinitePlace.card_inertia_toPlace`: triviality and order.
* {forward}`AbsoluteValue.Place.stabilizer_eq_stabilizer_infinitePlaceEquiv`,
  {forward}`AbsoluteValue.Place.inertia_eq_stabilizer_infinitePlaceEquiv`: the same comparison for
  an arbitrary infinite place $`w`.
* {forward}`AbsoluteValue.Place.mem_inertia_iff_of_forall_apply_eq_norm`,
  {forward}`AbsoluteValue.Place.coe_inertia_of_isConj`: complex conjugations at
  $`w = |\varphi \cdot|`.
* {forward}`AbsoluteValue.Place.inertia_eq_bot_iff_isReal_or_isComplex_under`,
  {forward}`AbsoluteValue.Place.inertia_eq_bot_of_isComplex_under`,
  {forward}`AbsoluteValue.Place.exists_isConj_coe_inertia_eq`: the inertia group of $`w` in terms of
  its restriction to $`K`.

## References

* J. Neukirch, _Algebraic Number Theory_, Springer, 1999, Ch. II, §8.
-/

public section

namespace NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

/-- *Decomposition groups at infinite places.* The stabiliser of the place underlying an
infinite place {lean}`v` is Mathlib's stabiliser of {lean}`v`. -/
@[simp]
theorem stabilizer_toPlace (v : InfinitePlace L) :
    MulAction.stabilizer (L ≃ₐ[K] L) v.toPlace = MulAction.stabilizer (L ≃ₐ[K] L) v := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff, ← toPlace_smul, toPlace_injective.eq_iff]

/-- *Inertia groups at infinite places.* The inertia group of the place underlying an infinite
place {lean}`v` is Mathlib's stabiliser of {lean}`v`. -/
theorem inertia_toPlace (v : InfinitePlace L) :
    v.toPlace.val.inertia (L ≃ₐ[K] L) = MulAction.stabilizer (L ≃ₐ[K] L) v := by
  rw [AbsoluteValue.inertia_eq_stabilizer v.not_isNonarchimedean_toPlace,
    ← AbsoluteValue.Place.stabilizer_eq, stabilizer_toPlace]

/-- *Complex conjugations.* For {lean}`φ : L →+* ℂ`, an element {lean}`σ` of {lean}`L ≃ₐ[K] L` lies
in the inertia (equivalently, decomposition) group of the place $`|\varphi \cdot|` exactly when
$`\sigma = 1` or $`\varphi \circ \sigma = \operatorname{conj} \circ \varphi`. -/
theorem mem_inertia_toPlace_mk_iff (φ : L →+* ℂ) (σ : L ≃ₐ[K] L) :
    σ ∈ (mk φ).toPlace.val.inertia (L ≃ₐ[K] L) ↔ σ = 1 ∨ ComplexEmbedding.IsConj φ σ := by
  rw [inertia_toPlace, mem_stabilizer_mk_iff]

/-- For $`L / K` Galois, the inertia group of the place underlying an infinite place {lean}`v` is
trivial exactly when {lean}`v` is unramified over {lean}`K`. -/
theorem inertia_toPlace_eq_bot_iff [IsGalois K L] (v : InfinitePlace L) :
    v.toPlace.val.inertia (L ≃ₐ[K] L) = ⊥ ↔ v.IsUnramified K := by
  rw [inertia_toPlace, isUnramified_iff_stabilizer_eq_bot]

/-- For $`L / K` Galois, the inertia group of the place underlying an infinite place {lean}`v` has
order $`1` if {lean}`v` is unramified over {lean}`K` and $`2` otherwise. -/
theorem card_inertia_toPlace [IsGalois K L] (v : InfinitePlace L) [Decidable (v.IsUnramified K)] :
    Nat.card (v.toPlace.val.inertia (L ≃ₐ[K] L)) = if v.IsUnramified K then 1 else 2 := by
  rw [inertia_toPlace]
  convert card_stabilizer (k := K) (w := v)

end NumberField.InfinitePlace

/-- *Complex conjugation generates the inertia group.* If
$`\varphi \circ \sigma = \operatorname{conj} \circ \varphi` for some {lean}`σ : L ≃ₐ[K] L` and
{lean}`φ : L →+* ℂ`, the inertia (equivalently, decomposition) group of the place $`|\varphi \cdot|`
is $`\{1, \sigma\}`. -/
theorem NumberField.ComplexEmbedding.IsConj.coe_inertia_toPlace_mk {K L : Type*} [Field K]
    [Field L] [CharZero L] [Algebra K L] {φ : L →+* ℂ} {σ : L ≃ₐ[K] L} (h : IsConj φ σ) :
    ((InfinitePlace.mk φ).toPlace.val.inertia (L ≃ₐ[K] L) : Set (L ≃ₐ[K] L)) = {1, σ} := by
  rw [InfinitePlace.inertia_toPlace, h.coe_stabilizer_mk]

/-! ### Arbitrary infinite places -/

namespace AbsoluteValue.Place

open NumberField

variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

/-- *Decomposition groups at infinite places.* The decomposition group of an infinite place
{lean}`w` of {lean}`L` in {lean}`L ≃ₐ[K] L` is Mathlib's stabiliser of the corresponding infinite
place. -/
theorem stabilizer_eq_stabilizer_infinitePlaceEquiv (w : Place L)
    (hw : ¬ IsNonarchimedean w.val) :
    MulAction.stabilizer (L ≃ₐ[K] L) w =
      MulAction.stabilizer (L ≃ₐ[K] L) (infinitePlaceEquiv L ⟨w, hw⟩) := by
  rw [← InfinitePlace.stabilizer_toPlace, toPlace_infinitePlaceEquiv]

/-- *Inertia groups at infinite places.* The inertia group of an infinite place {lean}`w` of
{lean}`L` in {lean}`L ≃ₐ[K] L` is Mathlib's stabiliser of the corresponding infinite place. -/
theorem inertia_eq_stabilizer_infinitePlaceEquiv (w : Place L) (hw : ¬ IsNonarchimedean w.val) :
    w.val.inertia (L ≃ₐ[K] L) =
      MulAction.stabilizer (L ≃ₐ[K] L) (infinitePlaceEquiv L ⟨w, hw⟩) := by
  rw [← InfinitePlace.inertia_toPlace, toPlace_infinitePlaceEquiv]

/-- *Complex conjugations.* If $`w x = \|\varphi x\|` for all $`x`, an element {lean}`σ` of
{lean}`L ≃ₐ[K] L` lies in the inertia (equivalently, decomposition) group of {lean}`w` exactly when
$`\sigma = 1` or $`\varphi \circ \sigma = \operatorname{conj} \circ \varphi`. -/
theorem mem_inertia_iff_of_forall_apply_eq_norm {w : Place L} {φ : L →+* ℂ}
    (hφ : ∀ x, w x = ‖φ x‖) (σ : L ≃ₐ[K] L) :
    σ ∈ w.val.inertia (L ≃ₐ[K] L) ↔ σ = 1 ∨ ComplexEmbedding.IsConj φ σ := by
  rw [eq_toPlace_mk hφ, InfinitePlace.mem_inertia_toPlace_mk_iff]

/-- *Complex conjugation generates the inertia group.* If $`w x = \|\varphi x\|` for all $`x` and
$`\varphi \circ \sigma = \operatorname{conj} \circ \varphi`, the inertia (equivalently,
decomposition) group of {lean}`w` is $`\{1, \sigma\}`. -/
theorem coe_inertia_of_isConj {w : Place L} {φ : L →+* ℂ} (hφ : ∀ x, w x = ‖φ x‖)
    {σ : L ≃ₐ[K] L} (h : ComplexEmbedding.IsConj φ σ) :
    (w.val.inertia (L ≃ₐ[K] L) : Set (L ≃ₐ[K] L)) = {1, σ} := by
  rw [eq_toPlace_mk hφ, h.coe_inertia_toPlace_mk]

section under

variable [CharZero K]

/-- *Infinite places above a complex place.* The inertia group of an infinite place of {lean}`L`
whose restriction to {lean}`K` is complex is trivial. -/
theorem inertia_eq_bot_of_isComplex_under (w : Place L) (hw : ¬ IsNonarchimedean w.val)
    (h : (infinitePlaceEquiv K ⟨w.under K, not_isNonarchimedean_under K hw⟩).IsComplex) :
    w.val.inertia (L ≃ₐ[K] L) = ⊥ := by
  rw [inertia_eq_stabilizer_infinitePlaceEquiv w hw]
  exact InfinitePlace.IsUnramified.stabilizer_eq_bot
    (InfinitePlace.isUnramified_iff.mpr (.inr (by rwa [comap_infinitePlaceEquiv])))

variable [IsGalois K L]

/-- *Unramified infinite places.* For $`L / K` Galois, the inertia group of an infinite place
{lean}`w` of {lean}`L` is trivial exactly when {lean}`w` is real or its restriction to {lean}`K` is
complex. -/
theorem inertia_eq_bot_iff_isReal_or_isComplex_under (w : Place L)
    (hw : ¬ IsNonarchimedean w.val) :
    w.val.inertia (L ≃ₐ[K] L) = ⊥ ↔ (infinitePlaceEquiv L ⟨w, hw⟩).IsReal ∨
      (infinitePlaceEquiv K ⟨w.under K, not_isNonarchimedean_under K hw⟩).IsComplex := by
  rw [inertia_eq_stabilizer_infinitePlaceEquiv, ← InfinitePlace.isUnramified_iff_stabilizer_eq_bot,
    InfinitePlace.isUnramified_iff, comap_infinitePlaceEquiv]

/-- *Infinite places above a real place.* For $`L / K` Galois, let {lean}`w` be an infinite place of
{lean}`L` with $`w x = \|\varphi x\|` for all $`x`, whose restriction to {lean}`K` is real. Then the
inertia (equivalently, decomposition) group of {lean}`w` is $`\{1, c\}` for some $`c` with
$`\varphi \circ c = \operatorname{conj} \circ \varphi`. -/
theorem exists_isConj_coe_inertia_eq {w : Place L} (hw : ¬ IsNonarchimedean w.val) {φ : L →+* ℂ}
    (hφ : ∀ x, w x = ‖φ x‖)
    (h : (infinitePlaceEquiv K ⟨w.under K, not_isNonarchimedean_under K hw⟩).IsReal) :
    ∃ c : L ≃ₐ[K] L, ComplexEmbedding.IsConj φ c ∧
      (w.val.inertia (L ≃ₐ[K] L) : Set (L ≃ₐ[K] L)) = {1, c} := by
  suffices ∃ c : L ≃ₐ[K] L, ComplexEmbedding.IsConj φ c from
    this.imp fun c hc ↦ ⟨hc, coe_inertia_of_isConj hφ hc⟩
  by_cases hr : (InfinitePlace.mk φ).IsReal
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.mpr (InfinitePlace.isReal_mk_iff.mp hr)⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (InfinitePlace.isRamified_iff.mpr ⟨?_, ?_⟩)
    · exact InfinitePlace.not_isReal_iff_isComplex.mp hr
    · rwa [← infinitePlaceEquiv_eq_mk hw hφ, comap_infinitePlaceEquiv]

end under

end AbsoluteValue.Place
