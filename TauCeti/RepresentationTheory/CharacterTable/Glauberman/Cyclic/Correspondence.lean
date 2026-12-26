/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Sign
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Invariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Glauberman's cyclic correspondence

Let a finite cyclic group $`S` act on a finite group $`\Gamma` with coprime orders and let $`C`, the
subgroup {name}`FixedPoints.subgroup` of points of $`\Gamma` fixed by $`S`. For an $`S`-invariant
irreducible character $`\chi` of $`\Gamma`, with canonical extension $`\psi` to $`\Gamma \rtimes S`,
Glauberman's Theorem 3 gives a sign $`\varepsilon` and an irreducible character $`\chi^*` of $`C`
with $`\psi(a(t)) = \varepsilon(\chi)\cdot(t)` for every generator $`a` of $`S` and every $`t \in C`
({name}`TauCeti.IsCanonicalExtension.existsUnique_sign_mul_irreducibleCharacter`). This file names
$`\chi^*` as $`\chi^*` and proves the second half of Glauberman's theorem: the map
$`\chi \mapsto \chi^*` is a bijection from the $`S`-invariant irreducible characters of $`\Gamma`
onto the irreducible characters of $`C`. For $`\operatorname{SL}(2, 3) = Q_8 \rtimes C_3` it sends
the trivial character to the trivial character and the two-dimensional character of $`Q_8` to the
sign character of $`\{\pm 1\}`.

The map is injective because the canonical extensions of distinct invariant characters are
orthogonal on the generator coset $`aC`
({name}`TauCeti.IsCanonicalExtension.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_zero`),
while the correspondent of each has norm $`1` there. It is surjective because both sets have the
same size: by Brauer's permutation lemma $`S` fixes as many irreducible characters as conjugacy
classes of $`\Gamma`, and the classes fixed by $`S` are those meeting $`C`, one for each class of
$`C`
({name}`TauCeti.natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters_of_isCyclic`).

## Main definitions

* $`\chi^*`: Glauberman's cyclic correspondent of $`\chi`, an irreducible
  character of $`C` when $`S` is cyclic, of order coprime to $`|\Gamma|`, and $`\chi` is
  $`S`-invariant and irreducible.
* {forward}`TauCeti.cyclicCorrespondentInv` applied to $`S` and $`\beta`: the inverse
  correspondence, the $`S`-invariant irreducible character of $`\Gamma` whose correspondent is the
  irreducible character $`\beta` of $`C`.

## Main results

* {forward}`TauCeti.IsCanonicalExtension.exists_sign_mul_cyclicCorrespondent`:
  $`\psi(a(t)) = \varepsilon(\chi)\cdot(t)` for a sign $`\varepsilon`, every generator $`a` and
  every $`t \in C`.
* {forward}`TauCeti.IsCanonicalExtension.cyclicCorrespondent_eq_iff`: $`\chi^*` is the irreducible
  character $`\beta` of $`C` with $`\psi(at) = \pm \beta(t)` for one generator $`a`.
* {forward}`TauCeti.cyclicCorrespondent_bijOn`: $`\chi \mapsto \chi^*` is a bijection from the
  $`S`-invariant irreducible characters of $`\Gamma` onto the irreducible characters of $`C`.
* {forward}`TauCeti.cyclicCorrespondentInv_bijOn`: the inverse is a bijection in the other
  direction.

## References

* G. Glauberman, _Correspondences of characters for relatively prime operator groups_,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 3, p. 1472.
* I. M. Isaacs, _Character Theory of Finite Groups_, Theorem 6.32 and Chapter 13.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

variable (S) in
/-- *Glauberman's cyclic correspondent* $`\chi^*` of $`\chi : \Gamma \to k`: the irreducible
character $`\beta` of $`C` = {lean}`FixedPoints.subgroup S Γ` such that, for a canonical
extension $`\psi` of {lean}`χ` to $`\Gamma \rtimes S` and a sign $`\varepsilon`,
$`\psi(at) = \varepsilon \beta(t)` for every generator $`a` of {lean}`S` and every $`t \in C`
(Glauberman 1968, Theorem 3, p. 1472). When
{lean}`S` is finite cyclic of order coprime to $`|\Gamma|` and {lean}`χ` is an {lean}`S`-invariant
irreducible character over an algebraically closed field of characteristic zero, there is exactly
one such $`\beta` ({forward}`TauCeti.IsCanonicalExtension.cyclicCorrespondent_eq_iff`); otherwise
the value is an arbitrary such $`\beta`, or $`0` if there is none. -/
noncomputable def cyclicCorrespondent (χ : Γ → k) : FixedPoints.subgroup S Γ → k :=
  open scoped Classical in
  if h : ∃ β : FixedPoints.subgroup S Γ → k, β ∈ irreducibleCharacters k _ ∧
      ∃ (ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k) (ε : ℤˣ),
        IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ ∧
          ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
            ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t
  then h.choose else 0

variable [IsAlgClosed k] [CharZero k] [Finite Γ] [Finite S] [IsCyclic S] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- The correspondent of {lean}`χ` is an irreducible character of $`C` satisfying the defining sign
relation with every canonical extension of {lean}`χ`. -/
private theorem IsCanonicalExtension.cyclicCorrespondent_spec
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    cyclicCorrespondent S χ ∈ irreducibleCharacters k _ ∧
      ∃ ε : ℤˣ, ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
        ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t := by
  have hex : ∃ β : FixedPoints.subgroup S Γ → k, β ∈ irreducibleCharacters k _ ∧
      ∃ (ψ' : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k) (ε : ℤˣ),
        IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ' ∧
          ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
            ψ' (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t := by
    obtain ⟨⟨ε, β⟩, ⟨hβ, h⟩, -⟩ := hψ.existsUnique_sign_mul_irreducibleCharacter hcop hχ
    exact ⟨β, hβ, ψ, ε, hψ, h⟩
  rw [cyclicCorrespondent, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hβ, ψ', ε, hψ', h⟩ := hex.choose_spec
  -- The canonical extension chosen in the definition is `ψ`.
  obtain rfl := (existsUnique_canonicalExtension hcop hχ hψ.apply_aut).unique hψ' hψ
  exact ⟨hβ, ε, h⟩

/-- *Glauberman's cyclic correspondent is an irreducible character* of $`C`, for an
{lean}`S`-invariant irreducible character {lean}`χ` and {lean}`S` cyclic of order coprime to
$`|\Gamma|`. -/
theorem cyclicCorrespondent_mem_irreducibleCharacters (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    cyclicCorrespondent S χ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ) := by
  rw [mem_invariantIrreducibleCharacters_iff] at hχ
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension (φ := MulDistribMulAction.toMulAut S Γ)
    hcop hχ.1 fun s g => hχ.2 s g
  exact (hψ.cyclicCorrespondent_spec hcop hχ.1).1

/-- *The sign relation of the cyclic correspondent* (Glauberman 1968, Theorem 3, p. 1472). For
{lean}`S` cyclic of order coprime to $`|\Gamma|` and the canonical extension {lean}`ψ` of an
irreducible character {lean}`χ`, there is a sign $`\varepsilon` with
$`\psi(a(t)) = \varepsilon(\chi)\cdot(t)` for every generator $`a` of {lean}`S` and every
$`t \in C`. -/
theorem IsCanonicalExtension.exists_sign_mul_cyclicCorrespondent
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ∃ ε : ℤˣ, ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t :=
  (hψ.cyclicCorrespondent_spec hcop hχ).2

/-- *Characterisation of the cyclic correspondent.* For {lean}`S` cyclic of order coprime to
$`|\Gamma|`, the canonical extension {lean}`ψ` of an irreducible character {lean}`χ` and a single
generator {lean}`a` of {lean}`S`, the correspondent $`\chi^*` is the unique irreducible character
{lean}`β` of $`C` with $`\psi(at) = \pm \beta(t)` for all $`t \in C`. -/
theorem IsCanonicalExtension.cyclicCorrespondent_eq_iff
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {a : S}
    (ha : zpowers a = ⊤) {β : FixedPoints.subgroup S Γ → k} :
    cyclicCorrespondent S χ = β ↔ β ∈ irreducibleCharacters k _ ∧
      ∃ ε : ℤˣ, ∀ t : FixedPoints.subgroup S Γ, ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t := by
  obtain ⟨hmem, ε₀, h₀⟩ := hψ.cyclicCorrespondent_spec hcop hχ
  refine ⟨?_, fun ⟨hβ, ε, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨hmem, ε₀, h₀ a ha⟩
  -- The pair `(ε, β)` satisfies the relation at every generator, since `ψ (b t) = ψ (a t)` for
  -- any two generators `a` and `b`; Glauberman's uniqueness then identifies it with `(ε₀, χ*)`.
  have hgen : ∀ b : S, zpowers b = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr b * inl (t : Γ)) = ((ε : ℤ) : k) * β t := fun b hb t => by
    rw [h₀ b hb, ← h₀ a ha, h]
  have huniq := (hψ.existsUnique_sign_mul_irreducibleCharacter hcop hχ).unique
    (y₁ := (ε, β)) (y₂ := (ε₀, cyclicCorrespondent S χ)) ⟨hβ, hgen⟩ ⟨hmem, h₀⟩
  exact (congrArg Prod.snd huniq).symm

/-- *Glauberman's cyclic correspondence is a bijection* (Glauberman 1968, Theorem 3, p. 1472). For a
cyclic group {lean}`S` acting on {lean}`Γ` with coprime orders, over an algebraically closed field
of characteristic zero, $`\chi \mapsto \chi^*` maps the {lean}`S`-invariant irreducible characters
of {lean}`Γ` bijectively onto the irreducible characters of
$`C` = {lean}`FixedPoints.subgroup S Γ`. -/
theorem cyclicCorrespondent_bijOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) := by
  let _ : Fintype (FixedPoints.subgroup S Γ) := Fintype.ofFinite _
  have hmaps : Set.MapsTo (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) := fun χ hχ =>
    cyclicCorrespondent_mem_irreducibleCharacters hcop hχ
  -- Injectivity: the canonical extensions of distinct characters are orthogonal on `a C`, while a
  -- common correspondent would give them the pairing `± |C| ≠ 0` there.
  have hinj : Set.InjOn (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ) := by
    intro χ₁ hχ₁ χ₂ hχ₂ heq
    by_contra hne
    have hnorm := sum_mul_inv_self_of_mem_irreducibleCharacters (hmaps hχ₂)
    rw [mem_invariantIrreducibleCharacters_iff] at hχ₁ hχ₂
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := S)
    have ha' : zpowers a = ⊤ := eq_top_iff.2 fun x _ => ha x
    obtain ⟨ψ₁, hψ₁, -⟩ := existsUnique_canonicalExtension
      (φ := MulDistribMulAction.toMulAut S Γ) hcop hχ₁.1 fun s g => hχ₁.2 s g
    obtain ⟨ψ₂, hψ₂, -⟩ := existsUnique_canonicalExtension
      (φ := MulDistribMulAction.toMulAut S Γ) hcop hχ₂.1 fun s g => hχ₂.2 s g
    obtain ⟨ε₁, h₁⟩ := hψ₁.exists_sign_mul_cyclicCorrespondent hcop hχ₁.1
    obtain ⟨ε₂, h₂⟩ := hψ₂.exists_sign_mul_cyclicCorrespondent hcop hχ₂.1
    have horth := hψ₁.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_zero hcop hχ₁.1 hχ₂.1
      hne hψ₂ ha'
    simp_rw [← coe_inv, h₁ a ha', h₂ a ha', heq, mul_mul_mul_comm, ← Finset.mul_sum,
      hnorm] at horth
    refine (mul_ne_zero ?_ (Nat.cast_ne_zero.2 Nat.card_pos.ne')) horth
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero ε₁))
      (Int.cast_ne_zero.2 (Units.ne_zero ε₂))
  -- Surjectivity: the image has as many elements as the target, which is finite.
  refine ⟨hmaps, hinj, (Set.eq_of_subset_of_ncard_le hmaps.image_subset ?_).symm.subset⟩
  rw [hinj.ncard_image, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters_of_isCyclic hcop]

variable (S) in
/-- *The inverse of Glauberman's cyclic correspondence*, written $`\Lambda^{\mathrm{cyc}}` by
Glauberman: the {lean}`S`-invariant irreducible character $`\chi` of {lean}`Γ` whose cyclic
correspondent is {lean}`β`. When {lean}`S` is finite cyclic of order coprime to $`|\Gamma|` and
{lean}`β` is an irreducible character of $`C` = {lean}`FixedPoints.subgroup S Γ`, over an
algebraically closed field of characteristic zero, this character exists and is unique
({forward}`TauCeti.cyclicCorrespondentInv_bijOn`); otherwise the value is unspecified. -/
noncomputable def cyclicCorrespondentInv (β : FixedPoints.subgroup S Γ → k) : Γ → k :=
  Function.invFunOn (cyclicCorrespondent S) (invariantIrreducibleCharacters k S Γ) β

/-- The inverse of the cyclic correspondence maps the irreducible characters of $`C` bijectively
onto the {lean}`S`-invariant irreducible characters of {lean}`Γ`. -/
theorem cyclicCorrespondentInv_bijOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (cyclicCorrespondentInv (k := k) S)
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) (invariantIrreducibleCharacters k S Γ) :=
  (cyclicCorrespondent_bijOn hcop).symm (cyclicCorrespondent_bijOn hcop).invOn_invFunOn.symm

/-- The inverse of the cyclic correspondence takes values in the {lean}`S`-invariant irreducible
characters of {lean}`Γ`. -/
theorem cyclicCorrespondentInv_mem_invariantIrreducibleCharacters
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {β : FixedPoints.subgroup S Γ → k}
    (hβ : β ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    cyclicCorrespondentInv S β ∈ invariantIrreducibleCharacters k S Γ :=
  (cyclicCorrespondentInv_bijOn hcop).mapsTo hβ

/-- The cyclic correspondent of {lean}`cyclicCorrespondentInv S β` is {lean}`β`. -/
theorem cyclicCorrespondent_cyclicCorrespondentInv (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {β : FixedPoints.subgroup S Γ → k}
    (hβ : β ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    cyclicCorrespondent S (cyclicCorrespondentInv S β) = β :=
  (cyclicCorrespondent_bijOn hcop).invOn_invFunOn.2 hβ

/-- An {lean}`S`-invariant irreducible character is recovered from its cyclic correspondent. -/
theorem cyclicCorrespondentInv_cyclicCorrespondent (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    cyclicCorrespondentInv S (cyclicCorrespondent S χ) = χ :=
  (cyclicCorrespondent_bijOn hcop).invOn_invFunOn.1 hχ

end TauCeti
