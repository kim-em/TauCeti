/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Charpoly.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.FieldOfValues
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.PowerTwist
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois conjugates and values of the canonical extension

Let a finite group $`S` act on a finite group $`\Gamma` through $`\varphi`, and let $`\psi` be a
canonical extension ({name}`TauCeti.IsCanonicalExtension`) of an irreducible character $`\chi` of
$`\Gamma` to $`\Gamma \rtimes[\varphi] S`, over an algebraically closed field of characteristic
zero.

For $`j` coprime to $`|\Gamma \rtimes S|`, the canonical extension of
$`\chi^{(j)} : g \mapsto \chi(g^j)` is $`\psi^{(j)} : x \mapsto \psi(x^j)`
({forward}`TauCeti.IsCanonicalExtension.apply_pow`): $`\psi^{(j)}` is irreducible, extends
$`\chi^{(j)}`, and every representation affording it has determinant $`(\det \rho(x))^j` at $`x` for
a representation $`\rho` affording $`\psi` ({name}`Representation.det_eq_det_pow_of_character_eq`),
so it is still trivial on $`S`.

When $`|\Gamma|` and $`|S|` are coprime, this gives the values of $`\psi` (Glauberman 1968, Theorem
2 (b), p. 1470). An automorphism of a cyclotomic field fixing the values of $`\chi` acts on
characters through a power map $`j` fixing $`\chi`, so by uniqueness of the canonical extension it
fixes $`\psi`. Hence $`\mathbb{Q}(\psi) = \mathbb{Q}(\chi)`
({forward}`TauCeti.IsCanonicalExtension.adjoin_range_eq`), the fields being read through
{name}`IsPrimitiveRoot.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer`. On $`S` every
power map fixes $`\psi`: by the Chinese remainder theorem a power $`j` coprime to $`|S|` agrees on
$`S` with a power $`j'` that is $`1` modulo $`|\Gamma|`, and $`j'` fixes $`\chi`. The same holds on
a product $`s g` with $`g \in \Gamma` fixed by $`s`, whose powers are computed coordinatewise:
$`\psi(s^j g) = \psi(s g)` for $`j` coprime to $`|S|`
({forward}`TauCeti.IsCanonicalExtension.apply_inr_pow_mul_inl`). So $`\psi \circ \operatorname{inr}`
is a virtual character of $`S` fixed by every power map, and $`\psi(s)` is an integer
({forward}`TauCeti.IsCanonicalExtension.exists_int_eq_apply_inr`, through
{name}`TauCeti.exists_int_eq_of_forall_apply_pow_eq`). The Chinese remainder step, which lifts a
power map coprime to $`|S|` to a power map of $`\Gamma \rtimes S` fixing $`\chi`, stands in for
Glauberman's Lemma 1 ($`\mathbb{Q}(\zeta_m) \sqcap \mathbb{Q}(\zeta_n) = \mathbb{Q}` for coprime
$`m`, $`n`,
{name (scope := "TauCeti.NumberTheory.Cyclotomic.CoprimeCompositum")}`TauCeti.Cyclotomic.complexField_inf_eq_bot`):
integrality only needs the cyclotomic field of order $`|S|`, and no intersection of cyclotomic
fields. The two statements together are {forward}`TauCeti.canonicalExtension_values`.

## Main results

* {forward}`TauCeti.IsCanonicalExtension.apply_pow`: the canonical extension of $`\chi^{(j)}` is
  $`\psi^{(j)}`.
* {forward}`TauCeti.IsCanonicalExtension.apply_pow_eq_self`: power maps fixing $`\chi` fix $`\psi`.
* {forward}`TauCeti.IsCanonicalExtension.adjoin_range_eq`: $`\mathbb{Q}(\psi) = \mathbb{Q}(\chi)`.
* {forward}`TauCeti.IsCanonicalExtension.apply_inr_pow_mul_inl`: $`\psi(s^j g) = \psi(s g)` for $`j`
  coprime to $`|S|` and $`g` fixed by $`s`.
* {forward}`TauCeti.IsCanonicalExtension.exists_int_eq_apply_inr`: $`\psi(s) \in \mathbb{Z}` for
  $`s \in S`.
* {forward}`TauCeti.canonicalExtension_values`: both, for the canonical extension of
  {name}`TauCeti.existsUnique_canonicalExtension`.

## References

* G. Glauberman, _Correspondences of characters for relatively prime operator groups_,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 2, p. 1470.
-/

public section

open Module SemidirectProduct IntermediateField

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S] [Finite Γ]
  [Finite S] {φ : S →* MulAut Γ}

/-- *Galois conjugates of the canonical extension.* For {lean}`j` coprime to $`|\Gamma \rtimes S|`,
if {lean}`ψ` is the canonical extension of {lean}`χ`, then $`x \mapsto \psi (x^j)` is the canonical
extension of $`g \mapsto \chi (g^j)`. -/
theorem IsCanonicalExtension.apply_pow {χ : Γ → k} {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) {j : ℕ} (hj : j.Coprime (Nat.card (Γ ⋊[φ] S))) :
    IsCanonicalExtension φ (fun g => χ (g ^ j)) fun x => ψ (x ^ j) := by
  obtain ⟨hirr, hinl, n, ρ, hρ, hdet⟩ := isCanonicalExtension_iff.1 hψ
  have hirr' := apply_pow_mem_irreducibleCharacters hirr hj
  obtain ⟨m, ρ', -, hρ'⟩ := mem_irreducibleCharacters_iff.1 hirr'
  refine isCanonicalExtension_iff.2 ⟨hirr', ?_, m, ρ', hρ', fun s => ?_⟩
  · funext g
    simpa only [Function.comp_apply, map_pow] using congrFun hinl (g ^ j)
  · rw [Representation.det_eq_det_pow_of_character_eq ρ ρ' fun y _ => by rw [hρ', hρ], hdet,
      one_pow]

/-- *Power maps fixing {lean}`χ` fix its canonical extension.* For $`|\Gamma|` and $`|S|` coprime
and {lean}`j` coprime to $`|\Gamma \rtimes S|`, if $`\chi (g^j) = \chi g` for every $`g`, then the
canonical extension {lean}`ψ` of {lean}`χ` satisfies {lean}`ψ (x ^ j) = ψ x` for every {lean}`x`. -/
theorem IsCanonicalExtension.apply_pow_eq_self (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) {j : ℕ}
    (hj : j.Coprime (Nat.card (Γ ⋊[φ] S))) (hχj : ∀ g, χ (g ^ j) = χ g) (x : Γ ⋊[φ] S) :
    ψ (x ^ j) = ψ x := by
  have h := hψ.apply_pow hj
  rw [show (fun g => χ (g ^ j)) = χ from funext hχj] at h
  exact congrFun ((existsUnique_canonicalExtension hcop hχ hψ.apply_aut).unique h hψ) x

omit [Finite Γ] [Finite S] in
/-- A power $`j'` that is $`1` modulo $`|\Gamma|` and {lean}`j` modulo $`|S|`, for {lean}`j` coprime
to $`|S|`: it fixes every function on {lean}`Γ`, agrees with {lean}`j` on {lean}`S`, and is coprime
to $`|\Gamma \rtimes S|`. -/
private theorem exists_pow_eq_self_and_pow_eq (hcop : (Nat.card Γ).Coprime (Nat.card S)) {j : ℕ}
    (hj : j.Coprime (Nat.card S)) :
    ∃ j' : ℕ, j'.Coprime (Nat.card (Γ ⋊[φ] S)) ∧ (∀ g : Γ, g ^ j' = g) ∧
      ∀ s : S, s ^ j' = s ^ j := by
  obtain ⟨j', h₁, h₂⟩ := Nat.chineseRemainder hcop 1 j
  rw [SemidirectProduct.card]
  refine ⟨j', Nat.Coprime.mul_right ?_ ?_, fun g => ?_, fun s => ?_⟩
  · rw [Nat.Coprime, h₁.gcd_eq, Nat.gcd_one_left]
  · rwa [Nat.Coprime, h₂.gcd_eq]
  · rw [← pow_mod_natCard, h₁, pow_mod_natCard, pow_one]
  · rw [← pow_mod_natCard, h₂, pow_mod_natCard]

/-- *Power maps of {lean}`S` on a commuting coset representative.* For $`|\Gamma|` and $`|S|`
coprime, {lean}`j` coprime to $`|S|` and $`g \in \Gamma` fixed by {lean}`s`, the canonical extension
{lean}`ψ` of an {lean}`S`-invariant irreducible character satisfies
{lean}`ψ (inr (s ^ j) * inl g) = ψ (inr s * inl g)`. -/
theorem IsCanonicalExtension.apply_inr_pow_mul_inl (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) {j : ℕ} (hj : j.Coprime (Nat.card S)) {s : S} {g : Γ}
    (hg : φ s g = g) : ψ (inr (s ^ j) * inl g) = ψ (inr s * inl g) := by
  obtain ⟨j', hj', hΓ, hS⟩ := exists_pow_eq_self_and_pow_eq (φ := φ) hcop hj
  rw [← hψ.apply_pow_eq_self hcop hχ hj' (fun g => by rw [hΓ]) (inr s * inl g),
    inr_mul_inl_pow hg, hS, hΓ]

/-- *The field of values of the canonical extension* (Glauberman 1968, Theorem 2 (b), p. 1470). For
$`|\Gamma|` and $`|S|` coprime, the canonical extension {lean}`ψ` of an {lean}`S`-invariant
irreducible character {lean}`χ` has the same field of values:
$`\mathbb{Q}(\psi) = \mathbb{Q}(\chi)`. -/
theorem IsCanonicalExtension.adjoin_range_eq (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) :
    adjoin ℚ (Set.range ψ) = adjoin ℚ (Set.range χ) := by
  have : NeZero (Nat.card (Γ ⋊[φ] S)) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨K, ζ, _, hζ⟩ := HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension ℚ
    (M := k) (Nat.card (Γ ⋊[φ] S))
  have := IsCyclotomicExtension.isGalois {Nat.card (Γ ⋊[φ] S)} ℚ K
  have hΓ : Monoid.exponent Γ ∣ Nat.card (Γ ⋊[φ] S) :=
    (Group.exponent_dvd_nat_card (G := Γ)).trans
      (SemidirectProduct.card (φ := φ) ▸ dvd_mul_right _ _)
  refine le_antisymm ?_ (adjoin.mono _ _ _ ?_)
  · rw [hζ.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer
        (Group.exponent_dvd_nat_card (G := Γ ⋊[φ] S))
        (irreducibleCharacters_subset_virtualCharacters (isCanonicalExtension_iff.1 hψ).1),
      hζ.adjoin_range_eq_map_fixedField_cyclotomicPowerStabilizer hΓ
        (irreducibleCharacters_subset_virtualCharacters hχ)]
    exact map_mono _ (IntermediateField.fixedField_le fun σ hσ =>
      (IsPrimitiveRoot.mem_cyclotomicPowerStabilizer_iff _ _ _ _).2 <|
        hψ.apply_pow_eq_self hcop hχ (ZMod.val_coe_unit_coprime _)
          ((IsPrimitiveRoot.mem_cyclotomicPowerStabilizer_iff _ _ _ _).1 hσ))
  · rintro _ ⟨g, rfl⟩
    exact ⟨inl g, congrFun (isCanonicalExtension_iff.1 hψ).2.1 g⟩

/-- *The canonical extension is integer-valued on {lean}`S`* (Glauberman 1968, Theorem 2 (b), p.
1470). For $`|\Gamma|` and $`|S|` coprime, the canonical extension {lean}`ψ` of an
{lean}`S`-invariant irreducible character takes an integer value at every element of {lean}`S`. -/
theorem IsCanonicalExtension.exists_int_eq_apply_inr (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ : Γ → k} (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k}
    (hψ : IsCanonicalExtension φ χ ψ) (s : S) :
    ∃ z : ℤ, ψ (inr s) = z :=
  exists_int_eq_of_forall_apply_pow_eq
    (comp_mem_virtualCharacters _
      (irreducibleCharacters_subset_virtualCharacters (isCanonicalExtension_iff.1 hψ).1))
    (fun j hj t => by
      simpa only [Function.comp_apply, map_one, mul_one] using
        hψ.apply_inr_pow_mul_inl hcop hχ hj (s := t) (map_one _))
    s

/-- *Values of the canonical extension* (Glauberman 1968, Theorem 2 (b), p. 1470). For $`|\Gamma|`
and $`|S|` coprime, the canonical extension {lean}`ψ` of an {lean}`S`-invariant irreducible
character {lean}`χ` has the same field of values as {lean}`χ`, and its values on {lean}`S` are
integers. -/
theorem canonicalExtension_values (hcop : (Nat.card Γ).Coprime (Nat.card S)) {χ : Γ → k}
    (hχ : χ ∈ irreducibleCharacters k Γ) {ψ : Γ ⋊[φ] S → k} (hψ : IsCanonicalExtension φ χ ψ) :
    adjoin ℚ (Set.range ψ) = adjoin ℚ (Set.range χ) ∧ ∀ s : S, ∃ z : ℤ, ψ (inr s) = z :=
  ⟨hψ.adjoin_range_eq hcop hχ, hψ.exists_int_eq_apply_inr hcop hχ⟩

end TauCeti
