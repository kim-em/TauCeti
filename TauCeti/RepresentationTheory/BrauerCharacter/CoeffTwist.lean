/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Recognition
public import TauCeti.RepresentationTheory.CoeffTwist.Charpoly
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.Charpoly.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois stability of modular representations

Let $`k` be a field of characteristic $`p` containing a primitive $`m`-th root of unity, $`G` a
finite group in which the order of every $`p`-regular element divides $`m`, and $`\sigma` a ring
automorphism of $`k` fixing the $`m`-th roots of unity (for instance an element of
$`\operatorname{Gal}(k / \mathbb{F}_p(\zeta_m))`). For a finite-dimensional representation $`\rho`
of $`G` over $`k`, the $`\sigma`-twist $`\rho^{\sigma}` ({name}`Representation.coeffTwist`) has the
same Brauer character as $`\rho`: at a $`p`-regular $`g`, $`\rho(g)` is diagonal with $`m`-th roots
of unity on the diagonal, which $`\sigma` fixes. By recognition, $`\rho^{\sigma}` and $`\rho` have
the same composition factors, and if $`\rho` is semisimple (in particular, simple) then
$`\rho^{\sigma} \cong \rho`: every semisimple representation is $`\sigma`-stable. This feeds the
proof that finite fields with enough roots of unity are splitting fields
({name (scope := "TauCeti.RepresentationTheory.BrauerCharacter.FiniteFieldSplitting")}`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`).

The characteristic polynomial of $`\rho^{\sigma}(g)` is that of $`\rho(g)` with $`\sigma` applied to
its coefficients ({name}`Representation.charpoly_coeffTwist_apply`). At a $`p`-regular $`g` those
coefficients are fixed by $`\sigma`; at an arbitrary $`g`, the characteristic polynomial of
$`\rho(g)` is determined by that of its $`p`-regular power $`\rho(g)^{p^a}`
({name}`LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq`).

## Main results

* {forward}`Representation.charpoly_coeffTwist_apply_eq_of_orderOf_dvd`: at an element of order
  dividing $`m`, $`\rho^{\sigma}(g)` and $`\rho(g)` have the same characteristic polynomial.
* {forward}`Representation.charpoly_coeffTwist_apply_eq`: in characteristic $`p`, the same holds at
  every element of $`G`.
* {forward}`Representation.brauerCharacter_coeffTwist`: $`\rho^{\sigma}` and $`\rho` have the same
  Brauer character.
* {forward}`Representation.nonempty_equiv_semisimplification_coeffTwist`: $`\rho^{\sigma}` and
  $`\rho` have the same composition factors with multiplicity.
* {forward}`Representation.nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation`: a semisimple
  $`\rho` is $`\sigma`-stable, $`\rho^{\sigma} \cong \rho`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Cambridge University Press (2016),
  Theorem 10.2.2, p. 176, for recognition by Brauer characters.
-/

public section

open Module Polynomial

namespace Representation

open TauCeti

variable {k L G V : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {σ : k ≃+* k} {ρ : Representation k G V}

/-- *The twist by an automorphism fixing the {lean}`m`-th roots of unity keeps the characteristic
polynomial at an element of order dividing {lean}`m`.* If {lean}`k` contains a primitive
{lean}`m`-th root of unity, {lean}`σ` fixes the {lean}`m`-th roots of unity and
{lean}`orderOf g ∣ m`, then $`\rho^{\sigma}(g)` and $`\rho(g)` have the same characteristic
polynomial. -/
theorem charpoly_coeffTwist_apply_eq_of_orderOf_dvd [HasEnoughRootsOfUnity k m]
    (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) {g : G} (hgm : orderOf g ∣ m) :
    (ρ.coeffTwist σ g).charpoly = (ρ g).charpoly := by
  obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul (ρ := ρ) hgm
  rw [charpoly_coeffTwist_apply, LinearMap.charpoly_eq_prod_of_apply_eq_smul b hb,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [hσ _ (hd i)]

/-- *The twist by an automorphism fixing the {lean}`m`-th roots of unity keeps every characteristic
polynomial.* Let {lean}`k` be a field of characteristic {lean}`p` containing a primitive
{lean}`m`-th root of unity, and {lean}`G` a finite group in which the order of every
{lean}`p`-regular element divides {lean}`m`. If {lean}`σ` fixes the {lean}`m`-th roots of unity,
then $`\rho^{\sigma}(g)` and $`\rho(g)` have the same characteristic polynomial at every {lean}`g`.
-/
theorem charpoly_coeffTwist_apply_eq (p : ℕ) [Finite G] [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) (g : G) :
    (ρ.coeffTwist σ g).charpoly = (ρ g).charpoly := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, n, hpn, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos_iff.2 (isOfFinOrder_of_finite g)).ne' p hp.one_lt.ne'
  -- `g ^ (p ^ a)` is `p`-regular, of order `n`.
  have hs : orderOf (g ^ p ^ a) = n := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hn ▸ dvd_mul_right _ _), hn,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hcop : p.Coprime (orderOf (g ^ p ^ a)) := hs ▸ (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  refine LinearMap.charpoly_eq_of_charpoly_pow_char_pow_eq p (k := a) ?_
  rw [← map_pow, ← map_pow]
  exact charpoly_coeffTwist_apply_eq_of_orderOf_dvd hσ (hdvd _ hcop)

/-- *The twist by an automorphism fixing the {lean}`m`-th roots of unity keeps the Brauer
character.* If {lean}`k` contains a primitive {lean}`m`-th root of unity, the order of every
{lean}`p`-regular element of {lean}`G` divides {lean}`m`, and {lean}`σ` fixes the {lean}`m`-th roots
of unity, then $`\rho^{\sigma}` and {lean}`ρ` have the same Brauer character. -/
theorem brauerCharacter_coeffTwist (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) :
    (ρ.coeffTwist σ).brauerCharacter p τ = ρ.brauerCharacter p τ := by
  ext g
  by_cases hg : p.Coprime (orderOf g)
  · rw [brauerCharacter_of_coprime p τ _ hg, brauerCharacter_of_coprime p τ _ hg,
      charpoly_coeffTwist_apply_eq_of_orderOf_dvd hσ (hdvd g hg)]
  · rw [brauerCharacter_of_not_coprime p τ _ hg, brauerCharacter_of_not_coprime p τ _ hg]

/-- *Twisting keeps the composition factors.* Let {lean}`k` be a field of characteristic {lean}`p`
containing a primitive {lean}`m`-th root of unity, and {lean}`G` a finite group in which the order
of every {lean}`p`-regular element divides {lean}`m`. If {lean}`σ` fixes the {lean}`m`-th roots of
unity, then $`\rho^{\sigma}` and {lean}`ρ` have the same composition factors with multiplicity, that
is, equivalent semisimplifications. -/
theorem nonempty_equiv_semisimplification_coeffTwist (p : ℕ) [Finite G] [Fact p.Prime]
    [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ) :
    Nonempty ((ρ.coeffTwist σ).semisimplification.Equiv ρ.semisimplification) :=
  (nonempty_equiv_semisimplification_iff_charpoly_eq _ _).2
    (charpoly_coeffTwist_apply_eq p hdvd hσ)

/-- *Galois stability of semisimple representations.* Let {lean}`k` be a field of characteristic
{lean}`p` containing a primitive {lean}`m`-th root of unity, and {lean}`G` a finite group in which
the order of every {lean}`p`-regular element divides {lean}`m`. If {lean}`σ` fixes the {lean}`m`-th
roots of unity, then every semisimple (in particular, every simple) finite-dimensional
representation {lean}`ρ` of {lean}`G` over {lean}`k` is {lean}`σ`-stable:
$`\rho^{\sigma} \cong \rho`. -/
theorem nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation (p : ℕ) [Finite G]
    [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) (hσ : ∀ ζ : k, ζ ^ m = 1 → σ ζ = ζ)
    [ρ.IsSemisimpleRepresentation] : Nonempty ((ρ.coeffTwist σ).Equiv ρ) :=
  have : (ρ.coeffTwist σ).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_coeffTwist_iff.2 ‹_›
  nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation _ _
    (charpoly_coeffTwist_apply_eq p hdvd hσ)

end Representation
