/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.FiniteOrder
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on character values

A character value $`\chi(g)` at an element with $`g^n = 1` is a sum of $`n`-th roots of unity, the
eigenvalues of $`\rho g`, weighted by the dimensions of the generalized eigenspaces. A ring
endomorphism $`\sigma` of the coefficient field fixes those dimensions, which enter as natural
numbers, so it acts on $`\chi(g)` only through its action on the roots of unity. The roots of unity
form a cyclic group, so $`\sigma` acts on them as a power map $`\mu \mapsto \mu^j`, and then
$`\sigma(\chi(g)) = \sum \dim(V_\mu) \cdot \mu^j = \chi(g^j)`: *the Galois action on character
values is by power maps of the group element*.

This file proves that identity, first for an arbitrary ring endomorphism of an algebraically closed
field, over any field containing a primitive root of the requisite order, and then, over
$`\mathbb{C}`, with the exponent $`j` supplied by Mathlib's cyclotomic character
{name}`IsPrimitiveRoot.autToPow`, which reads it off a chosen primitive root of unity and an algebra
automorphism. A field automorphism of $`\mathbb{C}` is automatically $`\mathbb{Q}`-linear, so
{lean}`ℂ ≃ₐ[ℚ] ℂ` is the group of field automorphisms of $`\mathbb{C}`; the endomorphism statement
above is the more general one, since a $`\mathbb{Q}`-linear ring homomorphism {lean}`ℂ →+* ℂ` is an
embedding but need not be surjective.

Complex conjugation is the instance $`j = n - 1` of all this, and gives back
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.Values")}`Representation.conj_char_eq_char_inv`,
$`\operatorname{conj}(\chi(g)) = \chi(g^{-1})`.

For a field containing a primitive root, {name}`IsAlgClosed.lift` extends the coefficient
endomorphism to an embedding of its algebraic closure, where the eigenvalue argument applies;
{name}`Representation.character_baseChange` then descends the trace identity.

Two consequences are recorded: $`\chi(g)` and $`\chi(g^j)` are conjugate algebraic numbers over
$`\mathbb{Q}` (they satisfy {name}`IsConjRoot` over $`\mathbb{Q}`), and a character value that is
rational is unchanged by the power maps that automorphisms of $`\mathbb{C}` realize. For a
representation already defined over
$`\mathbb{Q}`, base change to {lean}`AlgebraicClosure ℚ` realizes every coprime power and then
descends the resulting character identity back to $`\mathbb{Q}`.

Conversely, over a normal extension of $`\mathbb{Q}`, every power coprime to $`n` is realized on a
primitive $`n`-th root by an algebra automorphism. After base change to {lean}`AlgebraicClosure ℚ`,
this gives coprime-power invariance for characters of representations defined over $`\mathbb{Q}`.
This does not assert the analogous realization by an automorphism of $`\mathbb{C}`.

## Main statements

* {forward}`Representation.map_character_eq_character_pow`: if $`\sigma` raises every $`n`-th root
  of unity to the $`j`-th power and $`g^n = 1`, then $`\sigma (\chi(g)) = \chi(g^j)`. The variant
  {forward}`Representation.map_character_eq_character_pow_of_isPrimitiveRoot` witnesses the power on
  a single primitive root of unity.
* {forward}`Representation.map_ofCharacter_eq_powMap`: on a group of exponent dividing $`n` the
  Galois twist $`\sigma \circ \chi` is the power-map twist {name}`TauCeti.ClassFunction.powMap` $`j`
  of the class function of $`\chi`, so the twist is an operation on {name}`TauCeti.ClassFunction`
  $`k` $`G`.
* {forward}`FDRep.map_character_eq_character_pow_of_isPrimitiveRoot`: over $`\mathbb{C}`, a field
  automorphism $`f` of $`\mathbb{C}` sends $`\chi(g)` to $`\chi(g^j)`, with $`j` the cyclotomic
  exponent {name}`IsPrimitiveRoot.autToPow` attaches to $`f`.
* {forward}`FDRep.isConjRoot_character_pow`: $`\chi(g)` and $`\chi(g^j)` are conjugate over
  $`\mathbb{Q}`.
* {forward}`FDRep.character_pow_eq_character_of_mem_range`: a rational character value is unchanged
  by the power maps that automorphisms of $`\mathbb{C}` realize.
* {forward}`FDRep.character_pow_eq_character_of_coprime`: a rational representation has equal
  character values on coprime powers.
* {forward}`FDRep.character_eq_of_zpowers_eq`: a rational character has the same value on elements
  that generate the same cyclic subgroup.

## References

* I. M. Isaacs, _Character Theory of Finite Groups_ (1976), Lemma 9.16.
* J.-P. Serre, _Linear Representations of Finite Groups_ (1977), Section 12.4.
-/

public section

open Module Polynomial

open TauCeti (ClassFunction)

universe u v w

namespace Representation

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k] [Monoid G]
  [AddCommGroup V] [Module k V]

/-- *The Galois action on character values is by power maps.* If $`g^n = 1` and the ring
endomorphism {lean}`σ` of the coefficient field raises every {lean}`n`-th root of unity to the
{lean}`j`-th power, then $`\sigma (\chi(g)) = \chi(g^j)`. For finite-dimensional {lean}`V`, the
eigenvalues of {lean}`ρ g` are {lean}`n`-th roots of unity, and {lean}`σ` fixes the dimensions of
the generalized eigenspaces they are weighted by. If {lean}`V` is not finite-dimensional,
{lean}`ρ.character` is identically $`0`, since {name}`LinearMap.trace` is $`0` by convention, and
the identity holds trivially. -/
theorem map_character_eq_character_pow (ρ : Representation k G V) {g : G} {n j : ℕ}
    (hg : g ^ n = 1) (σ : k →+* k) (hσ : ∀ μ : k, μ ^ n = 1 → σ μ = μ ^ j) :
    σ (ρ.character g) = ρ.character (g ^ j) := by
  simp only [Representation.character, map_pow]
  exact Module.End.map_trace_eq_trace_pow (by rw [← map_pow, hg, map_one]) σ hσ

omit [IsAlgClosed k] in
/-- *The Galois action on character values is by power maps*, in the form where the power {lean}`j`
is witnessed on a single primitive {lean}`n`-th root of unity: if {lean}`σ ζ = ζ ^ j` for a
primitive {lean}`n`-th root of unity {lean}`ζ` and $`g^n = 1`, then $`\sigma (\chi(g)) = \chi(g^j)`.
The coefficient field need not be algebraically closed. If {lean}`V` is not finite-dimensional,
{lean}`ρ.character` is identically $`0`, since {name}`LinearMap.trace` is $`0` by convention, and
the identity holds trivially. -/
theorem map_character_eq_character_pow_of_isPrimitiveRoot (ρ : Representation k G V) {g : G}
    {n j : ℕ} [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) (hg : g ^ n = 1)
    (σ : k →+* k) (hσ : σ ζ = ζ ^ j) :
    σ (ρ.character g) = ρ.character (g ^ j) := by
  let L := AlgebraicClosure k
  let ι : k →+* L := algebraMap k L
  -- Lift the coefficient endomorphism to an embedding of the algebraic closure. The target
  -- algebra structure is twisted only while constructing the lift.
  obtain ⟨τ, hτ⟩ : ∃ τ : L →+* L, ∀ x : k, τ (ι x) = ι (σ x) := by
    -- The copy separates the source and target algebra structures.
    let : IsAlgClosed (ULift.{0} L) :=
      IsAlgClosed.of_ringEquiv L _ ULift.ringEquiv.symm
    let : Algebra k (ULift.{0} L) :=
      (ULift.ringEquiv.symm.toRingHom.comp (ι.comp σ)).toAlgebra
    let τ := IsAlgClosed.lift (R := k) (S := L) (M := ULift.{0} L)
    refine ⟨ULift.ringEquiv.toRingHom.comp τ.toRingHom, fun x => ?_⟩
    exact congrArg ULift.down (τ.commutes x)
  have hroot : IsPrimitiveRoot (ι ζ) n := hζ.map_of_injective ι.injective
  have hpower : τ (ι ζ) = (ι ζ) ^ j := by rw [hτ, hσ, map_pow]
  have hmap := map_character_eq_character_pow (ρ.baseChange L) hg τ
    (fun μ hμ => hroot.map_eq_pow τ hpower hμ)
  simp only [character_baseChange] at hmap
  apply ι.injective
  exact (hτ (ρ.character g)).symm.trans hmap

end Representation

section ClassFunction

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k] [Group G]
  [AddCommGroup V] [Module k V]

/-- *The Galois twist of a character is the power-map twist of its class function.* On a group of
exponent dividing {lean}`n`, the composite $`\sigma \circ \chi` is
{name}`TauCeti.ClassFunction.powMap` $`j` applied to the class function of $`\chi`. This is the form
in which a Galois group acts on {lean}`ClassFunction k G`. If {lean}`V` is not finite-dimensional,
{lean}`ClassFunction.ofCharacter ρ` is $`0`, since {name}`LinearMap.trace` is $`0` by convention,
and both sides vanish. -/
theorem Representation.map_ofCharacter_eq_powMap (ρ : Representation k G V) {n j : ℕ}
    (hG : ∀ g : G, g ^ n = 1) (σ : k →+* k)
    (hσ : ∀ μ : k, μ ^ n = 1 → σ μ = μ ^ j) :
    σ ∘ (ClassFunction.ofCharacter ρ).val =
      (ClassFunction.powMap j (ClassFunction.ofCharacter ρ)).val := by
  funext g
  simp only [Function.comp_apply, ClassFunction.powMap_apply, ClassFunction.ofCharacter_apply]
  exact Representation.map_character_eq_character_pow ρ (hG g) σ hσ

end ClassFunction

namespace FDRep

variable {G : Type v} [Monoid G]

/-- *The Galois action on character values is by power maps.* If $`g^n = 1` and the ring
endomorphism {lean}`σ` of the algebraically closed coefficient field raises every {lean}`n`-th root
of unity to the {lean}`j`-th power, then $`\sigma (\chi(g)) = \chi(g^j)`. -/
theorem map_character_eq_character_pow {k : Type u} [Field k] [IsAlgClosed k] (X : FDRep k G)
    {g : G} {n j : ℕ} (hg : g ^ n = 1) (σ : k →+* k) (hσ : ∀ μ : k, μ ^ n = 1 → σ μ = μ ^ j) :
    σ (X.character g) = X.character (g ^ j) :=
  Representation.map_character_eq_character_pow X.ρ hg σ hσ

/-- *The Galois action on complex character values is by power maps*, with the power supplied by the
cyclotomic character {name}`IsPrimitiveRoot.autToPow`: a field automorphism {lean}`f` of
$`\mathbb{C}`, which is the same thing as a $`\mathbb{Q}`-algebra automorphism, acts on the roots of
unity of order dividing {lean}`n` as $`\zeta \mapsto \zeta^j` for a unique $`j` in
{lean}`(ZMod n)ˣ`, and then $`f (\chi(g)) = \chi(g^j)` whenever $`g^n = 1`. -/
theorem map_character_eq_character_pow_of_isPrimitiveRoot (X : FDRep ℂ G) {n : ℕ}
    [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {g : G} (hg : g ^ n = 1) (f : ℂ ≃ₐ[ℚ] ℂ) :
    f (X.character g) = X.character (g ^ ((hζ.autToPow ℚ f : ZMod n).val)) :=
  FDRep.map_character_eq_character_pow X hg f.toAlgHom.toRingHom
    fun _ hμ => IsPrimitiveRoot.map_eq_pow hζ _ (hζ.autToPow_spec ℚ f).symm hμ

/-- *A character value and its power-map twist are conjugate algebraic numbers*: $`\chi(g)` and
$`\chi(g^j)` have the same minimal polynomial over $`\mathbb{Q}`, being images of one another under
a field automorphism of $`\mathbb{C}`. -/
theorem isConjRoot_character_pow (X : FDRep ℂ G) {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {g : G} (hg : g ^ n = 1) (f : ℂ ≃ₐ[ℚ] ℂ) :
    IsConjRoot ℚ (X.character g) (X.character (g ^ ((hζ.autToPow ℚ f : ZMod n).val))) := by
  rw [← FDRep.map_character_eq_character_pow_of_isPrimitiveRoot X hζ hg f]
  exact isConjRoot_of_algEquiv _ f

/-- *A rational character value is fixed by the power maps that automorphisms of $`\mathbb{C}`
realize*: if $`\chi(g)` is rational then $`\chi(g^j) = \chi(g)` for every $`j` coming from a field
automorphism of $`\mathbb{C}`. -/
theorem character_pow_eq_character_of_mem_range (X : FDRep ℂ G) {n : ℕ} [NeZero n]
    {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {g : G} (hg : g ^ n = 1) (f : ℂ ≃ₐ[ℚ] ℂ)
    (hχ : X.character g ∈ (algebraMap ℚ ℂ).range) :
    X.character (g ^ ((hζ.autToPow ℚ f : ZMod n).val)) = X.character g := by
  obtain ⟨q, hq⟩ := hχ
  rw [← FDRep.map_character_eq_character_pow_of_isPrimitiveRoot X hζ hg f, ← hq, AlgEquiv.commutes]

/-- *Rational characters are invariant under coprime power maps.* A representation defined over
$`\mathbb{Q}` has $`\chi(g^j) = \chi(g)` whenever $`g^n = 1` and {lean}`j` is coprime to {lean}`n`.
-/
theorem character_pow_eq_character_of_coprime (X : FDRep ℚ G) {g : G} {n j : ℕ}
    (hg : g ^ n = 1) (hj : n.Coprime j) :
    X.character (g ^ j) = X.character g := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_left] at hj; rw [hj, pow_one]
  have : NeZero n := ⟨hn⟩
  let K := AlgebraicClosure ℚ
  let Y : FDRep K G := FDRep.of (Representation.baseChange K X.ρ)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨σ, hσ⟩ := hζ.exists_algEquiv_apply_eq_pow_of_coprime hj
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  have hmap : σ (Y.character g) = Y.character (g ^ j) :=
    Representation.map_character_eq_character_pow_of_isPrimitiveRoot Y.ρ hζ hg
      σ.toAlgHom.toRingHom hσ
  have hY (x : G) : Y.character x = algebraMap ℚ K (X.character x) := by
    rw [FDRep.character, FDRep.of_ρ']
    exact Representation.character_baseChange X.ρ x
  apply (algebraMap ℚ K).injective
  rw [← hY, ← hY, ← hmap, hY]
  exact σ.commutes (X.character g)

/-- A rational character has the same value on two elements that generate the same cyclic
subgroup. -/
theorem character_eq_of_zpowers_eq {G : Type u} [Group G] [Finite G]
    (X : FDRep ℚ G) {g x : G} (h : Subgroup.zpowers x = Subgroup.zpowers g) :
    X.character x = X.character g := by
  have hx : x ∈ Submonoid.powers g :=
    mem_powers_iff_mem_zpowers.mpr <| h.le (Subgroup.mem_zpowers x)
  obtain ⟨j, rfl⟩ := hx
  have hord : orderOf (g ^ j) = orderOf g := by
    rw [← Nat.card_zpowers, h, Nat.card_zpowers]
  have hcop : (orderOf g).Coprime j := by
    rw [orderOf_pow] at hord
    exact Nat.coprime_iff_gcd_eq_one.mpr <|
      (Nat.div_eq_self.mp hord).resolve_left (orderOf_pos g).ne'
  exact X.character_pow_eq_character_of_coprime (pow_orderOf_eq_one g) hcop

end FDRep
