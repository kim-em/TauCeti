/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of the CM norm-one torus tame for a modulus

For a Dedekind domain $`R`, an ideal $`\mathfrak{m}` of $`R` and characters $`\psi_v` of the residue
units at the places $`v` of a finite set $`Q` of places dividing $`\mathfrak{m}`, the product
$`x \mapsto \prod_{v \in Q} \psi_v(x \bmod v)` is a character of $`(R / \mathfrak{m})^x`.

Let $`E` be a CM field with CM type $`\Phi`, and $`U` the ideles of $`E` of norm one to the maximal
real subfield. For an ideal $`\mathfrak{m}` of $`\mathcal{O}_E`, a character $`\nu : U \to S^1` is
_tame for $`\mathfrak{m}`_ with weight $`d` and character $`\chi` of
$`(\mathcal{O}_E / \mathfrak{m})^x` if $`\mathfrak{m} \ne \mathcal{O}_E` and $`\nu` has weight $`d`
and a tame part $`\psi` on the primes dividing $`\mathfrak{m}`, nontrivial at each of them, with
$`\chi(x) = \prod_{v \mid \mathfrak{m}} \psi_v(x \bmod v)`. The inverse of $`\nu` is then tame for
$`\mathfrak{m}` with weight $`-d` and character $`\chi^{-1}`, and multiplying $`\nu` by a character
of weight $`d'` with trivial tame part keeps it tame for $`\mathfrak{m}`, with weight $`d + d'` and
the same character $`\chi`.

## Main definitions

* {forward}`TauCeti.tamePartCharacter`: the character $`x \mapsto \prod_{v \in Q} \psi_v(x \bmod v)`
  of $`(R / \mathfrak{m})^x`.
* {forward}`TauCeti.CMType.IsTameFor`: $`\nu` is tame for $`\mathfrak{m}` with weight $`d` and
  character $`\chi`.

## Main results

* {forward}`TauCeti.CMType.isTameFor_iff`: the defining conditions of
  {forward (full := TauCeti.CMType.IsTameFor)}`IsTameFor`.
* {forward}`TauCeti.CMType.HasWeightTamePart.isTameFor`: a tame part on the primes dividing
  $`\mathfrak{m}`, nontrivial at each of them, makes the character tame for $`\mathfrak{m}`.
* {forward}`TauCeti.CMType.HasWeightTamePart.isTameFor_prod_asIdeal`: a nontrivial tame part on a
  nonempty finite set $`S` of places makes the character tame for $`\prod_{v \in S} v`.
* {forward}`TauCeti.CMType.IsTameFor.inv`, {forward}`TauCeti.CMType.IsTameFor.mul`: closure under
  inverses and under products with characters of trivial tame part.

## References

* Ported from the source's definition New.Modulus.charOfTamePart (here
  {forward}`TauCeti.tamePartCharacter`), the source's definition New.Exchange.IsTameFor (here
  {forward}`TauCeti.CMType.IsTameFor`), the source's lemma New.Exchange.IsTameFor.inv (here
  {forward}`TauCeti.CMType.IsTameFor.inv`) and the source's lemma New.Exchange.IsTameFor.mul (here
  {forward}`TauCeti.CMType.IsTameFor.mul`) in
  [src/Lib/ClassField/HeckeCharacter/TameModulus.lean][TameModulus] of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0), which descends from lsernau/grh-lean.

[TameModulus]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/HeckeCharacter/TameModulus.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields

namespace TauCeti

section TamePartCharacter

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The character $`x \mapsto \prod_{v \in Q} \psi_v(x \bmod v)` of $`(R / \mathfrak{m})^x`, for
characters $`\psi_v` of the units of the residue fields of the completions at the places $`v \in Q`,
all of which divide {lean}`𝔪`. -/
noncomputable def tamePartCharacter {M : Type*} [CommMonoid M] (𝔪 : Ideal R)
    {Q : Finset (HeightOneSpectrum R)} (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M) :
    (R ⧸ 𝔪)ˣ →* M :=
  ∏ v : Q, (ψ v).comp (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom)

/-- The value of {lean}`tamePartCharacter 𝔪 hQ ψ` at {lean}`x` is the product over $`v \in Q` of
$`\psi_v` at the residue of {lean}`x` at $`v`. -/
@[simp]
theorem tamePartCharacter_apply {M : Type*} [CommMonoid M] (𝔪 : Ideal R)
    {Q : Finset (HeightOneSpectrum R)} (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M)
    (x : (R ⧸ 𝔪)ˣ) :
    tamePartCharacter 𝔪 hQ ψ x =
      ∏ v : Q, ψ v (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom x) := by
  simp [tamePartCharacter, MonoidHom.finsetProd_apply]

end TamePartCharacter

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The character {lean}`ν` of the norm-one ideles is *tame for {lean}`𝔪`* with weight {lean}`d` and
character {lean}`χ` of $`(\mathcal{O}_E / \mathfrak{m})^x`: $`\mathfrak{m} \ne \mathcal{O}_E`, and
{lean}`ν` has weight {lean}`d` and a tame part $`\psi` on the set $`Q` of primes dividing {lean}`𝔪`,
with $`\psi_v \ne 1` for every $`v \in Q`, such that $`\chi(x) = \prod_{v \in Q} \psi_v(x \bmod v)`.
-/
def IsTameFor (Φ : CMType E) (𝔪 : Ideal (𝓞 E)) (ν : U →ₜ* Circle) (d : InfinitePlace E → ℤ)
    (χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle) : Prop :=
  𝔪 ≠ ⊤ ∧ ∃ (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
    Φ.HasWeightTamePart d ψ ν ∧ (∀ v, ψ v ≠ 1) ∧
      χ = tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ

variable {𝔪 : Ideal (𝓞 E)}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle} {d : InfinitePlace E → ℤ}
  {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- {lean}`ν` is tame for {lean}`𝔪` with weight {lean}`d` and character {lean}`χ` exactly when
$`\mathfrak{m} \ne \mathcal{O}_E` and there is a tame part $`\psi` of {lean}`ν` of weight {lean}`d`
on the set $`Q` of primes dividing {lean}`𝔪`, nontrivial at each of them, with
$`\chi = \operatorname{tamePartCharacter}(\mathfrak{m}_{\psi})`. -/
theorem isTameFor_iff : Φ.IsTameFor 𝔪 ν d χ ↔
    𝔪 ≠ ⊤ ∧ ∃ (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
      (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
      Φ.HasWeightTamePart d ψ ν ∧ (∀ v, ψ v ≠ 1) ∧
        χ = tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ :=
  Iff.rfl

/-- A character with weight {lean}`d` and a tame part {lean}`ψ` on the set {lean}`Q` of primes
dividing a proper ideal {lean}`𝔪`, nontrivial at each of them, is tame for {lean}`𝔪` with weight
{lean}`d` and the character {lean}`tamePartCharacter 𝔪 _ ψ` of $`(\mathcal{O}_E / \mathfrak{m})^x`.
-/
theorem HasWeightTamePart.isTameFor {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (h : Φ.HasWeightTamePart d ψ ν) (hψ : ∀ v, ψ v ≠ 1) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
    (h𝔪 : 𝔪 ≠ ⊤) : Φ.IsTameFor 𝔪 ν d (tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ) :=
  isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ, h, hψ, rfl⟩

/-- A character with a tame part {lean}`ψ` on a nonempty finite set {lean}`S` of places, nontrivial
at each of them, is tame for the modulus $`\prod_{v \in S} v`, with the character
$`x \mapsto \prod_{v \in S} \psi_v(x \bmod v)`: the primes dividing $`\prod_{v \in S} v` are the
places of {lean}`S`.
-/
theorem HasWeightTamePart.isTameFor_prod_asIdeal {S : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (h : Φ.HasWeightTamePart d ψ ν) (hψ : ∀ v, ψ v ≠ 1) (hS : S.Nonempty) :
    Φ.IsTameFor (∏ v ∈ S, v.asIdeal) ν d
      (tamePartCharacter _ (fun _ hv ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 hv) ψ) := by
  obtain ⟨v, hv⟩ := hS
  exact h.isTameFor hψ (fun _ ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.symm) fun htop ↦
    v.isPrime.ne_top (top_le_iff.1 (htop ▸ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 hv))

namespace IsTameFor

/-- If some character is tame for {lean}`𝔪`, then $`\mathfrak{m} \ne 0`. -/
theorem ne_bot (h : Φ.IsTameFor 𝔪 ν d χ) : 𝔪 ≠ ⊥ := by
  rintro rfl
  obtain ⟨-, Q, hQ, -⟩ := isTameFor_iff.1 h
  exact Set.infinite_univ (Q.finite_toSet.subset fun v _ ↦ (hQ v).2 bot_le)

/-- If {lean}`ν` is tame for {lean}`𝔪` with weight {lean}`d` and character {lean}`χ`, then
$`\nu^{-1}` is tame for {lean}`𝔪` with weight $`-d` and character $`\chi^{-1}`. -/
theorem inv (h : Φ.IsTameFor 𝔪 ν d χ) : Φ.IsTameFor 𝔪 ν⁻¹ (-d) χ⁻¹ := by
  obtain ⟨h𝔪, Q, hQ, ψ, hν, hψ, rfl⟩ := isTameFor_iff.1 h
  refine isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ⁻¹, hν.inv, fun v ↦ inv_ne_one.2 (hψ v), ?_⟩
  ext x
  simp

/-- If {lean}`ν` is tame for {lean}`𝔪` with weight {lean}`d` and character {lean}`χ`, and {lean}`ν'`
has weight {lean}`d'` and trivial tame part, then $`\nu \nu'` is tame for {lean}`𝔪` with weight
$`d + d'` and character {lean}`χ`. -/
theorem mul (h : Φ.IsTameFor 𝔪 ν d χ) {ν' : U →ₜ* Circle} {d' : InfinitePlace E → ℤ}
    (h' : Φ.HasWeightTamePart (Q := ∅) d' 1 ν') : Φ.IsTameFor 𝔪 (ν * ν') (d + d') χ := by
  obtain ⟨h𝔪, Q, hQ, ψ, hν, hψ, rfl⟩ := isTameFor_iff.1 h
  refine isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ, ?_, hψ, rfl⟩
  simpa using hν.mul (ψ' := 1) (hasWeightTamePart_iff.2 fun x hx ↦ by simpa using h'.apply x hx)

end IsTameFor

end CMType

end TauCeti
