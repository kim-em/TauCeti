/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Module
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Ideal.Quotient.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Even and odd cocycles in the Tate twists of a CM field

Let $`E` be a CM field inside a field $`\Omega`, $`G_E = \operatorname{Gal}(\Omega/E)`,
$`\mathcal{l}` a prime and $`\operatorname{cyc}` the $`\mathcal{l}`-adic cyclotomic character of
$`G_E` (Mathlib's $`\operatorname{cyclotomicCharacter}(\Omega, \mathcal{l})`). Mathlib defines
$`\operatorname{cyc}` for every field, as the trivial character when $`\Omega` lacks the roots of
unity of some $`\mathcal{l}`-power order, so the Tate twists, the local set above $`\mathcal{l}` and
the cocycles below assume that $`\Omega` contains all of them
($`\forall i,\ \operatorname{HasEnoughRootsOfUnity}(\Omega, \mathcal{l}^i)`), as an algebraically
closed $`\Omega` does, its characteristic being $`0`. Let $`c` be a ring automorphism of $`\Omega`
restricting to the complex conjugation of $`E`, for instance a complex conjugation of $`\Omega`;
then $`g \mapsto g^c = c g c^{-1}` is an automorphism of the topological group $`G_E`
({name}`RingEquiv.algAutCongr` along $`c` and the conjugation of $`E`, continuous by
{name}`RingEquiv.continuous_algAutCongr`), and $`\operatorname{cyc}(g^c) = \operatorname{cyc}(g)`.
For a $`\mathbb{Z}_{\mathcal{l}}`-algebra $`O` and $`e \ge 0`, $`G_E` acts on the Tate twist
$`(O/\mathcal{l}^{\nu})(-e)` through the character $`\operatorname{cyc}^{-e}`
({forward}`TauCeti.GaloisRep.tateTwistChar`). A place $`v` of $`E` _lies above_ $`\mathcal{l}` when
$`\mathcal{l} \in v`, and $`\operatorname{conj}(S)` is the set of conjugates of a set $`S` of finite
places.

* The *even cocycles* $`\operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu)`
  ({forward}`TauCeti.GaloisRep.evenCocycles`) are the locally constant cocycles
  $`z : G_E \to (O/\mathcal{l}^{\nu})(-e)` unramified outside the places above $`\mathcal{l}` and
  $`S \cup \operatorname{conj}(S)`, vanishing on the elements of the decomposition groups above
  $`\mathcal{l}` with $`\operatorname{cyc} = 1` ({forward}`TauCeti.GaloisRep.cyclotomicKerAbove`),
  with $`z(g^c) = z(g)`. Coboundaries included, they are the cocycle forms of the even classes
  $`\operatorname{Ev}_e(O, S, \nu)`.
* The *odd cocycles* ({forward}`TauCeti.GaloisRep.oddCocycles`) are the locally constant cocycles in
  $`(O/\mathcal{l}^{\nu})(-e)` unramified outside $`\mathcal{l}`, vanishing on the local set above
  $`\mathcal{l}` (the inertia groups above $`\mathcal{l}` if $`e = 0`, the elements of the
  decomposition groups above $`\mathcal{l}` with $`\operatorname{cyc} = 1` otherwise) and, if
  $`e \ne 0`, with $`z(g^c) = -z(g)`. For $`e = 0` they are the everywhere unramified homomorphisms
  $`G_E \to O/\mathcal{l}^{\nu}`. They stand for the odd classes $`\operatorname{Sha}_e(O, \nu)`,
  the odd Selmer group of the Tate twists of the CM field $`E`, for any
  $`\mathbb{Z}_{\mathcal{l}}`-algebra $`O`.

Both are modules of cocycles, not of classes modulo coboundaries, and both are Selmer modules of
cocycles ({name}`TauCeti.cocycleSelmerModule`): the parity conditions are the eigen-relations
({name}`TauCeti.cocycleEigenRelations`) of $`g \mapsto g^c` for $`1` and $`-1`. So the general
theory of these modules, such as functoriality in the coefficients and the comparison of the
coefficients $`O/a` and $`K/O`, applies to them.

Let $`z` be a cocycle with the local conditions of the even cocycles and $`c` an involution. Its
even part $`z + z \circ (g \mapsto g^c)` is an even cocycle, and its odd part
$`z - z \circ (g \mapsto g^c)` is an odd cocycle when $`S = \emptyset` and $`e \ne 0`. The two parts
add up to $`2 \cdot z`, not to $`z`: only when $`2` is invertible on the coefficients, for instance
when $`\mathcal{l}` is odd, do their halves split $`z` into an even and an odd cocycle. Finally, the
additive maps $`u : O/\mathcal{l}^{\nu} \to \mathbb{Z}_{\mathcal{l}}/\mathcal{l}^{\nu}`, where
$`\mathbb{Z}_{\mathcal{l}}/\mathcal{l}^{\nu}` is $`\mathbb{Z}/\mathcal{l}^{\nu}`, separate the
points of $`O/\mathcal{l}^{\nu}`, and each of them commutes with the action of
$`\mathbb{Z}_{\mathcal{l}}`, so composition with it is a map
$`u_* : \operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu) \to \operatorname{Ev}_e^{\mathrm{coc}}(\mathbb{Z}_{\mathcal{l}}, S, \nu)`,
with $`(u_* z)(g) = u(z(g))`. This reduces statements about the values of even cocycles to the
coefficients $`\mathbb{Z}_{\mathcal{l}}`.

## Main definitions

* {forward}`TauCeti.GaloisRep.tateTwistChar`: the character $`\operatorname{cyc}^{-e}` of $`G_E`
  with values in a $`\mathbb{Z}_{\mathcal{l}}`-algebra $`\Lambda`, by which $`G_E` acts on
  $`\Lambda(-e)`, for $`\Omega` containing the roots of unity of $`\mathcal{l}`-power order.
* {forward}`TauCeti.GaloisRep.cyclotomicKerAbove`: the elements of the decomposition groups at the
  places of $`\Omega` above $`\mathcal{l}` with trivial cyclotomic character.
* {forward}`TauCeti.GaloisRep.evenCocycles`: the even cocycles
  $`\operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu)`, where its hypothesis argument says that $`c`
  restricts to the complex conjugation of $`E`.
* {forward}`TauCeti.GaloisRep.oddCocycles`: the odd cocycles.

## Main results

* {forward}`TauCeti.GaloisRep.tateTwistChar_algAutCongr`: conjugation preserves the Tate twists.
* {forward}`TauCeti.GaloisRep.algAutCongr_mem_cyclotomicKerAbove`: conjugation preserves the local
  set above $`\mathcal{l}`.
* {forward}`TauCeti.GaloisRep.mem_evenCocycles_iff`, {forward}`TauCeti.GaloisRep.evenCocycles_mono`:
  the defining conditions of the even cocycles, and monotonicity in $`S`.
* {forward}`TauCeti.GaloisRep.mem_oddCocycles_zero_iff`,
  {forward}`TauCeti.GaloisRep.mem_oddCocycles_iff_of_ne_zero`: the defining conditions of the odd
  cocycles; for $`e = 0` they are the everywhere unramified homomorphisms.
* {forward}`TauCeti.GaloisRep.add_comp_algAutCongr_mem_evenCocycles`: the even part of a cocycle
  with the local conditions of $`\operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu)` is an even cocycle.
* {forward}`TauCeti.GaloisRep.sub_comp_algAutCongr_mem_oddCocycles`: for $`e \ne 0`, the odd part of
  a cocycle unramified outside $`\mathcal{l}` with the local condition above $`\mathcal{l}` is an
  odd cocycle.
* {forward}`TauCeti.GaloisRep.comp_mem_evenCocycles`: for $`\mathbb{Z}_{\mathcal{l}}`-algebras $`O`,
  $`O'`, composition with an additive map $`u : O/\mathcal{l}^{\nu} \to O'/\mathcal{l}^{\nu}` maps
  $`\operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu)` to
  $`\operatorname{Ev}_e^{\mathrm{coc}}(O', S, \nu)`; for $`O' = \mathbb{Z}_{\mathcal{l}}` this is
  the map $`u_*`.
* {forward}`TauCeti.GaloisRep.eq_zero_of_forall_addMonoidHom_apply_eq_zero`: the additive maps
  $`u : O/\mathcal{l}^{\nu} \to \mathbb{Z}_{\mathcal{l}}/\mathcal{l}^{\nu}` separate the points of
  $`O/\mathcal{l}^{\nu}`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., Graduate Texts in Mathematics 83,
  Springer, 1997: the decomposition of modules over CM fields into their plus and minus parts under
  complex conjugation.
* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  Chapter 1: Selmer groups defined by local conditions.

## Provenance

The definitions and the even part follow the statements of grh-lean's module of even classes,
its odd Selmer module, its lemma that the even part of a class is an even class and
its detection lemma for even classes (files
src/New/Congruences/FirstOrder/EvenClasses.lean,
src/New/Congruences/FirstOrder/TateTwistCocycles.lean and
src/Lib/GaloisRep/Main/SelmerModules.lean) in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). *Adapted, not copied*: here $`\Omega` is any field
containing $`E` and the roots of unity of $`\mathcal{l}`-power order, $`c` any ring automorphism of
$`\Omega` restricting to the conjugation of $`E`, $`O` any $`\mathbb{Z}_{\mathcal{l}}`-algebra, the
parity conditions are relations of a Selmer module of cocycles, the modules are named for the
cocycles they consist of (grh-lean's module of even classes and odd Selmer module are
{forward (full := TauCeti.GaloisRep.evenCocycles)}`evenCocycles` and
{forward (full := TauCeti.GaloisRep.oddCocycles)}`oddCocycles` here), the even part needs no
condition on $`e`, and the detection statement is split into the separation of points by the
additive maps $`u` and the maps $`u_*` they induce on the even cocycles.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField

namespace TauCeti.GaloisRep

section TateTwist

variable (ℓ : ℕ) [Fact ℓ.Prime] (E Ω : Type*) [Field E] [Field Ω] [Algebra E Ω]
  (Λ : Type*) [Semiring Λ] [Algebra ℤ_[ℓ] Λ]

/-- *The character of the Tate twist $`\Lambda(-e)`*: $`g \mapsto \operatorname{cyc}(g)^{-e}`, for
the {lean}`ℓ`-adic cyclotomic character $`\operatorname{cyc}` of $`\operatorname{Gal}(\Omega/E)` and
a $`\mathbb{Z}_{\mathcal{l}}`-algebra {lean}`Λ`. The group $`\operatorname{Gal}(\Omega/E)` acts on
$`\Lambda(-e)`, and on $`(\Lambda/\mathcal{l}^{\nu})(-e)`, by multiplication by these scalars. The
field {lean}`Ω` contains the roots of unity of {lean}`ℓ`-power order, without which Mathlib's
$`\operatorname{cyc}` is trivial and so is every twist. -/
noncomputable def tateTwistChar [_hΩ : ∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] (e : ℕ) :
    (Ω ≃ₐ[E] Ω) →* Λ :=
  (Units.coeHom Λ).comp ((Units.map (algebraMap ℤ_[ℓ] Λ : ℤ_[ℓ] →* Λ)).comp
    (((cyclotomicCharacter Ω ℓ).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[E] Ω) Ω))⁻¹ ^ e))

variable {ℓ E Ω Λ} [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)]

/-- The Tate twist $`\Lambda(-e)` multiplies by $`\operatorname{cyc}(g)^{-e}`. -/
@[simp]
theorem tateTwistChar_apply (e : ℕ) (g : Ω ≃ₐ[E] Ω) :
    tateTwistChar ℓ E Ω Λ e g =
      algebraMap ℤ_[ℓ] Λ ↑((cyclotomicCharacter Ω ℓ g.toRingEquiv)⁻¹ ^ e) :=
  (rfl)

/-- *The Tate twists are invariant under conjugation*:
$`\operatorname{cyc}(c g c^{-1})^{-e} = \operatorname{cyc}(g)^{-e}` for a ring automorphism
{lean}`c` of {lean}`Ω` restricting to an automorphism {lean}`τ` of {lean}`E`. -/
theorem tateTwistChar_algAutCongr {c : Ω ≃+* Ω} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) (e : ℕ) (g : Ω ≃ₐ[E] Ω) :
    tateTwistChar ℓ E Ω Λ e (τ.algAutCongr c hc g) = tateTwistChar ℓ E Ω Λ e g := by
  rw [tateTwistChar_apply, tateTwistChar_apply, cyclotomicCharacter_algAutCongr]

end TateTwist

section LocalSet

variable (ℓ : ℕ) [Fact ℓ.Prime] (E Ω : Type*) [Field E] [Field Ω] [Algebra E Ω]

/-- *The local set above {lean}`ℓ`*: the elements of the decomposition groups at the places of
{lean}`Ω` above {lean}`ℓ` with trivial {lean}`ℓ`-adic cyclotomic character. Vanishing on it is the
local condition above {lean}`ℓ` of the even cocycles, and of the odd cocycles of nonzero exponent.
The field {lean}`Ω` contains the roots of unity of {lean}`ℓ`-power order, without which Mathlib's
cyclotomic character is trivial and the set is the whole of the decomposition groups. -/
noncomputable def cyclotomicKerAbove [_hΩ : ∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] :
    Set (Ω ≃ₐ[E] Ω) :=
  decompositionAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∩
    {g | cyclotomicCharacter Ω ℓ g.toRingEquiv = 1}

variable {ℓ E Ω} [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)]

/-- {lean}`g` lies in the local set above {lean}`ℓ` exactly when it lies in a decomposition group
above {lean}`ℓ` and has trivial cyclotomic character. -/
@[simp]
theorem mem_cyclotomicKerAbove_iff {g : Ω ≃ₐ[E] Ω} :
    g ∈ cyclotomicKerAbove ℓ E Ω ↔ g ∈ decompositionAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∧
      cyclotomicCharacter Ω ℓ g.toRingEquiv = 1 :=
  Iff.rfl

/-- *Conjugation preserves the local set above {lean}`ℓ`*, for a ring automorphism {lean}`c` of
{lean}`Ω` restricting to an automorphism of {lean}`E`: it permutes the places above {lean}`ℓ` and
preserves the cyclotomic character. -/
theorem algAutCongr_mem_cyclotomicKerAbove {c : Ω ≃+* Ω} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) {g : Ω ≃ₐ[E] Ω}
    (hg : g ∈ cyclotomicKerAbove ℓ E Ω) : τ.algAutCongr c hc g ∈ cyclotomicKerAbove ℓ E Ω := by
  refine ⟨mem_decompositionAbove_of_semiconj hc (fun v hv ↦ ?_) (τ.semiconj_algAutCongr c hc g)
    hg.1, (TauCeti.cyclotomicCharacter_algAutCongr ℓ τ c hc g).trans hg.2⟩
  exact (HeightOneSpectrum.natCast_mem_asIdeal_equivOfRingEquiv_iff _ v ℓ).mpr hv

end LocalSet

section Cocycles

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [IsCMField E] [Field Ω]
  [Algebra E Ω] [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] {c : Ω ≃+* Ω}

variable (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (complexConj E x))

/-- *Conjugation preserves the vanishing set of the even cocycles*: $`g \mapsto g^c` maps the
inertia outside {lean}`ℓ`, {lean}`S` and $`\operatorname{conj}(S)`, together with the local set
above {lean}`ℓ`, into itself. -/
private theorem mapsTo_algAutCongr (S : Set (HeightOneSpectrum (𝓞 E))) :
    Set.MapsTo ((complexConj E).toRingEquiv.algAutCongr c hc)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω) := by
  -- conjugation of places preserves the places above `ℓ` and `S ∪ conj S`, hence the complement
  have hT : HeightOneSpectrum.conjPlace ⁻¹'
      ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ =
      ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ := by
    rw [Set.preimage_compl, Set.union_assoc, Set.preimage_union,
      HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem,
      HeightOneSpectrum.preimage_conjPlace_union_image]
  rintro g (hg | hg)
  · refine Or.inl (mem_inertiaAbove_of_semiconj (τ := (complexConj E).toRingEquiv) hc ?_
      ((complexConj E).toRingEquiv.semiconj_algAutCongr c hc g) hg)
    rw [HeightOneSpectrum.coe_equivOfRingEquiv_complexConj]
    exact Set.mapsTo_iff_subset_preimage.2 hT.ge
  · exact Or.inr (algAutCongr_mem_cyclotomicKerAbove (τ := (complexConj E).toRingEquiv) hc hg)

variable (ℓ) (O : Type*) [CommRing O] [Algebra ℤ_[ℓ] O]

/-- *The even cocycles* $`\operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu)`, for a
$`\mathbb{Z}_{\mathcal{l}}`-algebra {lean}`O`: the locally constant cocycles
$`z : \operatorname{Gal}(\Omega/E) \to (O/\mathcal{l}^{\nu})(-e)` that are unramified outside the
places above {lean}`ℓ` and $`S \cup \operatorname{conj}(S)`, vanish on the elements of the
decomposition groups above {lean}`ℓ` with trivial cyclotomic character, and are even under
conjugation by {lean}`c`: $`z(g^c) = z(g)`. Here {lean}`c` is a ring automorphism of {lean}`Ω`
restricting to the complex conjugation of the CM field {lean}`E`. It is the Selmer module of
cocycles for these vanishing conditions and the eigen-relations of $`g \mapsto g^c` for $`1`. These
are cocycles, coboundaries included, not the even classes $`\operatorname{Ev}_e(O, S, \nu)` they
represent. -/
noncomputable def evenCocycles (e ν : ℕ) (S : Set (HeightOneSpectrum (𝓞 E))) :
    Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}) :=
  cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
    (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
      cyclotomicKerAbove ℓ E Ω)
    (cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) 1)

/-- *The odd cocycles*, for a $`\mathbb{Z}_{\mathcal{l}}`-algebra {lean}`O`: the locally constant
cocycles $`z : \operatorname{Gal}(\Omega/E) \to (O/\mathcal{l}^{\nu})(-e)` that are unramified
outside the places above {lean}`ℓ` and vanish on the local set above {lean}`ℓ`, which is the inertia
groups above {lean}`ℓ` if $`e = 0` and the elements of the decomposition groups above {lean}`ℓ` with
trivial cyclotomic character if $`e \ne 0`, and that, if $`e \ne 0`, are odd under conjugation by
{lean}`c`: $`z(g^c) = -z(g)`. For $`e = 0` these are the everywhere unramified homomorphisms
$`\operatorname{Gal}(\Omega/E) \to O/\mathcal{l}^{\nu}`
({forward}`TauCeti.GaloisRep.mem_oddCocycles_zero_iff`). They are cocycles, not the odd classes
$`\operatorname{Sha}_e(O, \nu)` for which they stand. -/
noncomputable def oddCocycles (e ν : ℕ) :
    Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}) :=
  cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
    (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪
      if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} else cyclotomicKerAbove ℓ E Ω)
    (if e = 0 then ∅ else cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) (-1))

variable {ℓ O} {e ν : ℕ} {S : Set (HeightOneSpectrum (𝓞 E))}
  {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}}

/-- The even cocycles are the Selmer module of cocycles for their vanishing conditions and the
eigen-relations of conjugation for $`1`. -/
theorem evenCocycles_def :
    evenCocycles ℓ hc O e ν S =
      cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
          cyclotomicKerAbove ℓ E Ω)
        (cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) 1) :=
  (rfl)

/-- The odd cocycles are the Selmer module of cocycles for their vanishing conditions and, if
$`e \ne 0`, the eigen-relations of conjugation for $`-1`. -/
theorem oddCocycles_def :
    oddCocycles ℓ hc O e ν =
      cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪
          if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}
          else cyclotomicKerAbove ℓ E Ω)
        (if e = 0 then ∅
          else cocycleEigenRelations ((complexConj E).toRingEquiv.algAutCongr c hc) (-1)) :=
  (rfl)

/-- *The even cocycles, elementwise*: {lean}`z` is an even cocycle exactly when it is a locally
constant cocycle for $`\operatorname{cyc}^{-e}`, unramified outside {lean}`ℓ`, {lean}`S` and
$`\operatorname{conj}(S)`, vanishing on the local set above {lean}`ℓ`, and invariant under
conjugation by {lean}`c`. -/
theorem mem_evenCocycles_iff :
    z ∈ evenCocycles ℓ hc O e ν S ↔ IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h) ∧
      (∀ g ∈ inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪
        HeightOneSpectrum.conjPlace '' S)ᶜ, z g = 0) ∧
      (∀ g ∈ cyclotomicKerAbove ℓ E Ω, z g = 0) ∧
      ∀ g, z ((complexConj E).toRingEquiv.algAutCongr c hc g) = z g := by
  rw [evenCocycles_def, mem_cocycleSelmerModule_cocycleEigenRelations_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, or_imp, forall_and, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, and_assoc]

/-- *Monotonicity in {lean}`S`*: allowing ramification at more places enlarges the even cocycles. -/
theorem evenCocycles_mono {S' : Set (HeightOneSpectrum (𝓞 E))} (hS : S ⊆ S') :
    evenCocycles ℓ hc O e ν S ≤ evenCocycles ℓ hc O e ν S' :=
  cocycleSelmerModule_anti (Set.union_subset_union_left _ <| inertiaAbove_mono <|
    Set.compl_subset_compl.mpr <| Set.union_subset_union (Set.union_subset_union_right _ hS)
      (Set.image_mono hS)) le_rfl

/-- *Change of coefficients of the even cocycles.* For $`\mathbb{Z}_{\mathcal{l}}`-algebras
{lean}`O` and {lean}`O'`, an additive map $`u : O/\mathcal{l}^{\nu} \to O'/\mathcal{l}^{\nu}`
commutes with the action of $`\mathbb{Z}_{\mathcal{l}}`, both sides being killed by
$`\mathcal{l}^{\nu}` ({name}`PadicInt.map_smul_of_pow_smul_eq_zero`), so composition with {lean}`u`
maps $`\operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu)` to
$`\operatorname{Ev}_e^{\mathrm{coc}}(O', S, \nu)`. For $`O' = \mathbb{Z}_{\mathcal{l}}`, whose
$`\mathbb{Z}_{\mathcal{l}}/\mathcal{l}^{\nu}` is $`\mathbb{Z}/\mathcal{l}^{\nu}`
({name}`PadicInt.quotientSpanPowEquivZMod`), this is the map
$`u_* : \operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu) \to \operatorname{Ev}_e^{\mathrm{coc}}(\mathbb{Z}_{\mathcal{l}}, S, \nu)`
with $`(u_* z)(g) = u(z(g))`. -/
theorem comp_mem_evenCocycles {O' : Type*} [CommRing O'] [Algebra ℤ_[ℓ] O']
    (u : (O ⧸ Ideal.span {(ℓ : O) ^ ν}) →+ O' ⧸ Ideal.span {(ℓ : O') ^ ν})
    (hz : z ∈ evenCocycles ℓ hc O e ν S) : u ∘ z ∈ evenCocycles ℓ hc O' e ν S := by
  obtain ⟨hlc, hcoc, hI, hK, hconj⟩ := (mem_evenCocycles_iff hc).mp hz
  refine (mem_evenCocycles_iff hc).mpr ⟨hlc.comp u, fun g h ↦ ?_, fun g hg ↦ by simp [hI g hg],
    fun g hg ↦ by simp [hK g hg], fun g ↦ by simp [hconj g]⟩
  have hkill (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : (ℓ : ℤ_[ℓ]) ^ ν • x = 0 :=
    Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) x
  simp only [Function.comp_apply, hcoc, map_add, tateTwistChar_apply, algebraMap_smul]
  rw [PadicInt.map_smul_of_pow_smul_eq_zero u _ (hkill _)]

/-- *The odd cocycles of exponent $`0`* are the everywhere unramified homomorphisms: the locally
constant additive maps {lean}`z` with $`z(g \cdot h) = z(g) + z(h)` vanishing on the inertia groups
at all the finite places. -/
theorem mem_oddCocycles_zero_iff :
    z ∈ oddCocycles ℓ hc O 0 ν ↔ IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + z h) ∧
      ∀ g ∈ inertiaAbove E Ω Set.univ, z g = 0 := by
  simp only [oddCocycles, mem_cocycleSelmerModule_iff, ↓reduceIte, ← inertiaAbove_union,
    Set.compl_union_self, tateTwistChar_apply, pow_zero, Units.val_one, map_one, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true]

/-- *The odd cocycles of nonzero exponent, elementwise*: for $`e \ne 0`, {lean}`z` is an odd cocycle
exactly when it is a locally constant cocycle for $`\operatorname{cyc}^{-e}`, unramified outside
{lean}`ℓ`, vanishing on the local set above {lean}`ℓ`, and negated by conjugation by {lean}`c`. -/
theorem mem_oddCocycles_iff_of_ne_zero (he : e ≠ 0) :
    z ∈ oddCocycles ℓ hc O e ν ↔ IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h) ∧
      (∀ g ∈ inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ, z g = 0) ∧
      (∀ g ∈ cyclotomicKerAbove ℓ E Ω, z g = 0) ∧
      ∀ g, z ((complexConj E).toRingEquiv.algAutCongr c hc g) = -z g := by
  simp only [oddCocycles, he, ↓reduceIte]
  rw [mem_cocycleSelmerModule_cocycleEigenRelations_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, or_imp, forall_and, neg_smul, one_smul,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true, and_assoc]

variable (hcc : ∀ x, c (c x) = x)
include hcc

/-- *The even part of a cocycle is an even cocycle.* Let {lean}`c` be an involution of {lean}`Ω`
restricting to the complex conjugation of {lean}`E`. If {lean}`z` is a locally constant cocycle in
$`(O/\mathcal{l}^{\nu})(-e)`, unramified outside the places above {lean}`ℓ` and
$`S \cup \operatorname{conj}(S)` and vanishing on the elements of the decomposition groups above
{lean}`ℓ` with trivial cyclotomic character, then $`z + z \circ (g \mapsto g^c)` lies in
$`\operatorname{Ev}_e^{\mathrm{coc}}(O, S, \nu)`. -/
theorem add_comp_algAutCongr_mem_evenCocycles
    (hz : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S ∪ HeightOneSpectrum.conjPlace '' S)ᶜ ∪
        cyclotomicKerAbove ℓ E Ω) ∅) :
    z + z ∘ (complexConj E).toRingEquiv.algAutCongr c hc ∈ evenCocycles ℓ hc O e ν S :=
  add_comp_mem_cocycleSelmerModule_cocycleEigenRelations_one (map_mul _)
    (RingEquiv.continuous_algAutCongr _ c hc) (RingEquiv.algAutCongr_algAutCongr _ c hc hcc)
    (tateTwistChar_algAutCongr hc e) (mapsTo_algAutCongr hc S) hz

/-- *The odd part of a cocycle is an odd cocycle.* Let {lean}`c` be an involution of {lean}`Ω`
restricting to the complex conjugation of {lean}`E`, and $`e \ne 0`. If {lean}`z` is a locally
constant cocycle in $`(O/\mathcal{l}^{\nu})(-e)`, unramified outside the places above {lean}`ℓ` and
vanishing on the elements of the decomposition groups above {lean}`ℓ` with trivial cyclotomic
character, then $`z - z \circ (g \mapsto g^c)` is an odd cocycle. -/
theorem sub_comp_algAutCongr_mem_oddCocycles (he : e ≠ 0)
    (hz : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅) :
    z - z ∘ (complexConj E).toRingEquiv.algAutCongr c hc ∈ oddCocycles ℓ hc O e ν := by
  have hX := mapsTo_algAutCongr (ℓ := ℓ) hc ∅
  simp only [Set.union_empty, Set.image_empty] at hX
  simp only [oddCocycles, he, ↓reduceIte]
  exact sub_comp_mem_cocycleSelmerModule_cocycleEigenRelations_neg_one (map_mul _)
    (RingEquiv.continuous_algAutCongr _ c hc) (RingEquiv.algAutCongr_algAutCongr _ c hc hcc)
    (tateTwistChar_algAutCongr hc e) hX hz

end Cocycles

section Detection

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {ν : ℕ}

/-- *Additive maps to $`\mathbb{Z}_{\mathcal{l}}/\mathcal{l}^{\nu}` separate the points of
$`O/\mathcal{l}^{\nu}`*, for a $`\mathbb{Z}_{\mathcal{l}}`-algebra {lean}`O`: an element of
$`O/\mathcal{l}^{\nu}` killed by every additive
$`u : O/\mathcal{l}^{\nu} \to \mathbb{Z}_{\mathcal{l}}/\mathcal{l}^{\nu}` is $`0`. Here
$`\mathbb{Z}_{\mathcal{l}}/\mathcal{l}^{\nu}` is $`\mathbb{Z}/\mathcal{l}^{\nu}`
({name}`PadicInt.quotientSpanPowEquivZMod`), and the additive maps to
$`\mathbb{Z}/\mathcal{l}^{\nu}` separate the points of a group killed by $`\mathcal{l}^{\nu}`
({name}`TauCeti.exists_addMonoidHom_zmod_apply_ne_zero`). These $`u` induce the maps $`u_*` of even
cocycles ({name}`TauCeti.GaloisRep.comp_mem_evenCocycles`). -/
theorem eq_zero_of_forall_addMonoidHom_apply_eq_zero {b : O ⧸ Ideal.span {(ℓ : O) ^ ν}}
    (hb : ∀ u : (O ⧸ Ideal.span {(ℓ : O) ^ ν}) →+ ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ ν},
      u b = 0) :
    b = 0 := by
  by_contra hb0
  have hkill (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : (ℓ ^ ν) • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]
    exact Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) x
  obtain ⟨u, hu⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero hkill hb0
  have := hb ((PadicInt.quotientSpanPowEquivZMod (p := ℓ) ν).symm.toAddMonoidHom.comp u)
  exact hu (by simpa using this)

end Detection

end TauCeti.GaloisRep
