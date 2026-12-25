/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois characters that come from $`U(1)`

Let $`E` be a CM field, with complex conjugation $`x \mapsto \operatorname{star}(x)` acting on the
finite ideles $`\mathbb{A}_{E,f}^\times`, write $`\operatorname{conj}(S)` for the image of a set
$`S` of finite places of $`E` under complex conjugation, and let
$`\operatorname{Art}_E : \mathbb{A}_{E,f}^\times \to G_E^{ab}` be the global Artin map on finite
ideles ({name}`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`). For sets $`S`, $`I` of finite places
of $`E`, a homomorphism $`\chi : G_E \to C` to a commutative monoid _comes from $`U(1)`_ if it is
locally constant and $`\chi(g) = \eta(x / \operatorname{star}(x))` whenever $`g` represents
$`\operatorname{Art}_E(x)`, for a character $`\eta` of the finite ideles that is trivial on the
principal ideles $`E^x` and on the finite ideles that are units off $`S \cup \operatorname{conj}(S)`
and congruent to $`1` at the places of $`I` off $`S \cup \operatorname{conj}(S)`. The map
$`x \mapsto x / \operatorname{star}(x)` takes the finite ideles to the finite adelic points of the
norm-one torus $`U(1)` of $`E/E^+`, whence the name.

The condition depends on $`S` only through $`T = S \cup \operatorname{conj}(S)`, and on $`I` only
through $`I \setminus T`; it gets weaker as $`T` shrinks and as $`I \setminus T` grows
({forward}`TauCeti.GaloisRep.IsFromU1.mono`). The characters that come from $`U(1)` for given $`S`,
$`I` are closed under products ({forward}`TauCeti.GaloisRep.IsFromU1.mul`).

## Main definitions

* {forward}`TauCeti.GaloisRep.IsFromU1` applied to $`S`, $`I`, $`\chi`: the Galois character
  $`\chi` comes from $`U(1)` for $`S`, $`I`.

## Main results

* {forward}`TauCeti.GaloisRep.isFromU1_iff`: the defining conditions, as a rewrite rule.
* {forward}`TauCeti.GaloisRep.IsFromU1.one`, {forward}`TauCeti.GaloisRep.IsFromU1.mul`: the trivial
  character comes from $`U(1)`, and so does a product of characters that come from $`U(1)`;
  {forward}`TauCeti.GaloisRep.IsFromU1.pow`: so do their powers.
* {forward}`TauCeti.GaloisRep.IsFromU1.apply_mul_apply_eq_one_of_star`: $`\chi(g) \chi(g') = 1` when
  $`g`, $`g'` represent $`\operatorname{Art}_E(x)` and
  $`\operatorname{Art}_E(\operatorname{star}(x))`.
* {forward}`TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_eq_mul`: such a character is trivial
  on $`\operatorname{Art}_E(x)` when $`x / \operatorname{star}(x)` is a principal idele times a unit
  off $`S \cup \operatorname{conj}(S)` that is $`\equiv 1` at the places of $`I` outside
  $`S \cup \operatorname{conj}(S)`; the two special cases are
  {forward}`TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_mem_range`,
  {forward}`TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_div_star_mem_of_congr_one`
  ($`x / \operatorname{star}(x)` principal, or a unit off $`S \cup \operatorname{conj}(S)` that is
  $`\equiv 1` at the places of $`I` outside $`S \cup \operatorname{conj}(S)`).
* {forward}`TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_star_eq`: a character that comes from $`U(1)`
  is trivial on the Artin image of every finite idele fixed by complex conjugation.
* {forward}`TauCeti.GaloisRep.IsFromU1.mono`: monotonicity in $`S \cup \operatorname{conj}(S)` and
  in $`I \setminus (S \cup \operatorname{conj}(S))`, with the special cases
  {forward}`TauCeti.GaloisRep.IsFromU1.anti_left` (in $`S`) and
  {forward}`TauCeti.GaloisRep.IsFromU1.mono_right` (in $`I`).

## Implementation notes

$`G_E` is Mathlib's {name}`Field.absoluteGaloisGroup` $`E`, the automorphisms of
{name}`AlgebraicClosure` $`E`, as this is the group whose abelianization
{name (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap)}`finiteIdeleArtinMap` takes values in.
Constructions stated for a general algebraic closure $`\Omega` of $`E`, such as
{name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above")}`TauCeti.GaloisRep.inertiaAbove`
(the union of the inertia groups at the places of $`\Omega`
above a set $`T` of finite places of $`E`) and the Selmer modules, specialize to $`\Omega` =
{name}`AlgebraicClosure` $`E`, which puts them on the same Galois group as these characters. The set
$`S \cup \operatorname{conj}(S)` is written as the union of $`S` with its preimage under
{name}`IsDedekindDomain.HeightOneSpectrum.conjPlace`, the finite ideles that are units
off it are {name}`IsDedekindDomain.FiniteAdeleRing.sIntegralUnits`, and the congruence $`\equiv 1`
at a place $`w` is membership of the $`w`-coordinate in the principal unit group of the valuation
subring of $`E_w`.

The predicate does not depend on the normalization of the Artin map, nor on writing
$`x / \operatorname{star}(x)` instead of $`\operatorname{star}(x) / x`: precomposing $`\eta` with
inversion, a homomorphism as $`(\mathbb{A}^f[E])^x` is commutative, preserves both triviality
conditions, and gives the witness after switching either the normalization of the Artin map or the
order of the quotient ($`\operatorname{star}(x) / x` for $`x / \operatorname{star}(x)`). The map
$`x \mapsto x / \operatorname{star}(x)` lands in the norm-one ideles (compare
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM")}`TauCeti.GlobalNumberFields.ideleDivConj`).

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §5.

## Provenance

The predicate, its name and the docstrings of its two fields follow the source's predicate
New.IsFromU1 in [grh/src/Lib/GaloisRep/Main/SelmerModules.lean][SelmerModules] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC): The field docstrings are reused nearly verbatim. The statement is adapted to Tau Ceti's
{name (full := TauCeti.ClassFieldTheory.finiteIdeleArtinMap)}`finiteIdeleArtinMap` on
{name}`Field.absoluteGaloisGroup` $`E`, the star structure on the finite adeles of a CM field,
{name (full := IsDedekindDomain.FiniteAdeleRing.sIntegralUnits)}`sIntegralUnits` and principal unit
groups; the API lemmas are new.

[SelmerModules]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SelmerModules.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {C : Type*} [CommMonoid C]

/-- *Galois characters that come from $`U(1)`.* For sets {lean}`S`, {lean}`I` of finite places of a
CM field {lean}`E`, the character $`\chi : G_E \to C` comes from $`U(1)` if it is locally constant
and $`\chi(g) = \eta(x / \operatorname{star}(x))` whenever $`g` represents
$`\operatorname{Art}_E(x)`, for a character $`\eta` of the finite ideles that is trivial on $`E^x`
and on the finite ideles that are units off $`S \cup \operatorname{conj}(S)` and $`\equiv 1` at the
places of {lean}`I` off $`S \cup \operatorname{conj}(S)`. -/
@[mk_iff]
structure IsFromU1 (S I : Set (HeightOneSpectrum (𝓞 E)))
    (χ : Field.absoluteGaloisGroup E →* C) : Prop where
  /-- {lean}`χ` is locally constant. -/
  isLocallyConstant : IsLocallyConstant χ
  /-- $`\chi(\operatorname{Art}_E(x)) = \eta(x / \operatorname{star}(x))` for a character $`\eta` of
  the finite ideles that is trivial on $`E^x` and on the finite ideles that are units off
  $`S \cup \operatorname{conj}(S)` and $`\equiv 1` at the places of {lean}`I` off
  $`S \cup \operatorname{conj}(S)`. -/
  exists_ideleChar : ∃ η : (𝔸ᶠ[E])ˣ →* C,
    (∀ x : Eˣ, η (FiniteAdeleRing.unitEmbedding (𝓞 E) E x) = 1) ∧
    (∀ a ∈ FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      (∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S), FiniteAdeleRing.unitsProj E w a ∈
        (Valued.v (R := w.adicCompletion E)).valuationSubring.principalUnitGroup) → η a = 1) ∧
    ∀ (x : (𝔸ᶠ[E])ˣ) (g : Field.absoluteGaloisGroup E),
      (g : Field.absoluteGaloisGroupAbelianization E) =
        TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x → χ g = η (x / star x)

/-- `IsFromU1 S I χ` holds iff `χ` is locally constant and there is a character `η` of the finite
ideles, trivial on `Eˣ` and on the finite ideles that are units off `S ∪ conj S` and `≡ 1` at the
places of `I` off `S ∪ conj S`, with `χ(g) = η(x / star x)` whenever `g` represents `Art_E(x)`. -/
add_decl_doc isFromU1_iff

namespace IsFromU1

variable {S S' I I' : Set (HeightOneSpectrum (𝓞 E))} {χ χ' : Field.absoluteGaloisGroup E →* C}

/-- *Monotonicity.* A character that comes from $`U(1)` for {lean}`S'`, {lean}`I'` comes from
$`U(1)` for {lean}`S`, {lean}`I` whenever
$`T = S \cup \operatorname{conj}(S) \subseteq T' = S' \cup \operatorname{conj}(S')` and
$`I' \setminus T' \subseteq I \setminus T`: the idele character for {lean}`S'`, {lean}`I'` is
trivial on more ideles. -/
theorem mono
    (hS : S ∪ HeightOneSpectrum.conjPlace ⁻¹' S ⊆ S' ∪ HeightOneSpectrum.conjPlace ⁻¹' S')
    (hI : I' \ (S' ∪ HeightOneSpectrum.conjPlace ⁻¹' S') ⊆
      I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (h : IsFromU1 S' I' χ) : IsFromU1 S I χ := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  exact ⟨h.isLocallyConstant, η, h₁, fun a ha hw ↦
    h₂ a (FiniteAdeleRing.sIntegralUnits_mono (𝓞 E) E hS ha) fun w hw' ↦ hw w (hI hw'), h₃⟩

/-- A character that comes from $`U(1)` for a set {lean}`S'` comes from $`U(1)` for every
$`S \subseteq S'`: the idele character for {lean}`S'` is trivial on more ideles. -/
theorem anti_left (hS : S ⊆ S') (h : IsFromU1 S' I χ) : IsFromU1 S I χ := by
  have hT := Set.union_subset_union hS (Set.preimage_mono (f := HeightOneSpectrum.conjPlace) hS)
  exact h.mono hT (Set.sdiff_subset_sdiff_right hT)

/-- A character that comes from $`U(1)` for a set {lean}`I` comes from $`U(1)` for every
$`I' \supseteq I`: more congruence conditions cut out fewer ideles. -/
theorem mono_right (hI : I ⊆ I') (h : IsFromU1 S I χ) : IsFromU1 S I' χ :=
  h.mono subset_rfl (Set.sdiff_subset_sdiff_left hI)

variable (S I) in
/-- The trivial character comes from $`U(1)`, through the trivial idele character. -/
@[simp]
theorem one : IsFromU1 S I (1 : Field.absoluteGaloisGroup E →* C) :=
  ⟨(IsLocallyConstant.one : IsLocallyConstant (1 : Field.absoluteGaloisGroup E → C)), 1,
    fun _ ↦ MonoidHom.one_apply _, fun _ _ _ ↦ MonoidHom.one_apply _,
    fun _ _ _ ↦ by simp only [MonoidHom.one_apply]⟩

/-- A product of characters that come from $`U(1)` comes from $`U(1)`, through the product of the
idele characters. -/
theorem mul (h : IsFromU1 S I χ) (h' : IsFromU1 S I χ') : IsFromU1 S I (χ * χ') := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  obtain ⟨η', h₁', h₂', h₃'⟩ := h'.exists_ideleChar
  refine ⟨h.isLocallyConstant.mul h'.isLocallyConstant, η * η', fun x ↦ ?_,
    fun a ha hI ↦ ?_, fun x g hg ↦ ?_⟩
  · simp [h₁ x, h₁' x]
  · simp [h₂ a ha hI, h₂' a ha hI]
  · simp [h₃ x g hg, h₃' x g hg]

/-- A power of a character that comes from $`U(1)` comes from $`U(1)`. -/
theorem pow (h : IsFromU1 S I χ) (n : ℕ) : IsFromU1 S I (χ ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one S I
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- The values of a character that comes from $`U(1)` on representatives {lean}`g`, {lean}`g'` of
$`\operatorname{Art}_E(x)` and $`\operatorname{Art}_E(\operatorname{star}(x))` are inverse to each
other: they are $`\eta(x / \operatorname{star}(x))` and $`\eta(\operatorname{star}(x) / x)`. -/
theorem apply_mul_apply_eq_one_of_star (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ}
    {g g' : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x)
    (hg' : (g' : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E (star x)) :
    χ g * χ g' = 1 := by
  obtain ⟨η, -, -, h₃⟩ := h.exists_ideleChar
  rw [h₃ x g hg, h₃ _ g' hg', star_star]
  exact map_mul_eq_one η (by simp)

/-- If {lean}`x / star x` is a principal idele times a finite idele {lean}`a` that is a unit off
$`S \cup \operatorname{conj}(S)` and $`\equiv 1` at the places of {lean}`I` off
$`S \cup \operatorname{conj}(S)`, a character that comes from $`U(1)` is trivial on
$`\operatorname{Art}_E(x)`: the idele character is trivial on both factors. Such {lean}`a` form a
subgroup and $`(\mathbb{A}^f[E])^x` is commutative, so these products make up the subgroup generated
by the principal ideles and such {lean}`a`. -/
theorem apply_eq_one_of_div_star_eq_mul (h : IsFromU1 S I χ) {x a : (𝔸ᶠ[E])ˣ} {y : Eˣ}
    (ha : a ∈ FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (haI : ∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      FiniteAdeleRing.unitsProj E w a ∈
        (Valued.v (R := w.adicCompletion E)).valuationSubring.principalUnitGroup)
    (hx : x / star x = FiniteAdeleRing.unitEmbedding (𝓞 E) E y * a)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  obtain ⟨η, h₁, h₂, h₃⟩ := h.exists_ideleChar
  rw [h₃ x g hg, hx, map_mul, h₁ y, h₂ a ha haI, one_mul]

/-- If {lean}`x / star x` is principal, a character that comes from $`U(1)` is trivial on
$`\operatorname{Art}_E(x)`: the idele character is trivial on $`E^x`. -/
theorem apply_eq_one_of_div_star_mem_range (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ}
    (hx : x / star x ∈ (FiniteAdeleRing.unitEmbedding (𝓞 E) E).range)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp hx
  exact h.apply_eq_one_of_div_star_eq_mul (a := 1) (one_mem _)
    (fun w _ ↦ by rw [map_one]; exact one_mem _) (by rw [mul_one, hy]) hg

/-- A character that comes from $`U(1)` is trivial on the Artin image of every finite idele fixed
by complex conjugation, since then {lean}`x / star x = 1` is principal. -/
theorem apply_eq_one_of_star_eq (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ} (hx : star x = x)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 :=
  h.apply_eq_one_of_div_star_mem_range (by rw [hx, div_self']; exact one_mem _) hg

/-- If {lean}`x / star x` is a unit off $`S \cup \operatorname{conj}(S)` and $`\equiv 1` at the
places of {lean}`I` off $`S \cup \operatorname{conj}(S)`, a character that comes from $`U(1)` is
trivial on $`\operatorname{Art}_E(x)`: the idele character is trivial there. -/
theorem apply_eq_one_of_div_star_mem_of_congr_one (h : IsFromU1 S I χ) {x : (𝔸ᶠ[E])ˣ}
    (hx : x / star x ∈
      FiniteAdeleRing.sIntegralUnits (𝓞 E) E (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S))
    (hI : ∀ w ∈ I \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S),
      FiniteAdeleRing.unitsProj E w (x / star x) ∈
        (Valued.v (R := w.adicCompletion E)).valuationSubring.principalUnitGroup)
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) =
      TauCeti.ClassFieldTheory.finiteIdeleArtinMap E x) :
    χ g = 1 := by
  exact h.apply_eq_one_of_div_star_eq_mul (y := 1) hx hI (by rw [map_one, one_mul]) hg

end IsFromU1

end TauCeti.GaloisRep
