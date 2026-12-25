/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.GroupPresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# A transcribed presentation of the second Janko group

This file carries the $`J_2` row of the sporadic presentation manifest. It records a published
two-generator, three-relator presentation in {name}`TauCeti.GroupPresentation`, including its exact
source, generator convention, transcription notes, and expected counts.

The presentation is the $`n = 7`, order $`604800` entry in Section 3 of Stoytchev's paper. In the
source's notation it is

```
⟨a, b | aba = bab,
         ab²a = b⁵,
         (ab⁻¹ab⁻³a³b⁻¹)³a⁷ = 1⟩.
```

The source writes the exponent in the last relation as $`\pm3`, thereby giving two presentations;
this file chooses the displayed positive exponent. Equalities are transcribed as relators by
multiplying the left-hand side by the inverse of the right-hand side. Thus the first two compiled
words are $`a b a B A B` and $`a b b a B B B B B`, where capitals denote inverses.

## Checks

The relator count is checked by
{forward (full := TauCeti.Sporadic.j2Presentation_matchesMetadata)}`j2Presentation_matchesMetadata`.
The stored expressions preserve the source's powers and display each relation in the same
left-to-right order; {name (full := TauCeti.Relator.toWord_toFreeGroup)}`Relator.toWord_toFreeGroup`
is the already-proved audit boundary from those expressions to the signed words used by
{name}`PresentedGroup`.

Three further decidable checks record the compiled words: their lengths one relator at a time,
their total, and cyclic reducedness, which is what makes such a letter count comparable with a
published presentation length, since both are measured after free and cyclic reduction of each
relator. This row records no published length, so the total here states the transcription for a
reviewer to compare with the source, rather than checking it against a recorded number.

The row is a sealed definition, so it also publishes an equation for each of its fields: the
transcribed relator expressions with their generator indices written out, and the provenance a
manifest row exists to record. Together with {name}`TauCeti.GroupPresentation.relators_def` and
{name}`TauCeti.GroupPresentation.mem_relatorSet_iff` the first of those determines the compiled
words and the relations defining the presented group, so a consumer reasons about the row without
unfolding it.

As an independent transcription check, the exact three relators below were enumerated with GAP
4.15.1 over the trivial subgroup; the resulting finitely presented group has order $`604800`,
agreeing with both the paper and GAP's Atlas group $`J_2`. This computation is provenance for the
transcription, not a Lean theorem, and this file asserts no order, finiteness, simplicity, or
identification result.

## Independent source-to-Lean read-through

An independent read-through used the bytes of the arXiv v1 PDF whose SHA-256 digest is
{lit}`ecdc292ea95ec143251eef270c892bac9edeb4fbf4302f494cf71db75dbf79f6`. In Section 3, under
$`n = 7` (Hurwitz groups), the order-$`604800` entry labelled $`J_2` first presents

```
aba = bab,
ab²a = b⁵,
(ab⁻¹ab⁻³a³b⁻¹)^(±3) a⁷ = 1.
```

The source then gives a second efficient presentation with the long word moved into the right-hand
side of the second equality; this row deliberately transcribes the first display. Its choice of the
positive sign gives the third entry of
{forward (full := TauCeti.Sporadic.j2Presentation_transcribed)}`j2Presentation_transcribed` exactly.
For the first equality, multiplying by $`(bab)^{-1}` gives the stored six-letter relator; for the
second, multiplying by $`b^{-5}` gives the stored nine-letter relator. Thus the source family,
chosen display, sign, equation orientation, every exponent, and all three source-order positions
agree with the sealed row. This comparison was performed from the pinned PDF bytes independently of
the original transcription and closes this row's source-to-Lean read-through.

## Independent comparison with FiniteSimpleGroups

The comparison used finite-simple-groups-lean at commit
[7f09e33a9ceef6b59ce03e34cd4f0558c763e325][finitesimplegroupslean-7f09e33], whose named permutations
j2a, j2b, j2c, and j2d generate a subgroup of {lean}`Equiv.Perm (Fin 100)` with proved order
$`604800` and proved simplicity. Write those permutations as $`x`, $`y`, $`z`, and $`w`. The
following words in them give images of Stoytchev's presentation generators (products are written in
display order):

```
a = w z x⁻¹ z y⁻¹ w⁻¹ w⁻¹ x⁻¹ w x z⁻¹ x z⁻¹ x⁻¹ z y⁻¹ y⁻¹ x⁻¹ y z x x
b = w⁻¹ y x⁻¹ w y w z y w⁻¹ x z x⁻¹ y⁻¹ x y z⁻¹ w⁻¹ z⁻¹ y x y x⁻¹
    z⁻¹ z⁻¹ x⁻¹ x⁻¹ w z⁻¹.
```

Both displayed permutations have order $`7`, and direct calculation makes all three compiled
relators in this module equal to the identity, including the row's chosen positive exponent in the
last relation. Schreier--Sims membership checks put $`a,b` in the subgroup generated by $`x,y,z,w`
and put all four named generators back in $`\langle a,b\rangle`; this pair therefore generates the
pinned group of order $`604800`.

The check used Python 3.14.6 and SymPy 1.14.0. Concatenating the forward image tables for $`a` and
then $`b`, with each image stored as one byte, has SHA-256
{lit}`2208e51b4e8a911e8618a614f0c475cc88b08e3a858fa137e304d6e63c4c6f71`. This is the independent
comparison artifact; no external code or permutation data is imported into Tau Ceti.

## Main definitions and results

* {forward}`TauCeti.Sporadic.j2Presentation`: Stoytchev's finite presentation of $`J_2`.
* {forward}`TauCeti.Sporadic.j2Presentation_transcribed` and the equations for the remaining fields:
  the characterization of the sealed row.
* {forward}`TauCeti.Sporadic.j2Presentation_map_length_relators`,
  {forward}`TauCeti.Sporadic.j2Presentation_totalLength` and
  {forward}`TauCeti.Sporadic.j2Presentation_relatorsCyclicallyReduced`: the three checks on the
  compiled words.

## References

* O. Stoytchev, _A Class of Efficient Presentations of Finite Simple Groups_,
  arXiv:2011.05660v1 (2020), Section 3, $`n = 7`, order $`604800` entry.
* KitaKen1, _FiniteSimpleGroups_, $`J_2` construction at commit
  [7f09e33a9ceef6b59ce03e34cd4f0558c763e325][finitesimplegroupslean-7f09e33],
  {url}`https://github.com/KitaKen1/finite-simple-groups-lean`.

[finitesimplegroupslean-7f09e33]: https://github.com/KitaKen1/finite-simple-groups-lean/tree/7f09e33a9ceef6b59ce03e34cd4f0558c763e325
-/

public section

namespace TauCeti.Sporadic

private abbrev a : Relator (Fin 2) := .gen 0

private abbrev b : Relator (Fin 2) := .gen 1

@[inherit_doc Relator.mul]
local infixl:70 " ⬝ " => Relator.mul

/-- The word $`ab^{-1}ab^{-3}a^3b^{-1}` occurring in Stoytchev's presentation of $`J_2`. -/
private abbrev j2Word : Relator (Fin 2) :=
  a ⬝ .inv b ⬝ a ⬝ .pow (.inv b) 3 ⬝ .pow a 3 ⬝ .inv b

/-- A finite presentation of the second Janko group $`J_2`, transcribed from the order $`604800`
entry in Section 3 of Stoytchev's _A Class of Efficient Presentations of Finite Simple Groups_.

The source obtains this presentation by enumerating the finitely presented group and checking that
the group of order $`604800` is simple. No such structural property is asserted here:
this definition records only the cited generators and relations.

Generator order (starting at index zero): {name}`a`, {name}`b`.

Source: O. Stoytchev, A Class of Efficient Presentations of Finite Simple Groups,
arXiv:2011.05660v1 (2020).

Source locator: Section 3, n = 7, order 604800 entry (the presentation labelled $`J_2`)

Generator convention: The generators a and b of the source, in that order, so index 0 is a and
index 1 is b. Products are read left to right, negative exponents denote inverses, and each
displayed equality is imposed as a relator equal to the identity.

Transcription notes: The relations aba = bab and ab^2 a = b^5 are transcribed as aba(bab)^-1 and
ab^2 a b^-5. For the source's final relation (a b^-1 a b^-3 a^3 b^-1)^(±3) a^7 = 1, this row
chooses the positive exponent +3. GAP 4.15.1 independently enumerates these exact three relators
to order 604800. -/
def j2Presentation : GroupPresentation where
  generatorCount := 2
  expectedRelatorCount := 3
  transcribed :=
    [ a ⬝ b ⬝ a ⬝ .inv (b ⬝ a ⬝ b),
      a ⬝ .pow b 2 ⬝ a ⬝ .pow (.inv b) 5,
      .pow j2Word 3 ⬝ .pow a 7 ]

/-- The number of generators in the presentation of $`J_2`. The row's body is sealed, so this is
what lets a
consumer see that it is a two-generator presentation. -/
@[simp]
theorem j2Presentation_generatorCount : j2Presentation.generatorCount = 2 := by
  simp [j2Presentation]

/-- The relator count $`J_2`'s source states; see
{name}`TauCeti.Sporadic.j2Presentation_generatorCount`. -/
@[simp]
theorem j2Presentation_expectedRelatorCount : j2Presentation.expectedRelatorCount = 3 := by
  simp [j2Presentation]

/-- The relator expressions transcribed for $`J_2`, with their generator indices written out and the
private abbreviation of this file expanded.

The row's body is sealed, so this is the equation that characterizes it: with
{name}`TauCeti.GroupPresentation.relators_def` it determines the compiled words, and with
{name}`TauCeti.GroupPresentation.mem_relatorSet_iff` it determines the relations defining
{name}`TauCeti.GroupPresentation.Group`, so a consumer never has to unfold the row. Index $`0` is
the generator {name}`a` and index $`1` is {name}`b`, and the bounds come from
{name}`TauCeti.Sporadic.j2Presentation_generatorCount`. -/
@[simp]
theorem j2Presentation_transcribed :
    j2Presentation.transcribed =
      [ -- aba(bab)⁻¹
        .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝
          .inv (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩),
        -- ab²ab⁻⁵
        .gen ⟨0, by simp⟩ ⬝ .pow (.gen ⟨1, by simp⟩) 2 ⬝ .gen ⟨0, by simp⟩ ⬝
          .pow (.inv (.gen ⟨1, by simp⟩)) 5,
        -- (ab⁻¹ab⁻³a³b⁻¹)³a⁷
        .pow (.gen ⟨0, by simp⟩ ⬝ .inv (.gen ⟨1, by simp⟩) ⬝ .gen ⟨0, by simp⟩ ⬝
          .pow (.inv (.gen ⟨1, by simp⟩)) 3 ⬝ .pow (.gen ⟨0, by simp⟩) 3 ⬝
          .inv (.gen ⟨1, by simp⟩)) 3 ⬝ .pow (.gen ⟨0, by simp⟩) 7 ] := by
  simp [j2Presentation]

/-- The relator count recorded for $`J_2` agrees with the transcribed data. -/
theorem j2Presentation_matchesMetadata : j2Presentation.matchesMetadata := by decide

/-- The lengths of the three compiled relator words for $`J_2`, in the order of the source.

Reading the counts off one relator at a time is what lets a reviewer locate a discrepancy, rather
than only observe one in the total of {forward}`TauCeti.Sporadic.j2Presentation_totalLength`. -/
theorem j2Presentation_map_length_relators :
    j2Presentation.relators.map List.length = [6, 9, 37] := by
  simp [GroupPresentation.relators_def, j2Presentation]

/-- The compiled relator words for $`J_2` have $`52` letters in total. The row records no published
length, so this figure states the transcribed data for a reviewer to compare with the source,
rather than checking it against a recorded number. -/
theorem j2Presentation_totalLength : j2Presentation.totalLength = 52 := by
  rw [GroupPresentation.totalLength_def, j2Presentation_map_length_relators]
  decide

/-- Every compiled relator word for $`J_2` is cyclically reduced. This is what makes the letter
count of {name}`TauCeti.Sporadic.j2Presentation_totalLength` comparable with a published
presentation length, which is measured after free and cyclic reduction of each relator. -/
theorem j2Presentation_relatorsCyclicallyReduced :
    j2Presentation.relatorsCyclicallyReduced := by
  simp only [GroupPresentation.relatorsCyclicallyReduced_iff, GroupPresentation.relators_def,
    j2Presentation, List.map_cons, List.map_nil, Relator.toWord_mul, Relator.toWord_pow,
    Relator.toWord_inv, Relator.toWord_gen]
  decide

end TauCeti.Sporadic
