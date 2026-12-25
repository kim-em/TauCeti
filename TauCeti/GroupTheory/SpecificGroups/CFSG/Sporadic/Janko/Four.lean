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
# A transcribed presentation of the fourth Janko group

This file carries the $`J_4` row of the sporadic presentation data. It records John Bray's ATLAS
version 3 presentation on the type II standard generators $`x`, $`y`, and $`t` as a
{name}`TauCeti.GroupPresentation`, together with its exact source, generator convention,
transcription notes, expected counts, and count check.

The twelve relators are

```
x², y³, (xy)²³, [x,y]¹², [x,yxy]⁵,
(xyxyxy⁻¹)³(xyxy⁻¹xy⁻¹)³,
(xy(xyxy⁻¹)³)⁴,
t², [t,x], [t,yxy(xy⁻¹)²(xy)³],
(y t^(yxy⁻¹xyxy⁻¹x))³,
((yxyxyxy)³ t t^((xy)³y(xy)⁶y))².
```

Here $`r^s` means $`s^{-1}rs`, as in the ATLAS Magma source. The source's commutator convention is
$`[r,s] = r^{-1}s^{-1}rs`, opposite to Mathlib's {name}`commutatorElement`, so a source commutator
is stored as {forward_lean (ns := TauCeti.Sporadic)}`Relator.commInvInv r s`. The structured
expressions otherwise preserve the source's products, powers, and conjugates. The proved
{name}`TauCeti.Relator.toWord_toFreeGroup` is the audit boundary between these expressions and the
signed words consumed by {name}`PresentedGroup`.

Bolt, Bray, and Curtis prove a symmetric presentation of $`J_4` and convert it into an ordinary
three-generator presentation. The ATLAS publishes the resulting relator list as J4G2-P1; its
Magma file also records the double-coset-enumeration route through the involution centralizer
$`2^{1+12}\cdot3\cdot M_{22}\cdot2`, of index $`3980549947`.

As an independent transcription check, GAP 4.15.1 with AtlasRep 2.1.9 evaluates all twelve
compiled words below to the identity after applying the ATLAS restandardization program from the
112-dimensional characteristic-two representation's type I generators to type II generators.
This computation is provenance rather than a Lean theorem: the file asserts no order, finiteness,
simplicity, or identification result. The independent FiniteSimpleGroups development does not
cover $`J_4`, so no cross-check against that development is available.

## Independent source-to-Lean read-through

An independent read-through used the bytes of the ATLAS Magma source J4G2-P1.M whose SHA-256
digest is {lit}`0ed9ed620f24b22490d2cb32f202ecbeb422ff665b4614b9ad8c6a6d7b118135`. Its constructor
$`G<x,y,t>` fixes the generator order documented for
{forward (full := TauCeti.Sporadic.j4Presentation)}`j4Presentation`; the numeric count is
{forward (full := TauCeti.Sporadic.j4Presentation_generatorCount)}`j4Presentation_generatorCount`.

The first seven constructor entries are, one for one, the seven active $`M_{24}`-presentation words
on $`x,y` displayed above. The remaining five entries extend them in this source order:

```
t²,
[t,x],
[t, yxy (xy⁻¹)² (xy)³],
(y t^(yxy⁻¹xyxy⁻¹x))³,
((yxyxyxy)³ t t^((xy)³y(xy)⁶y))².
```

They agree with entries eight through twelve of
{forward (full := TauCeti.Sporadic.j4Presentation_transcribed)}`j4Presentation_transcribed`. In the
last two, expanding each source conjugate $`t^s` as $`s^{-1}ts` gives precisely the source conjugate
of $`t` by the first conjugating word and the source conjugate of $`t` by the second conjugating
word; the two conjugating words agree letter for letter with the Magma file. None of the twelve
constructor entries is commented out or marked redundant. This checks every source relator,
inverse, exponent, conjugating word, and source-order position independently of the original
transcription and closes this row's source-to-Lean read-through.

The row is a sealed definition, so it publishes an equation for each of its fields: the transcribed
relator expressions with their generator indices written out, and the provenance a manifest row
exists to record. Together with {name}`TauCeti.GroupPresentation.relators_def` and
{name}`TauCeti.GroupPresentation.mem_relatorSet_iff` the first of those determines the compiled
words and the relations defining the presented group, so a consumer reasons about the row without
unfolding it.

Three decidable checks accompany those equations. The relator lengths and their total record the
compiled data one word at a time and in aggregate, and cyclic reducedness is what makes such a
letter count comparable with a published presentation length, since both are measured after free
and cyclic reduction of each relator. This row records no published length, so the total here
states the transcription for a reviewer to compare with the source, rather than checking it against
a recorded number.

## Main definitions and results

* {forward}`TauCeti.Sporadic.j4Presentation`: John Bray's ATLAS finite presentation of $`J_4`.
* {forward}`TauCeti.Sporadic.j4Presentation_transcribed` and the equations for the remaining fields:
  the characterization of the sealed row.
* {forward}`TauCeti.Sporadic.j4Presentation_map_length_relators`,
  {forward}`TauCeti.Sporadic.j4Presentation_totalLength` and
  {forward}`TauCeti.Sporadic.j4Presentation_relatorsCyclicallyReduced`: the three checks on the
  compiled words.

## References

* S. W. Bolt, J. N. Bray, and R. T. Curtis, _Symmetric presentation of the Janko group J₄_,
  Journal of the London Mathematical Society *76* (2007), 683--701,
  {url}`https://doi.org/10.1112/jlms/jdm086`.
* R. A. Wilson, R. A. Parker, J. N. Bray et al., _ATLAS of Finite Group Representations_, version 3,
  presentation J4G2-P1, contributed by John Bray,
  {url}`https://brauer.maths.qmul.ac.uk/Atlas/v3/pres/J4G2-P1`, with the relator list and
  enumeration notes in {url}`https://brauer.maths.qmul.ac.uk/Atlas/spor/J4/mag/J4G2-P1.M`.
-/

public section

namespace TauCeti.Sporadic

private abbrev x : Relator (Fin 3) := .gen 0

private abbrev y : Relator (Fin 3) := .gen 1

private abbrev t : Relator (Fin 3) := .gen 2

@[inherit_doc Relator.mul]
local infixl:70 " ⬝ " => Relator.mul

/-- The source's conjugate $`r^s = s^{-1}rs`. -/
private abbrev sourceConj (r s : Relator (Fin 3)) : Relator (Fin 3) :=
  .inv s ⬝ r ⬝ s

/-- The sixth relator of the ATLAS presentation. -/
private abbrev sixthWord : Relator (Fin 3) :=
  .pow (x ⬝ y ⬝ x ⬝ y ⬝ x ⬝ .inv y) 3 ⬝
    .pow (x ⬝ y ⬝ x ⬝ .inv y ⬝ x ⬝ .inv y) 3

/-- The word conjugating {name}`t` in the eleventh relator. -/
private abbrev firstConjugator : Relator (Fin 3) :=
  y ⬝ x ⬝ .inv y ⬝ x ⬝ y ⬝ x ⬝ .inv y ⬝ x

/-- The word conjugating {name}`t` in the twelfth relator. -/
private abbrev secondConjugator : Relator (Fin 3) :=
  .pow (x ⬝ y) 3 ⬝ y ⬝ .pow (x ⬝ y) 6 ⬝ y

/-- John Bray's ATLAS version 3 finite presentation of the fourth Janko group $`J_4` on its
type II standard generators {name}`x`, {name}`y`, and {name}`t`.

The ATLAS lists this as a presentation of the abstract group, separately from the relations used
only to recognize standard generators inside an existing group. No structural property of the
presented group is asserted here: this definition records only the cited generators and relators.

Generator order (starting at index zero): {name}`x`, {name}`y`, {name}`t`.

Source: S. W. Bolt, J. N. Bray, and R. T. Curtis, Symmetric presentation of the Janko group J4, J.
London Math. Soc. 76 (2007), 683-701; R. A. Wilson, R. A. Parker, J. N. Bray et al., ATLAS of
Finite Group Representations, version 3.

Source locator: Bolt-Bray-Curtis, Section 5, doi:10.1112/jlms/jdm086; ATLAS presentation J4G2-P1,
https://brauer.maths.qmul.ac.uk/Atlas/v3/pres/J4G2-P1; relator list and enumeration notes,
https://brauer.maths.qmul.ac.uk/Atlas/spor/J4/mag/J4G2-P1.M

Generator convention: The ATLAS type II standard generators x, y, and t of J4, in that order, so
indices 0, 1, and 2 are x, y, and t. Products are read left to right, negative exponents denote
inverses, \[r,s\] denotes r^-1 s^-1 r s, and r^s denotes s^-1 r s.

Transcription notes: The twelve words are stored in the order of the ATLAS Magma file; none is
marked redundant. Source conjugates are expanded as $`s^{-1}\cdot r\cdot s`, while products and
natural powers remain structured. GAP 4.15.1 with AtlasRep 2.1.9 checks the twelve compiled words on
type II generators obtained by the ATLAS restandardization program from the 112-dimensional
characteristic-two matrix representation of J4. The source's double-coset route enumerates
3980549947 cosets of the involution centralizer. -/
def j4Presentation : GroupPresentation where
  generatorCount := 3
  expectedRelatorCount := 12
  transcribed :=
    [ .pow x 2,
      .pow y 3,
      .pow (x ⬝ y) 23,
      .pow (.commInvInv x y) 12,
      .pow (.commInvInv x (y ⬝ x ⬝ y)) 5,
      sixthWord,
      .pow (x ⬝ y ⬝ .pow (x ⬝ y ⬝ x ⬝ .inv y) 3) 4,
      .pow t 2,
      .commInvInv t x,
      .commInvInv t (y ⬝ x ⬝ y ⬝ .pow (x ⬝ .inv y) 2 ⬝ .pow (x ⬝ y) 3),
      .pow (y ⬝ sourceConj t firstConjugator) 3,
      .pow (.pow (y ⬝ x ⬝ y ⬝ x ⬝ y ⬝ x ⬝ y) 3 ⬝ t ⬝
        sourceConj t secondConjugator) 2 ]

/-- The number of generators in the presentation of $`J_4`. The row's body is sealed, so this is
what lets a
consumer see that it is a three-generator presentation. -/
@[simp]
theorem j4Presentation_generatorCount : j4Presentation.generatorCount = 3 := by
  simp [j4Presentation]

/-- The relator count $`J_4`'s source states; see
{name}`TauCeti.Sporadic.j4Presentation_generatorCount`. -/
@[simp]
theorem j4Presentation_expectedRelatorCount : j4Presentation.expectedRelatorCount = 12 := by
  simp [j4Presentation]

/-- The relator expressions transcribed for $`J_4`, with their generator indices written out and the
private abbreviations of this file expanded.

The row's body is sealed, so this is the equation that characterizes it: with
{name}`TauCeti.GroupPresentation.relators_def` it determines the compiled words, and with
{name}`TauCeti.GroupPresentation.mem_relatorSet_iff` it determines the relations defining
{name}`TauCeti.GroupPresentation.Group`, so a consumer never has to unfold the row. Indices $`0`,
$`1` and $`2` are the generators {name}`x`, {name}`y` and {name}`t`, and the bounds come from
{name}`TauCeti.Sporadic.j4Presentation_generatorCount`. Each source conjugate $`r^s` appears as the
bracketed $`s^{-1}rs`, since the stored expression is a tree and not a flat word. -/
@[simp]
theorem j4Presentation_transcribed :
    j4Presentation.transcribed =
      [ -- x²
        .pow (.gen ⟨0, by simp⟩) 2,
        -- y³
        .pow (.gen ⟨1, by simp⟩) 3,
        -- (xy)²³
        .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 23,
        -- [x,y]¹², in the source's commutator convention
        .pow (.comm (.inv (.gen ⟨0, by simp⟩)) (.inv (.gen ⟨1, by simp⟩))) 12,
        -- [x,yxy]⁵
        .pow (.comm (.inv (.gen ⟨0, by simp⟩))
          (.inv (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩))) 5,
        -- (xyxyxy⁻¹)³(xyxy⁻¹xy⁻¹)³
        .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝
          .gen ⟨0, by simp⟩ ⬝ .inv (.gen ⟨1, by simp⟩)) 3 ⬝
          .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝
            .inv (.gen ⟨1, by simp⟩) ⬝ .gen ⟨0, by simp⟩ ⬝ .inv (.gen ⟨1, by simp⟩)) 3,
        -- (xy(xyxy⁻¹)³)⁴
        .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝
          .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝
            .inv (.gen ⟨1, by simp⟩)) 3) 4,
        -- t²
        .pow (.gen ⟨2, by simp⟩) 2,
        -- [t,x]
        .comm (.inv (.gen ⟨2, by simp⟩)) (.inv (.gen ⟨0, by simp⟩)),
        -- [t,yxy(xy⁻¹)²(xy)³]
        .comm (.inv (.gen ⟨2, by simp⟩))
          (.inv (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝
            .pow (.gen ⟨0, by simp⟩ ⬝ .inv (.gen ⟨1, by simp⟩)) 2 ⬝
            .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 3)),
        -- (y t^(yxy⁻¹xyxy⁻¹x))³
        .pow (.gen ⟨1, by simp⟩ ⬝
          (.inv (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .inv (.gen ⟨1, by simp⟩) ⬝
              .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝
              .inv (.gen ⟨1, by simp⟩) ⬝ .gen ⟨0, by simp⟩) ⬝
            .gen ⟨2, by simp⟩ ⬝
            (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .inv (.gen ⟨1, by simp⟩) ⬝
              .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝
              .inv (.gen ⟨1, by simp⟩) ⬝ .gen ⟨0, by simp⟩))) 3,
        -- ((yxyxyxy)³ t t^((xy)³y(xy)⁶y))²
        .pow (.pow (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝
            .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 3 ⬝
          .gen ⟨2, by simp⟩ ⬝
          (.inv (.pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 3 ⬝ .gen ⟨1, by simp⟩ ⬝
              .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 6 ⬝ .gen ⟨1, by simp⟩) ⬝
            .gen ⟨2, by simp⟩ ⬝
            (.pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 3 ⬝ .gen ⟨1, by simp⟩ ⬝
              .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 6 ⬝ .gen ⟨1, by simp⟩))) 2 ] := by
  simp [j4Presentation, Relator.commInvInv]

/-- The relator count recorded for $`J_4` agrees with the transcribed data. -/
theorem j4Presentation_matchesMetadata : j4Presentation.matchesMetadata := by
  decide

/-- The lengths of the twelve compiled relator words for $`J_4`, in the order of the ATLAS Magma
file.

Reading the counts off one relator at a time is what lets a reviewer locate a discrepancy, rather
than only observe one in the total of {forward}`TauCeti.Sporadic.j4Presentation_totalLength`. -/
theorem j4Presentation_map_length_relators :
    j4Presentation.relators.map List.length =
      [2, 3, 46, 48, 40, 36, 56, 2, 4, 28, 54, 126] := by
  simp [GroupPresentation.relators_def, j4Presentation]

/-- The compiled relator words for $`J_4` have $`445` letters in total. The row records no published
length, so this figure states the transcribed data for a reviewer to compare with the source,
rather than checking it against a recorded number. -/
theorem j4Presentation_totalLength : j4Presentation.totalLength = 445 := by
  rw [GroupPresentation.totalLength_def, j4Presentation_map_length_relators]
  decide

/-- Every compiled relator word for $`J_4` is cyclically reduced. This is what makes the letter
count of {name}`TauCeti.Sporadic.j4Presentation_totalLength` comparable with a published
presentation length, which is measured after free and cyclic reduction of each relator. -/
theorem j4Presentation_relatorsCyclicallyReduced :
    j4Presentation.relatorsCyclicallyReduced := by
  simp only [GroupPresentation.relatorsCyclicallyReduced_iff, GroupPresentation.relators_def,
    j4Presentation, List.map_cons, List.map_nil, Relator.toWord_mul, Relator.toWord_pow,
    Relator.toWord_inv, Relator.toWord_commInvInv, Relator.toWord_gen]
  decide

end TauCeti.Sporadic
