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
# A transcribed presentation of the Harada--Norton group

This file carries the $`\mathrm{HN}` row of the sporadic presentation data. It records the corrected
five-generator presentation of the Harada--Norton group given by Bray and Curtis as a
{name}`TauCeti.GroupPresentation`, together with its source, generator convention, transcription
notes, characteristic equations, and decidable checks on the compiled and freely reduced relator
words.

The nineteen relators are

```
a⁴, [a²,b], b⁷, (ab²)⁴, a⁻²(abab³)³, ((ab)³ab⁻³)²,
c²a², [a,c], [bab,c], (bab³c)³,
d², (ad)², [b,d], d^(cbcb⁻¹)(cd)³,
t⁵, t^a t², t^c t⁻², [t,b], (dt)³.
```

Here $`[r,s] = r^{-1}s^{-1}rs` and $`r^s = s^{-1}rs`, following the Magma source. Mathlib's
{name}`commutatorElement` uses the opposite commutator convention, so a source commutator is
represented by {forward_lean (ns := TauCeti.Sporadic)}`Relator.commInvInv r s`. Conjugates are
expanded directly in the structured expressions. The proved
{name}`TauCeti.Relator.toWord_toFreeGroup` theorem is the audit boundary between these expressions
and the signed words consumed by {name}`PresentedGroup`.

Section 4 of Bray--Curtis constructs $`\mathrm{HN}` as a quotient of a progenitor by coset
enumeration over the visible subgroup $`2\cdot \mathrm{HS}:2`. Section 5 derives the five-generator
presentation used here. The authors' corrected Magma file [HNpb.m][HNpb] gives the same nineteen
relators exactly; in particular, it uses $`(ad)^2`, correcting the preprint's $`[a,d]` at that
position. The source describes $`c` and $`d` as generators adjoined while successively presenting
$`U_3(5):2` and $`\mathrm{HS}:2`, and $`t` as the order-five symmetric generator whose final
relations produce $`\mathrm{HN}`.

For this audit, the source-to-Lean transcription was independently read against the first
presentation in the corrected machine-readable [HNpb.m][HNpb] file. All nineteen expressions agree
in order, including the conjugation convention in the fourteenth relator. The fifth compiled word
has the freely cancelling boundary $`a^{-2}a`; the checks below therefore record the raw total of
$`153` letters alongside the freely reduced length of each relator, and prove that every reduced
word is cyclically reduced. This file asserts no order, finiteness, simplicity, or identification
result.

## Independent source-to-Lean read-through

The independent read-through used the bytes of the corrected machine-readable source [HNpb.m][HNpb]
whose SHA-256 digest is
{lit}`69a39c69670aa28dd28f2b3c9ec8f44c35086174d97ba4fc073a16ad7ecec596`. The first constructor is
$`G<a,b,c,d,t>`, fixing exactly the generator names and order used by the Lean row. Reading that
constructor from top to bottom gives

```
a⁴, [a²,b], b⁷, (ab²)⁴, a⁻²(abab³)³, ((ab)³ab⁻³)²,
c²a², [a,c], [bab,c], (bab³c)³,
d², (ad)², [b,d], d^(cbcb⁻¹)(cd)³,
t⁵, t^a t², t^c t⁻², [t,b], (dt)³.
```

These are exactly the nineteen entries of
{forward (full := TauCeti.Sporadic.hnPresentation_transcribed)}`hnPresentation_transcribed`. In
particular, the Lean row preserves the corrected twelfth word $`(ad)^2`; expands the Magma
conjugates using $`r^s = s^{-1}rs`, including the full conjugator $`cbcb^{-1}` in the fourteenth
word; and uses the source commutator $`[r,s] = r^{-1}s^{-1}rs`. The same file contains a second
nineteen-relator constructor whose only changed entry is the fifth, replaced there by $`[a,b^3]^3`;
the row explicitly transcribes the first presentation and therefore correctly retains
$`a^{-2}(abab^3)^3`. There are no commented or optional entries inside that first constructor. This
checks every source relator, inverse, exponent, conjugation boundary, and constructor boundary
independently of the original transcription and closes this row's source-to-Lean read-through.

## Main definitions and results

* {forward}`TauCeti.Sporadic.hnPresentation`: the Bray--Curtis finite presentation of
  $`\mathrm{HN}`.
* {forward}`TauCeti.Sporadic.hnPresentation_transcribed` and the equations for the remaining fields:
  the characterization of the sealed row.
* {forward}`TauCeti.Sporadic.hnPresentation_map_length_relators` and
  {forward}`TauCeti.Sporadic.hnPresentation_totalLength`: the compiled-word length checks.
* {forward}`TauCeti.Sporadic.hnPresentation_map_length_reduce_relators` and
  {forward}`TauCeti.Sporadic.isCyclicallyReduced_reduce_mem_hnPresentation_relators`: the
  corresponding freely reduced checks.

## References

* J. N. Bray and R. T. Curtis, *Monomial modular representations and symmetric generation of the
  Harada--Norton group*, J. Algebra *268* (2003), no. 2, 723--743, Sections 4--5,
  {url}`https://doi.org/10.1016/S0021-8693(03)00298-9`.
* The authors' corrected version and known-errors record,
  {url}`https://webspace.maths.qmul.ac.uk/j.n.bray/Papers/HN/HN.html`, and the corrected
  machine-readable presentation,
  {url}`https://webspace.maths.qmul.ac.uk/j.n.bray/Papers/HN/HNpb.m`.
* The presentation-row characterization and audit theorem scaffold is adapted from the Janko-row
  formalization in {url}`https://github.com/TauCetiProject/TauCeti/pull/5283`.

[HNpb]: https://webspace.maths.qmul.ac.uk/j.n.bray/Papers/HN/HNpb.m
-/

public section

namespace TauCeti.Sporadic

private abbrev a : Relator (Fin 5) := .gen 0

private abbrev b : Relator (Fin 5) := .gen 1

private abbrev c : Relator (Fin 5) := .gen 2

private abbrev d : Relator (Fin 5) := .gen 3

private abbrev t : Relator (Fin 5) := .gen 4

@[inherit_doc Relator.mul]
local infixl:70 " ⬝ " => Relator.mul

/-- The word $`c b c b^{-1}` conjugating {name}`d` in the fourteenth relator. -/
private abbrev dConjugator : Relator (Fin 5) :=
  c ⬝ b ⬝ c ⬝ .inv b

/-- The corrected Bray--Curtis finite presentation of the Harada--Norton group $`\mathrm{HN}` on
five generators.

The paper proves that this is a presentation of the abstract group, rather than a
semi-presentation used only to recognize generators inside an existing group. No structural
property of the presented group is asserted here: this definition records only the cited
generators and relators.

Generator order (starting at index zero): {name}`a`, {name}`b`, {name}`c`, {name}`d`, {name}`t`.

Source: J. N. Bray and R. T. Curtis, Monomial modular representations and symmetric generation of
the Harada--Norton group, J. Algebra 268 (2003), 723--743.

Source locator: Sections 4--5, especially p. 735; corrected Magma file HNpb.m at
https://webspace.maths.qmul.ac.uk/j.n.bray/Papers/HN/HNpb.m

Generator convention: The generators a, b, c, d and t of Bray--Curtis HNpb.m, in that order, so
indices 0 through 4 have those names. Products are read left to right, negative exponents denote
inverses, \[r,s\] denotes r^-1 s^-1 r s, and r^s denotes s^-1 r s.

Transcription notes: The nineteen words in the first presentation of the corrected HNpb.m file are
stored as nineteen relators equal to the identity. They agree in order and spelling with the
five-generator presentation displayed in Section 5 of the corrected paper. The corrected source uses
$`(a\cdot d)^2` as its twelfth relator; the authors' known-errors record notes that the preprint's
\[a,d\] at this position was wrong. An independent source-to-Lean read-through of the corrected
HNpb.m file confirms all nineteen stored expressions and their order. -/
def hnPresentation : GroupPresentation where
  generatorCount := 5
  expectedRelatorCount := 19
  transcribed :=
    [ .pow a 4,
      Relator.commInvInv (.pow a 2) b,
      .pow b 7,
      .pow (a ⬝ .pow b 2) 4,
      .pow (.inv a) 2 ⬝ .pow (a ⬝ b ⬝ a ⬝ .pow b 3) 3,
      .pow (.pow (a ⬝ b) 3 ⬝ a ⬝ .pow (.inv b) 3) 2,
      .pow c 2 ⬝ .pow a 2,
      Relator.commInvInv a c,
      Relator.commInvInv (b ⬝ a ⬝ b) c,
      .pow (b ⬝ a ⬝ .pow b 3 ⬝ c) 3,
      .pow d 2,
      .pow (a ⬝ d) 2,
      Relator.commInvInv b d,
      .inv dConjugator ⬝ d ⬝ dConjugator ⬝ .pow (c ⬝ d) 3,
      .pow t 5,
      .inv a ⬝ t ⬝ a ⬝ .pow t 2,
      .inv c ⬝ t ⬝ c ⬝ .pow (.inv t) 2,
      Relator.commInvInv t b,
      .pow (d ⬝ t) 3 ]

/-- The number of generators in the presentation of $`\mathrm{HN}`. The row's body is sealed, so
this equation is what shows a consumer that the transcription is on five generators, and it supplies
the index bounds in {forward}`TauCeti.Sporadic.hnPresentation_transcribed`. -/
@[simp]
theorem hnPresentation_generatorCount : hnPresentation.generatorCount = 5 := by
  simp [hnPresentation]

/-- The relator count stated by the $`\mathrm{HN}` source. -/
@[simp]
theorem hnPresentation_expectedRelatorCount : hnPresentation.expectedRelatorCount = 19 := by
  simp [hnPresentation]

/-- The relator expressions transcribed for $`\mathrm{HN}`, with their generator indices written
out.

The row's body is sealed, so this is the equation that characterizes it: with
{name}`TauCeti.GroupPresentation.relators_def` it determines the compiled words, and with
{name}`TauCeti.GroupPresentation.mem_relatorSet_iff` it determines the relations defining
{name}`TauCeti.GroupPresentation.Group`, so a consumer auditing the transcription never has to
unfold the row. Indices $`0` through $`4` are the generators {name}`a`, {name}`b`, {name}`c`,
{name}`d` and {name}`t`, and their bounds come from
{name}`TauCeti.Sporadic.hnPresentation_generatorCount`. -/
@[simp]
theorem hnPresentation_transcribed :
    hnPresentation.transcribed =
      [ -- a⁴
        .pow (.gen ⟨0, by simp⟩) 4,
        -- [a², b]
        Relator.comm (.inv (.pow (.gen ⟨0, by simp⟩) 2)) (.inv (.gen ⟨1, by simp⟩)),
        -- b⁷
        .pow (.gen ⟨1, by simp⟩) 7,
        -- (ab²)⁴
        .pow (.gen ⟨0, by simp⟩ ⬝ .pow (.gen ⟨1, by simp⟩) 2) 4,
        -- a⁻²(abab³)³
        .pow (.inv (.gen ⟨0, by simp⟩)) 2 ⬝
          .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝
            .pow (.gen ⟨1, by simp⟩) 3) 3,
        -- ((ab)³ab⁻³)²
        .pow (.pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩) 3 ⬝ .gen ⟨0, by simp⟩ ⬝
          .pow (.inv (.gen ⟨1, by simp⟩)) 3) 2,
        -- c²a²
        .pow (.gen ⟨2, by simp⟩) 2 ⬝ .pow (.gen ⟨0, by simp⟩) 2,
        -- [a, c]
        Relator.comm (.inv (.gen ⟨0, by simp⟩)) (.inv (.gen ⟨2, by simp⟩)),
        -- [bab, c]
        Relator.comm
          (.inv (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .gen ⟨1, by simp⟩))
          (.inv (.gen ⟨2, by simp⟩)),
        -- (bab³c)³
        .pow (.gen ⟨1, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝ .pow (.gen ⟨1, by simp⟩) 3 ⬝
          .gen ⟨2, by simp⟩) 3,
        -- d²
        .pow (.gen ⟨3, by simp⟩) 2,
        -- (ad)²
        .pow (.gen ⟨0, by simp⟩ ⬝ .gen ⟨3, by simp⟩) 2,
        -- [b, d]
        Relator.comm (.inv (.gen ⟨1, by simp⟩)) (.inv (.gen ⟨3, by simp⟩)),
        -- d^(cbcb⁻¹)(cd)³
        .inv (.gen ⟨2, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨2, by simp⟩ ⬝
            .inv (.gen ⟨1, by simp⟩)) ⬝ .gen ⟨3, by simp⟩ ⬝
          (.gen ⟨2, by simp⟩ ⬝ .gen ⟨1, by simp⟩ ⬝ .gen ⟨2, by simp⟩ ⬝
            .inv (.gen ⟨1, by simp⟩)) ⬝ .pow (.gen ⟨2, by simp⟩ ⬝ .gen ⟨3, by simp⟩) 3,
        -- t⁵
        .pow (.gen ⟨4, by simp⟩) 5,
        -- t^a t²
        .inv (.gen ⟨0, by simp⟩) ⬝ .gen ⟨4, by simp⟩ ⬝ .gen ⟨0, by simp⟩ ⬝
          .pow (.gen ⟨4, by simp⟩) 2,
        -- t^c t⁻²
        .inv (.gen ⟨2, by simp⟩) ⬝ .gen ⟨4, by simp⟩ ⬝ .gen ⟨2, by simp⟩ ⬝
          .pow (.inv (.gen ⟨4, by simp⟩)) 2,
        -- [t, b]
        Relator.comm (.inv (.gen ⟨4, by simp⟩)) (.inv (.gen ⟨1, by simp⟩)),
        -- (dt)³
        .pow (.gen ⟨3, by simp⟩ ⬝ .gen ⟨4, by simp⟩) 3 ] := by
  simp [hnPresentation, Relator.commInvInv]

/-- The relator count recorded for $`\mathrm{HN}` agrees with the transcribed data. -/
theorem hnPresentation_matchesMetadata : hnPresentation.matchesMetadata := by decide

/-- The lengths of the nineteen compiled relator words for $`\mathrm{HN}`, in source order.

The fifth source word contains the freely cancelling boundary $`a^{-2}a`; this theorem records the
compiled words before reduction, exactly as {name}`TauCeti.GroupPresentation.relators` stores them.
-/
theorem hnPresentation_map_length_relators : hnPresentation.relators.map List.length =
    [4, 6, 7, 12, 20, 20, 4, 4, 8, 18, 2, 4, 4, 15, 5, 5, 5, 4, 6] := by
  simp [GroupPresentation.relators_def, hnPresentation]

/-- The nineteen compiled $`\mathrm{HN}` relator words contain $`153` letters before free reduction.
-/
theorem hnPresentation_totalLength : hnPresentation.totalLength = 153 := by
  rw [GroupPresentation.totalLength_def, hnPresentation_map_length_relators]
  decide

/-- The compiled $`\mathrm{HN}` relator list is not freely, hence not cyclically, reduced: its fifth
word contains the cancelling boundary $`a^{-2}a`. -/
theorem hnPresentation_not_relatorsCyclicallyReduced :
    ¬ hnPresentation.relatorsCyclicallyReduced := by
  simp only [GroupPresentation.relatorsCyclicallyReduced_iff, GroupPresentation.relators_def,
    hnPresentation, List.map_cons, List.map_nil, Relator.toWord_mul, Relator.toWord_pow,
    Relator.toWord_inv, Relator.toWord_commInvInv, Relator.toWord_gen]
  decide

/-- Free reduction makes every compiled $`\mathrm{HN}` relator word cyclically reduced. -/
theorem isCyclicallyReduced_reduce_mem_hnPresentation_relators :
    ∀ w ∈ hnPresentation.relators,
      FreeGroup.IsCyclicallyReduced (FreeGroup.reduce w) := by
  simp only [GroupPresentation.relators_def, hnPresentation_transcribed, List.map_cons,
    List.map_nil, Relator.toWord_gen, Relator.toWord_inv, Relator.toWord_mul,
    Relator.toWord_pow, Relator.toWord_comm]
  decide

/-- The freely reduced lengths of the nineteen $`\mathrm{HN}` relators, in source order. Only the
fifth compiled word shortens, from $`20` letters to $`18`, so the reduced words carry $`151` of the
$`153` compiled letters. -/
theorem hnPresentation_map_length_reduce_relators :
    hnPresentation.relators.map (fun w => (FreeGroup.reduce w).length) =
      [4, 6, 7, 12, 18, 20, 4, 4, 8, 18, 2, 4, 4, 15, 5, 5, 5, 4, 6] := by
  simp only [GroupPresentation.relators_def, hnPresentation_transcribed, List.map_cons,
    List.map_nil, Relator.toWord_gen, Relator.toWord_inv, Relator.toWord_mul,
    Relator.toWord_pow, Relator.toWord_comm]
  decide

end TauCeti.Sporadic
