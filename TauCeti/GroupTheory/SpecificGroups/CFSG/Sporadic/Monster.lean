/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.Coxeter
import scripts.DocRoles

set_option doc.verso true

/-!
# A transcribed presentation of the Monster group

This file records the $`Y_{443}` presentation of the Monster as a {name}`TauCeti.GroupPresentation`,
together with the exact diagram, source conventions, expected counts, and decidable transcription
checks.

The twelve involutory generators are the central node $`a` and the nodes on three arms of lengths
four, four, and three:

```
e₁ -- d₁ -- c₁ -- b₁ -- a -- b₂ -- c₂ -- d₂ -- e₂
                        |
                        b₃ -- c₃ -- d₃
```

The Coxeter relations contribute $`12` square relations, $`11` order-three edge relations, and $`55`
order-two nonedge relations. The spider relation

```
(a b₁ c₁ a b₂ c₂ a b₃ c₃)¹⁰ = 1
```

gives the $`79`-relator presentation of $`M \times 2` displayed by Bray. Ivanov defines

```
f₃₁₂ = (a b₃ c₃ d₃ b₁ c₁ b₂)⁹,
```

proves that it is central, and in Section 3.9 identifies the quotient
$`Y_{443} / \langle f_{312}\rangle` with the Monster. Appending $`f_{312} = 1` therefore gives the
required $`80`-relator presentation of $`M`.

The source records length $`400` for the $`M \times 2` presentation. The Coxeter words and spider
word below reproduce that figure; the final central relator has length $`63`, giving total length
$`463`.

## Where each piece of the data comes from

Ivanov defines $`Y_{pqr}` on p. 413, states the centrality of $`f_{312}` in Lemma 3.2 on p. 419, and
identifies the quotient in Section 3.9 on pp. 430--431.

Ivanov's definition on p. 413 takes the Coxeter group on the central node $`a` together with the
first $`p`, $`q`, and $`r` of $`b_1 c_1 d_1 e_1 f_1`, $`b_2 c_2 d_2 e_2 f_2`, and
$`b_3 c_3 d_3 e_3 f_3`, with the Coxeter relations of the induced subdiagram of $`Y_{555}`, and
quotients it by the spider relation $`(a b_1 c_1 a b_2 c_2 a b_3 c_3)^{10} = 1` displayed in the
introduction on p. 412. At $`(p,q,r) = (4,4,3)` those generators are $`a`, $`b_1 c_1 d_1 e_1`,
$`b_2 c_2 d_2 e_2`, and $`b_3 c_3 d_3`, which is the twelve-node alphabet documented for
{forward (full := TauCeti.Sporadic.Monster.presentation)}`presentation`, and the induced subdiagram
is the arm structure {forward (full := TauCeti.Sporadic.Monster.edges)}`edges` records: eleven
edges, four along each of the first two arms and three along the third, so the simply laced
{forward (full := TauCeti.Sporadic.Monster.coxeterMatrix)}`coxeterMatrix` built from them is the
source's Coxeter data. {forward (full := TauCeti.Sporadic.Monster.spiderRelator)}`spiderRelator` is
the displayed spider word letter for letter.

The $`M \times 2` figures Bray records, twelve generators, seventy-nine relators, and length $`400`,
are the ones the Coxeter data yields: twelve involutions of length two, eleven order-three edge
relations of length six, and fifty-five commuting non-edge relations of length four give
$`24 + 66 + 220 = 310`, and the spider word of length ninety brings the total to $`400`. Those
counts are
{forward (full := TauCeti.Sporadic.Monster.length_coxeterRelators)}`length_coxeterRelators` and
{forward (full := TauCeti.Sporadic.Monster.coxeterAndSpider_totalLength)}`coxeterAndSpider_totalLength`
below.

For the final relator, Ivanov's p. 419 defines, for $`\{i,j,k\} = \{1,2,3\}`,
$`f_{ijk} = (a b_i c_i d_i b_j c_j b_k)^9`, the generator of the centre of the
$`\operatorname{Sp}_6(2) \times 2` Coxeter group on the spherical $`E_7` subdiagram
$`a, b_i, c_i, d_i, b_j, c_j, b_k`. Instantiating $`(i,j,k) = (3,1,2)` gives
$`(a b_3 c_3 d_3 b_1 c_1 b_2)^9`, which is
{forward (full := TauCeti.Sporadic.Monster.centralInvolutionRelator)}`centralInvolutionRelator`
letter for letter, and its seven-letter word repeated nine times is the length $`63` checked below.
Section 3.9 concludes on p. 431 that $`Y_{443} / \langle f_{312}\rangle \cong M`, and hence that
$`Y_{443} \cong 2 \times M`, so appending this one relator to Bray's seventy-nine is exactly the
passage from $`M \times 2` to $`M`.

This file asserts no order, finiteness, or simplicity result for the presented group.

## Main definitions

* {forward}`TauCeti.Sporadic.Monster.coxeterMatrix`: the explicitly numbered $`Y_{443}` Coxeter
  matrix.
* {forward}`TauCeti.Sporadic.Monster.spiderRelator`: the $`Y_{443}` spider relation.
* {forward}`TauCeti.Sporadic.Monster.centralInvolutionRelator`: Ivanov's element $`f_{312}`.
* {forward}`TauCeti.Sporadic.Monster.adjoinedRelators`: the two relators the sources adjoin to the
  $`Y_{443}` Coxeter relations.
* {forward}`TauCeti.Sporadic.Monster.presentation`: the resulting finite presentation of $`M`.

## Main results

* {forward}`TauCeti.Sporadic.Monster.length_relatorList`,
  {forward}`TauCeti.Sporadic.Monster.presentation_matchesMetadata`,
  {forward}`TauCeti.Sporadic.Monster.presentation_totalLength` and
  {forward}`TauCeti.Sporadic.Monster.presentation_relatorsCyclicallyReduced`: the transcription
  checks.
* {forward}`TauCeti.Sporadic.Monster.mulEquivPresentedGroupCoxeterAppend`: the row presents the
  Coxeter group of the $`Y_{443}` diagram cut down by the spider and central relations.

## References

* J. N. Bray, _Sporadic (Fischer--Griess) Monster group M = F₁_, especially the $`Y_{443}`
  presentation of $`M \times 2`,
  {url}`https://webspace.maths.qmul.ac.uk/j.n.bray/web/Pres/Mnst.html`.
* A. A. Ivanov, _Y-groups via Transitive Extension_, Journal of Algebra *218* (1999), 412--435,
  especially the definition of $`Y_{pqr}` on p. 413, Lemma 3.2 on p. 419, and Section 3.9 on
  pp. 430--431, {url}`https://doi.org/10.1006/jabr.1999.7882`.
-/

public section

namespace TauCeti.Sporadic.Monster

/-! ### The numbered $`Y_{443}` diagram -/

/-- The eleven edges of the $`Y_{443}` diagram. The numbering is
$`a = 0`, $`b_1,c_1,d_1,e_1 = 1,2,3,4`, $`b_2,c_2,d_2,e_2 = 5,6,7,8`, and
$`b_3,c_3,d_3 = 9,10,11`. Each pair is oriented away from the central node. -/
def edges : List (Fin 12 × Fin 12) :=
  [(0, 1), (1, 2), (2, 3), (3, 4),
    (0, 5), (5, 6), (6, 7), (7, 8),
    (0, 9), (9, 10), (10, 11)]

/-- The explicit edge list of the numbered $`Y_{443}` diagram. This is the unfolding lemma for the
sealed body. -/
theorem edges_def : edges =
    [(0, 1), (1, 2), (2, 3), (3, 4),
      (0, 5), (5, 6), (6, 7), (7, 8),
      (0, 9), (9, 10), (10, 11)] := by
  rw [edges]

/-- The Coxeter matrix of $`Y_{443}`, the simply laced matrix of its edge list: diagonal entries are
one, an edge has label three, and every other pair has label two. -/
def coxeterMatrix : CoxeterMatrix (Fin 12) := coxeterMatrixOfEdges edges

/-- Evaluation of the $`Y_{443}` Coxeter matrix directly from its edge list. -/
@[simp]
theorem coxeterMatrix_apply (i j : Fin 12) :
    coxeterMatrix i j =
      if i = j then 1 else if (i, j) ∈ edges ∨ (j, i) ∈ edges then 3 else 2 := by
  rw [coxeterMatrix, coxeterMatrixOfEdges_apply]

/-! ### The two non-Coxeter relators -/

@[inherit_doc Relator.mul]
local infixl:70 " ⬝ " => Relator.mul

private abbrev a : Relator (Fin 12) := .gen 0
private abbrev b1 : Relator (Fin 12) := .gen 1
private abbrev c1 : Relator (Fin 12) := .gen 2
private abbrev b2 : Relator (Fin 12) := .gen 5
private abbrev c2 : Relator (Fin 12) := .gen 6
private abbrev b3 : Relator (Fin 12) := .gen 9
private abbrev c3 : Relator (Fin 12) := .gen 10
private abbrev d3 : Relator (Fin 12) := .gen 11

/-- The spider relator $`(a b_1 c_1 a b_2 c_2 a b_3 c_3)^{10}` of the $`Y_{443}` presentation. -/
def spiderRelator : Relator (Fin 12) :=
  .pow (a ⬝ b1 ⬝ c1 ⬝ a ⬝ b2 ⬝ c2 ⬝ a ⬝ b3 ⬝ c3) 10

/-- The spider relator spelled out in the numbered alphabet. This is the unfolding lemma for the
sealed body. -/
theorem spiderRelator_def : spiderRelator =
    .pow (.gen 0 ⬝ .gen 1 ⬝ .gen 2 ⬝ .gen 0 ⬝ .gen 5 ⬝ .gen 6 ⬝ .gen 0 ⬝
      .gen 9 ⬝ .gen 10) 10 := by
  rw [spiderRelator]

/-- Ivanov's central element $`f_{312} = (a b_3 c_3 d_3 b_1 c_1 b_2)^9`, imposed as a relator to
pass from $`Y_{443} \cong M \times 2` to the Monster group $`M`. -/
def centralInvolutionRelator : Relator (Fin 12) :=
  .pow (a ⬝ b3 ⬝ c3 ⬝ d3 ⬝ b1 ⬝ c1 ⬝ b2) 9

/-- Ivanov's element $`f_{312}` spelled out in the numbered alphabet. This is the unfolding lemma
for the sealed body. -/
theorem centralInvolutionRelator_def : centralInvolutionRelator =
    .pow (.gen 0 ⬝ .gen 9 ⬝ .gen 10 ⬝ .gen 11 ⬝ .gen 1 ⬝ .gen 2 ⬝ .gen 5) 9 := by
  rw [centralInvolutionRelator]

/-- The two relators the sources adjoin to the $`Y_{443}` Coxeter relations: Bray's spider relator,
which cuts the Coxeter group down to $`M \times 2`, and Ivanov's central relator, which cuts that
down to $`M`. -/
def adjoinedRelators : List (Relator (Fin 12)) := [spiderRelator, centralInvolutionRelator]

/-- The adjoined-relator list, in source order. The body is sealed, so this equation is what lets
a consumer see that the two words adjoined to the Coxeter relations are exactly Bray's spider
relator and Ivanov's central relator. -/
@[simp]
theorem adjoinedRelators_def : adjoinedRelators = [spiderRelator, centralInvolutionRelator] := by
  rw [adjoinedRelators]

/-- The eighty relators of the Monster presentation: the $`Y_{443}` Coxeter relations, followed by
the spider and central-involution relators. -/
def relatorList : List (Relator (Fin 12)) :=
  coxeterRelators coxeterMatrix ++ adjoinedRelators

/-- The relator list decomposes into the $`Y_{443}` Coxeter relations and the two adjoined relators.
This is the unfolding lemma for the sealed body. -/
theorem relatorList_def : relatorList = coxeterRelators coxeterMatrix ++ adjoinedRelators := by
  rw [relatorList]

/-! ### The presentation row and its audit interface -/

/-- The $`Y_{443}` finite presentation of the Fischer--Griess Monster group $`M` on twelve
involutions.

Ivanov proves that $`Y_{443}` is $`M \times 2` and that quotienting by the central element
$`f_{312}` gives $`M`. No structural property of the resulting {name}`PresentedGroup` is asserted
here; this definition records only the cited generators and complete relator data.

Generator order (starting at index zero): {name}`a`, {name}`b1`, {name}`c1`, $`d_1`, $`e_1`,
{name}`b2`, {name}`c2`, $`d_2`, $`e_2`, {name}`b3`, {name}`c3`, {name}`d3`.

Source: J. N. Bray, Sporadic (Fischer-Griess) Monster group M = F1; A. A. Ivanov, Y-groups via
Transitive Extension, Journal of Algebra 218 (1999), 412-435.

Source locator: Bray's Y443 presentation at
https://webspace.maths.qmul.ac.uk/j.n.bray/web/Pres/Mnst.html; Ivanov, definition on p. 413, Lemma
3.2 on p. 419, and Section 3.9 on pp. 430-431; doi:10.1006/jabr.1999.7882

Generator convention: Indices 0 through 11 are a,b1,c1,d1,e1,b2,c2,d2,e2,b3,c3,d3. Every node is an
involution, adjacent nodes have product of order dividing three, and nonadjacent nodes commute.
Products are read left to right. Ivanov writes $`f_{ijk}` =
$`(a\cdot b_i\cdot c_i\cdot d_i\cdot b_j\cdot c_j\cdot b_k)^9`.

Transcription notes: The Coxeter matrix expands the displayed Y443 diagram to 78 relators. Append
Bray's spider relator to present M x 2, then Ivanov's $`f_{312}` to quotient its central factor and
present M. The first 79 relators have the source's length 400; $`f_{312}` has length 63. -/
def presentation : GroupPresentation where
  generatorCount := 12
  expectedRelatorCount := 80
  transcribed := relatorList

/-- The number of generators in the Monster presentation. -/
@[simp]
theorem presentation_generatorCount : presentation.generatorCount = 12 := by
  rw [presentation]

/-- The expected relator count recorded for the Monster presentation. -/
@[simp]
theorem presentation_expectedRelatorCount : presentation.expectedRelatorCount = 80 := by
  rw [presentation]

-- Not `@[simp]`: the right side is a `cast` from `List (Relator (Fin 12))`, which `simp` cannot
-- see through, so rewriting with it would leave `simp` stuck; rewrite with it instead.
/-- The relator expressions carried by the Monster presentation are exactly the transcribed
relator list, whose decomposition is {name}`relatorList_def`. -/
theorem presentation_transcribed : presentation.transcribed = cast (by simp) relatorList := by
  rfl

/-- The compiled relators carried by the Monster presentation, with generator bounds forgotten. -/
theorem presentation_relatorLetters : presentation.relatorLetters =
    relatorList.map fun r => r.toWord.map fun letter => (letter.1.val, letter.2) := by
  rw [GroupPresentation.relatorLetters_def, GroupPresentation.relators_def, presentation]
  simp only [List.map_map, Function.comp_def]

/-! ### Decidable transcription checks -/

/-- The $`Y_{443}` Coxeter diagram contributes seventy-eight relators. -/
protected theorem length_coxeterRelators : (coxeterRelators coxeterMatrix).length = 78 := by
  simp
  norm_num [Nat.choose]

/-- The full Monster presentation has eighty relators. -/
theorem length_relatorList : relatorList.length = 80 := by
  rw [relatorList_def, List.length_append, Monster.length_coxeterRelators]
  simp [adjoinedRelators_def]

/-- The Monster presentation carries eighty relator expressions. -/
@[simp]
theorem presentation_transcribed_length : presentation.transcribed.length = 80 := by
  rw [presentation_transcribed]
  exact length_relatorList

/-- The relator count recorded for the Monster agrees with the transcribed data. -/
theorem presentation_matchesMetadata : presentation.matchesMetadata := by
  rw [GroupPresentation.matchesMetadata_iff]
  rw [presentation_transcribed_length, presentation_expectedRelatorCount]

/-- The spider relator has ninety letters. -/
@[simp]
theorem length_spiderRelator : spiderRelator.length = 90 := by
  simp [spiderRelator]

/-- The seventy-nine relators presenting $`M \times 2` have the source's total length $`400`. -/
theorem coxeterAndSpider_totalLength :
    ((coxeterRelators coxeterMatrix ++ [spiderRelator]).map Relator.length).sum = 400 := by
  rw [coxeterRelators_def, coxeterRelatorsOfList_def]
  rw [List.map_append, List.sum_append, List.map_map]
  simp_rw [Function.comp_def, ← Relator.length_toWord, length_toWord_coxeterRelator]
  simp only [coxeterMatrix_apply]
  rw [edges_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    length_spiderRelator]
  decide

/-- The central-involution relator $`f_{312}` has sixty-three letters. -/
@[simp]
theorem length_centralInvolutionRelator : centralInvolutionRelator.length = 63 := by
  simp [centralInvolutionRelator]

/-- The compiled relators of the Monster presentation contain $`463` signed letters in total. -/
theorem presentation_totalLength : presentation.totalLength = 463 := by
  have h : (relatorList.map Relator.length).sum = 463 := by
    rw [relatorList_def, adjoinedRelators_def, ← List.singleton_append, ← List.append_assoc,
      List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [coxeterAndSpider_totalLength, length_centralInvolutionRelator]
  rw [← GroupPresentation.sum_map_length_relatorLetters, presentation_relatorLetters,
    List.map_map]
  simpa only [Function.comp_def, List.length_map, Relator.length_toWord] using h

/-- Every expression in the Monster relator list compiles to a cyclically reduced word. -/
theorem isCyclicallyReduced_toWord_of_mem_relatorList (r : Relator (Fin 12))
    (hr : r ∈ relatorList) : FreeGroup.IsCyclicallyReduced r.toWord := by
  rw [relatorList_def, List.mem_append] at hr
  rcases hr with hr | hr
  · rw [mem_coxeterRelators_iff] at hr
    obtain ⟨i, j, rfl⟩ := hr
    exact isCyclicallyReduced_toWord_coxeterRelator coxeterMatrix _ _
  · simp only [adjoinedRelators_def, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [spiderRelator_def, centralInvolutionRelator_def] <;>
      exact Relator.isCyclicallyReduced_toWord_pow
        (by simp [FreeGroup.IsCyclicallyReduced, FreeGroup.IsReduced]) _

/-- Every compiled Monster relator is cyclically reduced, so the letter counts above agree with
the usual presentation-length convention. -/
theorem presentation_relatorsCyclicallyReduced :
    presentation.relatorsCyclicallyReduced := by
  simpa [GroupPresentation.relatorsCyclicallyReduced_iff, GroupPresentation.relators_def,
    presentation] using isCyclicallyReduced_toWord_of_mem_relatorList

/-! ### The row against the Coxeter group of its diagram -/

/-- *The row presents the Coxeter group of the $`Y_{443}` diagram cut down by the spider and central
relations*, which is the shape in which Bray and Ivanov state the presentation.

This is an identification of the presented group with a quotient built from Mathlib's
{name}`CoxeterMatrix.relationsSet`; it asserts nothing about the order or the structure of either
side. -/
protected def mulEquivPresentedGroupCoxeterAppend :
    presentation.Group ≃*
      PresentedGroup (coxeterMatrix.relationsSet ∪ Relator.relatorSet adjoinedRelators) := by
  -- The generic equivalence indexes its Coxeter matrix and extra relators by
  -- `Fin presentation.generatorCount`. That is `Fin 12` by definition but not syntactically,
  -- because the row is sealed, so the row is unfolded here to make the two index types meet; its
  -- relators are then `relatorList` itself.
  unfold presentation
  apply GroupPresentation.mulEquivPresentedGroupCoxeterAppend
  exact congrArg Subgroup.normalClosure (congrArg Relator.relatorSet relatorList_def)

/-- The Coxeter equivalence sends each canonical generator to the corresponding canonical
generator. -/
@[simp]
protected theorem mulEquivPresentedGroupCoxeterAppend_apply_of (i : Fin 12) :
    Monster.mulEquivPresentedGroupCoxeterAppend
        (PresentedGroup.of
          (Fin.cast (by simp [presentation]) i)) =
      PresentedGroup.of i := by
  -- Same reduction as in the equivalence itself: `Fin.cast` moves the index from `Fin 12` to
  -- `Fin presentation.generatorCount`, and unfolding the sealed row identifies the two.
  unfold Monster.mulEquivPresentedGroupCoxeterAppend presentation
  apply GroupPresentation.mulEquivPresentedGroupCoxeterAppend_apply_of

end TauCeti.Sporadic.Monster
