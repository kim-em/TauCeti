/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The validated indices on a type-$`D` diagram

Three classification-list families sit on a type-$`D` diagram: the untwisted family $`D_n(q)`, the
graph-twisted family $`{}^2D_n(q)`, and, at rank four, the triality-twisted family $`{}^3D_4(q)`.
This file cuts out the diagram-level subtype {forward}`TauCeti.TypeDDiagramLieIndex` shared by all
three, together with the untwisted and graph-twisted subtypes {forward}`TauCeti.TypeDLieIndex` and
{forward}`TauCeti.TypeTwistedDLieIndex` (the triality-twisted subtype lives in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TrialityD4.Index`).

This file is diagram-level indexing data only: it attaches no carrier, no endomorphism, and no
group, and nothing here asserts that a named group is finite or simple. The spin carrier and
candidate groups for $`D_n(q)` and $`{}^2D_n(q)` are attached in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Basic`, and the diagram permutations
in {module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.GraphTwisted`.

## Main definitions

* {forward}`TauCeti.LieTypeIndex.HasTypeDDiagram` and {forward}`TauCeti.TypeDDiagramLieIndex`: the
  diagram-level predicate and subtype covering $`D_n(q)`, $`{}^2D_n(q)`, and $`{}^3D_4(q)`.
* {forward}`TauCeti.LieTypeIndex.IsTypeD` and {forward}`TauCeti.TypeDLieIndex`: the untwisted family
  $`D_n(q)`.
* {forward}`TauCeti.LieTypeIndex.IsTypeTwistedD` and {forward}`TauCeti.TypeTwistedDLieIndex`: the
  graph-twisted family $`{}^2D_n(q)`.

## Main results

* {forward}`TauCeti.LieTypeIndex.hasTypeDDiagram_iff_dynkinType`,
  {forward}`TauCeti.LieTypeIndex.exists_eq_of_hasTypeDDiagram`,
  {forward}`TauCeti.LieTypeIndex.not_usesHalfFrobenius_of_hasTypeDDiagram`, and
  {forward}`TauCeti.LieTypeIndex.not_hasUnimodularDiagram_of_hasTypeDDiagram`: characterization and
  basic properties of the type-$`D` diagram predicate.
* {forward}`TauCeti.TypeDDiagramLieIndex.dynkinType_eq`,
  {forward}`TauCeti.TypeDDiagramLieIndex.dynkinType_cartanMatrix_apply`, and
  {forward}`TauCeti.TypeDDiagramLieIndex.four_le_rank`: the Dynkin type, Cartan matrix, and rank
  lower bound shared by all three families.

## References

* D. Gorenstein, R. Lyons and R. Solomon, _The Classification of the Finite Simple Groups_, Number
  1, §2.2, for the range and parameter conventions on $`D_n(q)`, $`{}^2D_n(q)`, and $`{}^3D_4(q)`.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the untwisted family $`D_n(q)`.

This is a constructor selector, not a mathematical property of a group. It is false on the two
twisted families $`{}^2D_n(q)` and $`{}^3D_4(q)`, which share the $`D_n` diagram but take different
Steinberg maps, and it asserts no finiteness or simplicity. -/
def IsTypeD : LieTypeIndex → Prop
  | .D _ _ => True
  | _ => False

/-- Characterization of the untwisted type-{name}`D` constructor. -/
@[simp] theorem isTypeD_iff (d : LieTypeIndex) : d.IsTypeD ↔
    match d with
    | .D _ _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeD := fun d => by
  cases d <;> rw [isTypeD_iff] <;> infer_instance

/-- Whether a Lie-type index names the graph-twisted family $`{}^2D_n(q)`.

This is a constructor selector, not a mathematical property of a group. Following the
Gorenstein--Lyons--Solomon convention recorded in
{module}`TauCeti.GroupTheory.SpecificGroups.CFSG.Index`, the parameter $`q` is the small field, the
matrix realization being over $`\mathbb{F}_{q^2}`. -/
def IsTypeTwistedD : LieTypeIndex → Prop
  | .twistedD _ _ => True
  | _ => False

/-- Characterization of the graph-twisted type-{name}`D` constructor. -/
@[simp] theorem isTypeTwistedD_iff (d : LieTypeIndex) : d.IsTypeTwistedD ↔
    match d with
    | .twistedD _ _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeTwistedD := fun d => by
  cases d <;> rw [isTypeTwistedD_iff] <;> infer_instance

/-- The Lie-type families whose underlying Dynkin diagram is of type $`D_n`: the untwisted family
$`D_n(q)`, the graph-twisted family $`{}^2D_n(q)`, and the triality-twisted family $`{}^3D_4(q)`.

Like {name}`TauCeti.LieTypeIndex.HasUnimodularDiagram` this constrains the diagram alone and says
nothing about the Steinberg map, which is what makes it the right hypothesis for data depending only
on the diagram. The three families differ in the diagram permutation their Steinberg map composes
with, of order one, two and three respectively. They do not all share a carrier: triality has no
linear realization on the spin module the other two are built on, so $`{}^3D_4(q)` is built on the
tripled carrier
{name (scope := "TauCeti.Algebra.Lie.D4.Tripled.GroupScheme")}`TauCeti.D4Tripled.groupScheme`. -/
def HasTypeDDiagram : LieTypeIndex → Prop
  | .D _ _ | .twistedD _ _ | .trialityD4 _ => True
  | _ => False

/-- Characterization of the families on a type-{name}`D` diagram. -/
@[simp] theorem hasTypeDDiagram_iff (d : LieTypeIndex) : d.HasTypeDDiagram ↔
    match d with
    | .D _ _ | .twistedD _ _ | .trialityD4 _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred HasTypeDDiagram := fun d => by
  cases d <;> rw [hasTypeDDiagram_iff] <;> infer_instance

/-- *An index has a type-{name}`D` diagram exactly when its underlying Dynkin type is some $`D_n`.*
-/
theorem hasTypeDDiagram_iff_dynkinType (d : LieTypeIndex) :
    d.HasTypeDDiagram ↔ ∃ n : ℕ, d.dynkinType = .D n := by
  cases d <;> simp

/-- *The three families on a type-{name}`D` diagram.* -/
theorem exists_eq_of_hasTypeDDiagram {d : LieTypeIndex} (hd : d.HasTypeDDiagram) :
    (∃ (n : ℕ) (q : PrimePower), d = .D n q ∨ d = .twistedD n q) ∨
      ∃ q : PrimePower, d = .trialityD4 q := by
  cases d <;> simp_all

/-- *No family on a type-{name}`D` diagram uses a half-Frobenius*, so each of the three carries a
diagram permutation and an ordinary Steinberg map. -/
theorem not_usesHalfFrobenius_of_hasTypeDDiagram {d : LieTypeIndex} (hd : d.HasTypeDDiagram) :
    ¬ d.UsesHalfFrobenius := by
  cases d <;> simp_all [usesHalfFrobenius_iff]

/-- *A type-{name}`D` diagram is not unimodular.* Consequently the adjoint Geck carrier, whose
weights span the whole character lattice exactly on the three types named by
{name (scope := "TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.WeightSpan")}`TauCeti.DynkinType.span_range_geckWeight_eq_top_iff`,
is not the simply connected form on these branches, and the type-{name}`D` families need a carrier
of their own. -/
theorem not_hasUnimodularDiagram_of_hasTypeDDiagram {d : LieTypeIndex}
    (hd : d.HasTypeDDiagram) : ¬ d.HasUnimodularDiagram := by
  cases d <;> simp_all

/-- The untwisted family $`D_n(q)` is built on a type-{name}`D` diagram. -/
theorem hasTypeDDiagram_of_isTypeD {d : LieTypeIndex} (h : d.IsTypeD) : d.HasTypeDDiagram := by
  cases d <;> simp_all

/-- The graph-twisted family $`{}^2D_n(q)` is built on a type-{name}`D` diagram. -/
theorem hasTypeDDiagram_of_isTypeTwistedD {d : LieTypeIndex} (h : d.IsTypeTwistedD) :
    d.HasTypeDDiagram := by
  cases d <;> simp_all

end LieTypeIndex

/-- A validated index on a type-$`D_n` diagram: the untwisted $`D_n(q)`, the graph-twisted
$`{}^2D_n(q)`, or the triality-twisted $`{}^3D_4(q)`.

The three families are collected because they share their diagram, and with it everything read off
the diagram, while the family enters through the diagram permutation. The untwisted and
graph-twisted families also share their carrier, the spin carrier
{name (scope := "TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Basic")}`TauCeti.TypeDSpinCarrier`;
the triality-twisted family is built on the tripled carrier
{name (scope := "TauCeti.Algebra.Lie.D4.Tripled.GroupScheme")}`TauCeti.D4Tripled.groupScheme`
instead. Its rank is at least four, by {forward}`TauCeti.TypeDDiagramLieIndex.four_le_rank`. -/
abbrev TypeDDiagramLieIndex : Type _ := {d : ValidLieTypeIndex // d.val.HasTypeDDiagram}

/-- A validated index in the untwisted type-$`D` family $`D_n(q)`.

The outer subtype is important: $`D_2(q)` and $`D_3(q)` are not names on the classification list,
their diagrams being $`A_1 \times A_1` and $`A_3`, so they are not indices of this subtype. -/
abbrev TypeDLieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeD}

/-- A validated index in the graph-twisted type-$`D` family $`{}^2D_n(q)`, whose Steinberg map
twists by the exchange of the two fork nodes. Its rank is at least four, for the same reason as for
the untwisted family. -/
abbrev TypeTwistedDLieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeTwistedD}

namespace TypeDDiagramLieIndex

variable (d : TypeDDiagramLieIndex)

/-- *The underlying Dynkin type of an index on a type-$`D` diagram is $`D_n` at the index's own
rank.*

It is deliberately not a {tactic}`simp` lemma: the right-hand side mentions the rank, which is
itself read off the Dynkin type, so the rewrite would reintroduce its own left-hand side. -/
theorem dynkinType_eq : d.val.dynkinType = .D d.val.rank := by
  obtain ⟨n, hn⟩ := (LieTypeIndex.hasTypeDDiagram_iff_dynkinType d.val.val).mp d.property
  have hrank : d.val.rank = n := by
    simp only [ValidLieTypeIndex.rank, ValidLieTypeIndex.dynkinType, hn, DynkinType.rank_D]
  rw [hrank]
  exact hn

/-- *The Cartan matrix of the diagram a validated index on a type-$`D` diagram names*, entry by
entry: it is the type-$`D` Cartan matrix at the index's rank. Like
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.TypeC.Index")}`TauCeti.TypeCLieIndex.dynkinType_cartanMatrix_apply`
it is stated on entries rather than on matrices, because the rank occurs in the index types of the
two nodes, so the Dynkin-type equation {name}`TauCeti.TypeDDiagramLieIndex.dynkinType_eq` cannot be
rewritten with directly. -/
theorem dynkinType_cartanMatrix_apply (i j : Fin d.val.rank) :
    d.val.dynkinType.cartanMatrix i j = CartanMatrix.D d.val.rank i j := by
  obtain ⟨⟨e, hvalid⟩, he⟩ := d
  -- After reverting the two hypotheses and the two nodes, each of whose types mentions the index,
  -- the constructor split reduces the rank on both sides to the constructor's own rank parameter.
  revert i j hvalid he
  cases e
  case D n q => exact fun _ _ i j => congrFun₂ (DynkinType.cartanMatrix_D n) i j
  case twistedD n q => exact fun _ _ i j => congrFun₂ (DynkinType.cartanMatrix_D n) i j
  case trialityD4 q => exact fun _ _ i j => congrFun₂ (DynkinType.cartanMatrix_D 4) i j
  all_goals exact fun _ he => ((LieTypeIndex.hasTypeDDiagram_iff _).mp he).elim

/-- *The rank of a validated index on a type-$`D` diagram is at least four.* This is the range on
which $`D_n` is a valid Dynkin type, $`D_2` being $`A_1 \times A_1` and $`D_3` being $`A_3`
relabelled, and it is the hypothesis the type-$`D` spin carrier
{name (scope := "TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Basic")}`TauCeti.TypeDSpinCarrier.groupScheme`
takes. -/
theorem four_le_rank : 4 ≤ d.val.rank :=
  DynkinType.valid_D.mp (d.dynkinType_eq ▸ d.val.dynkinType_valid)

end TypeDDiagramLieIndex

namespace TypeDLieIndex

/-- Introduce a valid untwisted type-$`D` index. -/
abbrev of (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.D rank q).Valid) :
    TypeDLieIndex :=
  ⟨⟨.D rank q, hvalid⟩, (LieTypeIndex.isTypeD_iff _).mpr trivial⟩

/-- Every untwisted type-$`D` index is an introduction form
{lean}`fun rank q hvalid => of rank q hvalid`. This is the eliminator matching {name}`of`, so a
consumer never repeats the case split over the other constructors. -/
theorem exists_eq_of (d : TypeDLieIndex) :
    ∃ (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.D rank q).Valid),
      d = of rank q hvalid := by
  obtain ⟨⟨d, hvalid⟩, hd⟩ := d
  revert hvalid hd
  cases d
  case D rank q => exact fun hvalid _ => ⟨rank, q, hvalid, rfl⟩
  all_goals exact fun _ hd => ((LieTypeIndex.isTypeD_iff _).mp hd).elim

/-- The untwisted family $`D_n(q)`, regarded as a family on a type-$`D` diagram. -/
abbrev toTypeDDiagramLieIndex (d : TypeDLieIndex) : TypeDDiagramLieIndex :=
  ⟨d.val, LieTypeIndex.hasTypeDDiagram_of_isTypeD d.property⟩

end TypeDLieIndex

namespace TypeTwistedDLieIndex

/-- Introduce a valid graph-twisted type-$`D` index. -/
abbrev of (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.twistedD rank q).Valid) :
    TypeTwistedDLieIndex :=
  ⟨⟨.twistedD rank q, hvalid⟩, (LieTypeIndex.isTypeTwistedD_iff _).mpr trivial⟩

/-- Every graph-twisted type-$`D` index is an introduction form
{lean}`fun rank q hvalid => of rank q hvalid`. -/
theorem exists_eq_of (d : TypeTwistedDLieIndex) :
    ∃ (rank : ℕ) (q : PrimePower) (hvalid : (LieTypeIndex.twistedD rank q).Valid),
      d = of rank q hvalid := by
  obtain ⟨⟨d, hvalid⟩, hd⟩ := d
  revert hvalid hd
  cases d
  case twistedD rank q => exact fun hvalid _ => ⟨rank, q, hvalid, rfl⟩
  all_goals exact fun _ hd => ((LieTypeIndex.isTypeTwistedD_iff _).mp hd).elim

/-- The graph-twisted family $`{}^2D_n(q)`, regarded as a family on a type-$`D` diagram. -/
abbrev toTypeDDiagramLieIndex (d : TypeTwistedDLieIndex) : TypeDDiagramLieIndex :=
  ⟨d.val, LieTypeIndex.hasTypeDDiagram_of_isTypeTwistedD d.property⟩

end TypeTwistedDLieIndex

end TauCeti
