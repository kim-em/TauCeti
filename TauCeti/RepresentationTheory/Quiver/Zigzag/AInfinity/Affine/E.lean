/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.Affine.E
public import TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.MatrixRepresentation
public import TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.NonFormal
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher Hochschild classes and non-formality for affine $`E_6`, $`E_7` and $`E_8` subgraphs

Let $`Z` be the zigzag algebra of a finite simple graph $`G` with no isolated vertex, graded by path
length and regarded as an $`A_\infty` algebra whose only operation is the product
({name}`TauCeti.zigzagStrictAInfinityAlgebra`). This file shows that if $`G` contains a copy of the
affine diagram $`E_6`, $`E_7` or $`E_8`, not necessarily induced, then:

1. Over every nontrivial commutative ring, the Hochschild cohomology
   $`\operatorname{HH}^{6, -4}(Z, Z)`, $`\operatorname{HH}^{8, -6}(Z, Z)` or
   $`\operatorname{HH}^{12, -10}(Z, Z)` respectively is nonzero.
2. Both over every nontrivial $`\mathbb{Q}`-algebra and over every commutative ring in which
   $`(2 : k)` is not a unit (in particular in characteristic $`2` and over $`\mathbb{Z}`), the
   single-walk loop deformation of arity $`6`, $`8` or $`12` along the copy is not formal, and hence
   the strict and public zigzag algebras are not intrinsically formal.

The affine diagrams $`E_6`, $`E_7` and $`E_8` are stars with one branch node, so the quartic classes
and deformations of {module}`TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.HochschildClass`
and {module}`TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.NonFormal`, which need a node with
four neighbours or two branch nodes, do not reach them. Their classes and non-formal minimal
deformations live in higher even arities $`6`, $`8` and $`12` instead.

## The walks and deformations

The detecting deformation is the loop deformation of a single closed walk at the trivalent node
$`0`, made of backtracks: through the nodes $`1`, $`1`, $`3` for $`E_6`
({forward}`TauCeti.affineE6Walk`), through $`2`, $`2`, $`2`, $`5` for $`E_7`
({forward}`TauCeti.affineE7Walk`), and through $`1`, $`2`, $`4`, $`4`, $`4`, $`2` for $`E_8`
({forward}`TauCeti.affineE8Walk`), in product order, with the labelling of
{name}`TauCeti.AffineDynkinType.graph`. The integer matrix representations of the signless
preprojective algebras of the three diagrams constructed in
{module}`TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.Affine.E` send these products of
backtracks to matrices of trace one; this is how the nonzero cyclic classes
{name}`TauCeti.exists_mem_signlessPreprojectiveGrade_six_notMem_commutatorSubmodule` and its eight
and twelve companions are detected. Since the diagrams are trees, hence bipartite, the trace
twisted by the bipartition is anticyclic on the arrows and evaluates to $`\pm1` on the single walk:
over a nontrivial $`\mathbb{Q}`-algebra this obstructs formality via invariance of the first
obstruction ({name}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one`), while when
$`(2 : k)` is not a unit it obstructs formality because formal even-arity obstructions pair into
$`2k` ({name}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one_of_not_isUnit_two`).
The arities $`6`, $`8` and $`12` are the degrees of the lowest-degree invariants of the binary
tetrahedral, octahedral and icosahedral groups.

## Main definitions

* {forward}`TauCeti.affineE6Walk`, {forward}`TauCeti.affineE7Walk`, {forward}`TauCeti.affineE8Walk`:
  the closed walks of lengths $`6`, $`8` and $`12` at the branch node $`0` of the affine $`E_6`,
  $`E_7` and $`E_8` diagrams.

## Main results

* {forward}`TauCeti.not_hochschildVanishesAt_six_zigzagStrictAInfinityAlgebra`,
  {forward}`TauCeti.not_hochschildVanishesAt_eight_zigzagStrictAInfinityAlgebra`,
  {forward}`TauCeti.not_hochschildVanishesAt_twelve_zigzagStrictAInfinityAlgebra`: if $`G` contains
  a copy of $`E_6`, $`E_7` or $`E_8`, then $`\operatorname{HH}^{6, -4}(Z, Z)`,
  $`\operatorname{HH}^{8, -6}(Z, Z)` or $`\operatorname{HH}^{12, -10}(Z, Z)` is nonzero over every
  nontrivial commutative ring.
* {forward}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_affineE6Walk`,
  {forward}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_affineE7Walk`,
  {forward}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_affineE8Walk` (and their
  companions
  {forward}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_affineE6Walk_of_not_isUnit_two`,
  {forward}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_affineE7Walk_of_not_isUnit_two` and
  {forward}`TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_affineE8Walk_of_not_isUnit_two`):
  the single-walk loop deformations in arities $`6`, $`8` and
  $`12` along a copy of $`E_6`, $`E_7` or $`E_8` are not formal, over any nontrivial
  $`\mathbb{Q}`-algebra or when $`(2 : k)` is not a unit.
* {forward}`TauCeti.exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E6`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_affineE6`,
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E6` and
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_affineE6` (with companions
  {forward}`TauCeti.exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6_of_not_isUnit_two`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E6_of_not_isUnit_two`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_affineE6_of_not_isUnit_two`,
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E6_of_not_isUnit_two` and
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_affineE6_of_not_isUnit_two`):
  non-formal arity-six loop deformations and non-intrinsic formality for affine $`E_6`.
* {forward}`TauCeti.exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E7`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_affineE7`,
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E7` and
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_affineE7` (with companions
  {forward}`TauCeti.exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7_of_not_isUnit_two`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E7_of_not_isUnit_two`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_affineE7_of_not_isUnit_two`,
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E7_of_not_isUnit_two` and
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_affineE7_of_not_isUnit_two`):
  the same for affine $`E_7` in arity eight.
* {forward}`TauCeti.exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E8`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_affineE8`,
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E8` and
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_affineE8` (with companions
  {forward}`TauCeti.exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8_of_not_isUnit_two`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E8_of_not_isUnit_two`,
  {forward}`TauCeti.not_isIntrinsicallyFormal_affineE8_of_not_isUnit_two`,
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E8_of_not_isUnit_two` and
  {forward}`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_affineE8_of_not_isUnit_two`):
  the same for affine $`E_8` in arity twelve.

## References

* Junyang Liu and Zhengfang Wang, *A-infinity deformations of zigzag algebras via Ginzburg dg
  algebras*,
  https://arxiv.org/abs/2301.06757, Sections 3 and 4, for the Hochschild cohomology of zigzag
  algebras of trees and its comparison with the cyclic quotient of the preprojective algebra.
* T. Kadeishvili, *The structure of the $`A(\infty)`-algebra, and the Hochschild and Harrison
  cohomologies*, Trudy Tbiliss. Mat. Inst. 91 (1988), 19--27, for the obstruction groups.
-/

public section

namespace TauCeti

universe u w

variable {k : Type w} [CommRing k] {V : Type u} {G : SimpleGraph V} [Finite V]
  {hns : ∀ i : V, ∃ j, G.Adj i j}

local notation "𝒵" => zigzagStrictAInfinityAlgebra k hns

/-! ### Affine $`E_6` -/

/-- *The closed walk of length six on the affine $`E_6` diagram*: the backtracks through the nodes
$`1`, $`1` and $`3` at the trivalent node $`0`, in product order. -/
def affineE6Walk : Fin 6 → AffineDynkinType.E6.graph.Dart :=
  ![⟨(1, 0), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
    ⟨(0, 1), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
    ⟨(1, 0), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
    ⟨(0, 1), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
    ⟨(3, 0), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
    ⟨(0, 3), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩]

/-- The defining dart list of {name}`affineE6Walk`. -/
theorem affineE6Walk_def :
    affineE6Walk =
      ![⟨(1, 0), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
        ⟨(0, 1), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
        ⟨(1, 0), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
        ⟨(0, 1), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
        ⟨(3, 0), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩,
        ⟨(0, 3), (AffineDynkinType.graph_E6_adj _ _).2 (by decide)⟩] := by
  rw [affineE6Walk]

/-- Consecutive darts of {name}`affineE6Walk` are cyclically composable in product order. -/
theorem affineE6Walk_fst_eq_snd (i : Fin 6) :
    (affineE6Walk i).fst = (affineE6Walk (i + 1)).snd := by
  revert i; decide

/-- The matrix product of {name}`affineE6Matrix` along {name}`affineE6Walk` has trace $`1`. -/
theorem trace_affineE6Matrix_affineE6Walk :
    Matrix.trace (List.ofFn fun t ↦
      affineE6Matrix (affineE6Walk t).fst (affineE6Walk t).snd).prod = 1 := by
  simpa [List.ofFn_succ, affineE6Walk, mul_assoc] using trace_affineE6Matrix_backtracks

/-- *Graphs containing an affine $`E_6` have nonzero Hochschild classes in arity six.* If {lean}`G`
contains a copy of the affine diagram $`E_6`, not necessarily induced, then over every nontrivial
commutative ring the Hochschild cohomology $`\operatorname{HH}^{6, -4}(Z, Z)` of the zigzag algebra
$`Z` of {lean}`G` is nonzero: the loop operation of the image of {name}`affineE6Walk` is a
Hochschild cocycle which is not a coboundary. -/
theorem not_hochschildVanishesAt_six_zigzagStrictAInfinityAlgebra [Nontrivial k]
    (hG : AffineDynkinType.E6.graph.IsContained G) :
    ¬(𝒵).HochschildVanishesAt ⟨6, by norm_num⟩ := by
  obtain ⟨f⟩ := hG
  exact not_hochschildVanishesAt_zigzagStrictAInfinityAlgebra_of_not_exists_eq_obstruction (n := 4)
    _ _
    (not_exists_hochschildDifferential_eq_obstruction_zigzagLoopAInfinityAlgebra_of_trace_eq_one f
      AffineDynkinType.isBipartite_graph_E6 affineE6Matrix
      (fun _ _ ↦ affineE6Matrix_eq_zero_of_not_adj) sum_affineE6Matrix_mul_affineE6Matrix
      (by norm_num) (w := affineE6Walk) affineE6Walk_fst_eq_snd trace_affineE6Matrix_affineE6Walk)

/-- *The arity-six loop deformation of {name}`affineE6Walk` along a copy of $`E_6` is not formal*
over every nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_affineE6Walk [Nontrivial k] [Algebra ℚ k]
    (f : AffineDynkinType.E6.graph.Copy G) :
    ¬(zigzagLoopAInfinityAlgebra hns
      (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE6Walk t)) (1 : k))
      (fst_eq_snd_of_mem_support_single
        (fun i ↦ congrArg f (affineE6Walk_fst_eq_snd i)) (1 : k))).IsFormal :=
  not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one f AffineDynkinType.isBipartite_graph_E6
    affineE6Matrix (fun _ _ ↦ affineE6Matrix_eq_zero_of_not_adj)
    sum_affineE6Matrix_mul_affineE6Matrix (n := 4) (by norm_num) affineE6Walk_fst_eq_snd
    trace_affineE6Matrix_affineE6Walk

/-- *The arity-six loop deformation of {name}`affineE6Walk` along a copy of $`E_6` is not formal*
whenever $`(2 : k)` is not a unit (in particular in characteristic $`2` or over $`\mathbb{Z}`). -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_affineE6Walk_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (f : AffineDynkinType.E6.graph.Copy G) :
    ¬(zigzagLoopAInfinityAlgebra hns
      (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE6Walk t)) (1 : k))
      (fst_eq_snd_of_mem_support_single
        (fun i ↦ congrArg f (affineE6Walk_fst_eq_snd i)) (1 : k))).IsFormal :=
  not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one_of_not_isUnit_two h2 f
    AffineDynkinType.isBipartite_graph_E6 affineE6Matrix
    (fun _ _ ↦ affineE6Matrix_eq_zero_of_not_adj) sum_affineE6Matrix_mul_affineE6Matrix
    (r := 2) (by norm_num) affineE6Walk_fst_eq_snd trace_affineE6Matrix_affineE6Walk

/-- *Graphs containing an affine $`E_6` admit a non-formal sextic loop deformation*, over every
nontrivial $`\mathbb{Q}`-algebra: the loop deformation supported on the image of the closed walk of
backtracks through the nodes $`1`, $`1` and $`3` at the trivalent node $`0` is not formal. -/
theorem exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6
    [Nontrivial k] [Algebra ℚ k] (hG : AffineDynkinType.E6.graph.IsContained G) :
    ∃ f : AffineDynkinType.E6.graph.Copy G,
      ¬(zigzagLoopAInfinityAlgebra hns
        (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE6Walk t)) (1 : k))
        (fst_eq_snd_of_mem_support_single
          (fun i ↦ congrArg f (affineE6Walk_fst_eq_snd i)) (1 : k))).IsFormal := by
  obtain ⟨f⟩ := hG
  exact ⟨f, not_isFormal_zigzagLoopAInfinityAlgebra_affineE6Walk f⟩

/-- *Graphs containing an affine $`E_6` admit a non-formal sextic loop deformation* whenever
$`(2 : k)` is not a unit (in particular in characteristic $`2` or over $`\mathbb{Z}`). -/
theorem exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hG : AffineDynkinType.E6.graph.IsContained G) :
    ∃ f : AffineDynkinType.E6.graph.Copy G,
      ¬(zigzagLoopAInfinityAlgebra hns
        (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE6Walk t)) (1 : k))
        (fst_eq_snd_of_mem_support_single
          (fun i ↦ congrArg f (affineE6Walk_fst_eq_snd i)) (1 : k))).IsFormal := by
  obtain ⟨f⟩ := hG
  exact ⟨f, not_isFormal_zigzagLoopAInfinityAlgebra_affineE6Walk_of_not_isUnit_two h2 f⟩

/-- *The strict zigzag algebra of a graph containing an affine $`E_6` is not intrinsically formal*,
over every nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E6
    [Nontrivial k] [Algebra ℚ k] (hG : AffineDynkinType.E6.graph.IsContained G) :
    ¬(𝒵).IsIntrinsicallyFormal := by
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6 (k := k) (hns := hns) hG
  exact not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal hnf

/-- *The strict zigzag algebra of a graph containing an affine $`E_6` is not intrinsically formal*
whenever $`(2 : k)` is not a unit. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E6_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hG : AffineDynkinType.E6.graph.IsContained G) :
    ¬(𝒵).IsIntrinsicallyFormal := by
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6_of_not_isUnit_two
      (k := k) (hns := hns) h2 hG
  exact not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal hnf

/-- *The affine $`E_6` zigzag algebra is not intrinsically formal*, over every nontrivial
$`\mathbb{Q}`-algebra. -/
theorem not_isIntrinsicallyFormal_affineE6 [Nontrivial k] [Algebra ℚ k] :
    ¬(zigzagStrictAInfinityAlgebra k
      (AffineDynkinType.exists_adj_graph (t := .E6) (by decide))).IsIntrinsicallyFormal :=
  not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E6 .rfl

/-- *The affine $`E_6` zigzag algebra is not intrinsically formal* whenever $`(2 : k)` is not a
unit. -/
theorem not_isIntrinsicallyFormal_affineE6_of_not_isUnit_two (h2 : ¬IsUnit (2 : k)) :
    ¬(zigzagStrictAInfinityAlgebra k
      (AffineDynkinType.exists_adj_graph (t := .E6) (by decide))).IsIntrinsicallyFormal :=
  not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E6_of_not_isUnit_two h2 .rfl

/-- *Connected graphs containing a copy of affine $`E_6` are not intrinsically formal*, over every
nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E6 [Nontrivial k] [Algebra ℚ k]
    (hconn : G.Connected) (hG : AffineDynkinType.E6.graph.IsContained G) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have : Nontrivial V :=
    AffineDynkinType.nontrivial_of_graph_isContained AffineDynkinType.valid_E6 hG
  obtain ⟨_, hnf⟩ := exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6
    (k := k) (hns := hconn.preconnected.exists_adj_of_nontrivial) hG
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra hconn hnf

/-- *The public affine $`E_6` zigzag algebra is not intrinsically formal*, over every nontrivial
$`\mathbb{Q}`-algebra. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_affineE6 [Nontrivial k] [Algebra ℚ k] :
    ¬IsZigzagAlgebraIntrinsicallyFormal k AffineDynkinType.E6.graph :=
  not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E6
    (AffineDynkinType.graph_connected (by decide)) .rfl

/-- *Connected graphs containing a copy of affine $`E_6` are not intrinsically formal* whenever
$`(2 : k)` is not a unit. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E6_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hconn : G.Connected) (hG : AffineDynkinType.E6.graph.IsContained G) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have : Nontrivial V :=
    AffineDynkinType.nontrivial_of_graph_isContained AffineDynkinType.valid_E6 hG
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E6_of_not_isUnit_two
      (k := k) (hns := hconn.preconnected.exists_adj_of_nontrivial) h2 hG
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra hconn hnf

/-- *The public affine $`E_6` zigzag algebra is not intrinsically formal* whenever $`(2 : k)` is not
a unit. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_affineE6_of_not_isUnit_two (h2 : ¬IsUnit (2 : k)) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k AffineDynkinType.E6.graph :=
  not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E6_of_not_isUnit_two h2
    (AffineDynkinType.graph_connected (by decide)) .rfl

/-! ### Affine $`E_7` -/

/-- *The closed walk of length eight on the affine $`E_7` diagram*: the backtracks through the nodes
$`2`, $`2`, $`2` and $`5` at the trivalent node $`0`, in product order. -/
def affineE7Walk : Fin 8 → AffineDynkinType.E7.graph.Dart :=
  ![⟨(2, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
    ⟨(0, 2), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
    ⟨(2, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
    ⟨(0, 2), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
    ⟨(2, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
    ⟨(0, 2), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
    ⟨(5, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
    ⟨(0, 5), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩]

/-- The defining dart list of {name}`affineE7Walk`. -/
theorem affineE7Walk_def :
    affineE7Walk =
      ![⟨(2, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
        ⟨(0, 2), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
        ⟨(2, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
        ⟨(0, 2), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
        ⟨(2, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
        ⟨(0, 2), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
        ⟨(5, 0), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩,
        ⟨(0, 5), (AffineDynkinType.graph_E7_adj _ _).2 (by decide)⟩] := by
  rw [affineE7Walk]

/-- Consecutive darts of {name}`affineE7Walk` are cyclically composable in product order. -/
theorem affineE7Walk_fst_eq_snd (i : Fin 8) :
    (affineE7Walk i).fst = (affineE7Walk (i + 1)).snd := by
  revert i; decide

/-- The matrix product of {name}`affineE7Matrix` along {name}`affineE7Walk` has trace $`1`. -/
theorem trace_affineE7Matrix_affineE7Walk :
    Matrix.trace (List.ofFn fun t ↦
      affineE7Matrix (affineE7Walk t).fst (affineE7Walk t).snd).prod = 1 := by
  simpa [List.ofFn_succ, affineE7Walk, mul_assoc] using trace_affineE7Matrix_backtracks

/-- *Graphs containing an affine $`E_7` have nonzero Hochschild classes in arity eight.* If
{lean}`G` contains a copy of the affine diagram $`E_7`, not necessarily induced, then over every
nontrivial commutative ring the Hochschild cohomology $`\operatorname{HH}^{8, -6}(Z, Z)` of the
zigzag algebra $`Z` of {lean}`G` is nonzero: the loop operation of the image of {name}`affineE7Walk`
is a Hochschild cocycle which is not a coboundary. -/
theorem not_hochschildVanishesAt_eight_zigzagStrictAInfinityAlgebra [Nontrivial k]
    (hG : AffineDynkinType.E7.graph.IsContained G) :
    ¬(𝒵).HochschildVanishesAt ⟨8, by norm_num⟩ := by
  obtain ⟨f⟩ := hG
  exact not_hochschildVanishesAt_zigzagStrictAInfinityAlgebra_of_not_exists_eq_obstruction (n := 6)
    _ _
    (not_exists_hochschildDifferential_eq_obstruction_zigzagLoopAInfinityAlgebra_of_trace_eq_one f
      AffineDynkinType.isBipartite_graph_E7 affineE7Matrix
      (fun _ _ ↦ affineE7Matrix_eq_zero_of_not_adj) sum_affineE7Matrix_mul_affineE7Matrix
      (by norm_num) (w := affineE7Walk) affineE7Walk_fst_eq_snd trace_affineE7Matrix_affineE7Walk)

/-- *The arity-eight loop deformation of {name}`affineE7Walk` along a copy of $`E_7` is not formal*
over every nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_affineE7Walk [Nontrivial k] [Algebra ℚ k]
    (f : AffineDynkinType.E7.graph.Copy G) :
    ¬(zigzagLoopAInfinityAlgebra hns
      (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE7Walk t)) (1 : k))
      (fst_eq_snd_of_mem_support_single
        (fun i ↦ congrArg f (affineE7Walk_fst_eq_snd i)) (1 : k))).IsFormal :=
  not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one f AffineDynkinType.isBipartite_graph_E7
    affineE7Matrix (fun _ _ ↦ affineE7Matrix_eq_zero_of_not_adj)
    sum_affineE7Matrix_mul_affineE7Matrix (n := 6) (by norm_num) affineE7Walk_fst_eq_snd
    trace_affineE7Matrix_affineE7Walk

/-- *The arity-eight loop deformation of {name}`affineE7Walk` along a copy of $`E_7` is not formal*
whenever $`(2 : k)` is not a unit. -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_affineE7Walk_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (f : AffineDynkinType.E7.graph.Copy G) :
    ¬(zigzagLoopAInfinityAlgebra hns
      (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE7Walk t)) (1 : k))
      (fst_eq_snd_of_mem_support_single
        (fun i ↦ congrArg f (affineE7Walk_fst_eq_snd i)) (1 : k))).IsFormal :=
  not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one_of_not_isUnit_two h2 f
    AffineDynkinType.isBipartite_graph_E7 affineE7Matrix
    (fun _ _ ↦ affineE7Matrix_eq_zero_of_not_adj) sum_affineE7Matrix_mul_affineE7Matrix
    (r := 3) (by norm_num) affineE7Walk_fst_eq_snd trace_affineE7Matrix_affineE7Walk

/-- *Graphs containing an affine $`E_7` admit a non-formal octic loop deformation*, over every
nontrivial $`\mathbb{Q}`-algebra: the loop deformation supported on the image of the closed walk of
backtracks through the nodes $`2`, $`2`, $`2` and $`5` at the trivalent node $`0` is not formal. -/
theorem exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7
    [Nontrivial k] [Algebra ℚ k] (hG : AffineDynkinType.E7.graph.IsContained G) :
    ∃ f : AffineDynkinType.E7.graph.Copy G,
      ¬(zigzagLoopAInfinityAlgebra hns
        (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE7Walk t)) (1 : k))
        (fst_eq_snd_of_mem_support_single
          (fun i ↦ congrArg f (affineE7Walk_fst_eq_snd i)) (1 : k))).IsFormal := by
  obtain ⟨f⟩ := hG
  exact ⟨f, not_isFormal_zigzagLoopAInfinityAlgebra_affineE7Walk f⟩

/-- *Graphs containing an affine $`E_7` admit a non-formal octic loop deformation* whenever
$`(2 : k)` is not a unit. -/
theorem exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hG : AffineDynkinType.E7.graph.IsContained G) :
    ∃ f : AffineDynkinType.E7.graph.Copy G,
      ¬(zigzagLoopAInfinityAlgebra hns
        (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE7Walk t)) (1 : k))
        (fst_eq_snd_of_mem_support_single
          (fun i ↦ congrArg f (affineE7Walk_fst_eq_snd i)) (1 : k))).IsFormal := by
  obtain ⟨f⟩ := hG
  exact ⟨f, not_isFormal_zigzagLoopAInfinityAlgebra_affineE7Walk_of_not_isUnit_two h2 f⟩

/-- *The strict zigzag algebra of a graph containing an affine $`E_7` is not intrinsically formal*,
over every nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E7
    [Nontrivial k] [Algebra ℚ k] (hG : AffineDynkinType.E7.graph.IsContained G) :
    ¬(𝒵).IsIntrinsicallyFormal := by
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7 (k := k) (hns := hns) hG
  exact not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal hnf

/-- *The strict zigzag algebra of a graph containing an affine $`E_7` is not intrinsically formal*
whenever $`(2 : k)` is not a unit. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E7_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hG : AffineDynkinType.E7.graph.IsContained G) :
    ¬(𝒵).IsIntrinsicallyFormal := by
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7_of_not_isUnit_two
      (k := k) (hns := hns) h2 hG
  exact not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal hnf

/-- *The affine $`E_7` zigzag algebra is not intrinsically formal*, over every nontrivial
$`\mathbb{Q}`-algebra. -/
theorem not_isIntrinsicallyFormal_affineE7 [Nontrivial k] [Algebra ℚ k] :
    ¬(zigzagStrictAInfinityAlgebra k
      (AffineDynkinType.exists_adj_graph (t := .E7) (by decide))).IsIntrinsicallyFormal :=
  not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E7 .rfl

/-- *The affine $`E_7` zigzag algebra is not intrinsically formal* whenever $`(2 : k)` is not a
unit. -/
theorem not_isIntrinsicallyFormal_affineE7_of_not_isUnit_two (h2 : ¬IsUnit (2 : k)) :
    ¬(zigzagStrictAInfinityAlgebra k
      (AffineDynkinType.exists_adj_graph (t := .E7) (by decide))).IsIntrinsicallyFormal :=
  not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E7_of_not_isUnit_two h2 .rfl

/-- *Connected graphs containing a copy of affine $`E_7` are not intrinsically formal*, over every
nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E7 [Nontrivial k] [Algebra ℚ k]
    (hconn : G.Connected) (hG : AffineDynkinType.E7.graph.IsContained G) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have : Nontrivial V :=
    AffineDynkinType.nontrivial_of_graph_isContained AffineDynkinType.valid_E7 hG
  obtain ⟨_, hnf⟩ := exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7
    (k := k) (hns := hconn.preconnected.exists_adj_of_nontrivial) hG
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra hconn hnf

/-- *The public affine $`E_7` zigzag algebra is not intrinsically formal*, over every nontrivial
$`\mathbb{Q}`-algebra. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_affineE7 [Nontrivial k] [Algebra ℚ k] :
    ¬IsZigzagAlgebraIntrinsicallyFormal k AffineDynkinType.E7.graph :=
  not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E7
    (AffineDynkinType.graph_connected (by decide)) .rfl

/-- *Connected graphs containing a copy of affine $`E_7` are not intrinsically formal* whenever
$`(2 : k)` is not a unit. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E7_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hconn : G.Connected) (hG : AffineDynkinType.E7.graph.IsContained G) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have : Nontrivial V :=
    AffineDynkinType.nontrivial_of_graph_isContained AffineDynkinType.valid_E7 hG
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E7_of_not_isUnit_two
      (k := k) (hns := hconn.preconnected.exists_adj_of_nontrivial) h2 hG
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra hconn hnf

/-- *The public affine $`E_7` zigzag algebra is not intrinsically formal* whenever $`(2 : k)` is not
a unit. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_affineE7_of_not_isUnit_two (h2 : ¬IsUnit (2 : k)) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k AffineDynkinType.E7.graph :=
  not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E7_of_not_isUnit_two h2
    (AffineDynkinType.graph_connected (by decide)) .rfl

/-! ### Affine $`E_8` -/

/-- *The closed walk of length twelve on the affine $`E_8` diagram*: the backtracks through the
nodes $`1`, $`2`, $`4`, $`4`, $`4` and $`2` at the trivalent node $`0`, in product order. -/
def affineE8Walk : Fin 12 → AffineDynkinType.E8.graph.Dart :=
  ![⟨(1, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(0, 1), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(2, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(0, 2), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(4, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(0, 4), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(4, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(0, 4), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(4, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(0, 4), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(2, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
    ⟨(0, 2), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩]

/-- The defining dart list of {name}`affineE8Walk`. -/
theorem affineE8Walk_def :
    affineE8Walk =
      ![⟨(1, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(0, 1), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(2, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(0, 2), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(4, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(0, 4), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(4, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(0, 4), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(4, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(0, 4), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(2, 0), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩,
        ⟨(0, 2), (AffineDynkinType.graph_E8_adj _ _).2 (by decide)⟩] := by
  rw [affineE8Walk]

/-- Consecutive darts of {name}`affineE8Walk` are cyclically composable in product order. -/
theorem affineE8Walk_fst_eq_snd (i : Fin 12) :
    (affineE8Walk i).fst = (affineE8Walk (i + 1)).snd := by
  revert i; decide

/-- The matrix product of {name}`affineE8Matrix` along {name}`affineE8Walk` has trace $`1`. -/
theorem trace_affineE8Matrix_affineE8Walk :
    Matrix.trace (List.ofFn fun t ↦
      affineE8Matrix (affineE8Walk t).fst (affineE8Walk t).snd).prod = 1 := by
  simpa [List.ofFn_succ, affineE8Walk, mul_assoc] using trace_affineE8Matrix_backtracks

/-- *Graphs containing an affine $`E_8` have nonzero Hochschild classes in arity twelve.* If
{lean}`G` contains a copy of the affine diagram $`E_8`, not necessarily induced, then over every
nontrivial commutative ring the Hochschild cohomology $`\operatorname{HH}^{12, -10}(Z, Z)` of the
zigzag algebra $`Z` of {lean}`G` is nonzero: the loop operation of the image of {name}`affineE8Walk`
is a Hochschild cocycle which is not a coboundary. -/
theorem not_hochschildVanishesAt_twelve_zigzagStrictAInfinityAlgebra [Nontrivial k]
    (hG : AffineDynkinType.E8.graph.IsContained G) :
    ¬(𝒵).HochschildVanishesAt ⟨12, by norm_num⟩ := by
  obtain ⟨f⟩ := hG
  exact not_hochschildVanishesAt_zigzagStrictAInfinityAlgebra_of_not_exists_eq_obstruction (n := 10)
    _ _
    (not_exists_hochschildDifferential_eq_obstruction_zigzagLoopAInfinityAlgebra_of_trace_eq_one f
      AffineDynkinType.isBipartite_graph_E8 affineE8Matrix
      (fun _ _ ↦ affineE8Matrix_eq_zero_of_not_adj) sum_affineE8Matrix_mul_affineE8Matrix
      (by norm_num) (w := affineE8Walk) affineE8Walk_fst_eq_snd trace_affineE8Matrix_affineE8Walk)

/-- *The arity-twelve loop deformation of {name}`affineE8Walk` along a copy of $`E_8` is not formal*
over every nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_affineE8Walk [Nontrivial k] [Algebra ℚ k]
    (f : AffineDynkinType.E8.graph.Copy G) :
    ¬(zigzagLoopAInfinityAlgebra hns
      (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE8Walk t)) (1 : k))
      (fst_eq_snd_of_mem_support_single
        (fun i ↦ congrArg f (affineE8Walk_fst_eq_snd i)) (1 : k))).IsFormal :=
  not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one f AffineDynkinType.isBipartite_graph_E8
    affineE8Matrix (fun _ _ ↦ affineE8Matrix_eq_zero_of_not_adj)
    sum_affineE8Matrix_mul_affineE8Matrix (n := 10) (by norm_num) affineE8Walk_fst_eq_snd
    trace_affineE8Matrix_affineE8Walk

/-- *The arity-twelve loop deformation of {name}`affineE8Walk` along a copy of $`E_8` is not formal*
whenever $`(2 : k)` is not a unit. -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_affineE8Walk_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (f : AffineDynkinType.E8.graph.Copy G) :
    ¬(zigzagLoopAInfinityAlgebra hns
      (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE8Walk t)) (1 : k))
      (fst_eq_snd_of_mem_support_single
        (fun i ↦ congrArg f (affineE8Walk_fst_eq_snd i)) (1 : k))).IsFormal :=
  not_isFormal_zigzagLoopAInfinityAlgebra_of_trace_eq_one_of_not_isUnit_two h2 f
    AffineDynkinType.isBipartite_graph_E8 affineE8Matrix
    (fun _ _ ↦ affineE8Matrix_eq_zero_of_not_adj) sum_affineE8Matrix_mul_affineE8Matrix
    (r := 5) (by norm_num) affineE8Walk_fst_eq_snd trace_affineE8Matrix_affineE8Walk

/-- *Graphs containing an affine $`E_8` admit a non-formal dodecic loop deformation*, over every
nontrivial $`\mathbb{Q}`-algebra: the loop deformation supported on the image of the closed walk of
backtracks through the nodes $`1`, $`2`, $`4`, $`4`, $`4` and $`2` at the trivalent node $`0` is not
formal. -/
theorem exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8
    [Nontrivial k] [Algebra ℚ k] (hG : AffineDynkinType.E8.graph.IsContained G) :
    ∃ f : AffineDynkinType.E8.graph.Copy G,
      ¬(zigzagLoopAInfinityAlgebra hns
        (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE8Walk t)) (1 : k))
        (fst_eq_snd_of_mem_support_single
          (fun i ↦ congrArg f (affineE8Walk_fst_eq_snd i)) (1 : k))).IsFormal := by
  obtain ⟨f⟩ := hG
  exact ⟨f, not_isFormal_zigzagLoopAInfinityAlgebra_affineE8Walk f⟩

/-- *Graphs containing an affine $`E_8` admit a non-formal dodecic loop deformation* whenever
$`(2 : k)` is not a unit. -/
theorem exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hG : AffineDynkinType.E8.graph.IsContained G) :
    ∃ f : AffineDynkinType.E8.graph.Copy G,
      ¬(zigzagLoopAInfinityAlgebra hns
        (Finsupp.single (fun t ↦ f.toHom.mapDart (affineE8Walk t)) (1 : k))
        (fst_eq_snd_of_mem_support_single
          (fun i ↦ congrArg f (affineE8Walk_fst_eq_snd i)) (1 : k))).IsFormal := by
  obtain ⟨f⟩ := hG
  exact ⟨f, not_isFormal_zigzagLoopAInfinityAlgebra_affineE8Walk_of_not_isUnit_two h2 f⟩

/-- *The strict zigzag algebra of a graph containing an affine $`E_8` is not intrinsically formal*,
over every nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E8
    [Nontrivial k] [Algebra ℚ k] (hG : AffineDynkinType.E8.graph.IsContained G) :
    ¬(𝒵).IsIntrinsicallyFormal := by
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8 (k := k) (hns := hns) hG
  exact not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal hnf

/-- *The strict zigzag algebra of a graph containing an affine $`E_8` is not intrinsically formal*
whenever $`(2 : k)` is not a unit. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E8_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hG : AffineDynkinType.E8.graph.IsContained G) :
    ¬(𝒵).IsIntrinsicallyFormal := by
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8_of_not_isUnit_two
      (k := k) (hns := hns) h2 hG
  exact not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal hnf

/-- *The affine $`E_8` zigzag algebra is not intrinsically formal*, over every nontrivial
$`\mathbb{Q}`-algebra. -/
theorem not_isIntrinsicallyFormal_affineE8 [Nontrivial k] [Algebra ℚ k] :
    ¬(zigzagStrictAInfinityAlgebra k
      (AffineDynkinType.exists_adj_graph (t := .E8) (by decide))).IsIntrinsicallyFormal :=
  not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E8 .rfl

/-- *The affine $`E_8` zigzag algebra is not intrinsically formal* whenever $`(2 : k)` is not a
unit. -/
theorem not_isIntrinsicallyFormal_affineE8_of_not_isUnit_two (h2 : ¬IsUnit (2 : k)) :
    ¬(zigzagStrictAInfinityAlgebra k
      (AffineDynkinType.exists_adj_graph (t := .E8) (by decide))).IsIntrinsicallyFormal :=
  not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_isContained_E8_of_not_isUnit_two h2 .rfl

/-- *Connected graphs containing a copy of affine $`E_8` are not intrinsically formal*, over every
nontrivial $`\mathbb{Q}`-algebra. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E8 [Nontrivial k] [Algebra ℚ k]
    (hconn : G.Connected) (hG : AffineDynkinType.E8.graph.IsContained G) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have : Nontrivial V :=
    AffineDynkinType.nontrivial_of_graph_isContained AffineDynkinType.valid_E8 hG
  obtain ⟨_, hnf⟩ := exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8
    (k := k) (hns := hconn.preconnected.exists_adj_of_nontrivial) hG
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra hconn hnf

/-- *The public affine $`E_8` zigzag algebra is not intrinsically formal*, over every nontrivial
$`\mathbb{Q}`-algebra. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_affineE8 [Nontrivial k] [Algebra ℚ k] :
    ¬IsZigzagAlgebraIntrinsicallyFormal k AffineDynkinType.E8.graph :=
  not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E8
    (AffineDynkinType.graph_connected (by decide)) .rfl

/-- *Connected graphs containing a copy of affine $`E_8` are not intrinsically formal* whenever
$`(2 : k)` is not a unit. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E8_of_not_isUnit_two
    (h2 : ¬IsUnit (2 : k)) (hconn : G.Connected) (hG : AffineDynkinType.E8.graph.IsContained G) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have : Nontrivial V :=
    AffineDynkinType.nontrivial_of_graph_isContained AffineDynkinType.valid_E8 hG
  obtain ⟨_, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_isContained_E8_of_not_isUnit_two
      (k := k) (hns := hconn.preconnected.exists_adj_of_nontrivial) h2 hG
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra hconn hnf

/-- *The public affine $`E_8` zigzag algebra is not intrinsically formal* whenever $`(2 : k)` is not
a unit. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_affineE8_of_not_isUnit_two (h2 : ¬IsUnit (2 : k)) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k AffineDynkinType.E8.graph :=
  not_isZigzagAlgebraIntrinsicallyFormal_of_isContained_E8_of_not_isUnit_two h2
    (AffineDynkinType.graph_connected (by decide)) .rfl

end TauCeti
