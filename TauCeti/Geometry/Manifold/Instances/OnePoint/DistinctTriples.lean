/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
public import TauCeti.Topology.Constructions.Pi
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Algebra.Group.SigmaCompact
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{PSL}(2, \mathbb{C})` is the space of ordered triples of distinct points of the
Riemann sphere

Over an algebraically closed field $`\mathbb{k}`, exactly one element of
$`\operatorname{PSL}(2, \mathbb{k})` carries $`0`, $`1`, $`\infty` to three given pairwise distinct
points of the projective line {forward_lean}`OnePoint 𝕜`
({name}`OnePoint.existsUnique_psl_smul_zero_one_infty_eq`), and exactly one carries a given ordered
triple of distinct points to another ({name}`OnePoint.existsUnique_psl_smul_eq_of_injective`). So
for every ordered triple $`b` of distinct points, the orbit map
$`g \mapsto (g \cdot b 0, g \cdot b 1, g \cdot b 2)` is a bijection from
$`\operatorname{PSL}(2, \mathbb{k})` onto the ordered triples of distinct points, the injective maps
{forward_lean}`Fin 3 → OnePoint 𝕜`. This file shows that when $`\mathbb{k}` is moreover a proper
normed field, such as $`\mathbb{C}`, this bijection is a homeomorphism, for the quotient topology of
$`\operatorname{PSL}(2, \mathbb{k}) = \operatorname{SL}(2, \mathbb{k}) / \{\pm 1\}` and the subspace
topology of the triples in {forward_lean}`Fin 3 → OnePoint 𝕜`
({forward}`OnePoint.pslHomeomorphDistinctTriples`).

For the Riemann sphere this identifies the automorphism group $`\operatorname{PSL}(2, \mathbb{C})`
with the space of ordered triples of distinct points, the identification through which automorphisms
of a genus-zero domain are normalized by fixing three marked points; in particular the
transformation carrying $`0`, $`1`, $`\infty` to a given triple depends continuously on the triple.

The orbit map is continuous because the Möbius action is jointly continuous
({name}`OnePoint.instContinuousSMulPSL`). Its inverse is continuous by the open mapping theorem for
group actions ({name}`isOpenMap_smul_of_sigmaCompact`): $`\operatorname{PSL}(2, \mathbb{k})` is
σ-compact, as a quotient of the closed subgroup $`\operatorname{SL}(2, \mathbb{k})` of the σ-compact
space of matrices, and the triples form an open subset of the compact Hausdorff space
{forward_lean}`Fin 3 → OnePoint 𝕜`, hence a locally compact Hausdorff, and so Baire, space on which
the group acts transitively.

## Main definitions

* {forward}`OnePoint.distinctTriples`: the ordered triples of distinct points, as an open subset of
  {forward_lean}`Fin 3 → OnePoint 𝕜`.
* {forward}`OnePoint.zeroOneInftyDistinctTriples`: the ordered triple $`(0, 1, \infty)`, as a point
  of {forward_lean}`OnePoint.distinctTriples 𝕜`.
* {forward}`OnePoint.pslHomeomorphDistinctTriples`: for an ordered triple $`b` of distinct points,
  the homeomorphism $`g \mapsto (g \cdot b 0, g \cdot b 1, g \cdot b 2)` from
  $`\operatorname{PSL}(2, \mathbb{k})` onto the ordered triples of distinct points.

## Main results

* {forward}`OnePoint.pslHomeomorphDistinctTriples_apply_coe`: the homeomorphism moves each point of
  $`b`.
* {forward}`OnePoint.pslHomeomorphDistinctTriples_symm_smul` and
  {forward}`OnePoint.pslHomeomorphDistinctTriples_symm_eq_iff`: its inverse sends a triple $`p` to
  the unique element of $`\operatorname{PSL}(2, \mathbb{k})` carrying $`b` to $`p`.
* {forward}`OnePoint.pslHomeomorphDistinctTriples_symm_eq_mul_inv`: changing the base triple
  multiplies the inverse on the right by a fixed element.
* {forward}`OnePoint.continuous_of_psl_smul_eq`: a family of elements of
  $`\operatorname{PSL}(2, \mathbb{k})` carrying a fixed triple of distinct points to a continuously
  moving triple is continuous.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations of the Riemann sphere).
* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, Theorem 3.2.2 (sharp triple transitivity).
-/

public section

open Function Topology TopologicalSpace
open scoped MatrixGroups

namespace OnePoint

open Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

variable (𝕜) in
/-- The ordered triples of distinct points of the projective line {lean}`OnePoint 𝕜`, the injective
maps {lean}`Fin 3 → OnePoint 𝕜`, as an open subset of {lean}`Fin 3 → OnePoint 𝕜`: the case $`n = 3`
of {name}`TauCeti.injectiveTupleOpens`. -/
def distinctTriples : Opens (Fin 3 → OnePoint 𝕜) :=
  TauCeti.injectiveTupleOpens (OnePoint 𝕜) 3

/-- A triple lies in {lean}`OnePoint.distinctTriples 𝕜` exactly when its points are distinct. -/
@[simp]
theorem mem_distinctTriples {p : Fin 3 → OnePoint 𝕜} : p ∈ distinctTriples 𝕜 ↔ Injective p :=
  TauCeti.mem_injectiveTupleOpens

/-- The underlying set of {lean}`OnePoint.distinctTriples 𝕜` is the set of injective triples. -/
@[simp]
theorem coe_distinctTriples :
    (distinctTriples 𝕜 : Set (Fin 3 → OnePoint 𝕜)) = {p | Injective p} :=
  TauCeti.coe_injectiveTupleOpens 3

variable (𝕜) in
/-- The ordered triple $`(0, 1, \infty)` of distinct points of the projective line, as a point of
{lean}`OnePoint.distinctTriples 𝕜`. -/
def zeroOneInftyDistinctTriples : distinctTriples 𝕜 :=
  ⟨zeroOneInftyTriple 𝕜, mem_distinctTriples.2 (zeroOneInftyTriple 𝕜).property⟩

/-- The points of the ordered triple $`(0, 1, \infty)` in {lean}`OnePoint.distinctTriples 𝕜`. -/
@[simp]
theorem coe_zeroOneInftyDistinctTriples :
    (zeroOneInftyDistinctTriples 𝕜 : Fin 3 → OnePoint 𝕜) =
      ![((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞] :=
  coe_zeroOneInftyTriple

variable [DecidableEq 𝕜]

/-- $`\operatorname{PSL}(2, \mathbb{k})` acts on the ordered triples of distinct points by moving
each point. This is the action whose orbit map is {forward}`OnePoint.pslHomeomorphDistinctTriples`.
-/
@[instance_reducible]
private noncomputable def distinctTriplesMulAction :
    MulAction PSL(2, 𝕜) (distinctTriples 𝕜) where
  smul g p :=
    ⟨g • (p : Fin 3 → OnePoint 𝕜), mem_distinctTriples.2 <|
      (MulAction.injective g).comp (mem_distinctTriples.1 p.property)⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

attribute [local instance] distinctTriplesMulAction

private theorem coe_smul_distinctTriple (g : PSL(2, 𝕜)) (p : distinctTriples 𝕜) :
    ((g • p : distinctTriples 𝕜) : Fin 3 → OnePoint 𝕜) = g • (p : Fin 3 → OnePoint 𝕜) :=
  (rfl)

variable [IsAlgClosed 𝕜]

/-- The orbit map of an ordered triple of distinct points is bijective. -/
private theorem bijective_smul_distinctTriple (b : distinctTriples 𝕜) :
    Bijective fun g : PSL(2, 𝕜) ↦ g • b := by
  refine ⟨fun g h hgh ↦ ?_, fun p ↦ ?_⟩
  · -- Both `g` and `h` carry `b` to the same triple.
    have hgh' := congrArg Subtype.val hgh
    simp only [coe_smul_distinctTriple] at hgh'
    exact (existsUnique_psl_smul_eq_of_injective (mem_distinctTriples.1 b.property)
      (mem_distinctTriples.1 (g • b).property)).unique rfl hgh'.symm
  · obtain ⟨g, hg, -⟩ := existsUnique_psl_smul_eq_of_injective (mem_distinctTriples.1 b.property)
      (mem_distinctTriples.1 p.property)
    exact ⟨g, Subtype.ext hg⟩

/-- *$`\operatorname{PSL}(2, \mathbb{k})` is homeomorphic to the space of ordered triples of
distinct points of the projective line*, over a proper algebraically closed normed field such as
$`\mathbb{C}`. For an ordered triple {lean}`b` of distinct points, the homeomorphism sends $`g` to
$`(g \cdot b 0, g \cdot b 1, g \cdot b 2)`; the inverse sends a triple $`p` to the unique element of
$`\operatorname{PSL}(2, \mathbb{k})` carrying {lean}`b` to $`p`, which therefore depends
continuously on $`p`. For $`b = (0, 1, \infty)` this identifies the automorphism group of the
Riemann sphere with its ordered triples of distinct points. -/
noncomputable def pslHomeomorphDistinctTriples (b : distinctTriples 𝕜) :
    PSL(2, 𝕜) ≃ₜ distinctTriples 𝕜 :=
  haveI : ContinuousSMul PSL(2, 𝕜) (distinctTriples 𝕜) :=
    IsEmbedding.subtypeVal.isInducing.continuousSMul continuous_id
      fun {g p} ↦ coe_smul_distinctTriple g p
  haveI : MulAction.IsPretransitive PSL(2, 𝕜) (distinctTriples 𝕜) :=
    ⟨fun p q ↦ ⟨_, ((bijective_smul_distinctTriple p).2 q).choose_spec⟩⟩
  -- The triples form an open subset of a compact Hausdorff space, so a Baire space.
  haveI : LocallyCompactSpace (distinctTriples 𝕜) :=
    (distinctTriples 𝕜).isOpen.locallyCompactSpace
  (Equiv.ofBijective _ (bijective_smul_distinctTriple b)).toHomeomorphOfContinuousOpen
    (continuous_id.smul continuous_const) (isOpenMap_smul_of_sigmaCompact b)

/-- The homeomorphism {lean}`OnePoint.pslHomeomorphDistinctTriples b` moves each point of {lean}`b`.
-/
@[simp]
theorem pslHomeomorphDistinctTriples_apply_coe (b : distinctTriples 𝕜) (g : PSL(2, 𝕜))
    (i : Fin 3) :
    (pslHomeomorphDistinctTriples b g : Fin 3 → OnePoint 𝕜) i = g • (b : Fin 3 → OnePoint 𝕜) i :=
  (rfl)

/-- The inverse of {lean}`OnePoint.pslHomeomorphDistinctTriples b` sends a triple {lean}`p` to an
element of $`\operatorname{PSL}(2, \mathbb{k})` carrying each point of {lean}`b` to the
corresponding point of {lean}`p`. -/
@[simp]
theorem pslHomeomorphDistinctTriples_symm_smul (b p : distinctTriples 𝕜) (i : Fin 3) :
    (pslHomeomorphDistinctTriples b).symm p • (b : Fin 3 → OnePoint 𝕜) i =
      (p : Fin 3 → OnePoint 𝕜) i := by
  rw [← pslHomeomorphDistinctTriples_apply_coe, Homeomorph.apply_symm_apply]

/-- The inverse of {lean}`OnePoint.pslHomeomorphDistinctTriples b` sends a triple {lean}`p` to the
unique element of $`\operatorname{PSL}(2, \mathbb{k})` carrying {lean}`b` to {lean}`p`. -/
theorem pslHomeomorphDistinctTriples_symm_eq_iff (b p : distinctTriples 𝕜) (g : PSL(2, 𝕜)) :
    (pslHomeomorphDistinctTriples b).symm p = g ↔
      ∀ i, g • (b : Fin 3 → OnePoint 𝕜) i = (p : Fin 3 → OnePoint 𝕜) i := by
  rw [Homeomorph.symm_apply_eq, Subtype.ext_iff, funext_iff]
  simp only [pslHomeomorphDistinctTriples_apply_coe, eq_comm]

/-- *Change of the base triple.* The element carrying {lean}`b` to {lean}`p` is the element carrying
another base triple {lean}`b'` to {lean}`p`, composed with the inverse of the one carrying
{lean}`b'` to {lean}`b`. -/
theorem pslHomeomorphDistinctTriples_symm_eq_mul_inv (b b' p : distinctTriples 𝕜) :
    (pslHomeomorphDistinctTriples b).symm p =
      (pslHomeomorphDistinctTriples b').symm p * ((pslHomeomorphDistinctTriples b').symm b)⁻¹ := by
  rw [pslHomeomorphDistinctTriples_symm_eq_iff]
  intro i
  rw [mul_smul, inv_smul_eq_iff.mpr (pslHomeomorphDistinctTriples_symm_smul b' b i).symm,
    pslHomeomorphDistinctTriples_symm_smul]

/-- *Continuity of the Möbius transformation through three moving points.* A family of elements of
$`\operatorname{PSL}(2, \mathbb{k})` carrying a fixed triple {lean}`b` of distinct points of the
projective line to a continuously moving triple {lean}`p` is continuous. -/
theorem continuous_of_psl_smul_eq {X : Type*} [TopologicalSpace X] {s : X → PSL(2, 𝕜)}
    (b : distinctTriples 𝕜) {p : X → Fin 3 → OnePoint 𝕜} (hp : Continuous p)
    (hs : ∀ x i, s x • (b : Fin 3 → OnePoint 𝕜) i = p x i) : Continuous s := by
  -- The moving triple stays distinct, as the image of `b` by a bijection.
  have hinj (x : X) : Injective (p x) := by
    have : p x = s x • (b : Fin 3 → OnePoint 𝕜) := funext fun i ↦ (hs x i).symm
    rw [this]
    exact (MulAction.injective (s x)).comp (mem_distinctTriples.1 b.property)
  have hmem (x : X) : p x ∈ distinctTriples 𝕜 := mem_distinctTriples.2 (hinj x)
  have hs' : s = fun x ↦ (pslHomeomorphDistinctTriples b).symm ⟨p x, hmem x⟩ :=
    funext fun x ↦ ((pslHomeomorphDistinctTriples_symm_eq_iff _ _ _).2 (hs x)).symm
  rw [hs']
  exact (pslHomeomorphDistinctTriples b).symm.continuous.comp (hp.subtype_mk hmem)

end OnePoint
