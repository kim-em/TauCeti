/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.Tree.Plane.LocalTopology
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bienaymé–Galton–Watson tree

Let $`\nu` be an offspring law on $`\mathbb{N}`. Give every Ulam–Harris address $`u` of type
{lean}`List ℕ` an independent number of children $`d(u)` of law $`\nu`, and keep only the addresses
that are actually reached from the root: this is {forward_lean}`TauCeti.prune d`, a random locally
finite plane tree. Its law {forward_lean}`MeasureTheory.Measure.bgwLaw ν` is the law of the
Bienaymé–Galton–Watson (BGW) tree with offspring law $`\nu` (Neveu's construction). The space
{name}`TauCeti.LocallyFiniteTree` carries the σ-algebra induced by the product σ-algebra on
{lean}`List ℕ → ℕ`.

## Main definitions

* {forward_lean}`MeasureTheory.Measure.bgwLaw ν`: the image under {name}`TauCeti.prune` of the
  product measure
  {forward_lean (ns := MeasureTheory.Measure)}`Measure.infinitePi fun _ : List ℕ ↦ ν`.

## Main statements

* {forward}`MeasureTheory.Measure.bgwLaw_truncate`: the cylinder formula. For a finite plane tree
  $`t` of height at most $`h`, the truncation of the BGW tree at height $`h` is $`t` with
  probability $`\prod \nu(\{k_u(t)\})`, the product over the vertices $`u` of $`t` of depth less
  than $`h`.
* {forward}`MeasureTheory.Measure.bgwLaw_singleton`: a finite plane tree $`t` has probability
  $`\prod_{u \in t} \nu(\{k_u(t)\})`, the product over its depth-first word of numbers of children.
* {forward}`MeasureTheory.Measure.map_rootDegree_bgwLaw`: the root of the BGW tree has $`\nu`
  children.
* {forward}`MeasureTheory.Measure.bgwLaw_dirac`: with deterministic offspring number $`b`, the BGW
  tree is the complete $`b`-ary tree.

## References

* J. Neveu, _Arbres et processus de Galton–Watson_, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207, §3, proof of the Proposition, pp. 202–203.
* J.-F. Le Gall, _Random trees and applications_, Probab. Surveys 2 (2005), Propositions 1.3
  and 1.4.
* R. Abraham, J.-F. Delmas, _An introduction to Galton–Watson trees and their local limits_,
  arXiv:1506.05571, §2.2, (10) and (11), p. 6.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

/-- The law of the Bienaymé–Galton–Watson tree with offspring law {lean}`ν`: every address receives
an independent number of children of law {lean}`ν`, and {name}`TauCeti.prune` keeps the addresses
that are reached from the root. -/
noncomputable def bgwLaw (ν : Measure ℕ) : Measure LocallyFiniteTree :=
  (infinitePi fun _ : List ℕ ↦ ν).map prune

/-- Unfolding {name}`MeasureTheory.Measure.bgwLaw`. -/
theorem bgwLaw_def (ν : Measure ℕ) : bgwLaw ν = (infinitePi fun _ : List ℕ ↦ ν).map prune :=
  (rfl)

/-- The law of the BGW tree of a probability offspring law is a probability measure. -/
instance (ν : Measure ℕ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (bgwLaw ν) := by
  rw [bgwLaw]
  infer_instance

/-- *Cylinder formula.* For a finite plane tree {lean}`t` of height at most {lean}`h`, the
truncation of the BGW tree at height {lean}`h` is {lean}`t` with probability
$`\prod \nu(\{k_u(t)\})`, the product over the vertices $`u` of {lean}`t` of depth less than
{lean}`h`, listed in depth-first order. The vertices at depth {lean}`h` contribute no factor: the
truncation does not see their numbers of children. -/
theorem bgwLaw_truncate (ν : Measure ℕ) [IsProbabilityMeasure ν] {h : ℕ} {t : PlaneTree Unit}
    (ht : t.height ≤ h) :
    bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} =
      ((t.vertices.filter fun u ↦ u.length < h).map fun u ↦ ν {t.degreeAt u}).prod := by
  have hpre : prune ⁻¹' {T : LocallyFiniteTree | T.truncate h = t} =
      Set.pi (t.vertices.filter fun u ↦ u.length < h).toFinset fun u ↦ {t.degreeAt u} := by
    ext d
    simp [truncate_prune_eq_iff, ht]
  rw [bgwLaw, map_apply measurable_prune (isClopen_setOf_truncate_eq h t).isClosed.measurableSet,
    hpre, infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    List.prod_toFinset _ (t.nodup_vertices.filter _)]

/-- A finite plane tree {lean}`t` is the BGW tree with probability
$`\prod_{u \in t} \nu(\{k_u(t)\})`, the product over the depth-first word {lean}`t.degrees` of
numbers of children of its vertices (Le Gall, Proposition 1.4; Abraham–Delmas, (11)). -/
theorem bgwLaw_singleton (ν : Measure ℕ) [IsProbabilityMeasure ν] (t : PlaneTree Unit) :
    bgwLaw ν {t.toLocallyFinite} = (t.degrees.map fun k ↦ ν {k}).prod := by
  have hset : ({t.toLocallyFinite} : Set LocallyFiniteTree) =
      {T : LocallyFiniteTree | T.truncate (t.height + 1) = t} := by
    ext T
    simp
  have hfilter : (t.vertices.filter fun u ↦ u.length < t.height + 1) = t.vertices :=
    List.filter_eq_self.2 fun u hu ↦ by simpa [Nat.lt_succ_iff] using PlaneTree.length_le_height hu
  rw [hset, bgwLaw_truncate ν (Nat.le_succ _), hfilter, PlaneTree.degrees_eq_map_degreeAt,
    List.map_map, Function.comp_def]

/-- The root of the BGW tree has a number of children of law {lean}`ν`. -/
theorem map_rootDegree_bgwLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (bgwLaw ν).map rootDegree = ν := by
  have h : rootDegree ∘ prune = fun d : List ℕ → ℕ ↦ d [] := funext rootDegree_prune
  rw [bgwLaw, map_map measurable_rootDegree measurable_prune, h]
  exact infinitePi_map_eval _ []

/-- With the deterministic offspring number {lean}`b`, the BGW tree is the complete {lean}`b`-ary
tree. -/
@[simp]
theorem bgwLaw_dirac (b : ℕ) : bgwLaw (dirac b) = dirac (prune fun _ ↦ b) := by
  rw [bgwLaw, infinitePi_dirac (fun _ : List ℕ ↦ b), map_dirac' measurable_prune]

end MeasureTheory.Measure

/-! ### Checks -/

section Checks

open MeasureTheory Measure TauCeti TauCeti.PlaneTree

/-- With offspring law `½ δ₀ + ½ δ₂`, the truncation at height `1` is the cherry
`node [leaf, leaf]` with probability `½`: only the root, of depth `0`, contributes a factor. -/
example :
    bgwLaw ((2 : ENNReal)⁻¹ • dirac 0 + (2 : ENNReal)⁻¹ • dirac 2)
        {T : LocallyFiniteTree | T.truncate 1 = node () [node () [], node () []]} = 2⁻¹ := by
  have : IsProbabilityMeasure ((2 : ENNReal)⁻¹ • dirac 0 + (2 : ENNReal)⁻¹ • dirac 2) := by
    constructor
    simp [ENNReal.inv_two_add_inv_two]
  rw [bgwLaw_truncate _ (by simp)]
  simp

/-- With offspring law `½ δ₀ + ½ δ₂`, the cherry `node [leaf, leaf]` is the BGW tree with
probability `⅛ = ½ · ½ · ½`: the root has two children and both are leaves. -/
example :
    bgwLaw ((2 : ENNReal)⁻¹ • dirac 0 + (2 : ENNReal)⁻¹ • dirac 2)
        {(node () [node () [], node () []]).toLocallyFinite} = 2⁻¹ * 2⁻¹ * 2⁻¹ := by
  have : IsProbabilityMeasure ((2 : ENNReal)⁻¹ • dirac 0 + (2 : ENNReal)⁻¹ • dirac 2) := by
    constructor
    simp [ENNReal.inv_two_add_inv_two]
  rw [bgwLaw_singleton]
  simp [mul_assoc]

/-- With offspring law `δ₀`, the BGW tree is the one-vertex tree. -/
example : bgwLaw (dirac 0) = dirac (leaf ()).toLocallyFinite := by
  rw [bgwLaw_dirac, ← prune_degreeAt]
  congr 2
  funext u
  rcases u with _ | ⟨_ | j, v⟩ <;> simp [leaf_def]

end Checks
