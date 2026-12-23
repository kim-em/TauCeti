/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
public import TauCeti.AlgebraicTopology.EilenbergMacLane.ModTwoAcyclic
public import TauCeti.Topology.Homotopy.Contractible.Sphere

import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinite real projective space

The infinite real projective space $`\mathbb{R}P^{\infty}` is modelled here as the quotient of the
unit sphere $`S^{\infty}` of the Hilbert space $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})` by the
antipodal action of $`\mathbb{Z}^{\times} = \{1, -1\}`
({forward}`TauCeti.InfiniteRealProjectiveSpace`), as the finite real projective spaces are quotients
of the spheres of $`\mathbb{R}^{n+1}`
({name (scope := "TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic")}`TauCeti.RealProjectiveSpace`).
The quotient map is a two-sheeted quotient covering map
({forward}`TauCeti.InfiniteRealProjectiveSpace.isQuotientCoveringMap_mk`). Its total space
$`S^{\infty}` is contractible ({name}`lp.contractibleSpace_sphere`), so $`\mathbb{R}P^{\infty}` is
an Eilenberg–MacLane space $`K(\mathbb{Z}/2, 1)`
({forward}`TauCeti.InfiniteRealProjectiveSpace.isEilenbergMacLaneSpaceOne`, and
{forward}`TauCeti.InfiniteRealProjectiveSpace.isEilenbergMacLaneSpaceOne_zmod` for the group
{lean}`Multiplicative (ZMod 2)`).

Its first mod-two homology group is nonzero
({forward}`TauCeti.InfiniteRealProjectiveSpace.not_subsingleton_singularHomology_one_zmod_two`): for
a $`K(A, 1)` space it vanishes exactly when $`A = 2A`
({name}`TauCeti.IsEilenbergMacLaneSpaceOne.subsingleton_singularHomology_one_iff_surjective_zsmul`),
and $`\mathbb{Z}/2 \ne 2 (\mathbb{Z}/2) = 0`. So $`\mathbb{R}P^{\infty}` does not have the mod-two
homology of a point, and Serre's mod-two vanishing theorem
({name (scope := "TauCeti.AlgebraicTopology.Homotopy.ModTwoVanishing")}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology`)
correctly excludes $`\mathbb{Z}/2`, which is not uniquely two-divisible.

The topology here is the quotient topology of the Hilbert sphere, not the colimit topology of the
CW complex $`\bigcup_n \mathbb{R}P^n`; both are $`K(\mathbb{Z}/2, 1)` spaces.

## Main definitions

* {forward}`TauCeti.InfiniteRealProjectiveSpace`: the antipodal quotient of the unit sphere of
  $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})`.
* {forward}`TauCeti.InfiniteRealProjectiveSpace.mk`: the quotient map from the sphere.
* {forward}`TauCeti.InfiniteRealProjectiveSpace.lift`: an antipodal-invariant function on the
  sphere, descended to $`\mathbb{R}P^{\infty}`, with uniqueness
  {forward}`TauCeti.InfiniteRealProjectiveSpace.lift_unique`;
  {forward}`TauCeti.InfiniteRealProjectiveSpace.inductionOn` is the matching induction principle.

## Main results

* {forward}`TauCeti.InfiniteRealProjectiveSpace.mk_eq_mk_iff`: two unit vectors define the same
  point exactly when they are equal or antipodal.
* {forward}`TauCeti.InfiniteRealProjectiveSpace.isQuotientCoveringMap_mk`: the quotient map is a
  quotient covering map with group $`\mathbb{Z}^x` (in particular a quotient map,
  {forward}`TauCeti.InfiniteRealProjectiveSpace.isQuotientMap_mk`, and an open quotient map,
  {forward}`TauCeti.InfiniteRealProjectiveSpace.isOpenQuotientMap_mk`).
* {forward}`TauCeti.InfiniteRealProjectiveSpace.continuous_lift`,
  {forward}`TauCeti.InfiniteRealProjectiveSpace.continuousAt_lift`: continuity of lifted functions.
* {forward}`TauCeti.InfiniteRealProjectiveSpace.isEilenbergMacLaneSpaceOne`,
  {forward}`TauCeti.InfiniteRealProjectiveSpace.isEilenbergMacLaneSpaceOne_zmod`:
  $`\mathbb{R}P^{\infty}` is a $`K(\mathbb{Z}/2, 1)`.
* {forward}`TauCeti.InfiniteRealProjectiveSpace.not_subsingleton_singularHomology_one_zmod_two`:
  $`H_1(\mathbb{R}P^{\infty}; \mathbb{F}_2) \ne 0`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Example 1B.3
  ($`\mathbb{R}P^{\infty}` is a $`K(\mathbb{Z}/2, 1)`).
* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294.
-/

public section

namespace TauCeti

open Metric
open scoped ENNReal lp

noncomputable section

/-- The *infinite real projective space* $`\mathbb{R}P^{\infty}`, modelled as the orbit quotient of
the unit sphere $`S^{\infty}` of $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})` under the antipodal action
of $`\mathbb{Z}^{\times} = \{1, -1\}`. -/
def InfiniteRealProjectiveSpace : Type :=
  Quotient (MulAction.orbitRel ℤˣ (sphere (0 : ℓ^2(ℕ, ℝ)) 1))

namespace InfiniteRealProjectiveSpace

/-- The quotient topology on $`\mathbb{R}P^{\infty}`. -/
instance instTopologicalSpace : TopologicalSpace InfiniteRealProjectiveSpace :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel ℤˣ
    (sphere (0 : ℓ^2(ℕ, ℝ)) 1))))

/-- The quotient map from the unit sphere of $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})` to
$`\mathbb{R}P^{\infty}`. -/
def mk : sphere (0 : ℓ^2(ℕ, ℝ)) 1 → InfiniteRealProjectiveSpace :=
  Quotient.mk (MulAction.orbitRel ℤˣ (sphere (0 : ℓ^2(ℕ, ℝ)) 1))

/-- Every point of $`\mathbb{R}P^{\infty}` has a unit-vector representative. -/
theorem mk_surjective : Function.Surjective mk :=
  Quotient.mk_surjective

/-- To prove a property of every point of $`\mathbb{R}P^{\infty}`, it suffices to prove it on the
image of every unit vector. -/
@[elab_as_elim]
protected theorem inductionOn {motive : InfiniteRealProjectiveSpace → Prop}
    (x : InfiniteRealProjectiveSpace) (h : ∀ y : sphere (0 : ℓ^2(ℕ, ℝ)) 1, motive (mk y)) :
    motive x :=
  Quotient.inductionOn x h

/-- The unit sphere of $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})` modulo the antipodal action is a
quotient covering map. Its fibres are the two-element orbits $`\{x, -x\}`. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap mk ℤˣ :=
  Sphere.isQuotientCoveringMap_quotientMk

/-- Two unit vectors define the same point of $`\mathbb{R}P^{\infty}` exactly when they are equal or
antipodal. -/
@[simp]
theorem mk_eq_mk_iff (x y : sphere (0 : ℓ^2(ℕ, ℝ)) 1) : mk x = mk y ↔ x = y ∨ x = -y := by
  rw [isQuotientCoveringMap_mk.apply_eq_iff_mem_orbit, Sphere.mem_orbit_intUnits_iff]

/-- Antipodal unit vectors define the same point of $`\mathbb{R}P^{\infty}`. -/
@[simp]
theorem mk_neg (x : sphere (0 : ℓ^2(ℕ, ℝ)) 1) : mk (-x) = mk x :=
  (mk_eq_mk_iff _ _).2 (Or.inr rfl)

/-- An antipodal-invariant function on the unit sphere of $`\mathcal{l}^2(\mathbb{N}, \mathbb{R})`
descends to $`\mathbb{R}P^{\infty}`. -/
protected def lift {α : Sort*} (f : sphere (0 : ℓ^2(ℕ, ℝ)) 1 → α) (h : ∀ x, f (-x) = f x) :
    InfiniteRealProjectiveSpace → α :=
  Quotient.lift f fun x y hxy ↦ by
    obtain rfl | rfl := (mk_eq_mk_iff x y).1 (Quotient.sound hxy)
    · rfl
    · exact h y

/-- Lifting an antipodal-invariant function and applying it to a representative recovers the
original function. -/
@[simp]
protected theorem lift_mk {α : Sort*} (f : sphere (0 : ℓ^2(ℕ, ℝ)) 1 → α) (h : ∀ x, f (-x) = f x)
    (x : sphere (0 : ℓ^2(ℕ, ℝ)) 1) : InfiniteRealProjectiveSpace.lift f h (mk x) = f x :=
  (rfl)

/-- A function out of $`\mathbb{R}P^{\infty}` agreeing with an antipodal-invariant function on
representatives is its lift. -/
protected theorem lift_unique {α : Sort*} (f : sphere (0 : ℓ^2(ℕ, ℝ)) 1 → α)
    (h : ∀ x, f (-x) = f x) (g : InfiniteRealProjectiveSpace → α) (hg : ∀ x, g (mk x) = f x) :
    g = InfiniteRealProjectiveSpace.lift f h := by
  funext x
  exact InfiniteRealProjectiveSpace.inductionOn x fun y ↦
    (hg y).trans (InfiniteRealProjectiveSpace.lift_mk f h y).symm

/-- The quotient map from the sphere to $`\mathbb{R}P^{\infty}` is a quotient map. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap mk :=
  isQuotientCoveringMap_mk.toIsQuotientMap

/-- The quotient map from the sphere to $`\mathbb{R}P^{\infty}` is continuous. -/
theorem continuous_mk : Continuous mk :=
  isQuotientMap_mk.continuous

/-- The quotient map from the sphere to $`\mathbb{R}P^{\infty}` is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap mk :=
  isQuotientCoveringMap_mk.isOpenQuotientMap

/-- The lift of a continuous antipodal-invariant function is continuous. -/
theorem continuous_lift {α : Type*} [TopologicalSpace α] {f : sphere (0 : ℓ^2(ℕ, ℝ)) 1 → α}
    (h : ∀ x, f (-x) = f x) (hf : Continuous f) :
    Continuous (InfiniteRealProjectiveSpace.lift f h) :=
  isQuotientMap_mk.continuous_iff.2 hf

/-- The lift of an antipodal-invariant function is continuous at the class of every unit vector
at which the function is continuous, because the quotient map is open. -/
theorem continuousAt_lift {α : Type*} [TopologicalSpace α] {f : sphere (0 : ℓ^2(ℕ, ℝ)) 1 → α}
    (h : ∀ x, f (-x) = f x) {x : sphere (0 : ℓ^2(ℕ, ℝ)) 1} (hf : ContinuousAt f x) :
    ContinuousAt (InfiniteRealProjectiveSpace.lift f h) (mk x) :=
  isOpenQuotientMap_mk.continuousAt_comp_iff.1 hf

/-- $`\mathbb{R}P^{\infty}` is path-connected, as a continuous image of the contractible sphere
$`S^{\infty}`. -/
instance instPathConnectedSpace : PathConnectedSpace InfiniteRealProjectiveSpace :=
  mk_surjective.pathConnectedSpace continuous_mk

/-- *$`\mathbb{R}P^{\infty}` is a $`K(\mathbb{Z}/2, 1)`*, with the group
$`\mathbb{Z}^{\times} = \{1, -1\}`: it is the quotient of the contractible sphere $`S^{\infty}` by
the free antipodal action. -/
theorem isEilenbergMacLaneSpaceOne (x : InfiniteRealProjectiveSpace) :
    IsEilenbergMacLaneSpaceOne ℤˣ InfiniteRealProjectiveSpace x := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  exact isQuotientCoveringMap_mk.isEilenbergMacLaneSpaceOne rfl fun _ ↦ inferInstance

/-- *$`\mathbb{R}P^{\infty}` is a $`K(\mathbb{Z}/2, 1)`*, with the group
{lean}`Multiplicative (ZMod 2)`. -/
theorem isEilenbergMacLaneSpaceOne_zmod (x : InfiniteRealProjectiveSpace) :
    IsEilenbergMacLaneSpaceOne (Multiplicative (ZMod 2)) InfiniteRealProjectiveSpace x :=
  (isEilenbergMacLaneSpaceOne x).of_mulEquiv <|
    mulEquivOfPrimeCardEq (p := 2) (by simp [Nat.card_eq_fintype_card])
      (by simp [Nat.card_eq_fintype_card])

/-- *$`H_1(\mathbb{R}P^{\infty}; \mathbb{F}_2)` is nonzero*, for every ring {lean}`k` isomorphic to
{lean}`ZMod 2`. So $`\mathbb{R}P^{\infty}`, a $`K(\mathbb{Z}/2, 1)` whose group $`\mathbb{Z}/2` is
not uniquely two-divisible, does not have the mod-two homology of a point. -/
theorem not_subsingleton_singularHomology_one_zmod_two {k : Type} [CommRing k] (e : k ≃+* ZMod 2) :
    ¬Subsingleton (((singularChains k).obj
      (TopCat.of InfiniteRealProjectiveSpace)).homology 1) :=
  (isEilenbergMacLaneSpaceOne_zmod (mk (Classical.arbitrary _))
    ).not_subsingleton_singularHomology_one_zmod_two e

end InfiniteRealProjectiveSpace

end

end TauCeti
