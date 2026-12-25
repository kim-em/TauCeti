/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HatDifferential
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of curves on the combinatorial hat complex

Ozsváth and Szabó let the first homology of a three-manifold act on its Floer homology. A closed
curve $`\gamma` on the Heegaard surface, in general position with respect to the $`\alpha`-curves,
gives the map $`A_{\gamma}` of the hat chain group whose coefficient from $`x` to $`y` counts the
disks from $`x` to $`y` of Maslov index one avoiding the basepoints, each weighted by the
intersection number $`a(\gamma, D) = \gamma \cdot \partial_{\alpha} D` of $`\gamma` with the part
$`\partial_{\alpha} D` of the boundary of its domain $`D` on the $`\alpha`-curves. On homology
$`A_{\gamma}` depends only on the class of $`\gamma` in $`H_1(Y)`, it squares to zero, and these
maps make $`\widehat{HF}(Y)` a module over the exterior algebra of $`H_1(Y) / \operatorname{Tors}`.

This file defines the combinatorial count, on the incidence data
{name}`TauCeti.HeegaardRegionSystem`, with coefficients modulo two. Modulo two, the curve enters
only through its weight $`\zeta : \operatorname{Point} \to \mathbb{Z}/2`, the number modulo two of
times it crosses the $`\alpha`-arc starting at each intersection point. The pairing
{forward_lean}`TauCeti.HeegaardRegionSystem.alphaPairing H ζ D` is then the sum over the
$`\alpha`-arcs of $`\zeta` times the coefficient of $`\partial_{\alpha} D`
({name}`TauCeti.HeegaardRegionSystem.alphaBoundary`), and the coefficient
{forward_lean}`TauCeti.HeegaardRegionSystem.hatCurveCoefficient H χ ζ x y` is its sum over the
domains counted by the hat differential ({name}`TauCeti.HeegaardRegionSystem.hatDomains`), so
that the hat differential counts the same domains with weight one. The map
{forward_lean}`TauCeti.HeegaardRegionSystem.hatCurveAction H χ ζ` is the linear map on the hat
chain group with these coefficients. When the diagram is weakly
admissible only finitely many domains are counted, and the action is additive in the weight
({forward}`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_add`).

As for the hat differential, these are counts of domains rather than of holomorphic disks, and the
weights are arbitrary functions on the $`\alpha`-arcs: which weights come from closed curves, that
the action is a chain map, and that on homology it depends only on the homology class of the curve,
are not proved here. In the diagrams of $`\#^k (S^1 \times S^2)` the hat differential vanishes, and
the action is computed in
{module -checked}`TauCeti.LowDimTopology.Heegaard.ConnectedSum.DualCurveAction`.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.alphaPairing`: the intersection number modulo two of a
  curve with the $`\alpha`-part of the boundary of a domain.
* {forward}`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`: the weighted count of the domains
  counted by the hat differential.
* {forward}`TauCeti.HeegaardRegionSystem.hatCurveAction`: the linear map on the hat chain group with
  these coefficients.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.hatCurveAction_single_apply`: the matrix coefficients of
  the action.
* {forward}`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_add`: in a weakly
  admissible diagram the action is additive in the weight.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2.5 (the action of
  $`H_1(Y; \mathbb{Z}) / \operatorname{Tors}` on the Floer homologies).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [Fintype Point]

section Pairing

variable (H) in
/-- The intersection number, modulo two, of a curve with the part $`\partial_{\alpha} D` of the
boundary of a domain $`D` on the $`\alpha`-curves, when the curve crosses the $`\alpha`-arc starting
at $`p` a number of times congruent to $`\zeta p` modulo two: the sum over the $`\alpha`-arcs of
{lean}`ζ` times the coefficient of $`\partial_{\alpha} D`
({name}`TauCeti.HeegaardRegionSystem.alphaBoundary`). -/
def alphaPairing (ζ : Point → ZMod 2) : (Region → ℤ) →+ ZMod 2 where
  toFun D := ∑ p, ζ p * (H.alphaBoundary D p : ZMod 2)
  map_zero' := by simp
  map_add' D E := by
    simp only [map_add, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

@[simp]
theorem alphaPairing_apply (ζ : Point → ZMod 2) (D : Region → ℤ) :
    H.alphaPairing ζ D = ∑ p, ζ p * (H.alphaBoundary D p : ZMod 2) :=
  (rfl)

/-- The pairing with the zero weight vanishes. -/
theorem alphaPairing_zero (D : Region → ℤ) : H.alphaPairing 0 D = 0 := by
  simp

/-- The pairing is additive in the weight. -/
theorem alphaPairing_add (ζ ζ' : Point → ZMod 2) (D : Region → ℤ) :
    H.alphaPairing (ζ + ζ') D = H.alphaPairing ζ D + H.alphaPairing ζ' D := by
  simp [add_mul, Finset.sum_add_distrib]

end Pairing

variable [DecidableEq Region] [Fintype Region]

section Coefficient

variable (H) in
/-- The coefficient of the generator {lean}`y` in the action of a curve with weight {lean}`ζ` on the
generator {lean}`x`: the sum, over the domains counted by the hat differential from {lean}`x` to
{lean}`y` ({name}`TauCeti.HeegaardRegionSystem.hatDomains`), of their intersection numbers modulo
two with the curve ({name}`TauCeti.HeegaardRegionSystem.alphaPairing`). This is meaningful when only
finitely many domains are counted, for instance in a weakly admissible diagram
({name}`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.finite_hatDomains`). -/
noncomputable def hatCurveCoefficient (χ : Region → ℤ) (ζ : Point → ZMod 2)
    (x y : H.Generator) : ZMod 2 :=
  ∑ᶠ D ∈ H.hatDomains χ x y, H.alphaPairing ζ D

variable {χ : Region → ℤ} {ζ ζ' : Point → ZMod 2} {x y : H.Generator}

theorem hatCurveCoefficient_def :
    H.hatCurveCoefficient χ ζ x y = ∑ᶠ D ∈ H.hatDomains χ x y, H.alphaPairing ζ D :=
  (rfl)

/-- When only finitely many domains are counted, the coefficient is a finite sum over them. -/
theorem hatCurveCoefficient_eq_sum (h : (H.hatDomains χ x y).Finite) :
    H.hatCurveCoefficient χ ζ x y = ∑ D ∈ h.toFinset, H.alphaPairing ζ D :=
  finsum_mem_eq_finite_toFinset_sum _ h

/-- The action has coefficient zero from {lean}`x` to {lean}`y` when no domain from {lean}`x` to
{lean}`y` is counted. -/
theorem hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty (h : H.hatDomains χ x y = ∅) :
    H.hatCurveCoefficient χ ζ x y = 0 := by
  rw [hatCurveCoefficient_def, h, finsum_mem_empty]

/-- The zero weight acts with zero coefficients. -/
@[simp]
theorem hatCurveCoefficient_zero : H.hatCurveCoefficient χ 0 x y = 0 := by
  simp [hatCurveCoefficient_def]

/-- In a weakly admissible diagram the coefficients are additive in the weight. -/
theorem WeaklyAdmissible.hatCurveCoefficient_add (hW : H.WeaklyAdmissible) :
    H.hatCurveCoefficient χ (ζ + ζ') x y =
      H.hatCurveCoefficient χ ζ x y + H.hatCurveCoefficient χ ζ' x y := by
  simp only [hatCurveCoefficient_eq_sum (hW.finite_hatDomains χ x y), alphaPairing_add,
    Finset.sum_add_distrib]

end Coefficient

section Action

variable (H) in
/-- The action of a curve with weight {lean}`ζ` on the hat chain group: the {lean}`ZMod 2`-linear
endomorphism of the free module on generators whose coefficient from $`x` to $`y` is the count of
the domains counted by the hat differential, weighted by their intersection numbers with the curve
({name}`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`). -/
noncomputable def hatCurveAction (χ : Region → ℤ) (ζ : Point → ZMod 2) :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    Finsupp.equivFunOnFinite.symm (H.hatCurveCoefficient χ ζ x)

variable {χ : Region → ℤ} {ζ ζ' : Point → ZMod 2}

/-- The action of a curve is the linear map on the free module on generators with matrix
coefficients {name}`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`. -/
theorem hatCurveAction_def :
    H.hatCurveAction χ ζ = Finsupp.linearCombination (ZMod 2) fun x =>
      Finsupp.equivFunOnFinite.symm (H.hatCurveCoefficient χ ζ x) :=
  (rfl)

/-- The matrix coefficients of the action of a curve are the weighted counts
{name}`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`. -/
@[simp]
theorem hatCurveAction_single_apply (x y : H.Generator) (a : ZMod 2) :
    H.hatCurveAction χ ζ (Finsupp.single x a) y = a * H.hatCurveCoefficient χ ζ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of {lean}`y` in the action of a curve on a chain {lean}`c`. -/
theorem hatCurveAction_apply (c : H.Generator →₀ ZMod 2) (y : H.Generator) :
    H.hatCurveAction χ ζ c y = c.sum fun x a => a * H.hatCurveCoefficient χ ζ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- The action of a curve vanishes exactly when all of its coefficients do. -/
theorem hatCurveAction_eq_zero_iff :
    H.hatCurveAction χ ζ = 0 ↔ ∀ x y, H.hatCurveCoefficient χ ζ x y = 0 :=
  Finsupp.linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- The zero weight acts by zero. -/
@[simp]
theorem hatCurveAction_zero : H.hatCurveAction χ 0 = 0 :=
  hatCurveAction_eq_zero_iff.mpr fun _ _ => hatCurveCoefficient_zero

/-- In a weakly admissible diagram the action is additive in the weight. -/
theorem WeaklyAdmissible.hatCurveAction_add (hW : H.WeaklyAdmissible) :
    H.hatCurveAction χ (ζ + ζ') = H.hatCurveAction χ ζ + H.hatCurveAction χ ζ' := by
  ext x y
  simp [hW.hatCurveCoefficient_add]

end Action

end HeegaardRegionSystem

end TauCeti
