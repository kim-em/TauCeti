/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AddBasepoint.Summand
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Basic
public import TauCeti.LowDimTopology.Heegaard.MapRegion.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.PointStabilization
import scripts.DocRoles

set_option doc.verso true

/-!
# The connected sum with $`S^1 \times S^2` does not change curve homology or the
$`\varepsilon`-classes

The connected sum of a pointed Heegaard diagram of $`Y` with the genus-one diagram of
$`S^1 \times S^2`, taken in a region $`R_0`
({name}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphere`), draws a small $`\alpha`-circle and a
small $`\beta`-circle in $`R_0`, meeting in two new points, and joins the lens enclosed by both
circles to the rest of $`R_0` by a tube. On the incidence data it is the diagram with a basepoint
added in $`R_0` ({name}`TauCeti.HeegaardRegionSystem.addBasepoint`), relabelled so that the lens
becomes part of $`R_0`. Its generators are the pairs $`(x, k)` of a generator $`x` of the original
diagram and a new point $`k`. This file shows that the classes $`\varepsilon((x, i), (y, j))` of the
connected sum are the classes $`\varepsilon(x, y)` of the original diagram, in the same group.

*Curve homology.* The only domain of the diagram with an added basepoint that is not a domain of the
connected sum, up to domains of the connected sum, is the lens $`L`. The lens and the
$`\alpha`-crescent $`C_{\alpha}` together form the disc bounded by the new $`\alpha`-circle, so the
boundary of $`L` is the new $`\alpha`-circle minus the boundary of the bigon $`C_{\alpha}`, a
relation of the connected sum. Hence every boundary of a domain of the diagram with an added
basepoint is a relation of the connected sum
({forward}`TauCeti.HeegaardRegionSystem.domainBoundary_mem_arcRelations_sumCircleTimesSphere`), and
the two systems have the same curve homology. Composing the identification for adding a basepoint
({name}`TauCeti.HeegaardRegionSystem.addBasepointCurveHomologyEquiv`) with this one gives
{forward}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv`. Geometrically, the
meridian of the tube is isotopic to the new $`\alpha`-circle, which bounds a compressing disc in
$`Y \# (S^1 \times S^2)`. The group is the image of $`H_1(\alpha \cup \beta)` in
$`H_1(Y \# (S^1 \times S^2); \mathbb{Z})`, which misses the class of the $`S^1`-factor, since that
factor runs once through the tube.

*The classes $`\varepsilon`.* The identification carries $`\varepsilon(x, y)` to
$`\varepsilon((x, i), (y, j))`, whatever the new points $`i` and $`j`
({forward}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv_epsilon`). So the
generators $`(x, i)` and $`(y, j)` of the connected sum lie in the same $`\varepsilon`-class exactly
when $`x` and $`y` do
({forward}`TauCeti.HeegaardRegionSystem.epsilonClass_sumCircleTimesSphere_eq_iff`), and the two
diagrams have the same $`\varepsilon`-classes, with the same differences
({forward}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereEpsilonClassEquiv`). On actual diagrams
the $`\varepsilon`-classes are the spin^c structures represented by generators, and this is the
incidence-level form of the fact that every generator of the connected sum represents a spin^c
structure $`s \# s_0`, with $`s_0` the torsion spin^c structure of $`S^1 \times S^2`.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv`: the identification
  of the curve homology of the original diagram with that of the connected sum.
* {forward}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereEpsilonClassEquiv`: the identification
  of their $`\varepsilon`-classes.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.domainBoundary_mem_arcRelations_sumCircleTimesSphere`: the
  boundary of every domain of the diagram with an added basepoint is a relation of the connected
  sum.
* {forward}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv_epsilon`: the
  identification carries $`\varepsilon(x, y)` to $`\varepsilon((x, i), (y, j))`.
* {forward}`TauCeti.HeegaardRegionSystem.epsilonClass_sumCircleTimesSphere_eq_iff`: $`(x, i)` and
  $`(y, j)` lie in the same $`\varepsilon`-class exactly when $`x` and $`y` do.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes $`\varepsilon(x, y)`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. *159* (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §6 (the connected sum formula).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region)

/-- *Every boundary of a domain of the diagram with an added basepoint is a relation of the
connected sum with $`S^1 \times S^2`.* A domain differs from the pullback of a domain of the
connected sum by a multiple of the lens, and the lens together with the $`\alpha`-crescent is the
disc bounded by the new $`\alpha`-circle, so the boundary of the lens is the new $`\alpha`-circle
minus the boundary of the $`\alpha`-crescent, which is a domain of the connected sum. -/
theorem domainBoundary_mem_arcRelations_sumCircleTimesSphere (D : Region ⊕ Fin 3 → ℤ) :
    (H.addBasepoint r₀).domainBoundary D ∈ (H.sumCircleTimesSphere r₀).arcRelations := by
  classical
  -- the domain of the connected sum agreeing with `D` away from the lens
  set D' : Region ⊕ Fin 2 → ℤ := Sum.elim (D ∘ Sum.inl) ![D (Sum.inr 0), D (Sum.inr 1)]
  -- the `α`-crescent and the lens: the disc bounded by the new `α`-circle
  set A := (H.addBasepoint r₀).alphaComponentDomain (Sum.inr 2)
  have hA : (H.addBasepoint r₀).domainBoundary A ∈ (H.addBasepoint r₀).curveCycles :=
    mem_curveCycles_iff.mpr ⟨by simp [A], by simp [A]⟩
  -- the `α`-crescent is a domain of the connected sum
  have hC : (Pi.single (Sum.inr 0) 1 : Region ⊕ Fin 3 → ℤ) =
      (Pi.single (Sum.inr 0) 1 : Region ⊕ Fin 2 → ℤ) ∘ sumCircleTimesSphereRegion r₀ := by
    funext r
    rcases r with r | k
    · simp
    · fin_cases k <;> simp
  have hD : D = D' ∘ sumCircleTimesSphereRegion r₀ + (D (Sum.inr 2) - D (Sum.inl r₀)) •
      (A - (Pi.single (Sum.inr 0) 1 : Region ⊕ Fin 2 → ℤ) ∘ sumCircleTimesSphereRegion r₀) := by
    rw [← hC]
    funext r
    rcases r with r | k
    · simp [D', A, alphaComponentDomain_addBasepoint_lens]
    · fin_cases k <;> simp [D', A, alphaComponentDomain_addBasepoint_lens]
  have hrel (E : Region ⊕ Fin 2 → ℤ) : (H.addBasepoint r₀).domainBoundary
      (E ∘ sumCircleTimesSphereRegion r₀) ∈ (H.sumCircleTimesSphere r₀).arcRelations := by
    rw [← domainBoundary_mapRegion]
    exact (H.sumCircleTimesSphere r₀).domainBoundary_mem_arcRelations E
  have hArel : (H.addBasepoint r₀).domainBoundary A ∈ (H.sumCircleTimesSphere r₀).arcRelations :=
    (H.sumCircleTimesSphere r₀).curveCycles_le_arcRelations (by rwa [curveCycles_mapRegion])
  rw [hD, map_add, map_zsmul, map_sub]
  exact add_mem (hrel D') (zsmul_mem (sub_mem hArel (hrel _)) _)

/-- *The connected sum with $`S^1 \times S^2` does not change curve homology.* Extension by zero on
the new circles identifies the curve homology of the original diagram with that of the diagram with
an added basepoint, which the identity of $`1`-chains identifies with that of the connected sum. -/
noncomputable def sumCircleTimesSphereCurveHomologyEquiv :
    H.CurveHomology ≃+ (H.sumCircleTimesSphere r₀).CurveHomology :=
  (H.addBasepointCurveHomologyEquiv r₀).trans
    ((H.addBasepoint r₀).mapRegionCurveHomologyEquiv _ _
      (H.domainBoundary_mem_arcRelations_sumCircleTimesSphere r₀))

/-- The identification sends the class of a cycle of the original diagram to the class of its
extension by zero on the new circles. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_mk (c : H.arcCycles) :
    H.sumCircleTimesSphereCurveHomologyEquiv r₀ (CurveHomology.mk H c) =
      CurveHomology.mk _ ⟨inlChain c,
        by simpa using (H.inlChain_mem_arcCycles_addBasepoint_iff (r₀ := r₀)).mpr c.property⟩ := by
  rw [sumCircleTimesSphereCurveHomologyEquiv, AddEquiv.trans_apply,
    addBasepointCurveHomologyEquiv_mk, mapRegionCurveHomologyEquiv_mk]

/-- The identification sends $`\varepsilon(x, y)` to $`\varepsilon((x, i), (y, j))`, for any new
points {lean}`i` and {lean}`j`. -/
theorem sumCircleTimesSphereCurveHomologyEquiv_epsilon (x y : H.Generator) (i j : Fin 2) :
    H.sumCircleTimesSphereCurveHomologyEquiv r₀ (H.epsilon x y) =
      (H.sumCircleTimesSphere r₀).epsilon (H.addBasepointGenerator r₀ x i)
        (H.addBasepointGenerator r₀ y j) := by
  rw [sumCircleTimesSphereCurveHomologyEquiv, AddEquiv.trans_apply,
    ← epsilon_addBasepointGenerator _ _ x y i j, mapRegionCurveHomologyEquiv_epsilon]

/-- The identification sends $`\varepsilon(x, y)` to $`\varepsilon((x, 0), (y, 0))`. This is the
case $`i = j = 0` of {name}`sumCircleTimesSphereCurveHomologyEquiv_epsilon`, stated for
{tactic}`simp`. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_epsilon_zero (x y : H.Generator) :
    H.sumCircleTimesSphereCurveHomologyEquiv r₀ (H.epsilon x y) =
      (H.sumCircleTimesSphere r₀).epsilon (H.addBasepointGenerator r₀ x 0)
        (H.addBasepointGenerator r₀ y 0) :=
  H.sumCircleTimesSphereCurveHomologyEquiv_epsilon r₀ x y 0 0

/-- The inverse identification sends the class of a cycle of the connected sum to the class of its
restriction to the old arcs. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_symm_mk
    (e : (H.sumCircleTimesSphere r₀).arcCycles) :
    (H.sumCircleTimesSphereCurveHomologyEquiv r₀).symm (CurveHomology.mk _ e) =
      CurveHomology.mk H
        ⟨(e.val.1 ∘ Sum.inl, e.val.2 ∘ Sum.inl),
          H.comp_inl_mem_arcCycles_of_mem_arcCycles_addBasepoint (r₀ := r₀)
            (by simpa using e.property)⟩ := by
  rw [sumCircleTimesSphereCurveHomologyEquiv, AddEquiv.symm_trans_apply,
    mapRegionCurveHomologyEquiv_symm_mk, addBasepointCurveHomologyEquiv_symm_mk]

/-- *The connected sum with $`S^1 \times S^2` transports the classes $`\varepsilon`*: the inverse
identification sends $`\varepsilon((x, i), (y, j))` to $`\varepsilon(x, y)`, whatever the new points
{lean}`i` and {lean}`j`. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_symm_epsilon (x y : H.Generator) (i j : Fin 2) :
    (H.sumCircleTimesSphereCurveHomologyEquiv r₀).symm
        ((H.sumCircleTimesSphere r₀).epsilon (H.addBasepointGenerator r₀ x i)
          (H.addBasepointGenerator r₀ y j)) =
      H.epsilon x y := by
  rw [AddEquiv.symm_apply_eq, sumCircleTimesSphereCurveHomologyEquiv_epsilon]

/-- The generators $`(x, i)` and $`(y, j)` of the connected sum with $`S^1 \times S^2` lie in the
same $`\varepsilon`-class exactly when {lean}`x` and {lean}`y` lie in the same $`\varepsilon`-class,
whatever the new points {lean}`i` and {lean}`j`. -/
@[simp]
theorem epsilonClass_sumCircleTimesSphere_eq_iff {x y : H.Generator} {i j : Fin 2} :
    (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x i) =
        (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ y j) ↔
      H.epsilonClass x = H.epsilonClass y := by
  rw [epsilonClass_mapRegion_eq_iff (H.domainBoundary_mem_arcRelations_sumCircleTimesSphere r₀),
    epsilonClass_addBasepointGenerator_eq_iff]

/-- The identification of the $`\varepsilon`-classes of the original diagram with those of the
connected sum with $`S^1 \times S^2`, sending the class of $`x` to the common class of $`(x, 0)` and
$`(x, 1)`. -/
noncomputable def sumCircleTimesSphereEpsilonClassEquiv :
    H.EpsilonClass ≃ (H.sumCircleTimesSphere r₀).EpsilonClass :=
  (H.addBasepointEpsilonClassEquiv r₀).trans
    ((H.addBasepoint r₀).mapRegionEpsilonClassEquiv _ _
      (H.domainBoundary_mem_arcRelations_sumCircleTimesSphere r₀))

/-- The identification sends the class of {lean}`x` to the class of $`(x, k)`, for either new point
{lean}`k`. -/
theorem sumCircleTimesSphereEpsilonClassEquiv_epsilonClass (x : H.Generator) (k : Fin 2) :
    H.sumCircleTimesSphereEpsilonClassEquiv r₀ (H.epsilonClass x) =
      (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x k) := by
  rw [sumCircleTimesSphereEpsilonClassEquiv, Equiv.trans_apply,
    addBasepointEpsilonClassEquiv_epsilonClass _ _ x k, mapRegionEpsilonClassEquiv_epsilonClass]

/-- The identification sends the class of {lean}`x` to the class of $`(x, 0)`. This is the case
$`k = 0` of {name}`sumCircleTimesSphereEpsilonClassEquiv_epsilonClass`, stated for {tactic}`simp`.
-/
@[simp]
theorem sumCircleTimesSphereEpsilonClassEquiv_epsilonClass_zero (x : H.Generator) :
    H.sumCircleTimesSphereEpsilonClassEquiv r₀ (H.epsilonClass x) =
      (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x 0) :=
  H.sumCircleTimesSphereEpsilonClassEquiv_epsilonClass r₀ x 0

/-- The inverse identification sends the class of $`(x, k)` to the class of {lean}`x`, for either
new point {lean}`k`. -/
@[simp]
theorem sumCircleTimesSphereEpsilonClassEquiv_symm_epsilonClass (x : H.Generator) (k : Fin 2) :
    (H.sumCircleTimesSphereEpsilonClassEquiv r₀).symm
        ((H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x k)) =
      H.epsilonClass x := by
  rw [Equiv.symm_apply_eq, sumCircleTimesSphereEpsilonClassEquiv_epsilonClass]

/-- *The connected sum with $`S^1 \times S^2` transports the differences of $`\varepsilon`-classes*:
the difference of the images of two $`\varepsilon`-classes is the image of their difference. -/
@[simp]
theorem EpsilonClass.epsilon_sumCircleTimesSphereEpsilonClassEquiv (c d : H.EpsilonClass) :
    EpsilonClass.epsilon _ (H.sumCircleTimesSphereEpsilonClassEquiv r₀ c)
        (H.sumCircleTimesSphereEpsilonClassEquiv r₀ d) =
      H.sumCircleTimesSphereCurveHomologyEquiv r₀ (EpsilonClass.epsilon H c d) := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y => simp

end HeegaardRegionSystem

end TauCeti
