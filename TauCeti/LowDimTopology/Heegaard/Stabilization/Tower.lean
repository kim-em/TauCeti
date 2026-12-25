/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Summand
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Summand
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilization does not change the graded flavor homologies or the bottoms of their towers

Stabilizing a Heegaard diagram $`D` in a region $`r_0`
({name}`TauCeti.HeegaardRegionSystem.stabilize`) gives a diagram $`D'` whose generators are the
$`x \cup \{x_0\}`, and identifies the flavored homologies $`HF^-(D) \cong HF^-(D')`,
$`HF^\infty(D) \cong HF^\infty(D')` and $`HF^+(D) \cong HF^+(D')`
({module}`TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor`). Let $`\operatorname{gr}'` be a
Maslov grading of the generators of $`D'`, and grade the generators of $`D` by
$`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`, which is a Maslov grading of $`D`
({name}`TauCeti.HeegaardRegionSystem.isMaslovGrading_stabilize_iff`). This file shows that the
identifications respect everything that enters the correction term $`d(Y, s)`.

* *Gradings.* The three identifications have degree zero
  ({forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusHomologyStabilizeEquiv`
  and its two siblings): they are induced by identifications of chain groups of degree zero
  ({name}`TauCeti.InternalGrading.isHomogeneous_homologyEquiv`). So are their inverses
  ({name}`LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff`), so a class has degree $`q` exactly
  when its image does.
* *The map $`HF^\infty \to HF^+`.* The identification of $`HF^+` carries the image of
  $`HF^\infty(D)` onto that of $`HF^\infty(D')`
  ({name}`TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff`, in
  {module}`TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor`).
* *The $`\varepsilon`-classes.* The identification of $`HF^+` intertwines the projections onto the
  summands of corresponding $`\varepsilon`-classes
  ({forward}`TauCeti.HeegaardRegionSystem.plusHomologyProjection_plusHomologyStabilizeEquiv`), so it
  carries the summand $`HF^+(D, c)` onto $`HF^+(D', c')` for the class $`c'` of $`D'` corresponding
  to $`c` ({name}`TauCeti.HeegaardRegionSystem.stabilizeEpsilonClassEquiv`).
* *The towers.* Hence the tower degrees of $`D'` for $`\operatorname{gr}'` are those of $`D`
  ({forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees_stabilize`), and so are the
  tower degrees of each $`\varepsilon`-class
  ({forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_stabilize`). The
  bottoms of the towers depend only on the tower degrees, so they are unchanged
  ({forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_stabilize`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_stabilize`).

For a rational homology sphere, on a diagram whose domain counts agree with the holomorphic
differential, the correction term $`d(Y, s)` is
{name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom)}`epsilonTowerBottom`
minus $`2` for the absolute grading on the generators of the spin^c structure $`s`. The grading
$`\operatorname{gr}'` here is any Maslov grading, and the bottom of a tower shifts with the grading
({name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_add_const`), so the
statements say that stabilization does not change the bottom of the tower once the gradings of the
two diagrams are matched through $`x \mapsto x \cup \{x_0\}`. The absolute normalization of the
gradings is not part of this file.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusHomologyStabilizeEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_infinityHomologyStabilizeEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_plusHomologyStabilizeEquiv`:
  the identifications of $`HF^-`, $`HF^\infty` and $`HF^+` have degree zero.
* {forward}`TauCeti.HeegaardRegionSystem.plusHomologyProjection_plusHomologyStabilizeEquiv`: the
  identification of $`HF^+` intertwines the projections onto the $`\varepsilon`-class summands.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees_stabilize`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_stabilize`: the tower degrees
  and the bottom of the tower are unchanged by stabilization.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_stabilize`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_stabilize`: so are those
  of each $`\varepsilon`-class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §10, Theorems 10.1 and 10.2
  (stabilization invariance of $`HF^-`, $`HF^\infty` and $`HF^+`).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term as the least grading of the image of $`HF^\infty` in $`HF^+`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

/-! ### The projections onto the summands -/

section Homology

variable (hd) [DecidableEq H.EpsilonClass] [DecidableEq (H.stabilize r₀).EpsilonClass]

/-- *The identification of $`HF^+` by stabilization intertwines the projections onto the
summands* of corresponding $`\varepsilon`-classes. -/
@[simp]
theorem plusHomologyProjection_plusHomologyStabilizeEquiv (c : H.EpsilonClass)
    (y : H.plusHomology χ hd) :
    (H.stabilize r₀).plusHomologyProjection (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) (H.plusHomologyStabilizeEquiv r₀ hd y) =
      H.plusHomologyStabilizeEquiv r₀ hd (H.plusHomologyProjection hd c y) := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [plusHomologyStabilizeEquiv_mk, plusHomologyProjection_mk, plusHomologyProjection_mk,
    plusHomologyStabilizeEquiv_mk]
  congr 2
  simp only [stabilizePlusChainEquiv_mk, plusEpsilonProjection_mk,
    ← epsilonProjection_stabilizeChainEquiv]

variable {hd} in
/-- The identification of $`HF^+` by stabilization carries the summand of each $`\varepsilon`-class
onto the summand of the corresponding class of the stabilized diagram. -/
@[simp]
theorem plusHomologyStabilizeEquiv_mem_plusHomologySummand_iff {c : H.EpsilonClass}
    {y : H.plusHomology χ hd} :
    H.plusHomologyStabilizeEquiv r₀ hd y ∈ (H.stabilize r₀).plusHomologySummand
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) ↔
      y ∈ H.plusHomologySummand hd c := by
  rw [mem_plusHomologySummand_iff, mem_plusHomologySummand_iff,
    plusHomologyProjection_plusHomologyStabilizeEquiv,
    (H.plusHomologyStabilizeEquiv r₀ hd).injective.eq_iff]

end Homology

/-! ### Gradings and towers -/

namespace IsMaslovGrading

variable {gr' : (H.stabilize r₀).Generator → ℚ}
  (h' : (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀) gr')

include h'

/-- *The identification of $`HF^-` by stabilization has degree zero*, when the original generators
are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem isHomogeneous_minusHomologyStabilizeEquiv :
    LinearMap.IsHomogeneous (H.minusHomologyStabilizeEquiv r₀ hd).toLinearMap
      (((isMaslovGrading_stabilize_iff r₀).mp h').minusHomologyGrading hd).piece
      (h'.minusHomologyGrading (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece
      0 := by
  have hf := H.isHomogeneous_stabilizeChainEquiv_minusGradedPiece r₀ gr'
  rw [← minusGrading_piece, ← minusGrading_piece] at hf
  rw [minusHomologyStabilizeEquiv_def, minusHomologyGrading_def, minusHomologyGrading_def]
  exact InternalGrading.isHomogeneous_homologyEquiv _ _ _ _ _ _ _ hf

/-- *The identification of $`HF^\infty` by stabilization has degree zero*, when the original
generators are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem isHomogeneous_infinityHomologyStabilizeEquiv :
    LinearMap.IsHomogeneous (H.infinityHomologyStabilizeEquiv r₀ hd).toLinearMap
      (((isMaslovGrading_stabilize_iff r₀).mp h').infinityHomologyGrading hd).piece
      (h'.infinityHomologyGrading (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece
      0 := by
  have hf := H.isHomogeneous_stabilizeChainEquiv_infinityGradedPiece r₀ gr'
  rw [← infinityGrading_piece, ← infinityGrading_piece] at hf
  rw [infinityHomologyStabilizeEquiv_def, infinityHomologyGrading_def, infinityHomologyGrading_def]
  exact InternalGrading.isHomogeneous_homologyEquiv _ _ _ _ _ _ _ (hf.restrictScalars (ZMod 2)[X])

/-- *The identification of $`HF^+` by stabilization has degree zero*, when the original generators
are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem isHomogeneous_plusHomologyStabilizeEquiv :
    LinearMap.IsHomogeneous (H.plusHomologyStabilizeEquiv r₀ hd).toLinearMap
      (((isMaslovGrading_stabilize_iff r₀).mp h').plusHomologyGrading hd).piece
      (h'.plusHomologyGrading (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece 0 := by
  rw [plusHomologyStabilizeEquiv_def, plusHomologyGrading_def, plusHomologyGrading_def]
  exact InternalGrading.isHomogeneous_homologyEquiv _ _ _ _ _ _ _
    (H.isHomogeneous_stabilizePlusChainEquiv r₀ gr')

/-- *Stabilization does not change the tower degrees*: the tower degrees of the stabilized diagram
for a Maslov grading {lean}`gr'` are those of the original diagram for
$`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem towerDegrees_stabilize :
    h'.towerDegrees (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').towerDegrees hd := by
  ext q
  simp only [mem_towerDegrees_iff]
  rw [(H.plusHomologyStabilizeEquiv r₀ hd).surjective.exists]
  simp only [(h'.isHomogeneous_plusHomologyStabilizeEquiv r₀).linearEquiv_mem_piece_iff,
    plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff, ne_eq,
    LinearEquiv.map_eq_zero_iff]

/-- *Stabilization does not change the bottom of the tower*: the bottom of the tower of the
stabilized diagram for a Maslov grading {lean}`gr'` is that of the original diagram for
$`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem towerBottom_stabilize :
    h'.towerBottom (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').towerBottom hd :=
  (towerBottom_eq_of_towerDegrees_eq _ _ (h'.towerDegrees_stabilize r₀).symm).symm

variable [DecidableEq H.EpsilonClass] [DecidableEq (H.stabilize r₀).EpsilonClass]

/-- *Stabilization does not change the tower degrees of an $`\varepsilon`-class*: the tower degrees
of the class of the stabilized diagram corresponding to {lean}`c`, for a Maslov grading {lean}`gr'`,
are those of {lean}`c` for $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem epsilonTowerDegrees_stabilize (c : H.EpsilonClass) :
    h'.epsilonTowerDegrees (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').epsilonTowerDegrees hd c := by
  ext q
  simp only [mem_epsilonTowerDegrees_iff]
  rw [(H.plusHomologyStabilizeEquiv r₀ hd).surjective.exists]
  simp only [(h'.isHomogeneous_plusHomologyStabilizeEquiv r₀).linearEquiv_mem_piece_iff,
    plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff,
    plusHomologyStabilizeEquiv_mem_plusHomologySummand_iff, ne_eq, LinearEquiv.map_eq_zero_iff]

/-- *Stabilization does not change the bottom of the tower of an $`\varepsilon`-class*: the bottom
of the tower of the class of the stabilized diagram corresponding to {lean}`c`, for a Maslov grading
{lean}`gr'`, is that of {lean}`c` for $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem epsilonTowerBottom_stabilize (c : H.EpsilonClass) :
    h'.epsilonTowerBottom (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.stabilizeEpsilonClassEquiv r₀ c) =
      ((isMaslovGrading_stabilize_iff r₀).mp h').epsilonTowerBottom hd c :=
  (epsilonTowerBottom_eq_of_epsilonTowerDegrees_eq _ _
    (h'.epsilonTowerDegrees_stabilize r₀ c).symm).symm

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
