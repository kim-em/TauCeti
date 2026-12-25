/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Homology
public import TauCeti.LowDimTopology.Heegaard.Grading
public import TauCeti.LowDimTopology.Heegaard.Stabilization
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilization of the flavored complexes and of the Maslov gradings

Stabilizing a Heegaard diagram in a region $`r_0` ({name}`TauCeti.HeegaardRegionSystem.stabilize`)
replaces each generator $`x` by $`x \cup \{x_0\}`, where $`x_0` is the single intersection point of
the new curves, and changes neither the domains between generators nor their Maslov indices nor
their multiplicities at the basepoints. The file
{module}`TauCeti.LowDimTopology.Heegaard.Stabilization` draws the consequence for the hat complex.
This file draws it for the other flavors and for the gradings.

* *The flavored complexes.* The domains counted by the minus differential are those of the original
  diagram ({forward}`TauCeti.HeegaardRegionSystem.minusDomains_stabilize`), and so are its
  coefficients ({forward}`TauCeti.HeegaardRegionSystem.minusCoefficient_stabilize`). So the
  identification $`x \mapsto x \cup \{x_0\}` of chain groups
  ({name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`), with coefficients
  $`\operatorname{ZMod}(2)[X]` for $`CF^-` and $`\operatorname{ZMod}(2)[T;T^{-1}]` for $`CF^\infty`,
  intertwines the minus and the infinity differentials. The second carries
  $`CF^- \subseteq CF^\infty` onto its counterpart
  ({forward}`TauCeti.HeegaardRegionSystem.map_minusLattice_stabilizeChainEquiv`), so it descends to
  an identification of $`CF^+ = CF^\infty / CF^-`
  ({forward}`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv`) intertwining the plus
  differentials. When the minus differential squares to zero, these identifications induce
  isomorphisms $`HF^-(D) \cong HF^-(D')`, $`HF^\infty(D) \cong HF^\infty(D')` and
  $`HF^+(D) \cong HF^+(D')` of $`\operatorname{ZMod}(2)[X]`-modules, with $`X` acting as $`U`, for
  the stabilized diagram $`D'` ({forward}`TauCeti.HeegaardRegionSystem.minusHomologyStabilizeEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityHomologyStabilizeEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv`). The identifications of
  $`HF^\infty` and $`HF^+` commute with the maps $`HF^\infty \to HF^+` of the two diagrams
  ({forward}`TauCeti.HeegaardRegionSystem.infinityToPlus_infinityHomologyStabilizeEquiv`), so the
  identification of $`HF^+` carries the image of $`HF^\infty(D)` onto that of $`HF^\infty(D')`
  ({forward}`TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff`).
* *The Maslov gradings.* A grading $`\operatorname{gr}'` of the generators of the stabilized diagram
  is a Maslov grading, or a Maslov grading modulo a subgroup $`\Lambda` of $`\mathbb{Q}`, exactly
  when $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})` is one for the original diagram
  ({forward}`TauCeti.HeegaardRegionSystem.isMaslovGradingMod_stabilize_iff`,
  {forward}`TauCeti.HeegaardRegionSystem.isMaslovGrading_stabilize_iff`). So the Maslov gradings of
  the two diagrams correspond under $`x \mapsto x \cup \{x_0\}`, and the stabilized diagram carries
  one exactly when the original diagram does.
* *The identifications have degree zero.* For any grading $`\operatorname{gr}'` of the generators of
  the stabilized diagram, the identifications of the chain groups of the four flavors have degree
  zero when the original chain groups are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`
  ({forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeChainEquiv_hatGrading` and its
  three siblings).

This is the combinatorial content of the stabilization invariance of all four flavors of Heegaard
Floer homology, together with the transported gradings.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv`: the identification of the chain
  group of $`CF^+` with that of the stabilized diagram.
* {forward}`TauCeti.HeegaardRegionSystem.minusHomologyStabilizeEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityHomologyStabilizeEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv`: the induced isomorphisms of
  homology.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.minusDifferential_comp_stabilizeChainEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityDifferential_comp_stabilizeChainEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.plusDifferential_comp_stabilizePlusChainEquiv`: the
  identifications intertwine the differentials.
* {forward}`TauCeti.HeegaardRegionSystem.infinityToPlus_infinityHomologyStabilizeEquiv`: the
  identifications of $`HF^\infty` and $`HF^+` commute with $`HF^\infty \to HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.isMaslovGradingMod_stabilize_iff`,
  {forward}`TauCeti.HeegaardRegionSystem.isMaslovGrading_stabilize_iff`: the Maslov gradings of the
  stabilized diagram.
* {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeChainEquiv_hatGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeChainEquiv_minusGradedPiece`,
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizeChainEquiv_infinityGradedPiece`,
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_stabilizePlusChainEquiv`: the identifications
  have degree zero.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §10, Theorems 10.1 and 10.2
  (stabilization invariance of $`HF^-`, $`HF^\infty` and $`HF^+`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### The minus coefficients -/

section Coefficient

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (r₀ : Region) {χ : Region → ℤ}

/-- The domains counted by the minus differential of the stabilized diagram from $`x \cup \{x_0\}`
to $`y \cup \{x_0\}` are those of the original diagram from {lean}`x` to {lean}`y`. -/
@[simp]
theorem minusDomains_stabilize (x y : H.Generator) :
    (H.stabilize r₀).minusDomains (stabilizeEuler χ r₀) (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.minusDomains χ x y := by
  ext D
  simp only [mem_minusDomains_iff, isDomainBetween_stabilize_iff, maslovIndex_stabilize]

/-- The coefficients of the minus differential of the stabilized diagram are those of the original
diagram. -/
@[simp]
theorem minusCoefficient_stabilize [Fintype Basepoint] (x y : H.Generator) :
    (H.stabilize r₀).minusCoefficient (stabilizeEuler χ r₀) (H.stabilizeGenerator r₀ x)
        (H.stabilizeGenerator r₀ y) = H.minusCoefficient χ x y := by
  rw [minusCoefficient_def, minusCoefficient_def, minusDomains_stabilize, stabilize_basepoint]

end Coefficient

/-! ### The chain groups -/

section Chain

variable (r₀ : Region)

/-- The identification of $`CF^\infty` carries the chains with polynomial coefficients, $`CF^-`,
onto those of the stabilized diagram. -/
theorem map_minusLattice_stabilizeChainEquiv :
    (H.minusLattice (ZMod 2)).map
        ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X]).toLinearMap =
      (H.stabilize r₀).minusLattice (ZMod 2) := by
  ext c
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_minusLattice_iff]
  rw [← (H.stabilizeGeneratorEquiv r₀).forall_congr_right]
  simp

/-- The identification of the chain group of $`CF^+ = CF^\infty / CF^-` of the original diagram with
that of the stabilized diagram, induced by that of $`CF^\infty`. -/
noncomputable def stabilizePlusChainEquiv :
    ((H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice (ZMod 2)) ≃ₗ[(ZMod 2)[X]]
      ((H.stabilize r₀).Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ (H.stabilize r₀).minusLattice (ZMod 2) :=
  Submodule.Quotient.equiv _ _
    ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X])
    (H.map_minusLattice_stabilizeChainEquiv r₀)

/-- The identification of $`CF^+` sends the class of a chain of $`CF^\infty` to the class of its
image. -/
@[simp]
theorem stabilizePlusChainEquiv_mk (c : H.Generator →₀ (ZMod 2)[T;T⁻¹]) :
    H.stabilizePlusChainEquiv r₀ (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀ c) := by
  simp [stabilizePlusChainEquiv]

end Chain

/-! ### The differentials and the homology -/

section Differential

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ}

/-- Stabilization does not change the minus complex: under
{name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with coefficients {lean}`(ZMod 2)[X]` the
minus differential of the stabilized diagram is that of the original diagram. -/
theorem minusDifferential_comp_stabilizeChainEquiv :
    (H.stabilize r₀).minusDifferential (stabilizeEuler χ r₀) ∘ₗ
        (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap =
      (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap ∘ₗ H.minusDifferential χ := by
  ext x g
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
  simp

/-- Stabilization does not change the infinity complex: under
{name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with coefficients {lean}`(ZMod 2)[T;T⁻¹]`
the infinity differential of the stabilized diagram is that of the original diagram. -/
theorem infinityDifferential_comp_stabilizeChainEquiv :
    (H.stabilize r₀).infinityDifferential (stabilizeEuler χ r₀) ∘ₗ
        (H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).toLinearMap =
      (H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).toLinearMap ∘ₗ H.infinityDifferential χ := by
  ext x g
  obtain ⟨y, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
  simp

/-- Stabilization does not change the plus complex: under
{name}`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv` the plus differential of the stabilized
diagram is that of the original diagram. -/
theorem plusDifferential_comp_stabilizePlusChainEquiv :
    (H.stabilize r₀).plusDifferential (stabilizeEuler χ r₀) ∘ₗ
        (H.stabilizePlusChainEquiv r₀).toLinearMap =
      (H.stabilizePlusChainEquiv r₀).toLinearMap ∘ₗ H.plusDifferential χ := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  have h := congr($(H.infinityDifferential_comp_stabilizeChainEquiv (χ := χ) r₀) c)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap] at h
  simp [h]

/-- The minus differential of a stabilized diagram squares to zero when that of the original one
does. -/
theorem minusDifferential_stabilize_comp_self_eq_zero
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    (H.stabilize r₀).minusDifferential (stabilizeEuler χ r₀) ∘ₗ
      (H.stabilize r₀).minusDifferential (stabilizeEuler χ r₀) = 0 := by
  rw [((H.stabilizeChainEquiv (ZMod 2)[X] r₀).eq_conjRingEquiv_apply_iff
    (H.minusDifferential χ)).mpr (H.minusDifferential_comp_stabilizeChainEquiv r₀)]
  exact (H.stabilizeChainEquiv (ZMod 2)[X] r₀).conjRingEquiv_apply_comp_self hd

/-- *Stabilization does not change $`HF^-`*: the identification of chain groups
{name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with coefficients {lean}`(ZMod 2)[X]`
induces an isomorphism of {lean}`(ZMod 2)[X]`-modules $`HF^-(D) \cong HF^-(D')` for the stabilized
diagram $`D'`. -/
noncomputable def minusHomologyStabilizeEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.minusHomology χ hd ≃ₗ[(ZMod 2)[X]]
      (H.stabilize r₀).minusHomology (stabilizeEuler χ r₀)
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) :=
  (H.stabilizeChainEquiv (ZMod 2)[X] r₀).homologyEquiv hd _
    (H.minusDifferential_comp_stabilizeChainEquiv r₀).symm

/-- {name}`TauCeti.HeegaardRegionSystem.minusHomologyStabilizeEquiv` is the map induced on homology
by {name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`. -/
theorem minusHomologyStabilizeEquiv_def
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.minusHomologyStabilizeEquiv r₀ hd =
      (H.stabilizeChainEquiv (ZMod 2)[X] r₀).homologyEquiv hd
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.minusDifferential_comp_stabilizeChainEquiv r₀).symm :=
  (rfl)

/-- {name}`TauCeti.HeegaardRegionSystem.minusHomologyStabilizeEquiv` sends the class of a cycle
{lean}`z` to the class of its image {name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with
coefficients {lean}`(ZMod 2)[X]` at {lean}`r₀`, applied to {lean}`z`. -/
@[simp]
theorem minusHomologyStabilizeEquiv_mk (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker (H.minusDifferential χ)) :
    H.minusHomologyStabilizeEquiv r₀ hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.stabilizeChainEquiv (ZMod 2)[X] r₀ z,
        LinearMap.map_mem_ker_of_comp_eq (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap
          (H.minusDifferential_comp_stabilizeChainEquiv r₀).symm z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

/-- The identification of $`CF^\infty`, as a {lean}`(ZMod 2)[X]`-linear map, intertwines the
infinity differentials. -/
theorem restrictScalars_infinityDifferential_comp_stabilizeChainEquiv :
    ((H.stabilize r₀).infinityDifferential (stabilizeEuler χ r₀)).restrictScalars (ZMod 2)[X] ∘ₗ
        ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X]).toLinearMap =
      ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X]).toLinearMap ∘ₗ
        (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] :=
  LinearMap.ext fun c => congr($(H.infinityDifferential_comp_stabilizeChainEquiv r₀) c)

/-- *Stabilization does not change $`HF^\infty`*: the identification of chain groups
{name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with coefficients {lean}`(ZMod 2)[T;T⁻¹]`
induces an isomorphism of {lean}`(ZMod 2)[X]`-modules $`HF^\infty(D) \cong HF^\infty(D')` for the
stabilized diagram $`D'`. -/
noncomputable def infinityHomologyStabilizeEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.infinityHomology χ hd ≃ₗ[(ZMod 2)[X]]
      (H.stabilize r₀).infinityHomology (stabilizeEuler χ r₀)
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) :=
  ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X]).homologyEquiv _ _
    (H.restrictScalars_infinityDifferential_comp_stabilizeChainEquiv r₀).symm

/-- {name}`TauCeti.HeegaardRegionSystem.infinityHomologyStabilizeEquiv` is the map induced on
homology by {name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv`. -/
theorem infinityHomologyStabilizeEquiv_def
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.infinityHomologyStabilizeEquiv r₀ hd =
      ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X]).homologyEquiv
        (restrictScalars_infinityDifferential_comp_self_eq_zero hd)
        (restrictScalars_infinityDifferential_comp_self_eq_zero
          (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd))
        (H.restrictScalars_infinityDifferential_comp_stabilizeChainEquiv r₀).symm :=
  (rfl)

/-- {name}`TauCeti.HeegaardRegionSystem.infinityHomologyStabilizeEquiv` sends the class of a cycle
{lean}`z` to the class of its image {name}`TauCeti.HeegaardRegionSystem.stabilizeChainEquiv` with
coefficients {lean}`(ZMod 2)[T;T⁻¹]` at {lean}`r₀`, applied to {lean}`z`. -/
@[simp]
theorem infinityHomologyStabilizeEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    H.infinityHomologyStabilizeEquiv r₀ hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀ z,
        LinearMap.map_mem_ker_of_comp_eq
          ((H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).restrictScalars (ZMod 2)[X]).toLinearMap
          (H.restrictScalars_infinityDifferential_comp_stabilizeChainEquiv r₀).symm
          z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

/-- *Stabilization does not change $`HF^+`*: the identification of chain groups
{name}`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv` induces an isomorphism of
{lean}`(ZMod 2)[X]`-modules $`HF^+(D) \cong HF^+(D')` for the stabilized diagram $`D'`. -/
noncomputable def plusHomologyStabilizeEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.plusHomology χ hd ≃ₗ[(ZMod 2)[X]]
      (H.stabilize r₀).plusHomology (stabilizeEuler χ r₀)
        (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd) :=
  (H.stabilizePlusChainEquiv r₀).homologyEquiv _ _
    (H.plusDifferential_comp_stabilizePlusChainEquiv r₀).symm

/-- {name}`TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv` is the map induced on homology
by {name}`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv`. -/
theorem plusHomologyStabilizeEquiv_def
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.plusHomologyStabilizeEquiv r₀ hd =
      (H.stabilizePlusChainEquiv r₀).homologyEquiv (plusDifferential_comp_self_eq_zero hd)
        (plusDifferential_comp_self_eq_zero (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd))
        (H.plusDifferential_comp_stabilizePlusChainEquiv r₀).symm :=
  (rfl)

/-- {name}`TauCeti.HeegaardRegionSystem.plusHomologyStabilizeEquiv` sends the class of a cycle
{lean}`z` to the class of its image
{forward_lean}`TauCeti.HeegaardRegionSystem.stabilizePlusChainEquiv r₀ z`. -/
@[simp]
theorem plusHomologyStabilizeEquiv_mk (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)
    (z : LinearMap.ker (H.plusDifferential χ)) :
    H.plusHomologyStabilizeEquiv r₀ hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.stabilizePlusChainEquiv r₀ z,
        LinearMap.map_mem_ker_of_comp_eq (H.stabilizePlusChainEquiv r₀).toLinearMap
          (H.plusDifferential_comp_stabilizePlusChainEquiv r₀).symm z.property⟩ :=
  LinearEquiv.homologyEquiv_mk _ _ _ _ z

/-- *The identifications of $`HF^\infty` and $`HF^+` by stabilization commute with
$`HF^\infty \to HF^+`.* -/
@[simp]
theorem infinityToPlus_infinityHomologyStabilizeEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (b : H.infinityHomology χ hd) :
    (H.stabilize r₀).infinityToPlus (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)
        (H.infinityHomologyStabilizeEquiv r₀ hd b) =
      H.plusHomologyStabilizeEquiv r₀ hd (H.infinityToPlus hd b) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [infinityHomologyStabilizeEquiv_mk, infinityToPlus_mk, infinityToPlus_mk,
    plusHomologyStabilizeEquiv_mk]
  simp only [stabilizePlusChainEquiv_mk]

/-- A class of $`HF^+` lies in the image of $`HF^\infty` exactly when its image under the
identification by stabilization lies in the image of $`HF^\infty` of the stabilized diagram. -/
@[simp]
theorem plusHomologyStabilizeEquiv_mem_range_infinityToPlus_iff
    {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0} {y : H.plusHomology χ hd} :
    H.plusHomologyStabilizeEquiv r₀ hd y ∈ LinearMap.range
        ((H.stabilize r₀).infinityToPlus (H.minusDifferential_stabilize_comp_self_eq_zero r₀ hd)) ↔
      y ∈ LinearMap.range (H.infinityToPlus hd) := by
  refine ⟨fun ⟨b', hb'⟩ => ⟨(H.infinityHomologyStabilizeEquiv r₀ hd).symm b', ?_⟩,
    fun ⟨b, hb⟩ => ⟨H.infinityHomologyStabilizeEquiv r₀ hd b, by
      rw [infinityToPlus_infinityHomologyStabilizeEquiv, hb]⟩⟩
  apply (H.plusHomologyStabilizeEquiv r₀ hd).injective
  rw [← infinityToPlus_infinityHomologyStabilizeEquiv, LinearEquiv.apply_symm_apply, hb']

end Differential

/-! ### Maslov gradings -/

section MaslovGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ} {Λ : AddSubgroup ℚ}

variable {H}

/-- *The Maslov gradings modulo {lean}`Λ` of the stabilized diagram.* A grading {lean}`gr'` of the
generators of the stabilized diagram is a Maslov grading modulo {lean}`Λ` exactly when
$`x \mapsto \operatorname{gr}'(x \cup \{x_0\})` is a Maslov grading modulo {lean}`Λ` of the original
diagram. -/
theorem isMaslovGradingMod_stabilize_iff {gr' : (H.stabilize r₀).Generator → ℚ} :
    (H.stabilize r₀).IsMaslovGradingMod Λ (stabilizeEuler χ r₀) gr' ↔
      H.IsMaslovGradingMod Λ χ fun x => gr' (H.stabilizeGenerator r₀ x) := by
  refine ⟨fun h => ⟨fun {x y D} hD => ?_⟩, fun h => ⟨fun {x' y' D} hD => ?_⟩⟩
  · have h' := h.coe_sub_eq (H.isDomainBetween_stabilize_iff.mpr hD)
    rwa [maslovIndex_stabilize, stabilize_basepoint] at h'
  · obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ x'
    obtain ⟨y, rfl⟩ := H.stabilizeGenerator_surjective r₀ y'
    rw [maslovIndex_stabilize, stabilize_basepoint]
    exact h.coe_sub_eq (H.isDomainBetween_stabilize_iff.mp hD)

/-- *The Maslov gradings of the stabilized diagram.* A grading {lean}`gr'` of the generators of the
stabilized diagram is a Maslov grading exactly when $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`
is a Maslov grading of the original diagram. -/
theorem isMaslovGrading_stabilize_iff {gr' : (H.stabilize r₀).Generator → ℚ} :
    (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀) gr' ↔
      H.IsMaslovGrading χ fun x => gr' (H.stabilizeGenerator r₀ x) := by
  simp only [← isMaslovGradingMod_bot_iff, isMaslovGradingMod_stabilize_iff]

/-- *Maslov gradings modulo {lean}`Λ` after stabilization.* If {lean}`gr` is a Maslov grading modulo
{lean}`Λ` of a diagram, then $`x \cup \{x_0\} \mapsto \operatorname{gr}(x)` is a Maslov grading
modulo {lean}`Λ` of the stabilized diagram. -/
theorem IsMaslovGradingMod.stabilize {gr : H.Generator → ℚ} (h : H.IsMaslovGradingMod Λ χ gr) :
    (H.stabilize r₀).IsMaslovGradingMod Λ (stabilizeEuler χ r₀)
      (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm) :=
  (isMaslovGradingMod_stabilize_iff r₀).mpr (by simpa [← stabilizeGeneratorEquiv_apply] using h)

/-- *Maslov gradings after stabilization.* If {lean}`gr` is a Maslov grading of a diagram, then
$`x \cup \{x_0\} \mapsto \operatorname{gr}(x)` is a Maslov grading of the stabilized diagram. -/
theorem IsMaslovGrading.stabilize {gr : H.Generator → ℚ} (h : H.IsMaslovGrading χ gr) :
    (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀)
      (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm) :=
  isMaslovGradingMod_bot_iff.mp ((h.isMaslovGradingMod ⊥).stabilize r₀)

/-- The stabilized diagram carries a Maslov grading modulo {lean}`Λ` exactly when the original
diagram does. -/
theorem exists_isMaslovGradingMod_stabilize_iff :
    (∃ gr', (H.stabilize r₀).IsMaslovGradingMod Λ (stabilizeEuler χ r₀) gr') ↔
      ∃ gr, H.IsMaslovGradingMod Λ χ gr :=
  ⟨fun ⟨_, h⟩ => ⟨_, (isMaslovGradingMod_stabilize_iff r₀).mp h⟩,
    fun ⟨_, h⟩ => ⟨_, h.stabilize r₀⟩⟩

/-- The stabilized diagram carries a Maslov grading exactly when the original diagram does. -/
theorem exists_isMaslovGrading_stabilize_iff :
    (∃ gr', (H.stabilize r₀).IsMaslovGrading (stabilizeEuler χ r₀) gr') ↔
      ∃ gr, H.IsMaslovGrading χ gr := by
  simp only [← isMaslovGradingMod_bot_iff, exists_isMaslovGradingMod_stabilize_iff]

end MaslovGrading

/-! ### The identifications have degree zero -/

section ChainGrading

variable (r₀ : Region) (gr' : (H.stabilize r₀).Generator → ℚ)

/-- *The identification of the hat chain groups has degree zero*, when the original generators
are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem isHomogeneous_stabilizeChainEquiv_hatGrading :
    LinearMap.IsHomogeneous (H.stabilizeChainEquiv (ZMod 2) r₀).toLinearMap
      (H.hatGrading (ZMod 2) fun x => gr' (H.stabilizeGenerator r₀ x)).piece
      ((H.stabilize r₀).hatGrading (ZMod 2) gr').piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [add_zero, InternalGrading.mem_finsupp_piece_iff]
  rw [InternalGrading.mem_finsupp_piece_iff] at hc
  intro g hg
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  rw [LinearEquiv.coe_toLinearMap, stabilizeChainEquiv_apply_stabilizeGenerator] at hg
  exact hc x hg

/-- *The identification of the chain groups of $`CF^-` has degree zero*, when the original
generators are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem isHomogeneous_stabilizeChainEquiv_minusGradedPiece :
    LinearMap.IsHomogeneous (H.stabilizeChainEquiv (ZMod 2)[X] r₀).toLinearMap
      (H.minusGradedPiece (ZMod 2) fun x => gr' (H.stabilizeGenerator r₀ x))
      ((H.stabilize r₀).minusGradedPiece (ZMod 2) gr') 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [add_zero, mem_minusGradedPiece_iff]
  rw [mem_minusGradedPiece_iff] at hc
  intro g k hk
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  rw [LinearEquiv.coe_toLinearMap, stabilizeChainEquiv_apply_stabilizeGenerator] at hk
  exact hc x k hk

/-- *The identification of the chain groups of $`CF^\infty` has degree zero*, when the original
generators are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem isHomogeneous_stabilizeChainEquiv_infinityGradedPiece :
    LinearMap.IsHomogeneous (H.stabilizeChainEquiv (ZMod 2)[T;T⁻¹] r₀).toLinearMap
      (H.infinityGradedPiece (ZMod 2) fun x => gr' (H.stabilizeGenerator r₀ x))
      ((H.stabilize r₀).infinityGradedPiece (ZMod 2) gr') 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [add_zero, mem_infinityGradedPiece_iff]
  rw [mem_infinityGradedPiece_iff] at hc
  intro g k hk
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  rw [LinearEquiv.coe_toLinearMap, stabilizeChainEquiv_apply_stabilizeGenerator] at hk
  exact hc x k hk

/-- *The identification of the chain groups of $`CF^+` has degree zero*, when the original
generators are graded by $`x \mapsto \operatorname{gr}'(x \cup \{x_0\})`. -/
theorem isHomogeneous_stabilizePlusChainEquiv :
    LinearMap.IsHomogeneous (H.stabilizePlusChainEquiv r₀).toLinearMap
      (H.plusGrading (ZMod 2) fun x => gr' (H.stabilizeGenerator r₀ x)).piece
      ((H.stabilize r₀).plusGrading (ZMod 2) gr').piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨c, hc, rfl⟩ := mem_plusGrading_piece_iff.mp hy
  rw [LinearEquiv.coe_toLinearMap, stabilizePlusChainEquiv_mk]
  exact mk_mem_plusGrading_piece
    ((H.isHomogeneous_stabilizeChainEquiv_infinityGradedPiece r₀ gr').map_mem hc)

end ChainGrading

end HeegaardRegionSystem

end TauCeti
