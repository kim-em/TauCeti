/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Coordinate
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Elementary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix coordinates of the parametrized Kostant root subgroups

The root subgroup map $`x_{\alpha}` with its parameter read in the value ring,
{name}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupParam`, takes values in the
automorphisms of a scalar extension $`A \otimes_{\mathbb{Z}} M`. A finite basis $`b`, a
{name}`Module.Basis` of $`M` over $`\mathbb{Z}` indexed by $`\eta`, turns those automorphisms into
invertible matrices, and {name}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupMatrix` is the
resulting matrix-valued root subgroup. This file compares the two: in the coordinates of the
basis {name}`Module.Basis.baseChange` gives from $`b` over $`A`, a parametrized root-subgroup
element is exactly its represented root-subgroup matrix.

The comparison involves neither the represented $`\operatorname{GL}_n` presentation nor any group
scheme, so it is stated for an arbitrary finite basis index and lives below the scheme layer.

## Main declarations

* {forward}`TauCeti.UniversalEnvelopingAlgebra.basisMatrix_kostantRootSubgroupParam`: in basis
  coordinates, a parametrized Kostant root-subgroup element is its represented root-subgroup matrix.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §4.4.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type*} {κ : Type*}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable (e : ι → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M)
variable (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
variable {η : Type*} [Fintype η] [DecidableEq η] (b : Module.Basis η ℤ M)

-- Match tensor products to the `ℤ`-algebra instance stored by `CommAlgCat` objects.
attribute [local instance high] Algebra.toModule

/-- In basis coordinates, a parametrized Kostant root-subgroup element is its represented
root-subgroup matrix. -/
@[simp]
theorem basisMatrix_kostantRootSubgroupParam
    (A : Type v) [CommRing A] (i : ι) (t : Multiplicative A) :
    Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMulEquiv
        (kostantRootSubgroupParam e h ρ M hM i (hnil i) (CommAlgCat.of ℤ A) t) =
      kostantRootSubgroupMatrix e h ρ M hM i (hnil i) b
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm t) := by
  rw [kostantRootSubgroupMatrix_def, MonoidHom.comp_apply,
    kostantRootSubgroupParam_apply, MulEquiv.toMonoidHom_eq_coe]

end TauCeti.UniversalEnvelopingAlgebra
