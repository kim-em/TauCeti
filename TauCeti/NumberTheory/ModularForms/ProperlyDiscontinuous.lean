/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.ConstMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{SL}(2, \mathbb{Z})` acts properly discontinuously on the upper half-plane

Mathlib's {name}`properlyDiscontinuousSL2ZRange` makes the image $`\mathcal{S}\mathcal{L}` of
$`\operatorname{SL}(2, \mathbb{Z})` in $`\operatorname{GL}(2, \mathbb{R})` act properly
discontinuously on $`\mathbb{H}`, but $`\operatorname{SL}(2, \mathbb{Z})` itself, acting through
{name}`UpperHalfPlane.SLAction`, is a type rather than a subgroup of
$`\operatorname{GL}(2, \mathbb{R})`, so that instance does not apply to it. This file transports it
along the injective {name}`Matrix.SpecialLinearGroup.mapGL`.

The module also re-exports {module}`Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup`, whose
instance passes proper discontinuity from a group to each of its subgroups, and
{module}`TauCeti.Topology.Algebra.ConstMulAction`, whose
{name}`TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul` turns proper discontinuity into a
{name}`Finite` instance on point stabilisers. Importing this file therefore gives, by typeclass
search,
{lean}`∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), ProperlyDiscontinuousSMul Γ UpperHalfPlane`
and
{lean}`∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (z : UpperHalfPlane), Finite (MulAction.stabilizer Γ z)`,
and the same two instances for $`\operatorname{SL}(2, \mathbb{Z})` itself.

## Main declarations

* {forward}`TauCeti.ModularGroup.properlyDiscontinuousSMul`: $`\operatorname{SL}(2, \mathbb{Z})`
  acts properly discontinuously on $`\mathbb{H}`.
-/

public section

open scoped MatrixGroups UpperHalfPlane

namespace TauCeti.ModularGroup

/-- *$`\operatorname{SL}(2, \mathbb{Z})` acts properly discontinuously on $`\mathbb{H}`*, and hence,
through Mathlib's subgroup instance, so does each of its subgroups. In particular every point
stabiliser is finite, through {name}`TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul`, so the
elliptic order $`e_P` is defined at every point of $`\mathbb{H}` and not only inside the fundamental
domain. -/
instance properlyDiscontinuousSMul : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ :=
  -- `SL(2, ℤ)` acts through the injective `mapGL ℝ`, onto Mathlib's image group `𝒮ℒ`
  (MonoidHom.rangeRestrict_injective_iff.2
    (Matrix.SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ))).properlyDiscontinuousSMul
    fun _ _ ↦ by
      simp only [Subgroup.smul_def, MonoidHom.coe_rangeRestrict, MulAction.compHom_smul_def]

end TauCeti.ModularGroup

end
