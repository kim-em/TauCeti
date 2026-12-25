/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.ProperAction
public import TauCeti.NumberTheory.ModularForms.Siegel.ArithmeticSubgroup
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.SymplecticGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Arithmetic subgroups act properly discontinuously on the Siegel upper half space

The Siegel modular group $`\Gamma_g`, the image of $`\operatorname{Sp}_{2g}(\mathbb{Z})` in
$`\operatorname{Sp}_{2g}(\mathbb{R})`, is discrete, since the inclusion
$`\operatorname{Sp}_{2g}(\mathbb{Z}) \to \operatorname{Sp}_{2g}(\mathbb{R})` is an embedding
({name}`Topology.IsClosedEmbedding.GLSymplectic_map`) of a discrete group. Discreteness passes to
commensurable subgroups ({name}`Subgroup.Commensurable.discreteTopology_iff`), so every arithmetic
subgroup of $`\operatorname{Sp}_{2g}(\mathbb{R})` is discrete. Since
$`\operatorname{Sp}_{2g}(\mathbb{R})` acts properly on the Siegel upper half space $`H_g`
({name}`TauCeti.SiegelUpperHalfSpace.isProperMap_smul_basePoint`), its discrete subgroups act
properly discontinuously; in particular every arithmetic subgroup does, and so does
$`\operatorname{Sp}_{2g}(\mathbb{Z})` itself, which acts through $`\Gamma_g`. This is the genus-$`g`
analogue of Mathlib's
{name (scope := "Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous")}`Subgroup.IsArithmetic.properlyDiscontinuous`
and
{name (scope := "Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous")}`properlyDiscontinuousSL2ZRange`
for the upper half plane.

## Main results

* {forward}`TauCeti.GLSymplectic.discreteTopology_siegelModularGroup`: $`\Gamma_g` is discrete in
  $`\operatorname{Sp}_{2g}(\mathbb{R})`.
* {forward}`TauCeti.GLSymplectic.IsArithmetic.discreteTopology`: every arithmetic subgroup of
  $`\operatorname{Sp}_{2g}(\mathbb{R})` is discrete, and therefore acts properly discontinuously on
  $`H_g`.
* The instances
  {forward_lean}`ProperlyDiscontinuousSMul (TauCeti.GLSymplectic (Fin g) ℤ) (TauCeti.SiegelUpperHalfSpace g)`
  and
  {forward_lean}`ProperlyDiscontinuousSMul (Matrix.symplecticGroup (Fin g) ℤ) (TauCeti.SiegelUpperHalfSpace g)`:
  $`\operatorname{Sp}_{2g}(\mathbb{Z})` acts properly discontinuously on $`H_g`. Its subgroups, such
  as the congruence subgroups {name}`TauCeti.GLSymplectic.Gamma`, inherit the instance.

## References

* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of Modular
  Forms* (2008), §2.
* H. Klingen, _Introductory lectures on Siegel modular forms_ (1990), Chapter I, §2.
* The degree-one statements are Mathlib's, in
  {module -checked}`Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous` (David Loeffler).
-/

public section

open Matrix

namespace TauCeti

namespace GLSymplectic

variable {l : Type*} [DecidableEq l] [Fintype l]

/-- *The Siegel modular group is discrete*: it is the image of the discrete group
$`\operatorname{Sp}_{2g}(\mathbb{Z})` under an embedding. -/
instance discreteTopology_siegelModularGroup : DiscreteTopology (siegelModularGroup l) := by
  have : DiscreteTopology (GLSymplectic l ℤ) :=
    (isClosedEmbedding_coe l ℤ).isEmbedding.discreteTopology
  rw [siegelModularGroup_eq_range]
  exact Real.isClosedEmbedding_intCast.GLSymplectic_map.isEmbedding.toHomeomorph.discreteTopology

/-- *Arithmetic subgroups are discrete*, being commensurable with the discrete Siegel modular
group. In particular they act properly discontinuously on the Siegel upper half space. -/
instance IsArithmetic.discreteTopology (Γ : Subgroup (GLSymplectic l ℝ)) [IsArithmetic Γ] :
    DiscreteTopology Γ :=
  (IsArithmetic.is_commensurable.discreteTopology_iff).2 inferInstance

end GLSymplectic

namespace SiegelUpperHalfSpace

variable {g : ℕ}

/-- *$`\operatorname{Sp}_{2g}(\mathbb{Z})` acts properly discontinuously on the Siegel upper half
space*, since it acts through the discrete Siegel modular group $`\Gamma_g` and the inclusion
$`\operatorname{Sp}_{2g}(\mathbb{Z}) \to \Gamma_g` is injective. -/
instance : ProperlyDiscontinuousSMul (GLSymplectic (Fin g) ℤ) (SiegelUpperHalfSpace g) :=
  Function.Injective.properlyDiscontinuousSMul
    (f := fun M ↦ (⟨_, GLSymplectic.mem_siegelModularGroup_iff.2 ⟨M, rfl⟩⟩ :
      GLSymplectic.siegelModularGroup (Fin g)))
    (fun _ _ h ↦ GLSymplectic.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
      (congrArg Subtype.val h))
    fun M Ω ↦ GLSymplectic.map_intCast_smul M Ω

/-- *$`\operatorname{Sp}_{2g}(\mathbb{Z})` acts properly discontinuously on the Siegel upper half
space*, for Mathlib's {name}`Matrix.symplecticGroup`. -/
instance : ProperlyDiscontinuousSMul (symplecticGroup (Fin g) ℤ) (SiegelUpperHalfSpace g) :=
  (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).symm.injective.properlyDiscontinuousSMul
    fun M Ω ↦ by rw [← mulEquivSymplecticGroup_smul, MulEquiv.apply_symm_apply]

end SiegelUpperHalfSpace

end TauCeti
