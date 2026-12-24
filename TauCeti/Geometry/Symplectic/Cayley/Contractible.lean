/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.Geometry.Symplectic.ExistsCompatible
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.UnitInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# The tame and compatible complex structures form contractible spaces

Let $`\omega` be a symplectic form on a finite-dimensional real normed space $`V`. The complex
structures of $`V` carry the operator-norm topology of their endomorphisms
({module}`TauCeti.Geometry.Symplectic.AlmostComplex.Topology`). For an $`\omega`-compatible $`J_0`,
the Cayley transform at $`J_0` identifies the $`\omega`-tame structures with a convex ball
containing $`0`, the coordinate of $`J_0`, and the $`\omega`-compatible structures with a convex
part of that ball ({module}`TauCeti.Geometry.Symplectic.Cayley.Basic`). Shrinking the coordinate
radially, $`J \mapsto (1 - t) \cdot C(J)`, therefore deforms the space of $`\omega`-tame structures
onto $`J_0` through $`\omega`-tame structures, preserves compatibility, and keeps $`J_0` fixed
throughout. In operator-norm coordinates the deformation is the rational expression
{name}`TauCeti.cayleyPathFormula`, which is continuous jointly in the time and the structure, so the
deformation is a homotopy relative to $`J_0` from the identity to the constant map.

Since every symplectic vector space carries a compatible structure
({name}`TauCeti.SymplecticForm.exists_compatible`), both spaces are contractible. This is the
pointwise linear algebra behind the contractibility of the spaces of tame and compatible almost
complex structures on a symplectic manifold: choices of such structures can always be connected,
and families of them can be deformed to a given one.

## Main definitions

* {forward}`TauCeti.SymplecticForm.Compatible.cayleyContraction`: for compatible $`J_0`, the
  deformation of the tame structures onto $`J_0`, as a homotopy relative to $`\{J_0\}`.
* {forward}`TauCeti.SymplecticForm.Compatible.compatibleCayleyContraction`: its restriction to the
  compatible structures.

## Main results

* {forward}`TauCeti.SymplecticForm.Compatible.cayley_cayleyContraction`: at time $`t` the
  deformation multiplies the Cayley coordinate by $`1 - t`.
* {forward}`TauCeti.SymplecticForm.Compatible.toContinuousLinearMap_cayleyContraction`: in
  operator-norm coordinates it is $`J_0 (1 + (1 - t) C)(1 - (1 - t) C)^{-1}`.
* {forward}`TauCeti.SymplecticForm.Compatible.compatible_cayleyContraction`: it keeps compatible
  structures compatible.
* {forward}`TauCeti.SymplecticForm.instContractibleSpaceTames` and
  {forward}`TauCeti.SymplecticForm.instContractibleSpaceCompatible`: the spaces of $`\omega`-tame
  and of $`\omega`-compatible complex structures are contractible.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Section 2.5
  (contractibility of the spaces of tame and compatible linear complex structures).
-/

public noncomputable section

open Topology unitInterval

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace SymplecticForm

variable {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}

/-- The underlying map of {forward}`Compatible.cayleyContraction`: the tame structure whose Cayley
coordinate at {lean}`J₀` is $`1 - t` times that of {lean}`J`. -/
private def Compatible.cayleyContractionFun (h₀ : ω.Compatible J₀) (t : I)
    (J : {J : AlmostComplexStructure V // ω.Tames J}) :
    {J : AlmostComplexStructure V // ω.Tames J} :=
  ⟨h₀.cayleyInterp J.property (σ t).property, h₀.tames_cayleyInterp J.property _⟩

private theorem Compatible.cayley_cayleyContractionFun (h₀ : ω.Compatible J₀) (t : I)
    (J : {J : AlmostComplexStructure V // ω.Tames J}) :
    J₀.cayley (h₀.cayleyContractionFun t J) = (σ t : ℝ) • J₀.cayley J :=
  h₀.cayley_cayleyInterp J.property _

/-- In operator-norm coordinates {name}`Compatible.cayleyContractionFun` is continuous jointly in
the time and the structure. -/
private theorem Compatible.continuous_cayleyContractionFun (h₀ : ω.Compatible J₀) :
    Continuous fun p : I × {J : AlmostComplexStructure V // ω.Tames J} ↦
      h₀.cayleyContractionFun p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  rw [AlmostComplexStructure.continuous_iff, continuous_iff_continuousAt]
  rintro ⟨t, J⟩
  set A := LinearMap.toContinuousLinearMap J₀.toLinearMap
  set B := LinearMap.toContinuousLinearMap J.val.toLinearMap
  have hA : A.toLinearMap = J₀.toLinearMap := LinearMap.coe_toContinuousLinearMap _
  have hB : B.toLinearMap = J.val.toLinearMap := LinearMap.coe_toContinuousLinearMap _
  have hcont := (contDiffAt_cayleyPathFormula (n := 0)
    (h₀.tames.isUnit_one_sub_mul_of_toLinearMap J.property hA hB)
    (h₀.isUnit_one_sub_smul_cayleyFormula J.property (abs_coe_le_one (σ t)) hA hB)).continuousAt
  have hin : Continuous fun p : I × {J : AlmostComplexStructure V // ω.Tames J} ↦
      ((σ p.1 : ℝ), A, LinearMap.toContinuousLinearMap p.2.val.toLinearMap) :=
    (continuous_subtypeVal.comp (continuous_symm.comp continuous_fst)).prodMk
      (continuous_const.prodMk
        (AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous.comp
          (continuous_subtypeVal.comp continuous_snd)))
  refine (hcont.comp (f := fun p : I × {J : AlmostComplexStructure V // ω.Tames J} ↦
      ((σ p.1 : ℝ), A, LinearMap.toContinuousLinearMap p.2.val.toLinearMap))
    hin.continuousAt).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (h₀.toContinuousLinearMap_cayleyInterp p.2.property (σ p.1).property hA
    (LinearMap.coe_toContinuousLinearMap _)).symm

/-- For an {lean}`ω`-compatible {lean}`J₀`, the deformation of the {lean}`ω`-tame complex structures
onto {lean}`J₀`: at time $`t` it sends $`J` to the tame structure whose Cayley coordinate at
{lean}`J₀` is $`1 - t` times that of $`J`. It is a homotopy from the identity to the constant map at
{lean}`J₀` which fixes {lean}`J₀`. -/
def Compatible.cayleyContraction (h₀ : ω.Compatible J₀) :
    ContinuousMap.HomotopyRel (ContinuousMap.id {J : AlmostComplexStructure V // ω.Tames J})
      (ContinuousMap.const _ ⟨J₀, h₀.tames⟩) {⟨J₀, h₀.tames⟩} where
  toFun p := h₀.cayleyContractionFun p.1 p.2
  continuous_toFun := h₀.continuous_cayleyContractionFun
  map_zero_left J := Subtype.ext <| h₀.eq_of_cayley_eq (h₀.cayleyContractionFun 0 J).property
      J.property <| by
    simp [h₀.cayley_cayleyContractionFun]
  map_one_left J := Subtype.ext <| h₀.eq_of_cayley_eq (h₀.cayleyContractionFun 1 J).property
      h₀.tames <|
    by simp [h₀.cayley_cayleyContractionFun]
  prop' t J hJ := by
    rw [Set.mem_singleton_iff] at hJ
    subst hJ
    exact Subtype.ext <| h₀.eq_of_cayley_eq (h₀.cayleyContractionFun t _).property h₀.tames <| by
      simp [h₀.cayley_cayleyContractionFun]

/-- At time {lean}`t` the deformation {name}`Compatible.cayleyContraction` multiplies the Cayley
coordinate at {lean}`J₀` by $`1 - t`. -/
@[simp]
theorem Compatible.cayley_cayleyContraction (h₀ : ω.Compatible J₀) (t : I)
    (J : {J : AlmostComplexStructure V // ω.Tames J}) :
    J₀.cayley (h₀.cayleyContraction (t, J)) = (σ t : ℝ) • J₀.cayley J :=
  h₀.cayley_cayleyContractionFun t J

/-- In operator-norm coordinates, the deformation {name}`Compatible.cayleyContraction` at time
{lean}`t` is $`J_0 (1 + (1 - t) C)(1 - (1 - t) C)^{-1}`, where $`C` is the Cayley coordinate of
{lean}`J` at {lean}`J₀`. -/
theorem Compatible.toContinuousLinearMap_cayleyContraction (h₀ : ω.Compatible J₀) (t : I)
    (J : {J : AlmostComplexStructure V // ω.Tames J}) {A B : V →L[ℝ] V}
    (hA : A.toLinearMap = J₀.toLinearMap) (hB : B.toLinearMap = J.val.toLinearMap) :
    LinearMap.toContinuousLinearMap (h₀.cayleyContraction (t, J)).val.toLinearMap =
      cayleyPathFormula (σ t) A B :=
  h₀.toContinuousLinearMap_cayleyInterp J.property (σ t).property hA hB

/-- The deformation {name}`Compatible.cayleyContraction` keeps {lean}`ω`-compatible structures
compatible. -/
theorem Compatible.compatible_cayleyContraction (h₀ : ω.Compatible J₀) (t : I)
    {J : {J : AlmostComplexStructure V // ω.Tames J}} (hJ : ω.Compatible J) :
    ω.Compatible (h₀.cayleyContraction (t, J)) := by
  rw [← h₀.cayley_mem_compatibleCayleyBall_iff (h₀.cayleyContraction (t, J)).property,
    h₀.cayley_cayleyContraction]
  exact h₀.smul_cayley_mem_compatibleCayleyBall hJ (abs_coe_le_one (σ t))

/-- For an {lean}`ω`-compatible {lean}`J₀`, the deformation of the {lean}`ω`-compatible complex
structures onto {lean}`J₀` obtained by restricting {name}`Compatible.cayleyContraction`. It is a
homotopy from the identity to the constant map at {lean}`J₀` which fixes {lean}`J₀`. -/
def Compatible.compatibleCayleyContraction (h₀ : ω.Compatible J₀) :
    ContinuousMap.HomotopyRel
      (ContinuousMap.id {J : AlmostComplexStructure V // ω.Compatible J})
      (ContinuousMap.const _ ⟨J₀, h₀⟩) {⟨J₀, h₀⟩} :=
  h₀.cayleyContraction.restrictSubtype (fun _ hJ ↦ hJ.tames) h₀
    fun t _ hJ ↦ h₀.compatible_cayleyContraction t hJ

/-- The deformation {name}`Compatible.compatibleCayleyContraction` is
{name}`Compatible.cayleyContraction` on the compatible structures. -/
@[simp]
theorem Compatible.coe_compatibleCayleyContraction (h₀ : ω.Compatible J₀) (t : I)
    (J : {J : AlmostComplexStructure V // ω.Compatible J}) :
    (h₀.compatibleCayleyContraction (t, J) : AlmostComplexStructure V) =
      h₀.cayleyContraction (t, ⟨J, J.property.tames⟩) :=
  ContinuousMap.HomotopyRel.coe_restrictSubtype_apply ..

/-- The {lean}`ω`-tame complex structures on a finite-dimensional symplectic vector space form a
contractible space. -/
instance instContractibleSpaceTames :
    ContractibleSpace {J : AlmostComplexStructure V // ω.Tames J} :=
  let ⟨J₀, h₀⟩ := ω.exists_compatible
  (contractible_iff_id_nullhomotopic _).2 ⟨⟨J₀, h₀.tames⟩, ⟨h₀.cayleyContraction.toHomotopy⟩⟩

/-- The {lean}`ω`-compatible complex structures on a finite-dimensional symplectic vector space form
a contractible space. -/
instance instContractibleSpaceCompatible :
    ContractibleSpace {J : AlmostComplexStructure V // ω.Compatible J} :=
  let ⟨J₀, h₀⟩ := ω.exists_compatible
  (contractible_iff_id_nullhomotopic _).2
    ⟨⟨J₀, h₀⟩, ⟨h₀.compatibleCayleyContraction.toHomotopy⟩⟩

end SymplecticForm

end TauCeti
