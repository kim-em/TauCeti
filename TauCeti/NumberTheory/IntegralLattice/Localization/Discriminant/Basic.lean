/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
public import TauCeti.NumberTheory.IntegralLattice.Localization.Dual
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.NumberTheory.Padics.TensorPrimaryComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant group of a localized lattice

Let $`L` be a nondegenerate integral lattice with discriminant group $`A_L = L^v / L`, and let $`p`
be a prime. The localization $`L_p = \mathbb{Z}_p \otimes_{\mathbb{Z}} L` has dual
$`\mathbb{Z}_p \otimes_{\mathbb{Z}} L^v` with respect to the completed rational form
({name}`TauCeti.IntegralLattice.range_localizationDualToCompletion`), so its discriminant group is
the quotient

```
A_{L_p} = (ℤ_p ⊗[ℤ] Lᵛ) / L_p.
```

This file identifies it with the $`p`-primary component of $`A_L`: the class of $`x \in L^v` goes to
the class of $`1 \otimes x`. Localization is right exact, so $`A_{L_p}` is the scalar extension
$`\mathbb{Z}_p \otimes_{\mathbb{Z}} A_L`, and scalar extension to $`\mathbb{Z}_p` keeps exactly the
$`p`-primary component of a finite abelian group
({name}`TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor`).

This is the first step in reading the $`p`-primary part of the discriminant form of $`L` off a
Jordan splitting of $`L_p`.

## Main declarations

* {forward}`TauCeti.IntegralLattice.LocalDiscriminantGroup`: the quotient
  $`(\mathbb{Z}_p \otimes_{\mathbb{Z}} L^v) / L_p` by the localized inclusion
  {name}`TauCeti.IntegralLattice.localCarrierToDual`.
* {forward}`TauCeti.IntegralLattice.primaryComponentEquivLocalDiscriminantGroup`: the $`p`-primary
  component of $`A_L` is additively equivalent to the discriminant group of $`L_p`.

## References

* V. V. Nikulin, _Integral symmetric bilinear forms and some of their applications_, Chapter 1.
* O. T. O'Meara, _Introduction to Quadratic Forms_, Chapter VIII.
-/

public section

open Module TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable (L : IntegralLattice V) (p : ℕ) [Fact p.Prime]

/-- The discriminant group $`(\mathbb{Z}_p \otimes_{\mathbb{Z}} L^v) / L_p` of the localization of
{lean}`L` at {lean}`p`. For nondegenerate {lean}`L` the localized dual carrier is the dual of $`L_p`
for the completed rational form
({name}`TauCeti.IntegralLattice.range_localizationDualToCompletion`). -/
abbrev LocalDiscriminantGroup : Type u :=
  L.LocalDualCarrier p ⧸ LinearMap.range (L.localCarrierToDual p)

/-- The range of the localized inclusion is the scalar extension of the copy of {lean}`L` inside its
dual carrier. -/
private theorem range_lTensor_carrierInDual_subtype :
    LinearMap.range (AlgebraTensorModule.lTensor ℤ_[p] ℤ_[p]
        (L.carrierInDual.subtype.restrictScalars ℤ)) =
      LinearMap.range (L.localCarrierToDual p) := by
  have h : L.localCarrierToDual p =
      AlgebraTensorModule.lTensor ℤ_[p] ℤ_[p] (L.carrierInDual.subtype.restrictScalars ℤ) ∘ₗ
        (((Submodule.submoduleOfEquivOfLe L.le_dualCarrier).symm.trans
          (LinearEquiv.ofEq _ _ L.carrierInDual_eq_submoduleOf.symm)).baseChange ℤ ℤ_[p] _ _ :
          L.LocalCarrier p ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] L.carrierInDual).toLinearMap := by
    ext x
    simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
      localCarrierToDual_tmul, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.baseChange_tmul, AlgebraTensorModule.lTensor_tmul]
    -- Mathlib has no `submoduleOfEquivOfLe_symm_apply` lemma: the inverse is the identity on
    -- ambient vectors by definition.
    rfl
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

variable [L.IsNondegenerate]

/-- *The {lean}`p`-primary discriminant group is the discriminant group of the localization.* For a
nondegenerate integral lattice {lean}`L` and a prime {lean}`p`, the class of $`x \in L^v` in the
{lean}`p`-primary component of $`A_L = L^v / L` goes to the class of $`1 \otimes x` in
$`(\mathbb{Z}_p \otimes_{\mathbb{Z}} L^v) / L_p`, and this is an additive equivalence. -/
noncomputable def primaryComponentEquivLocalDiscriminantGroup :
    AddCommGroup.primaryComponent L.DiscriminantGroup p ≃+ L.LocalDiscriminantGroup p :=
  (TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor p L.DiscriminantGroup
      (AddMonoid.ExponentExists.of_finite)).trans <|
    (AlgebraTensorModule.tensorQuotientEquiv ℤ_[p] ℤ ℤ_[p] L.carrierInDual).toAddEquiv.trans
      (Submodule.quotEquivOfEq _ _ (L.range_lTensor_carrierInDual_subtype p)).toAddEquiv

/-- The discriminant group of the localization of a nondegenerate lattice is finite. -/
instance : Finite (L.LocalDiscriminantGroup p) :=
  Finite.of_equiv _ (L.primaryComponentEquivLocalDiscriminantGroup p).toEquiv

/-- The comparison sends the class of $`x \in L^v` to the class of $`1 \otimes x`. -/
@[simp]
theorem primaryComponentEquivLocalDiscriminantGroup_apply_mk (x : L.dualCarrier)
    (hx : (Submodule.Quotient.mk x : L.DiscriminantGroup) ∈
      AddCommGroup.primaryComponent L.DiscriminantGroup p) :
    L.primaryComponentEquivLocalDiscriminantGroup p ⟨Submodule.Quotient.mk x, hx⟩ =
      Submodule.Quotient.mk ((1 : ℤ_[p]) ⊗ₜ x) := by
  simp only [primaryComponentEquivLocalDiscriminantGroup, AddEquiv.trans_apply,
    TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor_apply, LinearEquiv.coe_toAddEquiv]
  -- `ℤ_p ⊗[ℤ] A_L` carries the `ℤ`-module structure of the additive group `A_L` here, and the
  -- quotient-module structure in `tensorQuotientEquiv`; the two agree only up to unfolding, so
  -- its evaluation lemma is applied by unification rather than by rewriting.
  exact (congrArg _ (AlgebraTensorModule.tensorQuotientEquiv_apply_tmul ℤ_[p] ℤ ℤ_[p]
    L.carrierInDual 1 x)).trans
      (Submodule.quotEquivOfEq_mk _ _ (L.range_lTensor_carrierInDual_subtype p) _)

end TauCeti.IntegralLattice
