/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.GroupExtension.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotient extensions, splittings, and semidirect products

A complement $`D` of a normal subgroup $`N` in $`G` determines two semidirect-product models of
$`G`: {name}`SemidirectProduct.mulEquivSubgroup` on $`N \rtimes D` and
{name}`GroupExtension.Splitting.semidirectProductMulEquiv` on $`N \rtimes (G / N)` attached to
{name}`Subgroup.IsComplement'.quotientSplitting`. Their identification along $`G / N \simeq_{*} D`
is {name}`Subgroup.IsComplement'.quotientSplittingSemidirectProductMulEquiv_trans_mulEquivSubgroup`
in {module}`TauCeti.GroupTheory.GroupExtension.Quotient.Basic`. This file promotes
{name}`SemidirectProduct.mulEquivSubgroup` to an equivalence of group extensions onto the quotient
extension {name}`Subgroup.quotientExtension` of $`N`.

## Main definitions

* {forward}`Subgroup.IsComplement'.toGroupExtensionEquiv`:
  {name}`SemidirectProduct.mulEquivSubgroup` promoted to an equivalence of group extensions from
  {name}`SemidirectProduct.toGroupExtension` to {name}`Subgroup.quotientExtension` of $`N`
  relabelled along $`G / N \simeq_{*} D`.

## Main results

* {forward}`Subgroup.IsComplement'.subtype_comp_rightHom_comp_mulEquivSubgroup_symm`: projecting
  {name}`MulEquiv.symm` of {name}`SemidirectProduct.mulEquivSubgroup` $`h` to $`D` is
  {name}`Subgroup.IsComplement'.quotientSplitting` after the quotient map.
* {forward}`Subgroup.IsComplement'.toMonoidHom_splittingEquiv_toGroupExtensionEquiv_inr_splitting`:
  transporting {name}`SemidirectProduct.inr_splitting` along
  {forward (full := Subgroup.IsComplement'.toGroupExtensionEquiv)}`toGroupExtensionEquiv` yields
  {name}`Subgroup.subtype` of $`D`.
-/

public section

namespace Subgroup.IsComplement'

variable {G : Type*} [Group G] {N D : Subgroup G} [N.Normal] (h : N.IsComplement' D)

/-- Projecting {lean}`(SemidirectProduct.mulEquivSubgroup h).symm` to {lean}`D` and including into
{lean}`G` agrees with {name}`Subgroup.IsComplement'.quotientSplitting` composed with the quotient
map {lean}`G →* G ⧸ N`. -/
theorem subtype_comp_rightHom_comp_mulEquivSubgroup_symm :
    D.subtype.comp (SemidirectProduct.rightHom.comp
        (SemidirectProduct.mulEquivSubgroup h).symm.toMonoidHom) =
      h.quotientSplitting.toMonoidHom.comp (QuotientGroup.mk' N) := by
  ext g
  exact h.coe_mulEquivSubgroup_symm_right g

/-- {name}`SemidirectProduct.mulEquivSubgroup` as an equivalence from the semidirect-product
extension $`1 \to N \to N \rtimes D \to D \to 1` to {lean}`N.quotientExtension` with quotient
relabelled along {lean}`G ⧸ N ≃* D`. -/
noncomputable def toGroupExtensionEquiv :
    (SemidirectProduct.toGroupExtension
      ((N.normalizerMonoidHom).comp (inclusion (N.normalizer_eq_top ▸ le_top)))).Equiv
      (N.quotientExtension.relabelQuotient h.symm.QuotientMulEquiv) where
  toMulEquiv := SemidirectProduct.mulEquivSubgroup h
  inl_comm := by
    ext n
    simp [SemidirectProduct.toGroupExtension_inl]
  rightHom_comm := by
    ext x
    simpa [SemidirectProduct.toGroupExtension_rightHom,
      -SemidirectProduct.mulEquivSubgroup_apply,
      -SemidirectProduct.rightHom_comp_mulEquivSubgroup_symm] using
      (DFunLike.congr_fun (SemidirectProduct.rightHom_comp_mulEquivSubgroup_symm h)
        (SemidirectProduct.mulEquivSubgroup h x)).symm

/-- The underlying isomorphism of {name}`Subgroup.IsComplement'.toGroupExtensionEquiv` is
{name}`SemidirectProduct.mulEquivSubgroup`. -/
theorem toMulEquiv_toGroupExtensionEquiv :
    h.toGroupExtensionEquiv.toMulEquiv = SemidirectProduct.mulEquivSubgroup h :=
  (rfl)

/-- Evaluating {name}`Subgroup.IsComplement'.toGroupExtensionEquiv` applies
{name}`SemidirectProduct.mulEquivSubgroup`. -/
@[simp]
theorem toGroupExtensionEquiv_apply
    (x : N ⋊[(N.normalizerMonoidHom).comp (inclusion (N.normalizer_eq_top ▸ le_top))] D) :
    h.toGroupExtensionEquiv x = SemidirectProduct.mulEquivSubgroup h x :=
  (rfl)

/-- Evaluating the inverse of {name}`Subgroup.IsComplement'.toGroupExtensionEquiv` applies the
inverse of {name}`SemidirectProduct.mulEquivSubgroup`. -/
@[simp]
theorem toGroupExtensionEquiv_symm_apply (g : G) :
    h.toGroupExtensionEquiv.symm g = (SemidirectProduct.mulEquivSubgroup h).symm g :=
  (rfl)

/-- Transporting the canonical splitting {name}`SemidirectProduct.inr_splitting` along
{name}`Subgroup.IsComplement'.toGroupExtensionEquiv` gives the subgroup inclusion {lean}`D →* G`. -/
@[simp]
theorem toMonoidHom_splittingEquiv_toGroupExtensionEquiv_inr_splitting :
    (h.toGroupExtensionEquiv.splittingEquiv
      (SemidirectProduct.inr_splitting _)).toMonoidHom = D.subtype := by
  ext d
  simp

end Subgroup.IsComplement'
