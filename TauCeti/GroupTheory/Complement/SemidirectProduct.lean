/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Complement.Local
public import TauCeti.GroupTheory.SemidirectProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Semidirect-product decomposition of local and global complements

When $`N` is normal in $`H` and $`K` is a local complement of $`N` in $`H`, $`K` normalizes $`N` in
the ambient group ({name}`Subgroup.IsLocalComplement.right_le_normalizer`), and multiplication
identifies the external semidirect product $`N \rtimes K` with $`H`
({forward}`Subgroup.IsLocalComplement.semidirectProductMulEquiv`). Its underlying equivalence of
types is the inverse of the product decomposition {name}`Subgroup.IsLocalComplement.equiv`, so its
inverse sends $`x : H` to the pair ({name}`Subgroup.IsLocalComplement.leftProjection` of $`h`
applied to $`x`, {name}`Subgroup.IsLocalComplement.rightProjection` of $`h` applied to $`x`).

When $`H = \top` and $`N` is normal in $`G`, composing this local isomorphism with
{name}`Subgroup.topEquiv` recovers Mathlib's {name}`SemidirectProduct.mulEquivSubgroup`, identifying
the inverse of {name}`SemidirectProduct.mulEquivSubgroup` with the local complement projections on
$`\top`.

## Main definitions and results

* {forward}`Subgroup.IsLocalComplement.semidirectProductMulEquiv`: the multiplicative equivalence
  $`N \rtimes K \simeq_{*} H` attached to a local complement $`K` of $`N` in $`H` when $`N` is
  normal in $`H`.
* {forward}`Subgroup.IsLocalComplement.toEquiv_semidirectProductMulEquiv_symm`,
  {forward}`Subgroup.IsLocalComplement.semidirectProductMulEquiv_symm_left`, and
  {forward}`Subgroup.IsLocalComplement.semidirectProductMulEquiv_symm_right`: its inverse is the
  local product decomposition ({name}`Subgroup.IsLocalComplement.leftProjection`,
  {name}`Subgroup.IsLocalComplement.rightProjection`).
* {forward}`Subgroup.IsLocalComplement.semidirectProductMulEquiv_symm_apply`: its inverse decomposes
  $`x : H` as {name}`SemidirectProduct.inl` of the image of $`x` under
  {name}`Subgroup.IsLocalComplement.leftProjection` of $`h`, times {name}`SemidirectProduct.inr` of
  the image of $`x` under {name}`Subgroup.IsLocalComplement.rightProjection` of $`h`.
* {forward}`Subgroup.IsLocalComplement.congr_subgroupOfEquivOfLe_trans_semidirectProductMulEquiv`:
  it agrees with {name}`SemidirectProduct.mulEquivSubgroup` on $`H` along the identifications
  {name}`Subgroup.subgroupOf` of $`N` in $`H`, $`\simeq_{*} N` and {name}`Subgroup.subgroupOf` of
  $`K` in $`H`, $`\simeq_{*} K`.
* {forward}`Subgroup.IsLocalComplement.inclusion_comp_semidirectProductMulEquiv_restrict`:
  compatibility of the local semidirect-product decomposition with restriction to an intermediate
  subgroup.
* {forward}`Subgroup.IsLocalComplement.semidirectProductMulEquiv_top_trans_topEquiv`: for
  $`H = \top`, the local semidirect-product isomorphism agrees with
  {name}`SemidirectProduct.mulEquivSubgroup`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] {N K H L : Subgroup G}

namespace IsLocalComplement

section SemidirectProduct

variable [(N.subgroupOf H).Normal] (h : N.IsLocalComplement K H)

/-- Multiplication identifies the semidirect product $`N \rtimes K` with the ambient subgroup
{lean}`H` of a local complement when {lean}`N` is normal in {lean}`H`. -/
noncomputable def semidirectProductMulEquiv :
    N ⋊[(N.normalizerMonoidHom).comp (inclusion h.right_le_normalizer)] K ≃* H :=
  { SemidirectProduct.equivProd.trans h.equiv.symm with
    map_mul' x y := Subtype.ext <| by
      have hm (z : N ⋊[(N.normalizerMonoidHom).comp (inclusion h.right_le_normalizer)] K) :
          (h.equiv.symm (SemidirectProduct.equivProd z) : G) =
            SemidirectProduct.monoidHomSubgroup h.right_le_normalizer z :=
        (h.coe_equiv_symm_apply _).trans
          (SemidirectProduct.monoidHomSubgroup_apply h.right_le_normalizer z).symm
      exact (hm (x * y)).trans (((SemidirectProduct.monoidHomSubgroup
        h.right_le_normalizer).map_mul x y).trans (congrArg₂ (· * ·) (hm x).symm (hm y).symm)) }

/-- Evaluating {name}`semidirectProductMulEquiv` multiplies the two subgroup components in
{lean}`G`. -/
@[simp]
theorem coe_semidirectProductMulEquiv_apply
    (x : N ⋊[(N.normalizerMonoidHom).comp (inclusion h.right_le_normalizer)] K) :
    (h.semidirectProductMulEquiv x : G) = (x.left : G) * x.right :=
  h.coe_equiv_symm_apply (SemidirectProduct.equivProd x)

/-- Following {name}`semidirectProductMulEquiv` by {lean}`H.subtype` gives
{name}`SemidirectProduct.monoidHomSubgroup`. -/
@[simp]
theorem subtype_comp_semidirectProductMulEquiv :
    H.subtype.comp (MonoidHom.ofClass h.semidirectProductMulEquiv) =
      SemidirectProduct.monoidHomSubgroup h.right_le_normalizer :=
  MonoidHom.ext h.coe_semidirectProductMulEquiv_apply

/-- On the left factor {lean}`N`, {name}`semidirectProductMulEquiv` is the subgroup inclusion
{lean}`N →* H`. -/
@[simp]
theorem semidirectProductMulEquiv_inl (n : N) :
    h.semidirectProductMulEquiv (SemidirectProduct.inl n) = inclusion h.left_le n :=
  Subtype.ext (by simp)

/-- On the right factor {lean}`K`, {name}`semidirectProductMulEquiv` is the subgroup inclusion
{lean}`K →* H`. -/
@[simp]
theorem semidirectProductMulEquiv_inr (k : K) :
    h.semidirectProductMulEquiv (SemidirectProduct.inr k) = inclusion h.right_le k :=
  Subtype.ext (by simp)

/-- Restricting {name}`semidirectProductMulEquiv` to the left factor gives
{lean}`inclusion h.left_le`. -/
@[simp]
theorem semidirectProductMulEquiv_comp_inl :
    (MonoidHom.ofClass h.semidirectProductMulEquiv).comp SemidirectProduct.inl =
      inclusion h.left_le :=
  MonoidHom.ext h.semidirectProductMulEquiv_inl

/-- Restricting {name}`semidirectProductMulEquiv` to the right factor gives
{lean}`inclusion h.right_le`. -/
@[simp]
theorem semidirectProductMulEquiv_comp_inr :
    (MonoidHom.ofClass h.semidirectProductMulEquiv).comp SemidirectProduct.inr =
      inclusion h.right_le :=
  MonoidHom.ext h.semidirectProductMulEquiv_inr

/-- As an equivalence of types, {name}`semidirectProductMulEquiv` is the inverse of {lean}`h.equiv`
modulo {name}`SemidirectProduct.equivProd`. -/
theorem toEquiv_semidirectProductMulEquiv :
    h.semidirectProductMulEquiv.toEquiv = SemidirectProduct.equivProd.trans h.equiv.symm := (rfl)

/-- As an equivalence of types, {lean}`h.semidirectProductMulEquiv.symm` is the local decomposition
{lean}`h.equiv` read in $`N \rtimes K`. -/
theorem toEquiv_semidirectProductMulEquiv_symm :
    h.semidirectProductMulEquiv.symm.toEquiv = h.equiv.trans SemidirectProduct.equivProd.symm :=
  (rfl)

/-- Evaluating {lean}`h.semidirectProductMulEquiv.symm` sends $`x : H` to {lean}`h.equiv x` in
$`N \rtimes K`. -/
theorem semidirectProductMulEquiv_symm_eq_equivProd_symm (x : H) :
    h.semidirectProductMulEquiv.symm x = SemidirectProduct.equivProd.symm (h.equiv x) := (rfl)

/-- The left component of {lean}`h.semidirectProductMulEquiv.symm` is {lean}`h.leftProjection`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_left (x : H) :
    (h.semidirectProductMulEquiv.symm x).left = h.leftProjection x :=
  (h.leftProjection_apply x).symm

/-- The right component of {lean}`h.semidirectProductMulEquiv.symm` is {lean}`h.rightProjection`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_right (x : H) :
    (h.semidirectProductMulEquiv.symm x).right = h.rightProjection x :=
  (h.rightProjection_apply x).symm

/-- {lean}`h.semidirectProductMulEquiv.symm` decomposes an element of {lean}`H` into the product of
its left and right projections inside $`N \rtimes K`. -/
theorem semidirectProductMulEquiv_symm_apply (x : H) :
    h.semidirectProductMulEquiv.symm x =
      SemidirectProduct.inl (h.leftProjection x) * SemidirectProduct.inr (h.rightProjection x) := by
  rw [← SemidirectProduct.inl_left_mul_inr_right (h.semidirectProductMulEquiv.symm x),
    semidirectProductMulEquiv_symm_left, semidirectProductMulEquiv_symm_right]

/-- Projecting {lean}`h.semidirectProductMulEquiv.symm` to the acting subgroup gives
{lean}`h.rightProjection`. -/
@[simp]
theorem rightHom_comp_semidirectProductMulEquiv_symm :
    SemidirectProduct.rightHom.comp (MonoidHom.ofClass h.semidirectProductMulEquiv.symm) =
      h.rightProjection :=
  MonoidHom.ext h.semidirectProductMulEquiv_symm_right

/-- On $`N \le H`, {lean}`h.semidirectProductMulEquiv.symm` agrees with
{name}`SemidirectProduct.inl`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_inclusion_left (n : N) :
    h.semidirectProductMulEquiv.symm (inclusion h.left_le n) = SemidirectProduct.inl n :=
  (MulEquiv.symm_apply_eq _).mpr (h.semidirectProductMulEquiv_inl n).symm

/-- On $`K \le H`, {lean}`h.semidirectProductMulEquiv.symm` agrees with
{name}`SemidirectProduct.inr`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_inclusion_right (k : K) :
    h.semidirectProductMulEquiv.symm (inclusion h.right_le k) = SemidirectProduct.inr k :=
  (MulEquiv.symm_apply_eq _).mpr (h.semidirectProductMulEquiv_inr k).symm

/-- Restricting {lean}`h.semidirectProductMulEquiv.symm` along $`N \le H` gives
{name}`SemidirectProduct.inl`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_comp_inclusion_left :
    (MonoidHom.ofClass h.semidirectProductMulEquiv.symm).comp (inclusion h.left_le) =
      SemidirectProduct.inl :=
  MonoidHom.ext h.semidirectProductMulEquiv_symm_inclusion_left

/-- Restricting {lean}`h.semidirectProductMulEquiv.symm` along $`K \le H` gives
{name}`SemidirectProduct.inr`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_comp_inclusion_right :
    (MonoidHom.ofClass h.semidirectProductMulEquiv.symm).comp (inclusion h.right_le) =
      SemidirectProduct.inr :=
  MonoidHom.ext h.semidirectProductMulEquiv_symm_inclusion_right

/-- Restricting a local complement to an intermediate subgroup $`N \le L \le H` intertwines the
semidirect-product decompositions along the subgroup inclusions. -/
theorem inclusion_comp_semidirectProductMulEquiv_restrict [(N.subgroupOf L).Normal]
    (hNL : N ≤ L) (hLH : L ≤ H) :
    (inclusion hLH).comp (MonoidHom.ofClass (h.restrict hNL hLH).semidirectProductMulEquiv) =
      (MonoidHom.ofClass h.semidirectProductMulEquiv).comp
        (SemidirectProduct.map (MonoidHom.id N) (inclusion inf_le_left) fun _ => by ext; simp) :=
  MonoidHom.ext fun _ => Subtype.ext (by simp)

/-- Restricting a local complement to $`N \le L \le H` intertwines the inverse semidirect-product
decompositions. -/
theorem map_comp_semidirectProductMulEquiv_restrict_symm [(N.subgroupOf L).Normal]
    (hNL : N ≤ L) (hLH : L ≤ H) :
    (SemidirectProduct.map (MonoidHom.id N) (inclusion inf_le_left) fun _ => by ext; simp).comp
        (MonoidHom.ofClass (h.restrict hNL hLH).semidirectProductMulEquiv.symm) =
      (MonoidHom.ofClass h.semidirectProductMulEquiv.symm).comp (inclusion hLH) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (h.restrict hNL hLH).semidirectProductMulEquiv.surjective x
  have hfwd :=
    DFunLike.congr_fun (h.inclusion_comp_semidirectProductMulEquiv_restrict hNL hLH) y
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass] at hfwd ⊢
  rw [MulEquiv.symm_apply_apply, hfwd, MulEquiv.symm_apply_apply]

/-- Identifying {lean}`N.subgroupOf H` with {lean}`N` and {lean}`K.subgroupOf H` with {lean}`K`
intertwines their normalizer actions. -/
theorem subgroupOfEquivOfLe_normalizer_comm (k : K.subgroupOf H) :
    (((N.subgroupOf H).normalizerMonoidHom).comp
        (inclusion ((N.subgroupOf H).normalizer_eq_top ▸ le_top)) k).trans
        (N.subgroupOfEquivOfLe h.left_le) =
      (N.subgroupOfEquivOfLe h.left_le).trans
        (((N.normalizerMonoidHom).comp (inclusion h.right_le_normalizer))
          (K.subgroupOfEquivOfLe h.right_le k)) := by
  ext n
  simp

/-- Under {lean}`N.subgroupOf H ≃* N` and {lean}`K.subgroupOf H ≃* K`, the local isomorphism
{name}`semidirectProductMulEquiv` agrees with {name}`SemidirectProduct.mulEquivSubgroup` applied
inside {lean}`H`. -/
theorem congr_subgroupOfEquivOfLe_trans_semidirectProductMulEquiv :
    (SemidirectProduct.congr (N.subgroupOfEquivOfLe h.left_le) (K.subgroupOfEquivOfLe h.right_le)
        h.subgroupOfEquivOfLe_normalizer_comm).trans h.semidirectProductMulEquiv =
      SemidirectProduct.mulEquivSubgroup h.isComplement'_subgroupOf :=
  MulEquiv.ext fun _ => Subtype.ext (by simp)

end SemidirectProduct

/-- For $`H = \top`, composing the local semidirect-product isomorphism with
{name}`Subgroup.topEquiv` recovers {name}`SemidirectProduct.mulEquivSubgroup`. -/
@[simp]
theorem semidirectProductMulEquiv_top_trans_topEquiv [N.Normal] (h : N.IsLocalComplement K ⊤) :
    h.semidirectProductMulEquiv.trans topEquiv =
      SemidirectProduct.mulEquivSubgroup (isLocalComplement_top_iff.mp h) :=
  MulEquiv.ext fun x =>
    (h.coe_semidirectProductMulEquiv_apply x).trans
      (SemidirectProduct.mulEquivSubgroup_apply (isLocalComplement_top_iff.mp h) x).symm

end IsLocalComplement

namespace IsComplement'

variable [N.Normal] {D : Subgroup G} (h : N.IsComplement' D)

/-- The left component of {lean}`(SemidirectProduct.mulEquivSubgroup h).symm` is the local left
projection on $`\top`. -/
theorem mulEquivSubgroup_symm_left_eq_leftProjection (g : G) :
    ((SemidirectProduct.mulEquivSubgroup h).symm g).left =
      (isLocalComplement_top_iff.mpr h).leftProjection ⟨g, mem_top g⟩ :=
  (SemidirectProduct.mulEquivSubgroup_symm_apply_left h g).trans
    ((isLocalComplement_top_iff.mpr h).leftProjection_top ⟨g, mem_top g⟩).symm

/-- The right component of {lean}`(SemidirectProduct.mulEquivSubgroup h).symm` is the local right
projection on $`\top`. -/
theorem mulEquivSubgroup_symm_right_eq_rightProjection (g : G) :
    ((SemidirectProduct.mulEquivSubgroup h).symm g).right =
      (isLocalComplement_top_iff.mpr h).rightProjection ⟨g, mem_top g⟩ :=
  (SemidirectProduct.mulEquivSubgroup_symm_apply_right h g).trans
    ((isLocalComplement_top_iff.mpr h).rightProjection_top ⟨g, mem_top g⟩).symm

/-- The right component of {lean}`(SemidirectProduct.mulEquivSubgroup h).symm` is given by the
quotient isomorphism {name}`Subgroup.IsComplement'.QuotientMulEquiv`. -/
theorem mulEquivSubgroup_symm_right_eq_quotientMulEquiv (g : G) :
    ((SemidirectProduct.mulEquivSubgroup h).symm g).right = h.symm.QuotientMulEquiv g :=
  (SemidirectProduct.mulEquivSubgroup_symm_apply_right h g).trans
    (h.equiv_snd_eq_quotientMulEquiv g)

end IsComplement'

end Subgroup
