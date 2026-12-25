/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant maps out of a coset space

For a subgroup $`H` of a group $`G` and a $`G`-set $`S`, an equivariant map $`G / H \to S`
($`G`-equivariant) is determined by the image of the base coset, and this image is a point of $`S`
fixed by $`H`. This describes the $`G`-set maps out of a transitive $`G`-set by their evaluation at
one point, and it computes the effect of a change of base point between two coset spaces.

## Main definitions

* {forward}`Subgroup.quotientLift`: the equivariant map $`G / H \to S` ($`G`-equivariant) sending
  the coset of $`x` to $`x \cdot s`, for a point $`s` fixed by $`H`.
* {forward}`Subgroup.quotientHomEquivFixedPoints`: evaluation at the base coset is a bijection
  between $`G / H \to S` ($`G`-equivariant) and the fixed points of $`H` in $`S`.

## Main results

* {forward}`Subgroup.quotientHom_ext`: equivariant maps out of $`G / H` that agree at the base coset
  are equal.
* {forward}`Subgroup.quotientHomEquivFixedPoints_symm_apply_mk`: the inverse of the evaluation sends
  a fixed point $`s` to the map $`x H \mapsto x \cdot s`.
* {forward}`Subgroup.quotientHomEquivFixedPoints_comp`: the evaluation is natural in $`S`.
* {forward}`Subgroup.mk_mem_fixedPoints_quotient_iff`: the coset of $`g` is fixed by $`K` in
  $`G / H` exactly when $`g^{-1} k g \in H` for every $`k \in K`.
* {forward}`Subgroup.quotientHomEquivFixedPoints_comp_quotientLift`: if $`K` fixes the coset of $`g`
  in $`G / H`, then precomposing with the map $`x K \mapsto x g H` and evaluating at $`K` is the
  same as evaluating at $`H` and applying $`g`.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), Section V.1.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H K : Subgroup G) {S : Type*} [MulAction G S]

/-- The equivariant map {lean}`G ⧸ H →[G] S` sending the coset of $`x` to $`x \cdot s`, for a point
{lean}`s` of {lean}`S` fixed by {lean}`H`. -/
def quotientLift (s : S) (hs : s ∈ MulAction.fixedPoints H S) : G ⧸ H →[G] S where
  toFun q := Quotient.liftOn' q (· • s) fun a b hab => by
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have h : (a⁻¹ * b) • s = s := MulAction.mem_fixedPoints.1 hs ⟨a⁻¹ * b, hab'⟩
    calc a • s = a • (a⁻¹ * b) • s := by rw [h]
      _ = b • s := by rw [smul_smul, mul_inv_cancel_left]
  map_smul' g q := Quotient.inductionOn q fun x => mul_smul g x s

variable {H} {s : S} {hs : s ∈ MulAction.fixedPoints H S}

/-- The map {name}`quotientLift` sends the coset of {lean}`x` to $`x \cdot s`. -/
@[simp]
theorem quotientLift_mk (x : G) : H.quotientLift s hs (QuotientGroup.mk x) = x • s :=
  (rfl)

/-- Two equivariant maps out of $`G / H` are equal if they agree at the base coset. -/
@[ext high]
theorem quotientHom_ext {f f' : G ⧸ H →[G] S}
    (h : f (QuotientGroup.mk 1) = f' (QuotientGroup.mk 1)) : f = f' :=
  MulActionHom.ext fun q => QuotientGroup.induction_on q fun x => by
    have hx : x • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk x :=
      congrFun QuotientGroup.smul_mk_one_eq_mk x
    rw [← hx, f.map_smul, f'.map_smul, h]

variable (H)

/-- The coset of {lean}`g` in $`G / H` is fixed by {lean}`K` exactly when
$`g^{-1} \cdot k \cdot g \in H` for each $`k \in K`. -/
theorem mk_mem_fixedPoints_quotient_iff (g : G) :
    (QuotientGroup.mk g : G ⧸ H) ∈ MulAction.fixedPoints K (G ⧸ H) ↔
      ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.smul_def,
    MulAction.Quotient.smul_mk, smul_eq_mul]
  refine forall₂_congr fun k _ => ?_
  rw [eq_comm, QuotientGroup.eq]
  simp only [mul_assoc]

variable (S)

/-- *Equivariant maps out of a coset space*: evaluation at the base coset is a bijection from
the equivariant maps {lean}`G ⧸ H →[G] S` to the points of {lean}`S` fixed by {lean}`H`. -/
def quotientHomEquivFixedPoints : (G ⧸ H →[G] S) ≃ MulAction.fixedPoints H S where
  toFun f := ⟨f (QuotientGroup.mk 1), fun h => by
    rw [Subgroup.smul_def, ← f.map_smul, ← Subgroup.smul_def,
      (mk_mem_fixedPoints_quotient_iff H H 1).2 (by simp) h]⟩
  invFun s := H.quotientLift s.val s.property
  left_inv _ := quotientHom_ext ((quotientLift_mk 1).trans (one_smul G _))
  right_inv _ := Subtype.ext ((quotientLift_mk 1).trans (one_smul G _))

variable {H S}

@[simp]
theorem coe_quotientHomEquivFixedPoints_apply (f : G ⧸ H →[G] S) :
    (H.quotientHomEquivFixedPoints S f : S) = f (QuotientGroup.mk 1) :=
  (rfl)

@[simp]
theorem quotientHomEquivFixedPoints_symm_apply_mk (s : MulAction.fixedPoints H S) (x : G) :
    (H.quotientHomEquivFixedPoints S).symm s (QuotientGroup.mk x) = x • (s : S) :=
  (rfl)

/-- The inverse of the evaluation sends a fixed point {lean}`s` to
{lean}`H.quotientLift s.val s.property`. -/
theorem quotientHomEquivFixedPoints_symm_apply (s : MulAction.fixedPoints H S) :
    (H.quotientHomEquivFixedPoints S).symm s = H.quotientLift s.val s.property :=
  (rfl)

/-- The evaluation {name}`quotientHomEquivFixedPoints` is natural in the {lean}`G`-set {lean}`S`. -/
theorem quotientHomEquivFixedPoints_comp {T : Type*} [MulAction G T] (φ : S →[G] T)
    (f : G ⧸ H →[G] S) :
    (H.quotientHomEquivFixedPoints T (φ.comp f) : T) = φ (H.quotientHomEquivFixedPoints S f : S) :=
  (rfl)

/-- *Change of base point*: let {lean}`K` fix the coset of {lean}`g` in $`G / H`, so that
$`x K \mapsto x g H` is an equivariant map {lean}`G ⧸ K →[G] G ⧸ H`. For an equivariant map
{lean}`f : G ⧸ H →[G] S`, the value at {lean}`K` of the composite is {lean}`g` applied to the value
of {lean}`f` at {lean}`H`. -/
theorem quotientHomEquivFixedPoints_comp_quotientLift (g : G)
    (hg : (QuotientGroup.mk g : G ⧸ H) ∈ MulAction.fixedPoints K (G ⧸ H)) (f : G ⧸ H →[G] S) :
    (K.quotientHomEquivFixedPoints S (f.comp (K.quotientLift _ hg)) : S) =
      g • (H.quotientHomEquivFixedPoints S f : S) := by
  simp only [coe_quotientHomEquivFixedPoints_apply, MulActionHom.comp_apply, quotientLift_mk,
    one_smul]
  rw [← f.map_smul]
  exact congrArg f (congrFun QuotientGroup.smul_mk_one_eq_mk g).symm

end Subgroup
