/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Conj
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms between two objects form a torsor under automorphisms

For objects $`X` and $`Y` of a category, the automorphism group $`\operatorname{Aut} Y` acts on the
isomorphisms $`X \cong Y` by postcomposition. As in the group structure of $`\operatorname{Aut} Y`,
whose multiplication agrees with function composition, $`\sigma \cdot e` is $`e` followed by
$`\sigma`, so this is a left action. It is free and transitive: for isomorphisms
$`e_1 e_2 : X \cong Y` the automorphism $`e_1^{-1} \ll\gg e_2` of $`Y` is the unique automorphism
carrying $`e_1` to $`e_2` ({forward}`CategoryTheory.Iso.existsUnique_smul_eq`). When $`X` and $`Y`
are isomorphic, $`X \cong Y` is therefore a torsor under $`\operatorname{Aut} Y`
({forward}`CategoryTheory.Aut.instTorsorIso`).

Symmetrically, $`(\operatorname{Aut} X)^{mop}` acts on $`X \cong Y` by precomposition,
$`op \sigma \cdot e = \sigma \ll\gg e`; this action commutes with the action of
$`\operatorname{Aut} Y` and is also simply transitive
({forward}`CategoryTheory.Iso.existsUnique_op_smul_eq`).

Both actions are free ({forward}`CategoryTheory.Aut.instIsCancelSMulIso`,
{forward}`CategoryTheory.Aut.instIsCancelSMulOpIso`), and they are compatible with the groupoid
operations: {name (full := CategoryTheory.Iso.refl)}`Iso.refl`,
{name (full := CategoryTheory.Iso.symm)}`Iso.symm` and
{name (full := CategoryTheory.Iso.trans)}`Iso.trans` ({forward}`CategoryTheory.Aut.smul_iso_symm`,
{forward}`CategoryTheory.Iso.trans_smul`, and their precomposition counterparts).

Conjugation by an isomorphism $`e : X \cong Y`, which identifies $`\operatorname{Aut} X` with
$`\operatorname{Aut} Y`, is compatible with these actions: $`\operatorname{conjAut}_e(\sigma)` acts
on $`e` as $`\sigma` acts on $`e` by precomposition ({forward}`CategoryTheory.Iso.conjAut_smul`),
and conjugation by a translate of $`e` is conjugation by $`e` composed with an inner automorphism
({forward}`CategoryTheory.Iso.conjAut_smul_iso`, {forward}`CategoryTheory.Iso.conjAut_op_smul_iso`).

For the geometric fibre functors of a Galois category, these isomorphisms are the paths between
base points, and these are the simply transitive actions of the fundamental groups at the two
endpoints on paths.

## Main definitions

* {forward}`CategoryTheory.Aut.instMulActionIso`: the action of $`\operatorname{Aut} Y` on
  $`X \cong Y` by postcomposition.
* {forward}`CategoryTheory.Aut.instTorsorIso`: if $`X \cong Y` is nonempty, it is a torsor under
  $`\operatorname{Aut} Y`.
* {forward}`CategoryTheory.Aut.instMulActionOpIso`: the action of $`(\operatorname{Aut} X)^{mop}` on
  $`X \cong Y` by precomposition.

## Main results

* {forward}`CategoryTheory.Iso.existsUnique_smul_eq`: the action of $`\operatorname{Aut} Y` on
  $`X \cong Y` is simply transitive.
* {forward}`CategoryTheory.Iso.existsUnique_op_smul_eq`: the action of
  $`(\operatorname{Aut} X)^{mop}` on $`X \cong Y` is simply transitive.
* {forward}`CategoryTheory.Iso.conjAut_smul`: conjugation by $`e` is compatible with the actions on
  $`e`.
-/

public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C}

namespace Aut

/-! ### Postcomposition by $`\operatorname{Aut} Y` -/

/-- The automorphism group {lean}`Aut Y` acts on isomorphisms $`X \cong Y` by postcomposition:
$`\sigma \cdot e` is $`e` followed by $`\sigma`. -/
instance instSMulIso : SMul (Aut Y) (X ≅ Y) where
  smul σ e := e ≪≫ σ.asIso

theorem smul_iso_def (σ : Aut Y) (e : X ≅ Y) : σ • e = e ≪≫ σ.asIso :=
  rfl

@[simp]
theorem smul_iso_hom (σ : Aut Y) (e : X ≅ Y) : (σ • e).hom = e.hom ≫ σ.asIso.hom :=
  rfl

@[simp]
theorem smul_iso_inv (σ : Aut Y) (e : X ≅ Y) : (σ • e).inv = σ.asIso.inv ≫ e.inv :=
  rfl

/-- Postcomposition is a left action of {lean}`Aut Y` on $`X \cong Y`, because the multiplication of
{lean}`Aut Y` agrees with function composition. -/
instance instMulActionIso : MulAction (Aut Y) (X ≅ Y) where
  one_smul e := by ext; simp
  mul_smul σ τ e := by ext; simp

/-- The action of {lean}`Aut Y` on $`X \cong Y` by postcomposition is free. -/
instance instIsCancelSMulIso : IsCancelSMul (Aut Y) (X ≅ Y) where
  left_cancel' σ e₁ e₂ h := by
    ext
    exact (cancel_mono σ.asIso.hom).1 (by simpa using congrArg Iso.hom h)
  right_cancel' σ τ e h := by
    ext1
    ext
    exact (cancel_epi e.hom).1 (by simpa using congrArg Iso.hom h)

@[simp]
theorem smul_iso_refl (σ : Aut Y) : σ • Iso.refl Y = σ.asIso := by
  ext; simp

/-- The automorphism $`e_1 /_s e_2` of {lean}`Y` carrying $`e_2` to $`e_1`, namely
$`e_2^{-1} \ll\gg e_1`. -/
instance instSDivIso : SDiv (Aut Y) (X ≅ Y) where
  sdiv e₁ e₂ := .of (e₂.symm ≪≫ e₁)

end Aut

namespace Iso

@[simp]
theorem trans_smul {Z : C} (e : X ≅ Y) (σ : Aut Z) (f : Y ≅ Z) :
    e ≪≫ (σ • f) = σ • (e ≪≫ f) := by
  ext; simp

theorem sdiv_def (e₁ e₂ : X ≅ Y) : (e₁ /ₛ e₂ : Aut Y) = .of (e₂.symm ≪≫ e₁) :=
  rfl

@[simp]
theorem sdiv_asIso (e₁ e₂ : X ≅ Y) : (e₁ /ₛ e₂ : Aut Y).asIso = e₂.symm ≪≫ e₁ :=
  rfl

@[simp]
theorem sdiv_smul (e₁ e₂ : X ≅ Y) : (e₁ /ₛ e₂ : Aut Y) • e₂ = e₁ := by
  ext; simp

end Iso

namespace Aut

@[simp]
theorem smul_sdiv_iso (σ : Aut Y) (e : X ≅ Y) : (σ • e) /ₛ e = σ := by
  ext1; ext; simp

/-- *When {lean}`X` and {lean}`Y` are isomorphic, $`X \cong Y` is a torsor under {lean}`Aut Y`*,
acting by postcomposition. -/
instance instTorsorIso [Nonempty (X ≅ Y)] : Torsor (Aut Y) (X ≅ Y) where
  toMulAction := instMulActionIso
  toSDiv := instSDivIso
  sdiv_smul' := Iso.sdiv_smul
  smul_sdiv' := smul_sdiv_iso

instance instIsPretransitiveIso : MulAction.IsPretransitive (Aut Y) (X ≅ Y) :=
  ⟨fun e₁ e₂ ↦ ⟨e₂ /ₛ e₁, e₂.sdiv_smul e₁⟩⟩

/-! ### Precomposition by $`\operatorname{Aut} X` -/

/-- The opposite of the automorphism group {lean}`Aut X` acts on isomorphisms $`X \cong Y` by
precomposition: $`op \sigma \cdot e` is $`\sigma` followed by $`e`. -/
instance instSMulOpIso : SMul (Aut X)ᵐᵒᵖ (X ≅ Y) where
  smul σ e := σ.unop.asIso ≪≫ e

theorem op_smul_iso_def (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : σ • e = σ.unop.asIso ≪≫ e :=
  rfl

@[simp]
theorem op_smul_iso_hom (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : (σ • e).hom = σ.unop.asIso.hom ≫ e.hom :=
  rfl

@[simp]
theorem op_smul_iso_inv (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : (σ • e).inv = e.inv ≫ σ.unop.asIso.inv :=
  rfl

/-- Precomposition is a left action of {lean}`(Aut X)ᵐᵒᵖ` on $`X \cong Y`. -/
instance instMulActionOpIso : MulAction (Aut X)ᵐᵒᵖ (X ≅ Y) where
  one_smul e := by ext; simp
  mul_smul σ τ e := by ext; simp

/-- The action of {lean}`(Aut X)ᵐᵒᵖ` on $`X \cong Y` by precomposition is free. -/
instance instIsCancelSMulOpIso : IsCancelSMul (Aut X)ᵐᵒᵖ (X ≅ Y) where
  left_cancel' σ e₁ e₂ h := by
    ext
    exact (cancel_epi σ.unop.asIso.hom).1 (by simpa using congrArg Iso.hom h)
  right_cancel' σ τ e h := by
    apply MulOpposite.unop_injective
    ext1
    ext
    exact (cancel_mono e.hom).1 (by simpa using congrArg Iso.hom h)

@[simp]
theorem op_smul_iso_refl (σ : (Aut X)ᵐᵒᵖ) : σ • Iso.refl X = σ.unop.asIso := by
  ext; simp

@[simp]
theorem op_smul_iso_trans {Z : C} (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) (f : Y ≅ Z) :
    (σ • e) ≪≫ f = σ • (e ≪≫ f) := by
  ext; simp

/-- Taking inverses exchanges postcomposition by {lean}`σ` with precomposition by $`\sigma^{-1}`. -/
@[simp]
theorem smul_iso_symm (σ : Aut Y) (e : X ≅ Y) :
    (σ • e).symm = MulOpposite.op σ⁻¹ • e.symm := by
  ext; simp

/-- Taking inverses exchanges precomposition by {lean}`σ` with postcomposition by $`\sigma^{-1}`. -/
@[simp]
theorem op_smul_iso_symm (σ : (Aut X)ᵐᵒᵖ) (e : X ≅ Y) : (σ • e).symm = σ.unop⁻¹ • e.symm := by
  ext; simp

/-- Postcomposing {lean}`e` with an automorphism of {lean}`Y` is precomposing {lean}`f` with it. -/
theorem smul_iso_trans {Z : C} (σ : Aut Y) (e : X ≅ Y) (f : Y ≅ Z) :
    (σ • e) ≪≫ f = e ≪≫ (MulOpposite.op σ • f) := by
  ext; simp

instance instSMulCommClassIso : SMulCommClass (Aut Y) (Aut X)ᵐᵒᵖ (X ≅ Y) where
  smul_comm σ τ e := by ext; simp

instance instSMulCommClassOpIso : SMulCommClass (Aut X)ᵐᵒᵖ (Aut Y) (X ≅ Y) :=
  .symm _ _ _

instance instIsPretransitiveOpIso : MulAction.IsPretransitive (Aut X)ᵐᵒᵖ (X ≅ Y) :=
  ⟨fun e₁ e₂ ↦ ⟨.op (.of (e₂ ≪≫ e₁.symm)), by ext; simp⟩⟩

end Aut

namespace Iso

/-- *The action of {lean}`Aut Y` on $`X \cong Y` is simply transitive*: any two isomorphisms
$`X \cong Y` differ by a unique automorphism of {lean}`Y`. -/
theorem existsUnique_smul_eq (e₁ e₂ : X ≅ Y) : ∃! σ : Aut Y, σ • e₁ = e₂ := by
  refine ⟨e₂ /ₛ e₁, e₂.sdiv_smul e₁, fun σ h ↦ ?_⟩
  rw [← h, Aut.smul_sdiv_iso]

/-- *The action of {lean}`(Aut X)ᵐᵒᵖ` on $`X \cong Y` is simply transitive*: any two isomorphisms
$`X \cong Y` differ by a unique automorphism of {lean}`X`. -/
theorem existsUnique_op_smul_eq (e₁ e₂ : X ≅ Y) :
    ∃! σ : Aut X, MulOpposite.op σ • e₁ = e₂ := by
  refine ⟨.of (e₂ ≪≫ e₁.symm), by ext; simp, fun σ h ↦ ?_⟩
  ext1
  ext
  simp [← h]

/-- Conjugation by $`e : X \cong Y` is compatible with the actions on {lean}`e`: the automorphism
{lean}`e.conjAut σ` of {lean}`Y` acts on {lean}`e` by postcomposition as the automorphism {lean}`σ`
of {lean}`X` acts on {lean}`e` by precomposition. -/
theorem conjAut_smul (e : X ≅ Y) (σ : Aut X) : e.conjAut σ • e = MulOpposite.op σ • e := by
  ext
  simp [Iso.conjAut_apply]

/-- Conjugation by $`\sigma \cdot e` is conjugation by {lean}`e` followed by conjugation by
{lean}`σ` in {lean}`Aut Y`. -/
theorem conjAut_smul_iso (σ : Aut Y) (e : X ≅ Y) (τ : Aut X) :
    (σ • e).conjAut τ = σ * e.conjAut τ * σ⁻¹ := by
  ext1
  ext
  simp [Iso.conjAut_apply]

/-- Conjugation by $`op \sigma \cdot e` is conjugation by {lean}`σ` in {lean}`Aut X` followed by
conjugation by {lean}`e`. -/
theorem conjAut_op_smul_iso (σ : Aut X) (e : X ≅ Y) (τ : Aut X) :
    (MulOpposite.op σ • e).conjAut τ = e.conjAut (σ * τ * σ⁻¹) := by
  ext1
  ext
  simp [Iso.conjAut_apply]

end Iso

end CategoryTheory
