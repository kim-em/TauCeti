/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Finiteness.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Bases over a product of rings

Let $`V_1` be an $`E_1`-module and $`V_2` an $`E_2`-module. The product ring $`E_1 \times E_2` acts
on $`V_1 \times V_2` componentwise ({forward}`TauCeti.prodModule`). If $`V_1` and $`V_2` have bases
$`b_1`, $`b_2` indexed by the same finite type $`\iota`, then $`(b_1 i, b_2 i)` is a basis of
$`V_1 \times V_2` over $`E_1 \times E_2` ({forward}`Module.Basis.prodModule`), so $`V_1 \times V_2`
is free over $`E_1 \times E_2` when $`V_1` and $`V_2` are free of the same finite rank
({forward}`TauCeti.free_prodModule`). It is finite over $`E_1 \times E_2` whenever $`V_1` and $`V_2`
are finite ({forward}`TauCeti.finite_prodModule`).

## Main definitions

* {forward}`TauCeti.prodModule`: the componentwise module structure of $`V_1 \times V_2` over
  $`E_1 \times E_2`.
* {forward}`Module.Basis.prodModule`: for bases $`b_1` and $`b_2`, the basis $`(b_1 i, b_2 i)`
  of $`V_1 \times V_2` over $`E_1 \times E_2`.

## Main results

* {forward}`TauCeti.prodModule_smul`:
  $`(c_1, c_2) \cdot (v_1, v_2) = (c_1 \cdot v_1, c_2 \cdot v_2)`.
* {forward}`TauCeti.smulCommClass_prodModule`: the componentwise action commutes with commuting
  actions on the factors.
* {forward}`TauCeti.isScalarTower_prodModule`: the componentwise action is compatible with
  compatible actions on the factors.
* {forward}`Module.Basis.prodModule_apply`, {forward}`Module.Basis.prodModule_repr_apply`: the
  vectors and coordinates of {forward}`Module.Basis.prodModule` applied to $`b_1` and $`b_2`.
* {forward}`TauCeti.finite_prodModule`: $`V_1 \times V_2` is finite over $`E_1 \times E_2` if $`V_1`
  and $`V_2` are finite.
* {forward}`TauCeti.free_prodModule`: $`V_1 \times V_2` is free over $`E_1 \times E_2` if $`V_1` and
  $`V_2` are free of the same finite rank.
-/

public section

namespace TauCeti

variable {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] {V₁ V₂ : Type*} [AddCommMonoid V₁]
  [AddCommMonoid V₂] [Module E₁ V₁] [Module E₂ V₂]

variable (E₁ E₂ V₁ V₂) in
/-- The product ring $`E_1 \times E_2` acts on $`V_1 \times V_2` componentwise:
$`(c_1, c_2) \cdot (v_1, v_2) = (c_1 \cdot v_1, c_2 \cdot v_2)`. This is the product module, with
$`E_1 \times E_2` acting on {lean}`V₁` and {lean}`V₂` through the projections. -/
@[instance_reducible]
def prodModule : Module (E₁ × E₂) (V₁ × V₂) :=
  letI := Module.compHom V₁ (RingHom.fst E₁ E₂)
  letI := Module.compHom V₂ (RingHom.snd E₁ E₂)
  Prod.instModule

attribute [local instance] prodModule

@[simp]
theorem prodModule_smul (c : E₁ × E₂) (v : V₁ × V₂) : c • v = (c.1 • v.1, c.2 • v.2) :=
  (rfl)

theorem smulCommClass_prodModule {k : Type*} [Semiring k] [Module k V₁] [Module k V₂]
    [SMulCommClass E₁ k V₁] [SMulCommClass E₂ k V₂] : SMulCommClass (E₁ × E₂) k (V₁ × V₂) :=
  ⟨fun c a v ↦ Prod.ext (smul_comm c.1 a v.1) (smul_comm c.2 a v.2)⟩

/-- If {lean}`F` acts on {lean}`E₁`, {lean}`E₂`, {lean}`V₁` and {lean}`V₂` compatibly with the
actions of {lean}`E₁` on {lean}`V₁` and of {lean}`E₂` on {lean}`V₂`, then the componentwise action
of $`E_1 \times E_2` on $`V_1 \times V_2` is compatible with the action of {lean}`F`. -/
theorem isScalarTower_prodModule {F : Type*} [SMul F E₁] [SMul F E₂] [SMul F V₁] [SMul F V₂]
    [IsScalarTower F E₁ V₁] [IsScalarTower F E₂ V₂] : IsScalarTower F (E₁ × E₂) (V₁ × V₂) :=
  ⟨fun f c v ↦ Prod.ext (smul_assoc f c.1 v.1) (smul_assoc f c.2 v.2)⟩

end TauCeti

attribute [local instance] TauCeti.prodModule TauCeti.smulCommClass_prodModule

namespace Module.Basis

variable {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] {V₁ V₂ : Type*} [AddCommMonoid V₁]
  [AddCommMonoid V₂] [Module E₁ V₁] [Module E₂ V₂] {ι : Type*} [Finite ι]

/-- The basis $`(b_1 i, b_2 i)` of $`V_1 \times V_2` over $`E_1 \times E_2`, for bases {lean}`b₁` of
{lean}`V₁` and {lean}`b₂` of {lean}`V₂` with the same finite index type. -/
noncomputable def prodModule (b₁ : Basis ι E₁ V₁) (b₂ : Basis ι E₂ V₂) :
    Basis ι (E₁ × E₂) (V₁ × V₂) :=
  .ofEquivFun
    { toFun v i := (b₁.equivFun v.1 i, b₂.equivFun v.2 i)
      invFun w := (b₁.equivFun.symm fun i ↦ (w i).1, b₂.equivFun.symm fun i ↦ (w i).2)
      map_add' v w := by ext <;> simp
      map_smul' c v := by ext <;> simp
      left_inv v := by simp only [LinearEquiv.symm_apply_apply]
      right_inv w := by ext <;> simp only [LinearEquiv.apply_symm_apply] }

@[simp]
theorem prodModule_repr_apply (b₁ : Basis ι E₁ V₁) (b₂ : Basis ι E₂ V₂) (v : V₁ × V₂) (i : ι) :
    (b₁.prodModule b₂).repr v i = (b₁.repr v.1 i, b₂.repr v.2 i) := by
  simp [prodModule]

@[simp]
theorem prodModule_apply (b₁ : Basis ι E₁ V₁) (b₂ : Basis ι E₂ V₂) (i : ι) :
    b₁.prodModule b₂ i = (b₁ i, b₂ i) := by
  classical
  have := Fintype.ofFinite ι
  ext <;> simp [prodModule, Pi.single_apply, apply_ite]

end Module.Basis

namespace TauCeti

variable {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] {V₁ V₂ : Type*} [AddCommMonoid V₁]
  [AddCommMonoid V₂] [Module E₁ V₁] [Module E₂ V₂]

/-- If {lean}`V₁` is finite over {lean}`E₁` and {lean}`V₂` is finite over {lean}`E₂`, then
$`V_1 \times V_2` is finite over $`E_1 \times E_2`. -/
theorem finite_prodModule [Module.Finite E₁ V₁] [Module.Finite E₂ V₂] :
    Module.Finite (E₁ × E₂) (V₁ × V₂) := by
  obtain ⟨n₁, f₁, hf₁⟩ := Module.Finite.exists_fin' E₁ V₁
  obtain ⟨n₂, f₂, hf₂⟩ := Module.Finite.exists_fin' E₂ V₂
  -- `(x, y) ↦ (f₁ x.1, f₂ y.2)` from `(E₁ × E₂)ⁿ¹ × (E₁ × E₂)ⁿ²` onto `V₁ × V₂`.
  let f : (Fin n₁ → E₁ × E₂) × (Fin n₂ → E₁ × E₂) →ₗ[E₁ × E₂] V₁ × V₂ :=
    { toFun x := (f₁ fun i ↦ (x.1 i).1, f₂ fun i ↦ (x.2 i).2)
      map_add' x y := Prod.ext (map_add f₁ _ _) (map_add f₂ _ _)
      map_smul' c x := by
        rw [RingHom.id_apply, prodModule_smul]
        exact Prod.ext (map_smul f₁ c.1 _) (map_smul f₂ c.2 _) }
  refine .of_surjective f fun v ↦ ?_
  obtain ⟨a₁, ha₁⟩ := hf₁ v.1
  obtain ⟨a₂, ha₂⟩ := hf₂ v.2
  exact ⟨(fun i ↦ (a₁ i, 0), fun i ↦ (0, a₂ i)), Prod.ext ha₁ ha₂⟩

/-- If {lean}`V₁` and {lean}`V₂` are free of the same finite rank over {lean}`E₁` and {lean}`E₂`,
then $`V_1 \times V_2` is free over $`E_1 \times E_2`, with basis {name}`Module.Basis.prodModule`.
-/
theorem free_prodModule [StrongRankCondition E₁] [StrongRankCondition E₂] [Module.Free E₁ V₁]
    [Module.Finite E₁ V₁] [Module.Free E₂ V₂] [Module.Finite E₂ V₂]
    (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂) : Module.Free (E₁ × E₂) (V₁ × V₂) :=
  .of_basis ((Module.finBasisOfFinrankEq E₁ V₁ rfl).prodModule
    (Module.finBasisOfFinrankEq E₂ V₂ h.symm))

end TauCeti
