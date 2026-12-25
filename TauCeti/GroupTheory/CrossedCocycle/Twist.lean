/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a semidirect product by a crossed cocycle

Let a monoid $`\Gamma` act on a group $`H` through a monoid homomorphism $`\alpha` from $`\Gamma` to
$`\operatorname{MulAut}(H)`, and let $`c` be a crossed cocycle for $`\alpha`. The *twisted action*
{forward}`TauCeti.CrossedCocycle.twistAction` of $`c` lets $`\gamma` act by
$`x \mapsto c(\gamma) \cdot \alpha(\gamma)(x) \cdot c(\gamma)^{-1}`. When $`\Gamma` is a group, it
is the action of $`\Gamma` on $`H` by conjugation by the splitting
$`\gamma \mapsto (c \gamma, \gamma)` of $`H \rtimes[\alpha] \Gamma`. Hence the twisted semidirect
product is isomorphic to the original one: for every action $`\psi` equal to the twisted action,

$`(x, \gamma) \mapsto (x \cdot c(\gamma)^{-1}, \gamma) : H \rtimes[\alpha] \Gamma \simeq_{*} H \rtimes[\psi] \Gamma`.

The isomorphism is {name}`GroupExtension.Splitting.semidirectProductMulEquiv` of the splitting
attached to $`c`, inverted.

The special case used to compare two forms of an L-group is a homomorphism $`c` from $`\Gamma` to
$`H` whose values are fixed by the action $`\alpha`. It is a crossed cocycle
({name}`TauCeti.CrossedCocycle.ofMonoidHom`) whose twisted action is
$`\gamma \mapsto \alpha(\gamma) \circ \operatorname{Ad}(c(\gamma))`
({forward}`TauCeti.CrossedCocycle.twistAction_ofMonoidHom`). For the dual group $`H = G^\vee` with
its pinned Galois action $`\alpha`, a half Tate character $`\varepsilon` with
$`\varepsilon^2 = \operatorname{cycl}` and $`c = (2\rho) \circ \varepsilon`, the Galois action on
$`G^\vee` obtained by Tannakian descent from the Satake category is
$`\alpha(\gamma) \circ \operatorname{Ad}(c(\gamma))` (Richarz, Proposition 5.6, where
$`\operatorname{Ad}(c(\gamma))` appears as $`\operatorname{Ad} \chi(\gamma)` for the image
$`\chi = \rho \circ \operatorname{cycl}` of $`c` in the adjoint group), so the map
$`(g, \gamma) \mapsto (g \cdot c(\gamma)^{-1}, \gamma)` identifies the L-group for the pinned action
with the L-group for the geometric action. The map
$`(g, \gamma) \mapsto (\operatorname{Ad}(c(\gamma)^{-1})(g), \gamma)` of Richarz, Corollary 5.8, is
not multiplicative in general: on $`(g, \gamma) \cdot (1, \gamma')`, its value and the product of
its values differ by conjugation by $`c \gamma'` in the first coordinate.

## Main definitions

* {forward}`TauCeti.CrossedCocycle.twistAction`: the action
  $`\gamma \mapsto \operatorname{Ad}(c(\gamma)) \circ \alpha(\gamma)` twisted by $`c`.
* {forward}`TauCeti.CrossedCocycle.divEquiv`: division by $`c`,
  $`c' \mapsto (\gamma \mapsto c'(\gamma) \cdot c(\gamma)^{-1})`, is a bijection from the crossed
  cocycles for $`\alpha` onto the crossed cocycles for the twisted action.
* {forward}`TauCeti.CrossedCocycle.twistEquiv`: the bijection $`d \mapsto d \cdot c` from the
  crossed cocycles for the twisted action onto the crossed cocycles for $`\alpha`.
* {forward}`TauCeti.CrossedCocycle.semidirectProductTwistEquiv`: the isomorphism
  $`(x, \gamma) \mapsto (x \cdot c(\gamma)^{-1}, \gamma)` from $`H \rtimes[\alpha] \Gamma` to the
  semidirect product for the twisted action.

## Main results

* {forward}`TauCeti.CrossedCocycle.toSplitting_conjAct`: the twisted action is conjugation by the
  splitting attached to $`c`.
* {forward}`TauCeti.CrossedCocycle.twistAction_smul`: gauge by $`h` conjugates the twisted action by
  $`h`.
* {forward}`TauCeti.CrossedCocycle.divEquiv_smul`: division by $`c` commutes with gauge.
* {forward}`TauCeti.CrossedCocycle.twistAction_ofMonoidHom`: for a homomorphism with fixed values,
  the twisted action is $`\gamma \mapsto \alpha(\gamma) \cdot \operatorname{conj}(c(\gamma))`, with
  {name}`MulAut.conj`.

## References

* J.-P. Serre, _Galois Cohomology_, Springer, 1997, I.5.3 (twisting by a cocycle).
* T. Richarz, _A new approach to the geometric Satake equivalence_, Doc. Math. 19 (2014),
  209–246, Proposition 5.6 and Corollary 5.8.
-/

public section

namespace TauCeti.CrossedCocycle

open SemidirectProduct

variable {Γ H : Type*} [Group H]

/-! ### The twisted action -/

section Monoid

variable [Monoid Γ] {α : Γ →* MulAut H}

/-- The action of {lean}`Γ` on {lean}`H` *twisted* by a crossed cocycle {lean}`c`: $`\gamma` acts by
$`x \mapsto c(\gamma) \cdot \alpha(\gamma)(x) \cdot c(\gamma)^{-1}`, that is, by
$`\operatorname{Ad}(c(\gamma)) \circ \alpha(\gamma)`. -/
def twistAction (c : CrossedCocycle α) : Γ →* MulAut H where
  toFun γ := MulAut.conj (c γ) * α γ
  map_one' := by ext; simp
  map_mul' γ δ := by ext; simp [c.apply_mul, mul_assoc]

@[simp]
theorem twistAction_apply (c : CrossedCocycle α) (γ : Γ) (x : H) :
    c.twistAction γ x = c γ * α γ x * (c γ)⁻¹ :=
  (rfl)

/-- Twisting by the unit crossed cocycle does not change the action. -/
@[simp]
theorem twistAction_one : (1 : CrossedCocycle α).twistAction = α :=
  MonoidHom.ext fun γ ↦ MulEquiv.ext fun x ↦ by simp

/-- Gauge by {lean}`h` conjugates the twisted action by {lean}`h`: twisting by gauge-equivalent
crossed cocycles gives actions that differ by an inner automorphism of {lean}`H`. -/
theorem twistAction_smul (h : H) (c : CrossedCocycle α) (γ : Γ) :
    (h • c).twistAction γ = MulAut.conj h * c.twistAction γ * (MulAut.conj h)⁻¹ :=
  MulEquiv.ext fun x ↦ by simp [mul_assoc]

/-- For a homomorphism with values fixed by {lean}`α`, the twisted action is
$`\alpha(\gamma) \circ \operatorname{Ad}(c(\gamma))`; the two orders of composition agree because
{lean}`α γ` fixes {lean}`c γ`. -/
theorem twistAction_ofMonoidHom (c : Γ →* H) (hc : ∀ γ δ, α γ (c δ) = c δ) (γ : Γ) :
    (ofMonoidHom c hc).twistAction γ = α γ * MulAut.conj (c γ) :=
  MulEquiv.ext fun x ↦ by simp [hc]

/-! ### Division by a crossed cocycle -/

/-- *Division by a crossed cocycle.* The map
$`c' \mapsto (\gamma \mapsto c'(\gamma) \cdot c(\gamma)^{-1})` is a bijection from the crossed
cocycles for {lean}`α` onto the crossed cocycles for the action twisted by {lean}`c`. -/
def divEquiv (c : CrossedCocycle α) : CrossedCocycle α ≃ CrossedCocycle c.twistAction where
  toFun c' := ⟨fun γ ↦ c' γ * (c γ)⁻¹, fun γ δ ↦ by
    rw [c'.apply_mul, c.apply_mul, twistAction_apply, _root_.map_mul, _root_.map_inv]
    group⟩
  invFun n := ⟨fun γ ↦ n γ * c γ, fun γ δ ↦ by
    rw [n.apply_mul, c.apply_mul, twistAction_apply, _root_.map_mul]
    group⟩
  left_inv c' := ext fun γ ↦ by simp
  right_inv n := ext fun γ ↦ by simp

@[simp]
theorem divEquiv_apply_apply (c c' : CrossedCocycle α) (γ : Γ) :
    c.divEquiv c' γ = c' γ * (c γ)⁻¹ :=
  (rfl)

@[simp]
theorem divEquiv_symm_apply_apply (c : CrossedCocycle α) (n : CrossedCocycle c.twistAction)
    (γ : Γ) : c.divEquiv.symm n γ = n γ * c γ :=
  (rfl)

/-- Division of a crossed cocycle by itself is the unit cocycle. -/
@[simp]
theorem divEquiv_self (c : CrossedCocycle α) : c.divEquiv c = 1 :=
  ext fun γ ↦ by simp

/-- *Division commutes with gauge.* -/
@[simp]
theorem divEquiv_smul (c c' : CrossedCocycle α) (h : H) :
    c.divEquiv (h • c') = h • c.divEquiv c' :=
  ext fun γ ↦ by simp [mul_assoc]

end Monoid

/-! ### Crossed cocycles for the twisted action -/

section TwistEquiv

variable [Monoid Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α)

/-- *Twisting of crossed cocycles.* Multiplication by {lean}`c` is a bijection
$`d \mapsto (\gamma \mapsto d(\gamma) \cdot c(\gamma))` from the crossed cocycles for the action
twisted by {lean}`c` onto the crossed cocycles for {lean}`α`. -/
def twistEquiv : CrossedCocycle c.twistAction ≃ CrossedCocycle α where
  toFun d :=
    { toFun γ := d γ * c γ
      map_mul' γ δ := by simp [d.apply_mul, c.apply_mul, mul_assoc] }
  invFun c' :=
    { toFun γ := c' γ * (c γ)⁻¹
      map_mul' γ δ := by simp [c'.apply_mul, c.apply_mul, mul_assoc] }
  left_inv d := ext fun γ ↦ by simp only [coe_mk, mul_inv_cancel_right]
  right_inv c' := ext fun γ ↦ by simp only [coe_mk, inv_mul_cancel_right]

@[simp]
theorem twistEquiv_apply (d : CrossedCocycle c.twistAction) (γ : Γ) :
    c.twistEquiv d γ = d γ * c γ :=
  (rfl)

@[simp]
theorem twistEquiv_symm_apply (c' : CrossedCocycle α) (γ : Γ) :
    c.twistEquiv.symm c' γ = c' γ * (c γ)⁻¹ :=
  (rfl)

/-- The unit crossed cocycle for the twisted action corresponds to {lean}`c`. -/
@[simp]
theorem twistEquiv_one : c.twistEquiv 1 = c :=
  ext fun γ ↦ by simp

/-- The bijection commutes with the gauge action of {lean}`H`. -/
@[simp]
theorem twistEquiv_smul (h : H) (d : CrossedCocycle c.twistAction) :
    c.twistEquiv (h • d) = h • c.twistEquiv d :=
  ext fun γ ↦ by simp [mul_assoc]

end TwistEquiv

/-! ### The twisted semidirect product -/

section Group

variable [Group Γ] {α : Γ →* MulAut H}

/-- The twisted action is the conjugation action of {lean}`Γ` on {lean}`H` through the splitting
$`\gamma \mapsto (c \gamma, \gamma)` of $`H \rtimes[\alpha] \Gamma`. -/
@[simp]
theorem toSplitting_conjAct (c : CrossedCocycle α) : c.toSplitting.conjAct = c.twistAction :=
  MonoidHom.ext fun γ ↦ MulEquiv.ext fun x ↦ (inl_injective (φ := α)) <| by
    rw [← toGroupExtension_inl, GroupExtension.Splitting.inl_conjAct, toGroupExtension_inl]
    ext <;> simp [toSplitting_apply]

/-- The isomorphism $`(x, \gamma) \mapsto (x \cdot c(\gamma)^{-1}, \gamma)` from
$`H \rtimes[\alpha] \Gamma` to the semidirect product for an action {lean}`ψ` equal to the action
twisted by the crossed cocycle {lean}`c`. It is the inverse of
{name}`GroupExtension.Splitting.semidirectProductMulEquiv` for the splitting
$`\gamma \mapsto (c \gamma, \gamma)`. -/
noncomputable def semidirectProductTwistEquiv (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) : H ⋊[α] Γ ≃* H ⋊[ψ] Γ :=
  c.toSplitting.semidirectProductMulEquiv.symm.trans <|
    congr (.refl H) (.refl Γ) fun γ ↦ MulEquiv.ext fun x ↦ by simp [hψ]

@[simp]
theorem semidirectProductTwistEquiv_left (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[α] Γ) :
    (c.semidirectProductTwistEquiv hψ x).left = x.left * (c x.right)⁻¹ := by
  have h := congrArg SemidirectProduct.left
    (c.toSplitting.inl_semidirectProductMulEquiv_symm_left x)
  simp only [toGroupExtension_inl, toGroupExtension_rightHom, left_inl] at h
  simp [semidirectProductTwistEquiv, h, toSplitting_apply]

@[simp]
theorem semidirectProductTwistEquiv_right (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[α] Γ) :
    (c.semidirectProductTwistEquiv hψ x).right = x.right := by
  simp [semidirectProductTwistEquiv, toGroupExtension_rightHom]

@[simp]
theorem semidirectProductTwistEquiv_symm_left (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[ψ] Γ) :
    ((c.semidirectProductTwistEquiv hψ).symm x).left = x.left * c x.right := by
  simp [semidirectProductTwistEquiv, toGroupExtension_inl, toSplitting_apply]

@[simp]
theorem semidirectProductTwistEquiv_symm_right (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[ψ] Γ) :
    ((c.semidirectProductTwistEquiv hψ).symm x).right = x.right := by
  simp [semidirectProductTwistEquiv, toGroupExtension_inl, toSplitting_apply]

/-- The twisting isomorphism is the identity on the normal subgroup {lean}`H`. -/
@[simp]
theorem semidirectProductTwistEquiv_inl (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H) :
    c.semidirectProductTwistEquiv hψ (inl x) = inl x := by
  ext <;> simp

/-- The twisting isomorphism sends the splitting $`\gamma \mapsto (c \gamma, \gamma)` to the
canonical splitting. -/
@[simp]
theorem semidirectProductTwistEquiv_toSplitting (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (γ : Γ) :
    c.semidirectProductTwistEquiv hψ (c.toSplitting γ) = inr γ := by
  ext <;> simp

/-- The twisting isomorphism commutes with the projections to {lean}`Γ`. -/
@[simp]
theorem rightHom_comp_semidirectProductTwistEquiv (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) :
    rightHom.comp (c.semidirectProductTwistEquiv hψ : H ⋊[α] Γ →* H ⋊[ψ] Γ) = rightHom :=
  MonoidHom.ext fun x ↦ by simp

end Group

end TauCeti.CrossedCocycle
