/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms and isomorphism classes over a normal intermediate field

Let $`\Omega / K` be a field extension and $`U` a normal intermediate field of $`\Omega / K`. For
intermediate fields $`L_1, L_2` of $`\Omega / K` with $`U \le L_1`, the existence of any
$`K`-algebra homomorphism from $`L_1` to $`L_2` implies $`U \le L_2`
({forward}`IntermediateField.le_of_algHom_of_normal`), and every $`K`-isomorphism
$`e : L_1 \simeq_K L_2` restricts to an automorphism {forward}`IntermediateField.restrictNormalOfLE`
h₁ e of $`U / K` ({forward}`IntermediateField.coe_restrictNormalOfLE_apply`).

For a single intermediate field $`L` with $`h : U \le L`, this restriction is the group homomorphism
$`\operatorname{restrictNormalHom}(\operatorname{inclusion}(h))`, from $`\operatorname{Aut}_K(L)` to
$`\operatorname{Aut}_K(U)`:

* its kernel is the image of $`\operatorname{Aut}_U(\operatorname{extendScalars}(h))` in
  $`\operatorname{Aut}_K(L)`, the $`K`-automorphisms of $`L` fixing $`U` pointwise
  ({forward}`IntermediateField.range_extendScalarsAlgEquivHom_eq_ker`);
* its image consists of the automorphisms of $`U / K` that extend to $`L`
  ({forward}`IntermediateField.mem_range_restrictNormalHom_inclusion_iff`).

This decomposes the automorphism count of $`L / K` into automorphisms over $`U` and extendable
automorphisms of $`U / K` ({forward}`IntermediateField.natCard_algEquiv_eq_mul_of_le`):

$`\#\operatorname{Aut}_K(L) = \#\operatorname{Aut}_U(\operatorname{extendScalars}(h)) \cdot \#\{\tau \in \operatorname{Aut}_K(U) \mid \tau \text{ extends to } L\}`.

Conjugation by any $`K`-isomorphism $`L_1 \simeq_K L_2` carries the $`U`-automorphisms of $`L_1`
onto those of $`L_2` ({forward}`IntermediateField.extendScalarsAlgEquivCongr`), even when
$`\operatorname{Aut}_K(U)` is non-abelian, because conjugation of the identity on $`U` is again the
identity on $`U`.

When the ambient extension $`\Omega / K` is also normal, the $`U`-isomorphism classes of
intermediate fields $`E` of $`\Omega / U` whose underlying $`K`-field
$`\operatorname{restrictScalars}_K(E)` is $`K`-isomorphic to $`L` correspond bijectively to the left
cosets
$`\operatorname{Aut}_K(U) / \operatorname{range}(\operatorname{restrictNormalHom}(\operatorname{inclusion}(h)))`
({forward}`IntermediateField.restrictNormalCoset_eq_iff`,
{forward}`IntermediateField.exists_restrictNormalCoset_eq`,
{forward}`IntermediateField.restrictNormalCosetEquiv`), giving the orbit-size formula
{forward}`IntermediateField.ncard_isomorphic_restrictScalars_mul_natCard_eq`.

## Main definitions

* {forward}`IntermediateField.restrictNormalOfLE`: the automorphism of $`U / K` induced by
  $`e : L_1 \simeq_K L_2` when $`U \le L_1` and $`U / K` is normal.
* {forward}`IntermediateField.extendScalarsAlgEquivCongr`: the group isomorphism
  $`\operatorname{Aut}_U(\operatorname{extendScalars}(h_1)) \simeq_{*} \operatorname{Aut}_U(\operatorname{extendScalars}(h_2))`
  induced by conjugation along $`e : L_1 \simeq_K L_2`.
* {forward}`IntermediateField.restrictNormalCoset`: the invariant in
  $`\operatorname{Aut}_K(U) / \operatorname{range}(\operatorname{restrictNormalHom}(\operatorname{inclusion}(h)))`
  attached to $`E \in \operatorname{IntermediateField}(U, \Omega)` with
  $`\operatorname{Nonempty}(L \simeq_K \operatorname{restrictScalars}_K(E))`.
* {forward}`IntermediateField.restrictNormalCosetEquiv`: bijection between $`U`-isomorphism
  representatives in the $`K`-isomorphism class of $`L` and
  $`\operatorname{Aut}_K(U) / \operatorname{range}(\operatorname{restrictNormalHom}(\operatorname{inclusion}(h)))`.

## Main results

* {forward}`IntermediateField.le_of_algHom_of_normal`: if $`U / K` is normal and $`U \le L_1`, then
  $`U \le L_2` whenever there is a $`K`-algebra homomorphism from $`L_1` to $`L_2`.
* {forward}`IntermediateField.natCard_algEquiv_eq_mul_of_le`: decomposition of
  $`\#\operatorname{Aut}_K(L)` along a normal intermediate field $`U \le L`.
* {forward}`IntermediateField.natCard_algEquiv_eq_mul_of_normal`: when $`L / K` is also normal,
  every automorphism of $`U / K` extends to $`L`, so
  $`\#\operatorname{Aut}_K(L) = \#\operatorname{Aut}_U(\operatorname{extendScalars}(h)) \cdot \#\operatorname{Aut}_K(U)`.
* {forward}`IntermediateField.restrictNormalCoset_eq_iff`: two intermediate fields of $`\Omega / U`
  in the $`K`-isomorphism class of $`L` have the same coset invariant if and only if they are
  $`U`-isomorphic.
* {forward}`IntermediateField.ncard_isomorphic_restrictScalars_mul_natCard_eq`: the number of
  $`U`-isomorphism classes inside the $`K`-isomorphism class of $`L`, times the number of extendable
  automorphisms of $`U / K`, equals $`\#\operatorname{Aut}_K(U)`.
-/

public section
noncomputable section

open TauCeti

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-! ### Restriction to a normal intermediate field and automorphism count -/

section Normal

variable {U L L₁ L₂ L₃ : IntermediateField K Ω} [Normal K U]

/-- If $`U / K` is normal, $`U \le L_1`, and there is a {lean}`K`-algebra homomorphism
{lean}`L₁ →ₐ[K] L₂`, then $`U \le L_2`. -/
theorem le_of_algHom_of_normal (h₁ : U ≤ L₁) (f : L₁ →ₐ[K] L₂) : U ≤ L₂ := by
  rw [← (L₂.val.comp (f.comp (inclusion h₁))).fieldRange_of_normal]
  rintro _ ⟨x, rfl⟩
  exact (f (inclusion h₁ x)).property

/-- The automorphism of a normal intermediate field $`U / K` induced by a {lean}`K`-isomorphism
{lean}`e : L₁ ≃ₐ[K] L₂` when $`U \le L_1`. On elements of {lean}`U` it acts as {lean}`e`. -/
def restrictNormalOfLE (h₁ : U ≤ L₁) (e : L₁ ≃ₐ[K] L₂) : U ≃ₐ[K] U :=
  (L₂.val.comp (e.toAlgHom.comp (inclusion h₁))).restrictNormal' U

@[simp]
theorem coe_restrictNormalOfLE_apply (h₁ : U ≤ L₁) (e : L₁ ≃ₐ[K] L₂) (x : U) :
    (restrictNormalOfLE h₁ e x : Ω) = e ⟨x.val, h₁ x.property⟩ := by
  have hx : inclusion h₁ x = ⟨x.val, h₁ x.property⟩ := Subtype.ext rfl
  rw [← algebraMap_apply U]
  simp [restrictNormalOfLE, AlgHom.restrictNormal', hx]

/-- {lean}`restrictNormalOfLE h₁ e` is characterized by agreeing with {lean}`e` on every element of
{lean}`U`. -/
theorem restrictNormalOfLE_eq_iff (h₁ : U ≤ L₁) (e : L₁ ≃ₐ[K] L₂) {τ : U ≃ₐ[K] U} :
    restrictNormalOfLE h₁ e = τ ↔ ∀ x : U, (e ⟨x.val, h₁ x.property⟩ : Ω) = τ x := by
  refine ⟨fun h x ↦ h ▸ (coe_restrictNormalOfLE_apply h₁ e x).symm, fun h ↦ ?_⟩
  ext x
  exact (coe_restrictNormalOfLE_apply h₁ e x).trans (h x)

@[simp]
theorem restrictNormalOfLE_refl (h : U ≤ L) :
    restrictNormalOfLE h (AlgEquiv.refl : L ≃ₐ[K] L) = 1 := by
  rw [restrictNormalOfLE_eq_iff]
  intro x
  rfl

/-- Composition of {lean}`K`-isomorphisms reverses into group multiplication in {lean}`U ≃ₐ[K] U`,
since $`(\tau_2 * \tau_1)(x) = \tau_2(\tau_1(x)) = \operatorname{trans}(\tau_1, \tau_2)(x)`. -/
theorem restrictNormalOfLE_trans (h₁ : U ≤ L₁) (h₂ : U ≤ L₂) (e₁ : L₁ ≃ₐ[K] L₂)
    (e₂ : L₂ ≃ₐ[K] L₃) :
    restrictNormalOfLE h₁ (e₁.trans e₂) =
      restrictNormalOfLE h₂ e₂ * restrictNormalOfLE h₁ e₁ := by
  rw [restrictNormalOfLE_eq_iff]
  intro x
  have hx : (⟨(restrictNormalOfLE h₁ e₁ x : Ω), h₂ (restrictNormalOfLE h₁ e₁ x).property⟩ : L₂) =
      e₁ ⟨x.val, h₁ x.property⟩ := Subtype.ext (coe_restrictNormalOfLE_apply h₁ e₁ x)
  rw [AlgEquiv.mul_apply, coe_restrictNormalOfLE_apply, hx, AlgEquiv.trans_apply]

@[simp]
theorem restrictNormalOfLE_symm (h₁ : U ≤ L₁) (h₂ : U ≤ L₂) (e : L₁ ≃ₐ[K] L₂) :
    restrictNormalOfLE h₂ e.symm = (restrictNormalOfLE h₁ e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← restrictNormalOfLE_trans h₁ h₂ e e.symm, AlgEquiv.self_trans_symm, restrictNormalOfLE_refl]

/-- On {lean}`K`-automorphisms of a single intermediate field {lean}`L` containing {lean}`U`,
{lean}`restrictNormalOfLE h` agrees with {lean}`(inclusion h).restrictNormalHom`. -/
theorem restrictNormalOfLE_eq_restrictNormalHom (h : U ≤ L) (σ : L ≃ₐ[K] L) :
    restrictNormalOfLE h σ = (inclusion h).restrictNormalHom σ := by
  rw [restrictNormalOfLE_eq_iff]
  intro x
  have hx : inclusion h x = ⟨x.val, h x.property⟩ := Subtype.ext rfl
  rw [← hx]
  exact congrArg Subtype.val ((inclusion h).restrictNormalHom_commutes σ x).symm

/-- The image of {lean}`extendScalarsAlgEquivHom h` is the kernel of
{lean}`(inclusion h).restrictNormalHom`. -/
theorem range_extendScalarsAlgEquivHom_eq_ker (h : U ≤ L) :
    (extendScalarsAlgEquivHom h).range = (inclusion h).restrictNormalHom.ker := by
  ext σ
  rw [mem_range_extendScalarsAlgEquivHom_iff, MonoidHom.mem_ker,
    ← restrictNormalOfLE_eq_restrictNormalHom, restrictNormalOfLE_eq_iff]
  rfl

@[simp]
theorem restrictNormalOfLE_extendScalarsAlgEquivHom (h : U ≤ L)
    (f : extendScalars h ≃ₐ[U] extendScalars h) :
    restrictNormalOfLE h (extendScalarsAlgEquivHom h f) = 1 := by
  rw [restrictNormalOfLE_eq_restrictNormalHom, ← MonoidHom.mem_ker,
    ← range_extendScalarsAlgEquivHom_eq_ker]
  exact ⟨f, rfl⟩

@[simp]
theorem restrictNormalHom_inclusion_extendScalarsAlgEquivHom (h : U ≤ L)
    (f : extendScalars h ≃ₐ[U] extendScalars h) :
    (inclusion h).restrictNormalHom (extendScalarsAlgEquivHom h f) = 1 := by
  rw [← restrictNormalOfLE_eq_restrictNormalHom, restrictNormalOfLE_extendScalarsAlgEquivHom]

/-- An automorphism {lean}`τ` of $`U / K` lies in the range of
{lean}`(inclusion h).restrictNormalHom` precisely when it extends to a {lean}`K`-automorphism of
{lean}`L`. -/
theorem mem_range_restrictNormalHom_inclusion_iff (h : U ≤ L) {τ : U ≃ₐ[K] U} :
    τ ∈ (inclusion h).restrictNormalHom.range ↔
      ∃ σ : L ≃ₐ[K] L, ∀ x : U, (σ ⟨x.val, h x.property⟩ : Ω) = τ x := by
  simp only [MonoidHom.mem_range, ← restrictNormalOfLE_eq_restrictNormalHom,
    restrictNormalOfLE_eq_iff]

/-- Conjugating by a {lean}`K`-isomorphism {lean}`e : L₁ ≃ₐ[K] L₂` identifies the
{lean}`U`-automorphism group of {lean}`extendScalars h₁` with that of {lean}`extendScalars h₂`. Even
when {lean}`U ≃ₐ[K] U` is non-abelian, an automorphism fixing {lean}`U` pointwise restricts to $`1`
on {lean}`U`, and any conjugate of $`1` in {lean}`U ≃ₐ[K] U` is still $`1`. -/
def extendScalarsAlgEquivCongr (h₁ : U ≤ L₁) (h₂ : U ≤ L₂) (e : L₁ ≃ₐ[K] L₂) :
    (extendScalars h₁ ≃ₐ[U] extendScalars h₁) ≃*
      (extendScalars h₂ ≃ₐ[U] extendScalars h₂) := by
  have hconj : ∀ {M₁ M₂ : IntermediateField K Ω} (hm₁ : U ≤ M₁) (hm₂ : U ≤ M₂) (g : M₁ ≃ₐ[K] M₂)
      (f : extendScalars hm₁ ≃ₐ[U] extendScalars hm₁),
      ∀ x : U,
        ((g.symm.trans ((extendScalarsAlgEquivHom hm₁ f).trans g)) ⟨x.val, hm₂ x.property⟩ : Ω) =
          x := by
    intro M₁ M₂ hm₁ hm₂ g f
    have hres : restrictNormalOfLE hm₂
        (g.symm.trans ((extendScalarsAlgEquivHom hm₁ f).trans g)) = 1 := by
      rw [restrictNormalOfLE_trans hm₂ hm₁, restrictNormalOfLE_trans hm₁ hm₁,
        restrictNormalOfLE_symm hm₁ hm₂, restrictNormalOfLE_extendScalarsAlgEquivHom, mul_one,
        mul_inv_cancel]
    exact (restrictNormalOfLE_eq_iff hm₂ _).1 hres
  refine
    { toFun f := (extendScalarsAlgEquivEquiv h₂ h₂).symm
        ⟨e.symm.trans ((extendScalarsAlgEquivHom h₁ f).trans e), hconj h₁ h₂ e f⟩
      invFun f := (extendScalarsAlgEquivEquiv h₁ h₁).symm
        ⟨e.trans ((extendScalarsAlgEquivHom h₂ f).trans e.symm), hconj h₂ h₁ e.symm f⟩
      left_inv f := by
        ext x
        simp
      right_inv f := by
        ext x
        simp
      map_mul' f g := by
        ext x
        simp }

@[simp]
theorem coe_extendScalarsAlgEquivCongr_apply (h₁ : U ≤ L₁) (h₂ : U ≤ L₂) (e : L₁ ≃ₐ[K] L₂)
    (f : extendScalars h₁ ≃ₐ[U] extendScalars h₁) (x : extendScalars h₂) :
    (extendScalarsAlgEquivCongr h₁ h₂ e f x : Ω) =
      e (extendScalarsAlgEquivHom h₁ f (e.symm ⟨x.val, x.property⟩)) := by
  simp [extendScalarsAlgEquivCongr]

@[simp]
theorem extendScalarsAlgEquivHom_extendScalarsAlgEquivCongr (h₁ : U ≤ L₁) (h₂ : U ≤ L₂)
    (e : L₁ ≃ₐ[K] L₂) (f : extendScalars h₁ ≃ₐ[U] extendScalars h₁) :
    extendScalarsAlgEquivHom h₂ (extendScalarsAlgEquivCongr h₁ h₂ e f) =
      e.symm.trans ((extendScalarsAlgEquivHom h₁ f).trans e) := by
  ext x
  simp

@[simp]
theorem extendScalarsAlgEquivCongr_symm (h₁ : U ≤ L₁) (h₂ : U ≤ L₂) (e : L₁ ≃ₐ[K] L₂) :
    (extendScalarsAlgEquivCongr h₁ h₂ e).symm = extendScalarsAlgEquivCongr h₂ h₁ e.symm := by
  ext f x
  simp [extendScalarsAlgEquivCongr]

@[simp]
theorem extendScalarsAlgEquivCongr_refl (h : U ≤ L) :
    extendScalarsAlgEquivCongr h h AlgEquiv.refl = MulEquiv.refl _ := by
  ext f x
  simp

@[simp]
theorem extendScalarsAlgEquivCongr_trans (h₁ : U ≤ L₁) (h₂ : U ≤ L₂) (h₃ : U ≤ L₃)
    (e₁ : L₁ ≃ₐ[K] L₂) (e₂ : L₂ ≃ₐ[K] L₃) :
    (extendScalarsAlgEquivCongr h₁ h₂ e₁).trans (extendScalarsAlgEquivCongr h₂ h₃ e₂) =
      extendScalarsAlgEquivCongr h₁ h₃ (e₁.trans e₂) := by
  ext f x
  simp

/-- Two {lean}`K`-isomorphic intermediate fields containing a normal $`U / K` have the same number
of {lean}`U`-automorphisms. -/
theorem natCard_extendScalars_algEquiv_eq_of_algEquiv (h₁ : U ≤ L₁) (h₂ : U ≤ L₂)
    (e : L₁ ≃ₐ[K] L₂) :
    Nat.card (extendScalars h₁ ≃ₐ[U] extendScalars h₁) =
      Nat.card (extendScalars h₂ ≃ₐ[U] extendScalars h₂) :=
  Nat.card_congr (extendScalarsAlgEquivCongr h₁ h₂ e).toEquiv

/-- If {lean}`E` is an intermediate field of $`\Omega / U` whose restriction of scalars
{lean}`E.restrictScalars K` is {lean}`K`-isomorphic to {lean}`L`, then {lean}`E` has the same number
of {lean}`U`-automorphisms as {lean}`extendScalars h`. -/
theorem natCard_extendScalars_algEquiv_eq_of_algEquiv_restrictScalars (h : U ≤ L)
    {E : IntermediateField U Ω} (e : L ≃ₐ[K] E.restrictScalars K) :
    Nat.card (extendScalars h ≃ₐ[U] extendScalars h) = Nat.card (E ≃ₐ[U] E) := by
  have hE : U ≤ E.restrictScalars K := fun x hx ↦ E.algebraMap_mem ⟨x, hx⟩
  have heq : extendScalars hE = E := (extendScalars.orderIso U).apply_symm_apply E
  rw [natCard_extendScalars_algEquiv_eq_of_algEquiv h hE e, heq]

/-- *Decomposition of the automorphism count along a normal intermediate field.* For an intermediate
field {lean}`L` of $`\Omega / K` containing a normal $`U / K`,
$`\#\operatorname{Aut}_K(L) = \#\operatorname{Aut}_U(\operatorname{extendScalars}(h)) \cdot \#\{\tau \in \operatorname{Aut}_K(U) \mid \tau \text{ extends to } L\}`.
No finiteness or separability hypothesis is needed. -/
theorem natCard_algEquiv_eq_mul_of_le (h : U ≤ L) :
    Nat.card (L ≃ₐ[K] L) =
      Nat.card (extendScalars h ≃ₐ[U] extendScalars h) *
        Nat.card {τ : U ≃ₐ[K] U //
          ∃ σ : L ≃ₐ[K] L, ∀ x : U, (σ ⟨x.val, h x.property⟩ : Ω) = τ x} := by
  rw [← Subgroup.card_ker_mul_card_range (inclusion h).restrictNormalHom,
    ← range_extendScalarsAlgEquivHom_eq_ker h]
  congr 1
  · exact (Nat.card_congr (Equiv.ofInjective _ (extendScalarsAlgEquivHom_injective h))).symm
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
      mem_range_restrictNormalHom_inclusion_iff h)

/-- When $`L / K` is also normal, every automorphism of $`U / K` extends to {lean}`L`, so
$`\#\operatorname{Aut}_K(L) = \#\operatorname{Aut}_U(\operatorname{extendScalars}(h)) \cdot \#\operatorname{Aut}_K(U)`.
-/
theorem natCard_algEquiv_eq_mul_of_normal [Normal K L] (h : U ≤ L) :
    Nat.card (L ≃ₐ[K] L) =
      Nat.card (extendScalars h ≃ₐ[U] extendScalars h) * Nat.card (U ≃ₐ[K] U) := by
  rw [← Subgroup.card_ker_mul_card_of_surjective (inclusion h).restrictNormalHom_surjective,
    ← range_extendScalarsAlgEquivHom_eq_ker h]
  congr 1
  exact (Nat.card_congr (Equiv.ofInjective _ (extendScalarsAlgEquivHom_injective h))).symm

end Normal

/-! ### Galois orbits of $`U`-isomorphism classes inside a $`K`-isomorphism class -/

section Coset

variable {U L : IntermediateField K Ω} [Normal K U]

/-- For an intermediate field {lean}`E` of $`\Omega / U` whose restriction of scalars
{lean}`E.restrictScalars K` is {lean}`K`-isomorphic to {lean}`L` (where $`h : U \le L`), any
{lean}`K`-isomorphism $`e` : {lean}`L ≃ₐ[K] E.restrictScalars K` restricts to an element of
{lean}`U ≃ₐ[K] U` whose left coset modulo {lean}`(inclusion h).restrictNormalHom.range` depends only
on the {lean}`U`-isomorphism class of {lean}`E`. -/
def restrictNormalCoset (h : U ≤ L) (E : IntermediateField U Ω)
    (hE : Nonempty (L ≃ₐ[K] E.restrictScalars K)) :
    (U ≃ₐ[K] U) ⧸ (inclusion h).restrictNormalHom.range :=
  QuotientGroup.mk (restrictNormalOfLE h (Classical.choice hE))

/-- Any choice of {lean}`K`-isomorphism {lean}`e : L ≃ₐ[K] E.restrictScalars K` computes
{lean}`restrictNormalCoset h E hE`. -/
theorem restrictNormalCoset_eq_mk (h : U ≤ L) {E : IntermediateField U Ω}
    (hE : Nonempty (L ≃ₐ[K] E.restrictScalars K)) (e : L ≃ₐ[K] E.restrictScalars K) :
    restrictNormalCoset h E hE = QuotientGroup.mk (restrictNormalOfLE h e) := by
  let e₀ := Classical.choice hE
  have hE_le : U ≤ E.restrictScalars K := fun x hx ↦ E.algebraMap_mem ⟨x, hx⟩
  rw [restrictNormalCoset, QuotientGroup.eq, MonoidHom.mem_range]
  refine ⟨e.trans e₀.symm, ?_⟩
  rw [← restrictNormalOfLE_eq_restrictNormalHom, restrictNormalOfLE_trans h hE_le,
    restrictNormalOfLE_symm h hE_le]

@[simp]
theorem restrictNormalCoset_extendScalars (h : U ≤ L)
    (hE : Nonempty (L ≃ₐ[K] (extendScalars h).restrictScalars K)) :
    restrictNormalCoset h (extendScalars h) hE = QuotientGroup.mk 1 := by
  let e : L ≃ₐ[K] (extendScalars h).restrictScalars K :=
    equivOfEq (extendScalars_restrictScalars h).symm
  have he : restrictNormalOfLE h e = 1 := (restrictNormalOfLE_eq_iff h e).2 fun _ ↦ rfl
  rw [restrictNormalCoset_eq_mk h hE e, he]

/-- *Coset classification of {lean}`U`-isomorphism classes inside a {lean}`K`-isomorphism class.*
Two intermediate fields $`E_1, E_2` of $`\Omega / U` whose underlying {lean}`K`-fields are
{lean}`K`-isomorphic to {lean}`L` have the same coset in
{lean}`(U ≃ₐ[K] U) ⧸ (inclusion h).restrictNormalHom.range` if and only if {lean}`E₁` and {lean}`E₂`
are {lean}`U`-isomorphic. -/
theorem restrictNormalCoset_eq_iff (h : U ≤ L) {E₁ E₂ : IntermediateField U Ω}
    (h₁ : Nonempty (L ≃ₐ[K] E₁.restrictScalars K))
    (h₂ : Nonempty (L ≃ₐ[K] E₂.restrictScalars K)) :
    restrictNormalCoset h E₁ h₁ = restrictNormalCoset h E₂ h₂ ↔ Nonempty (E₁ ≃ₐ[U] E₂) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have hle₁ : U ≤ E₁.restrictScalars K := fun x hx ↦ E₁.algebraMap_mem ⟨x, hx⟩
  have hle₂ : U ≤ E₂.restrictScalars K := fun x hx ↦ E₂.algebraMap_mem ⟨x, hx⟩
  have hext₁ : extendScalars hle₁ = E₁ := (extendScalars.orderIso U).apply_symm_apply E₁
  have hext₂ : extendScalars hle₂ = E₂ := (extendScalars.orderIso U).apply_symm_apply E₂
  have hiso : Nonempty (extendScalars hle₁ ≃ₐ[U] extendScalars hle₂) ↔ Nonempty (E₁ ≃ₐ[U] E₂) := by
    rw [hext₁, hext₂]
  rw [restrictNormalCoset_eq_mk h ⟨e₁⟩ e₁, restrictNormalCoset_eq_mk h ⟨e₂⟩ e₂,
    QuotientGroup.eq, ← hiso, nonempty_extendScalars_algEquiv_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(σ.trans e₁).symm.trans e₂, ?_⟩
    have h1 : restrictNormalOfLE hle₁ ((σ.trans e₁).symm.trans e₂) = 1 := by
      rw [restrictNormalOfLE_trans hle₁ h, restrictNormalOfLE_symm h hle₁,
        restrictNormalOfLE_trans h h, restrictNormalOfLE_eq_restrictNormalHom, hσ,
        mul_inv_cancel_left, mul_inv_cancel]
    exact (restrictNormalOfLE_eq_iff hle₁ _).1 h1
  · rintro ⟨f, hf⟩
    have hf_one : restrictNormalOfLE hle₁ f = 1 :=
      (restrictNormalOfLE_eq_iff hle₁ f).2 hf
    refine ⟨e₂.trans (f.symm.trans e₁.symm), ?_⟩
    rw [← restrictNormalOfLE_eq_restrictNormalHom, restrictNormalOfLE_trans h hle₂,
      restrictNormalOfLE_trans hle₂ hle₁, restrictNormalOfLE_symm hle₁ hle₂,
      restrictNormalOfLE_symm h hle₁, hf_one, inv_one, mul_one]

/-- When the ambient extension $`\Omega / K` is normal, every coset in
{lean}`(U ≃ₐ[K] U) ⧸ (inclusion h).restrictNormalHom.range` is realized by some
$`E \in \operatorname{IntermediateField}(U, \Omega)` whose restriction of scalars is
{lean}`K`-isomorphic to {lean}`L`: lifting $`\tau` : {lean}`U ≃ₐ[K] U` to {lean}`Ω ≃ₐ[K] Ω` and
mapping {lean}`L` along the lift produces an intermediate field containing {lean}`U` with coset
$`\tau`. -/
theorem exists_restrictNormalCoset_eq [Normal K Ω] (h : U ≤ L)
    (c : (U ≃ₐ[K] U) ⧸ (inclusion h).restrictNormalHom.range) :
    ∃ (E : IntermediateField U Ω) (hE : Nonempty (L ≃ₐ[K] E.restrictScalars K)),
      restrictNormalCoset h E hE = c := by
  induction c using QuotientGroup.induction_on with
  | H τ =>
    let g : Ω ≃ₐ[K] Ω := τ.liftNormal Ω
    let e₀ : L ≃ₐ[K] L.map g.toAlgHom := intermediateFieldMap g L
    have hM : U ≤ L.map g.toAlgHom := le_of_algHom_of_normal h e₀
    let e₁ : L ≃ₐ[K] (extendScalars hM).restrictScalars K :=
      e₀.trans (equivOfEq (extendScalars_restrictScalars hM).symm)
    refine ⟨extendScalars hM, ⟨e₁⟩, ?_⟩
    rw [restrictNormalCoset_eq_mk h ⟨e₁⟩ e₁]
    congr 1
    rw [restrictNormalOfLE_eq_iff]
    intro x
    exact τ.liftNormal_commutes Ω x

/-- If {lean}`R` contains a unique {lean}`U`-isomorphic representative of every
$`E \in \operatorname{IntermediateField}(U, \Omega)` with
$`\operatorname{Nonempty}(L \simeq_K \operatorname{restrictScalars}_K(E))`, then
{lean}`restrictNormalCoset h` gives a bijection from the members of {lean}`R` in the
{lean}`K`-isomorphism class of {lean}`L` onto
{lean}`(U ≃ₐ[K] U) ⧸ (inclusion h).restrictNormalHom.range`. -/
def restrictNormalCosetEquiv [Normal K Ω] (h : U ≤ L) {R : Set (IntermediateField U Ω)}
    (hR : ∀ E : IntermediateField U Ω, Nonempty (L ≃ₐ[K] E.restrictScalars K) →
      ∃! F, F ∈ R ∧ Nonempty (E ≃ₐ[U] F)) :
    {E : IntermediateField U Ω // E ∈ R ∧ Nonempty (L ≃ₐ[K] E.restrictScalars K)} ≃
      ((U ≃ₐ[K] U) ⧸ (inclusion h).restrictNormalHom.range) := by
  refine Equiv.ofBijective (fun E ↦ restrictNormalCoset h E.val E.property.2) ⟨?_, ?_⟩
  · rintro ⟨E₁, hR₁, hL₁⟩ ⟨E₂, hR₂, hL₂⟩ heq
    have hiso : Nonempty (E₁ ≃ₐ[U] E₂) := (restrictNormalCoset_eq_iff h hL₁ hL₂).1 heq
    exact Subtype.ext (((hR E₁ hL₁).unique ⟨hR₁, ⟨.refl⟩⟩ ⟨hR₂, hiso⟩))
  · intro c
    obtain ⟨E, ⟨e⟩, rfl⟩ := exists_restrictNormalCoset_eq h c
    obtain ⟨F, ⟨hFR, ⟨f⟩⟩, -⟩ := hR E ⟨e⟩
    have hLF : Nonempty (L ≃ₐ[K] F.restrictScalars K) :=
      ⟨e.trans (restrictScalarsAlgEquivEquiv K E F f).val⟩
    exact ⟨⟨F, hFR, hLF⟩, ((restrictNormalCoset_eq_iff h ⟨e⟩ hLF).2 ⟨f⟩).symm⟩

@[simp]
theorem restrictNormalCosetEquiv_apply [Normal K Ω] (h : U ≤ L)
    {R : Set (IntermediateField U Ω)}
    (hR : ∀ E : IntermediateField U Ω, Nonempty (L ≃ₐ[K] E.restrictScalars K) →
      ∃! F, F ∈ R ∧ Nonempty (E ≃ₐ[U] F))
    (E : {E : IntermediateField U Ω // E ∈ R ∧ Nonempty (L ≃ₐ[K] E.restrictScalars K)}) :
    restrictNormalCosetEquiv h hR E = restrictNormalCoset h E.val E.property.2 :=
  (rfl)

@[simp]
theorem restrictNormalCoset_restrictNormalCosetEquiv_symm [Normal K Ω] (h : U ≤ L)
    {R : Set (IntermediateField U Ω)}
    (hR : ∀ E : IntermediateField U Ω, Nonempty (L ≃ₐ[K] E.restrictScalars K) →
      ∃! F, F ∈ R ∧ Nonempty (E ≃ₐ[U] F))
    (c : (U ≃ₐ[K] U) ⧸ (inclusion h).restrictNormalHom.range) :
    restrictNormalCoset h ((restrictNormalCosetEquiv h hR).symm c).val
      ((restrictNormalCosetEquiv h hR).symm c).property.2 = c :=
  (restrictNormalCosetEquiv h hR).apply_symm_apply c

/-- *The Galois orbit count of {lean}`U`-classes inside a {lean}`K`-class.* When $`\Omega / K` and
$`U / K` are normal, $`h : U \le L`, and {lean}`R` contains a unique {lean}`U`-isomorphic
representative of every $`E \in \operatorname{IntermediateField}(U, \Omega)` whose underlying
{lean}`K`-field is {lean}`K`-isomorphic to {lean}`L`, the number of such representatives in
{lean}`R`, multiplied by the number of automorphisms of $`U / K` extending to {lean}`L`, is
{lean}`Nat.card (U ≃ₐ[K] U)`. No finiteness hypothesis is needed. -/
theorem ncard_isomorphic_restrictScalars_mul_natCard_eq [Normal K Ω] (h : U ≤ L)
    {R : Set (IntermediateField U Ω)}
    (hR : ∀ E : IntermediateField U Ω, Nonempty (L ≃ₐ[K] E.restrictScalars K) →
      ∃! F, F ∈ R ∧ Nonempty (E ≃ₐ[U] F)) :
    {E ∈ R | Nonempty (L ≃ₐ[K] E.restrictScalars K)}.ncard *
        Nat.card {τ : U ≃ₐ[K] U //
          ∃ σ : L ≃ₐ[K] L, ∀ x : U, (σ ⟨x.val, h x.property⟩ : Ω) = τ x} =
      Nat.card (U ≃ₐ[K] U) := by
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred,
    Nat.card_congr (restrictNormalCosetEquiv h hR), ← Subgroup.index_eq_card,
    ← Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_range_restrictNormalHom_inclusion_iff h),
    Subgroup.index_mul_card]

end Coset

end IntermediateField
