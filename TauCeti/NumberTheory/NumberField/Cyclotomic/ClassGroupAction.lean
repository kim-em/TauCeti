/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on the ideal class group of a cyclotomic field

Let $`K` be the $`m`-th cyclotomic field over $`\mathbb{Q}`. Mathlib identifies
$`\operatorname{Gal}(K/\mathbb{Q})` with {forward_lean}`(ZMod m)ˣ` through
{name}`IsCyclotomicExtension.Rat.galEquivZMod`, under which a residue $`a` corresponds to the
automorphism $`\sigma_a` with $`\sigma_a \zeta = \zeta^a` on every $`m`-th root of unity $`\zeta`.
Transporting $`\sigma_a` to the ring of integers and then to ideal classes gives the covariant
action $`\sigma_a [\mathfrak{a}] = [\sigma_a \mathfrak{a}]` of {forward_lean}`(ZMod m)ˣ` on
$`\operatorname{ClassGroup}(\mathcal{O}_K)`. Its scalar extension to
$`R \otimes_{\mathbb{Z}} \operatorname{Additive}(\operatorname{ClassGroup}(\mathcal{O}_K))`, for a
ring $`R` such as $`\mathbb{Z}_p`, is the Galois module in which the tame character eigenspaces of
the cyclotomic class group are cut out and on which Stickelberger elements act.

The action is covariant: no inverse is inserted, so $`a` acts through $`\sigma_a` itself and not
through $`\sigma_a^{-1}`. Both actions are bundled as monoid homomorphisms, so the identity residue
acts trivially and products of residues act by composition ({name}`map_one`, {name}`map_mul`).

## Main definitions

* {forward}`TauCeti.cyclotomicClassGroupAction` applied to $`m` and $`K`: the action a monoid
  homomorphism from $`(\operatorname{ZMod} m)^\times` to the group of multiplicative automorphisms
  of $`\operatorname{ClassGroup}(\mathcal{O}_K)`.
* {forward}`TauCeti.cyclotomicClassAction` applied to $`R`, $`m` and $`K`: its scalar extension a
  monoid homomorphism from $`(\operatorname{ZMod} m)^\times` to the monoid of $`R`-linear
  endomorphisms of
  $`R \otimes_{\mathbb{Z}} \operatorname{Additive}(\operatorname{ClassGroup}(\mathcal{O}_K))`.

## Main results

* {forward}`TauCeti.cyclotomicClassGroupAction_mk0`: $`\sigma_a` sends the class of a nonzero ideal
  $`\mathfrak{a}` to the class of its image $`\sigma_a \mathfrak{a}`.
* {forward}`TauCeti.cyclotomicClassAction_tmul`: on a pure tensor,
  $`r \otimes c \mapsto r \otimes \sigma_a c`.
* {forward}`MonoidAlgebra.lift_cyclotomicClassAction_tmul`: through {name}`MonoidAlgebra.lift`, an
  element $`x = \sum_a n_a [a]` of $`\mathbb{Z}[(\operatorname{ZMod} m)^\times]` sends
  $`r \otimes c` to $`r \otimes \prod_a (\sigma_a c)^{n_a}`.

## References

* R. Sharifi, _Iwasawa theory_, §1.3, Propositions 1.3.1–1.3.2.
-/

public section

open NumberField IsCyclotomicExtension.Rat
open scoped TensorProduct nonZeroDivisors

namespace TauCeti

variable (R : Type*) [Ring R] (m : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K]

/-- The covariant action of {lean}`(ZMod m)ˣ ≃* Gal(K/ℚ)` on the ideal class group of the
{lean}`m`-th cyclotomic field {lean}`K`: the residue $`a` acts by the class-group automorphism
induced by the automorphism $`\sigma_a` of {lean}`𝓞 K`, where $`\sigma_a \zeta = \zeta^a` for every
{lean}`m`-th root of unity $`\zeta`. It is the Galois action {name}`classGroupAction` transported
along {lean}`galEquivZMod m K`. -/
noncomputable def cyclotomicClassGroupAction : (ZMod m)ˣ →* MulAut (ClassGroup (𝓞 K)) :=
  (classGroupAction (K ≃ₐ[ℚ] K) K).comp (galEquivZMod m K).symm.toMonoidHom

variable {m K} in
/-- The residue {lean}`a` acts on ideal classes through the class-group isomorphism
{name}`RingEquiv.classGroupEquiv` of the automorphism $`\sigma_a`, that is
{lean}`(galEquivZMod m K).symm a`, of {lean}`K`. -/
theorem cyclotomicClassGroupAction_apply (a : (ZMod m)ˣ) (c : ClassGroup (𝓞 K)) :
    cyclotomicClassGroupAction m K a c =
      ((galEquivZMod m K).symm a).toRingEquiv.classGroupEquiv c :=
  DFunLike.congr_fun (classGroupAction_apply _) c

variable {m K} in
/-- *The action on ideal classes.* The residue {lean}`a` sends the class of a nonzero ideal
$`\mathfrak{a}` of {lean}`𝓞 K` to the class of its image $`\sigma_a \mathfrak{a}`. -/
@[simp]
theorem cyclotomicClassGroupAction_mk0 (a : (ZMod m)ˣ) (I : (Ideal (𝓞 K))⁰) :
    cyclotomicClassGroupAction m K a (ClassGroup.mk0 I) = ClassGroup.mk0
      ⟨I.val.map (RingOfIntegers.mapRingEquiv ((galEquivZMod m K).symm a).toRingEquiv),
        mem_nonZeroDivisors_iff_ne_zero.mpr <|
          (Ideal.map_eq_bot_iff_of_injective (RingEquiv.injective _)).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩ :=
  (cyclotomicClassGroupAction_apply a _).trans (RingEquiv.classGroupEquiv_mk0 _ I)

/-- *The cyclotomic class action.* The scalar extension, to
{lean}`R ⊗[ℤ] Additive (ClassGroup (𝓞 K))`, of the covariant action
{lean}`cyclotomicClassGroupAction m K` of {lean}`(ZMod m)ˣ` on the ideal class group of the
{lean}`m`-th cyclotomic field {lean}`K`. The residue $`a` acts by
$`r \otimes c \mapsto r \otimes \sigma_a c`. -/
noncomputable def cyclotomicClassAction :
    (ZMod m)ˣ →* Module.End R (R ⊗[ℤ] Additive (ClassGroup (𝓞 K))) where
  toFun a := LinearMap.baseChange R
    (cyclotomicClassGroupAction m K a).toAdditive.toAddMonoidHom.toIntLinearMap
  map_one' := by
    ext c
    simp
  map_mul' a b := by
    ext c
    simp

variable {R m K} in
/-- The cyclotomic class action is the scalar extension of the action on ideal classes. -/
theorem cyclotomicClassAction_apply (a : (ZMod m)ˣ) :
    cyclotomicClassAction R m K a = LinearMap.baseChange R
      (cyclotomicClassGroupAction m K a).toAdditive.toAddMonoidHom.toIntLinearMap :=
  (rfl)

variable {R m K} in
/-- *The action on pure tensors.* The residue {lean}`a` sends $`r \otimes c` to
$`r \otimes \sigma_a c`. -/
@[simp]
theorem cyclotomicClassAction_tmul (a : (ZMod m)ˣ) (r : R) (c : ClassGroup (𝓞 K)) :
    cyclotomicClassAction R m K a (r ⊗ₜ Additive.ofMul c) =
      r ⊗ₜ Additive.ofMul (cyclotomicClassGroupAction m K a c) := by
  simp [cyclotomicClassAction_apply]

end TauCeti

namespace MonoidAlgebra

open TauCeti

variable {R : Type*} [Ring R] {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K]

/-- *The group-ring action on pure tensors.* The element $`x = \sum_a n_a [a]` of
{lean}`ℤ[(ZMod m)ˣ]` acts on {lean}`R ⊗[ℤ] Additive (ClassGroup (𝓞 K))` through the cyclotomic class
action by sending $`r \otimes c` to $`r \otimes \prod_a (\sigma_a c)^{n_a}`. -/
@[simp]
theorem lift_cyclotomicClassAction_tmul (x : MonoidAlgebra ℤ (ZMod m)ˣ) (r : R)
    (c : ClassGroup (𝓞 K)) :
    lift ℤ _ (ZMod m)ˣ (cyclotomicClassAction R m K) x (r ⊗ₜ Additive.ofMul c) =
      r ⊗ₜ Additive.ofMul (∏ a : (ZMod m)ˣ, cyclotomicClassGroupAction m K a c ^ x.coeff a) := by
  rw [lift_apply, Finsupp.sum_fintype _ _ (by simp), LinearMap.sum_apply,
    ofMul_prod, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.smul_apply, cyclotomicClassAction_tmul, ofMul_zpow, TensorProduct.tmul_smul]

end MonoidAlgebra
