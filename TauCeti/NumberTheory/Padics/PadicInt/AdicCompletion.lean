/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import TauCeti.Data.ZMod.Quotient.Ring
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-adic integers are the $`p`-adic completion of $`\mathbb{Z}`

The ring $`\mathbb{Z}_p` is the $`(p)`-adic completion
{forward_lean}`AdicCompletion (Ideal.span {(p : ℤ)}) ℤ` of the integers: both are the inverse limit
of the rings $`\mathbb{Z} / (p^n) = \operatorname{ZMod}(p^n)`. The ring equivalence
{forward}`PadicInt.adicCompletionRingEquiv` is assembled from the universal properties of the two
sides, Mathlib's {name}`PadicInt.lift` and {name}`AdicCompletion.liftRingHom`. Combined with
Mathlib's {name}`AdicCompletion.ofTensorProductEquivOfFiniteNoetherian`, it identifies the $`p`-adic
completion of a finitely generated abelian group $`M` with $`\mathbb{Z}_p \otimes M`
({forward}`PadicInt.tensorAdicCompletionEquiv`).

## Main definitions

* {forward}`PadicInt.adicCompletionRingEquiv` $`p`:
  $`\mathbb{Z}_p \simeq_{+*} \operatorname{AdicCompletion}((p), \mathbb{Z})`.
* {forward}`PadicInt.tensorAdicCompletionEquiv` $`p` $`M`: a $`\mathbb{Z}`-linear equivalence
  $`\mathbb{Z}_p \otimes_{\mathbb{Z}} M \simeq \operatorname{AdicCompletion}((p), M)` for a finitely
  generated abelian group $`M`.

## Main results

* {forward}`PadicInt.evalₐ_adicCompletionRingEquiv`: the residue of the image of $`x` modulo $`p^n`
  is {name}`PadicInt.toZModPow` $`n` applied to $`x`.
* {forward}`PadicInt.tensorAdicCompletionEquiv_tmul`: $`x \otimes m` is sent to
  $`\operatorname{adicCompletionRingEquiv}(p, x) \cdot \operatorname{of}(M, m)`.
* {forward}`PadicInt.tensorAdicCompletionEquiv_smul`: the equivalence intertwines multiplication by
  $`a \in \mathbb{Z}_p` on the left factor with multiplication by
  {forward}`PadicInt.adicCompletionRingEquiv` $`p` applied to $`a`.
-/

public section

open scoped TensorProduct

namespace PadicInt

open AdicCompletion

variable (p : ℕ) [Fact p.Prime]

/-- The reductions $`\mathbb{Z}_p \to \operatorname{ZMod}(p^n) \simeq \mathbb{Z} / (p)^n` are
compatible with the transition maps $`\mathbb{Z} / (p)^n \to \mathbb{Z} / (p)^m`. -/
private theorem factorPow_comp_toZModPow {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hle).comp
        (((Int.quotientSpanNatPowEquivZMod p n).symm : ZMod (p ^ n) →+* _).comp (toZModPow n)) =
      ((Int.quotientSpanNatPowEquivZMod p m).symm : ZMod (p ^ m) →+* _).comp (toZModPow m) := by
  rw [← zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  exact congrArg (fun g : ZMod (p ^ n) →+* _ ↦ g.comp (toZModPow n)) (Subsingleton.elim _ _)

/-- The map $`\mathbb{Z}_p \to \operatorname{AdicCompletion}((p), \mathbb{Z})`, from the compatible
reductions $`\mathbb{Z}_p \to \operatorname{ZMod}(p^n) \simeq \mathbb{Z} / (p)^n`. -/
private noncomputable def toAdicCompletion : ℤ_[p] →+* AdicCompletion (Ideal.span {(p : ℤ)}) ℤ :=
  liftRingHom _ (fun n ↦ ((Int.quotientSpanNatPowEquivZMod p n).symm : ZMod (p ^ n) →+* _).comp
      (toZModPow n)) (factorPow_comp_toZModPow p)

/-- The map $`\operatorname{AdicCompletion}((p), \mathbb{Z}) \to \mathbb{Z}_p`, from the compatible
projections
$`\operatorname{AdicCompletion}((p), \mathbb{Z}) \to \mathbb{Z} / (p)^n \simeq \operatorname{ZMod}(p^n)`.
-/
private noncomputable def ofAdicCompletion : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ →+* ℤ_[p] :=
  lift (f := fun n ↦ (Int.quotientSpanNatPowEquivZMod p n : _ →+* ZMod (p ^ n)).comp
      (evalₐ (Ideal.span {(p : ℤ)}) n).toRingHom)
    fun m n hle ↦ by
      rw [← (RingHom.ext (factor_evalₐ hle) :
        (Ideal.Quotient.factorPow _ hle).comp (evalₐ _ n).toRingHom = _),
        ← RingHom.comp_assoc, ← RingHom.comp_assoc]
      exact congrArg (fun g : ℤ ⧸ Ideal.span {(p : ℤ)} ^ n →+* ZMod (p ^ m) ↦ g.comp _)
        (Ideal.Quotient.ringHom_ext (RingHom.ext_int _ _))

private theorem evalₐ_toAdicCompletion (n : ℕ) (x : ℤ_[p]) :
    evalₐ _ n (toAdicCompletion p x) =
      (Int.quotientSpanNatPowEquivZMod p n).symm (toZModPow n x) :=
  evalₐ_liftRingHom _ _ (factorPow_comp_toZModPow p) n x

private theorem toZModPow_ofAdicCompletion (n : ℕ) (x : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) :
    toZModPow n (ofAdicCompletion p x) = Int.quotientSpanNatPowEquivZMod p n (evalₐ _ n x) := by
  rw [← RingHom.comp_apply, ofAdicCompletion, lift_spec]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]

/-- *$`\mathbb{Z}_p` is the {lean}`p`-adic completion of $`\mathbb{Z}`.* -/
noncomputable def adicCompletionRingEquiv : ℤ_[p] ≃+* AdicCompletion (Ideal.span {(p : ℤ)}) ℤ :=
  RingEquiv.ofRingHom (toAdicCompletion p) (ofAdicCompletion p)
    (RingHom.ext fun x ↦ ext_evalₐ fun n ↦ by
      simp [evalₐ_toAdicCompletion, toZModPow_ofAdicCompletion])
    (RingHom.ext fun x ↦ ext_of_toZModPow.1 fun n ↦ by
      simp [evalₐ_toAdicCompletion, toZModPow_ofAdicCompletion])

/-- The residue modulo $`(p)^n` of the image of {lean}`x` in the {lean}`p`-adic completion of
$`\mathbb{Z}` is the residue {lean}`toZModPow n x`. -/
@[simp]
theorem evalₐ_adicCompletionRingEquiv (n : ℕ) (x : ℤ_[p]) :
    evalₐ _ n (adicCompletionRingEquiv p x) =
      (Int.quotientSpanNatPowEquivZMod p n).symm (toZModPow n x) :=
  evalₐ_toAdicCompletion p n x

/-- The residue $`\operatorname{toZModPow}(n)` of the preimage in $`\mathbb{Z}_p` of an element
{lean}`x` of the {lean}`p`-adic completion of $`\mathbb{Z}` is the image under
$`\mathbb{Z} / (p)^n \simeq \operatorname{ZMod}(p^n)` of its residue modulo $`(p)^n`. -/
@[simp]
theorem toZModPow_adicCompletionRingEquiv_symm (n : ℕ)
    (x : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) :
    toZModPow n ((adicCompletionRingEquiv p).symm x) =
      Int.quotientSpanNatPowEquivZMod p n (evalₐ _ n x) :=
  toZModPow_ofAdicCompletion p n x

/-- *The {lean}`p`-adic completion of a finitely generated abelian group {lean}`M` is
$`\mathbb{Z}_p \otimes M`.* -/
noncomputable def tensorAdicCompletionEquiv (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    ℤ_[p] ⊗[ℤ] M ≃ₗ[ℤ] AdicCompletion (Ideal.span {(p : ℤ)}) M :=
  -- Composing as additive equivalences and converting once with `toIntLinearEquiv` gives both
  -- sides the `ℤ`-module structure `AddCommGroup.toIntModule` that the stated type elaborates to.
  ((adicCompletionRingEquiv p).toIntAlgEquiv.toLinearEquiv.rTensor M).toAddEquiv.trans
    (ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)}) M).toAddEquiv
    |>.toIntLinearEquiv

/-- {lean}`tensorAdicCompletionEquiv p M` sends $`x \otimes m` to the image of {lean}`x` in the
{lean}`p`-adic completion of $`\mathbb{Z}` acting on the image of {lean}`m` in the {lean}`p`-adic
completion of {lean}`M`. -/
@[simp]
theorem tensorAdicCompletionEquiv_tmul (M : Type) [AddCommGroup M] [Module.Finite ℤ M]
    (x : ℤ_[p]) (m : M) :
    tensorAdicCompletionEquiv p M (x ⊗ₜ m) = adicCompletionRingEquiv p x • of _ M m := by
  simp [tensorAdicCompletionEquiv, ofTensorProduct_tmul]

/-- {lean}`tensorAdicCompletionEquiv p M` is semilinear along {lean}`adicCompletionRingEquiv p`: it
sends $`a \cdot t` to {lean}`adicCompletionRingEquiv p a • tensorAdicCompletionEquiv p M t`. -/
@[simp]
theorem tensorAdicCompletionEquiv_smul (M : Type) [AddCommGroup M] [Module.Finite ℤ M]
    (a : ℤ_[p]) (t : ℤ_[p] ⊗[ℤ] M) :
    tensorAdicCompletionEquiv p M (a • t) =
      adicCompletionRingEquiv p a • tensorAdicCompletionEquiv p M t := by
  induction t using TensorProduct.inductionOn with
  | tmul x m => simp [TensorProduct.smul_tmul', mul_smul]
  | add t u ht hu => rw [smul_add, map_add, ht, hu, map_add, smul_add]

end PadicInt
