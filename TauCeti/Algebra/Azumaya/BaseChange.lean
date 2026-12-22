/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.TensorProduct.Hom
public import TauCeti.Algebra.Module.Generator.Projective
import TauCeti.Algebra.TensorProduct.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the defining map of an Azumaya algebra

Let $`A` be an algebra over a commutative semiring $`R` which is finitely generated and projective
as an $`R`-module, and $`S` a commutative $`R`-algebra. The defining map of an Azumaya algebra,
{name}`AlgHom.mulLeftRight`
$`A \otimes_{R} A^{mop} \to \operatorname{End}_R(A)`, $`a \otimes b \mapsto (x \mapsto a x b)`,
commutes with base change to $`S`: under the identifications
$`S \otimes_{R} (A \otimes_{R} A^{mop}) \cong (S \otimes_{R} A) \otimes_{S} (S \otimes_{R} A)^{mop}`
({forward}`TauCeti.Brauer.mulLeftRightBaseChangeEquiv`) and
$`S \otimes_{R} \operatorname{End}_R(A) \cong \operatorname{End}_S(S \otimes_{R} A)`, which holds
because $`A` is finite projective ({name}`LinearMap.isBaseChange_baseChangeHom`), it becomes the
defining map of $`S \otimes_{R} A` over $`S`
({forward}`TauCeti.Brauer.mulLeftRight_comp_mulLeftRightBaseChangeEquiv`). Hence if the defining map
of $`A` is bijective, so is that of $`S \otimes_{R} A`
({forward}`TauCeti.Brauer.mulLeftRight_baseChange_bijective`), and $`S \otimes_{R} A` is Azumaya
over $`S` as soon as it is faithful over $`S`
({forward}`TauCeti.Brauer.isAzumaya_baseChange_of_faithfulSMul`). Over a commutative ring $`R`
faithfulness of a finite projective module survives base change
({name}`TauCeti.Module.faithfulSMul_baseChange`), so the base change of an Azumaya algebra is
Azumaya ({forward}`TauCeti.Brauer.isAzumaya_baseChange`).

## Main results

* {forward}`TauCeti.Brauer.mulLeftRight_comp_mulLeftRightBaseChangeEquiv`: the defining map commutes
  with base change.
* {forward}`TauCeti.Brauer.mulLeftRight_baseChange_bijective`: its bijectivity is stable under base
  change.
* {forward}`TauCeti.Brauer.isAzumaya_baseChange_of_faithfulSMul`: the base change of an Azumaya
  algebra is Azumaya when it is faithful.
* {forward}`TauCeti.Brauer.isAzumaya_baseChange`: over a commutative ring, the base change of an
  Azumaya algebra is Azumaya.
-/

public section

open TensorProduct

namespace TauCeti.Brauer

universe u v w

variable (R : Type u) (A : Type v) (S : Type w) [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring S] [Algebra R S]

/-- The identification
$`S \otimes_{R} (A \otimes_{R} A^{mop}) \cong (S \otimes_{R} A) \otimes_{S} (S \otimes_{R} A)^{mop}`
of {lean}`S`-algebras, sending $`s \otimes (a \otimes op b)` to
$`(s \otimes a) \otimes op (1 \otimes b)`: base change distributes over the tensor product
({name}`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv`) and commutes with passing to the
opposite algebra ({name}`TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv`). -/
noncomputable def mulLeftRightBaseChangeEquiv :
    S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
  (Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A Aᵐᵒᵖ).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.baseChangeOpAlgEquiv R S A))

@[simp]
theorem mulLeftRightBaseChangeEquiv_tmul (s : S) (a : A) (b : Aᵐᵒᵖ) :
    mulLeftRightBaseChangeEquiv R A S (s ⊗ₜ (a ⊗ₜ b)) =
      (s ⊗ₜ a) ⊗ₜ MulOpposite.op ((1 : S) ⊗ₜ b.unop) := by
  simp [mulLeftRightBaseChangeEquiv]

@[simp]
theorem mulLeftRightBaseChangeEquiv_symm_tmul (s s' : S) (a b : A) :
    (mulLeftRightBaseChangeEquiv R A S).symm ((s ⊗ₜ a) ⊗ₜ MulOpposite.op (s' ⊗ₜ b)) =
      (s * s') ⊗ₜ (a ⊗ₜ MulOpposite.op b) := by
  simp [mulLeftRightBaseChangeEquiv]

variable [Module.Finite R A] [Module.Projective R A]

/-- *The defining map of an Azumaya algebra commutes with base change.* For {lean}`A` finite
projective over {lean}`R`, the defining map of $`S \otimes_{R} A` over {lean}`S`, precomposed with
{name}`mulLeftRightBaseChangeEquiv`, is the base change of the defining map of {lean}`A` followed by
the identification
$`S \otimes_{R} \operatorname{End}_R(A) \cong \operatorname{End}_S(S \otimes_{R} A)`. -/
theorem mulLeftRight_comp_mulLeftRightBaseChangeEquiv :
    (AlgHom.mulLeftRight S (S ⊗[R] A)).toLinearMap ∘ₗ
        (mulLeftRightBaseChangeEquiv R A S).toLinearMap =
      (LinearMap.isBaseChange_baseChangeHom R S A A).equiv.toLinearMap ∘ₗ
        (AlgHom.mulLeftRight R A).toLinearMap.baseChange S := by
  ext a b x
  simp [IsBaseChange.equiv_tmul]

/-- *Bijectivity of the defining map is stable under base change.* For {lean}`A` finite projective
over {lean}`R` with $`A \otimes_{R} A^{mop} \to \operatorname{End}_R(A)` bijective, the defining map
$`(S \otimes_{R} A) \otimes_{S} (S \otimes_{R} A)^{mop} \to \operatorname{End}_S(S \otimes_{R} A)`
is bijective. -/
theorem mulLeftRight_baseChange_bijective (h : Function.Bijective (AlgHom.mulLeftRight R A)) :
    Function.Bijective (AlgHom.mulLeftRight S (S ⊗[R] A)) := by
  let e := LinearEquiv.ofBijective (AlgHom.mulLeftRight R A).toLinearMap h
  have he : (AlgHom.mulLeftRight R A).toLinearMap = e.toLinearMap :=
    LinearMap.ext fun _ ↦ (LinearEquiv.ofBijective_apply _ _).symm
  have key := (LinearEquiv.eq_comp_toLinearMap_symm _ _).2
    (mulLeftRight_comp_mulLeftRightBaseChangeEquiv R A S)
  rw [he, ← LinearEquiv.coe_baseChange, LinearEquiv.comp_coe, LinearEquiv.comp_coe] at key
  rw [← AlgHom.coe_toLinearMap, key]
  exact LinearEquiv.bijective _

/-- *Base change of an Azumaya algebra, given faithfulness.* If {lean}`A` is finite projective over
{lean}`R` with bijective defining map, for instance Azumaya, and $`S \otimes_{R} A` is faithful over
{lean}`S`, then $`S \otimes_{R} A` is Azumaya over {lean}`S`: finiteness and projectivity are
preserved by base change, and the defining map stays bijective
({name}`mulLeftRight_baseChange_bijective`). -/
theorem isAzumaya_baseChange_of_faithfulSMul (h : Function.Bijective (AlgHom.mulLeftRight R A))
    [FaithfulSMul S (S ⊗[R] A)] : IsAzumaya S (S ⊗[R] A) where
  toProjective := inferInstance
  toFinite := inferInstance
  bij := mulLeftRight_baseChange_bijective R A S h

/-- *Base change of an Azumaya algebra.* Over a commutative ring {lean}`R`, if {lean}`A` is Azumaya
over {lean}`R` then $`S \otimes_{R} A` is Azumaya over every commutative {lean}`R`-algebra
{lean}`S`: faithfulness of the finite projective {lean}`R`-module {lean}`A` survives base change
({name}`TauCeti.Module.faithfulSMul_baseChange`), and so does bijectivity of the defining map
({name}`isAzumaya_baseChange_of_faithfulSMul`). -/
instance isAzumaya_baseChange (R : Type u) (A : Type v) (S : Type w) [CommRing R] [Ring A]
    [Algebra R A] [CommSemiring S] [Algebra R S] [IsAzumaya R A] : IsAzumaya S (S ⊗[R] A) :=
  isAzumaya_baseChange_of_faithfulSMul R A S IsAzumaya.bij

end TauCeti.Brauer
