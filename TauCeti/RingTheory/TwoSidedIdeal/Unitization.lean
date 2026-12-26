/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Unitization
public import TauCeti.RingTheory.TwoSidedIdeal.Annihilator
public import TauCeti.RingTheory.TwoSidedIdeal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Left {name}`Unitization` module actions on two-sided ideals

Left {forward_lean}`Unitization R A`-module structure $`(r, a) \cdot x = r \cdot x + a \cdot x` on
$`R`-invariant two-sided ideals $`I`, a {name}`TwoSidedIdeal` of $`A` and identification of the
{name}`TwoSidedIdeal.annihilator` of $`I` as a pullback of the two-sided ideal
({name}`Ideal.toTwoSided`) given by the {name}`Module.annihilator` of $`I` over
{forward_lean}`Unitization R A`.
-/

public section

namespace TwoSidedIdeal

section CommSemiring

variable {R A : Type*} [CommSemiring R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left {lean}`Unitization R A`-module structure $`(r, a) \cdot x = r \cdot x + a \cdot x` on an
{lean}`R`-invariant two-sided ideal {lean}`I : TwoSidedIdeal A`. Provided as an
{attr}`@[instance_reducible]` definition taking the scalar-absorption hypothesis explicitly rather
than a global instance. -/
@[instance_reducible]
def unitizationModuleOfSMulMem (I : TwoSidedIdeal A)
    (hsmul : ∀ (r : R) {x : A}, x ∈ I → r • x ∈ I) : Module (Unitization R A) I :=
  (I.toSubmoduleOfSMulMem hsmul).unitizationModule I.mul_mem_left

@[simp]
theorem coe_unitizationModuleOfSMulMem_smul (I : TwoSidedIdeal A)
    (hsmul : ∀ (r : R) {x : A}, x ∈ I → r • x ∈ I) (u : Unitization R A) (x : I) :
    (letI := I.unitizationModuleOfSMulMem hsmul; ((u • x : I) : A)) =
      u.fst • (x : A) + u.snd * (x : A) :=
  (I.toSubmoduleOfSMulMem hsmul).coe_unitizationModule_smul I.mul_mem_left u x

/-- Coercing $`(r, a) \cdot x` from {lean}`I` into {lean}`Unitization R A` agrees with
multiplication in {lean}`Unitization R A`. -/
theorem inr_coe_unitizationModuleOfSMulMem_smul (I : TwoSidedIdeal A)
    (hsmul : ∀ (r : R) {x : A}, x ∈ I → r • x ∈ I) (u : Unitization R A) (x : I) :
    (letI := I.unitizationModuleOfSMulMem hsmul; (((u • x : I) : A) : Unitization R A)) =
      u * ((x : A) : Unitization R A) :=
  (I.toSubmoduleOfSMulMem hsmul).inr_coe_unitizationModule_smul I.mul_mem_left u x

theorem mem_annihilator_unitizationOfSMulMem_iff (I : TwoSidedIdeal A)
    (hsmul : ∀ (r : R) {x : A}, x ∈ I → r • x ∈ I) {u : Unitization R A} :
    (letI := I.unitizationModuleOfSMulMem hsmul; u ∈ Module.annihilator (Unitization R A) I) ↔
      ∀ x ∈ I, u.fst • x + u.snd * x = 0 :=
  (I.toSubmoduleOfSMulMem hsmul).mem_annihilator_unitization_iff I.mul_mem_left

end CommSemiring

/-- For an {lean}`R`-invariant two-sided ideal {lean}`I` of a nonunital {lean}`R`-algebra {lean}`A`,
{lean}`I.annihilator` is the preimage under {lean}`Unitization.inrNonUnitalAlgHom R A` of the
two-sided ideal ({name}`Ideal.toTwoSided`) given by the {name}`Module.annihilator` of {lean}`I`
over {lean}`Unitization R A`. -/
theorem annihilator_eq_comap_annihilator_unitization_of_smul_mem {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (I : TwoSidedIdeal A) (hsmul : ∀ (r : R) {x : A}, x ∈ I → r • x ∈ I) :
    letI := I.unitizationModuleOfSMulMem hsmul
    I.annihilator =
      TwoSidedIdeal.comap (Unitization.inrNonUnitalAlgHom R A)
        (Module.annihilator (Unitization R A) I).toTwoSided := by
  let _ := I.unitizationModuleOfSMulMem hsmul
  ext a
  rw [mem_annihilator, mem_comap, Ideal.mem_toTwoSided,
    I.mem_annihilator_unitizationOfSMulMem_iff hsmul]
  simp

end TwoSidedIdeal
