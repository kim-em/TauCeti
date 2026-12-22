/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Algebra.DirectSum.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of weight spaces

Let $`V` be a right comodule over an $`R`-coalgebra $`C`, corestricted along a coalgebra morphism
$`\pi : C \to R[X]` as in {module}`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight`, and
let $`S` be a commutative $`R`-algebra. Give $`S \otimes_{R} V` the base-changed comodule structure
over $`S \otimes_{R} C` ({name}`TauCeti.Comodule.baseChange`) and corestrict it along a coalgebra
morphism $`\pi_S : S \otimes_{R} C \to S[X]` that agrees with $`\pi` on $`1 \otimes c`, after
mapping the coefficients along $`R \to S`.

Then every weight space of $`S \otimes_{R} V` is the base change of the corresponding weight space
of $`V`. No flatness is needed: base change carries the decomposition of $`V` into weight spaces
to a decomposition of $`S \otimes_{R} V` into submodules contained in its weight spaces, and an
independent family is determined by any smaller family with the same supremum.

When $`C` is the coordinate bialgebra of an affine group $`G`, $`\pi` exhibits a homomorphism
$`D(X) \to G`, and $`\pi_S` is its base change, this says that restricting a representation to
$`D(X)` commutes with extension of the base ring.

## Main results

* {forward}`TauCeti.DiagonalizableGroup.weightSpace_baseChange`: *the weight spaces of the
  base-changed comodule are the base changes of the weight spaces.*
* {forward}`TauCeti.DiagonalizableGroup.injective_baseChange_subtype_weightSpace`: a weight space is
  a direct summand, so its inclusion stays injective after base change.

## References

* W. C. Waterhouse, _Introduction to Affine Group Schemes_, §3.2.
* J. S. Milne, _Algebraic Groups_ (2017), §12.c.
-/

public section

open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

section Injective

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {X : Type*}
variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]

variable (S V) in
/-- *A weight space is a direct summand*, so its inclusion stays injective after any base
change, flat or not. -/
theorem injective_baseChange_subtype_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    Function.Injective ((weightSpace V π x).subtype.baseChange S) := by
  classical
  exact ((weightSpace V π x).subtype.baseChange S).injective_rangeRestrict_iff.mp
    (DirectSum.IsInternal.toBaseChange_injective (S := S) _ (isInternal_weightSpace V π) x)

end Injective

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {C : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]
variable {X : Type*} [Monoid X]
variable {V : Type*} [AddCommGroup V] [Module R V] [Comodule R C V]

/-- Corestricting the base-changed coaction of $`1 \otimes v` along {lean}`πS` is the base change of
the corestriction of the coaction of {lean}`v` along {lean}`π`. -/
private theorem map_baseChangeCoact_one_tmul (π : C →ₗc[R] MonoidAlgebra R X)
    (πS : S ⊗[R] C →ₗc[S] MonoidAlgebra S X)
    (hπ : ∀ c, πS (1 ⊗ₜ c) = MonoidAlgebra.mapAlgHom X (Algebra.ofId R S) (π c)) (v : V) :
    TensorProduct.map LinearMap.id πS.toLinearMap
        (Comodule.baseChangeCoact (R := R) (H := C) S (1 ⊗ₜ[R] v)) =
      LinearMap.lTensor (S ⊗[R] V)
        ((MonoidAlgebra.mapAlgHom X (Algebra.ofId R S)).toLinearMap.liftBaseChange S)
        (TensorProduct.AlgebraTensorModule.distribBaseChange R S V (MonoidAlgebra R X)
          (1 ⊗ₜ[R] TensorProduct.map LinearMap.id π.toLinearMap
            (Comodule.coact (R := R) (C := C) (M := V) v))) := by
  rw [Comodule.baseChangeCoact_tmul]
  induction Comodule.coact (R := R) (C := C) (M := V) v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul w c => simp [hπ]

variable (V) in
/-- *Weight spaces commute with base change.* If $`\pi_S : S \otimes_{R} C \to S[X]` agrees with
$`\pi : C \to R[X]` on $`1 \otimes c` after mapping coefficients along $`R \to S`, then the
{lean}`x`-weight space of the base-changed comodule $`S \otimes_{R} V` is the base change of the
{lean}`x`-weight space of {lean}`V`.

No flatness of {lean}`S` over {lean}`R` is assumed. -/
theorem weightSpace_baseChange (π : C →ₗc[R] MonoidAlgebra R X)
    (πS : S ⊗[R] C →ₗc[S] MonoidAlgebra S X)
    (hπ : ∀ c, πS (1 ⊗ₜ c) = MonoidAlgebra.mapAlgHom X (Algebra.ofId R S) (π c)) (x : X) :
    letI := Comodule.baseChange (R := R) (H := C) (M := V) S
    weightSpace (S ⊗[R] V) πS x = (weightSpace V π x).baseChange S := by
  classical
  let _ := Comodule.baseChange (R := R) (H := C) (M := V) S
  -- The weight spaces of `S ⊗[R] V` are independent, the base changes of the weight spaces of
  -- `V` exhaust it, and each lies in the corresponding weight space.
  refine ((isInternal_weightSpace (S ⊗[R] V) πS).submodule_iSupIndep.baseChange_eq_of_le
    (isInternal_weightSpace V π).submodule_iSup_eq_top (fun x ↦ ?_) x).symm
  rw [Submodule.baseChange_le_iff_le_comap]
  intro v hv
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    mem_weightSpace, Comodule.baseChange_coact]
  rw [map_baseChangeCoact_one_tmul π πS hπ, mem_weightSpace.mp hv]
  simp

end

end TauCeti.DiagonalizableGroup
