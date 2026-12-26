/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NormTrace.BaseChange
public import TauCeti.RingTheory.TensorProduct.BaseChange.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative norm of a base-changed algebra tower on pure tensors

Let $`F` be a commutative ring, $`C \to k` a map of commutative $`F`-algebras with $`k` free over
$`C`, and $`R` a commutative $`F`-algebra. Then $`k \otimes_F R` is a $`C \otimes_F R`-algebra
through $`\operatorname{algebraMap}(C, k) \otimes \operatorname{id}`
({name}`TauCeti.baseChangeTensorAlgebra`), the base change of $`k` along $`C \to C \otimes_F R`
({name}`TauCeti.isPushout_baseChangeTensorAlgebra`), so the norm of $`a \otimes 1` is that of $`a`
tensored with $`1` ({name}`TauCeti.Algebra.norm_baseChange_tmul`).

## Main results

* {forward}`TauCeti.norm_baseChangeTensorAlgebra_tmul_one`:
  $`\operatorname{Nm}_{k \otimes_F R / C \otimes_F R}(a \otimes 1) = \operatorname{Nm}_{k/C}(a) \otimes 1`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {F C k R : Type*} [CommRing F] [CommRing C] [CommRing k] [CommRing R] [Algebra F C]
  [Algebra F k] [Algebra C k] [IsScalarTower F C k] [Algebra F R]

attribute [local instance] baseChangeTensorAlgebra isScalarTower_baseChangeTensorAlgebra

/-- For {lean}`k` free over {lean}`C` and $`a \in k`, the norm of $`a \otimes 1` from
$`k \otimes_F R` to $`C \otimes_F R` is $`\operatorname{Nm}_{k/C}(a) \otimes 1`. If {lean}`k` has
infinite rank over {lean}`C`, both sides are $`1`. -/
@[simp]
theorem norm_baseChangeTensorAlgebra_tmul_one [Module.Free C k] (a : k) :
    Algebra.norm (C ⊗[F] R) (a ⊗ₜ[F] (1 : R)) = Algebra.norm C a ⊗ₜ 1 := by
  have := isPushout_baseChangeTensorAlgebra (F := F) (C := C) (k := k) (R := R)
  -- The pushout equivalence `(C ⊗_F R) ⊗_C k ≃ k ⊗_F R` sends `1 ⊗ a` to `a ⊗ 1`.
  have he : Algebra.IsPushout.equiv C (C ⊗[F] R) k (k ⊗[F] R) (1 ⊗ₜ a) = a ⊗ₜ 1 := by
    simp [Algebra.IsPushout.equiv_tmul, Algebra.TensorProduct.algebraMap_apply]
  rw [← he, Algebra.norm_eq_of_algEquiv, Algebra.norm_baseChange_tmul,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

end TauCeti
