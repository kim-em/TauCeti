/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.Determinant.SMul
import TauCeti.RingTheory.NormTrace.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of the scalar action on a tensor product

Let $`E` and $`k` be algebras over a commutative ring $`F`, with $`E` commutative and $`k` free over
$`F`. Let $`E` act on $`k \otimes_F E` through the right factor
({name}`Algebra.TensorProduct.rightAlgebra`). This action commutes with the left action of $`k`, and
the determinant over $`E` of $`a \in k` is the norm,
$`\det_E(a \mid k \otimes_F E) = \operatorname{Nm}_{k/F}(a)`
({forward}`TauCeti.smulDet_tensorProduct`). Mathlib's swap {name}`Algebra.TensorProduct.commRight`
identifies $`k \otimes_F E` with $`E \otimes_F k` $`E`-linearly. On $`E \otimes_F k`, $`a` acts as
multiplication by $`1 \otimes a`, whose determinant is the norm of $`1 \otimes a`, and that is
$`\operatorname{Nm}_{k/F}(a)` ({name}`TauCeti.Algebra.norm_baseChange_tmul`).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [CommRing F] (E : Type*) [CommRing E] [Algebra F E] (k : Type*) [Ring k]
  [Algebra F k] [Module.Free F k]

-- `E` acts on `k ⊗_F E` through the right factor, commuting with the action of `k`.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- *The determinant over {lean}`E` of the action of {lean}`k` on $`k \otimes_F E` is the norm.*
Here {lean}`E` acts through the right factor ({name}`Algebra.TensorProduct.rightAlgebra`). If
{lean}`k` is not finite over {lean}`F`, both sides are the junk value $`1`. -/
theorem smulDet_tensorProduct (a : k) :
    smulDet E k (k ⊗[F] E) a = algebraMap F E (Algebra.norm F a) := by
  rw [smulDet_apply, ← Algebra.norm_baseChange_tmul (A := E), Algebra.norm_apply,
    ← LinearMap.det_conj _ (Algebra.TensorProduct.commRight F E k).symm.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x c => simp [TensorProduct.smul_tmul']

end TauCeti
