/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

import Mathlib.LinearAlgebra.Matrix.Kronecker
import scripts.DocRoles

set_option doc.verso true

/-!
# Kronecker product homomorphisms of unitary groups

For sesquilinear forms with Gram matrices $`S` (invertible, with inverse $`K`, i.e.,
$`S \cdot K = 1`) and $`T` over a commutative star semiring $`R`, the contragredient-tensor action
$`(g, h) \mapsto (x \mapsto h x g^{-1})` on matrices is represented in product-basis coordinates by
the Kronecker product $`h \otimes_k (g^{-1})^\top`, which preserves the tensor-product form
$`T \otimes_k K^\top`. This is the dual-pair homomorphism from $`U(S) \times U(T)` to
$`U(T \otimes_k K^\top)` used in the construction of theta lifts for unitary dual pairs; diagonal
scalar isometries $`(\lambda \cdot 1, \lambda \cdot 1)` (with
$`\operatorname{star}(\lambda) \cdot \lambda = 1`) lie in its kernel.

## Main definitions

* {forward}`Matrix.unitaryGroupOf.dualPairHom`: the group homomorphism from
  $`\operatorname{unitaryGroupOf}(S) \times \operatorname{unitaryGroupOf}(T)` to
  $`\operatorname{unitaryGroupOf}(T \otimes_k K^\top)` sending
  $`(g, h) \mapsto h \otimes_k (g^{-1})^\top`.

## Main results

* {forward}`Matrix.star_kronecker_mul_kronecker_mul_kronecker`:
  $`(a \otimes b)^* (B \otimes C) (a \otimes b)` is $`(a^* B a) \otimes (b^* C b)`.
* {forward}`Matrix.kroneckerHom_mem_unitaryGroupOf`: the Kronecker product of elements of
  $`\operatorname{unitaryGroupOf}(T)` and $`\operatorname{unitaryGroupOf}(S)` lies in
  $`\operatorname{unitaryGroupOf}(T \otimes_k S)`.
* {forward}`Matrix.unitaryGroupOf.coe_dualPairHom`,
  {forward}`Matrix.unitaryGroupOf.coe_val_dualPairHom`: coercion lemmas unfolding
  {forward (full := Matrix.unitaryGroupOf.dualPairHom)}`dualPairHom` to
  {name (full := Matrix.GeneralLinearGroup.kroneckerHom)}`GeneralLinearGroup.kroneckerHom` and
  $`\otimes_k`.

## Provenance

Adapted from the source's New.U.kroneckerHom in the source file src/Lib/Weil/DualPair/Kronecker.lean
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
expressed over TauCeti's {name}`Matrix.unitaryGroupOf`,
{name}`Matrix.GeneralLinearGroup.kroneckerHom`, and
{name}`Matrix.GeneralLinearGroup.inverseTranspose`, and generalized from commutative star rings to
commutative star semirings.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R m n : Type*} [CommSemiring R] [StarRing R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- Conjugating a Kronecker product of forms by a Kronecker product of matrices:
$`(a \otimes b)^* (B \otimes C) (a \otimes b) = (a^* B a) \otimes (b^* C b)`. -/
theorem star_kronecker_mul_kronecker_mul_kronecker (a B : Matrix m m R) (b C : Matrix n n R) :
    star (a ⊗ₖ b) * (B ⊗ₖ C) * (a ⊗ₖ b) = (star a * B * a) ⊗ₖ (star b * C * b) := by
  simp only [star_eq_conjTranspose]
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The Kronecker product of an element of {lean}`unitaryGroupOf T` and an element of
{lean}`unitaryGroupOf S` preserves the Kronecker product form {lean}`T ⊗ₖ S`. -/
theorem kroneckerHom_mem_unitaryGroupOf {T : Matrix m m R} {S : Matrix n n R}
    {h : GL m R} {g : GL n R} (hh : h ∈ unitaryGroupOf T) (hg : g ∈ unitaryGroupOf S) :
    GeneralLinearGroup.kroneckerHom (h, g) ∈ unitaryGroupOf (T ⊗ₖ S) := by
  rw [mem_unitaryGroupOf_iff, GeneralLinearGroup.coe_kroneckerHom,
    star_kronecker_mul_kronecker_mul_kronecker, mem_unitaryGroupOf_iff.mp hh,
    mem_unitaryGroupOf_iff.mp hg]

namespace unitaryGroupOf

/-- For $`S \cdot K = 1` and any form {lean}`T`, the dual-pair Kronecker homomorphism
{lean}`unitaryGroupOf S × unitaryGroupOf T →* unitaryGroupOf (T ⊗ₖ Kᵀ)` sending $`(g, h)` to
$`h \otimes_k (g^{-1})^\top`. -/
def dualPairHom {S K : Matrix n n R} {T : Matrix m m R} (hSK : S * K = 1) :
    unitaryGroupOf S × unitaryGroupOf T →* unitaryGroupOf (T ⊗ₖ Kᵀ) :=
  (GeneralLinearGroup.kroneckerHom.comp
    (((unitaryGroupOf T).subtype.prodMap
      (GeneralLinearGroup.inverseTranspose.toMonoidHom.comp (unitaryGroupOf S).subtype)).comp
      (MulEquiv.prodComm (M := unitaryGroupOf S) (N := unitaryGroupOf T)).toMonoidHom)).codRestrict
    _ fun p ↦ kroneckerHom_mem_unitaryGroupOf p.2.property
      (inverseTranspose_mem_unitaryGroupOf hSK p.1.property)

/-- The underlying element of {lean}`GL (m × n) R` of {name}`unitaryGroupOf.dualPairHom`. -/
@[simp]
theorem coe_dualPairHom {S K : Matrix n n R} {T : Matrix m m R} (hSK : S * K = 1)
    (p : unitaryGroupOf S × unitaryGroupOf T) :
    (dualPairHom hSK p : GL (m × n) R) =
      GeneralLinearGroup.kroneckerHom (p.2.val, GeneralLinearGroup.inverseTranspose p.1.val) :=
  (rfl)

/-- The underlying matrix of {name}`unitaryGroupOf.dualPairHom` is $`h \otimes_k (g^{-1})^\top`. -/
theorem coe_val_dualPairHom {S K : Matrix n n R} {T : Matrix m m R} (hSK : S * K = 1)
    (p : unitaryGroupOf S × unitaryGroupOf T) :
    ((dualPairHom hSK p : GL (m × n) R) : Matrix (m × n) (m × n) R) =
      (p.2.val : Matrix m m R) ⊗ₖ ((p.1.val⁻¹ : GL n R) : Matrix n n R)ᵀ := by
  rw [coe_dualPairHom, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose]

end unitaryGroupOf

end Matrix
