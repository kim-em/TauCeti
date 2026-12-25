/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer multiples in pure tensors

For modules $`M` and $`N` over a commutative semiring $`R` whose additive groups are abelian groups,
an integer multiple $`c \cdot m`, for the action of $`\mathbb{Z}` on an abelian group by repeated
addition ({name (full := ZSMul.zsmul)}`zsmul`), passes through the tensor product:
$`(c \cdot m) \otimes n = c \cdot (m \otimes n) = m \otimes (c \cdot n)`.

When the action of $`\mathbb{Z}` on the factors is the canonical one, these are instances of
{name}`TensorProduct.smul_tmul'` and {name}`TensorProduct.tmul_smul`. Those lemmas act through a
$`\mathbb{Z}`-module structure of the factors compatible with the tensor product, and do not apply
when that structure is not definitionally the canonical one, as for the bundled module structure of
an object of $`\operatorname{ModuleCat}(\mathbb{Z})`. The statements here use only additivity of the
pure tensor in each factor, so they apply to integer multiples of classes in such objects, for
instance in integral local homology groups.

Over a ring $`S` in which $`2` is invertible, halving in $`S` cancels doubling in an abelian group
$`V` across $`S \otimes_{\mathbb{Z}} V`: $`\tfrac{1}{2} \otimes 2x = 1 \otimes x`. This is how a sum
of roots, such as $`2\rho`, is halved after extending the scalars of a lattice to $`\mathbb{Q}`.

## Main results

* {forward}`TensorProduct.zsmul_tmul`: an integer multiple in the left factor of a pure tensor.
* {forward}`TensorProduct.tmul_zsmul`: an integer multiple in the right factor of a pure tensor.
* {forward}`TensorProduct.invOf_two_tmul_two_zsmul`: $`\tfrac{1}{2} \otimes 2x = 1 \otimes x` in
  $`S \otimes_{\mathbb{Z}} V`.
-/

public section

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- An integer multiple in the left factor of a pure tensor is the integer multiple of the pure
tensor. -/
theorem zsmul_tmul (c : ℤ) (m : M) (n : N) : (c • m) ⊗ₜ[R] n = c • (m ⊗ₜ[R] n) :=
  map_zsmul ((mk R M N).flip n) c m

/-- An integer multiple in the right factor of a pure tensor is the integer multiple of the pure
tensor. -/
theorem tmul_zsmul (c : ℤ) (m : M) (n : N) : m ⊗ₜ[R] (c • n) = c • (m ⊗ₜ[R] n) :=
  map_zsmul (mk R M N m) c n

/-- *Halving cancels doubling across a pure tensor*: $`\tfrac{1}{2} \otimes 2x = 1 \otimes x` in
$`S \otimes_{\mathbb{Z}} V`, for a ring {lean}`S` in which $`2` is invertible. -/
theorem invOf_two_tmul_two_zsmul {S V : Type*} [Ring S] [Invertible (2 : S)] [AddCommGroup V]
    (x : V) : (⅟2 : S) ⊗ₜ[ℤ] ((2 : ℤ) • x) = (1 : S) ⊗ₜ[ℤ] x := by
  rw [← smul_tmul, zsmul_eq_mul, Int.cast_ofNat, mul_invOf_self]

end TensorProduct
