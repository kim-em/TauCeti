/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars of a pairing

A bilinear pairing
{forward_lean}`fun {R M N : Type} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) => p`
extends along an $`R`-algebra $`S` to an $`S`-bilinear pairing of $`S \otimes_{R} M` with
$`S \otimes_{R} N`, determined by

```
(a ⊗ m, b ⊗ n) ↦ a * b * p m n.
```

When one side is finite and free, extension of scalars preserves perfectness. The point is that the
dual of a finite free module commutes with base change ({name}`IsBaseChange.toDualBaseChange`), so
the extended pairing is the base change of the equivalence $`M \simeq \operatorname{Dual}(R, N)`
followed by that identification. Over a field this is the usual statement that a nondegenerate
pairing of finite-dimensional spaces stays nondegenerate after extending the field; over
$`\mathbb{Z}` it makes the rational scalar extension of a root datum a root pairing over
$`\mathbb{Q}`.

When $`M = N`, the extended pairing is Mathlib's {name}`LinearMap.BilinForm.baseChange`
({forward}`LinearMap.BilinForm.baseChange_eq_baseChangePairing`); the construction here allows the
two sides to differ, as they do for the weights and coweights of a root pairing.

## Main definitions

* {forward}`LinearMap.baseChangePairing`: the extension of scalars of a pairing along an
  $`R`-algebra $`S`.

## Main results

* {forward}`LinearMap.baseChangePairing_tmul_tmul`: the extended pairing on pure tensors.
* {forward}`LinearMap.flip_baseChangePairing`: extending scalars commutes with swapping the two
  sides.
* {forward}`LinearMap.BilinForm.baseChange_eq_baseChangePairing`: for a bilinear form, the extended
  pairing is the base change of the form.
* {forward}`LinearMap.bijective_baseChangePairing`: if $`p` is bijective onto {name}`Module.Dual`
  $`R` $`N` and $`N` is finite and free, then the extended pairing is bijective onto
  {name}`Module.Dual` $`S` $`(S \otimes_{R} N)`.
* {forward}`LinearMap.tensorProduct_mk_injective_of_injective`: for a faithful algebra $`S`, the map
  $`m \mapsto 1 \otimes m` is injective on the nondegenerate side of a pairing.
* {forward}`LinearMap.isPerfPair_baseChangePairing`: the extension of a perfect pairing with a
  finite free side is perfect; for a bilinear form this is the instance
  {forward}`LinearMap.BilinForm.isPerfPair_baseChange`.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R M N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The extension of scalars of a pairing $`p : M \times N \to R` along an {lean}`R`-algebra
{lean}`S`: the {lean}`S`-bilinear pairing of $`S \otimes_{R} M` with $`S \otimes_{R} N` sending
$`(a \otimes m, b \otimes n)` to $`a \cdot b \cdot p(m, n)`. -/
noncomputable def baseChangePairing (p : M →ₗ[R] N →ₗ[R] R) :
    S ⊗[R] M →ₗ[S] S ⊗[R] N →ₗ[S] S :=
  (Dual.baseChange S ∘ₗ p).liftBaseChange S

variable (p : M →ₗ[R] N →ₗ[R] R)

@[simp]
theorem baseChangePairing_tmul_tmul (a b : S) (m : M) (n : N) :
    p.baseChangePairing S (a ⊗ₜ m) (b ⊗ₜ n) = a * b * algebraMap R S (p m n) := by
  simp [baseChangePairing, Algebra.smul_def]
  ring

/-- Extending scalars commutes with swapping the two sides of a pairing. -/
theorem flip_baseChangePairing :
    (p.baseChangePairing S).flip = p.flip.baseChangePairing S := by
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp [mul_comm]

/-- If {lean}`p` is injective on the left and {lean}`algebraMap R S` is injective, then so is
$`m \mapsto 1 \otimes m`: the extended pairing sends $`(1 \otimes m, 1 \otimes n)` to the image of
$`p(m, n)`. -/
theorem tensorProduct_mk_injective_of_injective [FaithfulSMul R S] (hp : Function.Injective p) :
    Function.Injective (TensorProduct.mk R S M 1) := by
  refine fun m m' h ↦ hp (LinearMap.ext fun n ↦ FaithfulSMul.algebraMap_injective R S ?_)
  simpa using congr($(congrArg (p.baseChangePairing S) h) (1 ⊗ₜ n))

/-- On the {lean}`M`-side, the extended pairing is the base change of {lean}`p`, viewed as a map
into {lean}`Dual R N`, followed by the identification of {lean}`S ⊗[R] Dual R N` with
{lean}`Dual S (S ⊗[R] N)`. -/
theorem baseChangePairing_eq_toDualBaseChange_comp [Free R N] [Module.Finite R N] :
    p.baseChangePairing S =
      ((TensorProduct.isBaseChange R N S).toDualBaseChange.toLinearMap ∘ₗ p.baseChange S) := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine (TensorProduct.isBaseChange R N S).algHom_ext _ _ fun n ↦ ?_
  simpa using ((TensorProduct.isBaseChange R N S).toDualBaseChange_tmul a (p m) n).symm

/-- If {lean}`p` identifies {lean}`M` with {lean}`Dual R N` and {lean}`N` is finite and free, then
the extended pairing identifies $`S \otimes_{R} M` with {lean}`Dual S (S ⊗[R] N)`. -/
theorem bijective_baseChangePairing [Free R N] [Module.Finite R N]
    (hp : Function.Bijective p) : Function.Bijective (p.baseChangePairing S) := by
  rw [baseChangePairing_eq_toDualBaseChange_comp]
  exact (TensorProduct.isBaseChange R N S).toDualBaseChange.bijective.comp
    ((LinearEquiv.ofBijective p hp).baseChange R S _ _).bijective

/-- *Extension of scalars preserves perfect pairings.* If {lean}`p` is perfect and {lean}`N` is
finite and free, then the extended pairing of $`S \otimes_{R} M` with $`S \otimes_{R} N` is perfect
over {lean}`S`. (The module {lean}`M` is then finite and free too, being isomorphic to
{lean}`Dual R N`.) -/
instance isPerfPair_baseChangePairing [p.IsPerfPair] [Free R N] [Module.Finite R N] :
    (p.baseChangePairing S).IsPerfPair := by
  have : Free R M := .of_equiv p.toPerfPair.symm
  have : Module.Finite R M := .equiv p.toPerfPair.symm
  refine ⟨p.bijective_baseChangePairing S (IsPerfPair.bijective_left p), ?_⟩
  rw [flip_baseChangePairing]
  exact p.flip.bijective_baseChangePairing S (IsPerfPair.bijective_right p)

/-- For a bilinear form, the extended pairing is the base change of the form. -/
theorem BilinForm.baseChange_eq_baseChangePairing (B : LinearMap.BilinForm R M) :
    B.baseChange S = B.baseChangePairing S := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
  simp [Algebra.smul_def, mul_comm]

/-- *Extension of scalars preserves perfect bilinear forms* on a finite free module. -/
instance BilinForm.isPerfPair_baseChange (B : LinearMap.BilinForm R M) [B.IsPerfPair] [Free R M]
    [Module.Finite R M] : (B.baseChange S).IsPerfPair := by
  rw [BilinForm.baseChange_eq_baseChangePairing]
  infer_instance

end LinearMap
