/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.GroupAction.AlgHom

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps between tensor products of algebras

The base change {name}`Algebra.TensorProduct.map` ({name}`AlgHom.id` $`R` $`S`) $`f`, a map
$`S \otimes_{R} B \to S \otimes_{R} C`, of an $`R`-algebra map $`f` from $`B` to $`C` agrees with
{name}`LinearMap.lTensor` $`S` applied to the underlying linear map of $`f`, and similarly on the
right with {name}`LinearMap.rTensor` $`S`. This lets results about base change of linear maps, such
as flatness preserving injectivity and exactness, be applied to base change of algebra maps.

For an $`S`-algebra $`B` over $`R` which need not be commutative, the multiplication maps
$`S \otimes_{R} B \to B` and $`B \otimes_{R} S \to B` are $`S`-algebra maps, because $`S` acts
through its central image in $`B`. Mathlib's {name}`Algebra.TensorProduct.lmul''` and
{name}`Algebra.TensorProduct.productMap` require a commutative target.

For commutative $`R`-algebras $`A` and $`B`, the tensor product $`A \otimes_{R} B` is the pushout of
$`A \leftarrow R \to B` in commutative semirings. Mathlib's {name}`Algebra.TensorProduct.productMap`
expresses this universal property for algebra homomorphisms into an $`R`-algebra, and
{name}`Algebra.TensorProduct.ringHom_ext` is its uniqueness half for ring homomorphisms.
{forward}`Algebra.TensorProduct.liftRingHomOfCommute` is the existence half for ring homomorphisms:
ring homomorphisms $`x` from $`A` to $`T` and $`y` from $`B` to $`T` which agree on $`R` and have
commuting images induce $`a \otimes b \mapsto x(a) \cdot y(b)`, for any semirings $`A`, $`B` and
$`T`, with no $`R`-algebra structure on $`T` involved; {forward}`Algebra.TensorProduct.liftRingHom`
is its case of a commutative $`T`. This is the form needed when $`T` already carries an $`R`-algebra
structure which $`x` and $`y` do not respect, for instance when $`T` is itself a tensor product over
$`R` and $`x` twists the first factor by a ring automorphism.

Mathlib's {name}`LinearMap.tensorProduct` and {name}`LinearMap.tensorProductEnd` send $`a \otimes f`
to $`a` times the base change of $`f`, but their generated computation lemmas unfold to
{name}`TensorProduct.liftAux`; this file records their values on pure tensors as {tactic}`simp`
lemmas of higher priority than the generated ones, so the public {name}`LinearMap.baseChange` API
applies.

## Main declarations

* {forward}`Subalgebra.toSubmodule_baseChange`: the underlying submodule of
  {name}`Subalgebra.baseChange` $`T` $`C` is {name}`Submodule.baseChange` $`T`
  ({name}`Subalgebra.toSubmodule` $`C`).
* {forward}`Subalgebra.toSubmodule_comap_includeRight`: the underlying submodule of the inverse
  image of a subalgebra under $`s \mapsto 1 \otimes s`.
* {forward}`Subalgebra.baseChange_bot`: the base change of the bottom subalgebra is the bottom
  subalgebra.
* {forward}`AlgHom.lTensor_toLinearMap_apply`: {name}`LinearMap.lTensor` $`S` of
  {name}`AlgHom.toLinearMap` $`f` is {name}`Algebra.TensorProduct.map` ({name}`AlgHom.id` $`R` $`S`)
  $`f`.
* {forward}`AlgHom.rTensor_toLinearMap_apply`: {name}`LinearMap.rTensor` $`S` of
  {name}`AlgHom.toLinearMap` $`f` is {name}`Algebra.TensorProduct.map` $`f` ({name}`AlgHom.id` $`R`
  $`S`).
* {forward}`Algebra.TensorProduct.rTensor_comp`,
  {forward}`Subalgebra.rTensor_val_comp_rTensor_inclusion`: composition of right tensor-product maps
  and its specialization to coefficient inclusions.
* {forward}`Ideal.map_rTensor_map_rTensor`,
  {forward}`Ideal.map_rTensor_inclusion_map_rTensor_inclusion`: extension of an ideal along
  successive coefficient tensor maps equals extension along the composite.
* {forward}`AlgHom.lTensor_rTensor_comm`: scalar extension of an algebra map commutes with changing
  the coefficient algebra.
* {forward}`AlgHom.productMap_comp_lTensor`: precomposition of a product map along its second
  factor.
* {forward}`AlgHom.productMap_comp_lTensor_of_comp_eq`: naturality of a product map under a
  compatible map of coefficient algebras.
* {forward}`AlgHom.productMap_comp_lTensor_algEquiv`: precomposition on the scalar factor by an
  automorphism transports the other factor by the inverse automorphism.
* {forward}`AlgHom.map_comp_productMap_includeRight`: changing the coefficient algebra of a product
  map postcomposes its first factor and preserves the canonical inclusion of the second factor.
* {forward}`AlgHom.apply_one_tmul_algebraMap`: an algebra map out of $`K \otimes_{R} S` sends
  $`1 \otimes \operatorname{algebraMap}(A, S, a)` to the image of $`a` in $`L` through
  $`A \to K \to L`.
* {forward}`LinearMap.tensorProduct_tmul`, {forward}`LinearMap.tensorProductEnd_tmul`: the extension
  of linear maps and of endomorphisms sends $`a \otimes f` to $`a` times
  {name}`LinearMap.baseChange` $`A` $`f`.
* {forward}`Algebra.TensorProduct.mulLeft`, {forward}`Algebra.TensorProduct.mulRight`: the
  multiplication maps $`s \otimes b \mapsto s \cdot b` and $`b \otimes t \mapsto b \cdot t`.
* {forward}`Algebra.TensorProduct.liftRingHomOfCommute` $`x` $`y` $`h` $`hxy`: the ring homomorphism
  $`a \otimes b \mapsto x(a) \cdot y(b)` for ring homomorphisms with commuting images, and
  {forward}`Algebra.TensorProduct.liftRingHom` $`x` $`y` $`h` for a commutative target.
* {forward}`Algebra.TensorProduct.map_productMap_eq_zero_of_comp_eq`: if $`p : T \to U` equalizes
  $`f, g : S \to T`, then $`p` kills $`\operatorname{productMap}(f, g, e)`
  ($`s \otimes t \mapsto f(s) \cdot g(t)`) for every $`e` in the kernel of multiplication
  $`S \otimes_{R} S \to S`.
* {forward}`Algebra.TensorProduct.productMap_mem_of_comp_eq`: if $`f, g` agree modulo an ideal $`J`
  of $`T`, then $`\operatorname{productMap}(f, g, e) \in J` for every such $`e`.
* {forward}`AlgHom.productMap_comp_includeLeft_includeRight`: an algebra map $`g` out of
  $`H_1 \otimes_{R} H_2` is the {name (full := Algebra.TensorProduct.productMap)}`productMap` of its
  restrictions along the two canonical inclusions; $`H_1` and $`H_2` need not be commutative.
* {forward}`Algebra.TensorProduct.mulLeft_map`,
  {forward}`Algebra.TensorProduct.mulLeft_map_includeRight`: naturality of tensor multiplication and
  cancellation of an inserted middle factor $`1`.
* {forward}`Algebra.TensorProduct.map_rTensor_eq_rTensor_lTensor`: $`g \otimes \varphi` after
  $`f \otimes id` is $`(g \circ f) \otimes id` after $`id \otimes \varphi`, for algebra maps
  $`g, \varphi` and a linear map $`f`.
* {forward}`Algebra.TensorProduct.map_assoc_tmul_one`: applying $`f : B \otimes_{R} C \to D` after
  reassociating $`y \otimes 1` is the base change of $`b \mapsto f (b \otimes 1)`.
* {forward}`Algebra.TensorProduct.assoc_comp_includeLeft_comp_includeLeft`,
  {forward}`Algebra.TensorProduct.assoc_comp_includeLeft_comp_includeRight`,
  {forward}`Algebra.TensorProduct.assoc_comp_includeRight`: the associator restricted to each of the
  three tensor factors.
* {forward}`Algebra.TensorProduct.map_comm_comp_map_includeLeft`,
  {forward}`Algebra.TensorProduct.map_comm_comp_map_includeRight`: the flip of the first two factors
  after {name}`Algebra.TensorProduct.includeLeft` $`\otimes \operatorname{id}` or
  {name}`Algebra.TensorProduct.includeRight` $`\otimes \operatorname{id}`.
* {forward}`Algebra.TensorProduct.map_comp_map_of_comp_eq_left`,
  {forward}`Algebra.TensorProduct.map_comp_map_of_comp_eq_right`: $`g \otimes id` and
  $`id \otimes g` commute with tensor maps when $`g` commutes with their factors.
* {forward}`Algebra.TensorProduct.mapRingHom_id_eq_map`,
  {forward}`Algebra.TensorProduct.mapRingHom_id_surjective`,
  {forward}`Algebra.TensorProduct.ker_mapRingHom_id`: over the identity of the base,
  {name (full := Algebra.TensorProduct.mapRingHom)}`mapRingHom` is
  {name}`Algebra.TensorProduct.map`; for surjective maps it is surjective, and its kernel is
  generated by the two kernels.
* {forward}`Algebra.TensorProduct.coe_rid`: the right unitor $`A \otimes_{R} R \to A` (an
  $`S`-algebra equivalence) is, as a function, the linear right unitor over $`R`, whatever the
  scalars $`S`.
* {forward}`AlgHom.sectionBaseChange`: the base change $`T \otimes_{A} B \to T` (a $`T`-algebra map)
  of an $`A`-algebra map $`s : B \to A`, that is, the pullback to $`\operatorname{Spec} T` of the
  section of $`\operatorname{Spec} B \to \operatorname{Spec} A` given by $`s`, with its value
  {forward}`AlgHom.sectionBaseChange_sum_tmul` on sums of pure tensors, its naturality
  {forward}`AlgHom.sectionBaseChange_rTensor` in $`T`, and its transitivity
  {forward}`AlgHom.sectionBaseChange_sectionBaseChange` along $`A \to A' \to T`.
* {forward}`AlgHom.semilinearTwist` applied to y, σ, φ and hφ: the twist
  $`(\sigma^{-1} \otimes T) \circ y \circ \varphi` of an algebra map $`y : D \to C \otimes_{A} T`
  over $`C` by a ring homomorphism $`\varphi` semilinear over an automorphism $`\sigma` of $`C`.
* {forward}`AlgEquiv.ofCommRight` applied to $`e` and $`he`: swaps the tensor factors of $`e`, a
  $`T`-algebra equivalence from $`T \otimes_{A} B` to $`S`, sending $`1 \otimes b` to
  {name}`algebraMap` $`B` $`S` $`b`, producing a $`B`-algebra equivalence from $`B \otimes_{A} T` to
  $`S`.
* {forward}`AlgEquiv.ofCommRight_comp_lTensor`: compatibility of {forward}`AlgEquiv.ofCommRight`
  with towers $`A \to B \to C` via {name}`Algebra.TensorProduct.cancelBaseChange`.
-/

public section

open TensorProduct

/-- Right tensor-product maps preserve composition of algebra homomorphisms. -/
theorem Algebra.TensorProduct.rTensor_comp {R S S' A C D : Type*}
    [CommSemiring R] [CommSemiring S'] [Semiring S] [Semiring A] [Semiring C] [Semiring D]
    [Algebra R S] [Algebra R A] [Algebra R C] [Algebra R D]
    [Algebra R S'] [Algebra S' A] [Algebra S' C] [Algebra S' D]
    [IsScalarTower R S' A] [IsScalarTower R S' C] [IsScalarTower R S' D]
    (g : C →ₐ[S'] D) (f : A →ₐ[S'] C) :
    Algebra.TensorProduct.rTensor (R := R) S (g.comp f) =
      (Algebra.TensorProduct.rTensor (R := R) S g).comp
        (Algebra.TensorProduct.rTensor (R := R) S f) := by
  simpa only [AlgHom.comp_id] using
    (Algebra.TensorProduct.map_comp g f (AlgHom.id R S) (AlgHom.id R S))

namespace Subalgebra

variable {R B S : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring S] [Algebra R B]
  [Algebra R S]

/-- Tensoring the inclusion into a larger coefficient subalgebra and then its value map
is the tensor of the original coefficient map. -/
@[simp]
theorem rTensor_val_comp_rTensor_inclusion {A C : Subalgebra R B} (h : A ≤ C) :
    (Algebra.TensorProduct.rTensor (R := R) S C.val).comp
      (Algebra.TensorProduct.rTensor (R := R) S (Subalgebra.inclusion h)) =
      Algebra.TensorProduct.rTensor (R := R) S A.val := by
  rw [← Algebra.TensorProduct.rTensor_comp, Subalgebra.val_comp_inclusion]

end Subalgebra

namespace Ideal

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Extending an ideal along two tensor-product algebra maps is extension along their
composite. -/
theorem map_rTensor_map_rTensor {A C D : Type*} [CommSemiring A] [CommSemiring C] [CommSemiring D]
    [Algebra R A] [Algebra R C] [Algebra R D] (f : A →ₐ[R] C) (g : C →ₐ[R] D)
    (J : Ideal (A ⊗[R] S)) :
    (J.map (Algebra.TensorProduct.rTensor S f).toRingHom).map
      (Algebra.TensorProduct.rTensor S g).toRingHom =
      J.map (Algebra.TensorProduct.rTensor S (g.comp f)).toRingHom := by
  simp only [Ideal.map_map, AlgHom.toRingHom_eq_coe]
  rw [← AlgHom.comp_toRingHom, ← Algebra.TensorProduct.rTensor_comp]

/-- Extending an ideal along two coefficient inclusions agrees with extension along the
composite inclusion. -/
theorem map_rTensor_inclusion_map_rTensor_inclusion {B : Type*} [CommSemiring B] [Algebra R B]
    {A C D : Subalgebra R B} (hAC : A ≤ C) (hCD : C ≤ D) (J : Ideal (A ⊗[R] S)) :
    (J.map (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion hAC)).toRingHom).map
      (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion hCD)).toRingHom =
      J.map (Algebra.TensorProduct.rTensor S (Subalgebra.inclusion (hAC.trans hCD))).toRingHom := by
  rw [map_rTensor_map_rTensor, Subalgebra.inclusion_comp_inclusion]

end Ideal

/-- The underlying submodule of a base-changed subalgebra is the base change of its
underlying submodule. -/
theorem Subalgebra.toSubmodule_baseChange {R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (T : Type*) [CommSemiring T] [Algebra R T] (C : Subalgebra R S) :
    Subalgebra.toSubmodule (C.baseChange T) = (Subalgebra.toSubmodule C).baseChange T :=
  -- Both ranges use the tensor map induced by the identity on `T` and the inclusion of `C`.
  -- The algebra tensor map and the base change of the linear inclusion have the same function.
  rfl

/-- The underlying submodule of the inverse image of a subalgebra of $`T \otimes_{R} S` under
$`s \mapsto 1 \otimes s` is the inverse image of its underlying submodule. -/
theorem Subalgebra.toSubmodule_comap_includeRight {R S T : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [CommSemiring T] [Algebra R T] (D : Subalgebra T (T ⊗[R] S)) :
    Subalgebra.toSubmodule
        ((D.restrictScalars R).comap (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S)) =
      ((Subalgebra.toSubmodule D).restrictScalars R).comap (TensorProduct.mk R T S 1) := by
  ext x
  simp only [Subalgebra.mem_toSubmodule, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars,
    Algebra.TensorProduct.includeRight_apply, Submodule.mem_comap, Submodule.restrictScalars_mem,
    TensorProduct.mk_apply]

/-- Base change of subalgebras is monotone. -/
theorem Subalgebra.baseChange_mono {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (T : Type*) [CommSemiring T] [Algebra R T] {C D : Subalgebra R S} (h : C ≤ D) :
    C.baseChange T ≤ D.baseChange T := by
  rw [← Subalgebra.toSubmodule.le_iff_le, Subalgebra.toSubmodule_baseChange,
    Subalgebra.toSubmodule_baseChange]
  exact Submodule.baseChange_mono T (Subalgebra.toSubmodule.monotone h)

/-- The base change of the bottom subalgebra is the bottom subalgebra:
$`t \otimes r = (r t) \otimes 1` for $`r` in the image of {lean}`R`. -/
@[simp]
theorem Subalgebra.baseChange_bot {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (T : Type*) [CommSemiring T] [Algebra R T] :
    (⊥ : Subalgebra R S).baseChange T = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 s.property
    have : t ⊗ₜ[R] (s : S) = algebraMap T (T ⊗[R] S) (r • t) := by
      rw [← hr, Algebra.algebraMap_eq_smul_one, ← smul_tmul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa [this] using (⊥ : Subalgebra T (T ⊗[R] S)).algebraMap_mem (r • t)
  | add x y hx hy => simpa using add_mem hx hy

/-- Base change of the underlying linear map of an algebra map is the base change of the
algebra map. -/
theorem AlgHom.lTensor_toLinearMap_apply {R B C : Type*} (S : Type*) [CommSemiring R]
    [Semiring S] [Algebra R S] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (f : B →ₐ[R] C) (x : S ⊗[R] B) :
    f.toLinearMap.lTensor S x = Algebra.TensorProduct.map (AlgHom.id R S) f x := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp
  | add x y hx hy => simp [hx, hy]

/-- Right base change of the underlying linear map of an algebra map is the right base change of
the algebra map. -/
theorem AlgHom.rTensor_toLinearMap_apply {R B C : Type*} (S : Type*) [CommSemiring R]
    [Semiring S] [Algebra R S] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (f : B →ₐ[R] C) (x : B ⊗[R] S) :
    f.toLinearMap.rTensor S x = Algebra.TensorProduct.map f (AlgHom.id R S) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b s => simp
  | add x y hx hy => simp [hx, hy]

/-- The natural map {lean}`A ⊗[R] (M →ₗ[R] N) → (A ⊗[R] M →ₗ[A] A ⊗[R] N)` sends $`a \otimes f` to
{lean}`a • f.baseChange A`, so that {name}`LinearMap.baseChange_tmul` computes its values on pure
tensors. -/
@[simp high]
theorem LinearMap.tensorProduct_tmul {R A M N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (a : A)
    (f : M →ₗ[R] N) : LinearMap.tensorProduct R A M N (a ⊗ₜ f) = a • f.baseChange A := by
  simp only [LinearMap.tensorProduct_apply, TensorProduct.liftAux_tmul,
    LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    LinearMap.baseChangeHom_apply]

/-- The natural algebra map {lean}`A ⊗[R] Module.End R M → Module.End A (A ⊗[R] M)` sends
$`a \otimes f` to {lean}`a • f.baseChange A`. -/
@[simp high]
theorem LinearMap.tensorProductEnd_tmul {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] (a : A) (f : Module.End R M) :
    LinearMap.tensorProductEnd R A M (a ⊗ₜ f) = a • f.baseChange A :=
  LinearMap.tensorProduct_tmul a f

/-- Extension of scalars of an algebra map commutes with changing the coefficient algebra. -/
theorem AlgHom.lTensor_rTensor_comm {R B C D E : Type*} [CommSemiring R]
    [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C]
    [Semiring D] [Algebra R D] [Semiring E] [Algebra R E]
    (φ : D →ₐ[R] E) (ρ : B →ₐ[R] C) (x : B ⊗[R] D) :
    Algebra.TensorProduct.lTensor (S := C) C φ (Algebra.TensorProduct.rTensor D ρ x) =
      Algebra.TensorProduct.rTensor E ρ (Algebra.TensorProduct.lTensor (S := B) B φ x) := by
  have hC : (Algebra.TensorProduct.lTensor (S := C) C φ).restrictScalars R =
      Algebra.TensorProduct.map (AlgHom.id R C) φ := by ext <;> simp
  have hB : (Algebra.TensorProduct.lTensor (S := B) B φ).restrictScalars R =
      Algebra.TensorProduct.map (AlgHom.id R B) φ := by ext <;> simp
  rw [← AlgHom.coe_restrictScalars' R (Algebra.TensorProduct.lTensor (S := C) C φ), hC,
    ← AlgHom.coe_restrictScalars' R (Algebra.TensorProduct.lTensor (S := B) B φ), hB,
    ← AlgHom.lTensor_toLinearMap_apply, ← AlgHom.lTensor_toLinearMap_apply,
    Algebra.TensorProduct.rTensor, Algebra.TensorProduct.rTensor,
    ← AlgHom.rTensor_toLinearMap_apply, ← AlgHom.rTensor_toLinearMap_apply]
  exact LinearMap.lTensor_rTensor_comm ρ.toLinearMap φ.toLinearMap x

open Algebra.TensorProduct in
/-- Precomposing a product map with scalar extension precomposes its second factor. -/
@[simp]
theorem AlgHom.productMap_comp_lTensor {R A B C D : Type*}
    [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [CommSemiring D]
    [Algebra R A] [Algebra R B]
    [Algebra R C] [Algebra R D] (f : A →ₐ[R] D) (g : C →ₐ[R] D) (h : B →ₐ[R] C) :
    (productMap f g).comp (lTensor (S := R) A h) = productMap f (g.comp h) :=
  Algebra.TensorProduct.ext' (by simp)

open Algebra.TensorProduct in
/-- A compatible map of coefficient algebras commutes with evaluation by a product map. -/
theorem AlgHom.productMap_comp_lTensor_of_comp_eq {R A D D' : Type*}
    [CommSemiring R] [Semiring A] [CommSemiring D] [CommSemiring D']
    [Algebra R A] [Algebra R D] [Algebra R D']
    (g : D →ₐ[R] D') {ψ : A →ₐ[R] D} {φ : A →ₐ[R] D'} (hφ : g.comp ψ = φ) :
    (productMap φ (AlgHom.id R D')).comp (lTensor (S := R) A g) =
      g.comp (productMap ψ (AlgHom.id R D)) := by
  rw [AlgHom.productMap_comp_lTensor, AlgHom.id_comp, comp_productMap, hφ, AlgHom.comp_id]

open Algebra.TensorProduct in
/-- Precomposing the scalar factor of a product map by an automorphism is the automorphism
applied to the product map whose other factor is transported by its inverse. -/
theorem AlgHom.productMap_comp_lTensor_algEquiv {R A B : Type*}
    [CommSemiring R] [Semiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (σ : B ≃ₐ[R] B) :
    (productMap f (AlgHom.id R B)).comp (lTensor (S := R) A σ.toAlgHom) =
      σ.toAlgHom.comp (productMap (σ⁻¹ • f) (AlgHom.id R B)) := by
  apply AlgHom.productMap_comp_lTensor_of_comp_eq
  ext a
  simp

open Algebra.TensorProduct in
/-- Changing the coefficient algebra of a product map postcomposes its first factor and
preserves the canonical inclusion of the second factor. -/
theorem AlgHom.map_comp_productMap_includeRight {R A S T B : Type*}
    [CommSemiring R] [Semiring A] [CommSemiring S] [CommSemiring T] [CommSemiring B]
    [Algebra R A] [Algebra R S] [Algebra R T] [Algebra R B]
    (f : A →ₐ[R] S) (σ : S →ₐ[R] T) :
    (map σ (AlgHom.id R B)).comp
        (productMap ((includeLeft : S →ₐ[R] S ⊗[R] B).comp f) includeRight) =
      productMap ((includeLeft : T →ₐ[R] T ⊗[R] B).comp (σ.comp f)) includeRight := by
  rw [comp_productMap, ← AlgHom.comp_assoc, map_comp_includeLeft, AlgHom.comp_assoc,
    map_comp_includeRight, AlgHom.comp_id]

namespace Algebra.TensorProduct

/-- Specializing the left tensor factor to a scalar evaluates the product map. -/
theorem lid_map_toLinearMap_apply {R A C B : Type*} [CommSemiring R] [Semiring A]
    [Semiring C] [CommSemiring B] [Algebra R A] [Algebra R C] [Algebra R B]
    (f : A →ₐ[R] R) (g : C →ₐ[R] B) (z : A ⊗[R] C) :
    _root_.TensorProduct.lid R B (_root_.TensorProduct.map f.toLinearMap g.toLinearMap z) =
      productMap ((Algebra.ofId R B).comp f) g z := by
  have he : (_root_.TensorProduct.lid R B).toLinearMap ∘ₗ
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap =
      (productMap ((Algebra.ofId R B).comp f) g).toLinearMap := by
    apply _root_.TensorProduct.ext'
    intro a c
    simp [Algebra.smul_def]
  exact LinearMap.congr_fun he z

section LiftRingHomOfCommute

variable {R A B T : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [Semiring T]

/-- The ring homomorphism {lean}`A ⊗[R] B →+* T`, $`a \otimes b \mapsto x(a) \cdot y(b)`, induced by
ring homomorphisms {lean}`x : A →+* T` and {lean}`y : B →+* T` which agree on {lean}`R` and have
commuting images. This is the ring-homomorphism form of {name}`Algebra.TensorProduct.lift`: no
{lean}`R`-algebra structure on {lean}`T` is involved, and {lean}`T` need not be commutative. -/
noncomputable def liftRingHomOfCommute (x : A →+* T) (y : B →+* T)
    (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))
    (hxy : ∀ a b, Commute (x a) (y b)) : A ⊗[R] B →+* T :=
  let C := Subsemiring.centralizer (Set.range (x.comp (algebraMap R A)))
  let x' : A →+* C := x.codRestrict C fun a ↦ by
    rintro _ ⟨r, rfl⟩
    exact ((Algebra.commute_algebraMap_left r a).map x).eq
  let y' : B →+* C := y.codRestrict C fun b ↦ by
    rintro _ ⟨r, rfl⟩
    have hr : x (algebraMap R A r) = y (algebraMap R B r) := congr($h r)
    rw [RingHom.comp_apply, hr]
    exact ((Algebra.commute_algebraMap_left r b).map y).eq
  letI : Algebra R C := (x'.comp (algebraMap R A)).toAlgebra' fun r c ↦
    Subtype.ext (c.property _ ⟨r, rfl⟩)
  C.subtype.comp (lift (S := R) { x' with commutes' := fun _ ↦ rfl }
    { y' with commutes' := fun r ↦ Subtype.ext (congr($h r).symm) }
    fun a b ↦ Subtype.ext (hxy a b).eq).toRingHom

variable (x : A →+* T) (y : B →+* T) (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))
  (hxy : ∀ a b, Commute (x a) (y b))

@[simp]
theorem liftRingHomOfCommute_tmul (a : A) (b : B) :
    liftRingHomOfCommute x y h hxy (a ⊗ₜ b) = x a * y b := by
  -- `lift_tmul` gives `x' a * y' b` in the centralizer, whose subtype coercion is `x a * y b`.
  unfold liftRingHomOfCommute
  rfl

@[simp]
theorem liftRingHomOfCommute_comp_includeLeftRingHom :
    (liftRingHomOfCommute x y h hxy).comp includeLeftRingHom = x := by
  ext a
  simp

@[simp]
theorem liftRingHomOfCommute_comp_includeRight :
    (liftRingHomOfCommute x y h hxy).comp (includeRight : B →ₐ[R] A ⊗[R] B) = y := by
  ext b
  simp

end LiftRingHomOfCommute

section LiftRingHom

variable {R A B T : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [CommSemiring T]

/-- The ring homomorphism {lean}`A ⊗[R] B →+* T`, $`a \otimes b \mapsto x(a) \cdot y(b)`, induced by
ring homomorphisms {lean}`x : A →+* T` and {lean}`y : B →+* T` into a commutative semiring which
agree on {lean}`R`: the case of {name}`liftRingHomOfCommute` where the images commute automatically.
The sources {lean}`A` and {lean}`B` need not be commutative, and no {lean}`R`-algebra structure on
{lean}`T` is involved. -/
noncomputable def liftRingHom (x : A →+* T) (y : B →+* T)
    (h : x.comp (algebraMap R A) = y.comp (algebraMap R B)) : A ⊗[R] B →+* T :=
  liftRingHomOfCommute x y h fun _ _ ↦ .all _ _

variable (x : A →+* T) (y : B →+* T) (h : x.comp (algebraMap R A) = y.comp (algebraMap R B))

@[simp]
theorem liftRingHom_tmul (a : A) (b : B) : liftRingHom x y h (a ⊗ₜ b) = x a * y b := by
  simp [liftRingHom]

@[simp]
theorem liftRingHom_comp_includeLeftRingHom :
    (liftRingHom x y h).comp includeLeftRingHom = x := by
  ext a
  simp

@[simp]
theorem liftRingHom_comp_includeRight :
    (liftRingHom x y h).comp (includeRight : B →ₐ[R] A ⊗[R] B) = y := by
  ext b
  simp

end LiftRingHom

section MapInclude

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

/-- The flip of the first two factors after {name}`Algebra.TensorProduct.includeLeft`
$`\otimes \operatorname{id}` is {name}`Algebra.TensorProduct.includeRight`
$`\otimes \operatorname{id}`. -/
theorem map_comm_comp_map_includeLeft :
    (map (Algebra.TensorProduct.comm R A B).toAlgHom (AlgHom.id R C)).comp
        (map (includeLeft : A →ₐ[R] A ⊗[R] B) (AlgHom.id R C)) =
      map (includeRight : A →ₐ[R] B ⊗[R] A) (AlgHom.id R C) := by
  rw [← map_comp, AlgHom.comp_id, comm_comp_includeLeft]

/-- The flip of the first two factors after {name}`Algebra.TensorProduct.includeRight`
$`\otimes \operatorname{id}` is {name}`Algebra.TensorProduct.includeLeft`
$`\otimes \operatorname{id}`. -/
theorem map_comm_comp_map_includeRight :
    (map (Algebra.TensorProduct.comm R A B).toAlgHom (AlgHom.id R C)).comp
        (map (includeRight : B →ₐ[R] A ⊗[R] B) (AlgHom.id R C)) =
      map (includeLeft : B →ₐ[R] B ⊗[R] A) (AlgHom.id R C) := by
  rw [← map_comp, AlgHom.comp_id, comm_comp_includeRight]

variable {D E F : Type*} [Semiring D] [Algebra R D] [Semiring E] [Algebra R E] [Semiring F]
  [Algebra R F]

/-- A map $`g' \otimes id` after $`\varphi \otimes \chi` is $`\psi \otimes \chi` after
$`g \otimes id` when $`\psi \circ g = g' \circ \varphi`. -/
theorem map_comp_map_of_comp_eq_left {φ : A →ₐ[R] B} {g : A →ₐ[R] C} {g' : B →ₐ[R] D}
    {ψ : C →ₐ[R] D} (χ : E →ₐ[R] F) (hg : ψ.comp g = g'.comp φ) :
    (map g' (AlgHom.id R F)).comp (map φ χ) = (map ψ χ).comp (map g (AlgHom.id R E)) := by
  rw [← map_comp, ← map_comp, ← hg, AlgHom.id_comp, AlgHom.comp_id]

/-- A map $`id \otimes g'` after $`\chi \otimes \varphi` is $`\chi \otimes \psi` after
$`id \otimes g` when $`\psi \circ g = g' \circ \varphi`. -/
theorem map_comp_map_of_comp_eq_right {φ : A →ₐ[R] B} {g : A →ₐ[R] C} {g' : B →ₐ[R] D}
    {ψ : C →ₐ[R] D} (χ : E →ₐ[R] F) (hg : ψ.comp g = g'.comp φ) :
    (map (AlgHom.id R F) g').comp (map χ φ) = (map χ ψ).comp (map (AlgHom.id R E) g) := by
  rw [← map_comp, ← map_comp, ← hg, AlgHom.id_comp, AlgHom.comp_id]

end MapInclude

/-- Applying {name}`liftRingHom` after tensor reassociation separates the first factor from the
remaining two factors. -/
theorem liftRingHom_assoc_symm_tmul {R A B C T : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    [CommSemiring T] (x : A ⊗[R] B →+* T) (τ : C →+* T)
    (hτ : x.comp (algebraMap R (A ⊗[R] B)) = τ.comp (algebraMap R C)) (a : A) (v : B ⊗[R] C) :
    liftRingHom x τ hτ ((_root_.TensorProduct.assoc R A B C).symm (a ⊗ₜ v)) =
      x (a ⊗ₜ 1) * liftRingHom (x.comp (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom) τ
        -- `includeRight` is an `R`-algebra map, so `x ∘ includeRight` agrees with `τ` on `R`
        (by rw [RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, hτ]) v := by
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp [mul_add, tmul_add, hv, hv']
  | tmul b c => simp [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B]

/-- Reassociating $`y \otimes 1 \in (A \otimes_{R} B) \otimes_{R} C` and applying
$`f : B \otimes_{R} C \to D` to the last two factors is the base change of
$`b \mapsto f (b \otimes 1)`. -/
theorem map_assoc_tmul_one {C D : Type*} [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]
    (f : B ⊗[R] C →ₐ[R] D) (y : A ⊗[R] B) :
    map (AlgHom.id R A) f (Algebra.TensorProduct.assoc R R R A B C (y ⊗ₜ 1)) =
      map (AlgHom.id R A) (f.comp includeLeft) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- Applying $`g \otimes \varphi` after $`f \otimes id`, for algebra maps $`g, \varphi` and a linear
map {lean}`f` into the source of {lean}`g`, is applying $`id \otimes \varphi` and then
$`(g \circ f) \otimes id`. For {lean}`g` the identity this lets tensor constructions on the image of
{lean}`f` pass through a change of the coefficient algebra. -/
theorem map_rTensor_eq_rTensor_lTensor {M C D : Type*} [AddCommMonoid M] [Module R M]
    [Semiring C] [Algebra R C] [Semiring D] [Algebra R D] (g : A →ₐ[R] C) (φ : B →ₐ[R] D)
    (f : M →ₗ[R] A) (z : M ⊗[R] B) :
    map g φ (f.rTensor B z) = (g.toLinearMap ∘ₗ f).rTensor D (φ.toLinearMap.lTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul m b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

section AssocInclude

variable {C : Type*} [Semiring C] [Algebra R C]

/-- Restricting the associator
$`(A \otimes_{R} B) \otimes_{R} C \simeq A \otimes_{R} (B \otimes_{R} C)` to the left factor
{lean}`A` gives the inclusion of the left factor. -/
theorem assoc_comp_includeLeft_comp_includeLeft :
    (((Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeLeft).comp includeLeft :
      A →ₐ[R] A ⊗[R] (B ⊗[R] C)) = includeLeft :=
  AlgHom.ext fun _ ↦ rfl

/-- Restricting the associator
$`(A \otimes_{R} B) \otimes_{R} C \simeq A \otimes_{R} (B \otimes_{R} C)` to the middle factor
{lean}`B` gives the inclusion of {lean}`B` into the left factor of $`B \otimes_{R} C`. -/
theorem assoc_comp_includeLeft_comp_includeRight :
    (((Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeLeft).comp includeRight :
      B →ₐ[R] A ⊗[R] (B ⊗[R] C)) = includeRight.comp includeLeft :=
  AlgHom.ext fun _ ↦ rfl

/-- Restricting the associator
$`(A \otimes_{R} B) \otimes_{R} C \simeq A \otimes_{R} (B \otimes_{R} C)` to the right factor
{lean}`C` gives the inclusion of {lean}`C` into the right factor of $`B \otimes_{R} C`. -/
theorem assoc_comp_includeRight :
    ((Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeRight :
      C →ₐ[R] A ⊗[R] (B ⊗[R] C)) = includeRight.comp includeRight :=
  AlgHom.ext fun _ ↦ rfl

end AssocInclude

variable [Algebra S B]

/-- The image of {lean}`S` in the right factor is central in $`A \otimes_{R} B`. -/
theorem commute_one_tmul_algebraMap (x : A ⊗[R] B) (t : S) :
    Commute x (1 ⊗ₜ algebraMap S B t) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact (Commute.one_right a).tmul (Algebra.commute_algebraMap_right t b)
  | add x y hx hy => exact hx.add_left hy

variable [Algebra R S] [IsScalarTower R S B]

/-- The multiplication map {lean}`S ⊗[R] B →ₐ[S] B`, $`s \otimes b \mapsto s \cdot b`, for an
{lean}`S`-algebra {lean}`B` which need not be commutative. -/
noncomputable def mulLeft : S ⊗[R] B →ₐ[S] B :=
  lift (Algebra.ofId S B) (AlgHom.id R B)
    (fun s b ↦ by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left s _)

@[simp]
theorem mulLeft_tmul (s : S) (b : B) :
    (mulLeft (s ⊗ₜ[R] b) : B) = algebraMap S B s * b := by
  simp [mulLeft]

/-- Tensor multiplication commutes with an algebra map over {lean}`S`. -/
@[simp]
theorem mulLeft_map {C : Type*} [Semiring C] [Algebra R C] [Algebra S C]
    [IsScalarTower R S C] (f : B →ₐ[S] C) (x : S ⊗[R] B) :
    mulLeft (map (AlgHom.id R S) (f.restrictScalars R) x) = f (mulLeft x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra S B] [IsScalarTower R S B] in
/-- Multiplying the first two factors cancels insertion of $`1` in the middle factor. -/
@[simp]
theorem mulLeft_map_includeRight (x : S ⊗[R] B) :
    mulLeft (map (AlgHom.id R S) (includeRight : B →ₐ[R] S ⊗[R] B) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => simp [algebraMap_apply, tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The multiplication map {lean}`B ⊗[R] S →ₐ[S] B`, $`b \otimes t \mapsto b \cdot t`, for an
{lean}`S`-algebra {lean}`B` which need not be commutative. -/
noncomputable def mulRight : B ⊗[R] S →ₐ[S] B :=
  lift (AlgHom.id S B) (IsScalarTower.toAlgHom R S B)
    (fun b t ↦ by rw [IsScalarTower.coe_toAlgHom']; exact Algebra.commute_algebraMap_right t b)

@[simp]
theorem mulRight_tmul (b : B) (t : S) :
    (mulRight (b ⊗ₜ[R] t) : B) = b * algebraMap S B t := by
  simp [mulRight]

/-- Multiplication on a self-tensor product is surjective. -/
theorem lmul'_surjective (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] :
    Function.Surjective (lmul' R : A ⊗[R] A →ₐ[R] A) :=
  fun x ↦ ⟨x ⊗ₜ[R] 1, by simp⟩

/-- Multiplication on a self-tensor product is natural in the algebra. -/
@[simp]
theorem lmul'_map_self {R A C : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring C] [Algebra R A] [Algebra R C] (f : A →ₐ[R] C) (x : A ⊗[R] A) :
    lmul' R (map f f x) = f (lmul' R x) := by
  have h : (lmul' R).comp (map f f) = f.comp (lmul' R) := by ext <;> simp
  exact DFunLike.congr_fun h x

section Product

/-- If two algebra maps $`f, g : S \to T` agree after composing with $`p : T \to U`, then {lean}`p`
kills {lean}`productMap f g e` (the map $`s \otimes t \mapsto f(s) \cdot g(t)` applied to {lean}`e`)
for every element {lean}`e` of the kernel of multiplication $`S \otimes_{R} S \to S`. -/
theorem map_productMap_eq_zero_of_comp_eq {R S T U : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Semiring U] [Algebra R S] [Algebra R T] [Algebra R U]
    {e : S ⊗[R] S} (he : lmul' R e = 0)
    {f g : S →ₐ[R] T} (p : T →ₐ[R] U) (hfg : p.comp f = p.comp g) :
    p (productMap f g e) = 0 := by
  have hp : p.comp (productMap f g) =
      (p.comp f).comp (lmul' R) := by
    ext s
    · simp
    · simpa using DFunLike.congr_fun hfg.symm s
  simpa only [AlgHom.comp_apply, he, map_zero] using DFunLike.congr_fun hp e

/-- If two algebra maps $`f, g : S \to T` agree modulo an ideal {lean}`J` of {lean}`T`, then
{lean}`productMap f g` (the map $`s \otimes t \mapsto f(s) \cdot g(t)`) sends every element of the
kernel of multiplication $`S \otimes_{R} S \to S` into {lean}`J`. -/
theorem productMap_mem_of_comp_eq {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommRing T]
    [Algebra R S] [Algebra R T]
    {e : S ⊗[R] S} (he : lmul' R e = 0) (J : Ideal T)
    {f g : S →ₐ[R] T}
    (hfg : (Ideal.Quotient.mkₐ R J).comp f = (Ideal.Quotient.mkₐ R J).comp g) :
    productMap f g e ∈ J :=
  Ideal.Quotient.eq_zero_iff_mem.mp
    (map_productMap_eq_zero_of_comp_eq he (Ideal.Quotient.mkₐ R J) hfg)

end Product

section MapRingHom

section CommSemiring

variable {R S S' T T' : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring S']
  [CommSemiring T] [CommSemiring T'] [Algebra R S] [Algebra R S'] [Algebra R T] [Algebra R T']
  {fS : S →+* S'} {fT : T →+* T'} (HS : fS.comp (algebraMap R S) = algebraMap R S')
  (HT : fT.comp (algebraMap R T) = algebraMap R T')

/-- Over the identity of {lean}`R`, the ring homomorphism {name}`mapRingHom` of ring homomorphisms
commuting with the structure maps is {name}`Algebra.TensorProduct.map` of the corresponding
{lean}`R`-algebra maps. -/
theorem mapRingHom_id_eq_map :
    mapRingHom (RingHom.id R) fS fT HS HT =
      (map ({ fS with commutes' := RingHom.congr_fun HS } : S →ₐ[R] S')
        ({ fT with commutes' := RingHom.congr_fun HT } : T →ₐ[R] T') : S ⊗[R] T →+* S' ⊗[R] T') :=
  ringHom_ext (by ext; simp) (by ext; simp)

/-- {name}`mapRingHom` of surjective ring homomorphisms over the identity of {lean}`R` is
surjective. -/
theorem mapRingHom_id_surjective (hS : Function.Surjective fS) (hT : Function.Surjective fT) :
    Function.Surjective (mapRingHom (RingHom.id R) fS fT HS HT) := by
  rw [mapRingHom_id_eq_map HS HT, RingHom.coe_coe, ← AlgHom.coe_toLinearMap, toLinearMap_map,
    AlgebraTensorModule.map_eq]
  exact _root_.TensorProduct.map_surjective hS hT

end CommSemiring

variable {R S S' T T' : Type*} [CommRing R] [CommRing S] [CommRing S'] [CommRing T] [CommRing T']
  [Algebra R S] [Algebra R S'] [Algebra R T] [Algebra R T'] {fS : S →+* S'} {fT : T →+* T'}
  (HS : fS.comp (algebraMap R S) = algebraMap R S')
  (HT : fT.comp (algebraMap R T) = algebraMap R T')

/-- *Right exactness of the tensor product for ring homomorphisms.* The kernel of {name}`mapRingHom`
of surjective ring homomorphisms {lean}`fS`, {lean}`fT` over the identity of {lean}`R` is generated
by the images of {lean}`RingHom.ker fS` and {lean}`RingHom.ker fT`
({name}`Algebra.TensorProduct.map_ker`). -/
theorem ker_mapRingHom_id (hS : Function.Surjective fS) (hT : Function.Surjective fT) :
    RingHom.ker (mapRingHom (RingHom.id R) fS fT HS HT) =
      (RingHom.ker fS).map (includeLeft : S →ₐ[R] S ⊗[R] T) ⊔
        (RingHom.ker fT).map (includeRight : T →ₐ[R] S ⊗[R] T) := by
  rw [mapRingHom_id_eq_map HS HT, map_ker _ _ hS hT]
  -- the kernels of `fS` and `fT` as `R`-algebra maps are their kernels as ring maps
  rfl

end MapRingHom

/-- The right unitor $`A \otimes_{R} R \simeq A` is the same function whichever scalars {lean}`S` it
is linear over: it is the linear right unitor $`a \otimes r \mapsto r \cdot a` over {lean}`R`. -/
theorem coe_rid (R S A : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] :
    ⇑(Algebra.TensorProduct.rid R S A) = _root_.TensorProduct.rid R A := by
  funext x
  induction x using TensorProduct.inductionOn with
  | tmul a r => simp
  | add x y hx hy => simp [hx, hy]

end Algebra.TensorProduct

namespace AlgHom

/-- Applying an algebra homomorphism after the right tensor unitor is the same as applying the
unitor after tensoring its underlying linear map on the right. -/
theorem apply_tensorProduct_rid {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (t : A ⊗[R] R) :
    f (Algebra.TensorProduct.rid R R A t) =
      Algebra.TensorProduct.rid R R B (f.toLinearMap.rTensor R t) := by
  simpa only [← Algebra.TensorProduct.coe_rid R R A, ← Algebra.TensorProduct.coe_rid R R B,
    AlgHom.toLinearMap_apply] using (LinearMap.rid_rTensor_apply f.toLinearMap t).symm

/-- An algebra map {lean}`χ : K ⊗[R] S →ₐ[K] L` sends
$`1 \otimes \operatorname{algebraMap}(A, S, a)`, for {lean}`a` in a ring {lean}`A` below {lean}`R`,
to the image {lean}`algebraMap K L (algebraMap A K a)` of {lean}`a` in {lean}`L` through
$`A \to K \to L`. -/
theorem apply_one_tmul_algebraMap {A R K S L : Type*} [CommSemiring A] [CommSemiring R]
    [Algebra A R] [CommSemiring K] [Algebra R K] [Algebra A K] [IsScalarTower A R K] [Semiring S]
    [Algebra R S] [Algebra A S] [IsScalarTower A R S] [Semiring L] [Algebra K L]
    (χ : K ⊗[R] S →ₐ[K] L) (a : A) :
    χ (1 ⊗ₜ algebraMap A S a) = algebraMap K L (algebraMap A K a) := by
  rw [IsScalarTower.algebraMap_apply A R S, ← Algebra.TensorProduct.algebraMap_apply',
    IsScalarTower.algebraMap_apply R K (K ⊗[R] S), χ.commutes,
    ← IsScalarTower.algebraMap_apply A R K]

section ProductMap

variable {R H₁ H₂ A : Type*} [CommSemiring R] [Semiring H₁] [Semiring H₂] [CommSemiring A]
  [Algebra R H₁] [Algebra R H₂] [Algebra R A]

/-- An algebra map out of a tensor product is recovered from its two restrictions. -/
@[simp]
theorem productMap_comp_includeLeft_includeRight (g : H₁ ⊗[R] H₂ →ₐ[R] A) :
    Algebra.TensorProduct.productMap (g.comp Algebra.TensorProduct.includeLeft)
        (g.comp Algebra.TensorProduct.includeRight) = g :=
  Algebra.TensorProduct.ext' fun _ _ ↦ by simp [← map_mul]

end ProductMap

variable {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B]

/-- The base change {lean}`T ⊗[A] B →ₐ[T] T`, $`t \otimes b \mapsto t \cdot s(b)`, of an
{lean}`A`-algebra map {lean}`s : B →ₐ[A] A`. Geometrically, {lean}`s` is a section of
$`\operatorname{Spec} B \to \operatorname{Spec} A`, and this is its pullback along
$`\operatorname{Spec} T \to \operatorname{Spec} A`. -/
noncomputable def sectionBaseChange (s : B →ₐ[A] A) (T : Type*) [CommSemiring T] [Algebra A T] :
    T ⊗[A] B →ₐ[T] T :=
  liftEquiv A T B T ((Algebra.ofId A T).comp s)

@[simp]
theorem sectionBaseChange_tmul (s : B →ₐ[A] A) {T : Type*} [CommSemiring T] [Algebra A T] (t : T)
    (b : B) : s.sectionBaseChange T (t ⊗ₜ b) = t * algebraMap A T (s b) := by
  simp [sectionBaseChange]

/-- The base change of a section {lean}`s` takes $`\sum_{j \in u} t_j \otimes b_j` to
$`\sum_{j \in u} s(b_j) \cdot t_j`; for $`t_j = X_j` and a basis {lean}`b`, the generic element goes
to the linear form with coefficients $`s(b_j)`. -/
theorem sectionBaseChange_sum_tmul (s : B →ₐ[A] A) {T : Type*} [CommSemiring T] [Algebra A T]
    {κ : Type*} (u : Finset κ) (t : κ → T) (b : κ → B) :
    s.sectionBaseChange T (∑ j ∈ u, t j ⊗ₜ b j) = ∑ j ∈ u, s (b j) • t j := by
  simp [Algebra.smul_def, mul_comm]

/-- The base change of a section is natural in the base: it commutes with
{lean}`Algebra.TensorProduct.rTensor (R := A) B φ` for an {lean}`A`-algebra
map {lean}`φ : T →ₐ[A] T'`. -/
@[simp]
theorem sectionBaseChange_rTensor (s : B →ₐ[A] A) {T T' : Type*} [CommSemiring T] [Algebra A T]
    [CommSemiring T'] [Algebra A T'] (φ : T →ₐ[A] T') (x : T ⊗[A] B) :
    s.sectionBaseChange T' (Algebra.TensorProduct.rTensor B φ x) = φ (s.sectionBaseChange T x) := by
  simpa only [sectionBaseChange, ← AlgHom.comp_assoc, Algebra.comp_ofId] using
    liftEquiv_rTensor_apply ((Algebra.ofId A T).comp s) φ φ (fun _ ↦ rfl) x

/-- Base change of a section is transitive: along $`A \to A' \to T`, base changing {lean}`s` to
{lean}`A'` and then to {lean}`T` is base changing {lean}`s` to {lean}`T`, through the identification
$`T \otimes_{A'} (A' \otimes_{A} B) \simeq T \otimes_{A} B`. -/
@[simp]
theorem sectionBaseChange_sectionBaseChange {B : Type*} [CommSemiring B] [Algebra A B]
    (s : B →ₐ[A] A) {A' T : Type*} [CommSemiring A'] [Algebra A A'] [CommSemiring T]
    [Algebra A T] [Algebra A' T] [IsScalarTower A A' T] (x : T ⊗[A'] (A' ⊗[A] B)) :
    (s.sectionBaseChange A').sectionBaseChange T x =
      s.sectionBaseChange T (Algebra.TensorProduct.cancelBaseChange A A' T T B x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t y =>
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [sectionBaseChange_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.smul_def, IsScalarTower.algebraMap_apply A A' T, map_mul]
      ac_rfl
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

section SemilinearTwist

variable {C D T : Type*} [CommSemiring C] [Algebra A C] [Semiring D] [Semiring T] [Algebra A T]
  [Algebra C D]

/-- The *semilinear twist* of an algebra map {lean}`y : D →ₐ[C] C ⊗[A] T`, where {lean}`C` is a
commutative {lean}`A`-algebra, by a ring homomorphism {lean}`φ : E →+* D` semilinear over an
{lean}`A`-algebra automorphism {lean}`σ` of {lean}`C`, in the sense that
$`\varphi (c \cdot e) = \sigma c \cdot \varphi e`: the composite
$`(\sigma^{-1} \otimes T) \circ y \circ \varphi`. Neither $`y \circ \varphi` nor
$`\sigma^{-1} \otimes T` is {lean}`C`-linear, but their composite is. -/
noncomputable def semilinearTwist {E : Type*} [Semiring E] [Algebra C E] (y : D →ₐ[C] C ⊗[A] T)
    (σ : C ≃ₐ[A] C) (φ : E →+* D) (hφ : ∀ c, φ (algebraMap C E c) = algebraMap C D (σ c)) :
    E →ₐ[C] C ⊗[A] T where
  toRingHom := (Algebra.TensorProduct.rTensor T (σ.symm : C →ₐ[A] C)).toRingHom.comp
    ((y : D →+* C ⊗[A] T).comp φ)
  commutes' c := by simp [hφ]

@[simp]
theorem semilinearTwist_apply {E : Type*} [Semiring E] [Algebra C E] (y : D →ₐ[C] C ⊗[A] T)
    (σ : C ≃ₐ[A] C) (φ : E →+* D) (hφ : ∀ c, φ (algebraMap C E c) = algebraMap C D (σ c))
    (e : E) :
    y.semilinearTwist σ φ hφ e = Algebra.TensorProduct.rTensor T (σ.symm : C →ₐ[A] C) (y (φ e)) :=
  (rfl)

end SemilinearTwist

end AlgHom

namespace AlgEquiv

open scoped TensorProduct

variable {A B T S : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring T] [Semiring S]
  [Algebra A B] [Algebra A T] [Algebra B S] [Algebra T S]

/-- From a {lean}`T`-algebra equivalence {lean}`e : T ⊗[A] B ≃ₐ[T] S` sending $`1 \otimes b` to
{name}`algebraMap` $`B` $`S` $`b`, precomposing with {name}`Algebra.TensorProduct.comm` produces a
{lean}`B`-algebra equivalence {lean}`B ⊗[A] T ≃ₐ[B] S`. -/
noncomputable def ofCommRight (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) : B ⊗[A] T ≃ₐ[B] S :=
  AlgEquiv.ofCommutes
    (e := (Algebra.TensorProduct.comm A B T).toRingEquiv.trans e.toRingEquiv)
    fun b ↦ by simp [Algebra.TensorProduct.algebraMap_apply, he]

/-- {name}`AlgEquiv.ofCommRight` swaps tensor factors and applies {lean}`e`. -/
@[simp]
theorem ofCommRight_apply (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (z : B ⊗[A] T) :
    e.ofCommRight he z = e (Algebra.TensorProduct.comm A B T z) := (rfl)

/-- The inverse of {name}`AlgEquiv.ofCommRight` applies {lean}`e.symm` and swaps tensor factors. -/
@[simp]
theorem ofCommRight_symm_apply (e : T ⊗[A] B ≃ₐ[T] S)
    (he : ∀ b : B, e (1 ⊗ₜ[A] b) = algebraMap B S b) (s : S) :
    (e.ofCommRight he).symm s = (Algebra.TensorProduct.comm A B T).symm (e.symm s) := (rfl)

/-- In a tower $`A \to B \to C`, when {lean}`e₁₃ : T ⊗[A] C ≃ₐ[T] S₂` factors through
{lean}`e₁₂ : T ⊗[A] B ≃ₐ[T] S₁` and {lean}`e₂₃ : S₁ ⊗[B] C ≃ₐ[S₁] S₂`, their swapped equivalences
form a commutative triangle with {name}`Algebra.TensorProduct.cancelBaseChange`. -/
theorem ofCommRight_comp_lTensor {C S₁ S₂ : Type*} [CommSemiring C] [CommSemiring S₁]
    [Semiring S₂] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra B S₁] [Algebra T S₁] [Algebra C S₂] [Algebra S₁ S₂] [Algebra T S₂]
    (e₁₂ : T ⊗[A] B ≃ₐ[T] S₁) (he₁₂ : ∀ b : B, e₁₂ (1 ⊗ₜ[A] b) = algebraMap B S₁ b)
    (e₂₃ : S₁ ⊗[B] C ≃ₐ[S₁] S₂) (he₂₃ : ∀ c : C, e₂₃ (1 ⊗ₜ[B] c) = algebraMap C S₂ c)
    (e₁₃ : T ⊗[A] C ≃ₐ[T] S₂) (he₁₃ : ∀ c : C, e₁₃ (1 ⊗ₜ[A] c) = algebraMap C S₂ c)
    (htower : ∀ (t : T) (c : C), e₁₃ (t ⊗ₜ[A] c) = e₂₃ (e₁₂ (t ⊗ₜ[A] 1) ⊗ₜ[B] c)) :
    (e₂₃.ofCommRight he₂₃ : C ⊗[B] S₁ →ₐ[C] S₂).comp
        (Algebra.TensorProduct.lTensor (S := C) C
          (e₁₂.ofCommRight he₁₂ : B ⊗[A] T →ₐ[B] S₁)) =
      (e₁₃.ofCommRight he₁₃ : C ⊗[A] T →ₐ[C] S₂).comp
        (Algebra.TensorProduct.cancelBaseChange A B C C T).toAlgHom := by
  refine AlgHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul c u =>
    induction u using TensorProduct.inductionOn with
    | tmul b t =>
      have hb : e₁₂ (t ⊗ₜ[A] b) = b • e₁₂ (t ⊗ₜ[A] 1) := by
        calc
          e₁₂ (t ⊗ₜ[A] b) = e₁₂ ((1 ⊗ₜ[A] b) * (t ⊗ₜ[A] 1)) := by simp
          _ = algebraMap B S₁ b * e₁₂ (t ⊗ₜ[A] 1) := by rw [map_mul, he₁₂]
          _ = b • e₁₂ (t ⊗ₜ[A] 1) := (Algebra.smul_def b _).symm
      simp [hb, htower]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

end AlgEquiv

namespace AlgHom

/-- Extending scalars preserves centrality of the image of an algebra map. -/
theorem tensorProductMap_mul_comm
    {R T B C : Type*} [CommSemiring R] [CommSemiring T] [Semiring B] [Semiring C]
    [Algebra R T] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (hφ : ∀ b c, φ b * c = c * φ b)
    (x : TensorProduct R T B) (y : TensorProduct R T C) :
    Algebra.TensorProduct.map (AlgHom.id R T) φ x * y =
      y * Algebra.TensorProduct.map (AlgHom.id R T) φ x := by
  induction x using TensorProduct.inductionOn with
  | tmul t b =>
    induction y using TensorProduct.inductionOn with
    | tmul t' c =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, hφ, mul_comm t t']
    | add y z hy hz => simp only [mul_add, add_mul, hy, hz]
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]

/-- Generators of an algebra relative to an algebra map remain generators after scalar
extension, over the scalar extension of its coefficient algebra. The central-image hypothesis
supplies the coefficient-algebra structures even when the target semiring is noncommutative. -/
theorem adjoin_one_tmul_image_eq_top_of_map
    {R T B C : Type*} [CommSemiring R] [CommSemiring T] [CommSemiring B] [Semiring C]
    [Algebra R T] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (hφ : ∀ b c, φ b * c = c * φ b) (s : Set C)
    (hs : letI := φ.toRingHom.toAlgebra' hφ; Algebra.adjoin B s = ⊤) :
    let ψ := Algebra.TensorProduct.map (AlgHom.id R T) φ
    letI := ψ.toRingHom.toAlgebra' (φ.tensorProductMap_mul_comm hφ)
    Algebra.adjoin (TensorProduct R T B)
      ((fun c ↦ TensorProduct.tmul R (1 : T) c) '' s) = ⊤ := by
  let ψ := Algebra.TensorProduct.map (AlgHom.id R T) φ
  let := ψ.toRingHom.toAlgebra' (φ.tensorProductMap_mul_comm hφ)
  let D := Algebra.adjoin (TensorProduct R T B)
    ((fun c ↦ TensorProduct.tmul R (1 : T) c) '' s)
  have hright (c : C) : TensorProduct.tmul R (1 : T) c ∈ D := by
    let := φ.toRingHom.toAlgebra' hφ
    have hc : c ∈ Algebra.adjoin B s := by rw [hs]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap b =>
      exact D.algebraMap_mem (TensorProduct.tmul R (1 : T) b)
    | add x y _ _ ihx ihy =>
      simpa only [TensorProduct.tmul_add] using D.add_mem ihx ihy
    | mul x y _ _ ihx ihy =>
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using D.mul_mem ihx ihy
  apply top_unique
  intro z _
  change z ∈ D -- Expose membership in the named adjoin before tensor induction.
  induction z using TensorProduct.inductionOn with
  | tmul t c =>
    have ht : TensorProduct.tmul R t (1 : C) ∈ D := by
      have heq :
          algebraMap (TensorProduct R T B) (TensorProduct R T C)
            (TensorProduct.tmul R t (1 : B)) =
          TensorProduct.tmul R t (1 : C) := by
        -- Expose the algebra map induced by the relative tensor homomorphism.
        change ψ (TensorProduct.tmul R t (1 : B)) = _
        simp only [ψ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
      rw [← heq]
      exact D.algebraMap_mem _
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using
      D.mul_mem ht (hright c)
  | add x y ihx ihy => exact D.add_mem (ihx trivial) (ihy trivial)

end AlgHom
