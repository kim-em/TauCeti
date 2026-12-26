/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of a monoid algebra

For a commutative semiring $`R`, an $`R`-algebra $`S` and a monoid $`G`, the base change
$`R[G] \otimes_{R} S` of the monoid algebra is the monoid algebra $`S[G]`: $`x \otimes s` is sent to
$`s \cdot x'`, where $`x'` is $`x` with its coefficients pushed forward to $`S`. Mathlib's
{name (scope := "Mathlib.RingTheory.TensorProduct.MonoidAlgebra")}`MonoidAlgebra.scalarTensorEquiv`
is this isomorphism, with the two tensor factors in the other order, for a _commutative_ monoid and
coefficient semiring; the version here requires neither $`G` nor $`S` to be commutative, so it
applies to the group algebra of a nonabelian finite group.

The application is semisimplicity. When $`k` is a field in which the order of a finite group $`G` is
nonzero, Maschke's theorem makes $`k[G]` semisimple, hence so is the base change
$`R[G] \otimes_{R} k` of the group algebra over any commutative ring $`R` mapping to $`k`. The
rationalisation $`\mathbb{Z}_p[G] \otimes_{\mathbb{Z}_p} \mathbb{Q}_p` of an integral group ring is
the case this is used for.

## Main definitions

* {forward}`MonoidAlgebra.tensorAlgEquiv`: the $`R`-algebra isomorphism
  $`R[G] \otimes_{R} S \simeq_{R} S[G]`.
* {forward}`MonoidAlgebra.tensorCommAlgEquiv`: the $`R`-algebra isomorphism
  $`S \otimes_{R} R[G] \simeq_{R} S[G]`, with the tensor factors in the other order.
* {forward}`MonoidAlgebra.tensorCommAlgEquivL`: the $`S`-algebra upgrade of
  {forward (full := MonoidAlgebra.tensorCommAlgEquiv)}`tensorCommAlgEquiv` for a commutative
  semiring $`S`, the isomorphism $`S \otimes_{R} R[G] \simeq_{S} S[G]`.

## Main results

* {forward}`TauCeti.MonoidAlgebra.isTensorProduct_mul_mapAlgHom`: the same identification stated
  with Mathlib's {name}`IsTensorProduct`: $`S[G]` is the tensor product of $`S` and $`R[G]` through
  $`s \otimes x \mapsto \operatorname{single}(1, s) \cdot x'`.
* {forward}`MonoidAlgebra.isSemisimpleRing_tensor`: $`R[G] \otimes_{R} k` is a semisimple ring when
  $`k` is a field in which the order of the finite group $`G` is nonzero.
-/

public section

namespace MonoidAlgebra

open TensorProduct

section Equiv

variable (R : Type*) [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
  (G : Type*) [Monoid G]

private theorem commute_mapAlgHom_single (x : MonoidAlgebra R G) (s : S) :
    Commute (mapAlgHom G (Algebra.ofId R S) x) (single 1 s) := by
  rw [Commute, SemiconjBy]
  ext m
  simp [coeff_mul_single_one, coeff_single_one_mul, Algebra.commutes]

/-- The forward direction of {forward}`tensorAlgEquiv`, as an {lean}`R`-algebra homomorphism out of
the tensor product: $`x \otimes s \mapsto x' \cdot s`, where $`x'` has the coefficients of $`x`
pushed forward to {lean}`S`. -/
private noncomputable def toMonoidAlgebra :
    MonoidAlgebra R G ⊗[R] S →ₐ[R] MonoidAlgebra S G :=
  Algebra.TensorProduct.lift (mapAlgHom G (Algebra.ofId R S))
    singleOneAlgHom (commute_mapAlgHom_single R S G)

/-- The inverse direction of {forward}`tensorAlgEquiv`, as an {lean}`R`-algebra homomorphism:
$`\operatorname{single}(m, s) \mapsto \operatorname{single}(m, 1) \otimes s`. -/
private noncomputable def ofMonoidAlgebra :
    MonoidAlgebra S G →ₐ[R] MonoidAlgebra R G ⊗[R] S :=
  liftNCAlgHom Algebra.TensorProduct.includeRight
    ((Algebra.TensorProduct.includeLeft (S := R)).toMonoidHom.comp (of R G))
    fun s m ↦ (Commute.one_left (of R G m)).tmul (Commute.one_right s)

private theorem toMonoidAlgebra_tmul (x : MonoidAlgebra R G) (s : S) :
    toMonoidAlgebra R S G (x ⊗ₜ s) = mapAlgHom G (Algebra.ofId R S) x * single 1 s :=
  Algebra.TensorProduct.lift_tmul ..

private theorem ofMonoidAlgebra_single (m : G) (s : S) :
    ofMonoidAlgebra R S G (single m s) = single m 1 ⊗ₜ s := by
  simp [ofMonoidAlgebra, Algebra.TensorProduct.tmul_mul_tmul]

/-- *Base change of a monoid algebra.* For an {lean}`R`-algebra {lean}`S`, the base change
$`R[G] \otimes_{R} S` of the monoid algebra of an arbitrary monoid {lean}`G` is the monoid algebra
$`S[G]`, by $`x \otimes s \mapsto s \cdot x'` where $`x'` has the coefficients of $`x` pushed
forward to {lean}`S`. -/
noncomputable def tensorAlgEquiv : MonoidAlgebra R G ⊗[R] S ≃ₐ[R] MonoidAlgebra S G :=
  AlgEquiv.ofAlgHom (toMonoidAlgebra R S G) (ofMonoidAlgebra R S G)
    (by ext <;> simp [ofMonoidAlgebra_single, toMonoidAlgebra_tmul])
    (by ext <;> simp [ofMonoidAlgebra_single, toMonoidAlgebra_tmul, ← one_def])

@[simp]
theorem tensorAlgEquiv_tmul (x : MonoidAlgebra R G) (s : S) :
    tensorAlgEquiv R S G (x ⊗ₜ s) = s • mapAlgHom G (Algebra.ofId R S) x := by
  ext m
  simp [tensorAlgEquiv, toMonoidAlgebra_tmul, coeff_mul_single_one, Algebra.commutes]

@[simp]
theorem tensorAlgEquiv_symm_single (m : G) (s : S) :
    (tensorAlgEquiv R S G).symm (single m s) = single m 1 ⊗ₜ s :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- *Base change of a monoid algebra, with the tensor factors commuted.* For an {lean}`R`-algebra
{lean}`S`, the base change $`S \otimes_{R} R[G]` of the monoid algebra of an arbitrary monoid
{lean}`G` is the monoid algebra $`S[G]`: swap the tensor factors and apply {name}`tensorAlgEquiv`.
-/
noncomputable def tensorCommAlgEquiv : S ⊗[R] MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra S G :=
  (Algebra.TensorProduct.comm R (MonoidAlgebra R G) S).symm.trans (tensorAlgEquiv R S G)

@[simp]
theorem tensorCommAlgEquiv_tmul (s : S) (x : MonoidAlgebra R G) :
    tensorCommAlgEquiv R S G (s ⊗ₜ x) = s • mapAlgHom G (Algebra.ofId R S) x := by
  rw [tensorCommAlgEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_symm_tmul,
    tensorAlgEquiv_tmul]

/-- The inverse of {name}`tensorCommAlgEquiv` sends a monomial {lean}`single m s` to the pure tensor
{lean}`s ⊗ₜ[R] (single m 1 : MonoidAlgebra R G)`. -/
@[simp]
theorem tensorCommAlgEquiv_symm_single (m : G) (s : S) :
    (tensorCommAlgEquiv R S G).symm (single m s) = s ⊗ₜ single m 1 :=
  (AlgEquiv.symm_apply_eq _).mpr (by simp)

/-- {name}`tensorCommAlgEquiv` sends a pure tensor {lean}`(1 : S) ⊗ₜ[R] x` to the coefficient
extension of {lean}`x` along $`R \to S`. -/
theorem tensorCommAlgEquiv_one_tmul (x : MonoidAlgebra R G) :
    tensorCommAlgEquiv R S G (1 ⊗ₜ x) = MonoidAlgebra.map (algebraMap R S) x := by
  rw [tensorCommAlgEquiv_tmul, one_smul]
  ext m
  simp [MonoidAlgebra.coeff_map, MonoidAlgebra.coeff_mapAlgHom]

end Equiv

section EquivL

variable (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
  (G : Type*) [Monoid G]

/-- *Base change of a monoid algebra, as an equivalence over the new scalars.* For a commutative
semiring {lean}`S` that is an {lean}`R`-algebra, the {lean}`R`-algebra equivalence
{name}`tensorCommAlgEquiv` upgrades to an {lean}`S`-algebra equivalence
{lean}`S ⊗[R] R[G] ≃ₐ[S] S[G]`: the same ring equivalence, promoted along the fact that it fixes the
scalars from {lean}`S`. -/
noncomputable def tensorCommAlgEquivL :
    S ⊗[R] MonoidAlgebra R G ≃ₐ[S] MonoidAlgebra S G :=
  AlgEquiv.ofCommutes (MonoidAlgebra.tensorCommAlgEquiv R S G).toRingEquiv (by
    intro s
    simp [Algebra.TensorProduct.algebraMap_def, MonoidAlgebra.tensorCommAlgEquiv_tmul,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single])

/-- {name}`tensorCommAlgEquivL` agrees with {name}`tensorCommAlgEquiv` as a function: the
{lean}`S`-algebra equivalence is the same underlying equivalence, promoted along the fact
that it fixes the scalars from {lean}`S`. -/
theorem tensorCommAlgEquivL_apply (x : S ⊗[R] MonoidAlgebra R G) :
    tensorCommAlgEquivL R S G x = tensorCommAlgEquiv R S G x := by
  rw [tensorCommAlgEquivL]
  exact AlgEquiv.ofCommutes_apply _ _ x

/-- The inverse of {name}`tensorCommAlgEquivL` agrees with the inverse of
{name}`tensorCommAlgEquiv` as a function. -/
theorem tensorCommAlgEquivL_symm_apply (x : MonoidAlgebra S G) :
    (tensorCommAlgEquivL R S G).symm x = (tensorCommAlgEquiv R S G).symm x := by
  rw [AlgEquiv.symm_apply_eq, tensorCommAlgEquivL_apply, AlgEquiv.apply_symm_apply]

@[simp]
theorem tensorCommAlgEquivL_tmul (s : S) (x : MonoidAlgebra R G) :
    tensorCommAlgEquivL R S G (s ⊗ₜ x) = s • mapAlgHom G (Algebra.ofId R S) x := by
  rw [tensorCommAlgEquivL_apply]
  exact tensorCommAlgEquiv_tmul R S G s x

/-- The inverse of {name}`tensorCommAlgEquivL` sends a monomial {lean}`single m s` to the pure
tensor {lean}`s ⊗ₜ[R] (single m 1 : MonoidAlgebra R G)`. -/
@[simp]
theorem tensorCommAlgEquivL_symm_single (m : G) (s : S) :
    (tensorCommAlgEquivL R S G).symm (single m s) = s ⊗ₜ single m 1 := by
  rw [tensorCommAlgEquivL_symm_apply]
  exact tensorCommAlgEquiv_symm_single R S G m s

/-- {name}`tensorCommAlgEquivL` sends a pure tensor {lean}`(1 : S) ⊗ₜ[R] x` to the coefficient
extension of {lean}`x` along $`R \to S`. -/
theorem tensorCommAlgEquivL_one_tmul (x : MonoidAlgebra R G) :
    tensorCommAlgEquivL R S G (1 ⊗ₜ x) = MonoidAlgebra.map (algebraMap R S) x := by
  rw [tensorCommAlgEquivL_apply]
  exact tensorCommAlgEquiv_one_tmul R S G x

end EquivL

/-- *Maschke's theorem after base change.* If {lean}`k` is a field in which the order of the finite
group {lean}`G` is nonzero, then the base change $`R[G] \otimes_{R} k` of the group algebra over any
commutative ring {lean}`R` mapping to {lean}`k` is a semisimple ring, being isomorphic to $`k[G]`.
-/
instance isSemisimpleRing_tensor (R : Type*) [CommRing R] (k : Type*) [Field k] [Algebra R k]
    (G : Type*) [Group G] [NeZero (Nat.card G : k)] :
    IsSemisimpleRing (MonoidAlgebra R G ⊗[R] k) :=
  (tensorAlgEquiv R k G).symm.toRingEquiv.isSemisimpleRing

end MonoidAlgebra

namespace TauCeti.MonoidAlgebra

/-- For an {lean}`R`-algebra {lean}`S` and a monoid {lean}`G`, $`S[G]` is the tensor product of
{lean}`S` and $`R[G]` over {lean}`R` through the products $`\operatorname{single}(1, s) \cdot x`,
with $`x` read in $`S[G]`. -/
theorem isTensorProduct_mul_mapAlgHom (R S G : Type*) [CommSemiring R] [Semiring S]
    [Algebra R S] [Monoid G] :
    IsTensorProduct ((LinearMap.mul R (_root_.MonoidAlgebra S G)).compl₁₂
      (_root_.MonoidAlgebra.singleOneAlgHom : S →ₐ[R] _root_.MonoidAlgebra S G).toLinearMap
      (_root_.MonoidAlgebra.mapAlgHom G (Algebra.ofId R S)).toLinearMap) :=
  .of_equiv (_root_.MonoidAlgebra.tensorCommAlgEquiv R S G).toLinearEquiv fun s x ↦ by
    ext m
    simp [_root_.MonoidAlgebra.coeff_single_one_mul]

end TauCeti.MonoidAlgebra
