/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.CentralSimple
public import TauCeti.Algebra.Quaternion.SquareSplit
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.CentralSimple.TensorProduct
import TauCeti.Algebra.Quaternion.Basis
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of quaternion algebras with a common slot

Two quaternion algebras $`\mathbb{H}[R,a,b]` and $`\mathbb{H}[R,a,c]` sharing their first parameter
have a tensor product that is again a quaternion algebra up to a matrix factor:

```
ℍ[K,a,b] ⊗[K] ℍ[K,a,c] ≃ₐ[K] ℍ[K,a,bc] ⊗[K] M₂(K)
```

This is the _common slot lemma_ (Lam III.2.11, Gille–Szamuely Lemma 1.5.2). In the Brauer group
it says that the quaternion symbol is multiplicative in each argument, which is what
{module -checked}`TauCeti.Algebra.Quaternion.BrauerClass` proves from it.

The construction is the classical one. Writing $`i_1, j_1` and $`i_2, j_2` for the generators of the
two factors, the elements $`i_1 \otimes 1` and $`j_1 \otimes j_2` satisfy the relations of
$`\mathbb{H}[R,a,bc]` ({forward}`TauCeti.QuaternionAlgebra.linkedBasis`), the elements
$`i_1 \otimes i_2` and $`1 \otimes j_2` satisfy those of $`\mathbb{H}[R,a^2,c]`
({forward}`TauCeti.QuaternionAlgebra.squareBasis`), and the two pairs commute. The universal
property {name}`QuaternionAlgebra.Basis.liftHom`, its compatibility with commuting generators
({name}`QuaternionAlgebra.Basis.commute_liftHom` in {module}`TauCeti.Algebra.Quaternion.Basis`) and
{name}`Algebra.TensorProduct.lift` then produce an algebra map
$`\mathbb{H}[R,a,bc] \otimes_{R} \mathbb{H}[R,a^2,c] \to \mathbb{H}[R,a,b] \otimes_{R} \mathbb{H}[R,a,c]`,
defined over any commutative ring. Over a field with $`2` invertible and unit parameters both sides
are $`16`-dimensional and the source is a simple ring, so the map is bijective; the factor
$`\mathbb{H}[K,a^2,c]` is split because its first parameter is a square.

## Main results

* {forward}`TauCeti.QuaternionAlgebra.linkedTensorHom`: the algebra map from
  $`\mathbb{H}[R,a,bc] \otimes_{R} \mathbb{H}[R,a^2,c]` to
  $`\mathbb{H}[R,a,b] \otimes_{R} \mathbb{H}[R,a,c]` over a commutative ring.
* {forward}`TauCeti.QuaternionAlgebra.linkedTensorAlgEquiv`: over a field with $`2` invertible and
  unit parameters, that map is an isomorphism.
* {forward}`TauCeti.QuaternionAlgebra.tensorAlgEquivTensorMatrix`: *the common slot lemma*
  $`\mathbb{H}[K,a,b] \otimes_{K} \mathbb{H}[K,a,c] \simeq \mathbb{H}[K,a,bc] \otimes_{K} M_2(K)` as
  $`K`-algebras.

## References

* T. Y. Lam, _Introduction to Quadratic Forms over Fields_ (2005), Chapter III, Theorem 2.11.
* P. Gille and T. Szamuely, _Central Simple Algebras and Galois Cohomology_ (2006), Lemma 1.5.2.
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti

namespace QuaternionAlgebra

open _root_.QuaternionAlgebra (Basis)

section CommRing

variable {R : Type*} [CommRing R] (a b c : R)

/-- In $`\mathbb{H}[R,a,b] \otimes_{R} \mathbb{H}[R,a,c]` the elements $`i \otimes 1`,
$`j \otimes j` and $`k \otimes j` satisfy the relations of $`\mathbb{H}[R,a,bc]`: they form a
quaternion basis of type $`(a, bc)`. -/
def linkedBasis : Basis (ℍ[R,a,b] ⊗[R] ℍ[R,a,c]) a 0 (b * c) where
  i := (Basis.self R).i ⊗ₜ 1
  j := (Basis.self R).j ⊗ₜ (Basis.self R).j
  k := (Basis.self R).k ⊗ₜ (Basis.self R).j
  i_mul_i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.i_mul_i, zero_smul, add_zero, mul_one,
      TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]
  j_mul_j := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.j_mul_j, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul, Algebra.TensorProduct.one_def, mul_comm c b]
  i_mul_j := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.i_mul_j, one_mul]
  j_mul_i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.j_mul_i, zero_smul, zero_sub, mul_one,
      TensorProduct.neg_tmul]

/-- In $`\mathbb{H}[R,a,b] \otimes_{R} \mathbb{H}[R,a,c]` the elements $`i \otimes i`,
$`1 \otimes j` and $`i \otimes k` satisfy the relations of $`\mathbb{H}[R,a^2,c]`: they form a
quaternion basis of type $`(a^2, c)`. -/
def squareBasis : Basis (ℍ[R,a,b] ⊗[R] ℍ[R,a,c]) (a ^ 2) 0 c where
  i := (Basis.self R).i ⊗ₜ (Basis.self R).i
  j := 1 ⊗ₜ (Basis.self R).j
  k := (Basis.self R).i ⊗ₜ (Basis.self R).k
  i_mul_i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.i_mul_i, zero_smul, add_zero,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, Algebra.TensorProduct.one_def,
      sq]
  j_mul_j := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.j_mul_j, one_mul,
      TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]
  i_mul_j := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.i_mul_j, mul_one]
  j_mul_i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Basis.j_mul_i, zero_smul, zero_sub, one_mul,
      TensorProduct.tmul_neg]

@[simp] theorem linkedBasis_i : (linkedBasis a b c).i = (Basis.self R).i ⊗ₜ 1 := (rfl)

@[simp] theorem linkedBasis_j :
    (linkedBasis a b c).j = (Basis.self R).j ⊗ₜ (Basis.self R).j := (rfl)

@[simp] theorem linkedBasis_k :
    (linkedBasis a b c).k = (Basis.self R).k ⊗ₜ (Basis.self R).j := (rfl)

@[simp] theorem squareBasis_i :
    (squareBasis a b c).i = (Basis.self R).i ⊗ₜ (Basis.self R).i := (rfl)

@[simp] theorem squareBasis_j : (squareBasis a b c).j = 1 ⊗ₜ (Basis.self R).j := (rfl)

@[simp] theorem squareBasis_k :
    (squareBasis a b c).k = (Basis.self R).i ⊗ₜ (Basis.self R).k := (rfl)

/-- The two quaternion bases {name}`linkedBasis` and {name}`squareBasis` of
$`\mathbb{H}[R,a,b] \otimes_{R} \mathbb{H}[R,a,c]` induce commuting algebra maps. -/
private theorem commute_linkedBasis_liftHom_squareBasis_liftHom
    (x : ℍ[R,a,b * c]) (y : ℍ[R,a ^ 2,c]) :
    Commute ((linkedBasis a b c).liftHom x) ((squareBasis a b c).liftHom y) := by
  refine Basis.commute_liftHom _ _ ?_ ?_ ?_ ?_ x y
  · exact (Commute.refl _).tmul (Commute.one_left _)
  · exact (Commute.one_right _).tmul (Commute.one_left _)
  · simp only [Commute, SemiconjBy, linkedBasis_j, squareBasis_i,
      Algebra.TensorProduct.tmul_mul_tmul, Basis.j_mul_i, Basis.i_mul_j, zero_smul, zero_sub,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  · exact (Commute.one_right _).tmul (Commute.refl _)

/-- The algebra map
$`\mathbb{H}[R,a,bc] \otimes_{R} \mathbb{H}[R,a^2,c] \to \mathbb{H}[R,a,b] \otimes_{R} \mathbb{H}[R,a,c]`
of the common slot lemma, sending the generators $`i \otimes 1, j \otimes 1` of the first factor to
$`i \otimes 1, j \otimes j` and the generators $`1 \otimes i, 1 \otimes j` of the second factor to
$`i \otimes i, 1 \otimes j`. -/
def linkedTensorHom : ℍ[R,a,b * c] ⊗[R] ℍ[R,a ^ 2,c] →ₐ[R] ℍ[R,a,b] ⊗[R] ℍ[R,a,c] :=
  Algebra.TensorProduct.lift (linkedBasis a b c).liftHom (squareBasis a b c).liftHom
    (commute_linkedBasis_liftHom_squareBasis_liftHom a b c)

@[simp]
theorem linkedTensorHom_tmul (x : ℍ[R,a,b * c]) (y : ℍ[R,a ^ 2,c]) :
    linkedTensorHom a b c (x ⊗ₜ y) =
      (linkedBasis a b c).liftHom x * (squareBasis a b c).liftHom y := by
  rw [linkedTensorHom, Algebra.TensorProduct.lift_tmul]

end CommRing

section Field

variable {K : Type*} [Field K] [Invertible (2 : K)] (a b c : Kˣ)

/-- Over a field with $`2` invertible and unit parameters, the common-slot map
$`\mathbb{H}[K,a,bc] \otimes_{K} \mathbb{H}[K,a^2,c] \to \mathbb{H}[K,a,b] \otimes_{K} \mathbb{H}[K,a,c]`
is bijective. -/
theorem linkedTensorHom_bijective :
    Function.Bijective (linkedTensorHom (a : K) (b : K) (c : K)) := by
  -- The source is a simple ring, so the map is injective; both sides have dimension `16`.
  have : IsSimpleRing ℍ[K,(a : K),(b : K) * (c : K)] := instIsSimpleRing a (b * c)
  have : Algebra.IsCentral K ℍ[K,(a : K),(b : K) * (c : K)] := instIsCentral (a : K) (b * c)
  have : IsSimpleRing ℍ[K,(a : K) ^ 2,(c : K)] :=
    IsSimpleRing.of_ringEquiv (firstSquareEquivMatrix a c).symm.toRingEquiv inferInstance
  have hinj : Function.Injective (linkedTensorHom (a : K) (b : K) (c : K)) :=
    (linkedTensorHom (a : K) (b : K) (c : K)).toRingHom.injective
  refine ⟨hinj, ?_⟩
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (linkedTensorHom (a : K) (b : K) (c : K)).toLinearMap) (by
      simp only [Module.finrank_tensorProduct, _root_.QuaternionAlgebra.finrank_eq_four])).1 hinj
  exact h

/-- *The common slot lemma, first form.* Over a field with $`2` invertible and unit parameters,
$`\mathbb{H}[K,a,bc] \otimes_{K} \mathbb{H}[K,a^2,c] \simeq \mathbb{H}[K,a,b] \otimes_{K} \mathbb{H}[K,a,c]`
as $`K`-algebras. -/
noncomputable def linkedTensorAlgEquiv :
    ℍ[K,(a : K),(b : K) * (c : K)] ⊗[K] ℍ[K,(a : K) ^ 2,(c : K)] ≃ₐ[K]
      ℍ[K,(a : K),(b : K)] ⊗[K] ℍ[K,(a : K),(c : K)] :=
  AlgEquiv.ofBijective _ (linkedTensorHom_bijective a b c)

@[simp]
theorem linkedTensorAlgEquiv_apply
    (x : ℍ[K,(a : K),(b : K) * (c : K)] ⊗[K] ℍ[K,(a : K) ^ 2,(c : K)]) :
    linkedTensorAlgEquiv a b c x = linkedTensorHom (a : K) (b : K) (c : K) x := by
  rw [linkedTensorAlgEquiv, AlgEquiv.ofBijective_apply]

/-- *The common slot lemma* (Lam III.2.11, Gille–Szamuely 1.5.2): for units {lean}`a`, {lean}`b`,
{lean}`c` of a field with $`2` invertible,
$`\mathbb{H}[K,a,b] \otimes_{K} \mathbb{H}[K,a,c] \simeq \mathbb{H}[K,a,bc] \otimes_{K} M_2(K)` as
$`K`-algebras. In the Brauer group this is the multiplicativity of the quaternion symbol in its
second argument. -/
noncomputable def tensorAlgEquivTensorMatrix :
    ℍ[K,(a : K),(b : K)] ⊗[K] ℍ[K,(a : K),(c : K)] ≃ₐ[K]
      ℍ[K,(a : K),(b : K) * (c : K)] ⊗[K] Matrix (Fin 2) (Fin 2) K :=
  (linkedTensorAlgEquiv a b c).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (firstSquareEquivMatrix a c))

/-- The inverse of the common slot equivalence on a pure tensor: pull the matrix back to
$`\mathbb{H}[K,a^2,c]` through {name}`firstSquareEquivMatrix` and multiply the images of the two
factors. -/
@[simp]
theorem tensorAlgEquivTensorMatrix_symm_tmul (x : ℍ[K,(a : K),(b : K) * (c : K)])
    (M : Matrix (Fin 2) (Fin 2) K) :
    (tensorAlgEquivTensorMatrix a b c).symm (x ⊗ₜ M) =
      (linkedBasis (a : K) (b : K) (c : K)).liftHom x *
        (squareBasis (a : K) (b : K) (c : K)).liftHom ((firstSquareEquivMatrix a c).symm M) := by
  simp only [tensorAlgEquivTensorMatrix, AlgEquiv.symm_trans_apply,
    Algebra.TensorProduct.congr_symm_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.refl_symm,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, AlgEquiv.symm_symm, linkedTensorAlgEquiv_apply,
    linkedTensorHom_tmul]

end Field

end QuaternionAlgebra

end TauCeti
