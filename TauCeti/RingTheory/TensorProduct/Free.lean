/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Bases of scalar extensions

Let $`R \to S \to T` be a tower of commutative semirings, $`U` a commutative $`R`-algebra and
$`u \colon U \to T` an $`R`-algebra map. The $`S`-algebra map $`S \otimes_{R} U \to T`,
$`x \otimes y \mapsto x \cdot u(y)`, is bijective as soon as $`u` carries a basis of $`U` over $`R`
to a basis of $`T` over $`S`: it carries the basis $`1 \otimes b_i` of $`S \otimes_{R} U` over $`S`
(Mathlib's {name}`Algebra.TensorProduct.basis`) to that basis of $`T`.

The coordinates in these bases are natural in the algebra: for an $`R`-algebra map
$`\varphi \colon A \to A'`, the coordinates of $`(\varphi \otimes id) x` in the basis
$`1 \otimes b_i` of $`A' \otimes_{R} M` are $`\varphi` applied to those of $`x`.

When the $`R`-algebra map $`\operatorname{includeLeft} \colon B \to B \otimes_{R} K` is injective
for a division semiring $`K`, rescaling a $`B`-basis $`b` of a $`B`-module $`M` by any family of
nonzero scalars $`c(j) \in K` yields a $`B`-linearly independent family $`b(j) \otimes_{R} c(j)` in
$`M \otimes_{R} K`.

## Main results

* {forward}`Algebra.TensorProduct.lift_bijective_of_basis`: the lift $`S \otimes_{R} U \to T` of
  $`S \to T` and $`u` is bijective if $`u` carries a basis of $`U` over $`R` to a basis of $`T` over
  $`S`.
* {forward}`Algebra.TensorProduct.basis_repr_rTensor`: the coordinates of $`(\varphi \otimes id) x`
  are $`\varphi` applied to the coordinates of $`x`.
* {forward}`Algebra.TensorProduct.basis_toMatrix_basis`: the change-of-basis matrix between two
  base-changed bases is the image of the change-of-basis matrix.
* {forward}`Algebra.TensorProduct.linearIndependent_basis_tmul`: rescaling a $`B`-basis $`b` of $`M`
  by nonzero scalars $`c(j) \in K` preserves $`B`-linear independence in $`M \otimes_{R} K` when
  the $`R`-algebra map $`\operatorname{includeLeft} \colon B \to B \otimes_{R} K` is injective.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

/-- *A lift of tensor products carrying a basis to a basis is bijective.* If {lean}`u : U →ₐ[R] T`
carries a basis $`b_i` of {lean}`U` over {lean}`R` to a basis of {lean}`T` over {lean}`S`, then the
{lean}`S`-algebra map $`S \otimes_{R} U \to T`, $`x \otimes y \mapsto x \cdot u(y)`, is bijective.
-/
theorem lift_bijective_of_basis {R S U T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring U] [CommSemiring T] [Algebra R S] [Algebra R U] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (u : U →ₐ[R] T) {ι : Type*}
    (bU : Module.Basis ι R U) (bT : Module.Basis ι S T) (hb : ∀ i, bT i = u (bU i)) :
    Function.Bijective (lift (Algebra.ofId S T) u fun _ _ ↦ .all _ _) := by
  let b := basis S bU
  have hψ : (lift (Algebra.ofId S T) u fun _ _ ↦ .all _ _).toLinearMap =
      (b.equiv bT (Equiv.refl ι)).toLinearMap :=
    b.ext fun i ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp [b, hb]
  rw [← AlgHom.coe_toLinearMap, hψ]
  exact (b.equiv bT (Equiv.refl ι)).bijective

/-- The coordinates of $`(\varphi \otimes id) x` in the basis $`1 \otimes b_i` of
$`A' \otimes_{R} M` are {lean}`φ` applied to the coordinates of {lean}`x` in the basis
$`1 \otimes b_i` of $`A \otimes_{R} M`. -/
@[simp]
theorem basis_repr_rTensor {R A A' M ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring A'] [Algebra R A'] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M)
    (φ : A →ₐ[R] A') (x : A ⊗[R] M) (i : ι) :
    (basis A' b).repr (φ.toLinearMap.rTensor M x) i = φ ((basis A b).repr x i) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => simp_all

/-- The change-of-basis matrix between the base-changed bases $`1 \otimes b_i` and $`1 \otimes b'_j`
of $`A \otimes_{R} M` is the image in {lean}`A` of the change-of-basis matrix between {lean}`b` and
{lean}`b'`. -/
@[simp]
theorem basis_toMatrix_basis {R A M ι κ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (b' : Module.Basis κ R M) :
    (basis A b').toMatrix (basis A b) = (b'.toMatrix b).map (algebraMap R A) := by
  ext i j
  simp [Module.Basis.toMatrix_apply, basis_repr_tmul]

/-- If {lean}`b` is a {lean}`B`-basis of {lean}`M`, {lean}`includeLeft : B →ₐ[R] B ⊗[R] K` is
injective, and $`c j \ne 0` for all $`j`, then the elements $`b(j) \otimes_{R} c(j)` are
{lean}`B`-linearly independent in $`M \otimes_{R} K`. -/
theorem linearIndependent_basis_tmul {R B M K κ : Type*}
    [CommSemiring R] [CommRing B] [AddCommGroup M] [DivisionSemiring K]
    [Algebra R B] [Module B M] [Module R M] [IsScalarTower R B M] [Algebra R K]
    (hinj : Function.Injective (includeLeft : B →ₐ[R] B ⊗[R] K))
    (b : Module.Basis κ B M) (c : κ → K) (hc : ∀ j, c j ≠ 0) :
    LinearIndependent B (fun j : κ => b j ⊗ₜ[R] c j) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  apply hinj
  let f : M ⊗[R] K →ₗ[R] B ⊗[R] K :=
    _root_.TensorProduct.map ((b.coord i).restrictScalars R) LinearMap.id
  have hcoord := congrArg (fun e : M ⊗[R] K => ((1 : B) ⊗ₜ[R] (c i)⁻¹) * f e) hg
  have hsingle : ∀ j ∈ s, f (g j • (b j ⊗ₜ[R] c j)) =
      if j = i then g j ⊗ₜ[R] c j else 0 := by
    intro j _
    rw [TensorProduct.smul_tmul']
    refine (_root_.TensorProduct.map_tmul ((b.coord i).restrictScalars R)
      (LinearMap.id (R := R) (M := K)) (g j • b j) (c j)).trans ?_
    by_cases hji : j = i <;> simp [hji]
  rw [map_sum, Finset.sum_congr rfl hsingle] at hcoord
  simp only [Finset.sum_ite_eq', hi, ↓reduceIte, map_zero, mul_zero] at hcoord
  simpa [includeLeft_apply, tmul_mul_tmul, inv_mul_cancel₀ (hc i)] using hcoord

end Algebra.TensorProduct
