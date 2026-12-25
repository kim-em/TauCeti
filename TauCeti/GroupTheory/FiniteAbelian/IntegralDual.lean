/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Data.DFinsupp.FiniteInfinite
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Group.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral basis of the dual of a finitely generated abelian group

Let $`H` be a finitely generated abelian group and $`K` a division ring of characteristic zero, such
as $`\mathbb{R}`. The homomorphisms from $`H` to $`K` form a finite-dimensional $`K`-vector space,
and the integer-valued ones form a lattice in it: they are the $`\mathbb{Z}`-span of a $`K`-basis
({forward}`AddCommGroup.exists_basis_addMonoidHom`). The coordinates of a homomorphism $`f` from
$`H` to $`K` in this basis are its values $`f c_1, \ldots, f c_n` at suitable elements
$`c_1, \ldots, c_n` of $`H`.

Torsion elements of $`H` contribute nothing: a homomorphism into a torsion-free group is determined
by its values on the free part of a splitting $`H \simeq \mathbb{Z}^n \times T` with $`T` finite
({forward}`AddMonoidHom.apply_symm_zero_eq_zero`, {forward}`AddMonoidHom.apply_eq_apply_symm_fst`,
{forward}`AddMonoidHom.apply_eq_sum_zsmul_of_addEquiv`). The basis vectors are the coordinate
functionals of the free part of $`H`, read through the structure theorem
{name}`AddCommGroup.equiv_free_prod_directSum_zmod`.

A typical instance is the first singular homology group $`H = H_1(M; \mathbb{Z})` of a compact
manifold. With $`K = \mathbb{R}`, the vector space of homomorphisms from $`H` to $`\mathbb{R}` is
the first de Rham cohomology of $`M`, and the integer-valued homomorphisms are the classes with
integral periods.
-/

public section

open Module Submodule

namespace AddMonoidHom

/-- If {lean}`e : H ≃+ F × T` splits {lean}`H` into a factor {lean}`F` and a finite group {lean}`T`,
then a homomorphism {lean}`f` from {lean}`H` into an abelian group without torsion kills the
{lean}`T`-factor. -/
theorem apply_symm_zero_eq_zero {H F T G : Type*} [AddCommGroup H] [AddCommGroup F]
    [AddCommGroup T] [Finite T] [AddCommGroup G] [HasUniqueDiv G] (e : H ≃+ F × T) (f : H →+ G)
    (t : T) : f (e.symm (0, t)) = 0 :=
  (f.isOfFinAddOrder ((e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)).isOfFinAddOrder
    (isOfFinAddOrder_of_finite t))).eq_zero'

/-- *A homomorphism into a torsion-free group only sees the free part.* If {lean}`e : H ≃+ F × T`
splits {lean}`H` into a factor {lean}`F` and a finite group {lean}`T`, then a homomorphism {lean}`f`
from {lean}`H` into an abelian group without torsion kills the {lean}`T`-component: {lean}`f x` only
depends on the {lean}`F`-component of {lean}`e x`. -/
theorem apply_eq_apply_symm_fst {H F T G : Type*} [AddCommGroup H] [AddCommGroup F]
    [AddCommGroup T] [Finite T] [AddCommGroup G] [HasUniqueDiv G] (e : H ≃+ F × T) (f : H →+ G)
    (x : H) : f x = f (e.symm ((e x).1, 0)) :=
  f.apply_eq_apply_symm_fst_of_forall e (f.apply_symm_zero_eq_zero e) x

/-- If {lean}`e : H ≃+ (Fin n →₀ ℤ) × T` splits {lean}`H` into a free part and a finite group
{lean}`T`, as in the structure theorem {name}`AddCommGroup.equiv_free_prod_directSum_zmod`, then a
homomorphism {lean}`f` from {lean}`H` into an abelian group without torsion is determined by its
values on the elements {lean}`fun i => e.symm (Finsupp.single i 1, 0)` of the free part. -/
theorem apply_eq_sum_zsmul_of_addEquiv {H T G : Type*} [AddCommGroup H] [AddCommGroup T] [Finite T]
    [AddCommGroup G] [HasUniqueDiv G] {n : ℕ} (e : H ≃+ (Fin n →₀ ℤ) × T) (f : H →+ G) (x : H) :
    f x = ∑ i, (e x).1 i • f (e.symm (Finsupp.single i 1, 0)) := by
  have hfree : e.symm ((e x).1, 0) = ∑ i, (e x).1 i • e.symm (Finsupp.single i 1, 0) := by
    apply e.injective
    simp only [AddEquiv.apply_symm_apply, map_sum, map_zsmul]
    ext1
    · simp only [Prod.fst_sum, Prod.smul_fst, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact ((e x).1.univ_sum_single).symm
    · simp [Prod.snd_sum]
  rw [f.apply_eq_apply_symm_fst e x, hfree, map_sum]
  simp

end AddMonoidHom

namespace AddCommGroup

variable (K H : Type*) [DivisionRing K] [CharZero K] [AddCommGroup H] [AddGroup.FG H]

/-- *The dual of a finitely generated abelian group in characteristic zero has an integral basis.*
For a finitely generated abelian group {lean}`H`, the {lean}`K`-vector space {lean}`H →+ K` has a
basis $`b` whose coordinates are evaluations at elements $`c(i)` of {lean}`H`, and whose
$`\mathbb{Z}`-span is exactly the set of integer-valued homomorphisms. -/
theorem exists_basis_addMonoidHom :
    ∃ (n : ℕ) (c : Fin n → H) (b : Basis (Fin n) K (H →+ K)),
      (∀ f i, b.repr f i = f (c i)) ∧
        ∀ f, f ∈ span ℤ (Set.range b) ↔ ∀ x, ∃ k : ℤ, f x = k := by
  classical
  obtain ⟨n, ι, _, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  have : ∀ i, NeZero (p i ^ k i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i ↦ ZMod (p i ^ k i)) :=
    inferInstanceAs (Finite (Π₀ i, ZMod (p i ^ k i)))
  -- The free coordinates `q i` of `H` and the elements `c i` of the free part they are dual to.
  let q : Fin n → H →+ ℤ := fun i ↦
    (FunLike.evalAddMonoidHom _ i).comp ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom)
  let c : Fin n → H := fun i ↦ e.symm (Finsupp.single i 1, 0)
  have hqc (i j : Fin n) : q i (c j) = if j = i then 1 else 0 := by
    simp [q, c, Finsupp.single_apply, eq_comm]
  -- Every homomorphism into `K` is determined by its values on the `c i`.
  have hexp (f : H →+ K) (x : H) : f x = ∑ i, (q i x : K) * f (c i) := by
    simp [f.apply_eq_sum_zsmul_of_addEquiv e x, q, c, zsmul_eq_mul]
  -- Evaluation at the `c i` is a linear equivalence `(H →+ K) ≃ (Fin n → K)`.
  let L : (H →+ K) →ₗ[K] Fin n → K :=
    { toFun f i := f (c i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hL : Function.Bijective L := by
    refine ⟨fun f g hfg ↦ AddMonoidHom.ext fun x ↦ ?_, fun t ↦ ?_⟩
    · rw [hexp f, hexp g]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrFun hfg i)
    · refine ⟨∑ i, t i • (Int.castAddHom K).comp (q i), funext fun j ↦ ?_⟩
      simp [L, hqc]
  let b : Basis (Fin n) K (H →+ K) := .ofEquivFun (.ofBijective L hL)
  have hrepr (f : H →+ K) (i : Fin n) : b.repr f i = f (c i) := Basis.ofEquivFun_repr_apply _ _ _
  refine ⟨n, c, b, hrepr, fun f ↦ ?_⟩
  rw [b.mem_span_iff_repr_mem ℤ]
  simp only [hrepr, algebraMap_int_eq, eq_intCast, Set.mem_range, eq_comm (b := f _)]
  refine ⟨fun h x ↦ ?_, fun h i ↦ h (c i)⟩
  choose m hm using h
  exact ⟨∑ i, q i x * m i, by simp [hexp f x, hm]⟩

end AddCommGroup
