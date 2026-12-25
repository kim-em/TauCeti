/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Lattice
import TauCeti.Algebra.Group.Submonoid.Closure
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The simply connected root datum of type $`E_8`

This file builds the pinned integral root datum of type $`E_8` on the character and cocharacter
lattices {lean}`Fin 8 → ℤ`, out of the enumeration of the two hundred and forty roots in
{module}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Basic`. The character lattice
is written in the fundamental-weight basis and the cocharacter lattice in the simple-coroot basis,
so that the $`i`-th simple root is the $`i`-th row of the Bourbaki-numbered Cartan matrix
{lean}`CartanMatrix.E 8` and the $`i`-th simple coroot is the $`i`-th standard basis vector.

## Reflection stability

Reflection in a norm-two vector preserves the $`E_8` Gram form of the simple-coroot basis
({name}`TauCeti.reflect_vecMul_dotProduct_self`, which needs nothing beyond symmetry of the matrix),
so it maps norm-two vectors to norm-two vectors. The enumeration exhausts the norm-two vectors
({name}`TauCeti.DynkinType.exists_e8Coroot_eq`), and hence the root and coroot families are stable
under reflection. Mathlib's {name}`RootPairing.mk'` then constructs the permutations of
{lean}`Fin 240` required by a root datum, without a two hundred and forty by two hundred and forty
table.

## The lattices

Both families span their lattice here, so the datum carries a {name}`RootPairing.IsRootSystem`
instance: the roots by {forward}`TauCeti.DynkinType.span_root_e8SimplyConnectedRootDatum_eq_top` and
the coroots by {forward}`TauCeti.DynkinType.corootSpan_e8SimplyConnectedRootDatum_eq_top`. It is the
coroot half that the pinned Chevalley--Demazure construction consumes as its simply connected
condition, and the datum is stated through that same coroot-side condition as its siblings, which is
what the per-type dispatcher
{name (scope := "TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly")}`TauCeti.DynkinType.simplyConnectedRootDatum`
collects. The root half is particular to $`E_8`, one of the three types — with $`F_4` and $`G_2` —
whose Cartan determinant is $`1`: its root lattice is already the whole weight lattice and the
simply connected form is also the adjoint one. The $`F_4` and $`G_2` files carry an instance for
that same reason. In the files of the remaining types, whose Cartan determinant is greater than
$`1`, the roots span only the root lattice, sitting inside the weight lattice at the index recorded
by that determinant, and no such instance exists.

## Main definitions

* {forward}`TauCeti.DynkinType.e8SimplyConnectedRootDatum`: the pinned root datum of type $`E_8`.
* {forward}`TauCeti.DynkinType.e8SimplyConnectedBase`: the base formed by the first eight root
  indices.

## Main results

* {forward}`TauCeti.DynkinType.e8Root_dotProduct_e8Coroot_comm`: the pairing of the pinned tables is
  symmetric, type $`E_8` being simply laced.
* {forward}`TauCeti.DynkinType.hasCartanType_e8SimplyConnectedRootDatum`: the pinned base has Cartan
  type $`E_8`.
* {forward}`TauCeti.DynkinType.span_root_e8SimplyConnectedRootDatum_eq_top`: the roots span the
  character lattice, as the type $`E_8` Cartan matrix is unimodular.
* {forward}`TauCeti.DynkinType.corootSpan_e8SimplyConnectedRootDatum_eq_top`: the coroots span the
  cocharacter lattice, the simply connected condition.

## References

The coordinates and the node numbering follow Bourbaki, *Lie Groups and Lie Algebras, Chapters
4--6*, Plate VII, and Humphreys, _Introduction to Lie Algebras and Representation Theory_,
section 12.1. Its assembly follows
{module -checked}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Basic`.
-/

public section

namespace TauCeti

open _root_.Matrix

namespace DynkinType

/-! ## Reflection stability -/

/-- *The pairing of the pinned tables is symmetric.* This is the simply-laced feature of $`E_8`:
both sides are the value at the simple-coroot coordinates of the symmetric form carried by
{lean}`CartanMatrix.E 8`. -/
theorem e8Root_dotProduct_e8Coroot_comm (i j : Fin 240) :
    e8Root i ⬝ᵥ e8Coroot j = e8Root j ⬝ᵥ e8Coroot i := by
  rw [e8Root_apply, e8Root_apply, vecMul_dotProduct_comm (CartanMatrix.E_isSymm 8)]

private lemma exists_e8Coroot_reflection (i j : Fin 240) :
    ∃ k, e8Coroot k =
      e8Coroot j - (e8Root i ⬝ᵥ e8Coroot j) • e8Coroot i := by
  have hnorm (k : Fin 240) : (e8Coroot k ᵥ* CartanMatrix.E 8) ⬝ᵥ e8Coroot k = 2 := by
    rw [← e8Root_apply]
    exact e8Root_dotProduct_coroot k
  refine exists_e8Coroot_eq ?_
  rw [e8Root_apply, vecMul_dotProduct_comm (CartanMatrix.E_isSymm 8) (e8Coroot i) (e8Coroot j)]
  exact (reflect_vecMul_dotProduct_self (CartanMatrix.E_isSymm 8) (hnorm i) (e8Coroot j)).trans
    (hnorm j)

/-! ## The pinned datum -/

/-- The pinned simply connected root datum of type $`E_8`.

Both lattices are {lean}`Fin 8 → ℤ`: the character lattice in the fundamental-weight basis and the
cocharacter lattice in the simple-coroot basis. Root indices $`0` through $`7` are the Bourbaki
simple roots; see {name}`TauCeti.DynkinType.root_e8SimpleIndex`. -/
noncomputable def e8SimplyConnectedRootDatum : RootDatum (Fin 240) (Fin 8 → ℤ) (Fin 8 → ℤ) :=
  RootPairing.mk' (dotProductEquiv ℤ (Fin 8)).toLinearMap e8Root e8Coroot
    e8Root_dotProduct_coroot
    (by
      rintro i _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := exists_e8Coroot_reflection i j
      refine ⟨k, ?_⟩
      have hroot : e8Root k =
          e8Root j - (e8Root i ⬝ᵥ e8Coroot j) • e8Root i := by
        simpa only [sub_vecMul, smul_vecMul, ← e8Root_apply] using
          congrArg (fun x : Fin 8 → ℤ ↦ x ᵥ* CartanMatrix.E 8) hk
      rw [e8Root_dotProduct_e8Coroot_comm] at hroot
      simpa [Module.preReflection_apply, dotProductEquiv_apply_apply] using hroot)
    (by
      rintro i _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := exists_e8Coroot_reflection i j
      refine ⟨k, ?_⟩
      simpa [Module.preReflection_apply, dotProductEquiv_apply_apply] using hk)

/-- The root embedding of the pinned $`E_8` datum is the explicit table {name}`e8Root`. -/
@[simp] lemma e8SimplyConnectedRootDatum_root : e8SimplyConnectedRootDatum.root = e8Root := (rfl)

/-- The coroot embedding of the pinned $`E_8` datum is the explicit table {name}`e8Coroot`. -/
@[simp] lemma e8SimplyConnectedRootDatum_coroot :
    e8SimplyConnectedRootDatum.coroot = e8Coroot := (rfl)

/-- The perfect pairing of the pinned $`E_8` datum is the dot product of coordinate vectors, the
fundamental-weight and simple-coroot bases being dual to one another. -/
@[simp] lemma e8SimplyConnectedRootDatum_toLinearMap_apply (x y : Fin 8 → ℤ) :
    e8SimplyConnectedRootDatum.toLinearMap x y = x ⬝ᵥ y := (rfl)

/-- Pairing a pinned $`E_8` root with a coroot computes as their coordinate dot product. -/
@[simp] lemma e8SimplyConnectedRootDatum_pairing (i j : Fin 240) :
    e8SimplyConnectedRootDatum.pairing i j = e8Root i ⬝ᵥ e8Coroot j := (rfl)

/-- *The roots of the pinned type $`E_8` datum span the character lattice.* The simple roots are the
rows of the type $`E_8` Cartan matrix, whose determinant is $`1`, so its row map is surjective over
$`\mathbb{Z}`. This is the integral distinction between $`E_8` and the other simply laced
exceptional types: here the root lattice is already the full weight lattice. -/
theorem span_root_e8SimplyConnectedRootDatum_eq_top :
    Submodule.span ℤ (Set.range e8SimplyConnectedRootDatum.root) = ⊤ := by
  have hsurj : Function.Surjective (CartanMatrix.E 8).vecMulLinear := by
    rw [Matrix.coe_vecMulLinear, Matrix.vecMul_surjective_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, CartanMatrix.E₈_det]
    exact isUnit_one
  have hrow : Submodule.span ℤ (Set.range (CartanMatrix.E 8).row) = ⊤ := by
    rw [← range_vecMulLinear, LinearMap.range_eq_top.mpr hsurj]
  apply top_unique
  calc
    (⊤ : Submodule ℤ (Fin 8 → ℤ)) =
        Submodule.span ℤ (Set.range (CartanMatrix.E 8).row) := hrow.symm
    _ ≤ Submodule.span ℤ (Set.range e8SimplyConnectedRootDatum.root) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      refine ⟨e8SimpleIndex i, ?_⟩
      rw [e8SimplyConnectedRootDatum_root, root_e8SimpleIndex]
      rfl

/-! ## The pinned base -/

/-- *The coroots of the pinned type $`E_8` datum span the cocharacter lattice.* This is the simply
connected lattice condition required by the pinned Chevalley--Demazure construction. -/
theorem corootSpan_e8SimplyConnectedRootDatum_eq_top :
    e8SimplyConnectedRootDatum.corootSpan ℤ = ⊤ :=
  corootSpan_eq_top_of_coroot_eq_single coroot_e8SimpleIndex

/-- The pinned type $`E_8` datum is a root system over $`\mathbb{Z}`: both its root and coroot
families span their respective lattices. -/
instance : e8SimplyConnectedRootDatum.IsRootSystem where
  span_root_eq_top := span_root_e8SimplyConnectedRootDatum_eq_top
  span_coroot_eq_top := corootSpan_e8SimplyConnectedRootDatum_eq_top

/-- The support of the pinned base of type $`E_8`: the first eight root indices. -/
private abbrev e8SimpleSupport : Finset (Fin 240) := simpleSupport e8SimpleIndex_injective

/-- Every $`E_8` coroot has simple-coroot coordinates that are all nonnegative or all nonpositive,
the positive half of the table being nonnegative and the negative half its negation. -/
private lemma e8Coroot_nonneg_or_nonpos (j : Fin 240) :
    (∀ k, 0 ≤ e8Coroot j k) ∨ (∀ k, e8Coroot j k ≤ 0) := by
  induction j using Fin.addCases (m := 120) (n := 120) with
  | left j =>
    refine Or.inl fun k ↦ ?_
    rw [e8Coroot_castAdd]
    exact e8PositiveCoroot_nonneg _ k
  | right j =>
    refine Or.inr fun k ↦ ?_
    rw [Fin.natAdd_eq_addNat, e8Coroot_addNat, Pi.neg_apply, neg_nonpos]
    exact e8PositiveCoroot_nonneg _ k

/-- In the cocharacter lattice a coroot is the combination of the simple coroots recorded by its
own coordinates, the simple coroots being the standard basis. -/
private lemma sum_smul_coroot_e8SimpleIndex (j : Fin 240) :
    ∑ k : Fin 8, e8Coroot j k • e8Coroot (e8SimpleIndex k) = e8Coroot j := by
  simpa only [coroot_e8SimpleIndex] using (pi_eq_sum_univ' (e8Coroot j)).symm

/-- In the character lattice a root is the combination of the simple roots recorded by the same
coordinates, the two tables differing by the Cartan-matrix map. -/
private lemma sum_smul_root_e8SimpleIndex (j : Fin 240) :
    ∑ k : Fin 8, e8Coroot j k • e8Root (e8SimpleIndex k) = e8Root j := by
  have h := congrArg (CartanMatrix.E 8).mulVecLin (sum_smul_coroot_e8SimpleIndex j)
  rw [map_sum] at h
  simpa only [map_zsmul, mulVecLin_apply, ← e8Root_eq_mulVec] using h

private lemma linearIndependent_root_e8SimpleIndex :
    LinearIndependent ℤ fun i : Fin 8 ↦ e8Root (e8SimpleIndex i) := by
  simp only [root_e8SimpleIndex]
  exact linearIndependent_rows_of_det_ne_zero (A := CartanMatrix.E 8)
    (by rw [CartanMatrix.E₈_det]; norm_num)

private lemma linearIndependent_coroot_e8SimpleIndex :
    LinearIndependent ℤ fun i : Fin 8 ↦ e8Coroot (e8SimpleIndex i) := by
  simpa only [coroot_e8SimpleIndex] using Pi.linearIndependent_single_one (Fin 8) ℤ

/-- The Bourbaki-numbered base of the pinned simply connected root datum of type $`E_8`. Its support
is the set of the first eight root indices, carrying the simple roots in Bourbaki order. -/
noncomputable def e8SimplyConnectedBase : e8SimplyConnectedRootDatum.Base where
  support := e8SimpleSupport
  linearIndepOn_root :=
    linearIndepOn_simpleSupport _ _ linearIndependent_root_e8SimpleIndex
  linearIndepOn_coroot :=
    linearIndepOn_simpleSupport _ _ linearIndependent_coroot_e8SimpleIndex
  root_mem_or_neg_mem k := by
    simp only [e8SimplyConnectedRootDatum_root]
    rw [image_simpleSupport, ← sum_smul_root_e8SimpleIndex k]
    exact sum_smul_mem_or_neg_mem_closure _ _ (e8Coroot_nonneg_or_nonpos k)
  coroot_mem_or_neg_mem k := by
    simp only [e8SimplyConnectedRootDatum_coroot]
    rw [image_simpleSupport, ← sum_smul_coroot_e8SimpleIndex k]
    exact sum_smul_mem_or_neg_mem_closure _ _ (e8Coroot_nonneg_or_nonpos k)

/-- The support of the pinned base of type $`E_8` is the image of the simple index map, the field
it is built from. -/
private lemma e8SimplyConnectedBase_support :
    e8SimplyConnectedBase.support = simpleSupport e8SimpleIndex_injective := (rfl)

/-- Membership in the pinned base support is exactly membership among the first eight root
indices. -/
@[simp] theorem mem_support_e8SimplyConnectedBase {k : Fin 240} :
    k ∈ e8SimplyConnectedBase.support ↔ (k : ℕ) < 8 := by
  rw [e8SimplyConnectedBase_support]
  exact mem_simpleSupport_iff_lt e8SimpleIndex_injective e8SimpleIndex_val

/-- *The Cartan integers at the first eight root indices are Mathlib's Bourbaki-numbered $`E_8`
matrix.* This pins the node order independently of the existential relabelling in
{name}`TauCeti.HasCartanType`. -/
theorem pairing_e8SimpleIndex (i j : Fin 8) :
    e8SimplyConnectedRootDatum.pairing (e8SimpleIndex i) (e8SimpleIndex j) =
      CartanMatrix.E 8 i j := by
  rw [e8SimplyConnectedRootDatum_pairing, root_e8SimpleIndex, coroot_e8SimpleIndex,
    dotProduct_single, mul_one]

/-- *The pinned datum of type $`E_8` has Cartan type {name}`E8`.* Its Bourbaki-numbered base
realizes the standard Cartan matrix {lean}`CartanMatrix.E 8`, with the node numbering of
{name}`TauCeti.DynkinType`. -/
theorem hasCartanType_e8SimplyConnectedRootDatum :
    HasCartanType e8SimplyConnectedRootDatum e8SimplyConnectedBase E8 :=
  hasCartanType_of_pairing_eq e8SimpleIndex_injective rfl fun i j ↦
    (pairing_e8SimpleIndex i j).trans (by simp)

end DynkinType

end TauCeti
