/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Calculations in algebraic $`K_1`

Algebraic $`K_1(A)` of a ring $`A` is built from the invertible matrices indexed by
{forward_lean}`Fin n` ({name}`TauCeti.AlgebraicK1.mk`). This file gives every invertible matrix over
an arbitrary finite index type a class in $`K_1(A)`, and proves the elementary rules for computing
with classes, written additively as in the usual notation $`[u]`:

* the class does not depend on how the index type is enumerated, nor on a relabelling of the
  indices, and conjugate matrices have the same class;
* the class of a block diagonal matrix is the sum of the classes of its blocks,
  $`[\operatorname{diag}(u, v)] = [u] + [v]`, which reduces to the contiguous block sum formula
  {name}`TauCeti.AlgebraicK1.mk_blockSumGL` over {name}`Fin`;
* the class of a block matrix $`\operatorname{fromBlocks}(u, Y, Z, W)` with invertible upper-left
  block $`u` is $`[u] + [W - Z u^{-1} Y]`, the Schur complement formula; in particular the class of
  a block triangular matrix with diagonal blocks $`u` and $`v` is $`[u] + [v]`, whatever its
  off-diagonal block;
* a class is trivial exactly when $`u \oplus 1` is elementary for an identity block of some size;
* the class of an invertible diagonal matrix is the sum of the classes of its entries, so the
  scalar matrix $`a \cdot 1` of size $`n` has class $`n [a]`;
* $`[1 + ab] = [1 + ba]` whenever both are units, so a unit $`1 + ab` with $`ba = 0` has trivial
  class. Over the $`\iota \times \iota` matrices over a nontrivial ring, with $`\iota` of size at
  least two, this makes the unit-to-$`K_1` map {name}`TauCeti.AlgebraicK1.ofUnits` non-injective.

It then computes $`K_1` of the zero ring, which is trivial, and of a product of two rings,
$`K_1(A \times B) \cong K_1(A) \times K_1(B)` through the two projections. The latter holds because
an invertible matrix over $`A \times B` is a pair of invertible matrices, and the class of such a
pair splits as the product of the classes of the matrices $`(u, 1)` and $`(1, v)`.

## Main definitions

* {forward}`TauCeti.AlgebraicK1.mkOfFintype`: the class in $`K_1(A)` of an invertible matrix indexed
  by an arbitrary finite type.
* {forward}`TauCeti.AlgebraicK1.prodEquiv`: $`K_1(A \times B) \simeq_{*} K_1(A) \times K_1(B)`,
  induced by the projections.

## Main results

* {forward}`TauCeti.AlgebraicK1.mkOfFintype_eq_mk_reindexGL`: the class of a matrix over a finite
  index type is the class of its reindexing along any enumeration of the index type.
* {forward}`TauCeti.AlgebraicK1.of_ofEquiv`: the class of a matrix over a finite index type is the
  image in $`K_1(A)` of its image in $`\operatorname{GL}_{\infty}(A)` through any enumeration of the
  index type.
* {forward}`TauCeti.AlgebraicK1.mkOfFintype_reindexGL`,
  {forward}`TauCeti.AlgebraicK1.mkOfFintype_mul_mul_inv`: invariance under relabelling and
  conjugation.
* {forward}`TauCeti.AlgebraicK1.mkOfFintype_fromBlocksGL`: the block sum formula
  $`[\operatorname{diag}(u, v)] = [u] + [v]`.
* {forward}`TauCeti.AlgebraicK1.elementarySubgroup_le_ker_mkOfFintype`: elementary matrices have
  trivial class.
* {forward}`TauCeti.AlgebraicK1.mkOfFintype_eq_mul_of_coe_eq_fromBlocks`: the Schur complement
  formula $`[g] = [u] + [W - Z u^{-1} Y]` for an invertible block matrix
  $`g = \operatorname{fromBlocks}(u, Y, Z, W)` with invertible upper-left block $`u`.
* {forward}`TauCeti.AlgebraicK1.mkOfFintype_eq_mul_of_coe_eq_fromBlocks_zero₂₁`,
  {forward}`TauCeti.AlgebraicK1.mkOfFintype_eq_mul_of_coe_eq_fromBlocks_zero₁₂`: a block triangular
  matrix with invertible diagonal blocks $`u` and $`v` has class $`[u] + [v]`.
* {forward}`TauCeti.AlgebraicK1.mkOfFintype_eq_one_iff`: $`[u]` is trivial exactly when
  $`u \oplus 1` is elementary for an identity block of some size.
* {forward}`TauCeti.AlgebraicK1.mkOfFintype_diagGL`,
  {forward}`TauCeti.AlgebraicK1.mkOfFintype_scalar`: the class of an invertible diagonal matrix is
  the sum of the classes of its diagonal entries.
* {forward}`TauCeti.AlgebraicK1.ofUnits_eq_ofUnits_of_coe_eq_one_add_mul`: $`[1 + ab] = [1 + ba]`.
* {forward}`TauCeti.AlgebraicK1.ofUnits_eq_one_of_coe_eq_one_add_mul`: $`[1 + ab] = 0` when
  $`ba = 0`.
* {forward}`TauCeti.AlgebraicK1.not_injective_ofUnits_matrix`: over a matrix ring of size at least
  two over a nontrivial ring, the class map on units is not injective.
* {forward}`TauCeti.AlgebraicK1.instSubsingleton`: $`K_1` of the zero ring is trivial.
* {forward}`TauCeti.AlgebraicK1.prodEquiv_apply`, {forward}`TauCeti.AlgebraicK1.prodEquiv_symm_mk`:
  the isomorphism $`K_1(A \times B) \simeq_{*} K_1(A) \times K_1(B)` and its inverse on classes.
* {forward}`TauCeti.AlgebraicK1.map_fst_prodEquiv_symm`,
  {forward}`TauCeti.AlgebraicK1.map_snd_prodEquiv_symm`: the projections recover the two components
  from the inverse.
* {forward}`TauCeti.prodEquivGL_stabilizeGL`, {forward}`TauCeti.stabilizeGL_prodEquivGL_symm`:
  splitting an invertible matrix over $`A \times B` into its components commutes with stabilization.

## References

* C. Weibel, _The K-book: An Introduction to Algebraic K-theory_, GSM 145 (2013), Chapter III,
  Definition 1.1 and the paragraph after it, and Whitehead's Lemma 1.3.3.
* J. Milnor, _Introduction to Algebraic K-Theory_, Annals of Mathematics Studies 72 (1971), §3.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

section Prod

variable {A B : Type*} [Ring A] [Ring B]

/-- Splitting an invertible matrix over $`A \times B` into its two components commutes with
stabilization $`u \mapsto u \oplus 1`. -/
theorem prodEquivGL_stabilizeGL {m n : ℕ} (h : m ≤ n) (g : GL (Fin m) (A × B)) :
    prodEquivGL (Fin n) A B (stabilizeGL (A × B) h g) =
      Prod.map (stabilizeGL A h) (stabilizeGL B h) (prodEquivGL (Fin m) A B g) :=
  Prod.ext (by simpa using (stabilizeGL_map h (RingHom.fst A B) g).symm)
    (by simpa using (stabilizeGL_map h (RingHom.snd A B) g).symm)

/-- Stabilizing the invertible matrix over $`A \times B` with components {lean}`p.1` and {lean}`p.2`
stabilizes both components. -/
theorem stabilizeGL_prodEquivGL_symm {m n : ℕ} (h : m ≤ n) (p : GL (Fin m) A × GL (Fin m) B) :
    stabilizeGL (A × B) h ((prodEquivGL (Fin m) A B).symm p) =
      (prodEquivGL (Fin n) A B).symm (Prod.map (stabilizeGL A h) (stabilizeGL B h) p) := by
  rw [MulEquiv.eq_symm_apply, prodEquivGL_stabilizeGL, MulEquiv.apply_symm_apply]

end Prod

namespace AlgebraicK1

variable {A : Type*} [Ring A]

/-! ## Relabelling indices -/

variable (A) in
/-- The class in algebraic $`K_1` of an invertible matrix indexed by an arbitrary finite type
{lean}`ι`: the class of its reindexing along an enumeration {forward_lean}`ι ≃ Fin n`. By
{forward}`TauCeti.AlgebraicK1.mkOfFintype_eq_mk_reindexGL` the class does not depend on the
enumeration. -/
def mkOfFintype (ι : Type*) [Fintype ι] [DecidableEq ι] : GL ι A →* AlgebraicK1 A :=
  (mk A (Fintype.card ι)).comp ((Fintype.equivFin ι).reindexGL A).toMonoidHom

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Unfolding {name}`TauCeti.AlgebraicK1.mkOfFintype`: the class of the reindexing along the
enumeration {lean}`Fintype.equivFin ι`. -/
theorem mkOfFintype_apply (u : GL ι A) :
    mkOfFintype A ι u = mk A (Fintype.card ι) ((Fintype.equivFin ι).reindexGL A u) := by
  rw [mkOfFintype, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- The class of an invertible matrix over a finite index type {lean}`ι` is the class of its
reindexing along *any* enumeration {lean}`ι ≃ Fin n`. -/
theorem mkOfFintype_eq_mk_reindexGL {n : ℕ} (e : ι ≃ Fin n) (u : GL ι A) :
    mkOfFintype A ι u = mk A n (e.reindexGL A u) := by
  -- Reindexing along `e` is reindexing along the enumeration `Fintype.equivFin ι`, followed by
  -- the relabelling `(Fintype.equivFin ι).symm.trans e` of `Fin`, which does not change classes.
  have h : e.reindexGL A u =
      ((Fintype.equivFin ι).symm.trans e).reindexGL A ((Fintype.equivFin ι).reindexGL A u) := by
    ext : 1
    simp [Function.comp_def]
  rw [h, mk_reindexGL, mkOfFintype_apply]

/-- Over the index type {lean}`Fin n`, the class of an invertible matrix is
{name}`TauCeti.AlgebraicK1.mk`. -/
@[simp]
theorem mkOfFintype_fin (n : ℕ) : mkOfFintype A (Fin n) = mk A n :=
  MonoidHom.ext fun u ↦ by simp [mkOfFintype_eq_mk_reindexGL (Equiv.refl (Fin n))]

/-- The class of the reindexing of an invertible matrix along an enumeration {lean}`ι ≃ Fin n` is
its class over {lean}`ι`. -/
@[simp]
theorem mk_reindexGL_eq_mkOfFintype {n : ℕ} (e : ι ≃ Fin n) (u : GL ι A) :
    mk A n (e.reindexGL A u) = mkOfFintype A ι u :=
  (mkOfFintype_eq_mk_reindexGL e u).symm

/-- The image in $`K_1(A)` of the image in $`\operatorname{GL}_{\infty}(A)` of an invertible matrix
through any enumeration of its indices is its class {name}`TauCeti.AlgebraicK1.mkOfFintype`. -/
theorem of_ofEquiv {n : ℕ} (e : ι ≃ Fin n) (u : GL ι A) :
    Group.Abelianization.of (StableGeneralLinearGroup.ofEquiv A e u) = mkOfFintype A ι u := by
  rw [StableGeneralLinearGroup.ofEquiv_apply, ← mk_apply, mk_reindexGL_eq_mkOfFintype]

/-- *Relabelling invariance*: reindexing an invertible matrix along an equivalence of finite
index types does not change its class in algebraic $`K_1`. -/
@[simp]
theorem mkOfFintype_reindexGL (e : ι ≃ κ) (u : GL ι A) :
    mkOfFintype A κ (e.reindexGL A u) = mkOfFintype A ι u := by
  rw [mkOfFintype_eq_mk_reindexGL (e.symm.trans (Fintype.equivFin ι)),
    mkOfFintype_eq_mk_reindexGL (Fintype.equivFin ι)]
  congr 1
  ext : 1
  simp [Function.comp_def]

/-- *Conjugation invariance*: conjugate invertible matrices have the same class in algebraic
$`K_1`. -/
@[simp]
theorem mkOfFintype_mul_mul_inv (g u : GL ι A) :
    mkOfFintype A ι (g * u * g⁻¹) = mkOfFintype A ι u := by
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-! ## Block sums -/

/-- *The block sum formula*: the class of a block diagonal matrix $`u \oplus v` is the product of
the classes of its blocks, $`[\operatorname{diag}(u, v)] = [u] + [v]` in additive notation. -/
@[simp]
theorem mkOfFintype_fromBlocksGL (u : GL ι A) (v : GL κ A) :
    mkOfFintype A (ι ⊕ κ) (fromBlocksGL (u, v)) = mkOfFintype A ι u * mkOfFintype A κ v := by
  set e := Fintype.equivFin ι
  set f := Fintype.equivFin κ
  -- Relabel both blocks along their enumerations; the result is a contiguous block sum.
  have h : finSumFinEquiv.reindexGL A (fromBlocksGL (e.reindexGL A u, f.reindexGL A v)) =
      blockSumGL A (e.reindexGL A u, f.reindexGL A v) := by
    ext : 1
    rw [coe_blockSumGL, Equiv.coe_reindexGL, coe_fromBlocksGL, reindex_apply]
  calc mkOfFintype A (ι ⊕ κ) (fromBlocksGL (u, v))
      = mkOfFintype A _ ((e.sumCongr f).reindexGL A (fromBlocksGL (u, v))) :=
        (mkOfFintype_reindexGL (e.sumCongr f) _).symm
    _ = mk A _ (blockSumGL A (e.reindexGL A u, f.reindexGL A v)) := by
        rw [Equiv.reindexGL_sumCongr_fromBlocksGL, mkOfFintype_eq_mk_reindexGL finSumFinEquiv, h]
    _ = mkOfFintype A ι u * mkOfFintype A κ v := by
        rw [mk_blockSumGL, mkOfFintype_eq_mk_reindexGL e, mkOfFintype_eq_mk_reindexGL f]

/-- Applying a ring homomorphism to the entries commutes with taking classes over an arbitrary
finite index type. -/
@[simp]
theorem map_mkOfFintype {B : Type*} [Ring B] (f : A →+* B) (u : GL ι A) :
    map f (mkOfFintype A ι u) = mkOfFintype B ι (Units.map f.mapMatrix.toMonoidHom u) := by
  rw [mkOfFintype_eq_mk_reindexGL (Fintype.equivFin ι),
    mkOfFintype_eq_mk_reindexGL (Fintype.equivFin ι), map_mk]
  congr 1
  ext : 1
  simp [Matrix.submatrix_map]

/-! ## Elementary matrices and triangular matrices -/

/-- The class of $`u \oplus 1` is the class of {lean}`u`. -/
private theorem mkOfFintype_fromBlocksGL_one (u : GL ι A) :
    mkOfFintype A (ι ⊕ κ) (fromBlocksGL (u, 1)) = mkOfFintype A ι u := by
  rw [mkOfFintype_fromBlocksGL, map_one, mul_one]

/-- Elementary matrices have trivial class in $`K_1(A)`. -/
theorem elementarySubgroup_le_ker_mkOfFintype :
    elementarySubgroup ι A ≤ (mkOfFintype A ι).ker := by
  intro u hu
  rw [MonoidHom.mem_ker, mkOfFintype_eq_mk_reindexGL (Fintype.equivFin ι)]
  exact elementarySubgroup_le_ker_mk _ ((Equiv.reindexGL_mem_elementarySubgroup_iff _).2 hu)

/-- The class of an invertible matrix is trivial exactly when its block sum $`u \oplus 1` with an
identity matrix of some size is elementary. -/
theorem mkOfFintype_eq_one_iff {u : GL ι A} :
    mkOfFintype A ι u = 1 ↔
      ∃ k : ℕ, fromBlocksGL (u, (1 : GL (Fin k) A)) ∈ elementarySubgroup (ι ⊕ Fin k) A := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [mkOfFintype_eq_mk_reindexGL (Fintype.equivFin ι), mk_eq_one_iff] at h
    obtain ⟨_, hk, hmem⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [stabilizeGL_reindexGL, Equiv.reindexGL_mem_elementarySubgroup_iff] at hmem
    exact ⟨k, hmem⟩
  · rw [← mkOfFintype_fromBlocksGL_one (κ := Fin k)]
    exact elementarySubgroup_le_ker_mkOfFintype hk

/-- *The Schur complement formula*: if the upper-left block {lean}`u` of an invertible block matrix
{lean}`fromBlocks u Y Z W` is invertible, its class is $`[u] [v]`, where {lean}`v` is the invertible
Schur complement $`W - Z u^{-1} Y` (invertible by
{name}`Matrix.GeneralLinearGroup.isUnit_sub_mul_mul_of_coe_eq_fromBlocks`). -/
theorem mkOfFintype_eq_mul_of_coe_eq_fromBlocks {g : GL (ι ⊕ κ) A} {u : GL ι A} {v : GL κ A}
    {Y : Matrix ι κ A} {Z : Matrix κ ι A} {W : Matrix κ κ A}
    (hg : (g : Matrix (ι ⊕ κ) (ι ⊕ κ) A) = fromBlocks u Y Z W)
    (hv : (v : Matrix κ κ A) = W - Z * (↑u⁻¹ : Matrix ι ι A) * Y) :
    mkOfFintype A (ι ⊕ κ) g = mkOfFintype A ι u * mkOfFintype A κ v := by
  rw [GeneralLinearGroup.eq_lowerBlockGL_mul_fromBlocksGL_mul_upperBlockGL hg hv, map_mul,
    map_mul, elementarySubgroup_le_ker_mkOfFintype (lowerBlockGL_mem_elementarySubgroup _),
    elementarySubgroup_le_ker_mkOfFintype (upperBlockGL_mem_elementarySubgroup _),
    mkOfFintype_fromBlocksGL, one_mul, mul_one]

/-- A block upper triangular matrix with invertible diagonal blocks {lean}`u` and {lean}`v` has
class $`[u] [v]`, whatever its off-diagonal block. -/
theorem mkOfFintype_eq_mul_of_coe_eq_fromBlocks_zero₂₁ {g : GL (ι ⊕ κ) A} {u : GL ι A}
    {v : GL κ A} {X : Matrix ι κ A} (hg : (g : Matrix (ι ⊕ κ) (ι ⊕ κ) A) = fromBlocks u X 0 v) :
    mkOfFintype A (ι ⊕ κ) g = mkOfFintype A ι u * mkOfFintype A κ v :=
  mkOfFintype_eq_mul_of_coe_eq_fromBlocks hg (by simp)

/-- A block lower triangular matrix with invertible diagonal blocks {lean}`u` and {lean}`v` has
class $`[u] [v]`, whatever its off-diagonal block. -/
theorem mkOfFintype_eq_mul_of_coe_eq_fromBlocks_zero₁₂ {g : GL (ι ⊕ κ) A} {u : GL ι A}
    {v : GL κ A} {Y : Matrix κ ι A} (hg : (g : Matrix (ι ⊕ κ) (ι ⊕ κ) A) = fromBlocks u 0 Y v) :
    mkOfFintype A (ι ⊕ κ) g = mkOfFintype A ι u * mkOfFintype A κ v :=
  mkOfFintype_eq_mul_of_coe_eq_fromBlocks hg (by simp)

/-! ## Diagonal matrices and the determinant -/

/-- The class of the diagonal matrix with one diagonal entry {lean}`a` and all others $`1` is the
class of the unit {lean}`a`. -/
private theorem mkOfFintype_diagGL_mulSingle (i : ι) (a : Aˣ) :
    mkOfFintype A ι (GeneralLinearGroup.diagonal (Pi.mulSingle i a)) = ofUnits A a := by
  have hblock : (Equiv.sumCompl (· = i)).symm.reindexGL A (GeneralLinearGroup.diagonal
      (Pi.mulSingle i a)) =
      fromBlocksGL (GeneralLinearGroup.scalar {j // j = i} a, 1) := by
    refine Units.ext ?_
    ext (⟨j, rfl⟩ | ⟨j, hj⟩) (⟨l, hl⟩ | ⟨l, hl⟩) <;>
      simp_all [Pi.mulSingle_apply, Matrix.one_apply, Matrix.diagonal_apply, Ne.symm]
  rw [← mkOfFintype_reindexGL (Equiv.sumCompl (· = i)).symm, hblock,
    mkOfFintype_fromBlocksGL_one,
    mkOfFintype_eq_mk_reindexGL (Equiv.ofUnique {j // j = i} (Fin 1)), ofUnits_apply]
  -- both `1 × 1` matrices have the single entry `a`
  congr 1
  ext j l
  simp [Subsingleton.elim j l]

/-- The class of the invertible diagonal matrix with diagonal entries $`t(i)` is the product of the
classes of the units $`t(i)`. -/
@[simp]
theorem mkOfFintype_diagGL (t : ι → Aˣ) :
    mkOfFintype A ι (GeneralLinearGroup.diagonal t) = ∏ i, ofUnits A (t i) := by
  -- both sides are homomorphisms in `t`, which agree on the families `Pi.mulSingle i a`
  have h : (mkOfFintype A ι).comp GeneralLinearGroup.diagonal =
      ∏ i, (ofUnits A).comp (Pi.evalMonoidHom (fun _ ↦ Aˣ) i) :=
    MonoidHom.pi_ext fun i a ↦ by
      simp [mkOfFintype_diagGL_mulSingle, MonoidHom.finsetProd_apply, Pi.mulSingle_apply,
        apply_ite]
  simpa [MonoidHom.finsetProd_apply] using DFunLike.congr_fun h t

/-- *The class of a scalar matrix*: the class of the scalar matrix $`a \cdot 1` over {lean}`ι` is
$`[a]^n`, where $`n` is the number of elements of {lean}`ι`. In particular, over an index type with
exactly one element it is the class {lean}`TauCeti.AlgebraicK1.ofUnits A a` of the unit {lean}`a`.
-/
@[simp]
theorem mkOfFintype_scalar (a : Aˣ) :
    mkOfFintype A ι (GeneralLinearGroup.scalar ι a) = ofUnits A a ^ Fintype.card ι := by
  rw [← diagGL_const, mkOfFintype_diagGL, Finset.prod_const, Finset.card_univ]

/-! ## The classes of $`1 + ab` and $`1 + ba` -/

/-- *$`[1 + ab] = [1 + ba]` in $`K_1`*: if {lean}`1 + a * b` and {lean}`1 + b * a` are the units
{lean}`u` and {lean}`v` of a possibly noncommutative ring {lean}`A`, then {lean}`u` and {lean}`v`
have the same class in $`K_1(A)`. -/
theorem ofUnits_eq_ofUnits_of_coe_eq_one_add_mul {u v : Aˣ} {a b : A} (hu : (u : A) = 1 + a * b)
    (hv : (v : A) = 1 + b * a) : ofUnits A u = ofUnits A v := by
  -- `v⁻¹ = 1 - b u⁻¹ a`, and the elementary matrix
  -- `[[1, a], [0, 1]] [[1, 0], [b, 1]] [[1, -u⁻¹ a], [0, 1]]` is the lower triangular matrix
  -- `[[u, 0], [b, v⁻¹]]`, whose class is `[u] - [v]`.
  have hvinv : ((v⁻¹ : Aˣ) : A) = 1 - b * (↑u⁻¹ * a) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    calc (v : A) * (1 - b * (↑u⁻¹ * a)) = 1 + b * a - b * ((1 + a * b) * ↑u⁻¹) * a := by
          rw [hv]; noncomm_ring
      _ = 1 := by rw [← hu, Units.mul_inv]; noncomm_ring
  -- the `1 × 1` block matrix with entry `x`
  let c : A → Matrix Unit Unit A := fun x ↦ of fun _ _ ↦ x
  have hg : ((upperBlockGL (c a) * lowerBlockGL (c b) * upperBlockGL (c (-(↑u⁻¹ * a))) :
      GL (Unit ⊕ Unit) A) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) =
      fromBlocks (GeneralLinearGroup.scalar Unit u : GL Unit A) 0 (c b)
        (GeneralLinearGroup.scalar Unit v⁻¹ : GL Unit A) := by
    -- keep `scalar Unit v⁻¹` rather than `(scalar Unit v)⁻¹`, so that `hvinv` applies
    ext (_ | _) (_ | _) <;>
      simp [c, coe_upperBlockGL, coe_lowerBlockGL, fromBlocks_multiply, Matrix.mul_apply,
        -map_inv, ← hu, hvinv, neg_add_eq_sub]
  -- the left side of `hg` is a product of elementary matrices
  have hE := elementarySubgroup_le_ker_mkOfFintype <| mul_mem (mul_mem
    (upperBlockGL_mem_elementarySubgroup (c a)) (lowerBlockGL_mem_elementarySubgroup (c b)))
    (upperBlockGL_mem_elementarySubgroup (c (-(↑u⁻¹ * a))))
  rw [MonoidHom.mem_ker, mkOfFintype_eq_mul_of_coe_eq_fromBlocks_zero₁₂ hg] at hE
  simpa [mul_inv_eq_one] using hE

/-- A unit {lean}`(u : A) = 1 + a * b` with {lean}`b * a = 0` has trivial class in $`K_1(A)`, since
$`[1 + ab] = [1 + ba]`. Over a noncommutative ring such a unit can differ from $`1`
({forward}`TauCeti.AlgebraicK1.not_injective_ofUnits_matrix`). -/
theorem ofUnits_eq_one_of_coe_eq_one_add_mul {u : Aˣ} {a b : A} (hu : (u : A) = 1 + a * b)
    (hba : b * a = 0) : ofUnits A u = 1 := by
  rw [ofUnits_eq_ofUnits_of_coe_eq_one_add_mul (v := 1) hu (by simp [hba]), map_one]

/-- Over the $`\iota \times \iota` matrices over a nontrivial ring, for {lean}`ι` with two distinct
elements, the homomorphism {name}`TauCeti.AlgebraicK1.ofUnits` is not injective: an elementary
matrix $`1 + E_{ij}` with $`i \ne j` is a unit of the matrix ring different from $`1` whose class in
$`K_1` is trivial. -/
theorem not_injective_ofUnits_matrix [Nontrivial ι] [Nontrivial A] :
    ¬ Function.Injective (ofUnits (Matrix ι ι A)) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  intro h
  -- `1 + Eᵢⱼ = 1 + Eᵢᵢ Eᵢⱼ`, and `Eᵢⱼ Eᵢᵢ = 0`
  have hone : transvectionUnit hij (1 : A) = 1 := h <| by
    rw [map_one]
    refine ofUnits_eq_one_of_coe_eq_one_add_mul (a := single i i 1) (b := single i j 1) ?_ ?_
    · rw [coe_transvectionUnit_eq_one_add_single, single_mul_single_same, one_mul]
    · exact single_mul_single_of_ne (h := hij.symm) ..
  have hentry := congr_arg (fun g : GL ι A ↦ (g : Matrix ι ι A) i j) hone
  simp [hij] at hentry

/-! ## The zero ring -/

/-- *$`K_1` of the zero ring is trivial*: over the zero ring every invertible matrix is the
identity. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (AlgebraicK1 A) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨m, u, rfl⟩ := exists_mk x
  obtain ⟨n, v, rfl⟩ := exists_mk y
  rw [Subsingleton.elim u 1, Subsingleton.elim v 1, map_one, map_one]

/-! ## Products of rings -/

section Prod

variable {B : Type*} [Ring B]

/-- The class in $`K_1(A \times B)` of the invertible matrix over $`A \times B` whose two components
are the invertible matrices $`u` over {lean}`A` and $`v` over {lean}`B`. -/
private def mkProd (n : ℕ) : GL (Fin n) A × GL (Fin n) B →* AlgebraicK1 (A × B) :=
  (mk (A × B) n).comp (prodEquivGL (Fin n) A B).symm.toMonoidHom

/-- The class of a pair is unchanged by stabilizing both matrices. -/
private theorem mkProd_stabilizeGL {m n : ℕ} (h : m ≤ n) (p : GL (Fin m) A × GL (Fin m) B) :
    mkProd n (stabilizeGL A h p.1, stabilizeGL B h p.2) = mkProd m p := by
  simp only [mkProd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← mk_stabilizeGL h]
  congr 1
  -- Stabilization commutes with the two projections `A × B → A` and `A × B → B`.
  rw [MulEquiv.symm_apply_eq]
  ext : 1
  · rw [prodEquivGL_apply_fst, ← stabilizeGL_map, ← prodEquivGL_apply_fst,
      MulEquiv.apply_symm_apply]
  · rw [prodEquivGL_apply_snd, ← stabilizeGL_map, ← prodEquivGL_apply_snd,
      MulEquiv.apply_symm_apply]

/-- The first projection sends the class of a pair to the class of its first matrix. -/
private theorem map_fst_mkProd {n : ℕ} (p : GL (Fin n) A × GL (Fin n) B) :
    map (RingHom.fst A B) (mkProd n p) = mk A n p.1 := by
  rw [mkProd, MonoidHom.comp_apply, map_mk, MulEquiv.coe_toMonoidHom, ← prodEquivGL_apply_fst,
    MulEquiv.apply_symm_apply]

/-- The second projection sends the class of a pair to the class of its second matrix. -/
private theorem map_snd_mkProd {n : ℕ} (p : GL (Fin n) A × GL (Fin n) B) :
    map (RingHom.snd A B) (mkProd n p) = mk B n p.2 := by
  rw [mkProd, MonoidHom.comp_apply, map_mk, MulEquiv.coe_toMonoidHom, ← prodEquivGL_apply_snd,
    MulEquiv.apply_symm_apply]

/-- The homomorphism from $`K_1(A)` to $`K_1(A \times B)` sending the class of $`u` to the class of
the pair $`(u, 1)`. -/
private def inlK1 : AlgebraicK1 A →* AlgebraicK1 (A × B) :=
  lift (fun n ↦ (mkProd n).comp (MonoidHom.inl _ _)) fun m n h u ↦ by
    simpa using mkProd_stabilizeGL (B := B) h (u, 1)

/-- The homomorphism from $`K_1(B)` to $`K_1(A \times B)` sending the class of $`v` to the class of
the pair $`(1, v)`. -/
private def inrK1 : AlgebraicK1 B →* AlgebraicK1 (A × B) :=
  lift (fun n ↦ (mkProd n).comp (MonoidHom.inr _ _)) fun m n h v ↦ by
    simpa using mkProd_stabilizeGL (A := A) h (1, v)

variable (A B) in
/-- *$`K_1` of a product of rings* is the product of the $`K_1`-groups of the factors, through the
homomorphisms induced by the two projections. -/
def prodEquiv : AlgebraicK1 (A × B) ≃* AlgebraicK1 A × AlgebraicK1 B where
  toFun := (map (RingHom.fst A B)).prod (map (RingHom.snd A B))
  invFun := inlK1.coprod inrK1
  left_inv x := by
    obtain ⟨n, w, rfl⟩ := exists_mk x
    -- Write `w` through its pair of components `p`, and split `p` as `(p.1, 1) * (1, p.2)`.
    obtain ⟨p, rfl⟩ := (prodEquivGL (Fin n) A B).symm.surjective w
    calc inlK1.coprod inrK1 ((map (RingHom.fst A B)).prod (map (RingHom.snd A B)) (mkProd n p))
        _ = mkProd n (p.1, 1) * mkProd n (1, p.2) := by
          simp [map_fst_mkProd, map_snd_mkProd, inlK1, inrK1]
        _ = mkProd n p := by rw [← map_mul, Prod.fst_mul_snd]
  right_inv y := by
    obtain ⟨x, y⟩ := y
    obtain ⟨m, u, rfl⟩ := exists_mk x
    obtain ⟨n, v, rfl⟩ := exists_mk y
    simp [inlK1, inrK1, map_fst_mkProd, map_snd_mkProd]
  map_mul' := map_mul _

/-- The isomorphism $`K_1(A \times B) \simeq_{*} K_1(A) \times K_1(B)` is given by the homomorphisms
induced by the two projections. -/
@[simp]
theorem prodEquiv_apply (x : AlgebraicK1 (A × B)) :
    prodEquiv A B x = (map (RingHom.fst A B) x, map (RingHom.snd A B) x) :=
  (rfl)

/-- The inverse of $`K_1(A \times B) \simeq_{*} K_1(A) \times K_1(B)` sends the pair of classes of
invertible matrices {lean}`u` over {lean}`A` and {lean}`v` over {lean}`B` of the same size to the
class of the invertible matrix over $`A \times B` with components {lean}`u` and {lean}`v`. -/
@[simp]
theorem prodEquiv_symm_mk {n : ℕ} (u : GL (Fin n) A) (v : GL (Fin n) B) :
    (prodEquiv A B).symm (mk A n u, mk B n v) =
      mk (A × B) n ((prodEquivGL (Fin n) A B).symm (u, v)) := by
  rw [MulEquiv.symm_apply_eq, prodEquiv_apply]
  exact Prod.ext (map_fst_mkProd (u, v)).symm (map_snd_mkProd (u, v)).symm

/-- The homomorphism of $`K_1` induced by the first projection recovers the first component from
the inverse of $`K_1(A \times B) \simeq_{*} K_1(A) \times K_1(B)`. -/
@[simp]
theorem map_fst_prodEquiv_symm (p : AlgebraicK1 A × AlgebraicK1 B) :
    map (RingHom.fst A B) ((prodEquiv A B).symm p) = p.1 := by
  have h := congrArg Prod.fst ((prodEquiv A B).apply_symm_apply p)
  rwa [prodEquiv_apply] at h

/-- The homomorphism of $`K_1` induced by the second projection recovers the second component from
the inverse of $`K_1(A \times B) \simeq_{*} K_1(A) \times K_1(B)`. -/
@[simp]
theorem map_snd_prodEquiv_symm (p : AlgebraicK1 A × AlgebraicK1 B) :
    map (RingHom.snd A B) ((prodEquiv A B).symm p) = p.2 := by
  have h := congrArg Prod.snd ((prodEquiv A B).apply_symm_apply p)
  rwa [prodEquiv_apply] at h

end Prod

end AlgebraicK1

end TauCeti
