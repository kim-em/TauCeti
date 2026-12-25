/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.Logic.Equiv.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine subgroups of general linear groups

For a ring $`R` and finite index types $`n` and $`m`, the *affine group* $`A_{n,m}(R)` is the
subgroup of $`\operatorname{GL} (n \oplus m) R` fixing the vectors
$`\begin{pmatrix} 0 \\ e_j \end{pmatrix}` of the summand $`R^m` of $`R^n \oplus R^m`: the invertible
matrices $`M` with $`M \begin{pmatrix} 0 \\ 1 \end{pmatrix} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}`,
which are exactly the lower block triangular matrices
$`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix}`. The diagonal block $`g` is then invertible, and
$`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix}` acts on $`R^n \oplus R^m` by
$`\begin{pmatrix} x \\ y \end{pmatrix} \mapsto \begin{pmatrix} g x \\ u x + y \end{pmatrix}`. For
$`m = 1`, right multiplication on the row vectors $`(x, 1)` is $`(x, 1) \mapsto (x g + u, 1)`, by
the affine transformation $`x \mapsto x g + u` of the row vectors of length $`n`.

The group $`A_{n,m}(R)` is a split extension of $`\operatorname{GL}(n, R)` by the additive group of
$`m \times n` matrices:

* $`\operatorname{GL}(n, R)` embeds by $`g \mapsto \begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix}`
  ({forward}`TauCeti.affineInclusion`);
* the additive group of $`m \times n` matrices embeds by
  $`u \mapsto \begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}` ({forward}`TauCeti.affineTranslation`);
* the projection $`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix} \mapsto g`
  ({forward}`TauCeti.affineProjection`) is a retraction of the first embedding, and its kernel is
  the image of the second.

Over a commutative ring, $`A_{n,m}(R)` is the stabilizer of the matrix
$`\begin{pmatrix} 0 \\ 1 \end{pmatrix}` for the action of $`\operatorname{GL} (n \oplus m) R` on
rectangular matrices by left multiplication. More generally, for an equivalence
$`\iota \simeq n \oplus m`, the stabilizer in $`\operatorname{GL} \iota R` of the frame of standard
basis columns indexed by $`m` is isomorphic to $`A_{n,m}(R)`; in particular the stabilizer in
$`\operatorname{GL} (\operatorname{Fin} n) R` of the first $`r` standard basis vectors
$`(e_1, \ldots, e_r)` is isomorphic to $`A_{n-r,r}(R)`. Through these stabilizers of standard
frames, the action of $`\operatorname{GL} (\operatorname{Fin} n) R` on the unimodular frames of
$`R^n` computes the homology of general linear groups: over a semilocal ring with infinite residue
fields, a theorem of Nesterenko and Suslin (not proved here) says that the inclusion
$`\operatorname{GL} n R \to A_{n,m}(R)` induces isomorphisms on integral homology.

## Main definitions

* {forward}`TauCeti.affineGroup` applied to $`R`, $`n`, $`m`: the subgroup of
  $`\operatorname{GL} (n \oplus m) R` of matrices fixing $`\begin{pmatrix} 0 \\ 1 \end{pmatrix}`.
* {forward}`TauCeti.affineInclusion` applied to $`R`, $`n`, $`m`: the inclusion monoid homomorphism
  from $`\operatorname{GL} n R` to $`A_{n,m}(R)`,
  $`g \mapsto \begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix}`.
* {forward}`TauCeti.affineProjection` applied to $`R`, $`n`, $`m`: the projection monoid
  homomorphism from $`A_{n,m}(R)` to $`\operatorname{GL} n R`,
  $`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix} \mapsto g`.
* {forward}`TauCeti.affineTranslation` applied to $`R`, $`n`, $`m`: the embedding of the additive
  group of $`m \times n` matrices, $`u \mapsto \begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`.
* {forward}`TauCeti.affineTranslationEquivKer` applied to $`R`, $`n`, $`m`: the additive group of
  $`m \times n` matrices is isomorphic to the kernel of the projection.
* {forward}`TauCeti.stabilizerEquivAffineGroup`: for $`e : \iota \simeq n \oplus m`, the stabilizer
  of the standard columns $`e^{-1}(\operatorname{inr}(j))` in $`\operatorname{GL} \iota R` is
  isomorphic to $`A_{n,m}(R)`.
* {forward}`TauCeti.stabilizerCastLEEquivAffineGroup`: the stabilizer of $`(e_1, \ldots, e_r)` in
  $`\operatorname{GL} (\operatorname{Fin} n) R` is isomorphic to $`A_{n-r,r}(R)`.

## Main results

* {forward}`TauCeti.mem_affineGroup_iff`: $`M \in A_{n,m}(R)` exactly when its upper right block is
  zero and its lower right block is the identity.
* {forward}`TauCeti.affineProjection_comp_affineInclusion`: the projection is a retraction of the
  inclusion.
* {forward}`TauCeti.ker_affineProjection`: the kernel of the projection is the range of
  {forward (full := TauCeti.affineTranslation)}`affineTranslation`.
* {forward}`TauCeti.affineInclusion_affineProjection_mul_affineTranslation`: every element of
  $`A_{n,m}(R)` is
  $`\begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`.
* {forward}`TauCeti.affineGroup_eq_stabilizer`: over a commutative ring, $`A_{n,m}(R)` is the
  stabilizer of $`\begin{pmatrix} 0 \\ 1 \end{pmatrix}`.
* {forward}`TauCeti.reindexGL_affineInclusion`: along {forward_lean}`Fin n ⊕ Fin m ≃ Fin (n + m)`,
  the inclusion $`\operatorname{GL} (\operatorname{Fin} n) R \to A_{n,m}(R)` is the stabilization
  $`g \mapsto g \oplus 1`.

## References

* Yu. P. Nesterenko, A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Izv. Akad. Nauk SSSR Ser. Mat. 53 (1989), §1, Proposition 1.10.
* S. Galatius, A. Kupers, O. Randal-Williams, *E∞-cells and general linear groups of infinite
  fields* (2025), Definition 5.12.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

section Ring

variable (R : Type*) [Ring R] (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

/-- The *affine group* $`A_{n,m}(R)`: the subgroup of {lean}`GL (n ⊕ m) R` of the invertible
matrices $`M` fixing the vectors $`\begin{pmatrix} 0 \\ e_j \end{pmatrix}` of the summand $`R^m`,
that is, with $`M \begin{pmatrix} 0 \\ 1 \end{pmatrix} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}`.
These are the block matrices $`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix}`
({forward}`TauCeti.mem_affineGroup_iff`). -/
def affineGroup : Subgroup (GL (n ⊕ m) R) where
  carrier := {M | (M : Matrix (n ⊕ m) (n ⊕ m) R) * fromRows (0 : Matrix n m R) (1 : Matrix m m R) =
    fromRows 0 1}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hM hN ⊢
    rw [Matrix.mul_assoc, hN, hM]
  one_mem' := by simp
  inv_mem' {M} hM := by
    simp only [Set.mem_ofPred_eq] at hM ⊢
    conv_lhs => rw [← hM]
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

variable {R n m}

/-- Membership in the affine group, by its defining equation
$`M \begin{pmatrix} 0 \\ 1 \end{pmatrix} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}`. -/
theorem mem_affineGroup_iff_mul_fromRows {M : GL (n ⊕ m) R} :
    M ∈ affineGroup R n m ↔
      (M : Matrix (n ⊕ m) (n ⊕ m) R) * fromRows (0 : Matrix n m R) (1 : Matrix m m R) =
        fromRows 0 1 :=
  Iff.rfl

/-- An invertible block matrix lies in the affine group exactly when its upper right block is
zero and its lower right block is the identity. -/
theorem mem_affineGroup_iff {M : GL (n ⊕ m) R} :
    M ∈ affineGroup R n m ↔
      (M : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₂ = 0 ∧
        (M : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₂₂ = 1 := by
  rw [mem_affineGroup_iff_mul_fromRows]
  conv_lhs => rw [← fromBlocks_toBlocks (M : Matrix (n ⊕ m) (n ⊕ m) R)]
  simp [fromBlocks_mul_fromRows, fromRows_ext_iff]

/-- An element of the affine group is the block matrix
$`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix}` of its two left blocks. -/
theorem coe_eq_fromBlocks_of_mem_affineGroup {M : GL (n ⊕ m) R} (hM : M ∈ affineGroup R n m) :
    (M : Matrix (n ⊕ m) (n ⊕ m) R) =
      fromBlocks (M : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁ 0
        (M : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₂₁ 1 := by
  obtain ⟨h₁₂, h₂₂⟩ := mem_affineGroup_iff.1 hM
  rw [← h₁₂, ← h₂₂, fromBlocks_toBlocks]

/-- The upper left block of a product whose left factor has zero upper right block is the
product of the upper left blocks. -/
private theorem toBlocks₁₁_mul_of_mem_affineGroup {M : GL (n ⊕ m) R}
    (hM : M ∈ affineGroup R n m) (N : GL (n ⊕ m) R) :
    ((M * N : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁ =
      (M : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁ * (N : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁ := by
  conv_lhs => rw [Units.val_mul, ← fromBlocks_toBlocks (M : Matrix (n ⊕ m) (n ⊕ m) R),
    ← fromBlocks_toBlocks (N : Matrix (n ⊕ m) (n ⊕ m) R)]
  simp [fromBlocks_multiply, (mem_affineGroup_iff.1 hM).1]

variable (R n m)

/-- The affine group of an empty fixed summand is the whole general linear group. -/
theorem affineGroup_eq_top_of_isEmpty [IsEmpty m] : affineGroup R n m = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_affineGroup_iff_mul_fromRows.2 (Subsingleton.elim _ _)

/-- The affine group with an empty moving summand is trivial. -/
theorem affineGroup_eq_bot_of_isEmpty [IsEmpty n] : affineGroup R n m = ⊥ := by
  refine eq_bot_iff.2 fun M hM => Subgroup.mem_bot.2 (Units.ext ?_)
  have h := (mem_affineGroup_iff.1 hM).2
  ext (i | i) (j | j)
  · exact isEmptyElim i
  · exact isEmptyElim i
  · exact isEmptyElim j
  · simpa [Matrix.one_apply, toBlocks₂₂] using congrFun (congrFun h i) j

/-! ## The inclusion $`\operatorname{GL} n R \to A_{n,m}(R)` -/

/-- The inclusion monoid homomorphism from $`\operatorname{GL} n R` to $`A_{n,m}(R)`,
$`g \mapsto \begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix}`, through the block diagonal homomorphism
{name}`TauCeti.fromBlocksGL`. -/
def affineInclusion : GL n R →* affineGroup R n m :=
  (fromBlocksGL.comp (MonoidHom.inl (GL n R) (GL m R))).codRestrict _ fun g =>
    mem_affineGroup_iff.2 ⟨by simp, by simp⟩

/-- The matrix underlying the image of {lean}`g` under the inclusion is
$`\begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix}`. -/
@[simp]
theorem coe_affineInclusion (g : GL n R) :
    ((affineInclusion R n m g : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R) =
      fromBlocks (g : Matrix n n R) 0 0 1 := by
  simp [affineInclusion]

/-- The image of {lean}`g` under the inclusion is the block diagonal matrix $`g \oplus 1`. -/
theorem affineInclusion_eq_fromBlocksGL (g : GL n R) :
    (affineInclusion R n m g : GL (n ⊕ m) R) = fromBlocksGL (g, 1) :=
  Units.ext (by simp)

/-! ## The projection $`A_{n,m}(R) \to \operatorname{GL} n R` -/

/-- The projection monoid homomorphism from $`A_{n,m}(R)` to $`\operatorname{GL} n R`,
$`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix} \mapsto g`, taking an element of the affine group to
its upper left block. -/
def affineProjection : affineGroup R n m →* GL n R where
  toFun M :=
    { val := ((M : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁
      inv := (((M⁻¹ : affineGroup R n m) : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁
      val_inv := by
        rw [← toBlocks₁₁_mul_of_mem_affineGroup M.property, ← Subgroup.coe_mul]
        simp [← fromBlocks_one]
      inv_val := by
        rw [← toBlocks₁₁_mul_of_mem_affineGroup M⁻¹.property, ← Subgroup.coe_mul]
        simp [← fromBlocks_one] }
  map_one' := Units.ext (by simp [← fromBlocks_one])
  map_mul' M N := Units.ext (toBlocks₁₁_mul_of_mem_affineGroup M.property N)

/-- The matrix underlying the projection of {lean}`M` is the upper left block of {lean}`M`. -/
@[simp]
theorem coe_affineProjection (M : affineGroup R n m) :
    (affineProjection R n m M : Matrix n n R) =
      ((M : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁ :=
  (rfl)

/-- The projection recovers {lean}`g` from $`\begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix}`. -/
@[simp]
theorem affineProjection_affineInclusion (g : GL n R) :
    affineProjection R n m (affineInclusion R n m g) = g :=
  Units.ext (by simp)

/-- The projection is a retraction of the inclusion. -/
theorem affineProjection_comp_affineInclusion :
    (affineProjection R n m).comp (affineInclusion R n m) = MonoidHom.id (GL n R) :=
  MonoidHom.ext (affineProjection_affineInclusion R n m)

/-- The inclusion $`\operatorname{GL} n R \to A_{n,m}(R)` is injective. -/
theorem affineInclusion_injective : Function.Injective (affineInclusion R n m) :=
  Function.LeftInverse.injective (affineProjection_affineInclusion R n m)

/-- The projection $`A_{n,m}(R) \to \operatorname{GL} n R` is surjective. -/
theorem affineProjection_surjective : Function.Surjective (affineProjection R n m) :=
  Function.LeftInverse.surjective (affineProjection_affineInclusion R n m)

/-! ## The translations $`u \mapsto \begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}` and the kernel of
the projection -/

/-- The embedding of the additive group of $`m \times n` matrices into $`A_{n,m}(R)`,
$`u \mapsto \begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`, through the lower block unipotent
matrices {name}`Matrix.lowerBlockGL`. -/
def affineTranslation : Multiplicative (Matrix m n R) →* affineGroup R n m where
  toFun u := ⟨lowerBlockGL u.toAdd, mem_affineGroup_iff.2 ⟨by simp, by simp⟩⟩
  map_one' := Subtype.ext lowerBlockGL_zero
  map_mul' u v := Subtype.ext (lowerBlockGL_add u.toAdd v.toAdd)

/-- The matrix underlying the translation by {lean}`u` is
$`\begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`. -/
@[simp]
theorem coe_affineTranslation (u : Multiplicative (Matrix m n R)) :
    ((affineTranslation R n m u : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R) =
      fromBlocks 1 0 u.toAdd 1 := by
  simp [affineTranslation]

/-- The embedding of the $`m \times n` matrices into the affine group is injective. -/
theorem affineTranslation_injective : Function.Injective (affineTranslation R n m) := by
  intro u v huv
  have h := congrArg toBlocks₂₁ congr(((($huv : affineGroup R n m) : GL (n ⊕ m) R) :
    Matrix (n ⊕ m) (n ⊕ m) R))
  simpa using h

/-- The translations lie in the kernel of the projection. -/
@[simp]
theorem affineProjection_affineTranslation (u : Multiplicative (Matrix m n R)) :
    affineProjection R n m (affineTranslation R n m u) = 1 :=
  Units.ext (by simp)

/-- The kernel of the projection $`A_{n,m}(R) \to \operatorname{GL} n R` consists of the
translations $`\begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`. -/
theorem ker_affineProjection :
    (affineProjection R n m).ker = (affineTranslation R n m).range := by
  ext M
  refine ⟨fun hM => ⟨Multiplicative.ofAdd ((M : GL (n ⊕ m) R) :
    Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₂₁, ?_⟩, ?_⟩
  · have h₁₁ : ((M : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₁₁ = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.1 hM)
    refine Subtype.ext (Units.ext ?_)
    rw [coe_affineTranslation, toAdd_ofAdd]
    conv_rhs => rw [coe_eq_fromBlocks_of_mem_affineGroup M.property, h₁₁]
  · rintro ⟨u, rfl⟩
    exact MonoidHom.mem_ker.2 (affineProjection_affineTranslation R n m u)

/-- The additive group of $`m \times n` matrices is isomorphic to the kernel of the projection
$`A_{n,m}(R) \to \operatorname{GL} n R`, by
$`u \mapsto \begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`. -/
def affineTranslationEquivKer :
    Multiplicative (Matrix m n R) ≃* (affineProjection R n m).ker :=
  (MonoidHom.ofInjective (affineTranslation_injective R n m)).trans
    (MulEquiv.subgroupCongr (ker_affineProjection R n m).symm)

/-- The isomorphism with the kernel sends {lean}`u` to the translation
$`\begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`. -/
@[simp]
theorem coe_affineTranslationEquivKer_apply (u : Multiplicative (Matrix m n R)) :
    (affineTranslationEquivKer R n m u : affineGroup R n m) = affineTranslation R n m u :=
  (rfl)

/-- Every element of the affine group factors as
$`\begin{pmatrix} g & 0 \\ u & 1 \end{pmatrix} = \begin{pmatrix} g & 0 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ u & 1 \end{pmatrix}`.
-/
theorem affineInclusion_affineProjection_mul_affineTranslation (M : affineGroup R n m) :
    affineInclusion R n m (affineProjection R n m M) *
        affineTranslation R n m
          (Multiplicative.ofAdd ((M : GL (n ⊕ m) R) : Matrix (n ⊕ m) (n ⊕ m) R).toBlocks₂₁) =
      M := by
  refine Subtype.ext (Units.ext ?_)
  rw [Subgroup.coe_mul, Units.val_mul, coe_affineInclusion, coe_affineTranslation,
    fromBlocks_multiply, coe_eq_fromBlocks_of_mem_affineGroup M.property]
  simp

/-! ## Stabilization -/

/-- Along {lean}`Fin n ⊕ Fin m ≃ Fin (n + m)`, the inclusion
$`\operatorname{GL} (\operatorname{Fin} n) R \to A_{n,m}(R)` is the stabilization
$`g \mapsto g \oplus 1` of {name}`TauCeti.stabilizeGL`. -/
theorem reindexGL_affineInclusion (n m : ℕ) (g : GL (Fin n) R) :
    finSumFinEquiv.reindexGL R (affineInclusion R (Fin n) (Fin m) g : GL (Fin n ⊕ Fin m) R) =
      stabilizeGL R (Nat.le_add_right n m) g := by
  rw [stabilizeGL_eq_reindexGL_fromBlocksGL, affineInclusion_eq_fromBlocksGL]

end Ring

/-! ## Stabilizers of standard frames -/

section CommRing

variable {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (R n m) in
/-- Over a commutative ring, the affine group is the stabilizer of the matrix
$`\begin{pmatrix} 0 \\ 1 \end{pmatrix}` for the action of {lean}`GL (n ⊕ m) R` on rectangular
matrices by left multiplication. -/
theorem affineGroup_eq_stabilizer :
    affineGroup R n m =
      MulAction.stabilizer (GL (n ⊕ m) R) (fromRows (0 : Matrix n m R) (1 : Matrix m m R)) := by
  ext M
  rw [MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def,
    mem_affineGroup_iff_mul_fromRows]

/-- For an equivalence $`e : \iota \simeq n \oplus m`, reindexing along {lean}`e` carries the
stabilizer in {lean}`GL ι R` of the standard basis columns $`e^{-1}(\operatorname{inr}(j))`,
$`j : m`, onto the affine group $`A_{n,m}(R)`. -/
theorem map_stabilizer_eq_affineGroup (e : ι ≃ n ⊕ m) :
    (MulAction.stabilizer (GL ι R) ((1 : Matrix ι ι R).submatrix id (e.symm ∘ Sum.inr))).map
        (e.reindexGL R).toMonoidHom =
      affineGroup R n m := by
  ext M
  rw [Subgroup.mem_map_equiv, mem_affineGroup_iff_mul_fromRows,
    ← fromRows_zero_one_submatrix_equiv e]
  simp [MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def, submatrix_mul_equiv,
    (submatrix_injective e.surjective Function.surjective_id).eq_iff]

/-- For an equivalence $`e : \iota \simeq n \oplus m`, the stabilizer in {lean}`GL ι R` of the
standard basis columns $`e^{-1}(\operatorname{inr}(j))`, $`j : m`, is isomorphic to the affine group
$`A_{n,m}(R)`, by reindexing along {lean}`e`. -/
def stabilizerEquivAffineGroup (e : ι ≃ n ⊕ m) :
    MulAction.stabilizer (GL ι R) ((1 : Matrix ι ι R).submatrix id (e.symm ∘ Sum.inr)) ≃*
      affineGroup R n m :=
  ((e.reindexGL R).subgroupMap _).trans (MulEquiv.subgroupCongr (map_stabilizer_eq_affineGroup e))

/-- The isomorphism of the stabilizer with the affine group is reindexing along {lean}`e`. -/
@[simp]
theorem coe_stabilizerEquivAffineGroup_apply (e : ι ≃ n ⊕ m)
    (M : MulAction.stabilizer (GL ι R) ((1 : Matrix ι ι R).submatrix id (e.symm ∘ Sum.inr))) :
    (stabilizerEquivAffineGroup e M : GL (n ⊕ m) R) = e.reindexGL R M :=
  (rfl)

/-- The inverse of the isomorphism of the stabilizer with the affine group is reindexing along
{lean}`e.symm`. -/
@[simp]
theorem coe_stabilizerEquivAffineGroup_symm_apply (e : ι ≃ n ⊕ m) (M : affineGroup R n m) :
    ((stabilizerEquivAffineGroup e).symm M : GL ι R) = e.symm.reindexGL R M := by
  rw [← Equiv.reindexGL_symm, MulEquiv.eq_symm_apply, ← coe_stabilizerEquivAffineGroup_apply,
    MulEquiv.apply_symm_apply]

variable (R) in
/-- The stabilizer in {lean}`GL (Fin n) R` of the first {lean}`r` standard basis vectors
$`(e_1, \ldots, e_r)`, the frame given by the $`n \times r` matrix
$`\begin{pmatrix} 1 \\ 0 \end{pmatrix}`, is isomorphic to the affine group $`A_{n-r,r}(R)`, by
reindexing along {name}`TauCeti.finSubSumEquiv`. -/
def stabilizerCastLEEquivAffineGroup {r n : ℕ} (h : r ≤ n) :
    MulAction.stabilizer (GL (Fin n) R) ((1 : Matrix (Fin n) (Fin n) R).submatrix id
      (Fin.castLE h)) ≃* affineGroup R (Fin (n - r)) (Fin r) :=
  (MulEquiv.subgroupCongr (by simp [Function.comp_def])).trans
    (stabilizerEquivAffineGroup (finSubSumEquiv h))

/-- The isomorphism of the stabilizer of $`(e_1, \ldots, e_r)` with $`A_{n-r,r}(R)` is reindexing
along {name}`TauCeti.finSubSumEquiv`. -/
@[simp]
theorem coe_stabilizerCastLEEquivAffineGroup_apply {r n : ℕ} (h : r ≤ n)
    (M : MulAction.stabilizer (GL (Fin n) R) ((1 : Matrix (Fin n) (Fin n) R).submatrix id
      (Fin.castLE h))) :
    (stabilizerCastLEEquivAffineGroup R h M : GL (Fin (n - r) ⊕ Fin r) R) =
      (finSubSumEquiv h).reindexGL R M :=
  (rfl)

/-- The inverse of the isomorphism of the stabilizer of $`(e_1, \ldots, e_r)` with $`A_{n-r,r}(R)`
is reindexing along the inverse of {name}`TauCeti.finSubSumEquiv`. -/
@[simp]
theorem coe_stabilizerCastLEEquivAffineGroup_symm_apply {r n : ℕ} (h : r ≤ n)
    (M : affineGroup R (Fin (n - r)) (Fin r)) :
    ((stabilizerCastLEEquivAffineGroup R h).symm M : GL (Fin n) R) =
      (finSubSumEquiv h).symm.reindexGL R M := by
  rw [← Equiv.reindexGL_symm, MulEquiv.eq_symm_apply, ← coe_stabilizerCastLEEquivAffineGroup_apply,
    MulEquiv.apply_symm_apply]

end CommRing

end TauCeti
