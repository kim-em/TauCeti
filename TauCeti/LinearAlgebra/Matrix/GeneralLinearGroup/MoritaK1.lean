/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Composition
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1

import TauCeti.Data.Matrix.Composition
import TauCeti.Logic.Equiv.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Morita invariance of $`\operatorname{GL}_{\infty}` and of algebraic $`K_1`

An $`m \times m` matrix whose entries are $`\iota \times \iota` matrices over a ring $`R` is the
same as an $`(m \times \iota) \times (m \times \iota)` matrix over $`R`: Mathlib's
{name}`Matrix.compRingEquiv` flattens the blocks. On invertible matrices this is the group
isomorphism {forward}`TauCeti.compGL`,
$`\operatorname{GL}_m(M_\iota(R)) \simeq_{*} \operatorname{GL}_{m \times \iota}(R)`.

Flattening identifies the elementary subgroups as soon as $`m` has two distinct indices. An
elementary matrix $`e_{ij}(X)` over $`M_\iota(R)` flattens to the product of the elementary matrices
$`e_{(i,a)(j,b)}(X(a, b))` over $`R`. Conversely an elementary matrix of $`R` between two different
block rows $`i \ne j` is the flattening of $`e_{ij}(r E_{ab})`. One inside the block $`i`,
$`e_{(i,a)(i,b)}(r)` with $`a \ne b`, is not of this form, but for a second block index $`k` it is
the flattening of the commutator $`[e_{ik}(r E_{ab}), e_{ki}(E_{bb})]`, because
$`E_{bb} \cdot r E_{ab} = 0`. With a single block index there is no room for this commutator: for
$`R \ne 0`, $`E_1(M_2(R))` is trivial while $`E_2(R)` is not.

Flattening $`k \times k` block matrices to {forward_lean}`Fin (k * n)`, where $`n` is the number of
elements of $`\iota`, is compatible with the stabilizations $`u \mapsto u \oplus 1`, so it induces a
homomorphism $`\operatorname{GL}_{\infty}(M_\iota(R)) \to \operatorname{GL}_{\infty}(R)` of stable
general linear groups. For nonempty $`\iota` it is an isomorphism, because flattening is bijective
at each finite size and every stage is dominated by a stage $`k \cdot n`. Passing to abelianizations
gives the *Morita invariance of $`K_1`*:

  $`K_1(M_n(R)) \simeq_{*} K_1(R)` for $`n \ge 1`,

{forward}`TauCeti.AlgebraicK1.matrixEquiv`, natural in ring homomorphisms from $`R` to $`S`. It
sends the class of an invertible block matrix indexed by any finite type to the class of its
flattening. In particular, an invertible matrix $`u` over $`R` is a unit of $`M_\iota(R)`, a
$`1 \times 1` matrix, and the class of this unit goes to $`[u]`. So a unit $`a` of $`R` corresponds
to the matrix-ring unit $`\operatorname{diag}(a, 1, \ldots, 1)`, while the scalar unit $`a \cdot 1`
goes to $`n [a]`. For $`\iota` empty, $`M_\iota(R)` is the zero ring and the statement fails, as
$`K_1(\mathbb{Z}) = \{\pm 1\}` is not trivial. The isomorphism of $`\operatorname{GL}_{\infty}` also
gives the Morita invariance of the Steinberg group and of $`K_2`
({module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Morita`).

## Main definitions

* {forward}`TauCeti.compGL`: block flattening
  $`\operatorname{GL}_m(\operatorname{Matrix}(\iota, \iota, R)) \simeq_{*} \operatorname{GL}_{m \times \iota}(R)`.
* {forward}`TauCeti.flattenGL`: block flattening
  $`\operatorname{GL}_{\operatorname{Fin}(k)}(\operatorname{Matrix}(\iota, \iota, R)) \simeq_{*} \operatorname{GL}_{\operatorname{Fin}(k \cdot n)}(R)`,
  with $`n = |\iota|` ({name}`Fintype.card`), compatible with stabilization.
* {forward}`TauCeti.StableGeneralLinearGroup.matrixEquiv`: the Morita isomorphism
  $`\operatorname{GL}_{\infty}(\operatorname{Matrix}(\iota, \iota, R)) \simeq_{*} \operatorname{GL}_{\infty}(R)`
  for nonempty $`\iota`.
* {forward}`TauCeti.AlgebraicK1.matrixEquiv`: the Morita isomorphism
  $`K_1(\operatorname{Matrix}(\iota, \iota, R)) \simeq_{*} K_1(R)` for nonempty $`\iota`.

## Main results

* {forward}`TauCeti.map_compGL_elementarySubgroup`: flattening maps
  $`E(m, \operatorname{Matrix}(\iota, \iota, R))` onto $`E (m \times \iota) R` when $`m` has two
  distinct elements.
* {forward}`TauCeti.flattenGL_stabilizeGL`: flattening commutes with stabilization.
* {forward}`TauCeti.StableGeneralLinearGroup.matrixEquiv_of`,
  {forward}`TauCeti.StableGeneralLinearGroup.matrixEquiv_symm_of`: the Morita isomorphism of
  $`\operatorname{GL}_{\infty}` and its inverse on images of invertible matrices.
* {forward}`TauCeti.AlgebraicK1.matrixEquiv_mk`, {forward}`TauCeti.AlgebraicK1.matrixEquiv_symm_mk`:
  the Morita isomorphism and its inverse on classes of invertible matrices.
* {forward}`TauCeti.compGL_reindexGL`, {forward}`TauCeti.AlgebraicK1.matrixEquiv_mkOfFintype`,
  {forward}`TauCeti.AlgebraicK1.matrixEquiv_symm_mkOfFintype`: flattening commutes with relabelling
  the blocks, and the Morita isomorphism and its inverse on classes of block matrices indexed by an
  arbitrary finite type.
* {forward}`TauCeti.AlgebraicK1.matrixEquiv_ofUnits`,
  {forward}`TauCeti.AlgebraicK1.matrixEquiv_symm_ofUnits`: the Morita isomorphism on classes of
  units of the matrix ring, and its inverse on classes of units of $`R`.
* {forward}`TauCeti.StableGeneralLinearGroup.map_matrixEquiv`,
  {forward}`TauCeti.AlgebraicK1.map_matrixEquiv`: naturality in ring homomorphisms.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §1 (Morita invariance of $`K_1`).
-/

public section

noncomputable section

open Matrix

open scoped commutatorElement

namespace TauCeti

/-! ## Flattening block matrices -/

section Flatten

variable (m ι R : Type*) [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι] [Semiring R]

/-- *Block flattening* of invertible matrices: an invertible $`m \times m` matrix with entries in
the $`\iota \times \iota` matrices over {lean}`R` is an invertible
$`(m \times \iota) \times (m \times \iota)` matrix over {lean}`R`, through
{name}`Matrix.compRingEquiv`. -/
def compGL : GL m (Matrix ι ι R) ≃* GL (m × ι) R :=
  Units.mapEquiv (compRingEquiv m ι R).toMulEquiv

variable {m ι R}

/-- The flattening of an invertible block matrix is {name}`Matrix.comp` of its underlying matrix. -/
@[simp]
theorem coe_compGL (u : GL m (Matrix ι ι R)) :
    (compGL m ι R u : Matrix (m × ι) (m × ι) R) = comp m m ι ι R u :=
  (rfl)

/-- The inverse of flattening is {name}`Matrix.comp` read backwards. -/
@[simp]
theorem coe_compGL_symm (u : GL (m × ι) R) :
    ((compGL m ι R).symm u : Matrix m m (Matrix ι ι R)) = (comp m m ι ι R).symm u :=
  (rfl)

/-- Flattening commutes with relabelling the blocks: relabelling the block indices of {lean}`u`
along $`e : m \simeq m'` and flattening gives the flattening of {lean}`u`, relabelled along
{lean}`e` on the block coordinate. -/
theorem compGL_reindexGL {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m ≃ m')
    (u : GL m (Matrix ι ι R)) :
    compGL m' ι R (e.reindexGL _ u) =
      (e.prodCongr (Equiv.refl ι)).reindexGL R (compGL m ι R u) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

variable (ι R) in
/-- *Block flattening at a finite stage*: an invertible $`k \times k` matrix with entries in the
$`\iota \times \iota` matrices over {lean}`R` is an invertible matrix of size $`k \cdot n` over
{lean}`R`, where $`n` is the number of elements of {lean}`ι`. The block index $`i` and the entry
index $`a` go to the index $`e(a) + n \cdot i`, for the enumeration $`e` =
{lean}`Fintype.equivFin ι`, so the first $`k \cdot n` indices of a larger stage are those of the
first {lean}`k` blocks. -/
def flattenGL (k : ℕ) : GL (Fin k) (Matrix ι ι R) ≃* GL (Fin (k * Fintype.card ι)) R :=
  (compGL (Fin k) ι R).trans
    ((((Equiv.refl (Fin k)).prodCongr (Fintype.equivFin ι)).trans finProdFinEquiv).reindexGL R)

/-- The entries of a flattened block matrix: the entry of the block $`(i, j)` at $`(a, b)` sits at
the indices $`e(a) + n \cdot i` and $`e(b) + n \cdot j`. -/
@[simp]
theorem flattenGL_apply_finProdFinEquiv {k : ℕ} (u : GL (Fin k) (Matrix ι ι R)) (i j : Fin k)
    (a b : ι) :
    (flattenGL ι R k u : Matrix (Fin (k * Fintype.card ι)) (Fin (k * Fintype.card ι)) R)
        (finProdFinEquiv (i, Fintype.equivFin ι a)) (finProdFinEquiv (j, Fintype.equivFin ι b)) =
      (u : Matrix (Fin k) (Fin k) (Matrix ι ι R)) i j a b := by
  simp [flattenGL]

/-- The blocks of the inverse flattening: the entry at $`(a, b)` of the block $`(i, j)` is the entry
at the indices $`e(a) + n \cdot i` and $`e(b) + n \cdot j`. -/
@[simp]
theorem flattenGL_symm_apply {k : ℕ} (u : GL (Fin (k * Fintype.card ι)) R) (i j : Fin k)
    (a b : ι) :
    ((flattenGL ι R k).symm u : Matrix (Fin k) (Fin k) (Matrix ι ι R)) i j a b =
      (u : Matrix (Fin (k * Fintype.card ι)) (Fin (k * Fintype.card ι)) R)
        (finProdFinEquiv (i, Fintype.equivFin ι a))
        (finProdFinEquiv (j, Fintype.equivFin ι b)) := by
  rw [← flattenGL_apply_finProdFinEquiv, MulEquiv.apply_symm_apply]

/-- Flattening commutes with applying a ring homomorphism to the entries. -/
theorem unitsMap_mapMatrix_flattenGL {S : Type*} [Semiring S] (f : R →+* S) {k : ℕ}
    (u : GL (Fin k) (Matrix ι ι R)) :
    Units.map (f.mapMatrix (m := Fin (k * Fintype.card ι))).toMonoidHom (flattenGL ι R k u) =
      flattenGL ι S k (Units.map (f.mapMatrix.mapMatrix (m := Fin k)).toMonoidHom u) := by
  ext p q
  simp [flattenGL]

end Flatten

/-! ## Elementary matrices and stabilization -/

section Elementary

variable {m ι R : Type*} [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι] [Ring R]

/-- The flattening of the elementary matrix $`e_{ij}(r E_{ab})` over {lean}`Matrix ι ι R` is the
elementary matrix $`e_{(i,a)(j,b)}(r)` over {lean}`R`. -/
@[simp]
theorem compGL_transvectionUnit_single {i j : m} (hij : i ≠ j) (a b : ι) (r : R) :
    compGL m ι R (transvectionUnit hij (single a b r)) =
      transvectionUnit (fun h ↦ hij (congrArg Prod.fst h) : (i, a) ≠ (j, b)) r := by
  ext : 1
  rw [coe_compGL, coe_transvectionUnit_eq_one_add_single, coe_transvectionUnit_eq_one_add_single,
    Matrix.comp_one_add_single_single]

/-- Flattening carries elementary matrices over {lean}`Matrix ι ι R` to elementary matrices over
{lean}`R`: $`e_{ij}(X)` flattens to the product of the elementary matrices
$`e_{(i,a)(j,b)}(X(a, b))`. -/
theorem map_compGL_elementarySubgroup_le :
    (elementarySubgroup m (Matrix ι ι R)).map (compGL m ι R).toMonoidHom ≤
      elementarySubgroup (m × ι) R := by
  refine Subgroup.map_le_iff_le_comap.2 (elementarySubgroup_le_iff.2 fun i j hij X ↦ ?_)
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    rw [transvectionUnit_add]
    exact mul_mem hX hY
  | h_std_basis a b r =>
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, compGL_transvectionUnit_single]
    exact transvectionUnit_mem_elementarySubgroup _ _

/-- With two distinct block indices, every elementary matrix over {lean}`R` of size
$`m \times \iota` is the flattening of an elementary matrix over {lean}`Matrix ι ι R`. -/
theorem elementarySubgroup_le_map_compGL [Nontrivial m] :
    elementarySubgroup (m × ι) R ≤
      (elementarySubgroup m (Matrix ι ι R)).map (compGL m ι R).toMonoidHom := by
  refine elementarySubgroup_le_iff.2 fun ⟨i, a⟩ ⟨j, b⟩ hp r ↦ ?_
  rw [Subgroup.mem_map_equiv]
  rcases eq_or_ne i j with rfl | hij
  · have hab : a ≠ b := fun h ↦ hp (h ▸ rfl)
    obtain ⟨k, hki⟩ := exists_ne i
    have hik := hki.symm
    have h₁ := transvectionUnit_mem_elementarySubgroup hik (single a b r)
    have h₂ := transvectionUnit_mem_elementarySubgroup hik.symm (single b b (1 : R))
    have hmem : ⁅transvectionUnit hik (single a b r), transvectionUnit hik.symm (single b b 1)⁆ ∈
        elementarySubgroup m (Matrix ι ι R) := by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem h₁ h₂) (inv_mem h₁)) (inv_mem h₂)
    convert hmem using 1
    rw [MulEquiv.symm_apply_eq]
    ext : 1
    rw [coe_compGL, coe_commutatorElement_transvectionUnit_of_mul_eq_zero hik (by simp [hab.symm]),
      single_mul_single_same, mul_one, Matrix.comp_one_add_single_single,
      coe_transvectionUnit_eq_one_add_single]
  · convert transvectionUnit_mem_elementarySubgroup hij (single a b r) using 1
    rw [MulEquiv.symm_apply_eq, compGL_transvectionUnit_single]

/-- *Flattening identifies the elementary subgroups*: when {lean}`m` has two distinct elements, the
flattening of $`E(m, \operatorname{Matrix}(\iota, \iota, R))` is $`E (m \times \iota) R`. -/
theorem map_compGL_elementarySubgroup [Nontrivial m] :
    (elementarySubgroup m (Matrix ι ι R)).map (compGL m ι R).toMonoidHom =
      elementarySubgroup (m × ι) R :=
  le_antisymm map_compGL_elementarySubgroup_le elementarySubgroup_le_map_compGL

/-- With two distinct block indices, an invertible block matrix is elementary exactly when its
flattening is. -/
@[simp]
theorem compGL_mem_elementarySubgroup_iff [Nontrivial m] {u : GL m (Matrix ι ι R)} :
    compGL m ι R u ∈ elementarySubgroup (m × ι) R ↔ u ∈ elementarySubgroup m (Matrix ι ι R) := by
  rw [← map_compGL_elementarySubgroup, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

/-- With at least two blocks, an invertible block matrix is elementary exactly when its flattening
is. -/
@[simp]
theorem flattenGL_mem_elementarySubgroup_iff {k : ℕ} (hk : 2 ≤ k) {u : GL (Fin k) (Matrix ι ι R)} :
    flattenGL ι R k u ∈ elementarySubgroup (Fin (k * Fintype.card ι)) R ↔
      u ∈ elementarySubgroup (Fin k) (Matrix ι ι R) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  rw [flattenGL, MulEquiv.trans_apply, Equiv.reindexGL_mem_elementarySubgroup_iff,
    compGL_mem_elementarySubgroup_iff]

/-- *Flattening commutes with stabilization*: flattening $`u \oplus 1` is stabilizing the
flattening of {lean}`u`. -/
theorem flattenGL_stabilizeGL {k l : ℕ} (h : k ≤ l) (u : GL (Fin k) (Matrix ι ι R)) :
    flattenGL ι R l (stabilizeGL (Matrix ι ι R) h u) =
      stabilizeGL R (Nat.mul_le_mul_right _ h) (flattenGL ι R k u) := by
  ext p q
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, d⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨a, rfl⟩ := (Fintype.equivFin ι).surjective c
  obtain ⟨b, rfl⟩ := (Fintype.equivFin ι).surjective d
  rw [flattenGL_apply_finProdFinEquiv, coe_stabilizeGL_apply, coe_stabilizeGL_apply]
  split_ifs with h₁ h₂ h₂
  · rw [mk_finProdFinEquiv _ h₁.1, mk_finProdFinEquiv _ h₁.2, flattenGL_apply_finProdFinEquiv]
  · exact absurd ⟨(finProdFinEquiv_lt_mul_iff _ _).2 h₁.1,
      (finProdFinEquiv_lt_mul_iff _ _).2 h₁.2⟩ h₂
  · exact absurd ⟨(finProdFinEquiv_lt_mul_iff _ _).1 h₂.1,
      (finProdFinEquiv_lt_mul_iff _ _).1 h₂.2⟩ h₁
  · rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne a b with rfl | hab
      · simp
      · rw [one_apply_eq, one_apply_ne hab, one_apply_ne (by simpa using hab)]
    · simp [hij]

end Elementary

/-! ## Morita invariance of $`\operatorname{GL}_{\infty}` -/

namespace StableGeneralLinearGroup

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (R ι) in
/-- Flattening block matrices induces a homomorphism from
$`\operatorname{GL}_{\infty}(\operatorname{Matrix}(\iota, \iota, R))` to
$`\operatorname{GL}_{\infty}(R)`. -/
private def flattenHom : StableGeneralLinearGroup (Matrix ι ι R) →* StableGeneralLinearGroup R :=
  lift (fun k ↦ (of R (k * Fintype.card ι)).comp (flattenGL ι R k).toMonoidHom)
    fun _ _ h u ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, flattenGL_stabilizeGL,
        of_stabilizeGL]

private theorem flattenHom_of (k : ℕ) (u : GL (Fin k) (Matrix ι ι R)) :
    flattenHom R ι (of _ k u) = of R (k * Fintype.card ι) (flattenGL ι R k u) :=
  lift_of ..

/-- Flattening is injective on $`\operatorname{GL}_{\infty}`, since it is injective at each finite
stage. -/
private theorem flattenHom_injective : Function.Injective (flattenHom R ι) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨k, u, rfl⟩ := exists_of x
  rw [flattenHom_of, (of_injective _).eq_iff' (map_one _), MulEquiv.map_eq_one_iff] at hx
  rw [hx, map_one]

/-- Flattening is surjective on $`\operatorname{GL}_{\infty}`: every element of
$`\operatorname{GL}_{\infty}(R)` is represented at a stage $`k \cdot n`, where flattening is
bijective. -/
private theorem flattenHom_surjective [Nonempty ι] : Function.Surjective (flattenHom R ι) := by
  intro x
  obtain ⟨k, u, rfl⟩ := exists_of x
  have hk : k ≤ k * Fintype.card ι := Nat.le_mul_of_pos_right _ Fintype.card_pos
  exact ⟨of _ k ((flattenGL ι R k).symm (stabilizeGL R hk u)), by
    rw [flattenHom_of, MulEquiv.apply_symm_apply, of_stabilizeGL]⟩

variable (R ι) [Nonempty ι]

/-- *Morita invariance of the stable general linear group*: for a nonempty finite index type
{lean}`ι`, flattening block matrices is an isomorphism
$`\operatorname{GL}_{\infty}(\operatorname{Matrix}(\iota, \iota, R)) \simeq_{*} \operatorname{GL}_{\infty}(R)`.
-/
def matrixEquiv : StableGeneralLinearGroup (Matrix ι ι R) ≃* StableGeneralLinearGroup R :=
  MulEquiv.ofBijective (flattenHom R ι) ⟨flattenHom_injective, flattenHom_surjective⟩

variable {R ι}

/-- The Morita isomorphism of $`\operatorname{GL}_{\infty}` sends the image of an invertible
$`k \times k` block matrix to the image of its flattening, of size $`k \cdot n`. -/
@[simp]
theorem matrixEquiv_of (k : ℕ) (u : GL (Fin k) (Matrix ι ι R)) :
    matrixEquiv R ι (of _ k u) = of R (k * Fintype.card ι) (flattenGL ι R k u) :=
  flattenHom_of k u

/-- The inverse Morita isomorphism of $`\operatorname{GL}_{\infty}` sends the image of an invertible
matrix of size $`k \cdot n` to the image of the $`k \times k` block matrix with the same entries. -/
@[simp]
theorem matrixEquiv_symm_of (k : ℕ) (u : GL (Fin (k * Fintype.card ι)) R) :
    (matrixEquiv R ι).symm (of R (k * Fintype.card ι) u) = of _ k ((flattenGL ι R k).symm u) := by
  rw [MulEquiv.symm_apply_eq, matrixEquiv_of, MulEquiv.apply_symm_apply]

/-- The Morita isomorphism of $`\operatorname{GL}_{\infty}` is natural in ring homomorphisms
{lean}`f : R →+* S`: it intertwines $`\operatorname{GL}_{\infty}(f)` with
$`\operatorname{GL}_{\infty}` of {lean}`f` applied to the entries of $`\iota \times \iota` matrices.
-/
theorem map_matrixEquiv {S : Type*} [Ring S] (f : R →+* S)
    (x : StableGeneralLinearGroup (Matrix ι ι R)) :
    map f (matrixEquiv R ι x) = matrixEquiv S ι (map f.mapMatrix x) := by
  obtain ⟨k, u, rfl⟩ := exists_of x
  rw [matrixEquiv_of, map_of, map_of, matrixEquiv_of, unitsMap_mapMatrix_flattenGL]

end StableGeneralLinearGroup

/-! ## Morita invariance of $`K_1` -/

namespace AlgebraicK1

variable (R : Type*) [Ring R] (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- *Morita invariance of algebraic $`K_1`*: for a nonempty finite index type {lean}`ι`, flattening
block matrices is an isomorphism $`K_1(\operatorname{Matrix}(\iota, \iota, R)) \simeq_{*} K_1(R)`.
It is induced on abelianizations by the Morita isomorphism
{name}`TauCeti.StableGeneralLinearGroup.matrixEquiv` of $`\operatorname{GL}_{\infty}`. -/
def matrixEquiv : AlgebraicK1 (Matrix ι ι R) ≃* AlgebraicK1 R :=
  (StableGeneralLinearGroup.matrixEquiv R ι).abelianizationCongr

variable {R ι}

/-- The Morita isomorphism sends the class of an invertible $`k \times k` block matrix to the class
of its flattening, of size $`k \cdot n`. -/
@[simp]
theorem matrixEquiv_mk (k : ℕ) (u : GL (Fin k) (Matrix ι ι R)) :
    matrixEquiv R ι (mk _ k u) = mk R (k * Fintype.card ι) (flattenGL ι R k u) := by
  rw [mk_apply, mk_apply, matrixEquiv, Group.abelianizationCongr_of,
    StableGeneralLinearGroup.matrixEquiv_of]

/-- The inverse Morita isomorphism sends the class of an invertible matrix of size $`k \cdot n` to
the class of the $`k \times k` block matrix with the same entries. -/
@[simp]
theorem matrixEquiv_symm_mk (k : ℕ) (u : GL (Fin (k * Fintype.card ι)) R) :
    (matrixEquiv R ι).symm (mk R (k * Fintype.card ι) u) = mk _ k ((flattenGL ι R k).symm u) := by
  rw [MulEquiv.symm_apply_eq, matrixEquiv_mk, MulEquiv.apply_symm_apply]

/-- The Morita isomorphism sends the class of an invertible block matrix indexed by an arbitrary
finite type {lean}`m` to the class of its flattening, indexed by $`m \times \iota`. -/
@[simp]
theorem matrixEquiv_mkOfFintype {m : Type*} [Fintype m] [DecidableEq m]
    (u : GL m (Matrix ι ι R)) :
    matrixEquiv R ι (mkOfFintype _ m u) = mkOfFintype R (m × ι) (compGL m ι R u) := by
  rw [mkOfFintype_eq_mk_reindexGL (Fintype.equivFin m), matrixEquiv_mk, flattenGL,
    MulEquiv.trans_apply, mk_reindexGL_eq_mkOfFintype, compGL_reindexGL, mkOfFintype_reindexGL]

/-- The inverse Morita isomorphism sends the class of an invertible matrix indexed by
$`m \times \iota`, for an arbitrary finite type {lean}`m`, to the class of the $`m \times m` block
matrix with the same entries. -/
@[simp]
theorem matrixEquiv_symm_mkOfFintype {m : Type*} [Fintype m] [DecidableEq m]
    (u : GL (m × ι) R) :
    (matrixEquiv R ι).symm (mkOfFintype R (m × ι) u) = mkOfFintype _ m ((compGL m ι R).symm u) := by
  rw [MulEquiv.symm_apply_eq, matrixEquiv_mkOfFintype, MulEquiv.apply_symm_apply]

/-- *The size-one normalization of the Morita isomorphism*: an invertible matrix {lean}`u` over
{lean}`R` indexed by {lean}`ι` is a unit of the matrix ring {lean}`Matrix ι ι R`, and the Morita
isomorphism sends the class of this unit, as a $`1 \times 1` matrix over {lean}`Matrix ι ι R`, to
the class of {lean}`u` over {lean}`R`.

For instance, for a unit $`a` of {lean}`R`, the unit $`\operatorname{diag}(a, 1, \ldots, 1)` of
{lean}`Matrix ι ι R` goes to $`[a]`, while the scalar unit $`a \cdot 1` goes to $`[a]^n`, $`n` the
number of elements of {lean}`ι`, by {name}`TauCeti.AlgebraicK1.mkOfFintype_diagGL` and
{name}`TauCeti.AlgebraicK1.mkOfFintype_scalar`. -/
@[simp]
theorem matrixEquiv_ofUnits (u : GL ι R) : matrixEquiv R ι (ofUnits _ u) = mkOfFintype R ι u := by
  have hscalar : ofUnits _ u = mkOfFintype _ Unit (GeneralLinearGroup.scalar Unit u) := by simp
  -- flattening a `1 × 1` block matrix only relabels `Unit × ι` as `ι`
  have hflat : compGL Unit ι R (GeneralLinearGroup.scalar Unit u) =
      (Equiv.punitProd ι).symm.reindexGL R u := by
    ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    simp
  rw [hscalar, matrixEquiv_mkOfFintype, hflat, mkOfFintype_reindexGL]

/-- *The inverse size-one normalization*: the inverse Morita isomorphism sends the class of a unit
{lean}`a` of {lean}`R` to the class of the unit $`\operatorname{diag}(1, \ldots, a, \ldots, 1)` of
the matrix ring {lean}`Matrix ι ι R`, with {lean}`a` in any one diagonal position {lean}`i`. -/
theorem matrixEquiv_symm_ofUnits (i : ι) (a : Rˣ) :
    (matrixEquiv R ι).symm (ofUnits R a) = ofUnits _ (GeneralLinearGroup.diagonal (Pi.mulSingle
        i a)) := by
  rw [MulEquiv.symm_apply_eq, matrixEquiv_ofUnits, mkOfFintype_diagGL]
  simp [Pi.mulSingle_apply, apply_ite]

/-- The Morita isomorphism is natural in ring homomorphisms {lean}`f : R →+* S`: it intertwines
$`K_1(f)` with $`K_1` of {lean}`f` applied to the entries of $`\iota \times \iota` matrices. -/
theorem map_matrixEquiv {S : Type*} [Ring S] (f : R →+* S) (x : AlgebraicK1 (Matrix ι ι R)) :
    map f (matrixEquiv R ι x) = matrixEquiv S ι (map f.mapMatrix x) := by
  obtain ⟨k, u, rfl⟩ := exists_mk x
  rw [matrixEquiv_mk, map_mk, map_mk, matrixEquiv_mk, unitsMap_mapMatrix_flattenGL]

end AlgebraicK1

end TauCeti
