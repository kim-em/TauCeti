/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.LinearAlgebra.Matrix.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The centralizer of $`\operatorname{diag}(1, -1, \ldots, -1)` in a special orthogonal group

An orthogonal matrix $`B` of size $`m` has determinant $`\det B` with $`(\det B)^2 = 1`, so the
block-diagonal matrix $`\operatorname{diag}(\det B, B)` of size $`m + 1`, with $`\det B` in the
corner indexed by $`0`, is special orthogonal. This gives an injective group morphism
$`O(m) \to_{*} \operatorname{SO}(m + 1)`, $`B \mapsto \operatorname{diag}(\det B, B)`
({forward}`Matrix.SpecialOrthogonalGroup.detBlockSucc`), over any commutative ring.

Its image consists of the special orthogonal matrices whose column $`0` vanishes below the corner
({forward}`Matrix.SpecialOrthogonalGroup.mem_range_detBlockSucc_iff`): such a matrix is
$`\operatorname{diag}(c, B)` with $`B` orthogonal, and $`c \det B = 1` together with
$`(\det B)^2 = 1` forces $`c = \det B`. When two is a non-zero-divisor, these are exactly the
matrices commuting with $`D = \operatorname{diag}(1, -1, \ldots, -1)`
({name}`TauCeti.commute_diagonal_cons_one_neg_one_iff`): an entry $`A_{ij}` commutes past $`D`
exactly when $`D_{ii} = D_{jj}` or $`A_{ij} = 0`. So whenever $`D` is special orthogonal, as for
$`m` even, its centralizer in $`\operatorname{SO}(m + 1)` is a copy of $`O(m)`
({forward}`Matrix.SpecialOrthogonalGroup.range_detBlockSucc_eq_centralizer`,
{forward}`Matrix.SpecialOrthogonalGroup.centralizerMulEquiv`).

For $`m = 2` this is the centralizer of the rotation $`u = \operatorname{diag}(1, -1, -1)` by the
angle $`\pi` in $`\operatorname{SO}(3)`: it is $`O(2)`, which is disconnected over $`\mathbb{R}`.
So, unlike the stabilizers of elements of the Lie algebra of a compact connected Lie group,
centralizers of group elements need not be connected; the topological statements are in
{module -checked}`TauCeti.Topology.Algebra.OrthogonalGroup`.

## Main definitions

* {forward}`Matrix.SpecialOrthogonalGroup.detBlockSucc`: the embedding
  $`B \mapsto \operatorname{diag}(\det B, B)` of $`O(m)` in $`\operatorname{SO}(m + 1)`.
* {forward}`Matrix.SpecialOrthogonalGroup.centralizerMulEquiv`: the centralizer of
  $`\operatorname{diag}(1, -1, \ldots, -1)` in $`\operatorname{SO}(m + 1)` is isomorphic to $`O(m)`.

## Main results

* {forward}`Matrix.SpecialOrthogonalGroup.mem_range_detBlockSucc_iff`: the image of
  {forward (full := Matrix.SpecialOrthogonalGroup.detBlockSucc)}`detBlockSucc` is the set of special
  orthogonal matrices whose column $`0` vanishes below the corner.
* {forward}`Matrix.SpecialOrthogonalGroup.range_detBlockSucc_eq_centralizer`: the image of
  {forward (full := Matrix.SpecialOrthogonalGroup.detBlockSucc)}`detBlockSucc` is the centralizer of
  $`\operatorname{diag}(1, -1, \ldots, -1)`.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 2 (centralizers of tori and of elements).
-/

public section

open Fin

namespace Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

namespace SpecialOrthogonalGroup

attribute [local instance] starRingOfComm

variable (R m) in
/-- The *embedding* $`B \mapsto \operatorname{diag}(\det B, B)` of the orthogonal group $`O(m)` in
the special orthogonal group $`\operatorname{SO}(m + 1)`: the determinant of $`B` occupies the
corner indexed by $`0`, and $`B` the indices {name}`Fin.succ`. It is
{name}`Matrix.UnitaryGroup.prodBlockSucc` applied to $`(\det B, B)`, for the trivial star. -/
def detBlockSucc : orthogonalGroup (Fin m) R →* specialOrthogonalGroup (Fin (m + 1)) R :=
  (((unitaryGroup (Fin (m + 1)) R).subtype.comp ((UnitaryGroup.prodBlockSucc R m).comp
    (UnitaryGroup.detUnitary.prod (MonoidHom.id _)))).codRestrict _ fun B ↦
      mem_specialOrthogonalGroup_iff.2
        ⟨(UnitaryGroup.prodBlockSucc R m (UnitaryGroup.detUnitary B, B)).property, by
          simpa using TauCeti.det_mul_self_of_mem_orthogonalGroup B.property⟩)

/-- The matrix $`\operatorname{diag}(\det B, B)` is {name}`Matrix.UnitaryGroup.prodBlockSucc`
applied to $`(\det B, B)`. -/
theorem coe_detBlockSucc_eq_prodBlockSucc (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      UnitaryGroup.prodBlockSucc R m (UnitaryGroup.detUnitary B, B) :=
  (rfl)

theorem coe_detBlockSucc (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      reindex (finSumFinEquiv.trans (finCongr (add_comm 1 m)))
        (finSumFinEquiv.trans (finCongr (add_comm 1 m)))
        (fromBlocks (diagonal fun _ ↦ (B : Matrix (Fin m) (Fin m) R).det) 0 0
          (B : Matrix (Fin m) (Fin m) R)) := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.coe_prodBlockSucc,
    UnitaryGroup.coe_detUnitary]

@[simp]
theorem detBlockSucc_apply_zero_zero (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 0 =
      (B : Matrix (Fin m) (Fin m) R).det := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_zero_zero]
  exact UnitaryGroup.coe_detUnitary B

@[simp]
theorem detBlockSucc_apply_zero_succ (B : orthogonalGroup (Fin m) R) (j : Fin m) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 j.succ = 0 := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_zero_succ]

@[simp]
theorem detBlockSucc_apply_succ_zero (B : orthogonalGroup (Fin m) R) (i : Fin m) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 = 0 := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_succ_zero]

@[simp]
theorem detBlockSucc_apply_succ_succ (B : orthogonalGroup (Fin m) R) (i j : Fin m) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ =
      (B : Matrix (Fin m) (Fin m) R) i j := by
  rw [coe_detBlockSucc_eq_prodBlockSucc, UnitaryGroup.prodBlockSucc_apply_succ_succ]

/-- The lower-right block of $`\operatorname{diag}(\det B, B)` is {lean}`B`. -/
theorem submatrix_succ_succ_detBlockSucc (B : orthogonalGroup (Fin m) R) :
    (detBlockSucc R m B : Matrix (Fin (m + 1)) (Fin (m + 1)) R).submatrix Fin.succ Fin.succ =
      B := by
  ext i j
  simp

variable (R m) in
/-- The embedding $`B \mapsto \operatorname{diag}(\det B, B)` of $`O(m)` in
$`\operatorname{SO}(m + 1)` is injective. -/
theorem detBlockSucc_injective : Function.Injective (detBlockSucc R m) := fun A B h ↦ by
  have := congrArg (fun g : specialOrthogonalGroup (Fin (m + 1)) R ↦
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) R).submatrix Fin.succ Fin.succ) h
  simp only [submatrix_succ_succ_detBlockSucc] at this
  exact Subtype.ext this

/-- *The image of $`B \mapsto \operatorname{diag}(\det B, B)`.* A special orthogonal matrix of size
$`m + 1` is $`\operatorname{diag}(\det B, B)` for an orthogonal $`B` exactly when the entries of its
column $`0` vanish below the corner. Such a matrix is a block-diagonal unitary matrix
$`\operatorname{diag}(c, B)` for the trivial star
({name}`Matrix.UnitaryGroup.mem_range_prodBlockSucc_iff`), and $`c \det B = 1` with
$`(\det B)^2 = 1` gives $`c = \det B`. -/
theorem mem_range_detBlockSucc_iff {g : specialOrthogonalGroup (Fin (m + 1)) R} :
    g ∈ (detBlockSucc R m).range ↔
      ∀ i : Fin m, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ 0 = 0 := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨B, rfl⟩ i
    exact detBlockSucc_apply_succ_zero B i
  obtain ⟨⟨c, B⟩, hcB⟩ := (UnitaryGroup.mem_range_prodBlockSucc_iff
    (A := specialOrthogonalGroup.toOrthogonalGroup g)).2 (by simpa using hg)
  have hcoe : (UnitaryGroup.prodBlockSucc R m (c, B) : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = g :=
    by simpa using congrArg Subtype.val hcB
  -- The determinant of `g = diag(c, B)` is `c det B = 1`.
  have hdet : (c : R) * (B : Matrix (Fin m) (Fin m) R).det = 1 := by
    have h := (mem_specialOrthogonalGroup_iff.1 g.property).2
    rwa [← hcoe, UnitaryGroup.det_prodBlockSucc] at h
  have hB := TauCeti.det_mul_self_of_mem_orthogonalGroup B.property
  have hc : c = UnitaryGroup.detUnitary B := Subtype.ext <| by
    rw [UnitaryGroup.coe_detUnitary]
    calc (c : R) = c * ((B : Matrix (Fin m) (Fin m) R).det *
          (B : Matrix (Fin m) (Fin m) R).det) := by
          rw [hB, mul_one]
      _ = (B : Matrix (Fin m) (Fin m) R).det := by rw [← mul_assoc, hdet, one_mul]
  exact ⟨B, Subtype.ext (by rw [coe_detBlockSucc_eq_prodBlockSucc, ← hc, hcoe])⟩

/-- *The centralizer of $`\operatorname{diag}(1, -1, \ldots, -1)` in $`\operatorname{SO}(m + 1)` is
$`O(m)`.* When two is a non-zero-divisor and {lean}`u` is the special orthogonal matrix
$`\operatorname{diag}(1, -1, \ldots, -1)`, as for {lean}`m` even, the special orthogonal matrices
commuting with {lean}`u` are exactly the matrices $`\operatorname{diag}(\det B, B)` with $`B`
orthogonal. -/
theorem range_detBlockSucc_eq_centralizer (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1)) :
    (detBlockSucc R m).range = Subgroup.centralizer {u} := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, mem_range_detBlockSucc_iff]
  rw [← Submonoid.commute_coe_coe, hu, TauCeti.commute_diagonal_cons_one_neg_one_iff h2]
  refine ⟨fun hg ↦ ⟨hg, ?_⟩, And.left⟩
  obtain ⟨B, rfl⟩ := mem_range_detBlockSucc_iff.2 hg
  exact detBlockSucc_apply_zero_succ B

/-- *The centralizer of $`\operatorname{diag}(1, -1, \ldots, -1)` in $`\operatorname{SO}(m + 1)` is
isomorphic to $`O(m)`*, through $`B \mapsto \operatorname{diag}(\det B, B)`, when two is a
non-zero-divisor and $`u = \operatorname{diag}(1, -1, \ldots, -1)` is special orthogonal. For
$`m = 2` this identifies the centralizer of $`\operatorname{diag}(1, -1, -1)` in
$`\operatorname{SO}(3)` with $`O(2)`. -/
noncomputable def centralizerMulEquiv (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1)) :
    Subgroup.centralizer {u} ≃* orthogonalGroup (Fin m) R :=
  (MulEquiv.subgroupCongr (range_detBlockSucc_eq_centralizer h2 hu).symm).trans
    (MonoidHom.ofInjective (detBlockSucc_injective R m)).symm

/-- The inverse of {name}`centralizerMulEquiv` is $`B \mapsto \operatorname{diag}(\det B, B)`. -/
@[simp]
theorem coe_centralizerMulEquiv_symm_apply (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1))
    (B : orthogonalGroup (Fin m) R) :
    ((centralizerMulEquiv h2 hu).symm B : specialOrthogonalGroup (Fin (m + 1)) R) =
      detBlockSucc R m B := by
  rw [centralizerMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    MulEquiv.subgroupCongr_symm_apply, MonoidHom.ofInjective_apply]

/-- {name}`centralizerMulEquiv` sends a matrix of the centralizer to its lower-right block. -/
@[simp]
theorem coe_centralizerMulEquiv_apply (h2 : IsRegular (2 : R))
    {u : specialOrthogonalGroup (Fin (m + 1)) R}
    (hu : (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = diagonal (Fin.cons 1 fun _ ↦ -1))
    (g : Subgroup.centralizer {u}) :
    (centralizerMulEquiv h2 hu g : Matrix (Fin m) (Fin m) R) =
      ((g : specialOrthogonalGroup (Fin (m + 1)) R) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) R).submatrix Fin.succ Fin.succ := by
  conv_rhs => rw [← (centralizerMulEquiv h2 hu).symm_apply_apply g]
  rw [coe_centralizerMulEquiv_symm_apply, submatrix_succ_succ_detBlockSucc]

end SpecialOrthogonalGroup

end Matrix
