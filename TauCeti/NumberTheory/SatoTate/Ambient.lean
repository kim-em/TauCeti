/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The ambient groups of Sato–Tate theory: $`U(d)`, $`\operatorname{USp}(d)` and $`O(d)`

A Sato–Tate group is a closed subgroup $`G` of the unitary group $`U(d)` of $`d \times d` complex
matrices, weighted by its normalized Haar measure; for an abelian variety of dimension $`g` it lies
in the unitary symplectic group $`\operatorname{USp}(2g)`, and in general a Sato–Tate group of odd
weight lies in $`\operatorname{USp}(d)` and one of even weight in the orthogonal group $`O(d)`. This
file sets up these ambient groups.

## Closed subgroups of $`U(d)` and their Haar measure

$`U(d)` $`=` {forward_lean}`Matrix.unitaryGroup (Fin d) ℂ` is a compact Hausdorff topological group
({name}`TauCeti.Matrix.isCompact_unitaryGroup`). It inherits Mathlib's measurable structure on
{forward_lean}`Matrix (Fin d) (Fin d) ℂ`, which is the Borel structure, so every subgroup of $`U(d)`
is a Borel space through the subtype instances, and no further measurable structure is declared
here. For {forward_lean (ns := TauCeti.SatoTate)}`(G : ClosedSubgroup (U d))` the subgroup
{forward_lean (ns := TauCeti.SatoTate)}`↥(G : ClosedSubgroup (U d)).toSubgroup` is a compact
topological group ({name}`ClosedSubgroup.instCompactSpaceToSubgroup`), and its Haar probability
measure is
{forward_lean (ns := TauCeti.SatoTate)}`TauCeti.haarProb (G : ClosedSubgroup (U d)).toSubgroup`.
That measure is invariant under left and right translation and inversion, it is the unique Haar
probability measure ({name}`MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure`), and
restricted to a closed subgroup of finite index $`n` it is $`n^{-1}` times the Haar probability
measure of that subgroup ({name}`TauCeti.comap_inclusion_haarProb_eq_inv_relIndex_smul`).

## The unitary symplectic group

The symplectic form is $`\Omega_d = [[0, I], [-I, 0]]` in block form, with $`I` of size $`d / 2`,
and $`\operatorname{USp}(d) = \{g \in U(d) \mid g^T \Omega_d g = \Omega_d\}`; this is the convention
of Fité–Kedlaya–Rotger–Sutherland (§3.4, Remark 3.6). For $`d = g + g`, reindexing along
{forward_lean}`(finSumFinEquiv : Fin g ⊕ Fin g ≃ Fin (g + g))` carries Mathlib's form
{forward_lean}`Matrix.J (Fin g) ℂ`, which is $`[[0, -I], [I, 0]]`, to $`-\Omega_d`, that is
$`\Omega_{g+g}` is the negative of {forward_lean}`TauCeti.JFin g ℂ`
({forward}`TauCeti.SatoTate.symplecticForm_eq_neg_JFin`), so a unitary matrix lies in
$`\operatorname{USp}(d)` exactly when its reindexing lies in Mathlib's
{name}`Matrix.symplecticGroup`. This gives $`\det g = 1` on $`\operatorname{USp}(d)` for even $`d`
({name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.SymplecticGroup.det_eq_one`) and
closure under transposition. For $`d = 2` the condition $`g^T \Omega g = \Omega` is $`\det g = 1`,
so $`\operatorname{USp}(2)` is $`\operatorname{SU}(2)`, and the resulting isomorphism of topological
groups carries Haar measure to Haar measure; statements about $`\operatorname{SU}(2)` transfer to
$`\operatorname{USp}(2)` along it.

The same compact group appears in {module -checked}`TauCeti.Geometry.Lie.Subgroup.CompactSymplectic`
as the intersection of {name}`TauCeti.GLSymplectic` $`(l, \mathbb{C})` with {name}`unitarySubgroup`
of $`GL(l \oplus l, \mathbb{C})`, a subgroup of the general linear group in Mathlib's coordinates.
Here it is a subgroup of $`U(d)` in the coordinates of Fité–Kedlaya–Rotger–Sutherland, because
Sato–Tate groups are closed subgroups of $`U(d)` written in those coordinates.

## The orthogonal group and the ambient group of a weight

The orthogonal group $`O(d)` is the group of real points of $`U(d)`, the unitary matrices with real
entries. Taking real parts identifies it, as a topological group, with Mathlib's real orthogonal
group {forward_lean}`Matrix.orthogonalGroup (Fin d) ℝ`, so its elements have determinant $`\pm1`,
and $`O(1) = \{1, -1\}`. The ambient group {forward_lean}`TauCeti.SatoTate.ambient w d` of weight
$`w` is $`\operatorname{USp}(d)` for odd $`w` and $`O(d)` for even $`w`, reflecting that the
polarization of a pure Hodge structure of weight $`w` is alternating in odd weight and symmetric in
even weight.

## Main definitions

* {forward}`TauCeti.SatoTate.U`: the unitary group $`U(d)`.
* {forward}`TauCeti.SatoTate.symplecticForm`: the symplectic form $`\Omega_d`.
* {forward}`TauCeti.SatoTate.USp`: the unitary symplectic group $`\operatorname{USp}(d)`, a subgroup
  of $`U(d)`, and {forward}`TauCeti.SatoTate.uSpClosed`, the same group as a closed subgroup.
* {forward}`TauCeti.SatoTate.uSpTwoEquivSU2`: the isomorphism of topological groups
  $`\operatorname{USp}(2) \simeq_{t*} \operatorname{SU}(2)`.
* {forward}`TauCeti.SatoTate.Od`: the orthogonal group $`O(d)`, a subgroup of $`U(d)`, and
  {forward}`TauCeti.SatoTate.odClosed`, the same group as a closed subgroup.
* {forward}`TauCeti.SatoTate.orthogonalGroupEquivOd`: the isomorphism of topological groups from the
  real orthogonal group onto $`O(d)`.
* {forward}`TauCeti.SatoTate.ambient`: the ambient group $`\operatorname{USp}(d)` or $`O(d)` of a
  weight.

## Main results

* {forward}`TauCeti.SatoTate.isClosed_USp`: $`\operatorname{USp}(d)` is closed in $`U(d)`.
* {forward}`TauCeti.SatoTate.mem_USp_iff_reindex_mem_symplecticGroup`: for $`d = g + g`, membership
  in $`\operatorname{USp}(d)` is membership of the reindexed matrix in Mathlib's symplectic group.
* {forward}`TauCeti.SatoTate.mem_USp_iff_toUnits_mem_GLSymplecticFin`: for $`d = g + g`, membership
  in $`\operatorname{USp}(d)` is membership in Tau Ceti's
  {forward_lean}`TauCeti.GLSymplecticFin g ℂ`.
* {forward}`TauCeti.SatoTate.det_eq_one_of_mem_USp`: elements of $`\operatorname{USp}(d)` have
  determinant one for even $`d`.
* {forward}`TauCeti.SatoTate.transpose_mem_USp_iff`,
  {forward}`TauCeti.SatoTate.map_star_mem_USp_iff`: $`\operatorname{USp}(d)` is closed under
  transposition (for even $`d`) and entrywise complex conjugation.
* {forward}`TauCeti.SatoTate.transpose_mul_symplecticForm_two_mul_eq_det_smul`:
  $`M^T \Omega_2 M = \det M \cdot \Omega_2` for every $`2 \times 2` matrix $`M`.
* {forward}`TauCeti.SatoTate.mem_USp_two_iff`: $`\operatorname{USp}(2)` is the determinant-one
  subgroup of $`U(2)`.
* {forward}`TauCeti.SatoTate.map_haarProb_uSpTwoEquivSU2`:
  $`\operatorname{USp}(2) \simeq_{t*} \operatorname{SU}(2)` carries Haar measure to Haar measure.
* {forward}`TauCeti.SatoTate.isClosed_Od`, {forward}`TauCeti.SatoTate.isClosed_ambient`: $`O(d)` and
  the ambient groups are closed in $`U(d)`.
* {forward}`TauCeti.SatoTate.det_eq_one_or_neg_one_of_mem_Od`: elements of $`O(d)` have determinant
  $`\pm1`.
* {forward}`TauCeti.SatoTate.mem_Od_one_iff`: $`O(1) = \{1, -1\}`.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), §3.
-/

public section

open Matrix MeasureTheory

namespace TauCeti.SatoTate

/-- The unitary group $`U(d)` of $`d \times d` complex matrices, the compact group whose closed
subgroups are the candidate Sato–Tate groups of degree {lean}`d`. -/
abbrev U (d : ℕ) : Type := Matrix.unitaryGroup (Fin d) ℂ

variable {d : ℕ}

/-! ### The symplectic form -/

/-- The symplectic form $`\Omega_d = [[0, I], [-I, 0]]`: the entry at $`(i, i + d / 2)` is $`1`, the
entry at $`(j + d / 2, j)` is $`-1`, and all other entries vanish. It is a symplectic form only for
even {lean}`d`. -/
def symplecticForm (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if (j : ℕ) = i + d / 2 then 1 else if (i : ℕ) = j + d / 2 then -1 else 0

theorem symplecticForm_apply (i j : Fin d) :
    symplecticForm d i j =
      if (j : ℕ) = i + d / 2 then 1 else if (i : ℕ) = j + d / 2 then -1 else 0 :=
  (rfl)

/-- $`\Omega_{g+g}` is the negative of Tau Ceti's {lean}`TauCeti.JFin g ℂ`, Mathlib's symplectic
form {lean}`Matrix.J (Fin g) ℂ`, which is $`[[0, -I], [I, 0]]`, reindexed along
{lean}`finSumFinEquiv : Fin g ⊕ Fin g ≃ Fin (g + g)`. -/
theorem symplecticForm_eq_neg_JFin (g : ℕ) : symplecticForm (g + g) = -JFin g ℂ := by
  have hg : (g + g) / 2 = g := by omega
  rw [JFin_eq_submatrix]
  ext i j
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
    rw [symplecticForm_apply, hg] <;>
    split_ifs <;>
    -- `Fin.natAdd_eq_addNat` would turn `Fin.natAdd g j` into `j.addNat g` before
    -- `finSumFinEquiv.symm` cancels against it.
    simp [J, Matrix.one_apply, -Fin.natAdd_eq_addNat, Fin.ext_iff] at * <;> omega

/-- $`\Omega_d` is antisymmetric for even {lean}`d`. -/
@[simp]
theorem transpose_symplecticForm (hd : Even d) :
    (symplecticForm d)ᵀ = -symplecticForm d := by
  obtain ⟨g, rfl⟩ := hd
  rw [symplecticForm_eq_neg_JFin, transpose_neg, JFin_transpose]

/-- $`\Omega_d^2 = -1` for even {lean}`d`. -/
theorem symplecticForm_mul_self (hd : Even d) :
    symplecticForm d * symplecticForm d = -1 := by
  obtain ⟨g, rfl⟩ := hd
  rw [symplecticForm_eq_neg_JFin, neg_mul_neg, JFin_mul_self]

/-- $`\Omega_d` has entries in $`\{0, 1, -1\}`, so every additive map $`\mathbb{C} \to \mathbb{C}`
preserving $`1` fixes it entrywise; in particular complex conjugation {lean}`starRingEnd ℂ` does.
This is the analogue of {name}`Matrix.map_J`. -/
@[simp]
theorem map_symplecticForm {F : Type*} [FunLike F ℂ ℂ] [AddMonoidHomClass F ℂ ℂ]
    [OneHomClass F ℂ ℂ] (f : F) : (symplecticForm d).map f = symplecticForm d := by
  ext i j
  simp only [map_apply, symplecticForm_apply]
  split_ifs <;> simp

/-! ### The unitary symplectic group -/

/-- The unitary symplectic group
$`\operatorname{USp}(d) = \{g \in U(d) \mid g^T \Omega_d g = \Omega_d\}`. It is the compact form of
the symplectic group for even {lean}`d`; for odd {lean}`d` the matrix $`\Omega_d` is not a
symplectic form, and the results below about $`\operatorname{USp}(d)` as a symplectic group assume
{lean}`d` even.
-/
def USp (d : ℕ) : Subgroup (U d) where
  carrier := {g | (g : Matrix (Fin d) (Fin d) ℂ)ᵀ * symplecticForm d * g = symplecticForm d}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Submonoid.coe_mul, transpose_mul] at hg hh ⊢
    calc (h : Matrix (Fin d) (Fin d) ℂ)ᵀ * (g : Matrix (Fin d) (Fin d) ℂ)ᵀ * symplecticForm d *
          ((g : Matrix (Fin d) (Fin d) ℂ) * h)
        = (h : Matrix (Fin d) (Fin d) ℂ)ᵀ *
            ((g : Matrix (Fin d) (Fin d) ℂ)ᵀ * symplecticForm d * g) * h := by
          simp only [Matrix.mul_assoc]
      _ = symplecticForm d := by rw [hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h1 : (g : Matrix (Fin d) (Fin d) ℂ) * ((g⁻¹ : U d) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    generalize ((g⁻¹ : U d) : Matrix (Fin d) (Fin d) ℂ) = B at h1 ⊢
    generalize (g : Matrix (Fin d) (Fin d) ℂ) = A at h1 hg
    calc Bᵀ * symplecticForm d * B = Bᵀ * (Aᵀ * symplecticForm d * A) * B := by rw [hg]
      _ = (A * B)ᵀ * symplecticForm d * (A * B) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = symplecticForm d := by rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem mem_USp_iff {g : U d} :
    g ∈ USp d ↔ (g : Matrix (Fin d) (Fin d) ℂ)ᵀ * symplecticForm d * g = symplecticForm d :=
  Iff.rfl

/-- $`\operatorname{USp}(d)` is closed in $`U(d)`: it is cut out by the continuous equation
$`g^T \Omega_d g = \Omega_d`. -/
theorem isClosed_USp (d : ℕ) : IsClosed (USp d : Set (U d)) :=
  isClosed_eq ((continuous_subtypeVal.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_subtypeVal) continuous_const

/-- $`\operatorname{USp}(d)` as a closed subgroup of $`U(d)`. -/
def uSpClosed (d : ℕ) : ClosedSubgroup (U d) where
  toSubgroup := USp d
  isClosed' := isClosed_USp d

@[simp]
theorem toSubgroup_uSpClosed (d : ℕ) : (uSpClosed d).toSubgroup = USp d :=
  (rfl)

instance (d : ℕ) : CompactSpace (USp d) :=
  isCompact_iff_compactSpace.mp (isClosed_USp d).isCompact

/-- For $`d = g + g`, a unitary matrix lies in $`\operatorname{USp}(d)` exactly when its reindexing
along {name}`finSumFinEquiv` lies in Mathlib's symplectic group
{lean}`Matrix.symplecticGroup (Fin g) ℂ`.
-/
theorem mem_USp_iff_reindex_mem_symplecticGroup {g : ℕ} (x : U (g + g)) :
    x ∈ USp (g + g) ↔ reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (x : Matrix (Fin (g + g)) (Fin (g + g)) ℂ) ∈ symplecticGroup (Fin g) ℂ := by
  have hJ : J (Fin g) ℂ =
      reindex finSumFinEquiv.symm finSumFinEquiv.symm (-symplecticForm (g + g)) := by
    rw [symplecticForm_eq_neg_JFin, neg_neg, reindex_apply, Equiv.symm_symm, JFin_submatrix]
  rw [SymplecticGroup.mem_iff', hJ, transpose_reindex, ← coe_reindexAlgEquiv ℂ ℂ, ← map_mul,
    ← map_mul, (reindexAlgEquiv ℂ ℂ _).injective.eq_iff, Matrix.mul_neg, Matrix.neg_mul, neg_inj,
    mem_USp_iff]

/-- For $`d = g + g`, a unitary matrix lies in $`\operatorname{USp}(d)` exactly when, as an
invertible matrix, it lies in Tau Ceti's {name}`Fin`-indexed symplectic group
{lean}`TauCeti.GLSymplecticFin g ℂ`: the two forms $`\Omega_{g+g}` and {lean}`TauCeti.JFin g ℂ`
differ by a sign. -/
theorem mem_USp_iff_toUnits_mem_GLSymplecticFin {g : ℕ} (x : U (g + g)) :
    x ∈ USp (g + g) ↔ Unitary.toUnits x ∈ GLSymplecticFin g ℂ := by
  rw [GLSymplecticFin.mem_iff', Unitary.val_toUnits_apply, mem_USp_iff,
    symplecticForm_eq_neg_JFin, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Elements of $`\operatorname{USp}(d)` have determinant one when {lean}`d` is even. -/
theorem det_eq_one_of_mem_USp (hd : Even d) {x : U d} (hx : x ∈ USp d) :
    (x : Matrix (Fin d) (Fin d) ℂ).det = 1 := by
  obtain ⟨g, rfl⟩ := hd
  rw [← det_reindex_self finSumFinEquiv.symm]
  exact SymplecticGroup.det_eq_one ((mem_USp_iff_reindex_mem_symplecticGroup x).mp hx)

/-- For even {lean}`d`, $`\operatorname{USp}(d)` is closed under transposition. -/
@[simp]
theorem transpose_mem_USp_iff (hd : Even d) {x : U d} :
    UnitaryGroup.transpose x ∈ USp d ↔ x ∈ USp d := by
  obtain ⟨g, rfl⟩ := hd
  simp only [mem_USp_iff_reindex_mem_symplecticGroup, UnitaryGroup.transpose_coe,
    ← transpose_reindex, SymplecticGroup.transpose_mem_iff]

/-- $`\operatorname{USp}(d)` is closed under entrywise complex conjugation. -/
@[simp]
theorem map_star_mem_USp_iff {x : U d} : UnitaryGroup.map_star x ∈ USp d ↔ x ∈ USp d := by
  have hs : (star : ℂ → ℂ) = starRingEnd ℂ := (funext starRingEnd_apply).symm
  have hΩ : (symplecticForm d).map (starRingEnd ℂ) = symplecticForm d :=
    map_symplecticForm _
  have hinv (M : Matrix (Fin d) (Fin d) ℂ) : (M.map (starRingEnd ℂ)).map (starRingEnd ℂ) = M := by
    ext
    simp
  have key (M : Matrix (Fin d) (Fin d) ℂ) :
      (M.map (starRingEnd ℂ))ᵀ * symplecticForm d * M.map (starRingEnd ℂ) =
        (Mᵀ * symplecticForm d * M).map (starRingEnd ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, hΩ]
  rw [mem_USp_iff, mem_USp_iff, UnitaryGroup.map_star_coe, hs, key]
  constructor
  · intro h
    simpa only [hinv, hΩ] using congrArg (Matrix.map · (starRingEnd ℂ)) h
  · intro h
    rw [h, hΩ]

/-- For every $`2 \times 2` matrix {lean}`M`, $`M^T \Omega_2 M = \det M \cdot \Omega_2`. This is
{name}`Matrix.mul_JFin_one_mul_transpose_eq_det_smul` applied to $`M^T`, read through
$`\Omega_{1+1}` being the negative of {lean}`JFin 1 ℂ`. -/
theorem transpose_mul_symplecticForm_two_mul_eq_det_smul (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Mᵀ * symplecticForm 2 * M = M.det • symplecticForm 2 := by
  have h := Matrix.mul_JFin_one_mul_transpose_eq_det_smul Mᵀ
  rw [transpose_transpose, det_transpose] at h
  -- The `JFin` API is stated on `Fin (1 + 1)`; restate the goal there, using that the
  -- numerals `2` and `1 + 1` are definitionally equal, so its lemmas rewrite the goal.
  change Mᵀ * symplecticForm (1 + 1) * M = M.det • symplecticForm (1 + 1)
  rw [symplecticForm_eq_neg_JFin, Matrix.mul_neg, Matrix.neg_mul, h, smul_neg]

/-- $`\operatorname{USp}(2)` is the determinant-one subgroup of $`U(2)`, since
$`g^T \Omega_2 g = \det g \cdot \Omega_2`
({name}`transpose_mul_symplecticForm_two_mul_eq_det_smul`). -/
theorem mem_USp_two_iff {x : U 2} : x ∈ USp 2 ↔ (x : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [mem_USp_iff, transpose_mul_symplecticForm_two_mul_eq_det_smul]
  constructor
  · intro h
    simpa [symplecticForm_apply] using congrFun (congrFun h 0) 1
  · intro h
    rw [h, one_smul]

/-- The isomorphism of topological groups $`\operatorname{USp}(2) \simeq_{t*} \operatorname{SU}(2)`,
the identity on matrices. It is stated on {lean}`(uSpClosed 2).toSubgroup`, the form in which Haar
measure of a closed subgroup of $`U(d)` is taken. -/
def uSpTwoEquivSU2 : (uSpClosed 2).toSubgroup ≃ₜ* SU2 where
  toFun x := ⟨((x : U 2) : Matrix (Fin 2) (Fin 2) ℂ),
    mem_specialUnitaryGroup_iff.mpr ⟨(x : U 2).property, mem_USp_two_iff.mp x.property⟩⟩
  invFun y := ⟨⟨y, (mem_specialUnitaryGroup_iff.mp y.property).1⟩,
    mem_USp_two_iff.mpr (mem_specialUnitaryGroup_iff.mp y.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

@[simp]
theorem coe_uSpTwoEquivSU2 (x : (uSpClosed 2).toSubgroup) :
    ((uSpTwoEquivSU2 x : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((x : U 2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  (rfl)

@[simp]
theorem coe_uSpTwoEquivSU2_symm (y : SU2) :
    (((uSpTwoEquivSU2.symm y : (uSpClosed 2).toSubgroup) : U 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      y :=
  (rfl)

/-- The isomorphism $`\operatorname{USp}(2) \simeq_{t*} \operatorname{SU}(2)` carries the Haar
probability measure of $`\operatorname{USp}(2)` to that of $`\operatorname{SU}(2)`. -/
theorem map_haarProb_uSpTwoEquivSU2 :
    (haarProb (uSpClosed 2).toSubgroup).map uSpTwoEquivSU2 = haarProb SU2 :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-! ### The orthogonal group -/

/-- The orthogonal group $`O(d) = \{g \in U(d) \mid \forall i, j,\ \operatorname{Im}(g_{ij}) = 0\}`,
the real points of $`U(d)`. It is the image of the real orthogonal group
{lean}`Matrix.orthogonalGroup (Fin d) ℝ` under the entrywise coercion $`\mathbb{R} \to \mathbb{C}`
({forward}`TauCeti.SatoTate.orthogonalGroupEquivOd`). -/
def Od (d : ℕ) : Subgroup (U d) where
  carrier := {g | ∀ i j, ((g : Matrix (Fin d) (Fin d) ℂ) i j).im = 0}
  one_mem' i j := by
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  mul_mem' {g h} hg hh i j := by
    simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hg _ _, hh _ _]
  inv_mem' {g} hg i j := by
    simp [hg j i]

theorem mem_Od_iff {g : U d} :
    g ∈ Od d ↔ ∀ i j, ((g : Matrix (Fin d) (Fin d) ℂ) i j).im = 0 :=
  Iff.rfl

/-- $`O(d)` is closed in $`U(d)`: it is cut out by the continuous equations
$`\operatorname{Im}(g(i, j)) = 0`. -/
theorem isClosed_Od (d : ℕ) : IsClosed (Od d : Set (U d)) := by
  have h : (Od d : Set (U d)) =
      ⋂ i, ⋂ j, {g : U d | ((g : Matrix (Fin d) (Fin d) ℂ) i j).im = 0} := by
    ext g
    simp [mem_Od_iff]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
    (Complex.continuous_im.comp ((continuous_apply_apply i j).comp continuous_subtypeVal))
    continuous_const

/-- $`O(d)` as a closed subgroup of $`U(d)`. -/
def odClosed (d : ℕ) : ClosedSubgroup (U d) where
  toSubgroup := Od d
  isClosed' := isClosed_Od d

@[simp]
theorem toSubgroup_odClosed (d : ℕ) : (odClosed d).toSubgroup = Od d :=
  (rfl)

instance (d : ℕ) : CompactSpace (Od d) :=
  isCompact_iff_compactSpace.mp (isClosed_Od d).isCompact

/-- An element of $`O(d)` is the complex image of the real matrix of its real parts. -/
theorem map_ofReal_map_re_of_mem_Od {g : U d} (hg : g ∈ Od d) :
    ((g : Matrix (Fin d) (Fin d) ℂ).map Complex.re).map ((↑) : ℝ → ℂ) = g := by
  ext i j
  exact Complex.ext (by simp) (by simp [hg i j])

/-- The real parts of an element of $`O(d)` form a real orthogonal matrix. -/
theorem map_re_mem_orthogonalGroup {g : U d} (hg : g ∈ Od d) :
    (g : Matrix (Fin d) (Fin d) ℂ).map Complex.re ∈ orthogonalGroup (Fin d) ℝ := by
  set N := (g : Matrix (Fin d) (Fin d) ℂ).map Complex.re
  have hN : N.map ((↑) : ℝ → ℂ) = g := map_ofReal_map_re_of_mem_Od hg
  -- The conjugate transpose of the real matrix `g` is its transpose.
  have hstar : star (g : Matrix (Fin d) (Fin d) ℂ) = Nᵀ.map ((↑) : ℝ → ℂ) := by
    rw [transpose_map, hN, star_eq_conjTranspose]
    ext i j
    simp [Complex.conj_eq_iff_im.mpr (hg j i)]
  rw [mem_orthogonalGroup_iff]
  refine map_injective Complex.ofReal_injective ?_
  simp only [map_ofReal_mul, hN, ← hstar, map_ofReal_one]
  exact mem_unitaryGroup_iff.mp (g : U d).property

/-- *The real orthogonal group is $`O(d)`.* The entrywise coercion $`\mathbb{R} \to \mathbb{C}` is
an isomorphism of topological groups from Mathlib's {lean}`Matrix.orthogonalGroup (Fin d) ℝ` onto
$`O(d)`, with inverse taking real parts. -/
def orthogonalGroupEquivOd : orthogonalGroup (Fin d) ℝ ≃ₜ* Od d where
  toFun A := ⟨⟨(A : Matrix (Fin d) (Fin d) ℝ).map ((↑) : ℝ → ℂ),
    map_ofReal_mem_unitaryGroup A.property⟩, fun _ _ ↦ by simp⟩
  invFun g := ⟨((g : U d) : Matrix (Fin d) (Fin d) ℂ).map Complex.re,
    map_re_mem_orthogonalGroup g.property⟩
  left_inv A := by
    ext i j
    simp
  right_inv g := Subtype.ext <| Subtype.ext <| map_ofReal_map_re_of_mem_Od g.property
  map_mul' A B := Subtype.ext <| Subtype.ext <| map_ofReal_mul _ _
  continuous_toFun := (((continuous_id.matrix_map Complex.continuous_ofReal).comp
    continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_id.matrix_map Complex.continuous_re).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

@[simp]
theorem coe_orthogonalGroupEquivOd (A : orthogonalGroup (Fin d) ℝ) :
    (((orthogonalGroupEquivOd A : Od d) : U d) : Matrix (Fin d) (Fin d) ℂ) =
      (A : Matrix (Fin d) (Fin d) ℝ).map ((↑) : ℝ → ℂ) :=
  (rfl)

@[simp]
theorem coe_orthogonalGroupEquivOd_symm (g : Od d) :
    ((orthogonalGroupEquivOd.symm g : orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      ((g : U d) : Matrix (Fin d) (Fin d) ℂ).map Complex.re :=
  (rfl)

/-- Elements of $`O(d)` have determinant $`1` or $`-1`. -/
theorem det_eq_one_or_neg_one_of_mem_Od {g : U d} (hg : g ∈ Od d) :
    (g : Matrix (Fin d) (Fin d) ℂ).det = 1 ∨ (g : Matrix (Fin d) (Fin d) ℂ).det = -1 := by
  rw [← map_ofReal_map_re_of_mem_Od hg, det_map_ofReal]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup (map_re_mem_orthogonalGroup hg) with h | h <;>
    simp [h]

/-- $`O(1) = \{1, -1\}`. -/
theorem mem_Od_one_iff {g : U 1} : g ∈ Od 1 ↔ g = 1 ∨ g = -1 := by
  -- A `1 × 1` matrix is its determinant times the identity.
  have key {c : ℂ} (hc : (g : Matrix (Fin 1) (Fin 1) ℂ).det = c) :
      (g : Matrix (Fin 1) (Fin 1) ℂ) = c • 1 := by
    ext i j
    simp [← hc, det_unique, Subsingleton.elim i 0, Subsingleton.elim j 0]
  constructor
  · intro h
    exact (det_eq_one_or_neg_one_of_mem_Od h).imp
      (fun h1 ↦ Subtype.ext ((key h1).trans (by simp)))
      (fun h1 ↦ Subtype.ext ((key h1).trans (by simp [Unitary.coe_neg])))
  · rintro (rfl | rfl) i j <;> simp [Unitary.coe_neg, Subsingleton.elim i j]

/-! ### The ambient group of a weight -/

/-- The ambient group of weight {lean}`w` in degree {lean}`d`: the unitary symplectic group
$`\operatorname{USp}(d)` for odd {lean}`w`, and the orthogonal group $`O(d)` for even {lean}`w`. A
Sato–Tate group of weight {lean}`w` and degree {lean}`d` is a closed subgroup of this group. -/
def ambient (w d : ℕ) : Subgroup (U d) :=
  if Odd w then USp d else Od d

theorem ambient_of_odd {w : ℕ} (hw : Odd w) : ambient w d = USp d := by
  simp [ambient, hw]

theorem ambient_of_even {w : ℕ} (hw : Even w) : ambient w d = Od d := by
  simp [ambient, Nat.not_odd_iff_even.mpr hw]

/-- The ambient group of every weight is closed in $`U(d)`. -/
theorem isClosed_ambient (w d : ℕ) : IsClosed (ambient w d : Set (U d)) := by
  unfold ambient
  split_ifs
  exacts [isClosed_USp d, isClosed_Od d]

end TauCeti.SatoTate
