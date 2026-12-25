/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Positive
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Positive
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Positive
import scripts.DocRoles

set_option doc.verso true

/-!
# The Iwasawa decomposition of $`\operatorname{GL} n \mathbb{R}` and
$`\operatorname{GL} n \mathbb{C}`

Let $`\mathbb{k}` be $`\mathbb{R}` or $`\mathbb{C}`, or more generally any {name}`RCLike` field.
Every invertible matrix $`g` over $`\mathbb{k}` factors uniquely as $`g = k a u`, with $`k` unitary,
$`a` diagonal with positive real diagonal entries, and $`u` upper unitriangular, and the three
factors depend continuously on $`g`. This is the Iwasawa decomposition $`G = K A N` of the real
reductive group $`G = \operatorname{GL} n \mathbb{k}`, with maximal compact subgroup $`K = U(n)`
(the orthogonal group $`O(n)` when $`\mathbb{k} = \mathbb{R}`), $`A` the positive real diagonal
matrices, and $`N` the unipotent radical of the upper triangular Borel subgroup. In matrix language
it is the Gram-Schmidt process, or the $`QR` factorization of an invertible matrix with the
triangular factor $`R = a u` normalized to have a positive diagonal.

The three factors are the subgroups
$`\operatorname{unitarySubgroup}(\operatorname{GL}(\operatorname{Fin} n, \mathbb{k}))`,
{forward_lean}`TauCeti.posDiagonalSubgroup (Fin n) ℝ` and
{name}`TauCeti.upperUnitriangularGroup` of $`\operatorname{Fin} n` over $`\mathbb{k}`. The factor
$`A` consists of real matrices, which act on $`\mathbb{k}^n` through
{name}`Matrix.GeneralLinearGroup.map` applied to {name}`algebraMap` from $`\mathbb{R}` to
$`\mathbb{k}`; for $`\mathbb{k} = \mathbb{R}` this map is the identity. The homeomorphism
$`\operatorname{iwasawaHomeomorph}(\mathbb{k}, n)`, from $`K \times A \times N` to
$`\operatorname{GL} n \mathbb{k}`, is given by multiplication. The statement here is topological;
the real smooth diffeomorphism is supplied in {module -checked}`TauCeti.Geometry.Lie.Iwasawa`.

## The construction

* *Existence.* The Gram matrix $`g^H g` is positive definite, so its Cholesky factorization
  ({name}`Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_self_eq`, built from the LDL
  decomposition) gives $`b` upper triangular with positive diagonal and $`b^H b = g^H g`. Then
  $`k = g b^{-1}` is unitary and $`g = k b`.
* *Uniqueness.* If $`k b = k' b'` with $`k, k'` unitary and $`b, b'` upper triangular with positive
  diagonal, then $`k'^{-1} k = b' b^{-1}` is unitary and upper triangular with positive diagonal,
  hence the identity ({name}`Matrix.IsUpperTriangular.eq_one_of_mem_unitaryGroup`). An upper
  triangular $`b` with positive diagonal is $`a u` for exactly one pair: $`a` is its diagonal.
* *Continuity.* The unitary factor is a map into the compact group $`K` whose graph is closed: $`k`
  is the unitary factor of $`g` exactly when $`k^{-1} g` is upper triangular with nonnegative
  diagonal, a closed condition. A map into a compact space with closed graph is continuous
  ({name}`continuous_of_isClosed_graph`). The other two factors are read off $`k^{-1} g`
  continuously.

## Main definitions

* {forward}`TauCeti.iwasawaHomeomorph` (for $`\mathbb{k}` and $`n`): the Iwasawa decomposition,
  the homeomorphism from $`U(n) \times A \times N` to $`\operatorname{GL} n \mathbb{k}`
  sending $`(k, a, u)` to $`k a u`.

## Main results

* {forward}`TauCeti.iwasawaHomeomorph_apply`: the decomposition multiplies the three factors.
* {forward}`TauCeti.iwasawaHomeomorph_symm_unitary_eq_iff`: the unitary factor is characterized by
  the positive upper-triangular remainder.
* {forward}`Matrix.GeneralLinearGroup.iwasawaUnitaryFactor`: the unitary factor as an element of the
  unitary group, continuous and equivariant for left multiplication by unitary matrices; it is the
  identity on unitary matrices ({forward}`Matrix.GeneralLinearGroup.iwasawaUnitaryFactor_toUnits`).
* {forward}`Matrix.GeneralLinearGroup.iwasawaUnitaryFactor_eq_iff`: the unitary factor is the
  unitary $`U` for which $`\operatorname{star}(U) \cdot g` is upper triangular with positive
  diagonal ({forward}`Matrix.GeneralLinearGroup.star_iwasawaUnitaryFactor_mul_isUpperTriangular`,
  {forward}`Matrix.GeneralLinearGroup.star_iwasawaUnitaryFactor_mul_diag_pos`).
* {forward}`Matrix.GeneralLinearGroup.iwasawaUnitaryFactor_eq_iwasawaUnitaryFactor_iff`: $`g` and
  $`h` have the same unitary factor exactly when $`h^{-1} \cdot g` is upper triangular with positive
  diagonal.
* {forward}`Matrix.GeneralLinearGroup.col_zero_eq_smul_col_zero_iwasawaUnitaryFactor`,
  {forward}`Matrix.GeneralLinearGroup.col_zero_iwasawaUnitaryFactor`: the first column of $`g` is a
  positive multiple of the first column of the unitary factor, and equal to it when it has Hermitian
  length one, $`\operatorname{star}(c) \cdot c = 1` (not length for the sup norm of the column
  type).
* {forward}`TauCeti.coe_iwasawaHomeomorph_symm_diagonal`,
  {forward}`TauCeti.coe_iwasawaHomeomorph_symm_unitriangular`: formulas for the other two factors.
* {forward}`Matrix.GeneralLinearGroup.existsUnique_iwasawa`: every invertible matrix over
  $`\mathbb{k}` is uniquely $`k a u`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Birkhäuser, 2002,
  Section VI.4 (the Iwasawa decomposition).
* R. A. Horn and C. R. Johnson, _Matrix Analysis_, second edition, Cambridge University Press,
  2013, Section 2.1 (the $`QR` factorization).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The matrix of a positive real diagonal matrix, read over {lean}`𝕜`. -/
private theorem coe_map_of_mem_posDiagonalSubgroup {a : GL (Fin n) ℝ}
    {d : Fin n → ℝ} (ha : (a : Matrix (Fin n) (Fin n) ℝ) = diagonal d) :
    (GeneralLinearGroup.map (algebraMap ℝ 𝕜) a : Matrix (Fin n) (Fin n) 𝕜) =
      diagonal fun i => (d i : 𝕜) := by
  rw [GeneralLinearGroup.val_map_apply, ha, diagonal_map (map_zero _)]

/-- A positive real diagonal matrix times an upper unitriangular matrix belongs to the
positive upper-triangular group. -/
private theorem map_mul_mem_posUpperTriangularGroup {a : GL (Fin n) ℝ} {u : GL (Fin n) 𝕜}
    (ha : a ∈ posDiagonalSubgroup (Fin n) ℝ) (hu : u ∈ upperUnitriangularGroup (Fin n) 𝕜) :
    GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u ∈ posUpperTriangularGroup (Fin n) 𝕜 :=
  (posUpperTriangularGroup (Fin n) 𝕜).mul_mem
    (posDiagonalSubgroup_map_le_posUpperTriangularGroup (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩))
    (upperUnitriangularGroup_le_posUpperTriangularGroup hu)

/-- *$`K \cap A N = 1`, in the form of uniqueness of the unitary factor*: if $`k b = k' b'` with
{lean}`k`, {lean}`k'` unitary and {lean}`b`, {lean}`b'` upper triangular with positive diagonal,
then $`k = k'`. -/
private theorem eq_of_mul_eq_mul {k k' b b' : GL (Fin n) 𝕜}
    (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜)) (hk' : k' ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hb : b ∈ posUpperTriangularGroup (Fin n) 𝕜)
    (hb' : b' ∈ posUpperTriangularGroup (Fin n) 𝕜) (h : k * b = k' * b') : k = k' := by
  have hw : k'⁻¹ * k = b' * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have hwU : ((k'⁻¹ * k : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) ∈ unitaryGroup (Fin n) 𝕜 :=
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (mul_mem (inv_mem hk') hk)
  have hwT : k'⁻¹ * k ∈ posUpperTriangularGroup (Fin n) 𝕜 := by
    rw [hw]
    exact mul_mem hb' (inv_mem hb)
  have hwT' := PosUpperTriangularGroup.mem_iff.mp hwT
  exact (inv_mul_eq_one.1 (Units.ext ((hwT'.1.eq_one_of_mem_unitaryGroup hwU hwT'.2).trans
    Units.val_one.symm))).symm

/-- *Existence of the Iwasawa decomposition*: every invertible matrix {lean}`g` is a unitary matrix
times an upper triangular matrix $`b` with positive diagonal. Here $`b` is chosen with
$`b^H b = g^H g`, and then $`g b^{-1}` is unitary. -/
private theorem exists_mem_unitarySubgroup_mul_mem_posUpperTriangularGroup (g : GL (Fin n) 𝕜) :
    ∃ k ∈ unitarySubgroup (GL (Fin n) 𝕜),
      k⁻¹ * g ∈ posUpperTriangularGroup (Fin n) 𝕜 := by
  obtain ⟨B, hBT, hBpos, hBB⟩ :=
    (PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit g.isUnit)
      ).exists_isUpperTriangular_conjTranspose_mul_self_eq
  -- `B` is invertible, being triangular with nonzero diagonal
  have hBu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hBT.det_ne_zero_iff]
    exact fun i => (hBpos i).ne'
  obtain ⟨b, rfl⟩ := hBu
  refine ⟨g * b⁻¹, ?_, ?_⟩
  · -- `(g b⁻¹)ᴴ (g b⁻¹) = b⁻ᴴ (bᴴ b) b⁻¹ = (b b⁻¹)ᴴ (b b⁻¹) = 1`
    rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_unitaryGroup_iff', star_eq_conjTranspose]
    calc ((g * b⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (g * b⁻¹ : GL (Fin n) 𝕜)
        = ((b⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
            ((g : Matrix (Fin n) (Fin n) 𝕜)ᴴ * g) * (b⁻¹ : GL (Fin n) 𝕜) := by
          simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = ((b * b⁻¹ : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
            (b * b⁻¹ : GL (Fin n) 𝕜) := by
          rw [← hBB]
          simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [mul_inv_cancel, Units.val_one, conjTranspose_one, Matrix.one_mul]
  · rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact PosUpperTriangularGroup.mem_iff.mpr ⟨hBT, hBpos⟩

/-- The unitary factor $`k` of the Iwasawa decomposition $`g = k a u`. -/
private def iwasawaUnitary (g : GL (Fin n) 𝕜) : GL (Fin n) 𝕜 :=
  (exists_mem_unitarySubgroup_mul_mem_posUpperTriangularGroup g).choose

private theorem iwasawaUnitary_mem (g : GL (Fin n) 𝕜) :
    iwasawaUnitary g ∈ unitarySubgroup (GL (Fin n) 𝕜) :=
  (exists_mem_unitarySubgroup_mul_mem_posUpperTriangularGroup g).choose_spec.1

/-- The triangular factor $`a u = k^{-1} g` of the Iwasawa decomposition $`g = k a u`. -/
private def iwasawaTriangular (g : GL (Fin n) 𝕜) : GL (Fin n) 𝕜 :=
  (iwasawaUnitary g)⁻¹ * g

private theorem iwasawaTriangular_mem (g : GL (Fin n) 𝕜) :
    iwasawaTriangular g ∈ posUpperTriangularGroup (Fin n) 𝕜 :=
  (exists_mem_unitarySubgroup_mul_mem_posUpperTriangularGroup g).choose_spec.2

/-- The diagonal of the triangular Iwasawa remainder is positive. -/
private theorem iwasawaTriangular_diag_pos (g : GL (Fin n) 𝕜) (i : Fin n) :
    0 < (iwasawaTriangular g : Matrix (Fin n) (Fin n) 𝕜) i i :=
  (PosUpperTriangularGroup.mem_iff.mp (iwasawaTriangular_mem g)).2 i

/-- The unitary factor of {lean}`k * b` is {lean}`k`, for {lean}`k` unitary and {lean}`b` upper
triangular with positive diagonal. -/
private theorem iwasawaUnitary_mul {k b : GL (Fin n) 𝕜} (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hb : b ∈ posUpperTriangularGroup (Fin n) 𝕜) : iwasawaUnitary (k * b) = k :=
  eq_of_mul_eq_mul (iwasawaUnitary_mem _) hk (iwasawaTriangular_mem _) hb <| by
    rw [iwasawaTriangular, mul_inv_cancel_left]

/-- The positive diagonal factor $`a` of the Iwasawa decomposition $`g = k a u`: the real parts of
the diagonal entries of $`k^{-1} g`, which are positive reals. -/
private def iwasawaDiagonal (g : GL (Fin n) 𝕜) : GL (Fin n) ℝ :=
  GeneralLinearGroup.diagonal fun i => Units.mk0 (RCLike.re ((iwasawaTriangular g : Matrix (Fin n)
      (Fin n) 𝕜) i i))
    (RCLike.pos_iff.1 (iwasawaTriangular_diag_pos g i)).1.ne'

private theorem coe_iwasawaDiagonal (g : GL (Fin n) 𝕜) :
    (iwasawaDiagonal g : Matrix (Fin n) (Fin n) ℝ) =
      diagonal fun i => RCLike.re ((iwasawaTriangular g : Matrix (Fin n) (Fin n) 𝕜) i i) := by
  simp [iwasawaDiagonal]

private theorem coe_inv_iwasawaDiagonal (g : GL (Fin n) 𝕜) :
    (((iwasawaDiagonal g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      diagonal fun i => (RCLike.re ((iwasawaTriangular g : Matrix (Fin n) (Fin n) 𝕜) i i))⁻¹ :=
  coe_inv_of_coe_eq_diagonal (coe_iwasawaDiagonal g)

private theorem iwasawaDiagonal_mem (g : GL (Fin n) 𝕜) :
    iwasawaDiagonal g ∈ posDiagonalSubgroup (Fin n) ℝ :=
  mem_posDiagonalSubgroup_iff.2 ⟨_,
    fun i ↦ (RCLike.pos_iff.1
      (iwasawaTriangular_diag_pos g i)).1,
    coe_iwasawaDiagonal g⟩

/-- Read over {lean}`𝕜`, the positive diagonal factor of {lean}`g` is the diagonal of $`k^{-1} g`.
-/
private theorem coe_map_iwasawaDiagonal (g : GL (Fin n) 𝕜) :
    (GeneralLinearGroup.map (algebraMap ℝ 𝕜) (iwasawaDiagonal g) : Matrix (Fin n) (Fin n) 𝕜) =
      diagonal fun i => (iwasawaTriangular g : Matrix (Fin n) (Fin n) 𝕜) i i := by
  rw [coe_map_of_mem_posDiagonalSubgroup (coe_iwasawaDiagonal g)]
  congr 1
  funext i
  obtain ⟨x, -, hx⟩ := RCLike.pos_iff_exists_ofReal.1
    (iwasawaTriangular_diag_pos g i)
  rw [← hx, RCLike.ofReal_re]

/-- The upper unitriangular factor $`a^{-1} k^{-1} g` of the Iwasawa decomposition $`g = k a u`. -/
private def iwasawaUnitriangular (g : GL (Fin n) 𝕜) : GL (Fin n) 𝕜 :=
  (GeneralLinearGroup.map (algebraMap ℝ 𝕜) (iwasawaDiagonal g))⁻¹ * iwasawaTriangular g

private theorem iwasawaUnitriangular_mem (g : GL (Fin n) 𝕜) :
    iwasawaUnitriangular g ∈ upperUnitriangularGroup (Fin n) 𝕜 := by
  have htri := (PosUpperTriangularGroup.mem_iff.mp (iwasawaTriangular_mem g)).1
  rw [UpperUnitriangularGroup.mem_iff, iwasawaUnitriangular, Units.val_mul,
    coe_inv_of_coe_eq_diagonal (coe_map_iwasawaDiagonal g), isUpperUnitriangular_def]
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [diagonal_mul, htri hji, mul_zero]
  · rw [diagonal_mul, Pi.inv_apply, inv_mul_cancel₀ (iwasawaTriangular_diag_pos g i).ne']

/-- The Iwasawa factors of $`k a u` are {lean}`k`, {lean}`a` and {lean}`u`. -/
private theorem iwasawa_mul_mul {k : GL (Fin n) 𝕜} {a : GL (Fin n) ℝ} {u : GL (Fin n) 𝕜}
    (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜)) (ha : a ∈ posDiagonalSubgroup (Fin n) ℝ)
    (hu : u ∈ upperUnitriangularGroup (Fin n) 𝕜) :
    iwasawaUnitary (k * GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u) = k ∧
      iwasawaDiagonal (k * GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u) = a ∧
      iwasawaUnitriangular (k * GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u) = u := by
  have hK : iwasawaUnitary (k * GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u) = k := by
    rw [mul_assoc]
    exact iwasawaUnitary_mul hk (map_mul_mem_posUpperTriangularGroup ha hu)
  have hT : iwasawaTriangular (k * GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u) =
      GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u := by
    rw [iwasawaTriangular, hK, mul_assoc, inv_mul_cancel_left]
  obtain ⟨d, -, had⟩ := mem_posDiagonalSubgroup_iff.1 ha
  have hA : iwasawaDiagonal (k * GeneralLinearGroup.map (algebraMap ℝ 𝕜) a * u) = a := by
    refine Units.ext ?_
    rw [coe_iwasawaDiagonal, hT, had, Units.val_mul, coe_map_of_mem_posDiagonalSubgroup had]
    congr 1
    funext i
    rw [diagonal_mul, (UpperUnitriangularGroup.mem_iff.1 hu).apply_diag, mul_one,
      RCLike.ofReal_re]
  refine ⟨hK, hA, ?_⟩
  rw [iwasawaUnitriangular, hA, hT, inv_mul_cancel_left]

/-- *The unitary factor depends continuously on $`g`.* Its graph is closed, since $`k` is the
unitary factor of $`g` exactly when $`k^{-1} g` is upper triangular with nonnegative diagonal, and
it takes values in the compact group $`K`. -/
private theorem continuous_iwasawaUnitary : Continuous (iwasawaUnitary (𝕜 := 𝕜) (n := n)) := by
  have : CompactSpace (unitarySubgroup (GL (Fin n) 𝕜)) :=
    isCompact_iff_compactSpace.1 GeneralLinearGroup.isCompact_unitarySubgroup
  let f : GL (Fin n) 𝕜 → unitarySubgroup (GL (Fin n) 𝕜) :=
    fun g => ⟨iwasawaUnitary g, iwasawaUnitary_mem g⟩
  have hgraph : f.graph = (fun p : GL (Fin n) 𝕜 × unitarySubgroup (GL (Fin n) 𝕜) ↦
      (p.2 : GL (Fin n) 𝕜)⁻¹ * p.1) ⁻¹'
        (posUpperTriangularGroup (Fin n) 𝕜 : Set (GL (Fin n) 𝕜)) := by
    ext ⟨g, x⟩
    simp only [Function.mem_graph, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro rfl
      exact iwasawaTriangular_mem g
    · intro hx
      apply Subtype.ext
      have h := iwasawaUnitary_mul x.property hx
      rwa [mul_inv_cancel_left] at h
  have hclosed : IsClosed f.graph := by
    rw [hgraph]
    exact (isClosed_posUpperTriangularGroup (Fin n) 𝕜).preimage
      ((continuous_subtypeVal.comp continuous_snd).inv.mul continuous_fst)
  exact continuous_subtypeVal.comp (continuous_of_isClosed_graph hclosed)

variable (𝕜 n) in
/-- *The Iwasawa decomposition of $`\operatorname{GL} n \mathbb{k}`*, for $`\mathbb{k} = \mathbb{R}`
or $`\mathbb{C}`. Multiplication $`(k, a, u) \mapsto k a u` is a homeomorphism from the product of
the unitary group (the orthogonal group when $`\mathbb{k} = \mathbb{R}`), the positive real diagonal
subgroup and the upper unitriangular group onto $`\operatorname{GL} n \mathbb{k}`. The real diagonal
factor acts through {lean}`Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap ℝ 𝕜)`.
-/
def iwasawaHomeomorph :
    unitarySubgroup (GL (Fin n) 𝕜) × posDiagonalSubgroup (Fin n) ℝ ×
        upperUnitriangularGroup (Fin n) 𝕜 ≃ₜ GL (Fin n) 𝕜 where
  toFun x := (x.1 : GL (Fin n) 𝕜) *
    GeneralLinearGroup.map (algebraMap ℝ 𝕜) (x.2.1 : GL (Fin n) ℝ) * (x.2.2 : GL (Fin n) 𝕜)
  invFun g := (⟨iwasawaUnitary g, iwasawaUnitary_mem g⟩,
    ⟨iwasawaDiagonal g, iwasawaDiagonal_mem g⟩,
    ⟨iwasawaUnitriangular g, iwasawaUnitriangular_mem g⟩)
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨a, ha⟩, ⟨u, hu⟩⟩
    obtain ⟨hK, hA, hU⟩ := iwasawa_mul_mul hk ha hu
    -- `invFun` produces the three factors of its argument, here `k * a * u`
    exact Prod.ext (Subtype.ext hK) (Prod.ext (Subtype.ext hA) (Subtype.ext hU))
  right_inv g := by
    -- `toFun` multiplies the three factors that `invFun` produces, as elements of `GL n 𝕜`
    change iwasawaUnitary g * GeneralLinearGroup.map (algebraMap ℝ 𝕜) (iwasawaDiagonal g) *
      iwasawaUnitriangular g = g
    rw [iwasawaUnitriangular, mul_assoc, mul_inv_cancel_left, iwasawaTriangular,
      mul_inv_cancel_left]
  continuous_toFun := by
    have := (RCLike.continuous_ofReal (K := 𝕜)).generalLinearGroup_map (n := Fin n)
    fun_prop
  continuous_invFun := by
    have hK := continuous_iwasawaUnitary (𝕜 := 𝕜) (n := n)
    have hT : Continuous (iwasawaTriangular (𝕜 := 𝕜) (n := n)) := hK.inv.mul continuous_id
    have hdiag (i : Fin n) : Continuous fun g : GL (Fin n) 𝕜 =>
        RCLike.re ((iwasawaTriangular g : Matrix (Fin n) (Fin n) 𝕜) i i) :=
      RCLike.continuous_re.comp ((Units.continuous_val.comp hT).matrix_elem i i)
    have hA : Continuous (iwasawaDiagonal (𝕜 := 𝕜) (n := n)) :=
      Units.continuous_iff.2
        ⟨((continuous_pi hdiag).matrix_diagonal).congr fun g => (coe_iwasawaDiagonal g).symm,
          ((continuous_pi fun i => (hdiag i).inv₀ fun g =>
            (RCLike.pos_iff.1
              (iwasawaTriangular_diag_pos g i)).1.ne').matrix_diagonal).congr
            fun g => (coe_inv_iwasawaDiagonal g).symm⟩
    have hU : Continuous (iwasawaUnitriangular (𝕜 := 𝕜) (n := n)) :=
      (((RCLike.continuous_ofReal (K := 𝕜)).generalLinearGroup_map (n := Fin n)).comp hA).inv.mul
        hT
    exact (hK.subtype_mk _).prodMk ((hA.subtype_mk _).prodMk (hU.subtype_mk _))

/-- The Iwasawa decomposition multiplies its three factors. -/
@[simp]
theorem iwasawaHomeomorph_apply
    (x : unitarySubgroup (GL (Fin n) 𝕜) × posDiagonalSubgroup (Fin n) ℝ ×
      upperUnitriangularGroup (Fin n) 𝕜) :
    iwasawaHomeomorph 𝕜 n x = (x.1 : GL (Fin n) 𝕜) *
      GeneralLinearGroup.map (algebraMap ℝ 𝕜) (x.2.1 : GL (Fin n) ℝ) * (x.2.2 : GL (Fin n) 𝕜) :=
  (rfl)

private lemma iwasawaHomeomorph_symm_apply (g : GL (Fin n) 𝕜) :
    (iwasawaHomeomorph 𝕜 n).symm g =
      (⟨iwasawaUnitary g, iwasawaUnitary_mem g⟩,
        ⟨iwasawaDiagonal g, iwasawaDiagonal_mem g⟩,
        ⟨iwasawaUnitriangular g, iwasawaUnitriangular_mem g⟩) := by
  -- This is the accessor for the inverse function defined by `iwasawaHomeomorph`; the
  -- `Homeomorph.symm` application reduces directly to that defining tuple of subgroup elements.
  rfl

/-- The unitary factor is characterized by the positive upper-triangular remainder. -/
theorem iwasawaHomeomorph_symm_unitary_eq_iff (g k : GL (Fin n) 𝕜)
    (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜)) :
    (((iwasawaHomeomorph 𝕜 n).symm g).1 : GL (Fin n) 𝕜) = k ↔
      ((k⁻¹ * g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular ∧
        ∀ i, 0 < ((k⁻¹ * g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) i i := by
  rw [iwasawaHomeomorph_symm_apply]
  constructor
  · rintro rfl
    exact ⟨(PosUpperTriangularGroup.mem_iff.mp (iwasawaTriangular_mem g)).1,
      iwasawaTriangular_diag_pos g⟩
  · intro hb
    simpa only [mul_inv_cancel_left] using
      (iwasawaUnitary_mul (k := k) (b := k⁻¹ * g) hk
        (PosUpperTriangularGroup.mem_iff.mpr hb))

/-- The unitary Iwasawa factor is equivariant for left multiplication by unitary matrices: the
unitary factor of $`k \cdot g` is {lean}`k` times the unitary factor of {lean}`g`. -/
private theorem iwasawaHomeomorph_symm_mul_fst {k : GL (Fin n) 𝕜}
    (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜)) (g : GL (Fin n) 𝕜) :
    (((iwasawaHomeomorph 𝕜 n).symm (k * g)).1 : GL (Fin n) 𝕜) =
      k * ((iwasawaHomeomorph 𝕜 n).symm g).1 := by
  have hK := ((iwasawaHomeomorph 𝕜 n).symm g).1.property
  rw [iwasawaHomeomorph_symm_unitary_eq_iff _ _ (mul_mem hk hK), _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]
  exact (iwasawaHomeomorph_symm_unitary_eq_iff g _ hK).mp rfl

/-- The real diagonal factor consists of the real parts of the triangular remainder's diagonal. -/
theorem coe_iwasawaHomeomorph_symm_diagonal (g : GL (Fin n) 𝕜) :
    ((((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun i ↦ RCLike.re
        (Units.val ((((iwasawaHomeomorph 𝕜 n).symm g).1 : GL (Fin n) 𝕜)⁻¹ * g) i i)) := by
  rw [iwasawaHomeomorph_symm_apply]
  exact coe_iwasawaDiagonal g

/-- The unitriangular factor is the triangular remainder divided on the left by its diagonal. -/
theorem coe_iwasawaHomeomorph_symm_unitriangular (g : GL (Fin n) 𝕜) :
    (((iwasawaHomeomorph 𝕜 n).symm g).2.2 : GL (Fin n) 𝕜) =
      (GeneralLinearGroup.map (algebraMap ℝ 𝕜)
        (((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ))⁻¹ *
          ((((iwasawaHomeomorph 𝕜 n).symm g).1 : GL (Fin n) 𝕜)⁻¹ * g) := by
  rw [iwasawaHomeomorph_symm_apply]
  simp only [iwasawaUnitriangular, iwasawaTriangular]

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti

/-- *Every invertible matrix over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` is uniquely $`k a u`*,
with $`k` unitary, $`a` real diagonal with positive diagonal entries and $`u` upper unitriangular.
-/
theorem existsUnique_iwasawa {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (g : GL (Fin n) 𝕜) :
    ∃! x : unitarySubgroup (GL (Fin n) 𝕜) × posDiagonalSubgroup (Fin n) ℝ ×
        upperUnitriangularGroup (Fin n) 𝕜,
      (x.1 : GL (Fin n) 𝕜) * map (algebraMap ℝ 𝕜) (x.2.1 : GL (Fin n) ℝ) *
        (x.2.2 : GL (Fin n) 𝕜) = g :=
  (iwasawaHomeomorph 𝕜 n).bijective.existsUnique g

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The *unitary Iwasawa factor* of an invertible matrix {lean}`g`, the first factor of
{name}`TauCeti.iwasawaHomeomorph`, as an element of the unitary group (the orthogonal group when
$`\mathbb{k} = \mathbb{R}`). Its columns are the Gram–Schmidt orthonormalisation of the columns of
{lean}`g`. -/
def iwasawaUnitaryFactor (g : GL (Fin n) 𝕜) : unitaryGroup (Fin n) 𝕜 :=
  unitarySubgroupUnitsEquiv ((iwasawaHomeomorph 𝕜 n).symm g).1

theorem coe_iwasawaUnitaryFactor (g : GL (Fin n) 𝕜) :
    (g.iwasawaUnitaryFactor : Matrix (Fin n) (Fin n) 𝕜) =
      ((((iwasawaHomeomorph 𝕜 n).symm g).1 : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) :=
  (rfl)

/-- The unitary Iwasawa factor depends continuously on the matrix. -/
theorem continuous_iwasawaUnitaryFactor :
    Continuous (iwasawaUnitaryFactor (𝕜 := 𝕜) (n := n)) :=
  ((unitarySubgroupUnitsContinuousMulEquiv (Matrix (Fin n) (Fin n) 𝕜)).continuous.comp
    (continuous_fst.comp (iwasawaHomeomorph 𝕜 n).symm.continuous)).congr fun _ ↦
      unitarySubgroupUnitsContinuousMulEquiv_apply _

/-- The unitary Iwasawa factor is equivariant for left multiplication by unitary matrices. -/
@[simp]
theorem iwasawaUnitaryFactor_toUnits_mul (g : GL (Fin n) 𝕜) (A : unitaryGroup (Fin n) 𝕜) :
    iwasawaUnitaryFactor (Unitary.toUnits A * g) = A * g.iwasawaUnitaryFactor := by
  have hA : Unitary.toUnits A ∈ unitarySubgroup (GL (Fin n) 𝕜) :=
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr (by simp)
  refine Subtype.ext ?_
  rw [coe_iwasawaUnitaryFactor, iwasawaHomeomorph_symm_mul_fst hA, Units.val_mul,
    Unitary.val_toUnits_apply, Submonoid.coe_mul, coe_iwasawaUnitaryFactor]

/-- Removing a unitary matrix {lean}`U` from {lean}`g` on the left gives the matrix
$`\operatorname{star}(U) \cdot g`. -/
private theorem coe_inv_toUnits_mul (U : unitaryGroup (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    (((Unitary.toUnits U)⁻¹ * g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
      star (U : Matrix (Fin n) (Fin n) 𝕜) * g := by
  rw [Units.val_mul, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- *Characterization of the unitary Iwasawa factor.* The unitary Iwasawa factor of {lean}`g` is the
unitary matrix {lean}`U` for which the remainder $`\operatorname{star}(U) \cdot g` is upper
triangular with positive diagonal. -/
theorem iwasawaUnitaryFactor_eq_iff (g : GL (Fin n) 𝕜) (U : unitaryGroup (Fin n) 𝕜) :
    g.iwasawaUnitaryFactor = U ↔
      (star (U : Matrix (Fin n) (Fin n) 𝕜) * g).IsUpperTriangular ∧
        ∀ i, 0 < (star (U : Matrix (Fin n) (Fin n) 𝕜) * g) i i := by
  have hU : Unitary.toUnits U ∈ unitarySubgroup (GL (Fin n) 𝕜) :=
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mpr (by simp)
  rw [← coe_inv_toUnits_mul, ← iwasawaHomeomorph_symm_unitary_eq_iff _ _ hU, ← Units.val_inj,
    Unitary.val_toUnits_apply, ← coe_iwasawaUnitaryFactor, Subtype.coe_inj]

/-- The unitary Iwasawa factor of the identity matrix is $`1`. -/
@[simp]
theorem iwasawaUnitaryFactor_one : iwasawaUnitaryFactor (1 : GL (Fin n) 𝕜) = 1 := by
  rw [iwasawaUnitaryFactor_eq_iff, OneMemClass.coe_one, star_one, Units.val_one, Matrix.one_mul]
  exact ⟨blockTriangular_one, fun i ↦ by simp⟩

/-- The unitary Iwasawa factor of a unitary matrix is the matrix itself. -/
@[simp]
theorem iwasawaUnitaryFactor_toUnits (A : unitaryGroup (Fin n) 𝕜) :
    iwasawaUnitaryFactor (Unitary.toUnits A) = A := by
  simpa using iwasawaUnitaryFactor_toUnits_mul 1 A

/-- The remainder $`\operatorname{star}(U) \cdot g` of {lean}`g` after its unitary Iwasawa factor
$`U` is upper triangular. -/
theorem star_iwasawaUnitaryFactor_mul_isUpperTriangular (g : GL (Fin n) 𝕜) :
    (star (g.iwasawaUnitaryFactor : Matrix (Fin n) (Fin n) 𝕜) * g).IsUpperTriangular :=
  ((iwasawaUnitaryFactor_eq_iff g _).mp rfl).1

/-- The remainder $`\operatorname{star}(U) \cdot g` of {lean}`g` after its unitary Iwasawa factor
$`U` has positive diagonal. -/
theorem star_iwasawaUnitaryFactor_mul_diag_pos (g : GL (Fin n) 𝕜) (i : Fin n) :
    0 < (star (g.iwasawaUnitaryFactor : Matrix (Fin n) (Fin n) 𝕜) * g) i i :=
  ((iwasawaUnitaryFactor_eq_iff g _).mp rfl).2 i

/-- Two invertible matrices {lean}`g` and {lean}`h` have the same unitary Iwasawa factor exactly
when $`h^{-1} \cdot g` is upper triangular with positive diagonal. -/
theorem iwasawaUnitaryFactor_eq_iwasawaUnitaryFactor_iff (g h : GL (Fin n) 𝕜) :
    g.iwasawaUnitaryFactor = h.iwasawaUnitaryFactor ↔
      h⁻¹ * g ∈ posUpperTriangularGroup (Fin n) 𝕜 := by
  set k : GL (Fin n) 𝕜 := Unitary.toUnits h.iwasawaUnitaryFactor
  have hcoe (x : GL (Fin n) 𝕜) : ((k⁻¹ * x : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
      star (h.iwasawaUnitaryFactor : Matrix (Fin n) (Fin n) 𝕜) * x :=
    coe_inv_toUnits_mul _ x
  -- The remainder `k⁻¹ * h` of `h` after its unitary factor `k` is positive upper triangular.
  have hb : k⁻¹ * h ∈ posUpperTriangularGroup (Fin n) 𝕜 := by
    rw [PosUpperTriangularGroup.mem_iff, hcoe]
    exact (iwasawaUnitaryFactor_eq_iff h _).mp rfl
  -- So `k⁻¹ * g` is positive upper triangular iff `(k⁻¹ * h)⁻¹ * (k⁻¹ * g) = h⁻¹ * g` is.
  rw [iwasawaUnitaryFactor_eq_iff, ← hcoe, ← PosUpperTriangularGroup.mem_iff,
    ← (posUpperTriangularGroup (Fin n) 𝕜).mul_mem_cancel_left (inv_mem hb), ← mul_assoc,
    _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right]

/-- The first column of an invertible matrix {lean}`g` is the first column of its unitary Iwasawa
factor $`U`, scaled by the top-left entry of the upper triangular remainder
$`\operatorname{star}(U) \cdot g`, which is positive
({name}`star_iwasawaUnitaryFactor_mul_diag_pos`). -/
theorem col_zero_eq_smul_col_zero_iwasawaUnitaryFactor {n : ℕ} (g : GL (Fin (n + 1)) 𝕜) :
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜).col 0 =
      (star (g.iwasawaUnitaryFactor : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) * g) 0 0 •
        (g.iwasawaUnitaryFactor : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜).col 0 := by
  set U := (g.iwasawaUnitaryFactor : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) with hUdef
  -- The remainder `b = star U * g` is upper triangular, so its first column is `b 0 0 • e₀`.
  have hT := star_iwasawaUnitaryFactor_mul_isUpperTriangular g
  rw [← hUdef] at hT
  have hcol : (star U * g).col 0 = (star U * g) 0 0 • Pi.single 0 1 := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [col_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero,
        hT (Fin.pos_iff_ne_zero.mpr hi)]
  -- Since `U` is unitary, `g = U * (star U * g)`.
  have hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = U * (star U * g) := by
    rw [← Matrix.mul_assoc, Unitary.mul_star_self_of_mem g.iwasawaUnitaryFactor.property,
      Matrix.one_mul]
  conv_lhs => rw [hg]
  rw [col_mul_eq_mulVec_col, hcol, mulVec_smul, mulVec_single_one]

/-- If the first column $`c` of {lean}`g` has Hermitian length one,
$`\operatorname{star}(c) \cdot c = 1`, it is also the first column of the unitary Iwasawa factor of
{lean}`g`. In general the first column of {lean}`g` is a positive multiple of that column, the first
vector of the Gram–Schmidt process ({name}`col_zero_eq_smul_col_zero_iwasawaUnitaryFactor`,
{name}`star_iwasawaUnitaryFactor_mul_diag_pos`). -/
theorem col_zero_iwasawaUnitaryFactor {n : ℕ} (g : GL (Fin (n + 1)) 𝕜)
    (hg : star ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜).col 0) ⬝ᵥ
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜).col 0 = 1) :
    (g.iwasawaUnitaryFactor : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜).col 0 =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜).col 0 := by
  set U := (g.iwasawaUnitaryFactor : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) with hUdef
  -- The scaling factor is a positive real number `x`.
  have hpos := star_iwasawaUnitaryFactor_mul_diag_pos g 0
  rw [← hUdef] at hpos
  obtain ⟨x, hx, hxb⟩ := RCLike.pos_iff_exists_ofReal.mp hpos
  have hcol : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜).col 0 = (x : 𝕜) • U.col 0 := by
    rw [hxb]
    exact col_zero_eq_smul_col_zero_iwasawaUnitaryFactor g
  -- The first column of the unitary `U` is a unit vector.
  have hU : star (U.col 0) ⬝ᵥ U.col 0 = 1 := by
    have h : (star U * U) 0 0 = 1 := by
      rw [Unitary.star_mul_self_of_mem g.iwasawaUnitaryFactor.property, one_apply_eq]
    simpa [Matrix.mul_apply, dotProduct, Matrix.star_apply] using h
  -- So the squared length of `x • U.col 0` is `x * x`, which must be `1`.
  have hsq : star ((x : 𝕜) • U.col 0) ⬝ᵥ ((x : 𝕜) • U.col 0) = ((x * x : ℝ) : 𝕜) := by
    simp only [star_smul, smul_dotProduct, dotProduct_smul, hU, RCLike.star_def,
      RCLike.conj_ofReal, smul_eq_mul, mul_one, RCLike.ofReal_mul]
  have hxx : x * x = 1 := by
    rw [← hcol, hg] at hsq
    exact_mod_cast hsq.symm
  have hx1 : x = 1 := by nlinarith
  rw [hcol, hx1, RCLike.ofReal_one, one_smul]

end Matrix.GeneralLinearGroup
