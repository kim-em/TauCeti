/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Reindex
public import TauCeti.Analysis.Matrix.Cartan.Closed.Symplectic
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Cartan
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan decompositions of the matrix models of $`\operatorname{Sp}(2n, \mathbb{R})` and
$`\operatorname{GL}(n, \mathbb{C})`

The real symplectic group $`\operatorname{Sp}(2n, \mathbb{R})` and the realification
$`C_{\mathbb{R}}` of $`\operatorname{GL}(n, \mathbb{C})`, written on {forward_lean}`Fin (n + n)` as
{forward_lean}`TauCeti.GLSymplecticFin n ℝ` and {forward_lean}`TauCeti.realifyRangeFin n`, are
global matrix-cover models of themselves ({name}`TauCeti.FiniteCartanMatrixModel.symplectic`,
{name}`TauCeti.FiniteCartanMatrixModel.realifiedGL`). The generic theory of a model gives each a
Cartan decomposition $`K \times \mathfrak{p}_H \simeq_{t} H` and a Cartan automorphism. Both groups
also have direct Cartan decompositions on the index type {forward_lean}`Fin n ⊕ Fin n`,
$`U(n) \times \mathfrak{p} \simeq_{t} H`, $`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp(X)`
({name}`TauCeti.GLSymplectic.cartanHomeomorph`,
{name}`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`), whose coordinates are the polar factors.
This file shows that the two constructions agree, after reindexing along
{forward_lean}`(finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))`
({name}`TauCeti.GLSymplecticFin.mulEquivGLSymplectic`, {name}`TauCeti.realifyRangeFinMulEquiv`).

* *The space $`\mathfrak{p}_H`.* It consists of the symmetric matrices whose back-reindexing lies in
  the symplectic Lie algebra $`\mathfrak{sp}(2n, \mathbb{R})`
  ({forward}`TauCeti.GLSymplecticFin.mem_hermitianLieSubmodule_iff`), respectively of the symmetric
  matrices commuting with {name}`TauCeti.JFin`
  ({forward}`TauCeti.mem_hermitianLieSubmodule_realifyRangeFin_iff`).
* *The polar coordinates.* The $`K`- and $`\mathfrak{p}_H`-coordinates of $`g` in the model are the
  reindexed realified unitary coordinate and the reindexed symmetric coordinate of the direct
  decomposition: the orthogonal polar factor of $`g` and the logarithm of its positive polar factor
  $`\sqrt{g^T g}`.
* *The Cartan automorphism.* On $`\operatorname{Sp}(2n, \mathbb{R})` it is the symplectic
  inverse-transpose involution {name}`TauCeti.GLSymplectic.cartanInvolution`, conjugation by $`J`;
  on $`C_{\mathbb{R}}` it is the realification of $`A \mapsto (A^*)^{-1}` on
  $`\operatorname{GL}(n, \mathbb{C})`.

The coordinates are compared through the uniqueness of the Cartan decomposition of the model of a
reindexed group
({name}`TauCeti.FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq_reindex`): the reindexed
direct factorization $`g = \operatorname{realify}(U) \cdot \exp X` is a factorization in the model.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I, Section 17 and Chapter VI, Section 2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

variable {n : ℕ}

/-! ### The spaces $`\mathfrak{p}_H` -/

/-- *The space $`\mathfrak{p}` of $`\operatorname{Sp}(2n, \mathbb{R})` on {lean}`Fin (n + n)`*: the
symmetric matrices whose back-reindexing along {name}`finSumFinEquiv` lies in the symplectic Lie
algebra $`\mathfrak{sp}(2n, \mathbb{R})`. -/
theorem GLSymplecticFin.mem_hermitianLieSubmodule_iff {X : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} :
    X ∈ (GLSymplecticFin n ℝ).hermitianLieSubmodule ↔
      X.IsHermitian ∧
        reindex finSumFinEquiv.symm finSumFinEquiv.symm X ∈ LieAlgebra.Symplectic.sp (Fin n) ℝ := by
  rw [GLSymplecticFin_eq_map_reindexGL,
    Subgroup.mem_hermitianLieSubmodule_map_reindexGL_iff (isClosed_GLSymplectic (Fin n) ℝ),
    GLSymplectic.mem_hermitianLieSubmodule_iff, isHermitian_reindex_iff]

/-- *The space $`\mathfrak{p}` of the realified $`\operatorname{GL}(n, \mathbb{C})` on
{lean}`Fin (n + n)`*: the symmetric matrices commuting with {name}`TauCeti.JFin`. -/
theorem mem_hermitianLieSubmodule_realifyRangeFin_iff
    {X : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} :
    X ∈ (realifyRangeFin n).hermitianLieSubmodule ↔ X.IsHermitian ∧ Commute (JFin n ℝ) X := by
  rw [realifyRangeFin_def,
    Subgroup.mem_hermitianLieSubmodule_map_reindexGL_iff (isClosed_range_realify (Fin n) ℂ),
    mem_hermitianLieSubmodule_range_realify_iff, isHermitian_reindex_iff,
    ← commute_reindex_J_iff, Matrix.reindex_apply, ← JFin_eq_submatrix]

/-! ### The real symplectic group -/

namespace FiniteCartanMatrixModel

/-- The Cartan decomposition of the model of $`\operatorname{Sp}(2n, \mathbb{R})` has the reindexed
coordinates of the direct Cartan decomposition {name}`TauCeti.GLSymplectic.cartanHomeomorph`. -/
private theorem symplectic_cartanHomeomorph_symm (g : GLSymplecticFin n ℝ) :
    ((((symplectic n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
        reindex finSumFinEquiv finSumFinEquiv (((GLSymplectic.cartanHomeomorph (Fin n)).symm
          (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).1 : Matrix (Fin n) (Fin n) ℂ).realify ∧
      ((symplectic n).cartanHomeomorph.symm g).2.val =
        reindex finSumFinEquiv finSumFinEquiv ((((GLSymplectic.cartanHomeomorph (Fin n)).symm
          (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).2 :
            selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  set q := (GLSymplectic.cartanHomeomorph (Fin n)).symm
    (GLSymplecticFin.mulEquivGLSymplectic n ℝ g) with hq
  -- the realified unitary factor of the direct decomposition is orthogonal and symplectic
  have hU := unitaryGroupEquivSymplecticInfOrthogonal_apply q.1 ▸
    (unitaryGroupEquivSymplecticInfOrthogonal q.1).property
  -- `g` is the reindexed product `realify U * exp X` of the direct decomposition
  have h := ofSubgroup_cartanHomeomorph_symm_eq_reindex (isClosed_GLSymplecticFin ℝ n)
    (fun _ ↦ star_mem_GLSymplecticFin) inferInstance (isClosed_GLSymplectic (Fin n) ℝ)
    (GLSymplecticFin_eq_map_reindexGL n ℝ) hU.1 hU.2
    (GLSymplectic.mem_hermitianLieSubmodule_iff.2
      ⟨isHermitian_iff_isSelfAdjoint.2 q.2.val.property, q.2.property⟩) (g := g)
    (by
      rw [coe_realify, Unitary.val_toUnits_apply, ← GLSymplectic.val_cartanHomeomorph_apply, hq,
        Homeomorph.apply_symm_apply, GLSymplecticFin.coe_mulEquivGLSymplectic, Equiv.coe_reindexGL]
      simp [Matrix.reindex_apply])
  rwa [coe_realify, Unitary.val_toUnits_apply] at h

/-- *The compact polar coordinate of the model of $`\operatorname{Sp}(2n, \mathbb{R})`*: the
$`K`-coordinate of {lean}`g` is the reindexed realification of the unitary coordinate of the direct
Cartan decomposition {name}`TauCeti.GLSymplectic.cartanHomeomorph`, that is, of the orthogonal polar
factor of {lean}`g` ({name}`TauCeti.GLSymplectic.realify_cartanHomeomorph_symm_apply_fst`). -/
theorem coe_symplectic_cartanHomeomorph_symm_apply_fst (g : GLSymplecticFin n ℝ) :
    ((((symplectic n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv (((GLSymplectic.cartanHomeomorph (Fin n)).symm
        (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).1 : Matrix (Fin n) (Fin n) ℂ).realify :=
  (symplectic_cartanHomeomorph_symm g).1

/-- *The symmetric polar coordinate of the model of $`\operatorname{Sp}(2n, \mathbb{R})`*: the
$`\mathfrak{p}_H`-coordinate of {lean}`g` is the reindexed symmetric coordinate of the direct Cartan
decomposition {name}`TauCeti.GLSymplectic.cartanHomeomorph`, that is, the logarithm of the positive
polar factor $`\sqrt{g^T g}` ({name}`TauCeti.GLSymplectic.coe_cartanHomeomorph_symm_apply_snd`). -/
theorem coe_symplectic_cartanHomeomorph_symm_apply_snd (g : GLSymplecticFin n ℝ) :
    ((symplectic n).cartanHomeomorph.symm g).2.val =
      reindex finSumFinEquiv finSumFinEquiv ((((GLSymplectic.cartanHomeomorph (Fin n)).symm
        (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)).2 :
          selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  (symplectic_cartanHomeomorph_symm g).2

/-- *The Cartan automorphism of the model of $`\operatorname{Sp}(2n, \mathbb{R})`* is the symplectic
inverse-transpose involution {name}`TauCeti.GLSymplectic.cartanInvolution`, conjugation by
{name}`J`. -/
theorem symplectic_cartanInvolution_apply (g : GLSymplecticFin n ℝ) :
    (symplectic n).cartanInvolution g =
      (GLSymplecticFin.mulEquivGLSymplectic n ℝ).symm
        (GLSymplectic.cartanInvolution (GLSymplecticFin.mulEquivGLSymplectic n ℝ g)) := by
  rw [symplectic_def, ofSubgroup_cartanInvolution]
  refine Subtype.ext (Units.ext ?_)
  simp [Subgroup.coe_restrictStarInv_apply, star_eq_conjTranspose]

/-! ### The realified complex general linear group -/

/-- The Cartan decomposition of the model of the realified $`\operatorname{GL}(n, \mathbb{C})` has
the reindexed coordinates of the direct Cartan decomposition
{name}`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`.
-/
private theorem realifiedGL_cartanHomeomorph_symm (g : realifyRangeFin n) :
    ((((realifiedGL n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
        reindex finSumFinEquiv finSumFinEquiv (((realifyCartanHomeomorph (Fin n)).symm
          (realifyRangeFinMulEquiv n g)).1 : Matrix (Fin n) (Fin n) ℂ).realify ∧
      ((realifiedGL n).cartanHomeomorph.symm g).2.val =
        reindex finSumFinEquiv finSumFinEquiv ((((realifyCartanHomeomorph (Fin n)).symm
          (realifyRangeFinMulEquiv n g)).2 :
            selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  set q := (realifyCartanHomeomorph (Fin n)).symm (realifyRangeFinMulEquiv n g) with hq
  -- the realified unitary factor of the direct decomposition is orthogonal
  have hU : realify (Fin n) ℂ (Unitary.toUnits q.1) ∈ unitarySubgroup (GL (Fin n ⊕ Fin n) ℝ) :=
    unitaryGroupEquivSymplecticInfOrthogonal_apply q.1 ▸
      (unitaryGroupEquivSymplecticInfOrthogonal q.1).property.2
  -- `g` is the reindexed product `realify U * exp X` of the direct decomposition
  have h := ofSubgroup_cartanHomeomorph_symm_eq_reindex (isClosed_realifyRangeFin n)
    (fun _ ↦ star_mem_realifyRangeFin) inferInstance (isClosed_range_realify (Fin n) ℂ)
    (realifyRangeFin_def n) (MonoidHom.mem_range.2 ⟨_, rfl⟩) hU
    (mem_hermitianLieSubmodule_range_realify_iff.2
      ⟨isHermitian_iff_isSelfAdjoint.2 q.2.val.property, q.2.property⟩) (g := g)
    (by
      rw [coe_realify, Unitary.val_toUnits_apply, ← val_realifyCartanHomeomorph_apply, hq,
        Homeomorph.apply_symm_apply, coe_realifyRangeFinMulEquiv, Equiv.coe_reindexGL]
      simp [Matrix.reindex_apply])
  rwa [coe_realify, Unitary.val_toUnits_apply] at h

/-- *The compact polar coordinate of the model of the realified
$`\operatorname{GL}(n, \mathbb{C})`*: the $`K`-coordinate of {lean}`g` is the reindexed
realification of the unitary coordinate of the direct Cartan decomposition
{name}`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, that is, of the orthogonal polar factor
of {lean}`g` ({name}`Matrix.GeneralLinearGroup.realify_realifyCartanHomeomorph_symm_apply_fst`). -/
theorem coe_realifiedGL_cartanHomeomorph_symm_apply_fst (g : realifyRangeFin n) :
    ((((realifiedGL n).cartanHomeomorph.symm g).1 : GL (Fin (n + n)) ℝ) :
        Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      reindex finSumFinEquiv finSumFinEquiv (((realifyCartanHomeomorph (Fin n)).symm
        (realifyRangeFinMulEquiv n g)).1 : Matrix (Fin n) (Fin n) ℂ).realify :=
  (realifiedGL_cartanHomeomorph_symm g).1

/-- *The symmetric polar coordinate of the model of the realified
$`\operatorname{GL}(n, \mathbb{C})`*: the $`\mathfrak{p}_H`-coordinate of {lean}`g` is the reindexed
symmetric coordinate of the direct Cartan decomposition
{name}`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`, that is, the logarithm of the positive
polar factor $`\sqrt{g^T g}`
({name}`Matrix.GeneralLinearGroup.coe_realifyCartanHomeomorph_symm_apply_snd`). -/
theorem coe_realifiedGL_cartanHomeomorph_symm_apply_snd (g : realifyRangeFin n) :
    ((realifiedGL n).cartanHomeomorph.symm g).2.val =
      reindex finSumFinEquiv finSumFinEquiv ((((realifyCartanHomeomorph (Fin n)).symm
        (realifyRangeFinMulEquiv n g)).2 :
          selfAdjoint (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  (realifiedGL_cartanHomeomorph_symm g).2

/-- *The Cartan automorphism of the model of the realified $`\operatorname{GL}(n, \mathbb{C})`* is
the realification of the Cartan involution $`A \mapsto (A^*)^{-1}` of
$`\operatorname{GL}(n, \mathbb{C})`. -/
theorem realifiedGL_cartanInvolution_realifyRangeFinMulEquiv_symm (A : GL (Fin n) ℂ) :
    (realifiedGL n).cartanInvolution ((realifyRangeFinMulEquiv n).symm ⟨realify (Fin n) ℂ A,
        MonoidHom.mem_range.2 ⟨A, rfl⟩⟩) =
      (realifyRangeFinMulEquiv n).symm ⟨realify (Fin n) ℂ (star A)⁻¹,
        MonoidHom.mem_range.2 ⟨_, rfl⟩⟩ := by
  rw [realifiedGL_def, ofSubgroup_cartanInvolution]
  refine Subtype.ext (Units.ext ?_)
  simp [Subgroup.coe_restrictStarInv_apply, star_eq_conjTranspose, ← realify_conjTranspose]

end FiniteCartanMatrixModel

end TauCeti
