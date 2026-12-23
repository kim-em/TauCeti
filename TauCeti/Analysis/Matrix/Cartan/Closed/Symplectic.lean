/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.Topology.Algebra.SymplecticGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The real symplectic group and the realified $`\operatorname{GL}(n, \mathbb{C})` as global
matrix-cover models

Two closed subgroups of $`\operatorname{GL}(2n, \mathbb{R})`, written on the index type
{forward_lean}`Fin (n + n)`, are global matrix-cover models of themselves
({name}`TauCeti.FiniteCartanMatrixModel.ofSubgroup`, $`\pi` the identity):

* the real symplectic group $`\operatorname{Sp}(2n, \mathbb{R})`,
  {forward_lean}`TauCeti.GLSymplecticFin n ℝ`
  ({forward}`TauCeti.FiniteCartanMatrixModel.symplectic`);
* the realification $`C_{\mathbb{R}}` of $`\operatorname{GL}(n, \mathbb{C})`, the invertible real
  matrices commuting with {name}`TauCeti.JFin` ({name}`TauCeti.realifyRangeFin`,
  {forward}`TauCeti.FiniteCartanMatrixModel.realifiedGL`).

Both are closed ({name}`TauCeti.isClosed_GLSymplecticFin`,
{name}`TauCeti.isClosed_realifyRangeFin`), stable under the transpose
({name}`TauCeti.star_mem_GLSymplecticFin`, {name}`TauCeti.star_mem_realifyRangeFin`) and path
connected ({name}`TauCeti.instPathConnectedSpaceGLSymplecticFin`,
{name}`TauCeti.instPathConnectedSpaceRealifyRangeFin`), so they have finitely many components. Their
maximal compact subgroup $`K_H = H \cap O(2n)` is the standard realification of $`U(n)`
({forward}`TauCeti.FiniteCartanMatrixModel.map_subtype_compactSubgroup_symplectic`,
{forward}`TauCeti.FiniteCartanMatrixModel.map_subtype_compactSubgroup_realifiedGL`). These are the
two matrix applications of the Cartan decomposition of a global model.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

variable (n : ℕ)

/-- *The real symplectic group $`\operatorname{Sp}(2n, \mathbb{R})` is a global matrix-cover model
of itself*, with {name}`π` the identity. The body is exposed so that the size
{lean}`(symplectic n).N` reduces to $`n + n`, which lets the coordinates in $`\mathfrak{p}_H` be
compared with {lean}`Fin (n + n)` matrices. -/
@[expose] def symplectic : FiniteCartanMatrixModel (GLSymplecticFin n ℝ) :=
  ofSubgroup _ (isClosed_GLSymplecticFin ℝ n) (fun _ ↦ star_mem_GLSymplecticFin) inferInstance

/-- Unfolding {name}`TauCeti.FiniteCartanMatrixModel.symplectic`. -/
theorem symplectic_def :
    symplectic n =
      ofSubgroup _ (isClosed_GLSymplecticFin ℝ n) (fun _ ↦ star_mem_GLSymplecticFin)
        inferInstance :=
  (rfl)

/-- *The realified $`\operatorname{GL}(n, \mathbb{C})` is a global matrix-cover model of itself*,
with {name}`π` the identity. The body is exposed so that the size {lean}`(realifiedGL n).N` reduces
to $`n + n`, which lets the coordinates in $`\mathfrak{p}_H` be compared with {lean}`Fin (n + n)`
matrices. -/
@[expose] def realifiedGL : FiniteCartanMatrixModel (realifyRangeFin n) :=
  ofSubgroup _ (isClosed_realifyRangeFin n) (fun _ ↦ star_mem_realifyRangeFin) inferInstance

/-- Unfolding {name}`TauCeti.FiniteCartanMatrixModel.realifiedGL`. -/
theorem realifiedGL_def :
    realifiedGL n =
      ofSubgroup _ (isClosed_realifyRangeFin n) (fun _ ↦ star_mem_realifyRangeFin)
        inferInstance :=
  (rfl)

/-- *The maximal compact subgroup of $`\operatorname{Sp}(2n, \mathbb{R})` is $`U(n)`*: as a subgroup
of $`\operatorname{GL}(2n, \mathbb{R})`, the compact subgroup
$`K = \operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)` of the model is the reindexed realification of
$`U(n)`. -/
theorem map_subtype_compactSubgroup_symplectic :
    (symplectic n).compactSubgroup.map (GLSymplecticFin n ℝ).subtype =
      ((unitarySubgroup (GL (Fin n) ℂ)).map (Matrix.GeneralLinearGroup.realify (Fin n) ℂ)).map
        ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ :
          GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ) := by
  rw [symplectic_def, map_subtype_compactSubgroup_ofSubgroup, inf_comm,
    GLSymplecticFin_eq_map_reindexGL, GLSymplectic.map_reindexGL_inf_unitarySubgroup]

/-- *The maximal compact subgroup of the realified $`\operatorname{GL}(n, \mathbb{C})` is $`U(n)`*:
as a subgroup of $`\operatorname{GL}(2n, \mathbb{R})`, the compact subgroup
$`K = C_{\mathbb{R}} \cap O(2n)` of the model is the reindexed realification of $`U(n)`. -/
theorem map_subtype_compactSubgroup_realifiedGL :
    (realifiedGL n).compactSubgroup.map (realifyRangeFin n).subtype =
      ((unitarySubgroup (GL (Fin n) ℂ)).map (Matrix.GeneralLinearGroup.realify (Fin n) ℂ)).map
        ((finSumFinEquiv (m := n) (n := n)).reindexGL ℝ :
          GL (Fin n ⊕ Fin n) ℝ →* GL (Fin (n + n)) ℝ) := by
  rw [realifiedGL_def, map_subtype_compactSubgroup_ofSubgroup, realifyRangeFin_def,
    unitarySubgroup_inf_map_reindexGL_range_realify]

end TauCeti.FiniteCartanMatrixModel
