/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermitian part of the Lie algebra of a reindexed matrix group

For a closed subgroup $`H` of $`\operatorname{GL} n \mathbb{k}` and an equivalence $`e : n \simeq p`
of index types, the image of $`H` under reindexing {name}`Equiv.reindexGL` $`e` $`𝕜`, a
multiplicative equivalence $`\operatorname{GL}(n, 𝕜) \simeq_* \operatorname{GL}(p, 𝕜)` is closed
({name}`Equiv.isClosed_map_reindexGL`). Reindexing commutes with the matrix exponential
({name}`Matrix.exp_reindex`) and preserves Hermitian matrices, so the Hermitian part
{name}`Subgroup.hermitianLieSubmodule` of the Lie algebra of the reindexed group, the space
$`\mathfrak{p}` of the Cartan decomposition {name}`Subgroup.cartanHomeomorphOfIsClosed`, consists of
the reindexed Hermitian matrices of the Lie algebra of $`H`
({forward}`Subgroup.mem_hermitianLieSubmodule_map_reindexGL_iff`).

Consequently, when a closed transpose-stable $`H \le \operatorname{GL}(N, \mathbb{R})` is the
reindexing of a closed $`H' \le \operatorname{GL}(p, \mathbb{R})` along
$`e : p \simeq \operatorname{Fin} N`, the reindexing of a factorization $`k \cdot \exp Y` with
$`k \in H'` orthogonal and $`Y \in \mathfrak{p}_{H'}` gives the Cartan coordinates in the model
$`\operatorname{ofSubgroup}(H)`
({forward}`TauCeti.FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq_reindex`).
-/

public section

open Matrix

namespace Subgroup

variable {n p 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {e : n ≃ p} {H : Subgroup (GL n 𝕜)}

/-- *The Hermitian part of the Lie algebra of a reindexed closed matrix group*: for {lean}`H`
closed, a matrix {lean}`X` lies in $`\mathfrak{p}` of the reindexed group exactly when reindexing it
back gives an element of $`\mathfrak{p}_H`. -/
theorem mem_hermitianLieSubmodule_map_reindexGL_iff (hH : IsClosed (H : Set (GL n 𝕜)))
    {X : Matrix p p 𝕜} :
    X ∈ (H.map (e.reindexGL 𝕜 : GL n 𝕜 →* GL p 𝕜)).hermitianLieSubmodule ↔
      reindex e.symm e.symm X ∈ H.hermitianLieSubmodule := by
  rw [mem_hermitianLieSubmodule_iff (Equiv.isClosed_map_reindexGL hH),
    mem_hermitianLieSubmodule_iff hH, isHermitian_reindex_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  -- an element `h` of the reindexed group corresponds to `e.symm.reindexGL 𝕜 h ∈ H`
  constructor
  · rintro ⟨h, hh, hhX⟩
    refine ⟨e.symm.reindexGL 𝕜 h, Equiv.mem_map_reindexGL_iff.1 hh, ?_⟩
    rw [Equiv.coe_reindexGL, hhX]
    simpa [reindex_apply, submatrix_smul] using (exp_reindex e.symm (t • X)).symm
  · rintro ⟨h, hh, hhX⟩
    refine ⟨e.reindexGL 𝕜 h, mem_map_of_mem _ hh, ?_⟩
    rw [Equiv.coe_reindexGL, hhX]
    simpa [reindex_apply, submatrix_smul] using (exp_reindex e (t • reindex e.symm e.symm X)).symm

end Subgroup

namespace TauCeti

/-- *The Cartan coordinates in the model of a reindexed matrix group.* Let
$`H \le \operatorname{GL}(N, \mathbb{R})` be the reindexing along {lean}`e : p ≃ Fin N` of a closed
subgroup $`H' \le \operatorname{GL}(p, \mathbb{R})`. If {lean}`g` is the reindexing of
$`k \cdot \exp Y` with $`k \in H'` orthogonal and $`Y \in \mathfrak{p}_{H'}`, then the Cartan
coordinates of {lean}`g` in the model $`\operatorname{ofSubgroup}(H)` are the reindexed {lean}`k`
and {lean}`Y`. -/
theorem FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq_reindex {p : Type*}
    [Fintype p] [DecidableEq p] {N : ℕ} {H : Subgroup (GL (Fin N) ℝ)}
    (hH : IsClosed (H : Set (GL (Fin N) ℝ))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) {e : p ≃ Fin N} {H' : Subgroup (GL p ℝ)}
    (hH' : IsClosed (H' : Set (GL p ℝ))) (he : H = H'.map (e.reindexGL ℝ : GL p ℝ →* GL (Fin N) ℝ))
    {g : H} {k : GL p ℝ} (hkH : k ∈ H') (hk : k ∈ unitarySubgroup (GL p ℝ))
    {Y : Matrix p p ℝ} (hY : Y ∈ H'.hermitianLieSubmodule)
    (hg : ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      reindex e e ((k : Matrix p p ℝ) * NormedSpace.exp Y)) :
    ((((ofSubgroup H hH hstar hfin).cartanHomeomorph.symm g).1 : GL (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) = reindex e e (k : Matrix p p ℝ) ∧
      ((ofSubgroup H hH hstar hfin).cartanHomeomorph.symm g).2.val = reindex e e Y := by
  subst he
  -- the reindexed factors are orthogonal in the reindexed group, respectively lie in its `𝔭`
  have hkH' : e.reindexGL ℝ k ∈ H'.map (e.reindexGL ℝ : GL p ℝ →* GL (Fin N) ℝ) :=
    Subgroup.mem_map_of_mem _ hkH
  have hk' : e.reindexGL ℝ k ∈ unitarySubgroup (GL (Fin N) ℝ) :=
    Equiv.map_reindexGL_unitarySubgroup e ℝ ▸ Subgroup.mem_map_of_mem _ hk
  have hY' : reindex e e Y ∈
      (H'.map (e.reindexGL ℝ : GL p ℝ →* GL (Fin N) ℝ)).hermitianLieSubmodule := by
    rwa [Subgroup.mem_hermitianLieSubmodule_map_reindexGL_iff hH', ← Matrix.reindex_symm,
      Equiv.symm_apply_apply]
  rw [ofSubgroup_cartanHomeomorph_symm_eq hH hstar hfin hkH' hk' hY' (by
    rw [hg, exp_reindex]
    simp [Matrix.reindex_apply, submatrix_mul_equiv])]
  exact ⟨by rw [Equiv.coe_reindexGL]; rfl, rfl⟩

end TauCeti
