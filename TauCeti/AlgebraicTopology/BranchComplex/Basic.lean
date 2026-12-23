/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.SuccPred.ENat
public import Mathlib.Order.SuccPred.WithBot
public import TauCeti.CategoryTheory.FiniteInjection
import TauCeti.Data.ENat.Lattice

set_option doc.verso true

/-!
# Branch complexes

A *branch complex* {forward}`TauCeti.BranchComplex` is a contravariant functor from the category of
finite sets and injections ($`\mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n`) to types. In the
geometric example, the rank-$`n` cells index connected components of the space of ordered
$`n`-tuples of pairwise distinct branches through a common point. An injection induces restriction
by forgetting branches. In particular, $`\mathrm{Perm}(\mathrm{Fin}\,n)` acts on rank-$`n` cells via
{forward}`TauCeti.BranchComplex.permAction`, with stabilizer
{forward}`TauCeti.BranchComplex.stabilizer` at a cell $`c`. The action depends on the restriction
maps of $`B`, so it is supplied explicitly even when two complexes share a cell type.

A branch complex is an *augmented symmetric Δ-complex* in the sense of Chan, Galatius, and Payne
(§3.2). Their indexing category includes $`[-1] = \emptyset`. Their $`p`-simplices are
$`B.\mathrm{cell}(p + 1)` for $`p \ge 0`, and the augmentation $`B.\mathrm{cell}(0)` indexes the
vertices of the cone complex.

Maps of complexes are natural transformations. {forward}`TauCeti.BranchComplex.coneDim`
distinguishes the empty complex ($`\bot`) from a complex with only rank-zero cells ($`0`).
{forward}`TauCeti.BranchComplex.dualDim` is $`\bot` in both cases.

## References

* P. Deligne, _Théorie de Hodge II_, Publ. Math. IHÉS 40 (1971), (3.1.4).
* T. de Fernex, J. Kollár, C. Xu, _The dual complex of singularities_, arXiv:1212.1675, Def. 8.
* P. Hacking, S. Keel, _Mirror symmetry and cluster algebras_, Proc. ICM 2018, Vol. 2, Def. 3-8.
* M. Chan, S. Galatius, S. Payne, _Tropical curves, graph complexes, and top weight cohomology of
  $`\mathcal{M}_g`_, J. Amer. Math. Soc. 34 (2021), 565–594, §3.2.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

/-- An augmented symmetric Δ-complex, given by a contravariant functor on finite sets and
injections, including the empty set. -/
abbrev BranchComplex.{u} := FinInjᵒᵖ ⥤ Type u

namespace BranchComplex

/-- The type of rank-{lean}`n` cells of a branch complex. -/
abbrev cell (B : BranchComplex.{u}) (n : ℕ) : Type u := B.obj (op ⟨n⟩)

/-- Restriction along an injection {lean}`Fin m ↪ Fin n`. -/
abbrev restrict (B : BranchComplex.{u}) {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) :
    B.cell m :=
  B.map (FinInj.homMk f).op c

/-- Restricting along the identity leaves the cell unchanged. -/
@[simp] theorem restrict_id (B : BranchComplex.{u}) {n : ℕ} (c : B.cell n) :
    B.restrict (Function.Embedding.refl (Fin n)) c = c := by
  simp [restrict]

/-- Restricting along a composite is successive restriction. -/
@[simp] theorem restrict_comp (B : BranchComplex.{u}) {k m n : ℕ}
    (f : Fin k ↪ Fin m) (g : Fin m ↪ Fin n) (c : B.cell n) :
    B.restrict (f.trans g) c = B.restrict f (B.restrict g c) := by
  simp [restrict]

variable {B : BranchComplex.{u}}

/-- Restricting along an equivalence and its inverse recovers the original cell. -/
@[simp]
theorem restrict_equiv_symm_restrict_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell n) :
    B.restrict e.symm.toEmbedding (B.restrict e.toEmbedding c) = c := by
  rw [← B.restrict_comp, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
    B.restrict_id]

/-- Restricting along an inverse equivalence and the equivalence recovers the original cell. -/
@[simp]
theorem restrict_equiv_restrict_equiv_symm {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell m) :
    B.restrict e.toEmbedding (B.restrict e.symm.toEmbedding c) = c :=
  restrict_equiv_symm_restrict_equiv e.symm c

/-- Permutations act on cells by restriction along the inverse permutation. -/
@[instance_reducible] def permAction (B : BranchComplex.{u}) (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (B.cell n) where
  smul σ c := B.restrict (σ⁻¹).toEmbedding c
  one_smul c := by
    -- Unfold the action to identify the restriction along the identity permutation.
    change B.restrict ((1 : Equiv.Perm (Fin n))⁻¹).toEmbedding c = c
    rw [inv_one]
    simp [Equiv.Perm.one_def]
  mul_smul σ τ c := by
    -- Unfold the action being defined so the two restrictions can be compared using composition.
    change B.restrict ((σ * τ)⁻¹ : Equiv.Perm (Fin n)).toEmbedding c =
      B.restrict (σ⁻¹).toEmbedding (B.restrict (τ⁻¹).toEmbedding c)
    rw [mul_inv_rev, Equiv.Perm.mul_def, Equiv.trans_toEmbedding, B.restrict_comp]

/-- A permutation acts on a cell by restriction along its inverse. -/
@[simp] theorem permAction_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : B.cell n) :
    letI := B.permAction n
    σ • c = B.restrict (σ⁻¹).toEmbedding c := (rfl)

/-- The subgroup fixing a cell under the permutation action of this complex. -/
def stabilizer (B : BranchComplex.{u}) {n : ℕ} (c : B.cell n) : Subgroup (Equiv.Perm (Fin n)) :=
  letI := B.permAction n
  MulAction.stabilizer (Equiv.Perm (Fin n)) c

/-- Membership in the stabilizer of a cell means fixing that cell under restriction. -/
@[simp] theorem mem_stabilizer_iff {n : ℕ} (c : B.cell n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ B.stabilizer c ↔ B.restrict σ.toEmbedding c = c := by
  let _ := B.permAction n
  rw [← inv_mem_iff, stabilizer, MulAction.mem_stabilizer_iff]
  rw [permAction_smul, inv_inv]

/-- A natural transformation commutes with restriction along injections. -/
-- Apply the restriction rule before NatTrans.naturality_apply expands it to functor maps.
@[simp↓]
theorem naturality_restrict {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) {m n : ℕ}
    (f : Fin m ↪ Fin n) (c : B₁.cell n) :
    φ.app (op ⟨m⟩) (B₁.restrict f c) = B₂.restrict f (φ.app (op ⟨n⟩) c) :=
  φ.naturality_apply (FinInj.homMk f).op c

/-- The supremum of ranks with nonempty cells, or {lean}`(⊥ : WithBot ℕ∞)` for the empty complex.
This is the intended dimension of the cone complex. -/
noncomputable def coneDim (B : BranchComplex.{u}) : WithBot ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (B.cell n)), (n : WithBot ℕ∞)

/-- The supremum of $`n` with {lean}`B.cell` at $`n + 1` nonempty, or {lean}`(⊥ : WithBot ℕ∞)` if
there are no such cells. This is the intended dimension of the dual complex. -/
noncomputable def dualDim (B : BranchComplex.{u}) : WithBot ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (B.cell (n + 1))), (n : WithBot ℕ∞)

/-- Any rank with a nonempty cell bounds {name}`coneDim` from below. -/
theorem le_coneDim {n : ℕ} (h : Nonempty (B.cell n)) : (n : WithBot ℕ∞) ≤ B.coneDim :=
  le_iSup₂ (f := fun (n : ℕ) (_ : Nonempty (B.cell n)) ↦ (n : WithBot ℕ∞)) n h

/-- Characterization of upper bounds on {name}`coneDim`. -/
theorem coneDim_le_iff {d : WithBot ℕ∞} :
    B.coneDim ≤ d ↔ ∀ n, Nonempty (B.cell n) → (n : WithBot ℕ∞) ≤ d := by
  simp only [coneDim, iSup_le_iff]

/-- {name}`coneDim` is {lean}`(⊥ : WithBot ℕ∞)` iff every cell type is empty. -/
theorem coneDim_eq_bot_iff : B.coneDim = ⊥ ↔ ∀ n, IsEmpty (B.cell n) := by
  simp only [coneDim, iSup_eq_bot, WithBot.natCast_ne_bot, imp_false, not_nonempty_iff]

/-- A complex is empty precisely when it has no rank-zero cells, since every cell restricts
along the unique injection from the empty set. -/
theorem coneDim_eq_bot_iff_isEmpty_cell_zero : B.coneDim = ⊥ ↔ IsEmpty (B.cell 0) := by
  rw [coneDim_eq_bot_iff]
  exact ⟨fun h ↦ h 0, fun h n ↦ ⟨fun c ↦ h.false (B.restrict (Fin.castLEEmb (Nat.zero_le n)) c)⟩⟩

/-- Any positive rank $`n + 1` with a nonempty cell bounds {name}`dualDim` from below by {lean}`n`.
-/
theorem le_dualDim {n : ℕ} (h : Nonempty (B.cell (n + 1))) : (n : WithBot ℕ∞) ≤ B.dualDim :=
  le_iSup₂ (f := fun (n : ℕ) (_ : Nonempty (B.cell (n + 1))) ↦ (n : WithBot ℕ∞)) n h

/-- Characterization of upper bounds on {name}`dualDim`. -/
theorem dualDim_le_iff {d : WithBot ℕ∞} :
    B.dualDim ≤ d ↔ ∀ n, Nonempty (B.cell (n + 1)) → (n : WithBot ℕ∞) ≤ d := by
  simp only [dualDim, iSup_le_iff]

/-- A map of branch complexes can only increase the cone dimension. -/
theorem coneDim_le_of_hom {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) : B₁.coneDim ≤ B₂.coneDim :=
  coneDim_le_iff.mpr fun n hn ↦ le_coneDim (hn.map (φ.app (op ⟨n⟩)))

/-- A map of branch complexes can only increase the dual dimension. -/
theorem dualDim_le_of_hom {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) : B₁.dualDim ≤ B₂.dualDim :=
  dualDim_le_iff.mpr fun n hn ↦ le_dualDim (hn.map (φ.app (op ⟨n + 1⟩)))

/-- {name}`dualDim` is {lean}`(⊥ : WithBot ℕ∞)` iff every positive-rank cell type is empty. -/
theorem dualDim_eq_bot_iff : B.dualDim = ⊥ ↔ ∀ n, IsEmpty (B.cell (n + 1)) := by
  simp only [dualDim, iSup_eq_bot, WithBot.natCast_ne_bot, imp_false, not_nonempty_iff]

/-- {name}`dualDim` is {lean}`(⊥ : WithBot ℕ∞)` iff {lean}`coneDim ≤ 0` (covering both empty
divisors and empty complexes). -/
theorem dualDim_eq_bot_iff_coneDim_nonpos : B.dualDim = ⊥ ↔ B.coneDim ≤ 0 := by
  rw [dualDim_eq_bot_iff, coneDim_le_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ not_nonempty_iff.mp fun hn ↦ ?_⟩
  · cases n with
    | zero => simp
    | succ k => exact absurd hn (not_nonempty_iff.mpr (h k))
  · have hle := h (n + 1) hn
    simp at hle

/-- A rank-zero cell gives a nonnegative cone dimension. -/
theorem coneDim_nonneg (h : Nonempty (B.cell 0)) : 0 ≤ B.coneDim := by
  simpa using le_coneDim h

/-- {name}`coneDim` equals $`0` iff there is a $`0`-cell and no cell of positive rank (the
empty-divisor regime). -/
theorem coneDim_eq_zero_iff :
    B.coneDim = 0 ↔ Nonempty (B.cell 0) ∧ ∀ n, IsEmpty (B.cell (n + 1)) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, hpos⟩ ↦ ?_⟩
  · by_contra h0
    have hbot := (coneDim_eq_bot_iff_isEmpty_cell_zero (B := B)).mpr (not_nonempty_iff.mp h0)
    exact (WithBot.bot_ne_zero : (⊥ : WithBot ℕ∞) ≠ 0) (hbot.symm.trans h)
  · exact dualDim_eq_bot_iff.mp (dualDim_eq_bot_iff_coneDim_nonpos.mpr h.le)
  · exact le_antisymm (dualDim_eq_bot_iff_coneDim_nonpos.mp (dualDim_eq_bot_iff.mpr hpos))
      (coneDim_nonneg h0)

/-- {name}`coneDim` is strictly positive iff {lean}`B` has a cell of positive rank. -/
theorem coneDim_pos_iff : 0 < B.coneDim ↔ ∃ n, Nonempty (B.cell (n + 1)) := by
  rw [← not_iff_not, not_lt, not_exists]
  simpa only [not_nonempty_iff] using
    dualDim_eq_bot_iff_coneDim_nonpos.symm.trans dualDim_eq_bot_iff

/-- The dimension shift holds unless the complex has only rank-zero cells and at least one
such cell. -/
theorem dualDim_add_one_eq_coneDim_iff : B.dualDim + 1 = B.coneDim ↔ B.coneDim ≠ 0 := by
  constructor
  · intro he hzero
    rw [dualDim_eq_bot_iff_coneDim_nonpos.mpr hzero.le, hzero, WithBot.bot_add] at he
    exact WithBot.bot_ne_zero he
  intro h
  rw [add_comm, dualDim, WithBot.add_iSup_enat]
  refine le_antisymm (iSup_le fun n ↦ ?_) (coneDim_le_iff.mpr fun m hm ↦ ?_)
  · rw [WithBot.add_iSup_enat]
    exact iSup_le fun hn ↦ by simpa [add_comm] using le_coneDim hn
  · cases m with
    | zero =>
      have hpos : 0 < B.coneDim := lt_of_le_of_ne (coneDim_nonneg hm) h.symm
      rw [Nat.cast_zero]
      obtain ⟨n₀, hn₀⟩ := coneDim_pos_iff.mp hpos
      have hle : (0 : WithBot ℕ∞) ≤ ((n₀ + 1 : ℕ) : WithBot ℕ∞) := by
        simp only [← WithBot.coe_natCast, WithBot.coe_nonneg, zero_le]
      exact hle.trans (le_iSup_of_le n₀ (by simp [hn₀, add_comm]))
    | succ k =>
      exact le_iSup_of_le k (by simp [hm, add_comm])

/-- When {lean}`B` has a cell of positive rank, {lean}`B.dualDim + 1 = B.coneDim`. -/
theorem dualDim_add_one_eq_coneDim (h : ∃ n, Nonempty (B.cell (n + 1))) :
    B.dualDim + 1 = B.coneDim :=
  dualDim_add_one_eq_coneDim_iff.mpr (coneDim_pos_iff.mpr h).ne'

/-- The order successor shifts the dual dimension to the cone dimension even when the dual complex
is empty. In that case the successor of {lean}`(⊥ : WithBot ℕ∞)` (dimension minus one) is zero. -/
theorem succ_dualDim_eq_coneDim (h : Nonempty (B.cell 0)) :
    Order.succ B.dualDim = B.coneDim := by
  by_cases hzero : B.coneDim = 0
  · simp [dualDim_eq_bot_iff_coneDim_nonpos.mpr hzero.le, hzero]
  have he := dualDim_add_one_eq_coneDim_iff.mpr hzero
  cases hd : B.dualDim with
  | bot =>
    have hle : 0 ≤ B.coneDim := coneDim_nonneg h
    exact (hzero (le_antisymm (dualDim_eq_bot_iff_coneDim_nonpos.mp hd) hle)).elim
  | coe x =>
    rw [hd] at he
    rw [← he]
    simp

end BranchComplex

end TauCeti
