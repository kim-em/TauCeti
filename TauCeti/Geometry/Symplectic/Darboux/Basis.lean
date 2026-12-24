/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Darboux bases of a symplectic vector space

Let $`\omega` be a symplectic form on a real vector space $`V`. A *Darboux basis* of $`(V, \omega)`
({forward}`TauCeti.SymplecticForm.IsDarbouxBasis`) is a basis $`(q_1, p_1, \ldots, q_n, p_n)`,
indexed by {forward_lean}`Fin n × Fin 2` with $`q_i = b (i, 0)` and $`p_i = b (i, 1)`, in which

$`\omega(q_i, q_j) = 0`, $`\omega(p_i, p_j) = 0`, $`\omega(q_i, p_j) = \delta_{ij}`,

so that $`\omega = \sum dq_i \wedge dp_i` in the dual coordinates.

The relabelling {forward}`TauCeti.SymplecticForm.darbouxIndexEquiv`,
$`(i, 0) \mapsto \operatorname{inr}(i)` and $`(i, 1) \mapsto \operatorname{inl}(i)`, identifies
Darboux bases with the bases in which the matrix of $`\omega` is Mathlib's standard symplectic
matrix {name}`Matrix.J` ({forward}`TauCeti.SymplecticForm.isDarbouxBasis_iff_toMatrix_reindex`, and
conversely {forward}`TauCeti.SymplecticForm.isDarbouxBasis_reindex_symm_iff`). Hence Darboux bases
exist on a finite-dimensional space ({forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis`), and
any two of them have relative determinant $`1`
({forward}`TauCeti.SymplecticForm.IsDarbouxBasis.det_eq_one`), from the corresponding facts
{name}`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J` and
{name}`LinearMap.BilinForm.basis_det_eq_one_of_toMatrix_eq_J` about nondegenerate alternating forms.
Every linear symplectomorphism of $`(V, \omega)` has determinant $`1`
({forward}`TauCeti.SymplecticForm.IsSymplectomorphism.det_eq_one`), the specialization of
{name}`TauCeti.BilinForm.IsIsometry.det_eq_one_of_isAlt`.

In a Darboux basis, pairing with the basis vectors reads off the coordinates of a vector:
$`\omega(q_i, v)` is its $`p_i`-coordinate and $`\omega(p_i, v)` is minus its $`q_i`-coordinate
({forward}`TauCeti.SymplecticForm.IsDarbouxBasis.apply_fst`,
{forward}`TauCeti.SymplecticForm.IsDarbouxBasis.apply_snd`). Conversely, a family satisfying the
Darboux relations has Gram matrix {name}`Matrix.J` after relabelling
({forward}`TauCeti.SymplecticForm.apply_darbouxIndexEquiv_symm_eq_J_iff`), so it is linearly
independent ({forward}`TauCeti.SymplecticForm.linearIndependent_of_apply_fst_snd`), and
$`\operatorname{finrank}(V)` such vectors form a Darboux basis
({forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis_coe_eq`). In particular, pairs $`(x_i, y_i)`
with $`\omega(x_i, y_i) = 1` taken from pairwise $`\omega`-orthogonal subspaces form a Darboux basis
when there are $`\dim V / 2` of them
({forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis_of_forall_mem`), and more generally families
of pairs satisfying the Darboux relations, taken from pairwise $`\omega`-orthogonal subspaces,
assemble to a Darboux basis ({forward}`TauCeti.SymplecticForm.exists_isDarbouxBasis_of_blocks`).

Darboux bases are carried to Darboux bases by linear symplectomorphisms
({forward}`TauCeti.SymplecticForm.IsDarbouxBasis.map`), and the concatenation of Darboux bases of
$`\omega_1` and $`\omega_2` is a Darboux basis of the direct sum $`\omega_1 \oplus \omega_2`
({forward}`TauCeti.SymplecticForm.IsDarbouxBasis.prod`).

## Main definitions

* {forward_lean}`TauCeti.SymplecticForm.IsDarbouxBasis ω b`: $`b` is a Darboux basis of
  $`(V, \omega)`.
* {forward_lean}`TauCeti.SymplecticForm.darbouxIndexEquiv ι`: the relabelling
  {forward_lean}`ι × Fin 2 ≃ ι ⊕ ι` between the Darboux and the {name}`Matrix.J` index conventions.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 2.1 (symplectic bases).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.1.
-/

public section

open Module

namespace TauCeti

namespace SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A *Darboux basis* of a symplectic vector space $`(V, \omega)`: a basis
$`(q_1, p_1, \ldots, q_n, p_n)`, with $`q_i = b (i, 0)` and $`p_i = b (i, 1)`, satisfying
$`\omega(q_i, q_j) = 0`, $`\omega(p_i, p_j) = 0` and $`\omega(q_i, p_j) = \delta_{ij}`. -/
structure IsDarbouxBasis (ω : SymplecticForm V) {n : ℕ} (b : Basis (Fin n × Fin 2) ℝ V) :
    Prop where
  /-- The vectors $`q_i` pair trivially with each other. -/
  apply_fst_fst : ∀ i j, ω (b (i, 0)) (b (j, 0)) = 0
  /-- The vectors $`p_i` pair trivially with each other. -/
  apply_snd_snd : ∀ i j, ω (b (i, 1)) (b (j, 1)) = 0
  /-- $`\omega(q_i, p_j) = \delta_{ij}`. -/
  apply_fst_snd : ∀ i j, ω (b (i, 0)) (b (j, 1)) = if i = j then 1 else 0

variable {ω : SymplecticForm V} {n : ℕ} {b c : Basis (Fin n × Fin 2) ℝ V}

/-- In a Darboux basis, $`\omega(p_i, q_j) = -\delta_{ij}`. -/
theorem IsDarbouxBasis.apply_snd_fst (hb : ω.IsDarbouxBasis b) (i j : Fin n) :
    ω (b (i, 1)) (b (j, 0)) = if i = j then -1 else 0 := by
  rw [← ω.neg_eq, hb.apply_fst_snd j i]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · exact neg_zero

/-- In a Darboux basis, pairing with $`q_i` reads off the $`p_i`-coordinate:
$`\omega(q_i, v) = b.\operatorname{repr}(v)(i, 1)`. -/
theorem IsDarbouxBasis.apply_fst (hb : ω.IsDarbouxBasis b) (i : Fin n) (v : V) :
    ω (b (i, 0)) v = b.repr v (i, 1) := by
  have h : ω.toBilinForm (b (i, 0)) = b.coord (i, 1) := b.ext fun ⟨j, a⟩ ↦ by
    fin_cases a
    · simp [hb.apply_fst_fst]
    · simp [hb.apply_fst_snd, Finsupp.single_apply]
  exact LinearMap.congr_fun h v

/-- In a Darboux basis, pairing with $`p_i` reads off minus the $`q_i`-coordinate:
$`\omega(p_i, v) = -\operatorname{repr}_b(v)(i, 0)`. -/
theorem IsDarbouxBasis.apply_snd (hb : ω.IsDarbouxBasis b) (i : Fin n) (v : V) :
    ω (b (i, 1)) v = -b.repr v (i, 0) := by
  have h : ω.toBilinForm (b (i, 1)) = -b.coord (i, 0) := b.ext fun ⟨j, a⟩ ↦ by
    fin_cases a
    · simp [hb.apply_snd_fst, Finsupp.single_apply, eq_comm, apply_ite]
    · simp [hb.apply_snd_snd]
  exact LinearMap.congr_fun h v

/-- The relabelling $`(i, 0) \mapsto \operatorname{inr}(i)`,
$`(i, 1) \mapsto \operatorname{inl}(i)`, under which a Darboux basis becomes a basis in which
$`\omega` has Mathlib's standard symplectic matrix {name}`Matrix.J`
({forward}`TauCeti.SymplecticForm.isDarbouxBasis_iff_toMatrix_reindex`). -/
def darbouxIndexEquiv (ι : Type*) : ι × Fin 2 ≃ ι ⊕ ι where
  toFun p := if p.2 = 0 then Sum.inr p.1 else Sum.inl p.1
  invFun := Sum.elim (fun i ↦ (i, 1)) (fun i ↦ (i, 0))
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases a <;> simp
  right_inv := by
    rintro (i | i) <;> simp

@[simp]
theorem darbouxIndexEquiv_apply_zero {ι : Type*} (i : ι) :
    darbouxIndexEquiv ι (i, 0) = Sum.inr i := by
  simp [darbouxIndexEquiv]

@[simp]
theorem darbouxIndexEquiv_apply_one {ι : Type*} (i : ι) :
    darbouxIndexEquiv ι (i, 1) = Sum.inl i := by
  simp [darbouxIndexEquiv]

@[simp]
theorem darbouxIndexEquiv_symm_inl {ι : Type*} (i : ι) :
    (darbouxIndexEquiv ι).symm (Sum.inl i) = (i, 1) :=
  (darbouxIndexEquiv ι).symm_apply_eq.2 (by simp [darbouxIndexEquiv])

@[simp]
theorem darbouxIndexEquiv_symm_inr {ι : Type*} (i : ι) :
    (darbouxIndexEquiv ι).symm (Sum.inr i) = (i, 0) :=
  (darbouxIndexEquiv ι).symm_apply_eq.2 (by simp [darbouxIndexEquiv])

/-- *The Darboux relations as a Gram matrix.* A family with $`q_i = v (i, 0)` and $`p_i = v (i, 1)`
satisfies $`\omega(q_i, q_j) = 0`, $`\omega(p_i, p_j) = 0` and $`\omega(q_i, p_j) = \delta_{ij}`
exactly when, relabelled by {name}`darbouxIndexEquiv`, its Gram matrix for {lean}`ω` is
{name}`Matrix.J`. -/
theorem apply_darbouxIndexEquiv_symm_eq_J_iff {v : Fin n × Fin 2 → V} :
    (∀ x y, ω.toBilinForm (v ((darbouxIndexEquiv (Fin n)).symm x))
        (v ((darbouxIndexEquiv (Fin n)).symm y)) = Matrix.J (Fin n) ℝ x y) ↔
      (∀ i j, ω (v (i, 0)) (v (j, 0)) = 0) ∧ (∀ i j, ω (v (i, 1)) (v (j, 1)) = 0) ∧
        ∀ i j, ω (v (i, 0)) (v (j, 1)) = if i = j then 1 else 0 := by
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa [Matrix.J] using h (.inr i) (.inr j)
    · simpa [Matrix.J] using h (.inl i) (.inl j)
    · simpa [Matrix.J, Matrix.one_apply] using h (.inr i) (.inl j)
  · rintro ⟨h₁, h₂, h₃⟩ (i | i) (j | j) <;>
      simp only [darbouxIndexEquiv_symm_inl, darbouxIndexEquiv_symm_inr, Matrix.J,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply]
    · exact h₂ i j
    · rw [← ω.isAlt.neg_eq, neg_inj]
      exact (h₃ j i).trans (by simp [eq_comm])
    · exact h₃ i j
    · exact h₁ i j

/-- A basis is a Darboux basis exactly when, relabelled by {name}`darbouxIndexEquiv`, it is a basis
in which the matrix of {lean}`ω` is {name}`Matrix.J`. -/
theorem isDarbouxBasis_iff_toMatrix_reindex :
    ω.IsDarbouxBasis b ↔
      LinearMap.BilinForm.toMatrix (b.reindex (darbouxIndexEquiv (Fin n))) ω.toBilinForm =
        Matrix.J (Fin n) ℝ := by
  simp only [← Matrix.ext_iff, LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply,
    apply_darbouxIndexEquiv_symm_eq_J_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A basis {lean}`d` indexed by {lean}`Fin n ⊕ Fin n`, relabelled by {name}`darbouxIndexEquiv`, is
a Darboux basis exactly when the matrix of {lean}`ω` in {lean}`d` is {name}`Matrix.J`. -/
theorem isDarbouxBasis_reindex_symm_iff {d : Basis (Fin n ⊕ Fin n) ℝ V} :
    ω.IsDarbouxBasis (d.reindex (darbouxIndexEquiv (Fin n)).symm) ↔
      LinearMap.BilinForm.toMatrix d ω.toBilinForm = Matrix.J (Fin n) ℝ := by
  have hd : (d.reindex (darbouxIndexEquiv (Fin n)).symm).reindex (darbouxIndexEquiv (Fin n)) = d :=
    Basis.eq_of_apply_eq fun x ↦ by
      simp only [Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [isDarbouxBasis_iff_toMatrix_reindex, hd]

/-- *Darboux bases exist*: every finite-dimensional symplectic vector space has a Darboux
basis. -/
theorem exists_isDarbouxBasis [FiniteDimensional ℝ V] (ω : SymplecticForm V) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V), ω.IsDarbouxBasis b := by
  obtain ⟨n, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  exact ⟨n, b.reindex (darbouxIndexEquiv (Fin n)).symm, isDarbouxBasis_reindex_symm_iff.2 hb⟩

/-- A Darboux basis exists for any prescribed number {lean}`n` of pairs with
{lean}`finrank ℝ V = n * 2`. -/
theorem exists_isDarbouxBasis_of_finrank_eq [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (hn : finrank ℝ V = n * 2) : ∃ b : Basis (Fin n × Fin 2) ℝ V, ω.IsDarbouxBasis b := by
  obtain ⟨m, b, hb⟩ := ω.exists_isDarbouxBasis
  obtain rfl : m = n := by
    have := finrank_eq_card_basis b
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    omega
  exact ⟨b, hb⟩

/-- *Families satisfying the Darboux relations are linearly independent.* If the vectors
$`q_i = v (i, 0)` and $`p_i = v (i, 1)` satisfy $`\omega(q_i, q_j) = 0`, $`\omega(p_i, p_j) = 0` and
$`\omega(q_i, p_j) = \delta_{ij}`, then, relabelled by {name}`darbouxIndexEquiv`, their Gram matrix
is {name}`Matrix.J` ({name}`TauCeti.SymplecticForm.apply_darbouxIndexEquiv_symm_eq_J_iff`), so the
family is linearly independent. -/
theorem linearIndependent_of_apply_fst_snd {v : Fin n × Fin 2 → V}
    (h₁ : ∀ i j, ω (v (i, 0)) (v (j, 0)) = 0) (h₂ : ∀ i j, ω (v (i, 1)) (v (j, 1)) = 0)
    (h₃ : ∀ i j, ω (v (i, 0)) (v (j, 1)) = if i = j then 1 else 0) : LinearIndependent ℝ v :=
  (linearIndependent_equiv (darbouxIndexEquiv (Fin n)).symm).1 <|
    ω.toBilinForm.linearIndependent_of_apply_eq_J <|
      apply_darbouxIndexEquiv_symm_eq_J_iff.2 ⟨h₁, h₂, h₃⟩

/-- *Darboux bases from the Darboux relations.* A family of {lean}`finrank ℝ V = n * 2` vectors
$`q_i = v (i, 0)`, $`p_i = v (i, 1)` with $`\omega(q_i, q_j) = 0`, $`\omega(p_i, p_j) = 0` and
$`\omega(q_i, p_j) = \delta_{ij}` is a Darboux basis. -/
theorem exists_isDarbouxBasis_coe_eq [FiniteDimensional ℝ V] (hn : finrank ℝ V = n * 2)
    {v : Fin n × Fin 2 → V}
    (h₁ : ∀ i j, ω (v (i, 0)) (v (j, 0)) = 0) (h₂ : ∀ i j, ω (v (i, 1)) (v (j, 1)) = 0)
    (h₃ : ∀ i j, ω (v (i, 0)) (v (j, 1)) = if i = j then 1 else 0) :
    ∃ b : Basis (Fin n × Fin 2) ℝ V, ω.IsDarbouxBasis b ∧ ⇑b = v := by
  have hv := linearIndependent_of_apply_fst_snd h₁ h₂ h₃
  have hcard : Fintype.card (Fin n × Fin 2) = finrank ℝ V := by simp [hn]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv hcard, ⟨?_, ?_, ?_⟩,
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv hcard⟩ <;>
    simpa only [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- *Darboux bases from orthogonal blocks.* Let $`G(j)` be pairwise {lean}`ω`-orthogonal subspaces,
and for each $`j` let $`v(j)` be $`m(j)` pairs of vectors of $`G(j)` satisfying the Darboux
relations. If {lean}`finrank ℝ V = n * 2` and {lean}`e` enumerates the pairs of all the blocks,
these pairs form a Darboux basis of {lean}`V`, the $`i`-th pair of the $`j`-th block in position
$`e \langle j, i\rangle`. -/
theorem exists_isDarbouxBasis_of_blocks [FiniteDimensional ℝ V] {κ : Type*} {m : κ → ℕ}
    (e : (Σ j, Fin (m j)) ≃ Fin n) (hn : finrank ℝ V = n * 2) {G : κ → Submodule ℝ V}
    (hG : Pairwise fun k l ↦ ∀ v ∈ G k, ∀ w ∈ G l, ω v w = 0) {v : ∀ j, Fin (m j) × Fin 2 → V}
    (hv : ∀ j a, v j a ∈ G j) (h₁ : ∀ j i i', ω (v j (i, 0)) (v j (i', 0)) = 0)
    (h₂ : ∀ j i i', ω (v j (i, 1)) (v j (i', 1)) = 0)
    (h₃ : ∀ j i i', ω (v j (i, 0)) (v j (i', 1)) = if i = i' then 1 else 0) :
    ∃ b : Basis (Fin n × Fin 2) ℝ V, ω.IsDarbouxBasis b ∧
      ∀ j i c, b (e ⟨j, i⟩, c) = v j (i, c) := by
  let w : Fin n × Fin 2 → V := fun p ↦ v (e.symm p.1).1 ((e.symm p.1).2, p.2)
  have hw (j : κ) (i : Fin (m j)) (c : Fin 2) : w (e ⟨j, i⟩, c) = v j (i, c) := by
    simp only [w]
    rw [Equiv.symm_apply_apply]
  -- Within a block the relations hold by assumption; across blocks `ω` vanishes.
  have hsame (c : Fin 2) (hc : ∀ j i i', ω (v j (i, c)) (v j (i', c)) = 0) (p p' : Fin n) :
      ω (w (p, c)) (w (p', c)) = 0 := by
    obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective p
    obtain ⟨⟨j', i'⟩, rfl⟩ := e.surjective p'
    rw [hw, hw]
    rcases eq_or_ne j j' with rfl | hjj'
    · exact hc j i i'
    · exact hG hjj' _ (hv _ _) _ (hv _ _)
  obtain ⟨b, hb, hbw⟩ := exists_isDarbouxBasis_coe_eq hn (hsame 0 h₁) (hsame 1 h₂) fun p p' ↦ by
    obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective p
    obtain ⟨⟨j', i'⟩, rfl⟩ := e.surjective p'
    rw [hw, hw]
    simp only [e.apply_eq_iff_eq]
    rcases eq_or_ne j j' with rfl | hjj'
    · simpa using h₃ j i i'
    · simpa [hjj'] using hG hjj' _ (hv _ _) _ (hv _ _)
  exact ⟨b, hb, fun j i c ↦ by rw [hbw, hw]⟩

/-- *Darboux bases from orthogonal pairs.* Pairs $`(x_k, y_k)` with $`\omega(x_k, y_k) = 1`, taken
from pairwise {lean}`ω`-orthogonal subspaces $`G_k`, form a Darboux basis
$`(x_1, y_1, \ldots, x_n, y_n)` when {lean}`finrank ℝ V = n * 2`. This is
{name}`TauCeti.SymplecticForm.exists_isDarbouxBasis_of_blocks` with one pair in each block. -/
theorem exists_isDarbouxBasis_of_forall_mem [FiniteDimensional ℝ V] (hn : finrank ℝ V = n * 2)
    {G : Fin n → Submodule ℝ V} (hG : Pairwise fun k l ↦ ∀ v ∈ G k, ∀ w ∈ G l, ω v w = 0)
    {x y : Fin n → V} (hx : ∀ k, x k ∈ G k) (hy : ∀ k, y k ∈ G k)
    (hxy : ∀ k, ω (x k) (y k) = 1) :
    ∃ b : Basis (Fin n × Fin 2) ℝ V, ω.IsDarbouxBasis b ∧ (∀ k, b (k, 0) = x k) ∧
      ∀ k, b (k, 1) = y k := by
  obtain ⟨b, hb, hbv⟩ := exists_isDarbouxBasis_of_blocks (ω := ω) (m := fun _ ↦ 1)
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodUnique _ _)) hn hG
    (v := fun k a ↦ ![x k, y k] a.2) (fun k a ↦ by fin_cases a <;> simp [hx, hy])
    (fun _ _ _ ↦ ω.self_eq_zero _) (fun _ _ _ ↦ ω.self_eq_zero _)
    (fun k i i' ↦ by simp [Subsingleton.elim i i', hxy])
  exact ⟨b, hb, fun k ↦ by simpa using hbv k 0 0, fun k ↦ by simpa using hbv k 0 1⟩

/-- *Darboux bases have unit relative determinant*: the change of basis between two Darboux
bases of $`(V, \omega)` is a symplectic matrix, of determinant $`1`. -/
theorem IsDarbouxBasis.det_eq_one (hb : ω.IsDarbouxBasis b) (hc : ω.IsDarbouxBasis c) :
    b.det c = 1 := by
  have h := LinearMap.BilinForm.basis_det_eq_one_of_toMatrix_eq_J
    (isDarbouxBasis_iff_toMatrix_reindex.1 hb) (isDarbouxBasis_iff_toMatrix_reindex.1 hc)
  rwa [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id] at h

/-- A linear symplectomorphism carries Darboux bases to Darboux bases. -/
theorem IsDarbouxBasis.map {ω' : SymplecticForm W} {e : V ≃ₗ[ℝ] W}
    (he : IsSymplectomorphism ω ω' e) (hb : ω.IsDarbouxBasis b) : ω'.IsDarbouxBasis (b.map e) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp only [Basis.map_apply, he.apply]
  exacts [hb.apply_fst_fst i j, hb.apply_snd_snd i j, hb.apply_fst_snd i j]

/-- *Linear symplectomorphisms have determinant one.* On an infinite-dimensional space the
determinant is $`1` by convention. -/
theorem IsSymplectomorphism.det_eq_one {e : V ≃ₗ[ℝ] V}
    (he : IsSymplectomorphism ω ω e) : LinearMap.det (e : V →ₗ[ℝ] V) = 1 :=
  BilinForm.IsIsometry.det_eq_one_of_isAlt ω.isAlt ω.nondegenerate
    (BilinForm.isIsometry_iff.2 he.apply)

/-- *Darboux bases of a direct sum.* The concatenation of a Darboux basis {lean}`b` of {lean}`ω₁`
and a Darboux basis {lean}`c` of {lean}`ω₂`, listing the pairs of {lean}`b` before those of
{lean}`c`, is a Darboux basis of $`\omega_1 \oplus \omega_2`. -/
theorem IsDarbouxBasis.prod {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W} {m k : ℕ}
    {b : Basis (Fin m × Fin 2) ℝ V} {c : Basis (Fin k × Fin 2) ℝ W}
    (hb : ω₁.IsDarbouxBasis b) (hc : ω₂.IsDarbouxBasis c) :
    (ω₁.prod ω₂).IsDarbouxBasis ((b.prod c).reindex
      ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))) := by
  set e : (Fin m × Fin 2) ⊕ (Fin k × Fin 2) ≃ Fin (m + k) × Fin 2 :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))
  have hl (i : Fin m) (a : Fin 2) :
      (b.prod c).reindex e (Fin.castAdd k i, a) = (b (i, a), 0) := by
    ext <;> simp [e, Basis.reindex_apply]
  have hr (i : Fin k) (a : Fin 2) :
      (b.prod c).reindex e (Fin.natAdd m i, a) = (0, c (i, a)) := by
    ext <;> simp [e, Basis.reindex_apply]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [hl, hr, hb.apply_fst_fst, hb.apply_snd_snd, hb.apply_fst_snd,
      hc.apply_fst_fst, hc.apply_snd_snd, hc.apply_fst_snd]

end SymplecticForm

end TauCeti
