/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The flag spanned by a finite family

A family $`x_1, \ldots, x_r` of vectors of a module spans the increasing sequence of submodules
$`X_j = \langle x_1, \ldots, x_j\rangle`, constant equal to $`\langle x_1, \ldots, x_r\rangle` from
$`j = r` on. Unlike {name (scope := "Mathlib.LinearAlgebra.Basis.Flag")}`Module.Basis.flag`, the
family need not be a basis of the whole module: the flags of isotropic families attached to Bessel
data are the motivating examples.

A linear map is _unipotent along the flag_ when it moves each $`x_k` only within
$`\langle x_1, \ldots, x_{k-1}\rangle`. Such a map preserves every $`X_j` and moves the vectors of
$`X_{j+1}` only within $`X_j`, and the inverse of such an automorphism is again unipotent along the
flag.

## Main definitions

* {forward}`TauCeti.spanFlag` applied to $`R`, $`x` and $`j`: the span
  $`\langle x_1, \ldots, x_j\rangle` of the first $`j` vectors of {forward_lean}`x : Fin r → M`.

## Main statements

* {forward}`TauCeti.spanFlag_le_iff`, {forward}`TauCeti.spanFlag_mono`,
  {forward}`TauCeti.spanFlag_of_le`: the basic order properties of the flag;
  {forward}`TauCeti.spanFlag_succ`: each step adjoins one vector; {forward}`TauCeti.map_spanFlag`,
  {forward}`TauCeti.map_spanFlag_of_apply_eq`: its image under a linear map.
* {forward}`TauCeti.apply_mem_spanFlag_of_sub_mem`, {forward}`TauCeti.apply_sub_mem_spanFlag`: a
  linear map unipotent along the flag preserves each $`X_j` and moves $`X_{j+1}` only within $`X_j`.
* {forward}`TauCeti.symm_apply_mem_spanFlag`, {forward}`TauCeti.symm_apply_sub_mem_spanFlag`: so
  does the inverse of a linear automorphism unipotent along the flag.
-/

public section

namespace TauCeti

section Basic

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {r : ℕ}

/-- The flag spanned by a family {lean}`x : Fin r → M`: {lean}`spanFlag R x j` is the span
$`\langle x_1, \ldots, x_j\rangle` of the first {lean}`j` vectors (the $`x(k)` with $`k < j`,
counting from $`0`). It is {lean}`(⊥ : Submodule R M)` for $`j = 0` and the span of the whole family
for $`j \ge r`. -/
def spanFlag (x : Fin r → M) (j : ℕ) : Submodule R M :=
  Submodule.span R (x '' {k | (k : ℕ) < j})

variable {R} {x : Fin r → M}

/-- The {lean}`j`-th subspace of the flag is the span of the $`x(k)` with $`k < j`. -/
theorem spanFlag_def (j : ℕ) : spanFlag R x j = Submodule.span R (x '' {k | (k : ℕ) < j}) :=
  (rfl)

/-- The {lean}`j`-th subspace of the flag lies in a submodule {lean}`p` exactly when every $`x_k`
with $`k < j` does. -/
theorem spanFlag_le_iff {j : ℕ} {p : Submodule R M} :
    spanFlag R x j ≤ p ↔ ∀ k : Fin r, (k : ℕ) < j → x k ∈ p := by
  simp [spanFlag, Submodule.span_le, Set.subset_def]

/-- The vector $`x_k` (counting from $`0`) lies in $`\langle x_1, \ldots, x_j\rangle` for $`k < j`.
-/
theorem apply_mem_spanFlag {j : ℕ} {k : Fin r} (hk : (k : ℕ) < j) : x k ∈ spanFlag R x j :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- The flag starts at $`0`. -/
@[simp]
theorem spanFlag_zero : spanFlag R x 0 = ⊥ := by
  simp [spanFlag]

/-- The flag is increasing. -/
theorem spanFlag_mono : Monotone (spanFlag R x) :=
  fun _ _ h ↦ spanFlag_le_iff.2 fun _ hk ↦ apply_mem_spanFlag (hk.trans_le h)

/-- From index {lean}`r` on, the flag is the span of the whole family. -/
theorem spanFlag_of_le {j : ℕ} (hj : r ≤ j) : spanFlag R x j = Submodule.span R (Set.range x) := by
  have h : {k : Fin r | (k : ℕ) < j} = Set.univ :=
    Set.eq_univ_of_forall fun k ↦ k.isLt.trans_le hj
  rw [spanFlag, h, Set.image_univ]

/-- Each step of the flag adjoins one vector:
$`\langle x_1, \ldots, x_{k+1}\rangle = \langle x_1, \ldots, x_k\rangle \sqcup \langle x_{k+1}\rangle`.
-/
@[simp]
theorem spanFlag_succ (k : Fin r) : spanFlag R x (k + 1) = spanFlag R x k ⊔ R ∙ x k := by
  have h : {i : Fin r | (i : ℕ) < k + 1} = insert k {i : Fin r | (i : ℕ) < k} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  rw [spanFlag, spanFlag, h, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- The image of the flag of {lean}`x` under a linear map {lean}`g` is the flag of $`g \circ x`. -/
theorem map_spanFlag {N : Type*} [AddCommMonoid N] [Module R N] (g : M →ₗ[R] N) (j : ℕ) :
    (spanFlag R x j).map g = spanFlag R (g ∘ x) j := by
  rw [spanFlag, spanFlag, Submodule.map_span, Set.image_comp]

/-- A linear map fixing every $`x_k` maps each subspace of the flag onto itself. -/
theorem map_spanFlag_of_apply_eq {g : M →ₗ[R] M} (hg : ∀ k, g (x k) = x k) (j : ℕ) :
    (spanFlag R x j).map g = spanFlag R x j := by
  rw [map_spanFlag]
  exact congrArg (spanFlag R · j) (funext hg)

end Basic

/-! ### Linear maps unipotent along the flag -/

section Unipotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {r : ℕ} {x : Fin r → M}

/-- If a linear map moves each $`x_k` with $`k < j` only within
$`\langle x_1, \ldots, x_{k-1}\rangle`, it maps the {lean}`j`-th subspace of the flag into itself.
-/
theorem apply_mem_spanFlag_of_sub_mem {g : M →ₗ[R] M} {j : ℕ}
    (hg : ∀ k : Fin r, (k : ℕ) < j → g (x k) - x k ∈ spanFlag R x k) {z : M}
    (hz : z ∈ spanFlag R x j) : g z ∈ spanFlag R x j := by
  have hle : spanFlag R x j ≤ (spanFlag R x j).comap g := by
    refine spanFlag_le_iff.2 fun k hk ↦ ?_
    rw [Submodule.mem_comap, ← sub_add_cancel (g (x k)) (x k)]
    exact add_mem (spanFlag_mono hk.le (hg k hk)) (apply_mem_spanFlag hk)
  exact hle hz

/-- If a linear map moves each $`x_k` with $`k \le j` only within
$`\langle x_1, \ldots, x_{k-1}\rangle`, it moves every vector of the $`(j + 1)`-st subspace of the
flag only within the {lean}`j`-th one. -/
theorem apply_sub_mem_spanFlag {g : M →ₗ[R] M} {j : ℕ}
    (hg : ∀ k : Fin r, (k : ℕ) ≤ j → g (x k) - x k ∈ spanFlag R x k) {z : M}
    (hz : z ∈ spanFlag R x (j + 1)) : g z - z ∈ spanFlag R x j := by
  have hle : spanFlag R x (j + 1) ≤ (spanFlag R x j).comap (g - LinearMap.id) :=
    spanFlag_le_iff.2 fun k hk ↦
      spanFlag_mono (Nat.lt_succ_iff.1 hk) (hg k (Nat.lt_succ_iff.1 hk))
  simpa using hle hz

/-- If a linear automorphism {lean}`g` and its inverse preserve a submodule {lean}`p`, then
$`g^{-1}` moves a vector only within {lean}`p` when {lean}`g` does:
$`g^{-1}(z) - z = -g^{-1}(g(z) - z)`. -/
private theorem symm_apply_sub_mem {g : M ≃ₗ[R] M} {p : Submodule R M}
    (hp : ∀ z ∈ p, g.symm z ∈ p) {z : M} (hz : g z - z ∈ p) : g.symm z - z ∈ p := by
  have heq : g.symm z - z = -g.symm (g z - z) := by simp
  rw [heq]
  exact neg_mem (hp _ hz)

/-- The inverse of a linear automorphism moving each $`x_k` only within
$`\langle x_1, \ldots, x_{k-1}\rangle` has the same property. -/
private theorem symm_apply_sub_mem_spanFlag_apply {g : M ≃ₗ[R] M}
    (hg : ∀ k : Fin r, g (x k) - x k ∈ spanFlag R x k) (k : Fin r) :
    g.symm (x k) - x k ∈ spanFlag R x k := by
  -- Induct on a strict upper bound for `k`: `g⁻¹` preserves `⟨x₁, …, x_{k-1}⟩` by the inductive
  -- hypothesis.
  suffices h : ∀ j : ℕ, ∀ k : Fin r, (k : ℕ) < j → g.symm (x k) - x k ∈ spanFlag R x k from
    h _ k (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => exact fun k hk ↦ absurd hk (Nat.not_lt_zero _)
  | succ j ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih k hk
    · exact symm_apply_sub_mem
        (fun _ hz ↦ apply_mem_spanFlag_of_sub_mem (g := g.symm.toLinearMap) ih hz) (hg k)

/-- The inverse of a linear automorphism moving each $`x_k` only within
$`\langle x_1, \ldots, x_{k-1}\rangle` preserves every subspace of the flag. -/
theorem symm_apply_mem_spanFlag {g : M ≃ₗ[R] M}
    (hg : ∀ k : Fin r, g (x k) - x k ∈ spanFlag R x k) {j : ℕ} {z : M}
    (hz : z ∈ spanFlag R x j) : g.symm z ∈ spanFlag R x j :=
  apply_mem_spanFlag_of_sub_mem (g := g.symm.toLinearMap)
    (fun k _ ↦ symm_apply_sub_mem_spanFlag_apply hg k) hz

/-- Let {lean}`g` be a linear automorphism moving each $`x_k` only within
$`\langle x_1, \ldots, x_{k-1}\rangle`. If {lean}`g` moves a vector {lean}`z` only within the
{lean}`j`-th subspace of the flag, so does $`g^{-1}`. -/
theorem symm_apply_sub_mem_spanFlag {g : M ≃ₗ[R] M}
    (hg : ∀ k : Fin r, g (x k) - x k ∈ spanFlag R x k) {j : ℕ} {z : M}
    (hz : g z - z ∈ spanFlag R x j) : g.symm z - z ∈ spanFlag R x j :=
  symm_apply_sub_mem (fun _ ↦ symm_apply_mem_spanFlag hg) hz

end Unipotent

end TauCeti
