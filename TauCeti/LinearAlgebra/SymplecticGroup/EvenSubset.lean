/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Reindex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import TauCeti.LinearAlgebra.SymplecticGroup.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# The even-subset representation $`S_6 \simeq_{*} \operatorname{Sp}_4(\mathbb{F}_2)`

Let $`U = \mathbb{F}_2^6`, on which the symmetric group $`S_6` acts by permuting coordinates, so
that $`\sigma` sends the basis vector $`r_i` to $`r_{\sigma i}`; on functions this is
$`x \mapsto x \circ \sigma^{-1}`. The vectors of $`U` are the subsets of the six letters, and the
sum-zero hyperplane $`U^0` consists of the even subsets. Since six is even, $`U^0` contains the
all-ones vector, spanning a line $`L`, and the quotient $`W = U^0 / L` is a four-dimensional
$`\mathbb{F}_2`-representation of $`S_6`. The dot product of $`U`, the parity of $`|A \cap B|`,
restricts to $`U^0` with radical $`L` and descends to a nondegenerate alternating form on $`W`. Its
isometry group is $`\operatorname{Sp}_4(\mathbb{F}_2)`, and the action of $`S_6` on $`W` is the
exceptional isomorphism $`S_6 \cong \operatorname{Sp}_4(\mathbb{F}_2)`.

This file normalizes that isomorphism in the ordered basis

```
e₁ = r₁ + r₂,  e₂ = r₃ + r₄,  e₃ = r₃ + r₅,  e₄ = r₁ + r₆
```

of $`W` (over $`\mathbb{F}_2`, $`r_i - r_j = r_i + r_j`). The six letters are $`0, \ldots, 5` of
{lean}`Fin 6`, so the letter $`k` of the text is $`k - 1` in Lean. The map
{forward}`TauCeti.EvenSubset.coord`, $`U \to \mathbb{F}_2^4`, takes a vector to the coordinates of
its class in this basis:
on $`U^0` it is surjective with kernel $`L` ({forward}`TauCeti.EvenSubset.coord_lift`,
{forward}`TauCeti.EvenSubset.coord_eq_zero_iff`), with section {forward}`TauCeti.EvenSubset.lift`
sending $`e_j` to the vector $`f_j` of $`U^0` given by the same formula. The matrix of $`\sigma` on
$`W` is {forward_lean}`TauCeti.EvenSubset.matrix σ`, characterized by
$`\operatorname{coord}(x \circ \sigma^{-1}) = \operatorname{matrix}(\sigma) \cdot \operatorname{coord}(x)`
for $`x \in U^0` ({forward}`TauCeti.EvenSubset.coord_comp_inv`). In this basis the form is the
antidiagonal matrix {forward}`TauCeti.EvenSubset.form`, which over $`\mathbb{F}_2` is
$`\begin{pmatrix} 0 & S \\ -S & 0 \end{pmatrix}` with $`S` the antidiagonal $`2 \times 2` identity:
$`e_1` pairs with $`e_4` and $`e_2` with $`e_3`.

The values of the isomorphism on the generators $`(12)(34)(56)`, $`(12)` and $`(12345)` are
$`\begin{pmatrix} I_2 & I_2 \\ 0 & I_2 \end{pmatrix}`, $`I_4 + E_{14}` and the matrix with rows
$`(0,0,1,1), (1,1,0,0), (1,1,1,0), (1,0,1,1)`. A transposition $`(i\ j)` acts by the symplectic
transvection along the class of the pair $`\{i, j\}` ({forward}`TauCeti.EvenSubset.matrix_swap`),
and every nonzero vector of $`W` is the class of a pair
({forward}`TauCeti.EvenSubset.exists_pair_eq`), so the transpositions are exactly the fifteen
symplectic transvections. Reordering the basis as $`e_1, e_2, e_4, e_3` carries
{forward (full := TauCeti.EvenSubset.form)}`form` to Mathlib's {lean}`Matrix.J (Fin 2) (ZMod 2)`
({forward}`TauCeti.EvenSubset.reindex_form`), and gives the isomorphism
{forward}`TauCeti.EvenSubset.permMulEquivSymplecticGroup` of $`S_6` with
{lean}`Matrix.symplecticGroup (Fin 2) (ZMod 2)`. It is injective because a permutation acting
trivially on $`W` fixes every pair, and bijective because both groups have order $`720`
({name}`Matrix.card_symplecticGroup_field`).

## Main declarations

* {forward}`TauCeti.EvenSubset.matrix`: the matrix of a permutation of six letters on $`W` in the
  basis $`e_1, \ldots, e_4`, with {forward}`TauCeti.EvenSubset.matrix_one`,
  {forward}`TauCeti.EvenSubset.matrix_mul` and {forward}`TauCeti.EvenSubset.matrix_injective`.
* {forward}`TauCeti.EvenSubset.transpose_matrix_mul_form_mul_matrix`: the matrices preserve the
  form.
* {forward}`TauCeti.EvenSubset.matrix_swap_zero_one`,
  {forward}`TauCeti.EvenSubset.matrix_swap_zero_one_mul_swap_two_three_mul_swap_four_five`,
  {forward}`TauCeti.EvenSubset.matrix_cycleRange_four`: the values on $`(12)`, $`(12)(34)(56)` and
  $`(12345)`.
* {forward}`TauCeti.EvenSubset.matrix_swap`: transpositions act by symplectic transvections.
* {forward}`TauCeti.EvenSubset.permMulEquivSymplecticGroup`: the isomorphism
  $`S_6 \simeq_{*} \operatorname{Sp}_4(\mathbb{F}_2)`.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, _Modularity theorems for abelian surfaces_, §8.1
  and Lemma 8.1.3.
-/

public section

namespace TauCeti.EvenSubset

open Matrix Equiv

/-- The coordinates, in the basis
$`e_1 = r_1 + r_2, e_2 = r_3 + r_4, e_3 = r_3 + r_5, e_4 = r_1 + r_6`, of the class in
$`W = U^0 / L` of a vector $`x` of $`U = \mathbb{F}_2^6`. On the sum-zero hyperplane $`U^0` this map
is surjective with kernel the line $`L` of constant vectors. -/
def coord : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x := ![x 0 + x 5, x 0 + x 1 + x 3 + x 5, x 0 + x 1 + x 4 + x 5, x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The section $`u \mapsto u_1 f_1 + u_2 f_2 + u_3 f_3 + u_4 f_4` of
{name}`TauCeti.EvenSubset.coord`, where $`f_1 = r_1 + r_2`, $`f_2 = r_3 + r_4`, $`f_3 = r_3 + r_5`
and $`f_4 = r_1 + r_6` lift the basis of $`W`. -/
def lift : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun u := ![u 0 + u 3, u 0, u 1 + u 2, u 1, u 2, u 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem coord_apply (x : Fin 6 → ZMod 2) :
    coord x = ![x 0 + x 5, x 0 + x 1 + x 3 + x 5, x 0 + x 1 + x 4 + x 5, x 0 + x 1] :=
  (rfl)

theorem lift_apply (u : Fin 4 → ZMod 2) :
    lift u = ![u 0 + u 3, u 0, u 1 + u 2, u 1, u 2, u 3] :=
  (rfl)

/-- {name}`TauCeti.EvenSubset.lift` is a section of {name}`TauCeti.EvenSubset.coord`. -/
@[simp]
theorem coord_lift (u : Fin 4 → ZMod 2) : coord (lift u) = u := by
  ext i
  fin_cases i <;> simp [coord_apply, lift_apply] <;> ring_nf <;> reduce_mod_char

/-- The lifted vectors lie in the sum-zero hyperplane $`U^0`. -/
@[simp]
theorem sum_lift (u : Fin 4 → ZMod 2) : ∑ k, lift u k = 0 := by
  simp only [lift_apply, Fin.sum_univ_six]
  simp
  ring_nf
  reduce_mod_char

/-- The constant vectors, the line $`L`, have coordinates zero. -/
@[simp]
theorem coord_const (t : ZMod 2) : coord (fun _ ↦ t) = 0 := by
  ext i
  fin_cases i <;> simp [coord_apply] <;> ring_nf <;> reduce_mod_char

/-- A vector of the sum-zero hyperplane is the lift of its coordinates plus a constant vector. -/
theorem lift_coord_add_const {x : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0) :
    lift (coord x) + (fun _ ↦ x 0 + x 1 + x 5) = x := by
  have h2 : x 2 = x 0 + x 1 + x 3 + x 4 + x 5 := by
    rw [Fin.sum_univ_six] at hx
    linear_combination (norm := (ring_nf; reduce_mod_char)) hx
  ext k
  fin_cases k <;> simp [coord_apply, lift_apply, h2] <;> ring_nf <;> reduce_mod_char

/-- On the sum-zero hyperplane $`U^0`, the kernel of {name}`TauCeti.EvenSubset.coord` is the line
$`L` of constant vectors, so {name}`coord` identifies $`W = U^0 / L` with $`\mathbb{F}_2^4`. -/
theorem coord_eq_zero_iff {x : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0) :
    coord x = 0 ↔ ∃ t, x = fun _ ↦ t := by
  refine ⟨fun h ↦ ⟨x 0 + x 1 + x 5, ?_⟩, ?_⟩
  · have := lift_coord_add_const hx
    rwa [h, map_zero, zero_add, eq_comm] at this
  · rintro ⟨t, rfl⟩
    exact coord_const t

/-- The matrix, in the basis $`e_1, \ldots, e_4` of $`W = U^0 / L`, of the action of a permutation
{lean}`σ` of the six letters, which sends $`r_i` to $`r_{\sigma i}`. Its $`j`-th column is the class
of $`\sigma f_j`. -/
noncomputable def matrix (σ : Perm (Fin 6)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  LinearMap.toMatrix' (coord ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) ⇑σ⁻¹ ∘ₗ lift)

/-- {lean}`matrix σ` acts on coordinates by lifting to $`U^0`, permuting and taking coordinates
again. -/
theorem matrix_mulVec (σ : Perm (Fin 6)) (u : Fin 4 → ZMod 2) :
    matrix σ *ᵥ u = coord (lift u ∘ ⇑σ⁻¹) := by
  have h : LinearMap.funLeft (ZMod 2) (ZMod 2) ⇑σ⁻¹ (lift u) = lift u ∘ ⇑σ⁻¹ :=
    funext fun k ↦ LinearMap.funLeft_apply _ _ _ _ _
  rw [matrix, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply, h]

/-- The characterization of {name}`TauCeti.EvenSubset.matrix`: on the sum-zero hyperplane, taking
coordinates intertwines the permutation action on $`U` with {lean}`matrix σ`. -/
theorem coord_comp_inv {x : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0) (σ : Perm (Fin 6)) :
    coord (x ∘ ⇑σ⁻¹) = matrix σ *ᵥ coord x := by
  conv_lhs => rw [← lift_coord_add_const hx]
  rw [matrix_mulVec, Pi.add_comp, map_add]
  exact add_eq_left.mpr (coord_const _)

@[simp]
theorem matrix_one : matrix 1 = 1 := by
  refine ext_iff_mulVec.mpr fun u ↦ ?_
  rw [matrix_mulVec, one_mulVec, inv_one, Perm.coe_one, Function.comp_id, coord_lift]

private theorem sum_lift_comp (u : Fin 4 → ZMod 2) (σ : Perm (Fin 6)) :
    ∑ k, (lift u ∘ ⇑σ) k = 0 :=
  (Equiv.sum_comp σ (lift u)).trans (sum_lift u)

@[simp]
theorem matrix_mul (σ τ : Perm (Fin 6)) : matrix (σ * τ) = matrix σ * matrix τ := by
  refine ext_iff_mulVec.mpr fun u ↦ ?_
  rw [← mulVec_mulVec, matrix_mulVec (σ * τ), matrix_mulVec τ,
    ← coord_comp_inv (sum_lift_comp u τ⁻¹) σ, _root_.mul_inv_rev, Perm.coe_mul, Function.comp_assoc]

/-- The Gram matrix, in the basis $`e_1, \ldots, e_4`, of the alternating form on $`W` induced by
the dot product of $`U`: $`e_1` pairs with $`e_4` and $`e_2` with $`e_3`. Over $`\mathbb{F}_2` it is
$`\begin{pmatrix} 0 & S \\ -S & 0 \end{pmatrix}` with $`S` the antidiagonal $`2 \times 2` identity.
-/
def form : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

theorem form_def : form = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] :=
  (rfl)

/-- The dot product of two lifted vectors is computed by {name}`TauCeti.EvenSubset.form`. -/
theorem lift_dotProduct_lift (u v : Fin 4 → ZMod 2) : lift u ⬝ᵥ lift v = u ⬝ᵥ (form *ᵥ v) := by
  simp [lift_apply, form, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four, mulVec]
  ring_nf
  reduce_mod_char

/-- On the sum-zero hyperplane, the dot product of $`U` is the form {name}`TauCeti.EvenSubset.form`
evaluated on the coordinates in $`W`. -/
theorem dotProduct_eq_coord_dotProduct {x y : Fin 6 → ZMod 2} (hx : ∑ k, x k = 0)
    (hy : ∑ k, y k = 0) : x ⬝ᵥ y = coord x ⬝ᵥ (form *ᵥ coord y) := by
  conv_lhs => rw [← lift_coord_add_const hx, ← lift_coord_add_const hy]
  have h₁ (u : Fin 4 → ZMod 2) (t : ZMod 2) : lift u ⬝ᵥ (fun _ ↦ t) = 0 := by
    rw [dotProduct, ← Finset.sum_mul, sum_lift, zero_mul]
  have h₂ (t : ZMod 2) (v : Fin 4 → ZMod 2) : (fun _ ↦ t) ⬝ᵥ lift v = 0 := by
    rw [dotProduct, ← Finset.mul_sum, sum_lift, mul_zero]
  have h₃ (t t' : ZMod 2) : (fun _ : Fin 6 ↦ t) ⬝ᵥ (fun _ ↦ t') = 0 := by
    revert t t'
    decide
  rw [add_dotProduct, dotProduct_add, dotProduct_add, lift_dotProduct_lift, h₁, h₂, h₃, add_zero,
    add_zero, add_zero]

/-- The matrices {lean}`TauCeti.EvenSubset.matrix σ` preserve the alternating form of $`W`. -/
theorem transpose_matrix_mul_form_mul_matrix (σ : Perm (Fin 6)) :
    (matrix σ)ᵀ * form * matrix σ = form := by
  -- Compare the bilinear forms `u, v ↦ uᵀ M v` of both sides, lifting the coordinates to `U⁰`.
  refine LinearEquiv.injective Matrix.toBilin' (LinearMap.ext₂ fun u v ↦ ?_)
  have h := dotProduct_eq_coord_dotProduct (sum_lift_comp u σ⁻¹) (sum_lift_comp v σ⁻¹)
  rw [comp_equiv_dotProduct_comp_equiv, lift_dotProduct_lift, ← matrix_mulVec, ← matrix_mulVec] at h
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, ← h]

/-- The coordinates in $`W` of the class of the even subset $`\{i, j\}`, that is of $`r_i + r_j`. -/
def pair (i j : Fin 6) : Fin 4 → ZMod 2 :=
  coord (Pi.single i 1 + Pi.single j 1)

theorem pair_def (i j : Fin 6) : pair i j = coord (Pi.single i 1 + Pi.single j 1) :=
  (rfl)

/-- The classes of distinct two-element subsets are nonzero. -/
theorem pair_ne_zero {i j : Fin 6} (hij : i ≠ j) : pair i j ≠ 0 := by
  revert i j
  decide +kernel

/-- Two two-element subsets have the same class in $`W` exactly when they are equal. -/
theorem pair_eq_pair_iff {i j k l : Fin 6} (hij : i ≠ j) (hkl : k ≠ l) :
    pair i j = pair k l ↔ i = k ∧ j = l ∨ i = l ∧ j = k := by
  revert i j k l
  decide +kernel

/-- Every nonzero vector of $`W` is the class of a two-element subset; with
{name}`TauCeti.EvenSubset.pair_eq_pair_iff`, the fifteen pairs of letters are the fifteen nonzero
vectors of $`W`. -/
theorem exists_pair_eq {u : Fin 4 → ZMod 2} (hu : u ≠ 0) : ∃ i j, i ≠ j ∧ pair i j = u := by
  revert u
  decide +kernel

private theorem sum_single_add_single (i j : Fin 6) :
    ∑ k, (Pi.single i 1 + Pi.single j 1 : Fin 6 → ZMod 2) k = 0 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]
  decide

/-- A permutation maps the class of $`\{i, j\}` to the class of $`\{\sigma(i), \sigma(j)\}`. -/
@[simp]
theorem matrix_mulVec_pair (σ : Perm (Fin 6)) (i j : Fin 6) :
    matrix σ *ᵥ pair i j = pair (σ i) (σ j) := by
  rw [pair_def, ← coord_comp_inv (sum_single_add_single i j), pair_def, Pi.add_comp,
    Pi.single_comp_equiv, Pi.single_comp_equiv, Perm.inv_def, symm_symm]

/-- *Transpositions act by symplectic transvections.* The transposition $`(i\ j)` acts on $`W` by
the transvection $`u \mapsto u + \omega(v, u) v`, where $`v` is the class of $`\{i, j\}` and
$`\omega` is the form {name}`TauCeti.EvenSubset.form`. -/
theorem matrix_swap (i j : Fin 6) :
    matrix (swap i j) = form.unitaryTransvection (RingHom.id (ZMod 2)) (pair i j) 1 := by
  refine ext_iff_mulVec.mpr fun u ↦ ?_
  rw [unitaryTransvection_mulVec, RingHom.coe_id, Function.id_comp, one_mul]
  have hswap : lift u ∘ ⇑(swap i j) =
      lift u + (lift u i + lift u j) • (Pi.single i 1 + Pi.single j 1) := by
    ext k
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      swap_apply_def]
    split_ifs <;> subst_vars <;> ring_nf <;> reduce_mod_char
  have hpair : pair i j ⬝ᵥ (form *ᵥ u) = lift u i + lift u j := by
    rw [pair_def, ← coord_lift u, ← dotProduct_eq_coord_dotProduct (sum_single_add_single i j)
      (sum_lift _), coord_lift, add_dotProduct, single_one_dotProduct, single_one_dotProduct]
  rw [matrix_mulVec, swap_inv, hswap, map_add, map_smul, coord_lift, hpair, pair_def]

/-- A permutation acting trivially on $`W` fixes every two-element subset, hence every letter. -/
private theorem eq_one_of_matrix_eq_one {ρ : Perm (Fin 6)} (hρ : matrix ρ = 1) : ρ = 1 := by
  have h : ∀ i j, i ≠ j → ρ i = i ∨ ρ i = j := by
    intro i j hij
    have := matrix_mulVec_pair ρ i j
    rw [hρ, one_mulVec, eq_comm, pair_eq_pair_iff (ρ.injective.ne hij) hij] at this
    tauto
  refine Equiv.ext fun i ↦ ?_
  rw [Perm.one_apply]
  rcases h i (i + 1) (by fin_cases i <;> decide) with h1 | h1
  · exact h1
  rcases h i (i + 2) (by fin_cases i <;> decide) with h2 | h2
  · exact h2
  exact absurd (h1.symm.trans h2) (by fin_cases i <;> decide)

/-- $`S_6` acts faithfully on $`W`. -/
theorem matrix_injective : Function.Injective matrix := by
  intro σ τ h
  have : matrix (τ⁻¹ * σ) = 1 := by
    rw [matrix_mul, h, ← matrix_mul, inv_mul_cancel, matrix_one]
  exact (inv_mul_eq_one.mp (eq_one_of_matrix_eq_one this)).symm

/-- The transposition $`(12)` acts by the transvection $`I_4 + E_{14}`. -/
theorem matrix_swap_zero_one :
    matrix (swap 0 1) = !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  decide +kernel

/-- The triple transposition $`(12)(34)(56)` acts by
$`\begin{pmatrix} I_2 & I_2 \\ 0 & I_2 \end{pmatrix}`. -/
theorem matrix_swap_zero_one_mul_swap_two_three_mul_swap_four_five :
    matrix (swap 0 1 * swap 2 3 * swap 4 5) =
      !![1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1] := by
  decide +kernel

/-- The five-cycle $`(12345)`, which is {lean}`Fin.cycleRange (4 : Fin 6)` on {lean}`Fin 6`, acts by
the matrix with rows $`(0,0,1,1), (1,1,0,0), (1,1,1,0), (1,0,1,1)`. -/
theorem matrix_cycleRange_four :
    matrix (Fin.cycleRange 4) = !![0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 1, 0; 1, 0, 1, 1] := by
  decide +kernel

/-- The reordering $`e_1, e_2, e_4, e_3` of the basis of $`W` as the standard symplectic index
$`\operatorname{inl}(0), \operatorname{inl}(1), \operatorname{inr}(0), \operatorname{inr}(1)` of
{lean}`Matrix.J (Fin 2)`. -/
def symplecticIndex : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (swap (2 : Fin 4) 3).trans (finSumFinEquiv (m := 2) (n := 2)).symm

@[simp]
theorem symplecticIndex_symm_inl_zero : symplecticIndex.symm (.inl 0) = 0 := by
  decide

@[simp]
theorem symplecticIndex_symm_inl_one : symplecticIndex.symm (.inl 1) = 1 := by
  decide

@[simp]
theorem symplecticIndex_symm_inr_zero : symplecticIndex.symm (.inr 0) = 3 := by
  decide

@[simp]
theorem symplecticIndex_symm_inr_one : symplecticIndex.symm (.inr 1) = 2 := by
  decide

/-- Reordering the basis carries {name}`TauCeti.EvenSubset.form` to the standard alternating form
{lean}`Matrix.J (Fin 2) (ZMod 2)`. -/
theorem reindex_form : reindex symplecticIndex symplecticIndex form = J (Fin 2) (ZMod 2) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> decide +kernel

/-- In the reordered basis the matrices {lean}`TauCeti.EvenSubset.matrix σ` are symplectic. -/
theorem reindex_matrix_mem (σ : Perm (Fin 6)) :
    reindex symplecticIndex symplecticIndex (matrix σ) ∈ symplecticGroup (Fin 2) (ZMod 2) := by
  have hform : form = reindex symplecticIndex.symm symplecticIndex.symm (J (Fin 2) (ZMod 2)) := by
    rw [← reindex_form, ← reindex_symm, Equiv.symm_apply_apply]
  have := transpose_matrix_mul_form_mul_matrix σ
  rw [hform, transpose_mul_reindex_J_mul_eq_iff, Equiv.symm_symm] at this
  exact this

/-- The action of $`S_6` on $`W` as a homomorphism to Mathlib's
$`\operatorname{Sp}_4(\mathbb{F}_2)`. -/
private noncomputable def toSymplecticGroup : Perm (Fin 6) →* symplecticGroup (Fin 2) (ZMod 2) where
  toFun σ := ⟨reindex symplecticIndex symplecticIndex (matrix σ), reindex_matrix_mem σ⟩
  map_one' := Subtype.ext <| by
    rw [Subtype.coe_mk, matrix_one, reindex_apply, submatrix_one_equiv, Submonoid.coe_one]
  map_mul' σ τ := Subtype.ext <| by
    rw [Subtype.coe_mk, Submonoid.coe_mul, Subtype.coe_mk, Subtype.coe_mk, matrix_mul,
      ← coe_reindexAlgEquiv (ZMod 2) (ZMod 2), map_mul]

/-- The action of $`S_6` on $`W` is injective, and
$`|S_6| = 720 = |\operatorname{Sp}_4(\mathbb{F}_2)|`. -/
private theorem toSymplecticGroup_bijective : Function.Bijective toSymplecticGroup := by
  refine (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun σ τ h ↦ matrix_injective ((reindex _ _).injective (congrArg Subtype.val h)), ?_⟩
  rw [Matrix.card_symplecticGroup_field (Fin 2) (ZMod 2), Nat.card_eq_fintype_card,
    Fintype.card_perm]
  simp [Finset.prod_range_succ, Nat.factorial]

/-- *The exceptional isomorphism $`S_6 \simeq_{*} \operatorname{Sp}_4(\mathbb{F}_2)`*, given by the
action of the permutations of six letters on the even subsets modulo the full set, in the basis
$`e_1, e_2, e_4, e_3`. -/
noncomputable def permMulEquivSymplecticGroup : Perm (Fin 6) ≃* symplecticGroup (Fin 2) (ZMod 2) :=
  MulEquiv.ofBijective toSymplecticGroup toSymplecticGroup_bijective

@[simp]
theorem coe_permMulEquivSymplecticGroup_apply (σ : Perm (Fin 6)) :
    (permMulEquivSymplecticGroup σ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) =
      reindex symplecticIndex symplecticIndex (matrix σ) :=
  (rfl)

end TauCeti.EvenSubset
