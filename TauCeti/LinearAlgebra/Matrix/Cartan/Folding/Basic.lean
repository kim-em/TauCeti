/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import TauCeti.LinearAlgebra.FixedSubmodule.Permutation
public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The folded Cartan matrix of a diagram automorphism

Let {forward_lean}`(B : Matrix I I ℤ)` be positive definite with diagonal entries $`2` and
nonpositive off-diagonal entries, the Cartan matrix of a simply laced Dynkin diagram, possibly
disconnected, and let {forward_lean}`(σ : Equiv.Perm I)` be a diagram automorphism,
{forward_lean}`Matrix.reindex (σ : Equiv.Perm I) σ (B : Matrix I I ℤ) = B`. For a $`\sigma`-orbit
$`O` of vertices, an element of {forward_lean}`Quotient (Equiv.Perm.SameCycle.setoid σ)`, put

$`d_O = \sum_{i \in O} B i i_0`  for $`i_0 \in O`,  and  $`c_O = 2 / d_O`.

The column sum $`d_O` does not depend on $`i_0 \in O`. The induced graph on $`O` is regular of
degree $`2 - d_O`, and positive definiteness of $`B` at the orbit sum $`\sum_{i \in O} \alpha_i`
forces $`d_O \in \{1, 2\}`, so $`c_O \in \{2, 1\}` is an integer with $`c_O d_O = 2`. The folded
Cartan matrix, with rows $`O` and columns $`P`, is

$`C_{O,P} = c_O \sum_{i \in O} B i j`  for $`j \in P`,

which does not depend on the choice of $`j \in P`. It has diagonal entries $`2` and nonpositive
off-diagonal entries.

The symmetrization of $`C` is explicit. Reading a vertex $`i` as the simple root $`\alpha_i`, the
folded simple root of $`O` is $`\beta_O = |O|^{-1} \sum_{i \in O} \alpha_i`
({name}`Equiv.Perm.orbitMean`), and the folded Gram matrix
$`G_{O,P} = \langle \beta_O, \beta_P \rangle` ({forward}`Matrix.foldedGramMatrix`) is the Gram
matrix of these vectors for the form of $`B`. Since the $`\beta_O` are linearly independent, $`G` is
positive definite. Since the column sums of $`B` over an orbit are constant along the orbits,
$`G_{O,P} = |O|^{-1} \sum_{i \in O} B i j` for $`j \in P`, and multiplying row $`O` of $`C` by the
positive rational

$`\delta_O = (c_O |O|)^{-1} = d_O / (2 |O|)`  ({forward}`Matrix.foldingSymmetrizer`)

gives $`G`. In particular
$`C_{O,P} = 2 \langle \beta_O, \beta_P \rangle / \langle \beta_O, \beta_O \rangle`, the usual
formula for the Cartan integers of a root system with simple roots $`\beta_O`.

For instance, for the reversal of $`A_3` the orbits $`O = \{1, 3\}` and $`P = \{2\}` both have
column sum $`d = 2`, so $`c_O = c_P = 1`, and $`C` has rows $`(2, -2)` and $`(-1, 2)`, a rank-two
Cartan matrix with a double edge. The folded simple roots $`\beta_O = (\alpha_1 + \alpha_3) / 2` and
$`\beta_P = \alpha_2` have $`\langle \beta_O, \beta_O \rangle = 1`,
$`\langle \beta_O, \beta_P \rangle = -1` and $`\langle \beta_P, \beta_P \rangle = 2`, and the
symmetrizer $`(1/2, 1)` carries $`C` to this Gram matrix.

The file also proves the orbit string bound behind the higher Serre relations of the folded frame:
if $`\alpha_j + \sum_{i \in O} s_i \alpha_i` has norm two for some $`s \ge 0` and $`j \notin O`,
then $`\sum_{i \in O} s_i \le -c_O \sum_{i \in O} B i j`. The Laplacian bound
{name}`Matrix.IsSymm.mul_sum_sq_le` turns the norm-two condition into
$`\sum s_i^2 \le c_O \sum s_i (-B i j)`, and an elementary termwise inequality gives the claim.

## Main definitions

* {forward}`Matrix.foldingScale` applied to B, σ and O: the scale $`c_O = 2 / d_O`.
* {forward}`Matrix.foldedCartanMatrix` applied to B and σ: the folded Cartan matrix $`C`.
* {forward}`Matrix.foldedGramMatrix` applied to B and σ: the Gram matrix
  $`\langle \beta_O, \beta_P \rangle` of the folded simple roots.
* {forward}`Matrix.foldingSymmetrizer` applied to B and σ: the symmetrizer
  $`\delta_O = (c_O |O|)^{-1}`.

## Main results

* {forward}`Matrix.sum_apply_eq_of_sameCycle`: column sums over an orbit are constant along
  $`\sigma`-cycles.
* {forward}`Matrix.sum_sameCycle_out_eq_one_or_eq_two`: $`d_O \in \{1, 2\}`.
* {forward}`Matrix.foldingScale_mul_sum`, {forward}`Matrix.foldingScale_pos`,
  {forward}`Matrix.foldingScale_eq_one_or_eq_two`: $`c_O d_O = 2`, $`c_O > 0` and
  $`c_O \in \{1, 2\}`.
* {forward}`Matrix.foldingScale_eq_of_sameCycle`: $`c_O` may be computed at any $`i_0 \in O`.
* {forward}`Matrix.foldedCartanMatrix_apply_of_sameCycle`: $`C_{O,P}` may be computed at any
  $`j \in P`.
* {forward}`Matrix.foldedCartanMatrix_apply_self`, {forward}`Matrix.foldedCartanMatrix_nonpos`: $`C`
  has diagonal entries $`2` and nonpositive off-diagonal entries.
* {forward}`Matrix.posDef_foldedGramMatrix`: the folded Gram matrix of a positive definite $`B` is
  positive definite.
* {forward}`Matrix.foldedGramMatrix_apply_eq_sum_div_card`:
  $`\langle \beta_O, \beta_P \rangle = |O|^{-1} \sum_{i \in O} B i j` for $`j \in P`.
* {forward}`Matrix.foldingSymmetrizer_mul_foldedCartanMatrix`:
  $`\delta_O C_{O,P} = \langle \beta_O, \beta_P \rangle`.
* {forward}`Matrix.foldedCartanMatrix_apply_eq_two_mul_div`:
  $`C_{O,P} = 2 \langle \beta_O, \beta_P \rangle / \langle \beta_O, \beta_O \rangle`.
* {forward}`Matrix.IsSymm.sum_le_of_mem_normTwoShell`: the orbit string bound.

## References

* V. G. Kac, _Infinite dimensional Lie algebras_, third edition, Cambridge University Press (1990),
  §7.9, for the fixed points of a diagram automorphism, the folded generators and the folded
  Cartan matrix.
-/

public section

open Finset

namespace Matrix

/-! ### The folded Cartan matrix -/

section CartanMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℤ) (σ : Equiv.Perm I)

/-- The folding scale $`c_O = 2 / d_O` of a {lean}`σ`-orbit {lean}`O` of vertices, where
$`d_O = \sum_{i \in O} B i i_0` is computed at the representative $`i_0`, namely {lean}`O.out`. When
{lean}`B` is positive definite with diagonal entries $`2`, nonpositive off-diagonal entries, and
invariant under {lean}`σ`, the column sum $`d_O` is $`1` or $`2`
({forward}`Matrix.sum_sameCycle_out_eq_one_or_eq_two`) and any $`i_0 \in O` gives the same value
({forward}`Matrix.foldingScale_eq_of_sameCycle`). -/
noncomputable def foldingScale (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) : ℤ :=
  2 / ∑ i with σ.SameCycle i O.out, B i O.out

theorem foldingScale_def (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    B.foldingScale σ O = 2 / ∑ i with σ.SameCycle i O.out, B i O.out :=
  (rfl)

/-- The folded Cartan matrix of a diagram automorphism {lean}`σ` of {lean}`B`, indexed by the
{lean}`σ`-orbits of vertices, with $`H` rows and $`E` columns:
$`C_{O,P} = c_O \sum_{i \in O} B i j`, computed at the representative $`j = P.\mathrm{out}`. For a
{lean}`σ`-invariant {lean}`B`, any $`j \in P` gives the same value
({forward}`Matrix.foldedCartanMatrix_apply_of_sameCycle`). -/
noncomputable def foldedCartanMatrix :
    Matrix (Quotient (Equiv.Perm.SameCycle.setoid σ)) (Quotient (Equiv.Perm.SameCycle.setoid σ))
      ℤ :=
  fun O P ↦ B.foldingScale σ O * ∑ i with σ.SameCycle i O.out, B i P.out

theorem foldedCartanMatrix_apply (O P : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    B.foldedCartanMatrix σ O P = B.foldingScale σ O * ∑ i with σ.SameCycle i O.out, B i P.out :=
  (rfl)

variable {B σ}

/-- For a {lean}`σ`-invariant {lean}`B`, the column sums over an orbit are constant along
{lean}`σ`-cycles. -/
theorem sum_apply_eq_of_sameCycle (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) {j j' : I} (h : σ.SameCycle j j') :
    ∑ i with σ.SameCycle i O.out, B i j = ∑ i with σ.SameCycle i O.out, B i j' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, pow_succ', Equiv.Perm.mul_apply]
    exact (sum_congr rfl fun i _ ↦ (apply_apply_of_reindex_eq hσ i _).symm).trans
      (σ.sum_filter_sameCycle_comp O.out (B · (σ ((σ ^ n) j))))

/-- The folded Cartan matrix may be computed at any vertex {lean}`j` of the column orbit {lean}`P`.
-/
theorem foldedCartanMatrix_apply_of_sameCycle (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) {P : Quotient (Equiv.Perm.SameCycle.setoid σ)}
    {j : I} (hj : σ.SameCycle j P.out) :
    B.foldedCartanMatrix σ O P = B.foldingScale σ O * ∑ i with σ.SameCycle i O.out, B i j := by
  rw [foldedCartanMatrix_apply, sum_apply_eq_of_sameCycle hσ O hj]

/-- The folding scale may be computed at any vertex {lean}`i₀` of the orbit {lean}`O`. -/
theorem foldingScale_eq_of_sameCycle (hσ : B.reindex σ σ = B)
    {O : Quotient (Equiv.Perm.SameCycle.setoid σ)} {i₀ : I} (hi₀ : σ.SameCycle i₀ O.out) :
    B.foldingScale σ O = 2 / ∑ i with σ.SameCycle i O.out, B i i₀ := by
  rw [foldingScale_def, sum_apply_eq_of_sameCycle hσ O hi₀]

/-- For a symmetric {lean}`σ`-invariant {lean}`B`, the row sums over an orbit {lean}`O` at a vertex
of {lean}`O` are $`d_O`. -/
theorem sum_apply_eq_of_sameCycle_out (hB : B.IsSymm) (hσ : B.reindex σ σ = B)
    {O : Quotient (Equiv.Perm.SameCycle.setoid σ)} {i : I} (hi : σ.SameCycle i O.out) :
    ∑ i' with σ.SameCycle i' O.out, B i i' = ∑ i' with σ.SameCycle i' O.out, B i' O.out := by
  rw [← sum_apply_eq_of_sameCycle hσ O hi]
  exact sum_congr rfl fun i' _ ↦ hB.apply i' i

/-- For positive definite {lean}`σ`-invariant {lean}`B` with diagonal entries $`2` and nonpositive
off-diagonal entries, the orbit column sum $`d_O` is $`1` or $`2`. The induced graph on {lean}`O` is
regular of degree $`2 - d_O`, and positive definiteness at the orbit sum $`\sum_{i \in O} \alpha_i`
gives $`d_O > 0`. -/
theorem sum_sameCycle_out_eq_one_or_eq_two (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ∑ i with σ.SameCycle i O.out, B i O.out = 1 ∨ ∑ i with σ.SameCycle i O.out, B i O.out = 2 := by
  set s : Finset I := {i | σ.SameCycle i O.out}
  have hmem : O.out ∈ s := by simpa [s] using Equiv.Perm.SameCycle.refl σ O.out
  -- `d_O ≤ 2`: only the diagonal entry of the column is positive.
  have hle : ∑ i ∈ s, B i O.out ≤ 2 := by
    rw [← add_sum_erase s _ hmem, hdiag]
    have : ∑ i ∈ s.erase O.out, B i O.out ≤ 0 :=
      sum_nonpos fun i hi ↦ hoff i _ (ne_of_mem_erase hi)
    omega
  -- `0 < d_O`: the norm of the orbit sum is `|O| d_O`.
  have hpos : 0 < ∑ i ∈ s, B i O.out := by
    have hne : (∑ i ∈ s, Pi.single i 1 : I → ℤ) ≠ 0 := fun h ↦ by
      simpa [Finset.sum_apply, Pi.single_apply, hmem] using congr_fun h O.out
    have hnorm := hB.dotProduct_mulVec_pos hne
    simp only [star_trivial, sum_dotProduct, dotProduct_sum, mulVec_sum] at hnorm
    have hcol : ∀ i' ∈ s, ∑ i ∈ s, (Pi.single i 1 ⬝ᵥ B *ᵥ Pi.single i' 1 : ℤ) =
        ∑ i ∈ s, B i O.out := fun i' hi' ↦ by
      simpa using sum_apply_eq_of_sameCycle hσ O (by simpa [s] using hi')
    rw [sum_congr rfl hcol, sum_const, nsmul_eq_mul] at hnorm
    exact pos_of_mul_pos_right hnorm (Nat.cast_nonneg _)
  omega

/-- *The folding scale $`c_O = 2 / d_O` satisfies $`c_O d_O = 2`*, for positive definite
{lean}`σ`-invariant {lean}`B` with diagonal entries $`2` and nonpositive off-diagonal entries: the
orbit column sum $`d_O` is $`1` or $`2`. -/
theorem foldingScale_mul_sum (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    B.foldingScale σ O * ∑ i with σ.SameCycle i O.out, B i O.out = 2 := by
  rw [foldingScale_def]
  rcases sum_sameCycle_out_eq_one_or_eq_two hB hdiag hoff hσ O with h | h <;> rw [h] <;> norm_num

/-- The folding scale $`c_O` is $`1` or $`2`. -/
theorem foldingScale_eq_one_or_eq_two (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    B.foldingScale σ O = 1 ∨ B.foldingScale σ O = 2 := by
  rw [foldingScale_def]
  rcases sum_sameCycle_out_eq_one_or_eq_two hB hdiag hoff hσ O with h | h <;> rw [h] <;> norm_num

/-- The folding scale $`c_O` is positive. -/
theorem foldingScale_pos (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) : 0 < B.foldingScale σ O := by
  rcases foldingScale_eq_one_or_eq_two hB hdiag hoff hσ O with h | h <;> rw [h] <;> norm_num

/-- *The diagonal entries of the folded Cartan matrix are $`2`.* -/
theorem foldedCartanMatrix_apply_self (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) : B.foldedCartanMatrix σ O O = 2 :=
  foldingScale_mul_sum hB hdiag hoff hσ O

/-- *The off-diagonal entries of the folded Cartan matrix are nonpositive.* -/
theorem foldedCartanMatrix_nonpos (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    {O P : Quotient (Equiv.Perm.SameCycle.setoid σ)} (hOP : O ≠ P) :
    B.foldedCartanMatrix σ O P ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (foldingScale_pos hB hdiag hoff hσ O).le <|
    sum_nonpos fun i hi ↦ hoff i _ <|
      Equiv.Perm.ne_of_sameCycle_out (by simpa using hi) (Equiv.Perm.SameCycle.refl σ P.out) hOP

end CartanMatrix

/-! ### The folded Gram matrix and its symmetrizer -/

section GramMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℤ) (σ : Equiv.Perm I)

/-- The folded Gram matrix $`G_{O,P} = \langle \beta_O, \beta_P \rangle` of a permutation {lean}`σ`
of the vertices: the Gram matrix, for the form $`\langle a, b \rangle = a \cdot (B b)` read over
$`\mathbb{Q}`, of the folded simple roots $`\beta_O`, given by {name}`Equiv.Perm.orbitMean` of
{lean}`σ` and $`O`. -/
noncomputable def foldedGramMatrix :
    Matrix (Quotient (Equiv.Perm.SameCycle.setoid σ)) (Quotient (Equiv.Perm.SameCycle.setoid σ))
      ℚ :=
  Matrix.of fun O P ↦ σ.orbitMean O ⬝ᵥ B.map (Int.cast : ℤ → ℚ) *ᵥ σ.orbitMean P

theorem foldedGramMatrix_apply (O P : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    B.foldedGramMatrix σ O P = σ.orbitMean O ⬝ᵥ B.map (Int.cast : ℤ → ℚ) *ᵥ σ.orbitMean P :=
  (rfl)

/-- The folded Gram matrix is the congruence of {lean}`B` by the matrix whose rows are the folded
simple roots. -/
theorem foldedGramMatrix_eq_mul_mul_transpose :
    B.foldedGramMatrix σ =
      Matrix.of σ.orbitMean * B.map (Int.cast : ℤ → ℚ) * (Matrix.of σ.orbitMean)ᵀ := by
  ext O P
  rw [foldedGramMatrix_apply, dotProduct_mulVec, Matrix.mul_apply]
  simp [vecMul, dotProduct, Matrix.mul_apply]

variable {B} in
/-- *The folded Gram matrix of a positive definite {lean}`B` is positive definite.* No invariance of
{lean}`B` under {lean}`σ` is needed. -/
theorem posDef_foldedGramMatrix (hB : B.PosDef) : (B.foldedGramMatrix σ).PosDef := by
  classical
  -- `G` is a congruence of `B` by the matrix of the linearly independent folded simple roots.
  rw [foldedGramMatrix_eq_mul_mul_transpose, ← conjTranspose_eq_transpose_of_trivial]
  exact (TauCeti.Matrix.posDef_map_intCast hB).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff.mpr σ.linearIndependent_orbitMean)

variable {B σ}

/-- For a {lean}`σ`-invariant {lean}`B`, the folded Gram matrix is the column sum of {lean}`B` over
{lean}`O` at any vertex {lean}`j` of {lean}`P`, divided by $`|O|`:
$`\langle \beta_O, \beta_P \rangle = |O|^{-1} \sum_{i \in O} B i j`. In particular
$`\langle \beta_O, \beta_O \rangle = d_O / |O|`. -/
theorem foldedGramMatrix_apply_eq_sum_div_card (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) {P : Quotient (Equiv.Perm.SameCycle.setoid σ)}
    {j : I} (hj : σ.SameCycle j P.out) :
    B.foldedGramMatrix σ O P =
      ((∑ i with σ.SameCycle i O.out, B i j : ℤ) : ℚ) / #{i | σ.SameCycle i O.out} := by
  have hP : (#{j | σ.SameCycle j P.out} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (σ.card_sameCycle_out_pos P).ne'
  -- Each column sum over `O` at a vertex of `P` is the one at `j`.
  have hcol : ∀ j' ∈ ({j' | σ.SameCycle j' P.out} : Finset I),
      ∑ i with σ.SameCycle i O.out, (B i j' : ℚ) =
        ((∑ i with σ.SameCycle i O.out, B i j : ℤ) : ℚ) :=
    fun j' hj' ↦ by
      rw [sum_apply_eq_of_sameCycle hσ O (hj.trans (mem_filter.mp hj').2.symm), Int.cast_sum]
  simp_rw [foldedGramMatrix_apply, Equiv.Perm.orbitMean_dotProduct, mulVec,
    Equiv.Perm.dotProduct_orbitMean, ← mul_sum, map_apply]
  rw [sum_comm, sum_congr rfl hcol, sum_const, nsmul_eq_mul]
  field_simp

variable (B σ) in
/-- The folding symmetrizer $`\delta_O = (c_O |O|)^{-1}` of a {lean}`σ`-orbit {lean}`O`, where
$`c_O` is the folding scale {lean}`Matrix.foldingScale B σ O`. When {lean}`B` is positive definite
and {lean}`σ`-invariant with diagonal entries $`2` and nonpositive off-diagonal entries,
$`c_O d_O = 2` for the column sum $`d_O` of {lean}`B` over {lean}`O`
({name}`Matrix.foldingScale_mul_sum`), so the symmetrizer is $`d_O / (2 |O|)`. -/
noncomputable def foldingSymmetrizer (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) : ℚ :=
  ((B.foldingScale σ O : ℚ) * #{i | σ.SameCycle i O.out})⁻¹

theorem foldingSymmetrizer_def (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    B.foldingSymmetrizer σ O = ((B.foldingScale σ O : ℚ) * #{i | σ.SameCycle i O.out})⁻¹ :=
  (rfl)

/-- The folding symmetrizer is positive. -/
theorem foldingSymmetrizer_pos (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O : Quotient (Equiv.Perm.SameCycle.setoid σ)) : 0 < B.foldingSymmetrizer σ O := by
  have hc : (0 : ℚ) < B.foldingScale σ O := by exact_mod_cast foldingScale_pos hB hdiag hoff hσ O
  have hO := σ.card_sameCycle_out_pos O
  rw [foldingSymmetrizer_def]
  positivity

/-- *The folding symmetrizer symmetrizes the folded Cartan matrix*: multiplying row {lean}`O` of the
folded Cartan matrix by $`\delta_O` gives the folded Gram matrix,
$`\delta_O C_{O,P} = \langle \beta_O, \beta_P \rangle`. -/
theorem foldingSymmetrizer_mul_foldedCartanMatrix (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O P : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    B.foldingSymmetrizer σ O * B.foldedCartanMatrix σ O P = B.foldedGramMatrix σ O P := by
  have hc : (B.foldingScale σ O : ℚ) ≠ 0 := by
    exact_mod_cast (foldingScale_pos hB hdiag hoff hσ O).ne'
  have hO : (#{i | σ.SameCycle i O.out} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (σ.card_sameCycle_out_pos O).ne'
  rw [foldedGramMatrix_apply_eq_sum_div_card hσ O (Equiv.Perm.SameCycle.refl σ P.out),
    foldedCartanMatrix_apply, foldingSymmetrizer_def]
  push_cast
  field_simp

/-- *The Cartan integers of the folded simple roots.* The folded Cartan matrix is
$`C_{O,P} = 2 \langle \beta_O, \beta_P \rangle / \langle \beta_O, \beta_O \rangle`, the Cartan
matrix, with $`H` rows, of the vectors $`\beta_O` for the form of {lean}`B`. -/
theorem foldedCartanMatrix_apply_eq_two_mul_div (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B)
    (O P : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    (B.foldedCartanMatrix σ O P : ℚ) =
      2 * B.foldedGramMatrix σ O P / B.foldedGramMatrix σ O O := by
  have hδ := (foldingSymmetrizer_pos hB hdiag hoff hσ O).ne'
  rw [← foldingSymmetrizer_mul_foldedCartanMatrix hB hdiag hoff hσ,
    ← foldingSymmetrizer_mul_foldedCartanMatrix hB hdiag hoff hσ,
    foldedCartanMatrix_apply_self hB hdiag hoff hσ]
  field_simp
  ring

end GramMatrix

/-! ### The orbit string bound -/

variable {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℤ}

/-- *The orbit string bound.* Let {lean}`O` be a set of vertices on which the row sums of a
symmetric {lean}`B` with nonpositive off-diagonal entries are a constant {lean}`d` with
{lean}`c * d = 2` for some $`c > 0`, and let $`j \notin O` be a vertex with {lean}`B j j = 2` and
$`B i j \ge -1` for $`i \in O`. If $`\alpha_j + \sum_{i \in O} s_i \alpha_i` has norm two for some
$`s \ge 0`, then $`\sum_{i \in O} s_i \le -c \sum_{i \in O} B i j`. -/
theorem IsSymm.sum_le_of_mem_normTwoShell (hB : B.IsSymm) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    {O : Finset I} {j : I} (hj : j ∉ O) (hjj : B j j = 2) {c d : ℤ} (hcd : c * d = 2)
    (hc : 0 < c) (hrow : ∀ i ∈ O, ∑ i' ∈ O, B i i' = d) (hcol : ∀ i ∈ O, -1 ≤ B i j)
    {s : I → ℤ} (hs : ∀ i ∈ O, 0 ≤ s i)
    (hmem : Pi.single j 1 + ∑ i ∈ O, s i • Pi.single i 1 ∈ B.normTwoShell) :
    ∑ i ∈ O, s i ≤ c * -∑ i ∈ O, B i j := by
  rw [mem_normTwoShell, IsSymm.add_dotProduct_mulVec_add hB] at hmem
  have e1 : (Pi.single j 1 : I → ℤ) ⬝ᵥ B *ᵥ Pi.single j 1 = 2 := by simp [hjj]
  have e2 : (Pi.single j 1 : I → ℤ) ⬝ᵥ B *ᵥ ∑ i ∈ O, s i • Pi.single i 1 =
      ∑ i ∈ O, s i * B i j := by
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact sum_congr rfl fun i _ ↦ by simp [hB.apply i j]
  have e3 : (∑ i ∈ O, s i • Pi.single i 1 : I → ℤ) ⬝ᵥ B *ᵥ ∑ i ∈ O, s i • Pi.single i 1 =
      ∑ i ∈ O, ∑ i' ∈ O, s i * B i i' * s i' := by
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, sum_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, mul_sum]
    refine sum_comm.trans (sum_congr rfl fun i _ ↦ sum_congr rfl fun i' _ ↦ ?_)
    simp only [mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, col_apply, one_mul]
    ring
  rw [e1, e2, e3] at hmem
  have hquad := mul_le_mul_of_nonneg_left (hB.mul_sum_sq_le hoff hrow s) hc.le
  rw [← mul_assoc, hcd] at hquad
  have hc12 : c = 1 ∨ c = 2 := by
    have : 0 < d := by nlinarith
    have : c ≤ 2 := by nlinarith
    omega
  -- Termwise, `sᵢ ≤ sᵢ² + c wᵢ - c wᵢ sᵢ` for `wᵢ = -B i j ∈ {0, 1}`.
  have hterm : ∑ i ∈ O, s i ≤ ∑ i ∈ O, (s i ^ 2 + c * -B i j + c * (s i * B i j)) :=
    sum_le_sum fun i hi ↦ by
      have h1 := hcol i hi
      have h2 := hoff i j (ne_of_mem_of_not_mem hi hj)
      have h3 := hs i hi
      rcases (by omega : B i j = 0 ∨ B i j = -1) with h | h <;> rw [h] <;>
        rcases (by omega : s i = 0 ∨ s i = 1 ∨ 2 ≤ s i) with h' | h' | h' <;>
        rcases hc12 with rfl | rfl <;> nlinarith
  simp only [sum_add_distrib, ← mul_sum, sum_neg_distrib] at hterm
  nlinarith

end Matrix
