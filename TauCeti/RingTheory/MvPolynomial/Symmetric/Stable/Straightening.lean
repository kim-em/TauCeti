/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
import TauCeti.Data.Fin.StrictAnti
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi--Trudi determinants of integer sequences and the straightening rule

For an integer sequence $`\alpha = (\alpha_0, \ldots, \alpha_{l-1})` the Jacobi--Trudi determinant

$`s_{\alpha} = \det (h_{\alpha_i - i + j})_{0 \le i, j < l}`,

with $`h_m = 0` for $`m < 0`, is an element of the ring $`\Lambda_R` of symmetric functions over a
commutative ring $`R` ({forward}`TauCeti.SymmetricFunction.schurInt`). When $`\alpha` is the
sequence of row lengths of a Young diagram $`\lambda` with at most $`l` rows, this is the Schur
function $`s_{\lambda}` by the Jacobi--Trudi identity
({forward}`TauCeti.SymmetricFunction.schurInt_rowLen`). For other sequences these determinants arise
as the values on $`1` of products of Bernstein's creation operators, and in general whenever a
Jacobi--Trudi-type determinant is indexed by a sequence that is not a partition.

The *straightening rule* reduces every $`s_{\alpha}` to zero or to a signed Schur function. Put
$`\beta_i = \alpha_i + l - 1 - i`. Row $`i` of the matrix is $`(h_{\beta_i - (l - 1 - j)})_j`, so it
depends on $`\alpha` only through $`\beta_i`, and

* if some $`\beta_i` is negative then row $`i` vanishes and $`s_{\alpha} = 0`
  ({forward}`TauCeti.SymmetricFunction.schurInt_eq_zero_of_neg`);
* if two of the $`\beta_i` are equal then two rows agree and $`s_{\alpha} = 0`
  ({forward}`TauCeti.SymmetricFunction.schurInt_eq_zero_of_sub_eq`);
* permuting the $`\beta_i` permutes the rows, which multiplies $`s_{\alpha}` by the sign of the
  permutation ({forward}`TauCeti.SymmetricFunction.schurInt_perm`);
* otherwise the $`\beta_i` are distinct natural numbers; a permutation $`\sigma` sorts them into
  decreasing order, and the sorted sequence $`\beta \circ \sigma` is the sequence of beta-numbers
  $`\lambda_i + (l - 1 - i)` ({name}`YoungDiagram.betaNumber`) of a unique diagram $`\lambda` with
  at most $`l` rows. Then $`s_{\alpha} = \operatorname{sgn}(\sigma) s_{\lambda}`
  ({forward}`TauCeti.SymmetricFunction.schurInt_eq_sign_mul_of_betaNumber` and
  {forward}`TauCeti.SymmetricFunction.exists_schurInt_eq_sign_mul`).

Swapping two adjacent entries of $`\beta` gives the relation
$`s_{\ldots, m, n, \ldots} = - s_{\ldots, n - 1, m + 1, \ldots}`
({forward}`TauCeti.SymmetricFunction.schurInt_update_sub_one_update_add_one`); for instance
$`s_{(1,2)} = 0` and $`s_{(0,2)} = - s_{(1,1)}`.

## Main definitions

* $`\operatorname{schurInt}(R, \alpha)`: the Jacobi--Trudi determinant
  $`\det (h_{\alpha_i - i + j})` of an integer sequence
  {forward_lean (ns := TauCeti.SymmetricFunction)}`(α : Fin l → ℤ)`.

## Main results

* {forward}`TauCeti.SymmetricFunction.schurInt_rowLen`: for a diagram with at most $`l` rows,
  $`s_{\alpha}` is the Schur function.
* {forward}`TauCeti.SymmetricFunction.linearMap_ext_schurInt`: linear maps out of $`\Lambda_R`
  agreeing on every $`s_{\alpha}` are equal.
* {forward}`TauCeti.SymmetricFunction.schurInt_perm`: permuting the shifted sequence $`\beta`
  multiplies $`s_{\alpha}` by the sign.
* {forward}`TauCeti.SymmetricFunction.schurInt_eq_zero_of_neg`,
  {forward}`TauCeti.SymmetricFunction.schurInt_eq_zero_of_sub_eq`: the two vanishing cases.
* {forward}`TauCeti.SymmetricFunction.schurInt_eq_sign_mul_of_betaNumber`,
  {forward}`TauCeti.SymmetricFunction.exists_schurInt_eq_sign_mul`: *the straightening rule*.
* {forward}`TauCeti.SymmetricFunction.schurInt_update_sub_one_update_add_one`: the adjacent exchange
  relation.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 3, and Section 5, Example 29.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Definition 2.8.1 and
  Exercise 2.9.1.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open Equiv

section CommRing

variable (R : Type*) [CommRing R] {l : ℕ}

/-- The *Jacobi--Trudi determinant* $`s_{\alpha} = \det (h_{\alpha_i - i + j})_{0 \le i, j < l}` of
an integer sequence $`\alpha = (\alpha_0, \ldots, \alpha_{l-1})`, with $`h_m = 0` for $`m < 0`. When
{lean}`α` lists the row lengths of a Young diagram with at most {lean}`l` rows it is that diagram's
Schur function ({forward}`TauCeti.SymmetricFunction.schurInt_rowLen`); in general it is $`0` or a
Schur function up to sign, by the straightening rule
({forward}`TauCeti.SymmetricFunction.exists_schurInt_eq_sign_mul`). -/
noncomputable def schurInt (α : Fin l → ℤ) : SymmetricFunction R :=
  (Matrix.of fun i j : Fin l => hsymmInt R (α i - (i : ℕ) + (j : ℕ))).det

variable {R}

theorem schurInt_def (α : Fin l → ℤ) :
    schurInt R α = (Matrix.of fun i j : Fin l => hsymmInt R (α i - (i : ℕ) + (j : ℕ))).det :=
  (rfl)

/-- The Jacobi--Trudi determinant of the empty sequence is $`1`. -/
@[simp]
theorem schurInt_fin_zero (α : Fin 0 → ℤ) : schurInt R α = 1 :=
  Matrix.det_fin_zero

/-- The Jacobi--Trudi determinant of a sequence of length one is $`h_{\alpha_0}`. -/
@[simp]
theorem schurInt_fin_one (α : Fin 1 → ℤ) : schurInt R α = hsymmInt R (α 0) := by
  simp [schurInt_def]

/-- Changing coefficients fixes the Jacobi--Trudi determinants. -/
@[simp]
theorem map_schurInt {S : Type*} [CommRing S] (f : R →+* S) (α : Fin l → ℤ) :
    map f (schurInt R α) = schurInt S α := by
  rw [schurInt_def, RingHom.map_det, schurInt_def]
  congr 1
  ext i j
  simp

/-- *The Jacobi--Trudi identity*: for a Young diagram {lean}`μ` with at most {lean}`l` rows, the
Jacobi--Trudi determinant of its first {lean}`l` row lengths is its Schur function $`s_{\mu}`. -/
theorem schurInt_rowLen (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ l) :
    schurInt R (fun i : Fin l => (μ.rowLen i : ℤ)) =
      DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) :=
  (of_stableSchur_shapePartition_eq_det_hsymmInt μ hμ).symm

/-- *Extensionality on Jacobi--Trudi determinants*: two {lean}`R`-linear maps out of $`\Lambda_R`
are equal once they agree on every $`s_{\alpha}`, since the Schur functions, which form a basis, are
among them. -/
theorem linearMap_ext_schurInt {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : SymmetricFunction R →ₗ[R] M}
    (h : ∀ (l : ℕ) (α : Fin l → ℤ), f (schurInt R α) = g (schurInt R α)) : f = g :=
  (schurBasis R).ext fun μ => by
    rw [schurBasis_apply, of_stableSchur_eq_det_hsymmInt μ.2 le_rfl, ← schurInt_def]
    exact h _ _

/-- *Permuting the shifted sequence.* Write $`\beta_i = \alpha_i + l - 1 - i`. Replacing $`\beta` by
$`\beta \circ \sigma`, that is {lean}`α` by {lean}`fun i => α (σ i) - (σ i : ℕ) + (i : ℕ)`,
multiplies the Jacobi--Trudi determinant by the sign of {lean}`σ`: it permutes the rows of the
matrix. -/
theorem schurInt_perm (α : Fin l → ℤ) (σ : Perm (Fin l)) :
    schurInt R (fun i => α (σ i) - (σ i : ℕ) + (i : ℕ)) = Perm.sign σ * schurInt R α := by
  rw [schurInt_def, schurInt_def, ← Matrix.det_permute]
  congr 1
  ext i j
  simp

/-- *A negative shifted entry kills the determinant*: if $`\beta_i = \alpha_i + l - 1 - i < 0` for
some {lean}`i`, then every entry $`h_{\alpha_i - i + j}` of row {lean}`i` has negative degree, so
$`s_{\alpha} = 0`. -/
theorem schurInt_eq_zero_of_neg (α : Fin l → ℤ) {i : Fin l} (hi : α i + l - 1 - (i : ℕ) < 0) :
    schurInt R α = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i fun j =>
    hsymmInt_of_neg (by have := j.isLt; omega)

/-- *A repeated shifted entry kills the determinant*: if $`\beta_i = \beta_j` for $`i \ne j`, that
is $`\alpha_i - i = \alpha_j - j`, then rows {lean}`i` and {lean}`j` agree, so $`s_{\alpha} = 0`. -/
theorem schurInt_eq_zero_of_sub_eq (α : Fin l → ℤ) {i j : Fin l} (hij : i ≠ j)
    (h : α i - (i : ℕ) = α j - (j : ℕ)) : schurInt R α = 0 :=
  Matrix.det_zero_of_row_eq hij (funext fun k => by simp [h])

/-- *The straightening rule, sign form.* Write $`\beta_i = \alpha_i + l - 1 - i`. If a permutation
{lean}`σ` sorts $`\beta` into the beta-numbers $`\mu_i + (l - 1 - i)` of a Young diagram {lean}`μ`
with at most {lean}`l` rows, that is $`\beta(\sigma(i)) = \operatorname{betaNumber}(\mu, l, i)`
({name}`YoungDiagram.betaNumber`), then $`s_{\alpha} = \operatorname{sgn}(\sigma) s_{\mu}`. -/
theorem schurInt_eq_sign_mul_of_betaNumber (α : Fin l → ℤ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ l) (σ : Perm (Fin l))
    (h : ∀ i, α (σ i) + l - 1 - (σ i : ℕ) = μ.betaNumber l i) :
    schurInt R α = ((Perm.sign σ : ℤ) : SymmetricFunction R) *
      DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) := by
  have hα : α = fun k => (μ.rowLen (σ.symm k) : ℤ) - (σ.symm k : ℕ) + (k : ℕ) := by
    funext k
    have hk := h (σ.symm k)
    rw [apply_symm_apply, YoungDiagram.betaNumber_def] at hk
    have := (σ.symm k).isLt
    omega
  rw [hα, schurInt_perm (fun i : Fin l => (μ.rowLen i : ℤ)) σ.symm, schurInt_rowLen μ hμ,
    Perm.sign_symm]

/-- *The straightening rule.* Write $`\beta_i = \alpha_i + l - 1 - i`. If the $`\beta_i` are
nonnegative and pairwise distinct, there are a Young diagram $`\mu` with at most {lean}`l` rows and
a permutation $`\sigma` sorting $`\beta` into the beta-numbers of $`\mu`, and then
$`s_{\alpha} = \operatorname{sgn}(\sigma) s_{\mu}`. The diagram and the permutation are unique
({name}`YoungDiagram.eq_of_betaNumber_eq` and {name}`StrictAnti.perm_eq`). In every other case
$`s_{\alpha} = 0`, by {name}`TauCeti.SymmetricFunction.schurInt_eq_zero_of_neg` and
{name}`TauCeti.SymmetricFunction.schurInt_eq_zero_of_sub_eq`. -/
theorem exists_schurInt_eq_sign_mul (α : Fin l → ℤ) (h0 : ∀ i, 0 ≤ α i + l - 1 - (i : ℕ))
    (hinj : Function.Injective fun i => α i - (i : ℕ)) :
    ∃ (μ : YoungDiagram) (σ : Perm (Fin l)), μ.colLen 0 ≤ l ∧
      (∀ i, α (σ i) + l - 1 - (σ i : ℕ) = μ.betaNumber l i) ∧
      schurInt R α = ((Perm.sign σ : ℤ) : SymmetricFunction R) *
        DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) := by
  -- The shifted sequence `β`, as natural numbers.
  set β : Fin l → ℕ := fun i => (α i + l - 1 - (i : ℕ)).toNat
  have hβα : ∀ i, (β i : ℤ) = α i + l - 1 - (i : ℕ) := fun i => Int.toNat_of_nonneg (h0 i)
  have hβinj : Function.Injective β := fun i j hij => hinj <| by
    have := congrArg (Nat.cast : ℕ → ℤ) hij
    rw [hβα, hβα] at this
    dsimp only
    omega
  -- Sort `β` into decreasing order; the sorted sequence is a sequence of beta-numbers.
  obtain ⟨μ, hμ, hμβ⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hβinj.strictAnti_sortDesc
  have h : ∀ i, α (Tuple.sortDesc β i) + l - 1 - (Tuple.sortDesc β i : ℕ) = μ.betaNumber l i :=
    fun i => by rw [hμβ i, Function.comp_apply, hβα]
  exact ⟨μ, Tuple.sortDesc β, hμ, h, schurInt_eq_sign_mul_of_betaNumber α μ hμ _ h⟩

/-- *The adjacent exchange relation*
$`s_{\ldots, m, n, \ldots} = - s_{\ldots, n - 1, m + 1, \ldots}`: exchanging the shifted entries
$`\beta_i` and $`\beta_j` at adjacent positions $`j = i + 1` changes the sign of the Jacobi--Trudi
determinant. -/
theorem schurInt_update_sub_one_update_add_one (α : Fin l → ℤ) {i j : Fin l}
    (hij : (j : ℕ) = i + 1) :
    schurInt R (Function.update (Function.update α i (α j - 1)) j (α i + 1)) = -schurInt R α := by
  have hne : i ≠ j := fun h => by simp [h] at hij
  have hα : Function.update (Function.update α i (α j - 1)) j (α i + 1) =
      fun k => α (swap i j k) - (swap i j k : ℕ) + (k : ℕ) := by
    funext k
    rcases eq_or_ne k j with rfl | hkj
    · simp only [Function.update_self, swap_apply_right]
      omega
    rcases eq_or_ne k i with rfl | hki
    · simp only [Function.update_of_ne hkj, Function.update_self, swap_apply_left]
      omega
    simp [Function.update_of_ne hkj, Function.update_of_ne hki, swap_apply_of_ne_of_ne hki hkj]
  rw [hα, schurInt_perm, Perm.sign_swap hne]
  simp

end CommRing

end SymmetricFunction

end TauCeti
