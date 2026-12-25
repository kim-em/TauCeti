/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.mul_apply` expands a product entry as a sum; it also re-exports
-- `Mathlib.Data.Matrix.Diagonal`, which supplies `Matrix.diagonal_apply_eq`.
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic
-- `Fin.prod_castLE_dvd_prod_of_injective`, used only inside proofs below.
import TauCeti.Algebra.BigOperators.Fin
-- `Matrix.det_mul_eq_sum_prod_mul_det_submatrix` expands the minors of a product.
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility of matrix entries and minors under multiplication

A common divisor of the entries of a matrix survives multiplication on either side: every
entry of $`P \cdot A \cdot Q` is an $`S`-combination of entries of $`A`, so anything dividing all of
those divides all of these. Likewise a common divisor of the coordinates of a vector divides
every coordinate of its product with a matrix.

Nothing in the entrywise statements needs invertibility, a square shape, or a diagonal target —
only that the products are conformable — so they are at {name}`NonUnitalCommSemiring` and
rectangular. No multiplicative identity is involved; multiplication is used both associatively
and commutatively.

The same holds one level up, for the $`k \times k` minors over a commutative ring: each minor of
$`P \cdot A \cdot Q` is an $`R`-combination of minors of $`A`. Applied to
$`\operatorname{diagonal}(c_1) \cdot Q \cdot \operatorname{diagonal}(c_2)` with $`c_1`, $`c_2`
divisibility chains, whose $`k \times k` minors are all divisible by the products of the first $`k`
entries of $`c_1` and of $`c_2`, this bounds the leading invariant factors of a product of two
matrices from below by those of the factors.

The Smith-normal-form theory consumes these statements, but none has a Smith-normal-form
hypothesis and none should require importing that theory to reach.

The minor statements generalize the leading-minor expansion by which the AINTLIB
LeanModularForms project (Chris Birkbeck, LeanModularForms/HeckeRIngs/GLn/DiagonalCosets.lean)
proves the uniqueness of the Smith normal form, from one diagonal factor to two.

## Main results

* {forward}`Matrix.dvd_mul_mul_apply`: a common divisor of the entries of $`A` divides every entry
  of $`P \cdot A \cdot Q`.
* {forward}`Matrix.dvd_mulVec_apply`: a common divisor of the coordinates of $`v` divides every
  coordinate of $`N \cdot v`.
* {forward}`Matrix.pow_dvd_dotProduct_pow_of_dvd_sub_pow`: the Frobenius dot-product divisibility
  from {forward}`Matrix.pow_dvd_dotProduct_pow` still holds for a right vector congruent to a vector
  of powers modulo $`d^{p^e}`.
* {forward}`Matrix.dvd_diag_of_dvd_entries`: if $`L \cdot A \cdot R` is {name}`Matrix.diagonal`
  $`d`, then a common divisor of the entries of $`A` divides every $`d(k)`.
* {forward}`Matrix.forall_dvd_apply_iff_of_mul_eq_mul`: if $`W \cdot B = A \cdot W`, then an element
  coprime to $`\det W` divides every entry of $`A` exactly when it divides every entry of $`B` —
  $`A` and $`B` are conjugate after inverting $`\det W`.
* {forward}`Matrix.exists_diagonal_mul_eq_mul_diagonal_iff`:
  $`\operatorname{diagonal}(a) \cdot W = v \cdot \operatorname{diagonal}(a)` for some matrix $`W`
  exactly when $`a(i) \mid v(i, j) \cdot a(j)` for all $`i` and $`j` (over a domain with every
  $`a(i)` nonzero, this says
  $`\operatorname{diagonal}(a^{-1}) \cdot v \cdot \operatorname{diagonal}(a)`, computed in the
  fraction field, is integral); by {forward}`Matrix.isUnit_det_of_diagonal_mul_eq_mul_diagonal`,
  over a domain with every $`a(i)` nonzero, such a $`W` has unit determinant when $`v` does.
* {forward}`Matrix.dvd_of_forall_dvd_vecMul`: a common divisor of the entries of $`r \cdot \tau`,
  with $`\det \tau` a unit, divides every entry of $`r`.
* {forward}`Matrix.dvd_apply_mul_of_dvd_row`: if $`a(i) \cdot b(i)` divides row $`i` of
  $`\sigma \cdot \operatorname{diagonal}(a) \cdot \tau \cdot \operatorname{diagonal}(b)`, with
  $`\det \tau` a unit and $`b(i)` divisible by every $`b(j)`, then
  $`a(i) \mid \sigma(i, k) \cdot a(k)` for every $`k`.
* {forward}`Matrix.dvd_det_submatrix_mul_mul`: a common divisor of the minors of $`A` divides every
  minor of $`P \cdot A \cdot Q` of the same size.
* {forward}`Matrix.prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal`: the minors
  of $`\operatorname{diagonal}(c_1) \cdot Q \cdot \operatorname{diagonal}(c_2)` for divisibility
  chains $`c_1`, $`c_2`.
* {forward}`Matrix.prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq`: if
  $`P \cdot \operatorname{diagonal}(c_1) \cdot Q \cdot \operatorname{diagonal}(c_2) \cdot S = \operatorname{diagonal}(d)`,
  then the product of the first $`k` entries of $`d` is divisible by those of $`c_1` and $`c_2`.
-/

public section

namespace Matrix

variable {l m n o S : Type*} [NonUnitalCommSemiring S]

/-- *A common divisor of the entries survives two-sided multiplication.* If {lean}`c` divides every
entry of {lean}`A`, then it divides every entry of $`P \cdot A \cdot Q`, since each entry of the
product is an {lean}`S`-combination of entries of {lean}`A`. -/
theorem dvd_mul_mul_apply [Fintype m] [Fintype n] {A : Matrix m n S} {c : S}
    (hc : ∀ i j, c ∣ A i j) (P : Matrix l m S) (Q : Matrix n o S) (i : l) (j : o) :
    c ∣ (P * A * Q) i j := by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Dvd.dvd.mul_right (Finset.dvd_sum fun p _ ↦ (hc p k).mul_left _) _

/-- *A common divisor of the coordinates survives multiplication by a matrix.* If {lean}`c` divides
every coordinate of {lean}`v`, then it divides every coordinate of {lean}`N *ᵥ v`. -/
theorem dvd_mulVec_apply [Fintype n] {v : n → S} {c : S} (hc : ∀ j, c ∣ v j) (N : Matrix m n S)
    (i : m) : c ∣ (N *ᵥ v) i :=
  Finset.dvd_sum fun j _ ↦ (hc j).mul_left _

/-- If {lean}`d` divides a dot product and $`d^{p^e}` divides the prime {lean}`p`, then $`d^{p^e}`
divides the dot product of the entrywise $`p^e`-th powers. -/
theorem pow_dvd_dotProduct_pow {R : Type*} [CommRing R] [Fintype n] {p e : ℕ}
    (hp : p.Prime) {d : R} (hd : d ^ (p ^ e) ∣ (p : R)) {x y : n → R} (h : d ∣ x ⬝ᵥ y) :
    d ^ (p ^ e) ∣ (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ (fun i ↦ y i ^ (p ^ e)) := by
  let I : Ideal R := Ideal.span {d ^ (p ^ e)}
  let ρ := Ideal.Quotient.mk I
  have h0 (r : R) : ρ r = 0 ↔ d ^ (p ^ e) ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  by_cases hI : I = ⊤
  · exact (h0 _).1 (Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Submodule.mem_top))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ρ]
    exact (h0 _).2 hd)
  have hpow := (h0 _).2 (pow_dvd_pow_of_dvd h (p ^ e))
  simp only [dotProduct, map_pow, map_sum, map_mul] at hpow
  apply (h0 _).1
  simpa only [dotProduct, map_sum, map_mul, map_pow, ← mul_pow, ← sum_pow_char_pow p e]
    using hpow

/-- If $`d^{p^e}` divides the prime {lean}`p`, {lean}`y` is a coordinatewise root of {lean}`z`
modulo $`d^{p^e}`, and {lean}`d` divides {lean}`x ⬝ᵥ y`, then $`d^{p^e}` divides the dot product of
the entrywise $`p^e`-th powers of {lean}`x` with {lean}`z`. This is the modular-root variant of
{name}`Matrix.pow_dvd_dotProduct_pow`, as in the source's lemma on sums of powers at a modular root
in grh/src/New/Derivatives/Divisibility/NullFrames.lean of grh-lean at commit 72fead1. -/
theorem pow_dvd_dotProduct_pow_of_dvd_sub_pow {R : Type*} [CommRing R] [Fintype n] {p e : ℕ}
    (hp : p.Prime) {d : R} (hd : d ^ (p ^ e) ∣ (p : R)) {x y z : n → R}
    (hroot : ∀ i, d ^ (p ^ e) ∣ z i - y i ^ (p ^ e)) (h : d ∣ x ⬝ᵥ y) :
    d ^ (p ^ e) ∣ (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ z := by
  have hdiff : d ^ (p ^ e) ∣
      (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ z -
        (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ (fun i ↦ y i ^ (p ^ e)) := by
    rw [← dotProduct_sub]
    exact Finset.dvd_sum fun i _ ↦ (hroot i).mul_left _
  exact (dvd_iff_dvd_of_dvd_sub hdiff).2 (pow_dvd_dotProduct_pow hp hd h)

/-- *Every common divisor of the entries divides every diagonal entry.* Each {lean}`d k` is the
$`(k, k)` entry of $`L \cdot A \cdot R`, hence an {lean}`S`-combination of the entries of {lean}`A`.
-/
theorem dvd_diag_of_dvd_entries [Fintype m] [Fintype n] [DecidableEq o] (A : Matrix m n S)
    (c : S) (d : o → S) (L : Matrix o m S) (R : Matrix n o S)
    (h : L * A * R = Matrix.diagonal d) (hc : ∀ i j, c ∣ A i j) (k : o) : c ∣ d k := by
  have hkk := congr_fun₂ h k k
  rw [Matrix.diagonal_apply_eq] at hkk
  exact hkk ▸ dvd_mul_mul_apply hc L R k k

/-- *Conjugation by a matrix of determinant coprime to {lean}`e` preserves divisibility by
{lean}`e`.* If $`W \cdot B = A \cdot W`, then {lean}`adjugate W * A * W = det W • B` and
{lean}`W * B * adjugate W = det W • A`, so an {lean}`e` coprime to {lean}`det W` divides every entry
of {lean}`A` exactly when it divides every entry of {lean}`B`. -/
theorem forall_dvd_apply_iff_of_mul_eq_mul {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B W : Matrix n n R} (h : W * B = A * W) {e : R} (he : IsCoprime e W.det) :
    (∀ i j, e ∣ A i j) ↔ ∀ i j, e ∣ B i j := by
  constructor
  · intro hA i j
    have hij := dvd_mul_mul_apply hA W.adjugate W i j
    rw [mul_assoc, ← h, ← mul_assoc, adjugate_mul, smul_mul, one_mul, Matrix.smul_apply,
      smul_eq_mul] at hij
    exact he.dvd_of_dvd_mul_left hij
  · intro hB i j
    have hij := dvd_mul_mul_apply hB W W.adjugate i j
    rw [h, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul] at hij
    exact he.dvd_of_dvd_mul_left hij

/-- *Divisibility criterion for
$`\operatorname{diagonal}(a) \cdot W = v \cdot \operatorname{diagonal}(a)`.* Such a matrix $`W`
exists exactly when $`a(i) \mid v(i, j) \cdot a(j)` for all $`i` and $`j`, with $`W(i, j)` a witness
of the divisibility. No hypothesis on {lean}`a` is needed. Over a domain with every $`a(i)` nonzero,
$`W` is then $`\operatorname{diagonal}(a^{-1}) \cdot v \cdot \operatorname{diagonal}(a)` computed in
the fraction field, so the criterion says that this conjugate is integral. -/
theorem exists_diagonal_mul_eq_mul_diagonal_iff [Fintype m] [DecidableEq m] {a : m → S}
    {v : Matrix m m S} :
    (∃ W : Matrix m m S, diagonal a * W = v * diagonal a) ↔ ∀ i j, a i ∣ v i j * a j := by
  refine ⟨fun ⟨W, h⟩ i j ↦ ⟨W i j, by simpa using (congrFun (congrFun h i) j).symm⟩, fun h ↦ ?_⟩
  choose W hW using h
  exact ⟨Matrix.of W, by ext i j; simp [hW]⟩

/-- An integral conjugate {lean}`W` of a matrix {lean}`v` of unit determinant by a diagonal matrix
with nonzero entries, {lean}`diagonal a * W = v * diagonal a`, also has unit determinant. -/
theorem isUnit_det_of_diagonal_mul_eq_mul_diagonal {R : Type*} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] {a : n → R} (ha₀ : ∀ i, a i ≠ 0) {v W : Matrix n n R}
    (hv : IsUnit v.det) (h : diagonal a * W = v * diagonal a) : IsUnit W.det := by
  have hdet := congrArg det h
  rw [det_mul, det_mul, mul_comm v.det] at hdet
  have hne : (diagonal a).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ha₀ i
  rwa [mul_left_cancel₀ hne hdet]

/-- A common divisor of the entries of {lean}`r ᵥ* τ`, for {lean}`τ` of unit determinant, divides
every entry of {lean}`r`: {lean}`r ᵥ* τ ᵥ* adjugate τ = det τ • r`. -/
theorem dvd_of_forall_dvd_vecMul {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {τ : Matrix n n R} (hτ : IsUnit τ.det) {c : R} {r : n → R} (h : ∀ j, c ∣ (r ᵥ* τ) j)
    (k : n) : c ∣ r k := by
  have hr : (r ᵥ* τ) ᵥ* τ.adjugate = τ.det • r := by
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
  have hk : c ∣ τ.det * r k := by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← hr]
    exact Finset.dvd_sum fun j _ ↦ (h j).mul_right _
  exact (hτ.dvd_mul_left).1 hk

/-- *A row of {lean}`σ * diagonal a * τ * diagonal b` divisible by {lean}`a i * b i`.* If {lean}`τ`
has unit determinant, every $`b(j)` is nonzero and divides {lean}`b i`, and {lean}`a i * b i`
divides every entry in row {lean}`i` of {lean}`σ * diagonal a * τ * diagonal b`, then
{lean}`a i ∣ σ i k * a k` for every {lean}`k`. Row {lean}`i` of the product is
{lean}`(fun k ↦ σ i k * a k) ᵥ* τ` scaled entrywise by {lean}`b`, so this is
{name}`Matrix.dvd_of_forall_dvd_vecMul` after cancelling $`b(j)`. -/
theorem dvd_apply_mul_of_dvd_row {R : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [DecidableEq n] {a b : n → R} {σ τ : Matrix n n R} (hτ : IsUnit τ.det) (hb₀ : ∀ j, b j ≠ 0)
    {i : n} (hbi : ∀ j, b j ∣ b i) (h : ∀ j, a i * b i ∣ (σ * diagonal a * τ * diagonal b) i j)
    (k : n) : a i ∣ σ i k * a k := by
  refine dvd_of_forall_dvd_vecMul hτ (r := fun k ↦ σ i k * a k) (fun j ↦ ?_) k
  obtain ⟨e, he⟩ := hbi j
  have hj := h j
  have hrow : (σ * diagonal a * τ * diagonal b) i j =
      ((fun k ↦ σ i k * a k) ᵥ* τ) j * b j := by
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [mul_diagonal, vecMul, dotProduct]
  rw [hrow, he, ← mul_assoc, mul_right_comm] at hj
  exact (dvd_mul_right _ e).trans ((mul_dvd_mul_iff_right (hb₀ j)).1 hj)

/-! ### Divisibility of minors

The square analogue of the entrywise statements above: a common divisor of the $`k \times k` minors
of $`A` divides every $`k \times k` minor of $`P \cdot A \cdot Q`. Entries are the $`1 \times 1`
minors. -/

section Minor

variable {ι R : Type*} [CommRing R]

/-- *A common divisor of the minors survives left multiplication.* If {lean}`c` divides every
{lean}`ι`-minor of {lean}`B`, then it divides every {lean}`ι`-minor of $`A \cdot B`, since each such
minor is an {lean}`R`-combination of minors of {lean}`B`. -/
theorem dvd_det_submatrix_mul_left [Fintype ι] [DecidableEq ι] [Fintype m]
    {B : Matrix m n R} {c : R} (hc : ∀ (f : ι → m) (g : ι → n), c ∣ (B.submatrix f g).det)
    (A : Matrix l m R) (f : ι → l) (g : ι → n) : c ∣ ((A * B).submatrix f g).det := by
  rw [submatrix_mul A B f id g Function.bijective_id, det_mul_eq_sum_prod_mul_det_submatrix]
  exact Finset.dvd_sum fun r _ ↦ (hc r g).mul_left _

/-- *A common divisor of the minors survives two-sided multiplication.* If {lean}`c` divides every
{lean}`ι`-minor of {lean}`A`, then it divides every {lean}`ι`-minor of $`P \cdot A \cdot Q`, since
each such minor is an {lean}`R`-combination of minors of {lean}`A`. -/
theorem dvd_det_submatrix_mul_mul [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]
    {A : Matrix m n R} {c : R} (hc : ∀ (f : ι → m) (g : ι → n), c ∣ (A.submatrix f g).det)
    (P : Matrix l m R) (Q : Matrix n o R) (f : ι → l) (g : ι → o) :
    c ∣ ((P * A * Q).submatrix f g).det := by
  -- the right factor is handled by transposing it into a left factor
  have hAQ : ∀ (f' : ι → m) (g' : ι → o), c ∣ ((A * Q).submatrix f' g').det := by
    intro f' g'
    rw [← det_transpose, transpose_submatrix, transpose_mul]
    exact dvd_det_submatrix_mul_left
      (fun g'' f'' ↦ by rw [← transpose_submatrix, det_transpose]; exact hc f'' g'') _ g' f'
  rw [Matrix.mul_assoc]
  exact dvd_det_submatrix_mul_left hAQ P f g

end Minor

/-! ### Minors of diagonal matrices with chained entries -/

section ChainMinor

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *Minors of a matrix scaled on both sides by divisibility chains.* If {lean}`c₁` and {lean}`c₂`
are divisibility chains, every $`k \times k` minor of {lean}`diagonal c₁ * Q * diagonal c₂` is
divisible by the product of the first {lean}`k` entries of {lean}`c₁` times the product of the first
{lean}`k` entries of {lean}`c₂`. -/
theorem prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal
    {c₁ c₂ : Fin n → R} (hc₁ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₁ i ∣ c₁ j)
    (hc₂ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₂ i ∣ c₂ j) (Q : Matrix (Fin n) (Fin n) R) {k : ℕ}
    (hk : k ≤ n) (f g : Fin k → Fin n) :
    (∏ j : Fin k, c₁ (Fin.castLE hk j)) * ∏ j : Fin k, c₂ (Fin.castLE hk j) ∣
      ((diagonal c₁ * Q * diagonal c₂).submatrix f g).det := by
  -- a repeated row or column makes the minor vanish
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _
  by_cases hg : Function.Injective g
  swap
  · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
    rw [det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
    exact dvd_zero _
  have hsub : (diagonal c₁ * Q * diagonal c₂).submatrix f g =
      diagonal (c₁ ∘ f) * Q.submatrix f g * diagonal (c₂ ∘ g) := by
    ext i j
    simp [diagonal_mul, mul_diagonal]
  rw [hsub, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (Fin.prod_castLE_dvd_prod_of_injective hc₁ hk hf)
    (Fin.prod_castLE_dvd_prod_of_injective hc₂ hk hg)) _

/-- *The leading invariant factors of a product of two diagonal matrices.* If
{lean}`P * diagonal c₁ * Q * diagonal c₂ * S = diagonal d` with {lean}`c₁`, {lean}`c₂` divisibility
chains, then for every $`k \le n` the product of the first {lean}`k` entries of {lean}`d` is
divisible by the product of the first {lean}`k` entries of {lean}`c₁` times that of {lean}`c₂`. For
{lean}`P`, {lean}`Q`, {lean}`S` invertible this says that the leading {lean}`k` invariant factors of
the product of two matrices are divisible by those of the factors. -/
theorem prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq
    {c₁ c₂ d : Fin n → R} (hc₁ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₁ i ∣ c₁ j)
    (hc₂ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₂ i ∣ c₂ j) (P Q S : Matrix (Fin n) (Fin n) R)
    (h : P * diagonal c₁ * Q * diagonal c₂ * S = diagonal d) {k : ℕ} (hk : k ≤ n) :
    (∏ j : Fin k, c₁ (Fin.castLE hk j)) * ∏ j : Fin k, c₂ (Fin.castLE hk j) ∣
      ∏ j : Fin k, d (Fin.castLE hk j) := by
  have hd : ∏ j : Fin k, d (Fin.castLE hk j) =
      ((diagonal d).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
    rw [submatrix_diagonal _ _ (Fin.castLE_injective hk), det_diagonal]
    simp only [Function.comp_apply]
  rw [hd, ← h]
  simpa only [Matrix.mul_assoc] using dvd_det_submatrix_mul_mul
    (prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal hc₁ hc₂ Q hk) P S
    (Fin.castLE hk) (Fin.castLE hk)

end ChainMinor

end Matrix
