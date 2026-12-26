/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Weight
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight vectors of dual Weyl modules

Let $`\mu` be a Young diagram and $`R` a commutative ring. The Schur matrix of a diagonal matrix
{name}`Matrix.diagonal` of $`x` acts diagonally on the standard coordinate space
{forward_lean (ns := TauCeti.DualWeylModule)}`BoundedSSYT N μ → R`, multiplying the $`T`-th
coordinate by $`\prod_a x(a)^{\operatorname{weight}(T)(a)}`, where $`\operatorname{weight}` is
{name}`TauCeti.BoundedSSYT.weight` ({name}`TauCeti.DualWeylModule.schurMatrix_diagonal`). A vector
{forward_lean (ns := TauCeti.DualWeylModule)}`(ζ : BoundedSSYT N μ → R)` is a _weight vector_ of
weight {forward_lean (ns := TauCeti.DualWeylModule)}`(w : Fin N → ℕ)` if
$`\operatorname{schurMatrix}(\mu, \operatorname{diagonal}(x)) \zeta = \left(\prod_a x(a)^{w(a)}\right) \zeta`
for every {forward_lean (ns := TauCeti.DualWeylModule)}`(x : Fin N → R)`.

## Main results

* {forward}`TauCeti.DualWeylModule.schurMatrix_diagonal_mulVec_eq_smul_iff` (combining
  {forward}`TauCeti.DualWeylModule.schurMatrix_diagonal_mulVec_eq_smul_of_support` and
  {forward}`TauCeti.DualWeylModule.weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul`): over an
  additively torsion-free commutative ring, a vector has diagonal weight $`w` if and only if every
  tableau in its support has weight $`w`.
* {forward}`TauCeti.DualWeylModule.schurMatrix_mulVec_eq_smul_iff_gramPoly`: over an additively
  torsion-free commutative ring, $`\zeta` is an eigenvector of $`\operatorname{schurMatrix}(\mu, z)`
  with eigenvalue $`c` if and only if $`\operatorname{gramPoly}(R, N, \mu, h_{\mu}, \zeta)` is an
  eigenvector of $`\operatorname{mvPolynomialMulLeft}(z^T)` with eigenvalue $`c`.
* {forward}`TauCeti.DualWeylModule.weight_add_eq_of_mulMatrix_mulVec_ne_zero`: if $`\nu` has row
  lengths $`\operatorname{rowLen}(\mu) + \operatorname{rowLen}(\mu')` and $`\zeta` has weight $`w`,
  then every pair $`(T, T')` in the support of $`\operatorname{mulMatrix}(R, N, h) \zeta` satisfies
  $`\operatorname{weight}(T)(a) + \operatorname{weight}(T')(a) = w(a)` for every $`a`.
* {forward}`TauCeti.DualWeylModule.le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero`: since each
  letter occurs at most $`\operatorname{rowLen}(\mu', 0)` times in any semistandard tableau of shape
  $`\mu'`, every pair $`(T, T')` in the support of $`\operatorname{mulMatrix}(R, N, h) \zeta`
  satisfies $`w(a) \le \operatorname{weight}(T)(a) + \operatorname{rowLen}(\mu', 0)` for every $`a`.
* {forward}`TauCeti.DualWeylModule.exists_eq_smul_evalVector_permMatrix`: over an additively
  torsion-free commutative ring, a vector supported on tableaux in which every letter $`a` occurs at
  least $`\operatorname{rowLen}(\mu, \sigma(a))` times is a multiple of the evaluation vector
  $`\operatorname{evalVector}(\mu, h_N, \operatorname{permMatrix}(\sigma, R))`.
* {forward}`TauCeti.DualWeylModule.exists_mulMatrix_mulVec_eq_evalVector_permMatrix`: under a weight
  inequality, the multiplication matrix sends a weight vector to a pure tensor whose first factor
  is such an evaluation vector.

## Provenance

Adapted and generalized from the source's lemma on diagonal Schur matrices acting by scalars, the
source's lemma on tableau weights in the support of the comultiplication matrix, and the weight
lower bound in the source's existence lemma for the comultiplication matrix in
src/Lib/GLn/Branching/NormBound.lean of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic PBC), revision 72fead1, where these results were stated over $`\mathbb{Z}`
for products of general linear groups; here they are stated for $`\operatorname{GL}_N` in the
standard bideterminant basis over any additively torsion-free commutative ring. The last two results
are ported from the source's lemma that a vector of bounded diagram weight is a multiple of a Weyl
evaluation and the source's existence lemma for the comultiplication matrix in
src/Lib/GLn/Branching/NormBound.lean of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0) at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], which descends from grh-lean.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace TauCeti

open Matrix Finset

open scoped Kronecker

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ μ' ν : YoungDiagram}

/-- If every tableau $`T` in the support of {lean}`ζ` has weight {lean}`w`, then {lean}`ζ` is a
weight vector of weight {lean}`w` for the diagonal Schur action. -/
theorem schurMatrix_diagonal_mulVec_eq_smul_of_support {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ T : BoundedSSYT N μ, ζ T ≠ 0 → ∀ a : Fin N, BoundedSSYT.weight T a = w a)
    (x : Fin N → R) :
    schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ := by
  classical
  ext T
  rw [schurMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hT : ζ T = 0
  · simp [hT]
  · exact congrArg (· * ζ T) (Finset.prod_congr rfl fun a _ ↦ by rw [hζ T hT a])

/-- Over an additively torsion-free commutative ring, if {lean}`ζ` is a weight vector of weight
{lean}`w` for the diagonal Schur action, then every tableau {lean}`T` in the support of {lean}`ζ`
has weight {lean}`w`. -/
theorem weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul [IsAddTorsionFree R]
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} (hT : ζ T ≠ 0) (a : Fin N) :
    BoundedSSYT.weight T a = w a := by
  classical
  refine Finset.eq_of_prod_pow_mul_eq hT (fun x ↦ ?_) a
  simpa only [schurMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using
    congrFun (hζ x) T

/-- Over an additively torsion-free commutative ring, a vector {lean}`ζ : BoundedSSYT N μ → R` is a
weight vector of weight {lean}`w` for the diagonal Schur action if and only if every tableau in its
support has weight {lean}`w`. -/
theorem schurMatrix_diagonal_mulVec_eq_smul_iff [IsAddTorsionFree R]
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ} :
    (∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ) ↔
      ∀ T : BoundedSSYT N μ, ζ T ≠ 0 → ∀ a : Fin N, BoundedSSYT.weight T a = w a :=
  ⟨fun hζ _ hT a ↦ weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul hζ hT a,
    schurMatrix_diagonal_mulVec_eq_smul_of_support⟩

/-- Over an additively torsion-free commutative ring, {lean}`ζ` is an eigenvector of
{lean}`schurMatrix μ z` with eigenvalue {lean}`c` if and only if {lean}`gramPoly R N μ hμ ζ` is an
eigenvector of $`\operatorname{mvPolynomialMulLeft}(z^T)` with eigenvalue {lean}`c`. -/
theorem schurMatrix_mulVec_eq_smul_iff_gramPoly [IsAddTorsionFree R] (hμ : μ.colLen 0 ≤ n)
    (z : Matrix (Fin N) (Fin N) R) (ζ : BoundedSSYT N μ → R) (c : R) :
    schurMatrix μ z *ᵥ ζ = c • ζ ↔
      mvPolynomialMulLeft zᵀ (gramPoly R N μ hμ ζ) = c • gramPoly R N μ hμ ζ :=
  ⟨fun h ↦ by rw [← gramPoly_schurMatrix_mulVec hμ z ζ, h, map_smul],
    fun h ↦ gramPoly_injective hμ (by rw [gramPoly_schurMatrix_mulVec hμ z ζ, h, map_smul])⟩

/-- Over an additively torsion-free commutative ring, if {lean}`ζ` is a weight vector of weight
{lean}`w` for $`\nu = \mu + \mu'` and $`(\operatorname{mulMatrix}(R, N, h) \zeta)(T, T') \ne 0`,
then the weights of {lean}`T` and {lean}`T'` sum to {lean}`w`. -/
theorem weight_add_eq_of_mulMatrix_mulVec_ne_zero [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} {T' : BoundedSSYT N μ'}
    (hT : (mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0) (a : Fin N) :
    BoundedSSYT.weight T a + BoundedSSYT.weight T' a = w a := by
  classical
  refine Finset.eq_of_prod_pow_mul_eq
    (u := fun b ↦ BoundedSSYT.weight T b + BoundedSSYT.weight T' b) hT (fun x ↦ ?_) a
  have hcomm : ((schurMatrix μ (diagonal x) ⊗ₖ schurMatrix μ' (diagonal x)) *ᵥ
      (mulMatrix R N h *ᵥ ζ)) (T, T') =
      (mulMatrix R N h *ᵥ (schurMatrix ν (diagonal x) *ᵥ ζ)) (T, T') := by
    rw [mulVec_mulVec, mulVec_mulVec,
      schurMatrix_kronecker_schurMatrix_mul_mulMatrix h (diagonal x)]
  rw [hζ x] at hcomm
  simpa only [schurMatrix_diagonal, diagonal_kronecker_diagonal, mulVec_diagonal, mulVec_smul,
    Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib, ← pow_add] using hcomm

/-- Over an additively torsion-free commutative ring, if {lean}`ζ` is a weight vector of weight
{lean}`w` for $`\nu = \mu + \mu'` and $`(\operatorname{mulMatrix}(R, N, h) \zeta)(T, T') \ne 0`,
then {lean}`w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0` for every letter {lean}`a`. -/
theorem le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} {T' : BoundedSSYT N μ'}
    (hT : (mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0) (a : Fin N) :
    w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0 := by
  rw [← weight_add_eq_of_mulMatrix_mulVec_ne_zero h hζ hT a]
  exact Nat.add_le_add_left (BoundedSSYT.weight_le_rowLen_zero T' a) _

/-- Moving a weight vector of weight {lean}`w` by the Schur matrix of the permutation matrix of
{lean}`σ` gives a weight vector of weight $`w \circ \sigma`. -/
theorem schurMatrix_diagonal_mulVec_schurMatrix_permMatrix_mulVec
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a, x a ^ w a) • ζ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → R) :
    schurMatrix μ (diagonal x) *ᵥ (schurMatrix μ (σ.permMatrix R) *ᵥ ζ) =
      (∏ a, x a ^ w (σ a)) • (schurMatrix μ (σ.permMatrix R) *ᵥ ζ) := by
  rw [mulVec_mulVec, ← schurMatrix_mul, diagonal_mul_permMatrix, schurMatrix_mul,
    ← mulVec_mulVec, hζ, mulVec_smul]
  congr 1
  exact Fintype.prod_equiv σ.symm _ _ fun a ↦ by simp

/-- The Schur matrix of the permutation matrix of $`\sigma^{-1}` undoes that of {lean}`σ`. -/
theorem schurMatrix_permMatrix_inv_mulVec_schurMatrix_permMatrix_mulVec (σ : Equiv.Perm (Fin N))
    (v : BoundedSSYT N μ → R) :
    schurMatrix μ ((σ⁻¹).permMatrix R) *ᵥ (schurMatrix μ (σ.permMatrix R) *ᵥ v) = v := by
  classical
  rw [mulVec_mulVec, ← schurMatrix_mul, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one, schurMatrix_one, one_mulVec]

/-- Over an additively torsion-free commutative ring, a vector supported on tableaux in which every
letter $`a` occurs at least $`\operatorname{rowLen}(\mu, \sigma(a))` times is a multiple of the
evaluation vector of the permutation matrix of {lean}`σ`. -/
theorem exists_eq_smul_evalVector_permMatrix [IsAddTorsionFree R] (hN : μ.colLen 0 ≤ N)
    (σ : Equiv.Perm (Fin N)) {v : BoundedSSYT N μ → R}
    (hv : ∀ T, v T ≠ 0 → ∀ a, μ.rowLen (σ a) ≤ BoundedSSYT.weight T a) :
    ∃ c : R, v = c • evalVector μ hN (σ.permMatrix R) := by
  classical
  -- The weights add up to `μ.card` on both sides, so the inequalities are equalities.
  have hexact (T : BoundedSSYT N μ) (hT : v T ≠ 0) (a : Fin N) :
      BoundedSSYT.weight T a = μ.rowLen (σ a) := by
    have hsum : ∑ a, μ.rowLen (σ a) = ∑ a, BoundedSSYT.weight T a := by
      rw [BoundedSSYT.sum_weight, Equiv.sum_comp σ (fun a ↦ μ.rowLen a),
        YoungDiagram.card_eq_sum_range_rowLen μ hN, Fin.sum_univ_eq_sum_range]
    exact ((Finset.sum_eq_sum_iff_of_le fun a _ ↦ hv T hT a).mp hsum a (mem_univ a)).symm
  -- Moving `v` by the inverse permutation gives a vector of the highest weight.
  set v' := schurMatrix μ ((σ⁻¹).permMatrix R) *ᵥ v with hv'
  have hw : ∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ v' = (∏ a, x a ^ μ.rowLen a) • v' :=
    fun x ↦ by
      have h0 := schurMatrix_diagonal_mulVec_schurMatrix_permMatrix_mulVec
        (schurMatrix_diagonal_mulVec_eq_smul_of_support (w := fun a ↦ μ.rowLen (σ a)) hexact)
        σ⁻¹ x
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hv'] using h0
  have hsingle : v' = v' (BoundedSSYT.highestWeight μ hN) •
      Pi.single (BoundedSSYT.highestWeight μ hN) 1 := by
    ext T
    by_cases hT : T = BoundedSSYT.highestWeight μ hN
    · subst hT
      simp
    · have : v' T = 0 := by
        by_contra hne
        exact hT (BoundedSSYT.eq_highestWeight_of_weight_eq hN fun a ↦
          weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul hw hne a)
      simp [this, hT]
  refine ⟨v' (BoundedSSYT.highestWeight μ hN), ?_⟩
  rw [← schurMatrix_mulVec_single_highestWeight, ← mulVec_smul, ← hsingle, hv']
  -- The Schur matrix of `σ` undoes that of `σ⁻¹`.
  simpa only [inv_inv] using
    (schurMatrix_permMatrix_inv_mulVec_schurMatrix_permMatrix_mulVec σ⁻¹ v).symm

/-- If a weight vector {lean}`ζ` for {lean}`ν` has weight {lean}`w` with
$`\operatorname{rowLen}(\mu, \sigma(a)) + \operatorname{rowLen}(\mu', 0) \le w(a)` whenever
$`\operatorname{rowLen}(\mu, \sigma(a)) \ne 0`, the multiplication matrix sends {lean}`ζ` to a pure
tensor whose {lean}`μ`-factor is the evaluation vector {lean}`evalVector μ hN (σ.permMatrix R)`. -/
theorem exists_mulMatrix_mulVec_eq_evalVector_permMatrix [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) (hN : μ.colLen 0 ≤ N)
    (σ : Equiv.Perm (Fin N)) {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a, x a ^ w a) • ζ)
    (hw : ∀ a, μ.rowLen (σ a) ≠ 0 → μ.rowLen (σ a) + μ'.rowLen 0 ≤ w a) :
    ∃ b : BoundedSSYT N μ' → R,
      mulMatrix R N h *ᵥ ζ = fun p ↦ evalVector μ hN (σ.permMatrix R) p.1 * b p.2 := by
  have hcol (T' : BoundedSSYT N μ') := exists_eq_smul_evalVector_permMatrix hN σ
    (v := fun T ↦ (mulMatrix R N h *ᵥ ζ) (T, T')) fun T hT a ↦ by
      by_cases ha : μ.rowLen (σ a) = 0
      · simp [ha]
      · have := le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero h hζ hT a
        have := hw a ha
        omega
  choose b hb using hcol
  exact ⟨b, funext fun p ↦ by simpa [mul_comm] using congrFun (hb p.2) p.1⟩

end DualWeylModule

end TauCeti
