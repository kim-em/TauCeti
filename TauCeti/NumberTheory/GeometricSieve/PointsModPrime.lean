/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.MvPolynomial.Polynomial
import TauCeti.Data.ZMod.IntCast
import TauCeti.RingTheory.Jacobson.DimensionLEOne
import TauCeti.RingTheory.KrullDimension.GenericFiber
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.NoetherNormalization
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of an affine scheme over $`\mathbb{Z}` modulo large primes

Let $`Y = \operatorname{Spec} (\mathbb{Z}[x_1, \ldots, x_n] / I)` be a closed subscheme of
$`\mathbb{A}^n_{\mathbb{Z}}` of codimension at least $`k`, that is,
$`\dim (\mathbb{Z}[x_1, \ldots, x_n] / I) \le n + 1 - k`, where $`k \le n`. Then there are constants
$`C` and $`M_0` such that $`\#Y(\mathbb{F}_p) \le C \cdot p^{n - k}` for every prime $`p > M_0`.
This is the uniform bound on residue sets that the small-prime half of the geometric sieve takes as
its input.

Only large primes are covered: the vertical fibre $`Y = V(p_0)` has codimension one and
$`\#Y(\mathbb{F}_{p_0}) = p_0^n`. The codimension is that of $`Y` in $`\mathbb{A}^n_{\mathbb{Z}}`,
of dimension $`n + 1`, and bounds the dimension $`d` of the generic fibre $`Y_{\mathbb{Q}}` by
$`n - k` ({name}`TauCeti.ringKrullDim_quotient_map_map_intCastRingHom_le`).

The proof needs no spreading out of the generic fibre. A linear Noether normalization
$`\mathbb{Q}[y_1, \ldots, y_e] \to \mathbb{Q}[x_1, \ldots, x_n] / I \mathbb{Q}[x_1, \ldots, x_n]`,
with $`e \le d` and the $`y_i` linear forms in the $`x_j` rescaled to have integer coefficients,
makes every $`x_j` integral over $`\mathbb{Q}[y]`. Clearing denominators in its equation gives
$`Q_j \in \mathbb{Z}[y_1, \ldots, y_e][T]` whose leading coefficient is a nonzero integer $`c_j`,
such that a nonzero integer multiple of $`G_j = Q_j(L; x_j) \in \mathbb{Z}[x_1, \ldots, x_n]` lies
in $`I`, where $`L` is the tuple of forms $`y_i`. For $`p` dividing none of these integers, a point
of $`Y(\mathbb{F}_p)` is determined, up to at most $`\prod_j \deg Q_j` choices, by the values of the
forms $`y_i` at it, so $`\#Y(\mathbb{F}_p) \le (\prod_j \deg Q_j) \cdot p^e`.

## Main results

* {forward}`TauCeti.GeometricSieve.exists_leadingCoeff_eq_C_mul_eval₂_mem`: the integral equations
  $`Q_j` and forms $`L` above, which the large-prime half of the geometric sieve also uses.
* {forward}`TauCeti.GeometricSieve.exists_ncard_zmod_points_le_of_ringKrullDim_map_le`: the bound
  when the generic fibre has dimension at most $`d`.
* {forward}`TauCeti.GeometricSieve.exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le`:
  the bound $`\#Y(\mathbb{F}_p) \cdot p^k = O(p^n)` when the generic fibre has dimension $`D` with
  $`D + k \le n`, including the empty generic fibre.
* {forward}`TauCeti.GeometricSieve.exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_span_add_le`:
  the same bound for the common zeros of a set of polynomials, in terms of the ideal they span over
  $`\mathbb{Q}`.
* {forward}`TauCeti.GeometricSieve.exists_ncard_zmod_points_le`: the bound when $`Y` has dimension
  at most $`d + 1`, that is, codimension at least $`n - d` in $`\mathbb{A}^n_{\mathbb{Z}}`.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, proof of Theorem 3.3.
-/

public section

open MvPolynomial

namespace TauCeti.GeometricSieve

variable {ι : Type*}

/-- Points of $`\mathbb{F}_p^{\iota}` killed by polynomials $`G_j = Q_j(L; x_j)`, each a polynomial
in $`x_j` over $`\mathbb{Z}[y_1, \ldots, y_e]` evaluated at $`y = L` with leading coefficient a
nonzero integer modulo {lean}`p`, number at most $`(\prod_j \deg Q_j) \cdot p^e`: the values of
{lean}`L` leave at most $`\deg Q_j` choices of each coordinate $`x_j`. -/
private theorem ncard_setOf_forall_aeval_eval₂_eq_zero_le [Fintype ι] {e : ℕ}
    (L : Fin e → MvPolynomial ι ℤ) (Q : ι → Polynomial (MvPolynomial (Fin e) ℤ)) (c : ι → ℤ)
    (hQ : ∀ j, (Q j).leadingCoeff = C (c j)) {p : ℕ} [Fact p.Prime]
    (hc : ∀ j, (c j : ZMod p) ≠ 0) :
    {a : ι → ZMod p | ∀ j, aeval a ((Q j).eval₂ (aeval L).toRingHom (X j)) = 0}.ncard ≤
      (∏ j, (Q j).natDegree) * p ^ e := by
  classical
  -- The polynomial in `xⱼ` left over once the values `b` of `L` are fixed.
  let R (b : Fin e → ZMod p) (j : ι) : Polynomial (ZMod p) :=
    (Q j).map (aeval (R := ℤ) b).toRingHom
  have hR (b) (j) : R b j ≠ 0 := Polynomial.map_aeval_ne_zero (hQ j) b (by simpa using hc j)
  have hsub : {a : ι → ZMod p | ∀ j, aeval a ((Q j).eval₂ (aeval L).toRingHom (X j)) = 0} ⊆
      ↑(Finset.univ.biUnion fun b ↦ Fintype.piFinset fun j ↦ (R b j).roots.toFinset) := by
    intro a ha
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe, Fintype.mem_piFinset, Multiset.mem_toFinset]
    refine ⟨fun i ↦ aeval a (L i), fun j ↦ (Polynomial.mem_roots (hR _ j)).mpr ?_⟩
    simpa only [R, Polynomial.IsRoot.def, aeval_polynomial_eval₂_X] using ha j
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ b : Fin e → ZMod p, (Fintype.piFinset fun j ↦ (R b j).roots.toFinset).card
      ≤ ∑ _b : Fin e → ZMod p, ∏ j, (Q j).natDegree := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [Fintype.card_piFinset]
        exact Finset.prod_le_prod fun j _ ↦ (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le))
    _ = (∏ j, (Q j).natDegree) * p ^ e := by
        simp [mul_comm]

/-- *Integral equations of a Noether normalization.* Let {lean}`I` be an ideal of
$`\mathbb{Z}[\iota]` whose generic fibre $`\mathbb{Q}[\iota] / I \mathbb{Q}[\iota]` has Krull
dimension at most {lean}`d`. There are integral linear forms $`L_i = \sum_k M_{ik} x_k`, $`i < e`,
with $`e \le d`, and for each coordinate $`x_j` a polynomial
$`Q_j \in \mathbb{Z}[y_1, \ldots, y_e][T]` whose leading coefficient is a nonzero integer $`c_j`,
such that a nonzero integer multiple of $`Q_j(L; x_j)` lies in {lean}`I`. -/
theorem exists_leadingCoeff_eq_C_mul_eval₂_mem [Fintype ι] (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d) :
    ∃ (e : ℕ) (M : Matrix (Fin e) ι ℤ) (Q : ι → Polynomial (MvPolynomial (Fin e) ℤ))
      (c n : ι → ℤ), e ≤ d ∧ (∀ j, c j ≠ 0) ∧ (∀ j, (Q j).leadingCoeff = C (c j)) ∧
      (∀ j, n j ≠ 0) ∧ ∀ j,
        C (n j) * (Q j).eval₂ (aeval fun i ↦ ∑ k, C (M i k) * X k).toRingHom (X j) ∈ I := by
  classical
  set J := I.map (map (Int.castRingHom ℚ))
  by_cases hJ : J = ⊤
  · -- The empty generic fibre: a nonzero integer lies in `I`, and `Qⱼ = 1` will do.
    obtain ⟨m, hm, hmI⟩ := exists_C_mul_mem_of_map_mem (K := ℚ) I (g := 1)
      (by rw [map_one, algebraMap_int_eq]; exact (Ideal.eq_top_iff_one J).mp hJ)
    refine ⟨0, 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ m, Nat.zero_le _, fun _ ↦ one_ne_zero,
      fun _ ↦ by simp, fun _ ↦ nonZeroDivisors.ne_zero hm, fun _ ↦ by simpa using hmI⟩
  have : Nontrivial (MvPolynomial ι ℚ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let x : ι → MvPolynomial ι ℚ ⧸ J := fun j ↦ Ideal.Quotient.mk J (X j)
  have hx : (aeval (R := ℚ) x).Finite := by
    have heq : aeval (R := ℚ) x = Ideal.Quotient.mkₐ ℚ J :=
      MvPolynomial.algHom_ext fun _ ↦ by simp [x]
    rw [heq]
    exact AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℚ J)
  obtain ⟨e, -, Cq, -, hCq, hdim⟩ := exists_linear_normalization_of_finite x hx
  have hed : e ≤ d := by exact_mod_cast hdim ▸ hd
  obtain ⟨M, hM⟩ := exists_finite_aeval_sum_algebraMap_smul (R := ℤ) x Cq hCq
  -- The integral linear forms `L` of the normalization, read through `ℤ[ι] → ℚ[ι] ⧸ J`.
  let L : Fin e → MvPolynomial ι ℤ := fun i ↦ ∑ k, C (M i k) * X k
  have hL : ((Ideal.Quotient.mk J).comp (map (Int.castRingHom ℚ))).comp (aeval L).toRingHom =
      (aeval fun i ↦ ∑ k, algebraMap ℤ ℚ (M i k) • x k).toRingHom.comp
        (map (Int.castRingHom ℚ)) :=
    MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ by
      simp [L, x, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  choose Q c hc hQ hQz using fun j ↦
    (RingHom.Finite.to_isIntegral hM (x j)).exists_leadingCoeff_eq_C_eval₂_eq_zero (R := ℤ)
  -- Each `Qⱼ(L; xⱼ)` lies in `J`, so a nonzero integer multiple of it lies in `I`.
  have hG (j : ι) : map (Int.castRingHom ℚ) ((Q j).eval₂ (aeval L).toRingHom (X j)) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, Polynomial.hom_eval₂, hL]
    simpa [x] using hQz j
  choose n hn hnG using fun j ↦ exists_C_mul_mem_of_map_mem I (hG j)
  exact ⟨e, M, Q, c, n, hed, fun j ↦ nonZeroDivisors.ne_zero (hc j), hQ,
    fun j ↦ nonZeroDivisors.ne_zero (hn j), hnG⟩

/-- *Points modulo large primes of a scheme with small generic fibre.* Let {lean}`I` be an ideal of
$`\mathbb{Z}[\iota]` such that the generic fibre $`\mathbb{Q}[\iota] / I \mathbb{Q}[\iota]` of
$`Y = \operatorname{Spec} (\mathbb{Z}[\iota] / I)` has Krull dimension at most {lean}`d`. Then there
are constants $`K` and $`M_0` such that $`\#Y(\mathbb{F}_p) \le K \cdot p^d` for every prime
$`p > M_0`. -/
theorem exists_ncard_zmod_points_le_of_ringKrullDim_map_le [Finite ι]
    (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0}.ncard ≤ K * p ^ d := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨e, M, Q, c, n, hed, hc, hQ, hn, hnG⟩ := exists_leadingCoeff_eq_C_mul_eval₂_mem I hd
  obtain ⟨M₀, hM₀⟩ := ZMod.exists_forall_intCast_ne_zero (c := Sum.elim c n)
    (by rintro (j | j) <;> simp [hc, hn])
  refine ⟨∏ j, (Q j).natDegree, M₀, fun p hp hpM ↦ ?_⟩
  have := Fact.mk hp
  -- A point of `Y(𝔽_p)` is killed by each `Qⱼ(L; xⱼ)`, since `p` does not divide `nⱼ`.
  refine (Set.ncard_le_ncard (fun a ha ↦ Set.mem_ofPred.mpr fun j ↦ ?_) (Set.toFinite _)).trans
    ((ncard_setOf_forall_aeval_eval₂_eq_zero_le (fun i ↦ ∑ k, C (M i k) * X k) Q c hQ
      fun j ↦ hM₀ p hpM (.inl j)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hed)))
  have h := ha _ (hnG j)
  rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast] at h
  exact (mul_eq_zero.mp h).resolve_left (hM₀ p hpM (.inr j))

/-- *Points modulo large primes, weighted by the codimension of the generic fibre.* Let {lean}`I` be
an ideal of $`\mathbb{Z}[\iota]` whose generic fibre $`\mathbb{Q}[\iota] / I \mathbb{Q}[\iota]` has
Krull dimension $`D` with $`D + k \le n`. Then there are constants $`K` and $`M_0` such that
$`\#Y(\mathbb{F}_p) \cdot p^k \le K \cdot p^n` for every prime $`p > M_0`, where
$`Y = \operatorname{Spec} (\mathbb{Z}[\iota] / I)`. For an empty generic fibre, $`D = \bot`,
{name}`TauCeti.GeometricSieve.exists_ncard_zmod_points_le_of_ringKrullDim_map_le` with $`d = 0` only
bounds $`\#Y(\mathbb{F}_p)` by a constant; this weighted bound additionally captures that
$`Y(\mathbb{F}_p)` is empty for all large $`p`, so it holds for every {lean}`k`, including $`k > n`.
-/
theorem exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le [Finite ι]
    (I : Ideal (MvPolynomial ι ℤ)) {k n : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) + k ≤ n) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0}.ncard * p ^ k ≤ K * p ^ n := by
  generalize hD : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) = D at hd
  induction D using WithBot.recBotCoe with
  | bot =>
    -- The generic fibre is empty, so `I` contains a nonzero integer `c`, which is a unit modulo
    -- every large prime.
    rw [ringKrullDim_eq_bot_iff_subsingleton, Ideal.Quotient.subsingleton_iff] at hD
    obtain ⟨c, hc, hcI⟩ := exists_C_mul_mem_of_map_mem I (g := 1) (by
      rw [map_one, algebraMap_int_eq, hD]
      exact Submodule.mem_top)
    obtain ⟨M₀, hM₀⟩ := ZMod.exists_forall_intCast_ne_zero (c := fun _ : Unit ↦ c)
      fun _ ↦ nonZeroDivisors.ne_zero hc
    refine ⟨0, M₀, fun p hp hpM ↦ ?_⟩
    have := Fact.mk hp
    have hempty : {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha ↦ hM₀ p hpM () (by simpa using ha _ hcI)
    simp [hempty]
  | coe D =>
    have hD' : D ≠ ⊤ := by
      -- `⊤ + k ≤ n` fails, as `n` is finite.
      rintro rfl
      norm_cast at hd
    lift D to ℕ using hD'
    obtain ⟨K, M₀, hK⟩ := exists_ncard_zmod_points_le_of_ringKrullDim_map_le I hD.le
    have hDk : D + k ≤ n := by exact_mod_cast hd
    refine ⟨K, M₀, fun p hp hpM ↦ ?_⟩
    calc _ ≤ K * p ^ D * p ^ k := Nat.mul_le_mul_right _ (hK p hp hpM)
      _ = K * p ^ (D + k) := by rw [pow_add, mul_assoc]
      _ ≤ K * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hDk)

/-- *Common zeros modulo large primes of a set of polynomials.* Let {lean}`s` be a set of
polynomials in $`\mathbb{Z}[\iota]` whose images span an ideal $`J` of $`\mathbb{Q}[\iota]` such
that $`\mathbb{Q}[\iota] / J` has Krull dimension $`D` with $`D + k \le n`. Then there are constants
$`K` and $`M_0` such that the common zeros of {lean}`s` in $`\mathbb{F}_p^{\iota}` satisfy
$`\#\{a\} \cdot p^k \le K \cdot p^n` for every prime $`p > M_0`. This is
{name}`TauCeti.GeometricSieve.exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le` for
the ideal spanned by {lean}`s`. -/
theorem exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_span_add_le [Finite ι]
    (s : Set (MvPolynomial ι ℤ)) {k n : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ Ideal.span (map (Int.castRingHom ℚ) '' s)) + k ≤ n) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : ι → ZMod p | ∀ f ∈ s, aeval a f = 0}.ncard * p ^ k ≤ K * p ^ n := by
  rw [← Ideal.map_span] at hd
  -- A point kills the ideal spanned by `s` if and only if it kills `s`.
  have hspan (p : ℕ) (a : ι → ZMod p) :
      (∀ f ∈ Ideal.span s, aeval a f = 0) ↔ ∀ f ∈ s, aeval a f = 0 :=
    ⟨fun h f hf ↦ h f (Ideal.subset_span hf), fun h f hf ↦ RingHom.mem_ker.mp <|
      Ideal.span_le (I := RingHom.ker (aeval (R := ℤ) a).toRingHom).mpr
        (fun g hg ↦ RingHom.mem_ker.mpr (h g hg)) hf⟩
  simpa only [hspan] using exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le _ hd

/-- *Uniform bound for points of a subscheme modulo $`p`.* Let
$`Y = \operatorname{Spec} (\mathbb{Z}[\iota] / I)` have Krull dimension at most $`d + 1`; for
{lean}`ι` of cardinality $`n` this says that $`Y` has codimension at least $`n - d` in
$`\mathbb{A}^n_{\mathbb{Z}}`. Then there are constants $`K` and $`M_0` such that
$`\#Y(\mathbb{F}_p) \le K \cdot p^d` for every prime $`p > M_0`. -/
theorem exists_ncard_zmod_points_le [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℤ ⧸ I) ≤ d + 1) :
    ∃ K M₀ : ℕ, ∀ p : ℕ, p.Prime → M₀ < p →
      {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0}.ncard ≤ K * p ^ d :=
  exists_ncard_zmod_points_le_of_ringKrullDim_map_le I
    (ringKrullDim_quotient_map_map_intCastRingHom_le I hd)

end TauCeti.GeometricSieve
