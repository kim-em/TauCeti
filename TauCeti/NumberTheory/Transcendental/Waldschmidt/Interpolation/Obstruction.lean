/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Residual
import TauCeti.LinearAlgebra.FreeModule.BoxPoints
import TauCeti.LinearAlgebra.Quotient.IntPointCard
import scripts.DocRoles

set_option doc.verso true

/-!
# The subgroup obstruction of Waldschmidt's rank argument

In the rank argument of Waldschmidt's lower bound for linear forms in logarithms (W00 §9.2.3), a
zero estimate on the algebraic group $`G = W \times \mathbb{G}_m` is applied, where
$`W = V \cdot y + K e_0` is spanned by the grid points of a residual subspace $`V` of dimension $`d`
({name}`TauCeti.IsWaldschmidtResidual`) and by the direction $`e_0` of the derivatives, so that
$`\dim W = d`. The points are $`\gamma(s) = (s \cdot y, \alpha_1^{s_1} \cdots \alpha_m^{s_m})` for
the indices $`s` in $`\Sigma_0 = (S - S) \cap V`, and the derivatives are taken along $`(e_0, 1)`.
If the interpolation matrix does not have full rank, Philippon's zero estimate (W00, Chapter 5)
produces a connected algebraic subgroup $`G^* \ne G` with

$`\binom{S_0 + \ell^*}{\ell^*} \cdot \#((\Sigma_0 + G^*) / G^*) \cdot H(G^*; T_0, 2T_1) \le H(G; T_0, 2T_1)`,

where $`\mathcal{l}^*` is $`0` if $`(e_0, 1)` is tangent to $`G^*` and $`1` otherwise, and $`H` is
the degree of the closure in $`\mathbb{P}^d \times \mathbb{P}^1` for the bidegree $`(T_0, 2T_1)` of
the auxiliary polynomials: $`H(G; T_0, 2T_1) = (d + 1) T_0^d (2T_1)`. The connected algebraic
subgroups of $`W \times \mathbb{G}_m` are the products $`U \times \mathbb{G}_m` and
$`U \times \{1\}` with $`U \le W` a subspace, of degrees $`(\dim U + 1) T_0^{\dim U} (2T_1)` and
$`T_0^{\dim U}`. This file shows that, under the hypotheses of the rank argument, no proper one
satisfies this inequality:

* for $`U \times \mathbb{G}_m` with $`e_0 \in U \ne W` (so $`\mathcal{l}^* = 0`) it follows from the
  count {name}`TauCeti.mul_pow_lt_mul_ncard_image_mkQ_waldschmidtPoint` on the residual subspace;
* for $`U \times \mathbb{G}_m` with $`e_0 \notin U` (so $`\mathcal{l}^* = 1`) it follows from that
  count applied to $`U + K e_0`, together with $`S_0 + 1 \ge 2 T_0`;
* for $`U \times \{1\}` (so $`\mathcal{l}^* = 1`) it follows from
  $`(S_0 + 1) \#S > (m + 1) T_0^m (2T_1)`, which the residual inequality transfers to
  $`(S_0 + 1) \#\Sigma_0 > (d + 1) T_0^d (2T_1)`. Two points of $`\Sigma_0` in the same coset of
  $`U \times \{1\}` differ by an exponent vector $`v` with $`\alpha^v = 1`; when the $`\alpha_j`
  have multiplicative rank at least $`m - 1` these lie on a line, and since $`\|s\|\infty < T_0 / 4`
  on $`S` a coset meets $`\Sigma_0` in at most $`T_0` points. For $`U = 0` the cosets are single
  points, because the grid point map is injective on $`\Sigma_0` when $`\beta_0 \ne 0` or
  $`(S - S)[2]` meets the line through the coefficient vector
  $`c = (\beta_1, \ldots, \beta_{m-1}, -1)` only in $`0` ({name}`TauCeti.injOn_waldschmidtPoint`).

The zero estimate itself is not proved here.

## Main results

* {forward}`TauCeti.mul_pow_lt_add_one_mul_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint`: for every
  subspace $`U`, $`(d + 1) T_0^d < (S_0 + 1) (\dim U + 1) T_0^{\dim U} \#\pi_U(\Sigma_0 \cdot y)`;
  for $`U \le W` with $`e_0 \notin U` this says that $`U \times \mathbb{G}_m` violates Philippon's
  inequality.
* {forward}`TauCeti.mul_pow_mul_lt_add_one_mul_ncard_image_mul_pow`: for every subspace $`U`,
  $`(d + 1) T_0^d (2T_1) < (S_0 + 1) \#((\Sigma_0 + U \times \{1\}) / (U \times \{1\})) T_0^{\dim U}`,
  that is, $`U \times \{1\}` violates Philippon's inequality.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  Chapter 5 (by D. Roy) and §9.2.3, Proposition 9.16.
* P. Philippon, _Lemmes de zéros dans les groupes algébriques commutatifs_, Bull. Soc. Math.
  France 114 (1986), 355–383.
-/

public section

open Module Set
open scoped Pointwise

namespace TauCeti

/-- For $`U_1 \le U_2`, the classes of the grid points modulo {lean}`U₂` are the images of their
classes modulo {lean}`U₁` under the induced map $`K^m / U_1 \to K^m / U_2`. -/
private theorem image_mkQ_waldschmidtPoint_eq_image_factor {n : ℕ} {R : Type*} [CommRing R]
    (b : Fin (n + 1) → R) (A : Set (Fin (n + 1) → ℤ)) {U₁ U₂ : Submodule R (Fin (n + 1) → R)}
    (h : U₁ ≤ U₂) :
    (fun s ↦ U₂.mkQ (waldschmidtPoint b s)) '' A =
      Submodule.factor h '' ((fun s ↦ U₁.mkQ (waldschmidtPoint b s)) '' A) := by
  rw [image_image]
  simp only [Submodule.factor_mk]

/-- Under the hypothesis on $`\beta_0` and $`(S - S)[2]` of the rank argument, the classes of the
grid points of $`S - S` modulo the zero subspace $`U = 0` are pairwise distinct. -/
private theorem injOn_mkQ_waldschmidtPoint {n : ℕ} {R : Type*} [CommRing R] [NoZeroDivisors R]
    [CharZero R] {b : Fin (n + 1) → R} {S : Set (Fin (n + 1) → ℤ)}
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : R)) ∈ R ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    {U : Submodule R (Fin (n + 1) → R)} (hU : U = ⊥) :
    InjOn (fun s ↦ U.mkQ (waldschmidtPoint b s)) (S - S) := by
  -- The differences of `S - S` form `(S - S) - (S - S) = (S - S) + (S - S) = 2 • (S - S)`.
  have h2 : (S - S) - (S - S) = 2 • (S - S) := by
    rw [sub_eq_add_neg (S - S), neg_sub, two_nsmul]
  intro s hs t ht hst
  exact injOn_waldschmidtPoint (h2 ▸ hb) hs ht
    (by simpa [hU, Submodule.Quotient.eq, sub_eq_zero] using hst)

variable {n : ℕ} {K : Type*} [Field K]

/-- The residual count in the form
$`(d + 1) T_0^d \le (d' + 1) T_0^{d'} \#\pi_{W'}(\Sigma_0 \cdot y)`, for every subspace {lean}`W'`
of $`W = V \cdot y + K e_0` containing $`e_0`, of dimension $`d'`; for $`W' = W` both sides are
$`(d + 1) T_0^d`. -/
private theorem mul_pow_le_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint (b : Fin (n + 1) → K)
    {S : Set (Fin (n + 1) → ℤ)} (hS : 0 < S.ncard) {T₀ : ℕ}
    {V : Submodule K (Fin (n + 1) → K)}
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ V)
    {W' : Submodule K (Fin (n + 1) → K)} (he₀ : Pi.single 0 1 ∈ W')
    (hW' : W' ≤ V.map (waldschmidtPointMap b) ⊔ K ∙ Pi.single 0 1) :
    (finrank K V + 1) * T₀ ^ finrank K V ≤
      (finrank K W' + 1) * T₀ ^ finrank K W' * ((fun s ↦ W'.mkQ (waldschmidtPoint b s)) ''
        ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard := by
  have hAfin := finite_sub_inter (finite_of_ncard_pos hS) V
  have hAne := nonempty_of_mem (zero_mem_sub_inter (nonempty_of_ncard_ne_zero hS.ne') V)
  have hdW' : finrank K W' ≤ finrank K V :=
    finrank_map_waldschmidtPointMap_sup b hV.mem ▸ Submodule.finrank_mono hW'
  rcases hW'.lt_or_eq with hlt | rfl
  · have h := mul_pow_lt_mul_ncard_image_mkQ_waldschmidtPoint b (finite_of_ncard_pos hS) hV he₀
      hlt one_ne_zero
    rw [one_nsmul] at h
    calc (finrank K V + 1) * T₀ ^ finrank K V
        = (finrank K V + 1) * T₀ ^ (finrank K V - finrank K W') * T₀ ^ finrank K W' := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hdW']
      _ ≤ (finrank K W' + 1) * ((fun s ↦ W'.mkQ (waldschmidtPoint b s)) ''
            ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard * T₀ ^ finrank K W' :=
          Nat.mul_le_mul_right _ h.le
      _ = _ := by ring
  · rw [finrank_map_waldschmidtPointMap_sup b hV.mem]
    exact Nat.le_mul_of_pos_right _ ((hAne.image _).ncard_pos (hAfin.image _))

/-- The case $`U \le W = V \cdot y + K e_0` of
{forward}`TauCeti.mul_pow_lt_add_one_mul_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint`. -/
private theorem mul_pow_lt_add_one_mul_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint_of_le
    [CharZero K] (b : Fin (n + 1) → K) {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ}
    (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hS₀ : 2 * T₀ ≤ S₀ + 1)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    {V : Submodule K (Fin (n + 1) → K)}
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ V)
    {U : Submodule K (Fin (n + 1) → K)}
    (hU : U ≤ V.map (waldschmidtPointMap b) ⊔ K ∙ Pi.single 0 1) :
    (finrank K V + 1) * T₀ ^ finrank K V <
      (S₀ + 1) * ((finrank K U + 1) * T₀ ^ finrank K U *
        ((fun s ↦ U.mkQ (waldschmidtPoint b s)) ''
          ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard) := by
  set A := (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}
  have hpos : 0 < S.ncard := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  have hAfin := finite_sub_inter (finite_of_ncard_pos hpos) V
  have hAne := nonempty_of_mem (zero_mem_sub_inter (nonempty_of_ncard_ne_zero hpos.ne') V)
  have hNU : 0 < ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard :=
    (hAne.image _).ncard_pos (hAfin.image _)
  by_cases he : Pi.single 0 1 ∈ U
  · -- `e₀ ∈ U`: the residual count on `U`, and `S₀ + 1 ≥ 2`.
    have h := mul_pow_le_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint b hpos hV he hU
    have hX : 0 < (finrank K U + 1) * T₀ ^ finrank K U *
        ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard :=
      Nat.mul_pos (Nat.mul_pos (finrank K U).succ_pos (pow_pos hT₀ _)) hNU
    exact h.trans_lt (lt_mul_of_one_lt_left hX (by omega))
  rcases (finrank K U).eq_zero_or_pos with h0 | h0
  · -- `U = 0`: the classes are single points, and `(S₀ + 1) #A > (d + 1) T₀^d (2T₁)`.
    have hinj : InjOn (fun s ↦ U.mkQ (waldschmidtPoint b s)) A :=
      (injOn_mkQ_waldschmidtPoint hb (Submodule.finrank_eq_zero.mp h0)).mono inter_subset_left
    rw [hinj.ncard_image, h0, pow_zero, mul_one, zero_add, one_mul]
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans_lt
      (mul_pow_mul_lt_mul_ncard_sub_inter (S := S) (x := 2 * T₁) (V := V)
        (by rw [Fintype.card_fin]; exact hV.mul_ncard_image_mkQ_le)
        (by rw [Fintype.card_fin]; exact hcard))
  · -- `e₀ ∉ U ≠ 0`: the residual count on `U + K e₀`, `dim U + 2 < 2 (dim U + 1)` and
    -- `S₀ + 1 ≥ 2 T₀`; modulo `U + K e₀` there are at most as many classes as modulo `U`.
    have h := mul_pow_le_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint b hpos hV
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (sup_le hU ((Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    rw [Submodule.finrank_sup_span_singleton he] at h
    have hle : ((fun s ↦ (U ⊔ K ∙ Pi.single 0 1).mkQ (waldschmidtPoint b s)) '' A).ncard ≤
        ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard := by
      rw [image_mkQ_waldschmidtPoint_eq_image_factor b A le_sup_left]
      exact ncard_image_le (hAfin.image _)
    refine h.trans_lt ?_
    calc (finrank K U + 1 + 1) * T₀ ^ (finrank K U + 1) *
          ((fun s ↦ (U ⊔ K ∙ Pi.single 0 1).mkQ (waldschmidtPoint b s)) '' A).ncard
        ≤ (finrank K U + 1 + 1) * T₀ ^ (finrank K U + 1) *
          ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard := Nat.mul_le_mul_left _ hle
      _ < (2 * (finrank K U + 1)) * T₀ ^ (finrank K U + 1) *
          ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hT₀ _)) hNU
      _ = 2 * T₀ * ((finrank K U + 1) * T₀ ^ finrank K U *
          ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hS₀

/-- *The subgroups $`U \times \mathbb{G}_m` are no obstruction.* Let {lean}`V` be a residual
subspace of dimension $`d` for $`c = (\beta_1, \ldots, \beta_{m-1}, -1)`
({name}`TauCeti.IsWaldschmidtResidual`), set $`\Sigma_0 = (S - S) \cap V`, and suppose that
$`T_0, T_1 \ge 1`, $`S_0 + 1 \ge 2 T_0`, $`(S_0 + 1) \#S > (m + 1) T_0^m (2T_1)`, and that
$`\beta_0 \ne 0` or $`(S - S)[2]` meets the line $`K c` only in $`0`. Then for every subspace
{lean}`U`, the grid points of $`\Sigma_0` modulo {lean}`U` satisfy

$`(d + 1) T_0^d < (S_0 + 1) (\dim U + 1) T_0^{\dim U} \#\pi_U(\Sigma_0 \cdot y)`.

For $`U \le W = V \cdot y + K e_0` with $`e_0 \notin U`, after multiplying by $`2T_1`, this says
that the subgroup $`U \times \mathbb{G}_m` of $`W \times \mathbb{G}_m`, to which the derivation
$`(e_0, 1)` is not tangent, violates Philippon's inequality. (When $`e_0 \in U \ne W` the stronger
bound without the factor $`S_0 + 1` follows from
{name}`TauCeti.mul_pow_lt_mul_ncard_image_mkQ_waldschmidtPoint`.) -/
theorem mul_pow_lt_add_one_mul_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint [CharZero K]
    (b : Fin (n + 1) → K) {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ}
    (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hS₀ : 2 * T₀ ≤ S₀ + 1)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    {V : Submodule K (Fin (n + 1) → K)}
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ V)
    (U : Submodule K (Fin (n + 1) → K)) :
    (finrank K V + 1) * T₀ ^ finrank K V <
      (S₀ + 1) * ((finrank K U + 1) * T₀ ^ finrank K U *
        ((fun s ↦ U.mkQ (waldschmidtPoint b s)) ''
          ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard) := by
  set W := V.map (waldschmidtPointMap b) ⊔ K ∙ Pi.single 0 1
  set A := (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}
  have hle := mul_pow_lt_add_one_mul_mul_pow_mul_ncard_image_mkQ_waldschmidtPoint_of_le b hT₀ hT₁
    hS₀ hcard hb hV (U := U ⊓ W) inf_le_right
  -- On the grid points, which lie in `W`, the classes modulo `U` and `U ⊓ W` agree.
  have hW (s : Fin (n + 1) → ℤ) (hs : s ∈ A) : waldschmidtPoint b s ∈ W := by
    rw [← waldschmidtPointMap_intCast]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hs.2)
  have hN : ((fun s ↦ U.mkQ (waldschmidtPoint b s)) '' A).ncard =
      ((fun s ↦ (U ⊓ W).mkQ (waldschmidtPoint b s)) '' A).ncard := by
    rw [image_mkQ_waldschmidtPoint_eq_image_factor b A (inf_le_left : U ⊓ W ≤ U),
      InjOn.ncard_image]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    beta_reduce at hst ⊢
    rw [Submodule.factor_mk, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at hst
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact Submodule.mem_inf.2 ⟨hst, W.sub_mem (hW s hs) (hW t ht)⟩
  rw [hN]
  refine hle.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  have hdim : finrank K ↥(U ⊓ W) ≤ finrank K U := Submodule.finrank_mono inf_le_left
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hT₀ hdim)

/-- *The subgroups $`U \times \{1\}` are no obstruction.* Let {lean}`V` satisfy the residual
inequality $`(d + 1) \#\pi_V(S) \le (m + 1) T_0^{m-d}`, where $`d = \dim V`, and set
$`\Sigma_0 = (S - S) \cap V`. Suppose that $`\alpha_1, \ldots, \alpha_m` generate a subgroup of
$`K^x` of rank at least $`m - 1`, that $`\|s\|\infty < T_0 / 4` on {lean}`S`, that
$`(S_0 + 1) \#S > (m + 1) T_0^m (2T_1)`, and that $`\beta_0 \ne 0` or $`(S - S)[2]` meets the line
through $`c = (\beta_1, \ldots, \beta_{m-1}, -1)` only in $`0`. Then for every subspace {lean}`U`,
the classes of the points $`(s \cdot y, \alpha^s)`, $`s \in \Sigma_0`, modulo $`U \times \{1\}`
satisfy

$`(d + 1) T_0^d (2T_1) < (S_0 + 1) \cdot \#\{(\pi_U(s \cdot y), \alpha^s) : s \in \Sigma_0\} \cdot T_0^{\dim U}`.

For $`U \le W = V \cdot y + K e_0` this says that the subgroup $`U \times \{1\}` of
$`W \times \mathbb{G}_m`, to which the derivation $`(e_0, 1)` is not tangent, violates Philippon's
inequality. -/
theorem mul_pow_mul_lt_add_one_mul_ncard_image_mul_pow [CharZero K] (b : Fin (n + 1) → K)
    (α : Fin (n + 1) → Kˣ)
    (hα : n + 1 ≤ finrank ℤ (Submodule.span ℤ (range fun j ↦ Additive.ofMul (α j))) + 1)
    {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ} (hS : ∀ s ∈ S, ∀ i, 4 * |s i| < T₀)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    {V : Submodule K (Fin (n + 1) → K)}
    (hV : (finrank K V + 1) * ((fun s ↦ V.mkQ fun i ↦ (s i : K)) '' S).ncard ≤
      (n + 2) * T₀ ^ (n + 1 - finrank K V))
    (U : Submodule K (Fin (n + 1) → K)) :
    (finrank K V + 1) * T₀ ^ finrank K V * (2 * T₁) <
      (S₀ + 1) * ((fun s ↦ (U.mkQ (waldschmidtPoint b s), ∏ j, α j ^ s j)) ''
        ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard * T₀ ^ finrank K U := by
  set A := (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}
  set g := fun s ↦ (U.mkQ (waldschmidtPoint b s), ∏ j, α j ^ s j)
  have hpos : 0 < S.ncard := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard
  have hA := mul_pow_mul_lt_mul_ncard_sub_inter (S := S) (T₀ := T₀) (V := V)
    (by rw [Fintype.card_fin]; exact hV) (by rw [Fintype.card_fin]; exact hcard)
  obtain ⟨s₀, hs₀⟩ := (ncard_pos (finite_of_ncard_pos hpos)).mp hpos
  have hT₀ : 0 < T₀ := by
    have := hS s₀ hs₀ 0
    have := abs_nonneg (s₀ 0)
    omega
  rcases (finrank K U).eq_zero_or_pos with hU | hU
  · -- For `U = 0` the classes are single points, as the grid point map is injective on `A`.
    have hinj : InjOn g A := fun s hs t ht hst ↦
      injOn_mkQ_waldschmidtPoint hb (Submodule.finrank_eq_zero.mp hU) hs.1 ht.1
        (congrArg Prod.fst hst)
    rwa [hinj.ncard_image, hU, pow_zero, mul_one]
  · -- Otherwise each class meets `A` in at most `T₀` points.
    have hR : ∀ s ∈ A, ∀ t ∈ A, ∀ i, |s i - t i| ≤ ((T₀ - 1 : ℕ) : ℤ) := by
      have hbox (s : Fin (n + 1) → ℤ) (hs : s ∈ S) (i : Fin (n + 1)) :
          -(T₀ : ℤ) < 4 * s i ∧ 4 * s i < T₀ := by
        have := hS s hs i
        rcases abs_cases (s i) with h | h <;> omega
      rintro _ ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, -⟩ _ ⟨⟨s₃, hs₃, s₄, hs₄, rfl⟩, -⟩ i
      have := hbox s₁ hs₁ i
      have := hbox s₂ hs₂ i
      have := hbox s₃ hs₃ i
      have := hbox s₄ hs₄ i
      simp only [Pi.sub_apply]
      rw [abs_le]
      omega
    have hfib := ncard_le_ncard_image_mul_add_one_of_prod_zpow α hα g
      (fun s _ t _ h ↦ congrArg Prod.snd h) hR
    rw [Nat.sub_add_cancel hT₀] at hfib
    calc _ < (S₀ + 1) * A.ncard := hA
      _ ≤ (S₀ + 1) * ((g '' A).ncard * T₀) := Nat.mul_le_mul_left _ hfib
      _ ≤ (S₀ + 1) * (g '' A).ncard * T₀ ^ finrank K U := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_self_pow hU.ne' _)

end TauCeti
