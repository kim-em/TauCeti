/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed wedge powers of two-forms on diagonal pairs

Let $`\alpha` and $`\omega` be real two-forms on a real vector space, and let $`q_i = b (i, 0)` and
$`p_i = b (i, 1)`, for $`i < k + l`, be vectors on which both forms are diagonal:
$`\alpha(q_i, q_j) = \omega(q_i, q_j) = 0`, $`\alpha(q_i, p_j) = c_i \delta_{ij}` and
$`\omega(q_i, p_j) = \delta_{ij}`. Then

$`(\alpha^k \land \omega^l)(q_0, p_0, q_1, p_1, \ldots) = k! l! \sigma_k(c)`

where $`\sigma_k` is the $`k`-th elementary symmetric function
({forward}`ContinuousAlternatingMap.pairedWedge_wedgePow_wedgePow_apply_finProdFinEquiv`). For
$`l = 0` it is the value $`k! \prod_i c_i` of the top power
({name}`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod`). It is the pointwise
content of the form identity
$`\alpha^k \wedge \omega^{n-k} = \frac{k!\,(n-k)!}{n!}\,\sigma_k(\lambda[\alpha])\,\omega^n` for a
(1,1)-form $`\alpha` on a Hermitian vector space.

The proof is by induction on the number of pairs, splitting off the first pair
({name}`TauCeti.comp_finProdFinEquiv_symm_succ`) and expanding along $`q_0` with the
interior-product rule for the wedge
({name}`ContinuousAlternatingMap.curryLeftTopological_pairedWedge`). For $`k = 0` or $`l = 0` it is
the value of a top power. Otherwise the vector $`q_0` goes either into $`\alpha^k` or into
$`\omega^l`. In each case the power rule
$`\iota_v \varphi^{k + 1} = (k + 1) \iota_v \varphi \land \varphi^k` leaves the one-form
$`\alpha(q_0, \cdot)` or $`\omega(q_0, \cdot)`, which kills the later pairs and takes the value
$`c_0` or $`1` on $`p_0`
({name}`ContinuousAlternatingMap.pairedWedge_curryLeftTopological_wedgePow_succ_apply`). This gives
the recursion $`\sigma_{k+1}(c_0, c') = \sigma_{k+1}(c') + c_0 \sigma_k(c')` of the elementary
symmetric functions ({name}`Multiset.esymm_cons`).

## Main results

* {forward}`ContinuousAlternatingMap.pairedWedge_wedgePow_wedgePow_apply_finProdFinEquiv`: the value
  $`k! l! \sigma_k(c)` of $`\alpha^k \land \omega^l` on diagonal pairs.
-/

public section

open TauCeti

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- *The expansion along the first vector.* If $`\alpha(q, \cdot)` and $`\omega(q, \cdot)` kill the
vectors of {lean}`T`, then $`(\alpha^{k + 1} \land \omega^{l + 1})(q, p, T)` is
$`(k + 1) \alpha(q, p) (\alpha^k \land \omega^{l + 1})(T)` plus
$`(l + 1) \omega(q, p) (\alpha^{k + 1} \land \omega^l)(T)`. -/
private theorem pairedWedge_wedgePow_succ_wedgePow_succ_apply_vecCons
    (α ω : E [⋀^Fin 2]→L[ℝ] ℝ) (k l : ℕ) {n : ℕ} (q p : E) (T : Fin n → E)
    (h : 2 * (k + 1) + 2 * (l + 1) = n + 2) (hα : ∀ i, α ![q, T i] = 0)
    (hω : ∀ i, ω ![q, T i] = 0) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgePow α (k + 1)) (wedgePow ω (l + 1))
        (Matrix.vecCons q (Matrix.vecCons p T) ∘ Fin.cast h) =
      (k + 1) * (α ![q, p] *
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (wedgePow α k) (wedgePow ω (l + 1)) (T ∘ Fin.cast (by omega))) +
      (l + 1) * (ω ![q, p] *
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (wedgePow α (k + 1)) (wedgePow ω l) (T ∘ Fin.cast (by omega))) := by
  have hcons : Matrix.vecCons q (Matrix.vecCons p T) ∘ Fin.cast h = Matrix.vecCons q
      (Matrix.vecCons p T ∘ Fin.cast (by omega : 2 * k + 1 + 1 + (2 * l + 1) = n + 1)) := by
    ext r
    refine Fin.cases ?_ (fun r ↦ ?_) r <;> simp
  rw [hcons, ← curryLeftTopological_apply_apply (n := 2 * k + 1 + 1 + (2 * l + 1)),
    curryLeftTopological_pairedWedge (k := 2 * k + 1) (l := 2 * l + 1),
    Even.neg_one_pow ⟨k + 1, by ring⟩, one_smul,
    pairedWedge_comm_of_even _ (fun a b ↦ mul_comm a b) ((even_two_mul _).mul_right _),
    Fin.comp_cast_comp_cast, Fin.comp_cast_comp_cast]
  -- The vector `q` in `α ^ (k + 1)`.
  have h₁ := pairedWedge_curryLeftTopological_wedgePow_succ_apply α k (wedgePow ω (l + 1)) q p T
    (by omega) hα
  -- The vector `q` in `ω ^ (l + 1)`, after moving `ι_q ω ^ (l + 1)` to the front and back.
  have h₂ := pairedWedge_curryLeftTopological_wedgePow_succ_apply ω l (wedgePow α (k + 1)) q p T
    (by omega) hω
  rw [pairedWedge_comm_of_even _ (fun a b ↦ mul_comm a b) ((even_two_mul _).mul_right _),
    Fin.comp_cast_comp_cast] at h₂
  -- `h₁` and `h₂` are the two summands, up to the definitional equalities
  -- `2 * (k + 1) = 2 * k + 1 + 1` and `2 * (l + 1) = 2 * l + 1 + 1` of the degrees.
  exact congrArg₂ (· + ·) h₁ h₂

/-- The value of $`\alpha^k \land \omega^l` on diagonal pairs, with the pair listing read along any
{name}`Fin.cast` and the elementary symmetric function of the multiset of the values $`c_i`. -/
private theorem pairedWedge_wedgePow_wedgePow_apply_esymm (α ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m : ℕ}
    (b : Fin m × Fin 2 → E) (c : Fin m → ℝ) (hα₀₀ : ∀ i j, α ![b (i, 0), b (j, 0)] = 0)
    (hα₀₁ : ∀ i j, α ![b (i, 0), b (j, 1)] = if i = j then c i else 0)
    (hω₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (hω₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) {k l : ℕ}
    (hkl : 2 * k + 2 * l = 2 * m) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgePow α k) (wedgePow ω l)
        ((fun r : Fin (2 * m) ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r))) ∘
          Fin.cast hkl) =
      k.factorial * l.factorial * (Finset.univ.val.map c).esymm k := by
  induction m generalizing k l with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    rw [pairedWedge_apply_zero_left, wedgePow_zero_apply, wedgePow_zero_apply]
    simp
  | succ m ih =>
    rcases k with _ | k
    · -- `k = 0`: the top power of `ω`.
      obtain rfl : l = m + 1 := by omega
      rw [pairedWedge_apply_zero_left, wedgePow_zero_apply, Fin.comp_cast_comp_cast, Fin.cast_refl,
        Function.comp_id, wedgePow_apply_finProdFinEquiv ω b hω₀₀ hω₀₁]
      simp
    rcases l with _ | l
    · -- `l = 0`: the top power of `α`.
      obtain rfl : k = m := by omega
      rw [pairedWedge_comm_of_even _ (fun a b ↦ mul_comm a b) ((even_two_mul _).mul_right _),
        pairedWedge_apply_zero_left, wedgePow_zero_apply, Fin.comp_cast_comp_cast,
        Fin.comp_cast_comp_cast, Fin.cast_refl, Function.comp_id,
        wedgePow_apply_finProdFinEquiv_eq_mul_prod α b c hα₀₀ hα₀₁]
      simp [← Multiset.esymm_card_eq_prod, Finset.prod_eq_multiset_prod]
    -- Both powers are positive: expand along the first vector `q₀ = b (0, 0)`, which `α` and `ω`
    -- pair with the later vectors to zero, then use the induction hypothesis on the later pairs.
    have ih' := @ih (b ∘ Prod.map Fin.succ id) (c ∘ Fin.succ) (fun i j ↦ hα₀₀ _ _)
      (fun i j ↦ by simpa using hα₀₁ i.succ j.succ) (fun i j ↦ hω₀₀ _ _)
      (fun i j ↦ by simpa using hω₀₁ i.succ j.succ)
    have hc : Finset.univ.val.map c = c 0 ::ₘ Finset.univ.val.map (c ∘ Fin.succ) := by
      simp [List.ofFn_succ]
    rw [comp_finProdFinEquiv_symm_succ, pairedWedge_wedgePow_succ_wedgePow_succ_apply_vecCons
        α ω k l _ _ _ _ (fun r ↦ apply_zero_comp_succ_eq_zero α b c hα₀₀ hα₀₁ _)
        (fun r ↦ apply_zero_comp_succ_eq_zero ω b 1 hω₀₀ hω₀₁ _),
      ih', ih', hc, Multiset.esymm_cons, Nat.factorial_succ k, Nat.factorial_succ l]
    rw [show α ![b (0, 0), b (0, 1)] = c 0 by simpa using hα₀₁ 0 0,
      show ω ![b (0, 0), b (0, 1)] = 1 by simpa using hω₀₁ 0 0]
    push_cast
    ring

/-- *Mixed wedge powers on diagonal pairs.* If the vectors $`q_i = b (i, 0)` and $`p_i = b (i, 1)`,
$`i < m`, satisfy $`\alpha(q_i, q_j) = \omega(q_i, q_j) = 0`, $`\alpha(q_i, p_j) = c_i \delta_{ij}`
and $`\omega(q_i, p_j) = \delta_{ij}`, then for $`k + l = m` the form $`\alpha^k \land \omega^l`
takes the value $`k! l! \sigma_k(c)` on $`(q_0, p_0, q_1, p_1, \ldots)`, where $`\sigma_k` is the
{lean}`k`-th elementary symmetric polynomial. -/
theorem pairedWedge_wedgePow_wedgePow_apply_finProdFinEquiv (α ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    {m k l : ℕ} (hkl : k + l = m) (b : Fin m × Fin 2 → E) (c : Fin m → ℝ)
    (hα₀₀ : ∀ i j, α ![b (i, 0), b (j, 0)] = 0)
    (hα₀₁ : ∀ i j, α ![b (i, 0), b (j, 1)] = if i = j then c i else 0)
    (hω₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (hω₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgePow α k) (wedgePow ω l)
        (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (by omega) r))) =
      k.factorial * l.factorial * MvPolynomial.eval c (MvPolynomial.esymm (Fin m) ℝ k) := by
  have h := pairedWedge_wedgePow_wedgePow_apply_esymm α ω b c hα₀₀ hα₀₁ hω₀₀ hω₀₁
    (k := k) (l := l) (by omega)
  simp only [Function.comp_def, Fin.cast_cast] at h
  rw [h, ← MvPolynomial.aeval_eq_eval,
    MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin m) (R := ℝ)]

end ContinuousAlternatingMap
