/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.LinearAlgebra.ExteriorPower.LinearForms

import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.NumberTheory.Height.LinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Local Plücker bounds from nonvanishing wedge forms and projective height

Let $`K` be a number field and $`l : \kappa \to \operatorname{Dual}(K, \iota \to K)` a finite family
of linear forms on $`\iota \to K`. Each $`p`-wedge form {name}`TauCeti.wedgeForms` $`l`, $`p`, $`T`
acts on {forward_lean}`Set.powersetCard ι p → K` by pairing against its Plücker coefficient tuple.
Whenever $`\operatorname{wedgeForms}(l, p, T, w) \ne 0`, combining the local Liouville inequality
({name}`NumberField.InfinitePlace.iSup_mul_iSup_pow_mult_le`,
{name}`NumberField.FinitePlace.iSup_mul_iSup_le`) with the minor bound on the $`p \times p` matrix
of form values bounds the local Plücker sup norm $`\sup_s v(\operatorname{plucker}(x, s))` at a
place $`v` in terms of the global projective height {name}`Height.mulHeight`
$`(\operatorname{plucker}(x))` and columnwise bounds $`b(j)` on $`l(j, x(r))` for $`j \in T`.

* {forward}`NumberField.InfinitePlace.exists_one_le_forall_iSup_plucker_pow_mult_le`: at an infinite
  place $`v`, some $`A \ge 1` (uniform across all $`p`-subsets $`T`, vectors $`x`, and bounds $`b`)
  satisfies
  $`\left(\sup_s v(\operatorname{plucker}(x, s))\right)^{\operatorname{mult}(v)} \le A \cdot \operatorname{mulHeight}(\operatorname{plucker}(x)) \cdot \left(\prod_{j \in T} b(j)\right)^{\operatorname{mult}(v)}`.
  Notice that $`\operatorname{mulHeight}(\operatorname{plucker}(x))` carries exponent $`1` rather
  than {name}`NumberField.InfinitePlace.mult` of $`v`.
* {forward}`NumberField.FinitePlace.exists_one_le_forall_iSup_plucker_le`: at a finite place $`v`,
  some $`B \ge 1` satisfies
  $`\sup_s v(\operatorname{plucker}(x, s)) \le B \cdot \operatorname{mulHeight}(\operatorname{plucker}(x)) \cdot \prod_{j \in T} b(j)`.

Multiplying these estimates over the infinite places and a finite set of finite places yields lower
bounds on the projective height of $`\operatorname{plucker}(x)` — and hence on the relative height
of the subspace spanned by $`x` — from upper bounds on $`l(j, x(r))`.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press (2006),
  Lemma 7.5.21.
* J.-H. Evertse and H. P. Schlickewei, _A quantitative version of the absolute Subspace Theorem_,
  J. Reine Angew. Math. *548* (2002), Lemma 12.4.
-/

public section

open Height Module Set Set.powersetCard TauCeti

namespace NumberField

variable {K ι κ : Type*} [Field K] [NumberField K] [LinearOrder ι] [Fintype ι]
  [LinearOrder κ] [Finite κ]

/-- Shared local-Liouville step for {name}`wedgeForms`: given a real-valued absolute value
{lean}`v`, an exponent {lean}`m`, and the local Liouville inequality at $`(v, m)`, some uniform
constant $`D \ge 1` bounds $`\left(\sup_s v(w(s))\right)^m` by
$`D \cdot \operatorname{mulHeight}(w) \cdot v(\operatorname{wedgeForms}(l, p, T, w))^m` for every
{lean}`p`-subset $`T` and every $`w : \operatorname{powersetCard}(\iota, p) \to K` on which
$`\operatorname{wedgeForms}(l, p, T)` does not vanish. -/
private theorem exists_one_le_forall_iSup_pow_le_mul_apply_wedgeForms
    (v : AbsoluteValue K ℝ) (m : ℕ) (p : ℕ)
    (hliouv : ∀ (a w : powersetCard ι p → K), ∑ s, a s * w s ≠ 0 →
      ((⨆ s, v (a s)) * ⨆ s, v (w s)) ^ m ≤
        (Fintype.card (powersetCard ι p) : ℝ) ^ Module.finrank ℚ K *
          (mulHeight a * mulHeight w) * v (∑ s, a s * w s) ^ m)
    (l : κ → Dual K (ι → K)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (w : powersetCard ι p → K) (T : powersetCard κ p),
      wedgeForms l p T w ≠ 0 →
      (⨆ s, v (w s)) ^ m ≤ D * mulHeight w * v (wedgeForms l p T w) ^ m := by
  let α : powersetCard κ p → powersetCard ι p → K :=
    fun T s ↦ plucker (fun a j ↦ l (ofFinEmbEquiv.symm T a) (Pi.single j 1)) s
  have hα_eq (T : powersetCard κ p) (w : powersetCard ι p → K) :
      wedgeForms l p T w = ∑ s, α T s * w s := by
    simp [α, wedgeForms_apply, wedgeForm_apply]
  let d : powersetCard κ p → ℝ := fun T ↦
    (Fintype.card (powersetCard ι p) : ℝ) ^ Module.finrank ℚ K * mulHeight (α T) /
      (⨆ s, v (α T s)) ^ m
  let D : ℝ := max 1 (⨆ T, d T)
  refine ⟨D, le_max_left _ _, fun w T hne ↦ ?_⟩
  have : Nonempty (powersetCard κ p) := ⟨T⟩
  have hsum : ∑ s, α T s * w s ≠ 0 := hα_eq T w ▸ hne
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have : Nonempty (powersetCard ι p) := ⟨s₀⟩
  have hα_pos : 0 < (⨆ s, v (α T s)) ^ m :=
    pow_pos ((v.pos (left_ne_zero_of_mul hs₀)).trans_le (Finite.le_ciSup_of_le s₀ le_rfl)) m
  have hliouv' := hliouv (α T) w hsum
  rw [mul_pow, ← hα_eq T w] at hliouv'
  have hdiv : (⨆ s, v (w s)) ^ m ≤ d T * mulHeight w * v (wedgeForms l p T w) ^ m := by
    dsimp only [d]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hα_pos]
    simpa only [mul_assoc] using hliouv'
  exact hdiv.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((Finite.le_ciSup_of_le T le_rfl).trans (le_max_right _ _)) (mulHeight_pos w).le)
    (pow_nonneg (v.nonneg _) m)

/-- At an infinite place {lean}`v`, for any finite family {lean}`l : κ → Dual K (ι → K)` of linear
forms, some uniform constant $`A \ge 1` bounds
$`\left(\sup_s v(\operatorname{plucker}(x, s))\right)^{\operatorname{mult}(v)}` by
$`A \cdot \operatorname{mulHeight}(\operatorname{plucker}(x)) \cdot \left(\prod_{j \in T} b(j)\right)^{\operatorname{mult}(v)}`
whenever $`T` is a {lean}`p`-subset whose wedge form $`\operatorname{wedgeForms}(l, p, T)` does not
vanish at $`\operatorname{plucker}(x)` and $`v(l(j, x(r))) \le b(j)` for all $`r` and $`j \in T`. -/
theorem InfinitePlace.exists_one_le_forall_iSup_plucker_pow_mult_le (v : InfinitePlace K)
    (l : κ → Dual K (ι → K)) (p : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {x : Fin p → ι → K} (T : powersetCard κ p) {b : κ → ℝ},
      wedgeForms l p T (plucker x) ≠ 0 →
      (∀ r, ∀ j ∈ T, v (l j (x r)) ≤ b j) →
      (⨆ s, v (plucker x s)) ^ v.mult ≤
        A * mulHeight (plucker x) * (∏ j ∈ (T : Finset κ), b j) ^ v.mult := by
  obtain ⟨D, hD1, hD⟩ := exists_one_le_forall_iSup_pow_le_mul_apply_wedgeForms v.val v.mult p
    v.iSup_mul_iSup_pow_mult_le l
  refine ⟨D * (p.factorial : ℝ) ^ v.mult, one_le_mul_of_one_le_of_one_le hD1
    (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos p)), fun {x} T {b} hne hb ↦ ?_⟩
  have hdom : v (wedgeForms l p T (plucker x)) ≤ p.factorial * ∏ j ∈ (T : Finset κ), b j := by
    rw [← plucker_pi_apply]
    exact v.val.plucker_le_factorial_mul_prod _ _ hb
  calc (⨆ s, v (plucker x s)) ^ v.mult
      ≤ D * mulHeight (plucker x) * v (wedgeForms l p T (plucker x)) ^ v.mult := hD _ T hne
    _ ≤ D * mulHeight (plucker x) * (p.factorial * ∏ j ∈ (T : Finset κ), b j) ^ v.mult :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) hdom _)
          (mul_nonneg (zero_le_one.trans hD1) (mulHeight_pos _).le)
    _ = D * (p.factorial : ℝ) ^ v.mult * mulHeight (plucker x) *
          (∏ j ∈ (T : Finset κ), b j) ^ v.mult := by
        rw [mul_pow]; ring

/-- At a finite place {lean}`v`, for any finite family {lean}`l : κ → Dual K (ι → K)` of linear
forms, some uniform constant $`B \ge 1` bounds $`\sup_s v(\operatorname{plucker}(x, s))` by
$`B \cdot \operatorname{mulHeight}(\operatorname{plucker}(x)) \cdot \prod_{j \in T} b(j)` whenever
$`T` is a {lean}`p`-subset whose wedge form $`\operatorname{wedgeForms}(l, p, T)` does not vanish at
$`\operatorname{plucker}(x)` and $`v(l(j, x(r))) \le b(j)` for all $`r` and $`j \in T`. -/
theorem FinitePlace.exists_one_le_forall_iSup_plucker_le (v : FinitePlace K)
    (l : κ → Dual K (ι → K)) (p : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {x : Fin p → ι → K} (T : powersetCard κ p) {b : κ → ℝ},
      wedgeForms l p T (plucker x) ≠ 0 →
      (∀ r, ∀ j ∈ T, v (l j (x r)) ≤ b j) →
      ⨆ s, v (plucker x s) ≤
        B * mulHeight (plucker x) * ∏ j ∈ (T : Finset κ), b j := by
  obtain ⟨D, hD1, hD⟩ := exists_one_le_forall_iSup_pow_le_mul_apply_wedgeForms v.val 1 p
    (fun a w h ↦ by rw [pow_one, pow_one]; exact v.iSup_mul_iSup_le a w h) l
  refine ⟨D, hD1, fun {x} T {b} hne hb ↦ ?_⟩
  have hdom : v (wedgeForms l p T (plucker x)) ≤ ∏ j ∈ (T : Finset κ), b j := by
    rw [← plucker_pi_apply]
    exact v.val.plucker_le_prod v.add_le _ _ hb
  have h1 := hD (plucker x) T hne
  rw [pow_one, pow_one] at h1
  exact h1.trans <|
    mul_le_mul_of_nonneg_left hdom (mul_nonneg (zero_le_one.trans hD1) (mulHeight_pos _).le)

end NumberField
