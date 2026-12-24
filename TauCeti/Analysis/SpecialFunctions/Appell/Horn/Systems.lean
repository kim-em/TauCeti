/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Horn.Basic
import TauCeti.Analysis.Complex.DoublePowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential systems of Horn's $`G_2` and $`G_3`

With the Euler operators $`\vartheta_x = x \partial_x` and $`\vartheta_y = y \partial_y`, Horn's
series satisfy the second-order systems

```
ϑₓ (β + ϑᵧ − ϑₓ) G₂ = x (α + ϑₓ)(β′ + ϑₓ − ϑᵧ) G₂,
ϑᵧ (β′ + ϑₓ − ϑᵧ) G₂ = y (α′ + ϑᵧ)(β + ϑᵧ − ϑₓ) G₂,
ϑₓ (α + 2ϑᵧ − ϑₓ) G₃ = x (α′ + 2ϑₓ − ϑᵧ)(α′ + 2ϑₓ − ϑᵧ + 1) G₃,
ϑᵧ (α′ + 2ϑₓ − ϑᵧ) G₃ = y (α + 2ϑᵧ − ϑₓ)(α + 2ϑᵧ − ϑₓ + 1) G₃,
```

for $`G_2(\alpha, \alpha'; \beta, \beta'; x, y)` on the bidisc $`\max(\|x\|, \|y\|) < 1` when
neither $`\beta` nor $`\beta'` is a positive integer, and for $`G_3(\alpha, \alpha'; x, y)` on
$`\|x\| + \|y\| < 1/4` when neither $`\alpha` nor $`\alpha'` is a positive integer. DLMF §16.14(ii)
records that Horn's series satisfy pairs of second-order equations; the systems are equivalent to
the coefficient recurrences
$`(m + 1)(\beta + n - m - 1) c_{m+1,n} = (\alpha + m)(\beta' + m - n) c_{m,n}` of $`G_2` and
$`(m + 1)(\alpha + 2n - m - 1) c_{m+1,n} = (\alpha' + 2m - n)(\alpha' + 2m - n + 1) c_{m,n}` of
$`G_3` (and their mirror images in $`n`), which follow from $`\Gamma(z + 1) = z \Gamma(z)`. The
hypotheses concern only the parameters entering through Gamma quotients, $`\beta` and $`\beta'` for
$`G_2` and $`\alpha` and $`\alpha'` for $`G_3`. When one of them is a positive integer the
recurrences can fail, and so can the systems: for instance at $`\beta = 1` the coefficient of $`x`
is $`0` on the left of the first equation and $`\alpha \beta'` on the right (for $`\beta'` not a
nonpositive integer). When one of them is a nonpositive integer the function is identically $`0`, by
Mathlib's convention $`\Gamma = 0` at the poles, and the systems hold trivially.

The proofs apply the termwise Euler operators of
{module}`TauCeti.Analysis.Complex.DoublePowerSeries` to the coefficient recurrences
{name}`Complex.hornG2Coeff_recurrence_left` and {name}`Complex.hornG3Coeff_recurrence_left` and
their second-index counterparts. They are adapted from B. Braams,
[lean-DLMF](https://github.com/bjbraams/lean-DLMF) ({url}`https://github.com/bjbraams/lean-DLMF`),
the file DLMF/GeneralizedHypergeometric/Appell/HornDifferentialEquations.lean.

## Main results

* {forward}`Complex.hornG2_pde_fst`, {forward}`Complex.hornG2_pde_snd`: the system of $`G_2`.
* {forward}`Complex.hornG3_pde_fst`, {forward}`Complex.hornG3_pde_snd`: the system of $`G_3`.

## References

* NIST _Digital Library of Mathematical Functions_, §16.14 (16.14.5–16.14.6 and §16.14(ii)).
* K. Aomoto and M. Kita, _Theory of Hypergeometric Functions_, Springer, 2011, §3.1.9.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-! ### The system of $`G_2` -/

/-- Both equations of the system of $`G_2`, proved together since they share their setup. -/
private theorem hornG2_pde {a a' b b' x y : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1)
    (hb' : ∀ n : ℕ, b' ≠ n + 1) (h : (x, y) ∈ appellBidisc) :
    let G := hornG2 a a' b b'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => b * G s t + θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => b' * G s t + θx G s t - θy G s t
    θx L₁ x y = x * (a * L₂ x y + θx L₂ x y) ∧ θy L₂ x y = y * (a' * L₁ x y + θy L₁ x y) := by
  intro G θx θy L₁ L₂
  have hD := isOpen_appellBidisc
  have hc : ∀ q ∈ appellBidisc, _ := fun _ hq => summable_norm_hornG2Coeff a a' b b' hq
  have hG : ∀ q ∈ appellBidisc, G q.1 q.2 = _ := fun q _ => hornG2_eq_tsum a a' b b' q.1 q.2
  have h₁ : ∀ q ∈ appellBidisc, L₁ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₁, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := b) (β := -1) (γ := 1) (fun _ => rfl) hq))
  have h₂ : ∀ q ∈ appellBidisc, L₂ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₂, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := b') (β := 1) (γ := -1) (fun _ => rfl) hq))
  have hc₁ := summable_norm_of_eq_affine_mul hD hc (α := b) (β := -1) (γ := 1) (fun _ => rfl)
  have hc₂ := summable_norm_of_eq_affine_mul hD hc (α := b') (β := 1) (γ := -1) (fun _ => rfl)
  constructor
  · refine (mul_deriv_fst_eq_mul_of_succ_fst hD hc₁ hc₂ h₁ h₂ (α := a) (β := 1) (γ := 0)
      (fun m n => ?_) h).trans (by simp only [θx]; ring)
    push_cast
    linear_combination hornG2Coeff_recurrence_left a a' hb hb' m n
  · refine (mul_deriv_snd_eq_mul_of_succ_snd hD hc₂ hc₁ h₂ h₁ (α := a') (β := 0) (γ := 1)
      (fun m n => ?_) h).trans (by simp only [θy]; ring)
    push_cast
    linear_combination hornG2Coeff_recurrence_right a a' hb hb' m n

/-- The first equation of the system of Horn's $`G_2`,
$`\vartheta_x(\beta + \vartheta_y - \vartheta_x) G_2 = x (\alpha + \vartheta_x)(\beta' + \vartheta_x - \vartheta_y) G_2`,
on the bidisc $`\max(\|x\|, \|y\|) < 1`, for $`\beta` and $`\beta'` not positive integers. -/
theorem hornG2_pde_fst {a a' b b' x y : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1) (hb' : ∀ n : ℕ, b' ≠ n + 1)
    (h : (x, y) ∈ appellBidisc) :
    let G := hornG2 a a' b b'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => b * G s t + θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => b' * G s t + θx G s t - θy G s t
    θx L₁ x y = x * (a * L₂ x y + θx L₂ x y) :=
  (hornG2_pde hb hb' h).1

/-- The second equation of the system of Horn's $`G_2`,
$`\vartheta_y(\beta' + \vartheta_x - \vartheta_y) G_2 = y (\alpha' + \vartheta_y)(\beta + \vartheta_y - \vartheta_x) G_2`,
on the bidisc $`\max(\|x\|, \|y\|) < 1`, for $`\beta` and $`\beta'` not positive integers. -/
theorem hornG2_pde_snd {a a' b b' x y : ℂ} (hb : ∀ n : ℕ, b ≠ n + 1) (hb' : ∀ n : ℕ, b' ≠ n + 1)
    (h : (x, y) ∈ appellBidisc) :
    let G := hornG2 a a' b b'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => b * G s t + θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => b' * G s t + θx G s t - θy G s t
    θy L₂ x y = y * (a' * L₁ x y + θy L₁ x y) :=
  (hornG2_pde hb hb' h).2

/-! ### The system of $`G_3` -/

/-- Both equations of the system of $`G_3`, proved together since they share their setup. -/
private theorem hornG3_pde {a a' x y : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (ha' : ∀ n : ℕ, a' ≠ n + 1) (h : (x, y) ∈ hornG3Domain) :
    let G := hornG3 a a'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => a * G s t + 2 * θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => (a' + 1) * G s t + 2 * θx G s t - θy G s t
    let M₁ : ℂ → ℂ → ℂ := fun s t => a' * G s t + 2 * θx G s t - θy G s t
    let M₂ : ℂ → ℂ → ℂ := fun s t => (a + 1) * G s t + 2 * θy G s t - θx G s t
    θx L₁ x y = x * (a' * L₂ x y + 2 * θx L₂ x y - θy L₂ x y) ∧
      θy M₁ x y = y * (a * M₂ x y + 2 * θy M₂ x y - θx M₂ x y) := by
  intro G θx θy L₁ L₂ M₁ M₂
  have hD := isOpen_hornG3Domain
  have hc : ∀ q ∈ hornG3Domain, _ := fun _ hq => summable_norm_hornG3Coeff a a' hq
  have hG : ∀ q ∈ hornG3Domain, G q.1 q.2 = _ := fun q _ => hornG3_eq_tsum a a' q.1 q.2
  have hL₁ : ∀ q ∈ hornG3Domain, L₁ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₁, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a) (β := -1) (γ := 2) (fun _ => rfl) hq))
  have hL₂ : ∀ q ∈ hornG3Domain, L₂ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L₂, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a' + 1) (β := 2) (γ := -1) (fun _ => rfl) hq))
  have hM₁ : ∀ q ∈ hornG3Domain, M₁ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [M₁, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a') (β := 2) (γ := -1) (fun _ => rfl) hq))
  have hM₂ : ∀ q ∈ hornG3Domain, M₂ q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [M₂, θx, θy]; ring) (eq_tsum_of_eq_affine_mul hD hc hG
      (α := a + 1) (β := -1) (γ := 2) (fun _ => rfl) hq))
  constructor
  · refine (mul_deriv_fst_eq_mul_of_succ_fst hD
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl))
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl)) hL₁ hL₂ (α := a') (β := 2) (γ := -1)
      (fun m n => ?_) h).trans (by simp only [θx, θy]; ring)
    push_cast
    linear_combination hornG3Coeff_recurrence_left ha ha' m n
  · refine (mul_deriv_snd_eq_mul_of_succ_snd hD
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl))
      (summable_norm_of_eq_affine_mul hD hc (fun _ => rfl)) hM₁ hM₂ (α := a) (β := -1) (γ := 2)
      (fun m n => ?_) h).trans (by simp only [θx, θy]; ring)
    push_cast
    linear_combination hornG3Coeff_recurrence_right ha ha' m n

/-- The first equation of the system of Horn's $`G_3`,
$`\vartheta_x(\alpha + 2\vartheta_y - \vartheta_x) G_3 = x (\alpha' + 2\vartheta_x - \vartheta_y)(\alpha' + 2\vartheta_x - \vartheta_y + 1) G_3`,
on $`\|x\| + \|y\| < 1/4`, for $`\alpha` and $`\alpha'` not positive integers. -/
theorem hornG3_pde_fst {a a' x y : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1) (ha' : ∀ n : ℕ, a' ≠ n + 1)
    (h : (x, y) ∈ hornG3Domain) :
    let G := hornG3 a a'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let L₁ : ℂ → ℂ → ℂ := fun s t => a * G s t + 2 * θy G s t - θx G s t
    let L₂ : ℂ → ℂ → ℂ := fun s t => (a' + 1) * G s t + 2 * θx G s t - θy G s t
    θx L₁ x y = x * (a' * L₂ x y + 2 * θx L₂ x y - θy L₂ x y) :=
  (hornG3_pde ha ha' h).1

/-- The second equation of the system of Horn's $`G_3`,
$`\vartheta_y(\alpha' + 2\vartheta_x - \vartheta_y) G_3 = y (\alpha + 2\vartheta_y - \vartheta_x)(\alpha + 2\vartheta_y - \vartheta_x + 1) G_3`,
on $`\|x\| + \|y\| < 1/4`, for $`\alpha` and $`\alpha'` not positive integers. -/
theorem hornG3_pde_snd {a a' x y : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1) (ha' : ∀ n : ℕ, a' ≠ n + 1)
    (h : (x, y) ∈ hornG3Domain) :
    let G := hornG3 a a'
    let θx : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => s * deriv (fun s' => f s' t) s
    let θy : (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ := fun f s t => t * deriv (fun t' => f s t') t
    let M₁ : ℂ → ℂ → ℂ := fun s t => a' * G s t + 2 * θx G s t - θy G s t
    let M₂ : ℂ → ℂ → ℂ := fun s t => (a + 1) * G s t + 2 * θy G s t - θx G s t
    θy M₁ x y = y * (a * M₂ x y + 2 * θy M₂ x y - θx M₂ x y) :=
  (hornG3_pde ha ha' h).2

end Complex
