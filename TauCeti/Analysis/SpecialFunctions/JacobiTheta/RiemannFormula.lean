/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Riemann's theta formula, the quartic identity and the quadratic relations

This file proves Riemann's theta formula in Jacobi's form (Jacobi's fundamental formula): for all
$`w, x, y, z` and $`\tau`, with

  $`w' = (w + x + y + z)/2`, $`x' = (w + x - y - z)/2`, $`y' = (w - x + y - z)/2`,
  $`z' = (w - x - y + z)/2`,

the four theta functions satisfy

  $`2 \theta_3(w)\theta_3(x)\theta_3(y)\theta_3(z) = \sum_{j=1}^4 \theta_j(w')\theta_j(x')\theta_j(y')\theta_j(z')`,

all at the same $`\tau`. At $`w = x = y = z = 0`, where $`\theta_1` vanishes, it gives Jacobi's
quartic identity $`\theta_3^4(0|\tau) = \theta_2^4(0|\tau) + \theta_4^4(0|\tau)`. At
$`(w, x, y, z) = (z, z, 0, 0)`, which the formula leaves fixed, it gives the quadratic relation
$`\theta_4^2(z|\tau)\theta_4^2(0|\tau) = \theta_3^2(z|\tau)\theta_3^2(0|\tau) - \theta_2^2(z|\tau)\theta_2^2(0|\tau)`,
and the half-period translations $`z \mapsto z + \pi/2`, $`z \mapsto z + \pi\tau/2` turn it into the
other three relations expressing $`\theta_j^2(z|\tau)\theta_4^2(0|\tau)` through the squares of the
other functions. Divided by theta constants, the quadratic relations are the relations
$`sn^2 + cn^2 = 1`, $`dn^2 + k^2 sn^2 = 1` of the Jacobian elliptic functions.

The proof is Mumford's. The product $`\theta_3(w)\theta_3(x)\theta_3(y)\theta_3(z)` is the
absolutely convergent sum over $`n \in \mathbb{Z}^4` of $`e^{i\pi\tau|n|^2 + 2i n\cdot v}` with
$`v = (w, x, y, z)`. The matrix
$`A = \frac{1}{2}\begin{pmatrix}1&1&1&1\\1&1&-1&-1\\1&-1&1&-1\\1&-1&-1&1\end{pmatrix}` is symmetric
and orthogonal and sends $`v` to $`v' = (w', x', y', z')`, so the summand is
$`e^{i\pi\tau|An|^2 + 2i An\cdot v'}`. The vector $`An` has integral coordinates when
$`n_1 + n_2 + n_3 + n_4` is even and coordinates in $`\frac{1}{2} + \mathbb{Z}` when it is odd, and
in either case the coordinates of $`An` (less $`\frac{1}{2}` in the odd case) have even sum; both
correspondences are bijections onto the vectors of $`\mathbb{Z}^4` of even coordinate sum. The sum
over those vectors is half the sum of $`(1 + (-1)^{k_1 + k_2 + k_3 + k_4})` times the summand over
all of $`\mathbb{Z}^4`, and expanding the bilateral series of $`\theta_3`, $`\theta_4` (integral
indices) and of $`\theta_2`, $`i \theta_1` (indices in $`\frac{1}{2} + \mathbb{Z}`) at $`v'` gives
exactly these four sums.

## Main results

* {forward}`TauCeti.two_mul_jacobiThetaThree_mul_eq_sum`: Riemann's theta formula.
* {forward}`TauCeti.jacobiThetaThree_zero_pow_four`: Jacobi's quartic identity
  $`\theta_3^4(0|\tau) = \theta_2^4(0|\tau) + \theta_4^4(0|\tau)`.
* {forward}`TauCeti.jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq`, …,
  {forward}`TauCeti.jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq`: the four quadratic relations.

All hold for every $`\tau`: for $`\operatorname{Im}(\tau) \le 0` all four theta functions are the
junk value $`0`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §21.2, pp. 466–467,
  with its Corollary, p. 467, and §21.22, pp. 467–468.
* D. Mumford, _Tata Lectures on Theta I_, Birkhäuser, 1983, Ch. I, §5: the proof of (R₁),
  pp. 15–16, the quadratic relations (A₁)–(A₃), p. 21, and (J), p. 23.
* NIST _Digital Library of Mathematical Functions_, 20.7.1–20.7.5.
-/

public section

open Complex Function Set
open scoped Real

namespace TauCeti

/-! ### The terms of the bilateral series -/

/-- The term $`e^{i\pi\tau t^2 + 2itu}` shared by the bilateral series of the four theta functions:
the terms of $`\theta_3(u|\tau)` and $`\theta_4(u|\tau)` are its values at $`t \in \mathbb{Z}`,
those of $`\theta_2(u|\tau)` and $`i \theta_1(u|\tau)` its values at
$`t \in \frac{1}{2} + \mathbb{Z}`, up to the signs $`(-1)^n` for $`\theta_4` and $`\theta_1`. -/
private noncomputable def thetaTerm (τ t u : ℂ) : ℂ := cexp (π * I * τ * t ^ 2 + 2 * I * t * u)

/-- The term of index $`n \in \mathbb{Z}^4` of the product of four bilateral series, with every
index shifted by {lean}`c`: $`e^{i\pi\tau|n + c|^2 + 2i (n + c)\cdot(w, x, y, z)}`. -/
private noncomputable def thetaTermFour (τ c w x y z : ℂ) (n : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  thetaTerm τ (n.1 + c) w * thetaTerm τ (n.2.1 + c) x * thetaTerm τ (n.2.2.1 + c) y *
    thetaTerm τ (n.2.2.2 + c) z

private theorem thetaTermFour_eq (τ c w x y z : ℂ) (n : ℤ × ℤ × ℤ × ℤ) :
    thetaTermFour τ c w x y z n = cexp (π * I * τ * ((n.1 + c) ^ 2 + (n.2.1 + c) ^ 2 +
      (n.2.2.1 + c) ^ 2 + (n.2.2.2 + c) ^ 2) + 2 * I * ((n.1 + c) * w + (n.2.1 + c) * x +
        (n.2.2.1 + c) * y + (n.2.2.2 + c) * z)) := by
  simp only [thetaTermFour, thetaTerm, ← exp_add]
  congr 1
  ring

private theorem hasSum_thetaTerm_three (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ thetaTerm τ (n + 0) u) (jacobiThetaThree u τ) :=
  (hasSum_int_jacobiThetaThree u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, ← exp_add]
    congr 1
    ring

private theorem hasSum_thetaTerm_four (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * thetaTerm τ (n + 0) u) (jacobiThetaFour u τ) :=
  (hasSum_int_jacobiThetaFour u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, mul_assoc _ (cexp _), ← exp_add]
    congr 2
    ring

private theorem hasSum_thetaTerm_two (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ thetaTerm τ (n + 1 / 2) u) (jacobiThetaTwo u τ) :=
  (hasSum_int_jacobiThetaTwo u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, ← exp_add]
    congr 1
    ring

private theorem hasSum_thetaTerm_one (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * thetaTerm τ (n + 1 / 2) u) (I * jacobiThetaOne u τ) :=
  (hasSum_int_jacobiThetaOne u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, mul_assoc _ (cexp _), ← exp_add]
    congr 2
    ring

/-! ### Products of four series -/

/-- The product $`\theta(w)\theta(x)\theta(y)\theta(z)` of four series with terms
{lean}`fun (n : ℤ) (u : ℂ) ↦ ε n * thetaTerm τ (n + c) u` is the series over $`\mathbb{Z}^4` of
$`\varepsilon(n_1)\varepsilon(n_2)\varepsilon(n_3)\varepsilon(n_4)` times
{lean}`thetaTermFour τ c w x y z`. -/
private theorem hasSum_mul_thetaTermFour (w x y z : ℂ) {τ c : ℂ} {ε : ℤ → ℂ} {θ : ℂ → ℂ}
    (h : ∀ u, HasSum (fun n : ℤ ↦ ε n * thetaTerm τ (n + c) u) (θ u)) :
    HasSum (fun n : ℤ × ℤ × ℤ × ℤ ↦
        ε n.1 * ε n.2.1 * ε n.2.2.1 * ε n.2.2.2 * thetaTermFour τ c w x y z n)
      (θ w * θ x * θ y * θ z) := by
  -- in `ℂ` every convergent series converges absolutely, so the series may be multiplied out
  have key {α β : Type} {f : α → ℂ} {g : β → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
      HasSum (fun p : α × β ↦ f p.1 * g p.2) (a * b) :=
    hf.mul hg (summable_mul_of_summable_norm (summable_norm_iff.2 hf.summable)
      (summable_norm_iff.2 hg.summable))
  have h₄ := key (h w) (key (h x) (key (h y) (h z)))
  rw [← mul_assoc, ← mul_assoc] at h₄
  exact h₄.congr_fun fun n ↦ by
    rw [thetaTermFour]
    ring

/-- The product $`\theta(w)\theta(x)\theta(y)\theta(z)` of four series with terms
{lean}`fun (n : ℤ) ↦ thetaTerm τ (n + c)` is the series of {lean}`thetaTermFour τ c w x y z` over
$`\mathbb{Z}^4`. -/
private theorem hasSum_thetaTermFour (w x y z : ℂ) {τ c : ℂ} {θ : ℂ → ℂ}
    (h : ∀ u, HasSum (fun n : ℤ ↦ thetaTerm τ (n + c) u) (θ u)) :
    HasSum (thetaTermFour τ c w x y z) (θ w * θ x * θ y * θ z) :=
  (hasSum_mul_thetaTermFour w x y z (ε := fun _ ↦ 1) fun u ↦ by
    simpa only [one_mul] using h u).congr_fun fun n ↦ by ring

/-- The signed form of {name}`hasSum_thetaTermFour`: the product of four series with terms
$`(-1)^n \operatorname{thetaTerm}(\tau, n + c, \cdot)` is the series of
$`(-1)^{n_1 + n_2 + n_3 + n_4}` times {lean}`thetaTermFour τ c w x y z` over $`\mathbb{Z}^4`. -/
private theorem hasSum_neg_one_zpow_mul_thetaTermFour (w x y z : ℂ) {τ c : ℂ} {θ : ℂ → ℂ}
    (h : ∀ u, HasSum (fun n : ℤ ↦ (-1) ^ n * thetaTerm τ (n + c) u) (θ u)) :
    HasSum (fun n : ℤ × ℤ × ℤ × ℤ ↦
        (-1) ^ (n.1 + n.2.1 + n.2.2.1 + n.2.2.2) * thetaTermFour τ c w x y z n)
      (θ w * θ x * θ y * θ z) :=
  (hasSum_mul_thetaTermFour w x y z h).congr_fun fun n ↦ by
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    rw [zpow_add₀ h1, zpow_add₀ h1, zpow_add₀ h1]

/-! ### The change of summation variables -/

/-- If {lean}`g` is injective with image the vectors of $`\mathbb{Z}^4` of even coordinate sum, a
series along {lean}`g` becomes, with twice its sum, the series over $`\mathbb{Z}^4` of
$`(1 + (-1)^{k_1 + k_2 + k_3 + k_4})` times its terms. -/
private theorem hasSum_one_add_neg_one_zpow_mul {G : ℤ × ℤ × ℤ × ℤ → ℂ}
    {g : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ} {a : ℂ} (hg : Injective g)
    (hrange : ∀ k, Even (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) ↔ k ∈ range g)
    (h : HasSum (G ∘ g) a) :
    HasSum (fun k ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) * G k) (2 * a) := by
  refine (hg.hasSum_iff fun k hk ↦ ?_).1 ((h.mul_left 2).congr_fun fun p ↦ ?_)
  · rw [(Int.not_even_iff_odd.1 (mt (hrange k).1 hk)).neg_one_zpow]
    ring
  · simp only [comp_apply, ((hrange (g p)).2 ⟨p, rfl⟩).neg_one_zpow]
    ring

/-- The vectors $`(d, a + b - d, a + c - d, d - b - c)`, $`(a, b, c, d) \in \mathbb{Z}^4`, are
exactly those of even coordinate sum: a series in this parametrization becomes, with twice its sum,
the series over $`\mathbb{Z}^4` of $`(1 + (-1)^{k_1 + k_2 + k_3 + k_4})` times its terms. -/
private theorem hasSum_one_add_neg_one_zpow_mul_of_even {G : ℤ × ℤ × ℤ × ℤ → ℂ} {a : ℂ}
    (h : HasSum (fun p : ℤ × ℤ × ℤ × ℤ ↦ G (p.2.2.2, p.1 + p.2.1 - p.2.2.2,
      p.1 + p.2.2.1 - p.2.2.2, p.2.2.2 - p.2.1 - p.2.2.1)) a) :
    HasSum (fun k ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) * G k) (2 * a) := by
  refine hasSum_one_add_neg_one_zpow_mul (fun p q hpq ↦ ?_) (fun k ↦ ⟨fun ⟨r, hr⟩ ↦
    ⟨(r, k.2.1 - r + k.1, k.2.2.1 - r + k.1, k.1), ?_⟩, ?_⟩) h
  · simp only [Prod.ext_iff] at hpq ⊢
    omega
  · simp only [Prod.ext_iff, true_and]
    omega
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, by ring⟩

/-- The vectors $`(d, a + b - d - 1, a + c - d - 1, d - b - c)`, $`(a, b, c, d) \in \mathbb{Z}^4`,
are exactly those of even coordinate sum: a series in this parametrization becomes, with twice its
sum, the series over $`\mathbb{Z}^4` of $`(1 + (-1)^{k_1 + k_2 + k_3 + k_4})` times its terms. -/
private theorem hasSum_one_add_neg_one_zpow_mul_of_odd {G : ℤ × ℤ × ℤ × ℤ → ℂ} {a : ℂ}
    (h : HasSum (fun p : ℤ × ℤ × ℤ × ℤ ↦ G (p.2.2.2, p.1 + p.2.1 - p.2.2.2 - 1,
      p.1 + p.2.2.1 - p.2.2.2 - 1, p.2.2.2 - p.2.1 - p.2.2.1)) a) :
    HasSum (fun k ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) * G k) (2 * a) := by
  refine hasSum_one_add_neg_one_zpow_mul (fun p q hpq ↦ ?_) (fun k ↦ ⟨fun ⟨r, hr⟩ ↦
    ⟨(r + 1, k.2.1 - r + k.1, k.2.2.1 - r + k.1, k.1), ?_⟩, ?_⟩) h
  · simp only [Prod.ext_iff] at hpq ⊢
    omega
  · simp only [Prod.ext_iff, true_and]
    omega
  · rintro ⟨p, rfl⟩
    exact ⟨p.1 - 1, by ring⟩

/-- *The change of variables $`n \mapsto An`.* If {lean}`thetaTermFour τ 0 w x y z` sums to
{lean}`S` over $`\mathbb{Z}^4`, then twice {lean}`S` is the sum over $`\mathbb{Z}^4` of
$`(1 + (-1)^{k_1 + k_2 + k_3 + k_4})` times the terms at $`v' = (w', x', y', z')` with integral
indices plus those with indices in $`\frac{1}{2} + \mathbb{Z}`. -/
private theorem hasSum_reindex_thetaTermFour {τ w x y z S : ℂ}
    (h : HasSum (thetaTermFour τ 0 w x y z) S) :
    HasSum (fun k : ℤ × ℤ × ℤ × ℤ ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) *
        (thetaTermFour τ 0 ((w + x + y + z) / 2) ((w + x - y - z) / 2) ((w - x + y - z) / 2)
            ((w - x - y + z) / 2) k +
          thetaTermFour τ (1 / 2) ((w + x + y + z) / 2) ((w + x - y - z) / 2)
            ((w - x + y - z) / 2) ((w - x - y + z) / 2) k))
      (2 * S) := by
  -- `E` and `E'` parametrize the vectors `n` of even and of odd coordinate sum
  let E : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦
    (p.1, p.2.1, p.2.2.1, 2 * p.2.2.2 - p.1 - p.2.1 - p.2.2.1)
  let E' : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦
    (p.1, p.2.1, p.2.2.1, 2 * p.2.2.2 + 1 - p.1 - p.2.1 - p.2.2.1)
  have hE : Injective E := fun p q hpq ↦ by
    simp only [E, Prod.ext_iff] at hpq ⊢
    omega
  have hE' : Injective E' := fun p q hpq ↦ by
    simp only [E', Prod.ext_iff] at hpq ⊢
    omega
  have hc : IsCompl (range E) (range E') := by
    refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall fun n ↦ ?_)⟩
    · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      simp only [E, E', Prod.ext_iff] at hq
      omega
    · obtain ⟨d, hd | hd⟩ := Int.even_or_odd' (n.1 + n.2.1 + n.2.2.1 + n.2.2.2)
      · exact Or.inl ⟨(n.1, n.2.1, n.2.2.1, d), by simp only [E, Prod.ext_iff, true_and]; omega⟩
      · exact Or.inr ⟨(n.1, n.2.1, n.2.2.1, d), by simp only [E', Prod.ext_iff, true_and]; omega⟩
  have hS := h.unique ((hE.hasSum_range_iff.2 (h.summable.comp_injective hE).hasSum).add_isCompl
    hc (hE'.hasSum_range_iff.2 (h.summable.comp_injective hE').hasSum))
  simp only [hS, mul_add]
  -- `n ↦ An` sends `E` to the vectors with integral coordinates, and `E'` to those in `½ + ℤ`
  refine HasSum.add (hasSum_one_add_neg_one_zpow_mul_of_even ?_)
    (hasSum_one_add_neg_one_zpow_mul_of_odd ?_)
  · refine (h.summable.comp_injective hE).hasSum.congr_fun fun p ↦ ?_
    simp only [comp_apply, thetaTermFour_eq, E]
    congr 1
    push_cast
    ring
  · refine (h.summable.comp_injective hE').hasSum.congr_fun fun p ↦ ?_
    simp only [comp_apply, thetaTermFour_eq, E']
    congr 1
    push_cast
    ring

/-! ### Riemann's theta formula -/

/-- *Riemann's theta formula* in Jacobi's form: with $`w' = (w + x + y + z)/2`,
$`x' = (w + x - y - z)/2`, $`y' = (w - x + y - z)/2` and $`z' = (w - x - y + z)/2`,
$`2 \theta_3(w)\theta_3(x)\theta_3(y)\theta_3(z) = \sum_{j=1}^4 \theta_j(w')\theta_j(x')\theta_j(y')\theta_j(z')`,
all at {lean}`τ`, for every {lean}`τ` (Whittaker–Watson §21.22; Mumford, Ch. I §5 (R₁)). -/
theorem two_mul_jacobiThetaThree_mul_eq_sum (w x y z τ : ℂ) :
    2 * jacobiThetaThree w τ * jacobiThetaThree x τ * jacobiThetaThree y τ *
        jacobiThetaThree z τ =
      jacobiThetaOne ((w + x + y + z) / 2) τ * jacobiThetaOne ((w + x - y - z) / 2) τ *
          jacobiThetaOne ((w - x + y - z) / 2) τ * jacobiThetaOne ((w - x - y + z) / 2) τ +
        jacobiThetaTwo ((w + x + y + z) / 2) τ * jacobiThetaTwo ((w + x - y - z) / 2) τ *
          jacobiThetaTwo ((w - x + y - z) / 2) τ * jacobiThetaTwo ((w - x - y + z) / 2) τ +
        jacobiThetaThree ((w + x + y + z) / 2) τ * jacobiThetaThree ((w + x - y - z) / 2) τ *
          jacobiThetaThree ((w - x + y - z) / 2) τ * jacobiThetaThree ((w - x - y + z) / 2) τ +
        jacobiThetaFour ((w + x + y + z) / 2) τ * jacobiThetaFour ((w + x - y - z) / 2) τ *
          jacobiThetaFour ((w - x + y - z) / 2) τ * jacobiThetaFour ((w - x - y + z) / 2) τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ,
      jacobiThetaFour_undef _ hτ]
    ring
  have hL := hasSum_reindex_thetaTermFour (hasSum_thetaTermFour w x y z fun u ↦
    hasSum_thetaTerm_three u hτ)
  set w' := (w + x + y + z) / 2
  set x' := (w + x - y - z) / 2
  set y' := (w - x + y - z) / 2
  set z' := (w - x - y + z) / 2
  have hR := (((hasSum_neg_one_zpow_mul_thetaTermFour w' x' y' z' fun u ↦
    hasSum_thetaTerm_one u hτ).add (hasSum_thetaTermFour w' x' y' z' fun u ↦
      hasSum_thetaTerm_two u hτ)).add (hasSum_thetaTermFour w' x' y' z' fun u ↦
        hasSum_thetaTerm_three u hτ)).add (hasSum_neg_one_zpow_mul_thetaTermFour w' x' y' z'
          fun u ↦ hasSum_thetaTerm_four u hτ)
  have h := hL.unique (hR.congr_fun fun k ↦ by ring)
  -- `hasSum_thetaTerm_one` contributes a factor `I` per variable, and `(I θ₁)⁴ = θ₁⁴` as `I⁴ = 1`
  linear_combination h + jacobiThetaOne w' τ * jacobiThetaOne x' τ * jacobiThetaOne y' τ *
    jacobiThetaOne z' τ * I_pow_four

/-- *Jacobi's quartic identity* $`\theta_3^4(0|\tau) = \theta_2^4(0|\tau) + \theta_4^4(0|\tau)`, for
every {lean}`τ` (Whittaker–Watson §21.2, Corollary; Mumford, Ch. I §5 (J); DLMF 20.7.5). -/
theorem jacobiThetaThree_zero_pow_four (τ : ℂ) :
    jacobiThetaThree 0 τ ^ 4 = jacobiThetaTwo 0 τ ^ 4 + jacobiThetaFour 0 τ ^ 4 := by
  have h := two_mul_jacobiThetaThree_mul_eq_sum 0 0 0 0 τ
  simp only [add_zero, sub_zero, zero_div, jacobiThetaOne_zero] at h
  linear_combination h

/-! ### The quadratic relations -/

/-- The quadratic relation
$`\theta_4^2(z|\tau)\theta_4^2(0|\tau) = \theta_3^2(z|\tau)\theta_3^2(0|\tau) - \theta_2^2(z|\tau)\theta_2^2(0|\tau)`,
for every {lean}`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaFour z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 := by
  have h := two_mul_jacobiThetaThree_mul_eq_sum z z 0 0 τ
  rw [show (z + z + 0 + 0) / 2 = z by ring, show (z + z - 0 - 0) / 2 = z by ring,
    show (z - z + 0 - 0) / 2 = 0 by ring, show (z - z - 0 + 0) / 2 = 0 by ring,
    jacobiThetaOne_zero] at h
  linear_combination -h

/-- The quadratic relation
$`\theta_3^2(z|\tau)\theta_4^2(0|\tau) = \theta_4^2(z|\tau)\theta_3^2(0|\tau) - \theta_1^2(z|\tau)\theta_2^2(0|\tau)`,
for every {lean}`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaThree_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaThree z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 := by
  have h := jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq (z + π / 2) τ
  rw [jacobiThetaFour_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination h

/-- The quadratic relation
$`\theta_1^2(z|\tau)\theta_4^2(0|\tau) = \theta_3^2(z|\tau)\theta_2^2(0|\tau) - \theta_2^2(z|\tau)\theta_3^2(0|\tau)`,
for every {lean}`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaOne z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 := by
  -- the relation for `θ₄²` at `z + πτ/2`, where each function picks up the factor `M(z|τ)⁻¹`
  have h := jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq (z + π * τ / 2) τ
  rw [jacobiThetaFour_add_pi_mul_div_two, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaTwo_add_pi_mul_div_two] at h
  -- `h` is the goal multiplied by `M(z|τ)⁻²`, up to `i² = -1`; cancel that factor
  refine mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (thetaMultiplier_ne_zero z τ))) ?_
  linear_combination -h + (thetaMultiplier z τ)⁻¹ ^ 2 * jacobiThetaOne z τ ^ 2 *
    jacobiThetaFour 0 τ ^ 2 * I_sq

/-- The quadratic relation
$`\theta_2^2(z|\tau)\theta_4^2(0|\tau) = \theta_4^2(z|\tau)\theta_2^2(0|\tau) - \theta_1^2(z|\tau)\theta_3^2(0|\tau)`,
for every {lean}`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaTwo_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaTwo z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 := by
  have h := jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq (z + π / 2) τ
  rw [jacobiThetaOne_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination h

end TauCeti
