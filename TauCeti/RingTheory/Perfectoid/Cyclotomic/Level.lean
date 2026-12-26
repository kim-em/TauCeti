/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic

import TauCeti.RingTheory.WittVector.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite Frobenius products of the cyclotomic period

Let $`S` be a perfect ring of characteristic $`p`, $`\varepsilon \in S`, and let $`\varphi` be the
Witt vector Frobenius of $`W(S)`. From the cyclotomic periods $`\mu = [\varepsilon] - 1` and
$`\xi = \sum_{j < p} [\varepsilon^{1/p}]^j` we form the finite Frobenius products

* $`\xi_r = \prod_{j < r} \varphi^{-j}(\xi)` ({forward}`TauCeti.Perfectoid.xiLevel`), and
* $`\operatorname{xiTilde}_r = \prod_{j < r} \varphi^{j + 1}(\xi)`
  ({forward}`TauCeti.Perfectoid.xiTildeLevel`).

They satisfy $`\xi_{r+1} = \xi_r \cdot \varphi^{-r}(\xi)`,
$`\operatorname{xiTilde}_{r+1} = \operatorname{xiTilde}_r \cdot \varphi^{r+1}(\xi)` and
$`\varphi^r(\xi_r) = \operatorname{xiTilde}_r`, and they are natural in ring homomorphisms between
perfect rings. Iterating the factorization $`\mu = \xi \cdot \varphi^{-1}(\mu)` gives
$`\mu = \xi_r \cdot \varphi^{-r}(\mu)` and $`\varphi^r(\mu) = \operatorname{xiTilde}_r \cdot \mu`,
so that $`\mu` lies in every ideal $`(\xi_r)`, and $`\xi` divides $`\varphi^j(\xi_r)` for $`j < r`.
The zeroth Witt coordinate of $`\mu` is $`\varepsilon - 1`
({name}`TauCeti.Perfectoid.coeff_zero_mu`), so for $`\varepsilon \ne 1` all of these elements are
nonzero.

When $`S = A^\flat` and the sharp of $`\varepsilon^{1 / p}` is a primitive $`p`-th root of unity,
Fontaine's map $`\theta` kills $`\varphi^j(\xi_r)` for $`j < r`; in the setting of
Bhatt–Morrow–Scholze, $`\xi_r` generates the kernel of the finite specialization map $`\theta_r`.

## Main definitions

* {forward}`TauCeti.Perfectoid.xiLevel`: the finite Frobenius product $`\xi_r`.
* {forward}`TauCeti.Perfectoid.xiTildeLevel`: its Frobenius twist
  $`\operatorname{xiTilde}_r = \varphi^r(\xi_r)`.

## Main results

* {forward}`TauCeti.Perfectoid.xiLevel_succ`, {forward}`TauCeti.Perfectoid.xiTildeLevel_succ`: the
  recursions.
* {forward}`TauCeti.Perfectoid.map_xiLevel`, {forward}`TauCeti.Perfectoid.map_xiTildeLevel`: base
  change.
* {forward}`TauCeti.Perfectoid.iterate_frobeniusEquiv_xiLevel`:
  $`\varphi^r(\xi_r) = \operatorname{xiTilde}_r`.
* {forward}`TauCeti.Perfectoid.mu_eq_xiLevel_mul`: $`\mu = \xi_r \cdot \varphi^{-r}(\mu)`.
* {forward}`TauCeti.Perfectoid.iterate_frobeniusEquiv_mu_eq_xiTildeLevel_mul`:
  $`\varphi^r(\mu) = \operatorname{xiTilde}_r \cdot \mu`.
* {forward}`TauCeti.Perfectoid.span_mu_le_span_xiLevel`: $`(\mu) \subseteq (\xi_r)`.
* {forward}`TauCeti.Perfectoid.xi_dvd_iterate_frobeniusEquiv_xiLevel`: $`\xi \mid \varphi^j(\xi_r)`
  for $`j < r`.
* {forward}`TauCeti.Perfectoid.xi_ne_zero`, {forward}`TauCeti.Perfectoid.xiLevel_ne_zero`,
  {forward}`TauCeti.Perfectoid.xiTilde_ne_zero`, {forward}`TauCeti.Perfectoid.xiTildeLevel_ne_zero`:
  for $`\varepsilon \ne 1` the periods are nonzero.
* {forward}`PreTilt.fontaineTheta_iterate_frobeniusEquiv_xiLevel_eq_zero`: $`\theta` kills
  $`\varphi^j(\xi_r)` for $`j < r`.

## References

* Bhatt, Morrow and Scholze, _Integral p-adic Hodge theory_, arXiv:1602.03148v3,
  Lemmas 3.12, 3.13 and 3.23.
-/
public section

namespace TauCeti.Perfectoid

open _root_.WittVector

section Level

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- The finite Frobenius product $`\xi_r = \prod_{j < r} \varphi^{-j}(\xi)`. -/
noncomputable def xiLevel (ε : S) (r : ℕ) : WittVector p S :=
  ∏ j ∈ Finset.range r, ((frobeniusEquiv p S).symm^[j]) (xi p ε)

/-- The Frobenius twist $`\operatorname{xiTilde}_r = \prod_{j < r} \varphi^{j + 1}(\xi)` of the
finite Frobenius product $`\xi_r`. -/
noncomputable def xiTildeLevel (ε : S) (r : ℕ) : WittVector p S :=
  ∏ j ∈ Finset.range r, ((frobeniusEquiv p S)^[j + 1]) (xi p ε)

/-- The defining product of $`\xi_r`. -/
theorem xiLevel_eq (ε : S) (r : ℕ) :
    xiLevel p ε r = ∏ j ∈ Finset.range r, ((frobeniusEquiv p S).symm^[j]) (xi p ε) := (rfl)

/-- The defining product of $`\operatorname{xiTilde}_r`. -/
theorem xiTildeLevel_eq (ε : S) (r : ℕ) :
    xiTildeLevel p ε r = ∏ j ∈ Finset.range r, ((frobeniusEquiv p S)^[j + 1]) (xi p ε) := (rfl)

@[simp]
theorem xiLevel_zero (ε : S) : xiLevel p ε 0 = 1 := by simp [xiLevel]

@[simp]
theorem xiTildeLevel_zero (ε : S) : xiTildeLevel p ε 0 = 1 := by simp [xiTildeLevel]

/-- The recursion $`\xi_{r+1} = \xi_r \cdot \varphi^{-r}(\xi)`. -/
theorem xiLevel_succ (ε : S) (r : ℕ) :
    xiLevel p ε (r + 1) = xiLevel p ε r * ((frobeniusEquiv p S).symm^[r]) (xi p ε) :=
  Finset.prod_range_succ _ r

/-- The recursion
$`\operatorname{xiTilde}_{r+1} = \operatorname{xiTilde}_r \cdot \varphi^{r+1}(\xi)`. -/
theorem xiTildeLevel_succ (ε : S) (r : ℕ) :
    xiTildeLevel p ε (r + 1) = xiTildeLevel p ε r * ((frobeniusEquiv p S)^[r + 1]) (xi p ε) :=
  Finset.prod_range_succ _ r

/-- The first finite product is $`\xi`. -/
@[simp]
theorem xiLevel_one (ε : S) : xiLevel p ε 1 = xi p ε := by simp [xiLevel]

/-- The first twisted product is $`\operatorname{xiTilde} = \varphi(\xi)`. -/
@[simp]
theorem xiTildeLevel_one (ε : S) : xiTildeLevel p ε 1 = xiTilde p ε := by
  simp [xiTildeLevel, xiTilde_eq]

/-- The second finite product is $`\xi \cdot \varphi^{-1}(\xi)`. -/
theorem xiLevel_two (ε : S) :
    xiLevel p ε 2 = xi p ε * (frobeniusEquiv p S).symm (xi p ε) := by
  rw [xiLevel_succ, xiLevel_one, Function.iterate_one]

/-- The second twisted product is $`\operatorname{xiTilde} \cdot \varphi(\operatorname{xiTilde})`:
it uses positive Frobenius powers. -/
theorem xiTildeLevel_two (ε : S) :
    xiTildeLevel p ε 2 = xiTilde p ε * frobeniusEquiv p S (xiTilde p ε) := by
  rw [xiTildeLevel_succ, xiTildeLevel_one, xiTilde_eq, Function.iterate_succ_apply',
    Function.iterate_one]

/-- $`\varphi^{-j}(\xi)` divides $`\xi_r` for every $`j < r`. -/
theorem iterate_frobeniusEquiv_symm_xi_dvd_xiLevel (ε : S) {j r : ℕ} (hj : j < r) :
    ((frobeniusEquiv p S).symm^[j]) (xi p ε) ∣ xiLevel p ε r :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)

/-- $`\xi` divides $`\varphi^j(\xi_r)` for every $`j < r`. -/
theorem xi_dvd_iterate_frobeniusEquiv_xiLevel (ε : S) {j r : ℕ} (hj : j < r) :
    xi p ε ∣ ((frobeniusEquiv p S)^[j]) (xiLevel p ε r) := by
  obtain ⟨c, hc⟩ := iterate_frobeniusEquiv_symm_xi_dvd_xiLevel p ε hj
  refine ⟨((frobeniusEquiv p S)^[j]) c, ?_⟩
  rw [hc, iterate_map_mul,
    Function.LeftInverse.iterate (frobeniusEquiv p S).apply_symm_apply j]

/-- The recursion
$`\operatorname{xiTilde}_{r+1} = \varphi(\operatorname{xiTilde}_r) \cdot \varphi(\xi)`, peeling off
the lowest Frobenius power. -/
theorem xiTildeLevel_succ' (ε : S) (r : ℕ) :
    xiTildeLevel p ε (r + 1) =
      frobeniusEquiv p S (xiTildeLevel p ε r) * frobeniusEquiv p S (xi p ε) := by
  rw [xiTildeLevel, Finset.prod_range_succ', xiTildeLevel, map_prod]
  simp only [Function.iterate_succ_apply', zero_add, Function.iterate_zero, id]

/-- Applying $`\varphi^r` to $`\xi_r` gives $`\operatorname{xiTilde}_r`. -/
theorem iterate_frobeniusEquiv_xiLevel (ε : S) (r : ℕ) :
    ((frobeniusEquiv p S)^[r]) (xiLevel p ε r) = xiTildeLevel p ε r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [xiLevel_succ, iterate_map_mul, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih,
      Function.LeftInverse.iterate (frobeniusEquiv p S).apply_symm_apply r,
      xiTildeLevel_succ']

/-- Iterating $`\mu = \xi \cdot \varphi^{-1}(\mu)` gives $`\mu = \xi_r \cdot \varphi^{-r}(\mu)`. -/
theorem mu_eq_xiLevel_mul (ε : S) (r : ℕ) :
    mu p ε = xiLevel p ε r * ((frobeniusEquiv p S).symm^[r]) (mu p ε) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [xiLevel_succ, mul_assoc, Function.iterate_succ_apply, ← iterate_map_mul,
      ← mu_eq_xi_mul_frobeniusEquiv_symm]
    exact ih

/-- Applying $`\varphi^r` to the factorization of $`\mu` gives
$`\varphi^r(\mu) = \operatorname{xiTilde}_r \cdot \mu`. -/
theorem iterate_frobeniusEquiv_mu_eq_xiTildeLevel_mul (ε : S) (r : ℕ) :
    ((frobeniusEquiv p S)^[r]) (mu p ε) = xiTildeLevel p ε r * mu p ε := by
  conv_lhs => rw [mu_eq_xiLevel_mul p ε r]
  rw [iterate_map_mul, iterate_frobeniusEquiv_xiLevel,
    Function.LeftInverse.iterate (frobeniusEquiv p S).apply_symm_apply r]

/-- The cyclotomic period $`\mu` lies in every ideal $`(\xi_r)`. -/
theorem span_mu_le_span_xiLevel (ε : S) (r : ℕ) :
    Ideal.span {mu p ε} ≤ Ideal.span {xiLevel p ε r} :=
  Ideal.span_singleton_le_span_singleton.mpr ⟨_, mu_eq_xiLevel_mul p ε r⟩

/-- $`\xi` divides $`\xi_r` for every $`r \ge 1`. -/
theorem xi_dvd_xiLevel (ε : S) {r : ℕ} (hr : 1 ≤ r) : xi p ε ∣ xiLevel p ε r := by
  rw [← xiLevel_one p ε]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hr)

/-- {name}`xiTilde` divides $`\operatorname{xiTilde}_r` for every $`r \ge 1`. -/
theorem xiTilde_dvd_xiTildeLevel (ε : S) {r : ℕ} (hr : 1 ≤ r) :
    xiTilde p ε ∣ xiTildeLevel p ε r := by
  rw [← xiTildeLevel_one p ε]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hr)

end Level

section Naturality

variable (p : ℕ) [Fact p.Prime] {S T : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [CommRing T] [CharP T p] [PerfectRing T p]

/-- Base change of $`\xi_r` between perfect rings replaces {lean}`ε` by its image. -/
@[simp]
theorem map_xiLevel (f : S →+* T) (ε : S) (r : ℕ) :
    WittVector.map f (xiLevel p ε r) = xiLevel p (f ε) r := by
  rw [xiLevel_eq, xiLevel_eq, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [((semiconj_map_frobeniusEquiv_symm (p := p) f).iterate_right j).eq, map_xi]

/-- Base change of $`\operatorname{xiTilde}_r` between perfect rings replaces {lean}`ε` by its
image. -/
@[simp]
theorem map_xiTildeLevel (f : S →+* T) (ε : S) (r : ℕ) :
    WittVector.map f (xiTildeLevel p ε r) = xiTildeLevel p (f ε) r := by
  rw [xiTildeLevel_eq, xiTildeLevel_eq, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [((semiconj_map_frobeniusEquiv (p := p) f).iterate_right (j + 1)).eq, map_xi]

end Naturality

section Nonzero

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] {ε : S}

/-- For $`\varepsilon \ne 1`, the zeroth Witt coordinate of every $`\xi_r` is nonzero: it divides
that of $`\mu`. -/
theorem coeff_zero_xiLevel_ne_zero (hε : ε ≠ 1) (r : ℕ) : (xiLevel p ε r).coeff 0 ≠ 0 :=
  fun h ↦ coeff_zero_mu_ne_zero p hε (by rw [mu_eq_xiLevel_mul p ε r, mul_coeff_zero, h, zero_mul])

/-- For $`\varepsilon \ne 1`, the zeroth Witt coordinate of $`\xi` is nonzero. -/
theorem coeff_zero_xi_ne_zero (hε : ε ≠ 1) : (xi p ε).coeff 0 ≠ 0 := by
  simpa using coeff_zero_xiLevel_ne_zero p hε 1

/-- For $`\varepsilon \ne 1`, every finite product $`\xi_r` is nonzero. -/
theorem xiLevel_ne_zero (hε : ε ≠ 1) (r : ℕ) : xiLevel p ε r ≠ 0 :=
  fun h ↦ coeff_zero_xiLevel_ne_zero p hε r (by rw [h, zero_coeff])

/-- For $`\varepsilon \ne 1`, $`\xi` is nonzero. -/
theorem xi_ne_zero (hε : ε ≠ 1) : xi p ε ≠ 0 := by
  simpa using xiLevel_ne_zero p hε 1

/-- For $`\varepsilon \ne 1`, every twisted product $`\operatorname{xiTilde}_r` is nonzero:
$`\varphi^r(\mu) = \operatorname{xiTilde}_r \cdot \mu` and $`\varphi` is injective. -/
theorem xiTildeLevel_ne_zero (hε : ε ≠ 1) (r : ℕ) : xiTildeLevel p ε r ≠ 0 := by
  intro h
  have h0 := iterate_frobeniusEquiv_mu_eq_xiTildeLevel_mul p ε r
  rw [h, zero_mul, ← iterate_map_zero (frobeniusEquiv p S) r] at h0
  exact mu_ne_zero p hε ((frobeniusEquiv p S).injective.iterate r h0)

/-- For $`\varepsilon \ne 1`, {name}`xiTilde` is nonzero. -/
theorem xiTilde_ne_zero (hε : ε ≠ 1) : xiTilde p ε ≠ 0 := by
  simpa using xiTildeLevel_ne_zero p hε 1

end Nonzero

end TauCeti.Perfectoid

namespace PreTilt

open TauCeti.Perfectoid _root_.WittVector

section FontaineValues

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- If Fontaine's map kills $`\xi`, then it kills $`\varphi^j(\xi_r)` for every $`j < r`. -/
theorem fontaineTheta_iterate_frobeniusEquiv_xiLevel_eq_zero (ε : PreTilt A p)
    (hξ : fontaineTheta A p (xi p ε) = 0) {j r : ℕ} (hj : j < r) :
    fontaineTheta A p (((frobeniusEquiv p (PreTilt A p))^[j]) (xiLevel p ε r)) = 0 := by
  obtain ⟨c, hc⟩ := xi_dvd_iterate_frobeniusEquiv_xiLevel p ε hj
  rw [hc, map_mul, hξ, zero_mul]

end FontaineValues

end PreTilt
