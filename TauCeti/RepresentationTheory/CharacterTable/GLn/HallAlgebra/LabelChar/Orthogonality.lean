/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Twist
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic

import TauCeti.Algebra.Polynomial.Coeff.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint action and orthonormality for Green's class functions $`\Xi_c`

Let $`k` be a finite field, $`K` a field extension of $`k`, and
$`T : \operatorname{MulChar}(K, \mathbb{C})` a multiplicative character. This file proves the
multiplication-adjoint and orthogonality properties of Green's class functions $`\Xi_c`, that is
{name}`TauCeti.HallAlgebra.labelChar` applied to $`T` and $`c`, in {name}`TauCeti.HallAlgebra` over
$`k`:

* {forward}`TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_eq_zero`: for irreducible $`P` with
  $`P(0) \ne 0` and a root in $`K`, and $`T` injective on the $`(|k|^{\deg P} - 1)`-th roots of
  unity, if $`\neg P \mid c` and $`c(0) \ne 0`, then $`\partial_{\deg P, \tau_P} \Xi_c = 0`.
* {forward}`TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_pow_mul`: under the same hypotheses,
  $`\partial_{\deg P, \tau_P} \Xi_{P^{m + 1} c} = (m + 1 : \mathbb{C}) \cdot \Xi_{P^m c}` for every
  $`m : \mathbb{N}`.
* {forward}`TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_mul`: the $`m = 0` specialization,
  $`\partial_{\deg P, \tau_P} \Xi_{P c} = \Xi_c`.
* {forward}`TauCeti.HallAlgebra.mulAdjoint_rankPart_detChar_labelChar_eq_zero`: for a nonzero
  $`a \in k`, $`T` injective on the $`(|k| - 1)`-th roots of unity, and a character
  $`\chi : \operatorname{MulChar}(k, \mathbb{C})` agreeing with {name}`MulChar.thetaChar` applied to
  $`T`, $`|k| - 1` and $`\operatorname{algebraMap}_{k, K}(a)` on $`k`, if $`c(a) \ne 0` and
  $`c(0) \ne 0`, then $`\partial_{1, (\operatorname{detChar} \chi)|_1} \Xi_c = 0`.
* {forward}`TauCeti.HallAlgebra.rankInner_labelChar_mul_constOne`: if for every irreducible factor
  $`P` of $`c`, $`T` is injective on the $`(|k|^{\deg P} - 1)`-th roots of unity and $`P` has a root
  in $`K`, and $`c(0) \ne 0`, $`c(1) \ne 0`, then
  $`\langle\Xi_c, A * 𝟙\rangle_r = \langle\Xi_c, A\rangle_r` for every $`r : \mathbb{N}` and
  $`A` in {name}`TauCeti.HallAlgebra` $`k`.
* {forward}`TauCeti.HallAlgebra.rankInner_labelChar_eq_ite_normalize`,
  {forward}`TauCeti.HallAlgebra.rankInner_labelChar`: *orthonormality of $`\Xi_c`* — if for every
  irreducible factor $`P` of $`c`, $`T` is injective on the $`(|k|^{\deg P} - 1)`-th roots of unity
  and $`P` has a root in $`K`, $`c, c' \in k[X]` have nonzero constant terms, and $`c` is
  squarefree, then $`\langle\Xi_c, \Xi_{c'}\rangle_{\deg c}` is $`1` if
  $`\operatorname{normalize}(c) = \operatorname{normalize}(c')` (or $`c = c'` when $`c, c'` are
  monic) and $`0` otherwise.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from the file src/Lib/LocalGL/Green/LabelCharacters.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): the source's skew
  version of {forward}`TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_eq_zero`, the source's skew
  version of {forward}`TauCeti.HallAlgebra.mulAdjoint_rankPart_detChar_labelChar_eq_zero`, the
  source's version of {forward}`TauCeti.HallAlgebra.rankInner_labelChar_mul_constOne`, and the
  source's version of {forward}`TauCeti.HallAlgebra.rankInner_labelChar`, generalized by dropping
  unnecessary {name (full := Polynomial.Monic)}`Monic`, {name}`Squarefree`, {name}`IsAlgClosed`, and
  equal-degree hypotheses where they are not used.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace TauCeti.HallAlgebra

open TauCeti.SimilarityClass

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {K : Type*} [Field K] [Algebra k K]
  (T : MulChar K ℂ)

/-- If {lean}`P` is an irreducible polynomial with $`P(0) \ne 0` and a root in {lean}`K`, {lean}`T`
is injective on $`\{x \mid x^{|k|^{\deg P} - 1} = 1\}`, and {lean}`c` has nonzero constant term and
is not divisible by {lean}`P`, then the multiplication adjoint $`\partial_{\deg P, \tau_P}` kills
$`\Xi_c`. -/
theorem mulAdjoint_greenTau_labelChar_eq_zero {P c : k[X]}
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hPK : ∃ x : K, aeval x P = 0) (hc0 : c.coeff 0 ≠ 0) (hnd : ¬ P ∣ c) :
    mulAdjoint P.natDegree (greenTau T P) (labelChar T c) = 0 := by
  rw [labelChar_apply_of_ne_zero T (ne_zero_of_coeff_ne_zero hc0)]
  -- `labelChar_apply_of_ne_zero` uses `Classical.propDecidable` inside `normalizedFactors c`,
  -- whereas the ambient section supplies `[DecidableEq k]`.
  convert mulAdjoint_greenTau_prod_eq_zero hT hP hP0 hPK (s := normalizedFactors c) fun Q hQ ↦ ?_
  have hQdvd : Q ∣ c := dvd_of_mem_normalizedFactors hQ
  exact ⟨irreducible_of_normalized_factor Q hQ, coeff_zero_ne_zero_of_dvd hQdvd hc0,
    fun h ↦ hnd ((normalize_eq_normalize_iff.mp h).left.trans hQdvd)⟩

/-- If {lean}`P` is an irreducible polynomial with $`P(0) \ne 0` and a root in {lean}`K`, {lean}`T`
is injective on $`\{x \mid x^{|k|^{\deg P} - 1} = 1\}`, and {lean}`c` has nonzero constant term and
is not divisible by {lean}`P`, then
$`\partial_{\deg P, \tau_P} \Xi_{P^{m + 1} c} = (m + 1 : \mathbb{C}) \cdot \Xi_{P^m c}` for every
$`m : \mathbb{N}`. -/
theorem mulAdjoint_greenTau_labelChar_pow_mul {P c : k[X]}
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hPK : ∃ x : K, aeval x P = 0) (hc0 : c.coeff 0 ≠ 0) (hnd : ¬ P ∣ c) (m : ℕ) :
    mulAdjoint P.natDegree (greenTau T P) (labelChar T (P ^ (m + 1) * c)) =
      (m + 1 : ℂ) • labelChar T (P ^ m * c) := by
  have h_self : rankInner P.natDegree (greenTau T P) (greenTau T P) = 1 := by
    rw [rankInner_greenTau_eq_ite_normalize hT hP hP0 hPK hP hP0, ite_eq_left rfl]
  let D := mulAdjointDerivation ((isCuspidal_greenTau T P).rankPart _) hP.natDegree_pos.ne'
  rw [map_mul, map_pow, labelChar_eq_greenTau T hP,
    ← mulAdjointDerivation_apply ((isCuspidal_greenTau T P).rankPart _) hP.natDegree_pos.ne',
    D.leibniz, D.leibniz_pow]
  simp only [D, mulAdjointDerivation_apply,
    mulAdjoint_greenTau_labelChar_eq_zero T hT hP hP0 hPK hc0 hnd,
    mulAdjoint_of_isCuspidal (isCuspidal_greenTau T P) hP.natDegree_pos.ne', h_self, smul_eq_mul,
    mul_zero, zero_add, one_smul, mul_one, Nat.add_sub_cancel, map_mul, map_pow,
    labelChar_eq_greenTau T hP, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one,
    smul_mul_assoc, mul_comm (labelChar T c)]

/-- If {lean}`P` is an irreducible polynomial with $`P(0) \ne 0` and a root in {lean}`K`, {lean}`T`
is injective on $`\{x \mid x^{|k|^{\deg P} - 1} = 1\}`, and {lean}`c` has nonzero constant term and
is not divisible by {lean}`P`, then $`\partial_{\deg P, \tau_P} \Xi_{P c} = \Xi_c`. -/
theorem mulAdjoint_greenTau_labelChar_mul {P c : k[X]}
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hPK : ∃ x : K, aeval x P = 0) (hc0 : c.coeff 0 ≠ 0) (hnd : ¬ P ∣ c) :
    mulAdjoint P.natDegree (greenTau T P) (labelChar T (P * c)) = labelChar T c := by
  simpa using mulAdjoint_greenTau_labelChar_pow_mul T hT hP hP0 hPK hc0 hnd 0

/-- If $`a \ne 0` is not a root of {lean}`c` (with $`c(0) \ne 0`), {lean}`T` is injective on
$`\{x \mid x^{|k| - 1} = 1\}`, and {lean}`χ : MulChar k ℂ` agrees with {name}`MulChar.thetaChar`
applied to $`T`, $`|k| - 1` and $`\operatorname{algebraMap}_{k, K}(a)` on {lean}`k`, then
$`\partial_{1, (\operatorname{detChar} \chi)|_1} \Xi_c = 0`. -/
theorem mulAdjoint_rankPart_detChar_labelChar_eq_zero {a : k} (ha : a ≠ 0) (χ : MulChar k ℂ)
    (hχ : ∀ x : k, χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K x))
    (hT : Set.InjOn T {x | x ^ (Nat.card k - 1) = 1})
    {c : k[X]} (hc0 : c.coeff 0 ≠ 0) (h_eval : c.eval a ≠ 0) :
    mulAdjoint 1 (rankPart 1 χ.detChar) (labelChar T c) = 0 := by
  rw [← MulChar.greenTau_X_sub_C T a χ hχ, ← natDegree_X_sub_C a]
  exact mulAdjoint_greenTau_labelChar_eq_zero T (by simpa using hT) (irreducible_X_sub_C a)
    (by simp [ha]) ⟨algebraMap k K a, by simp⟩ hc0 (mt dvd_iff_isRoot.mp h_eval)

/-- If $`c \in k[X]` has $`c(0) \ne 0`, $`c(1) \ne 0`, and for every irreducible factor $`P` of
{lean}`c`, {lean}`T` is injective on $`\{x \mid x^{|k|^{\deg P} - 1} = 1\}` and $`P` has a root in
{lean}`K` (for instance, {lean}`T` is injective on $`K^x` and {lean}`K` is algebraically closed),
then $`\langle\Xi_c, A * 𝟙\rangle_r = \langle\Xi_c, A\rangle_r` for every $`r : \mathbb{N}` and
$`A` in {name}`TauCeti.HallAlgebra` $`k`. -/
theorem rankInner_labelChar_mul_constOne {c : k[X]}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hc0 : c.coeff 0 ≠ 0) (hc1 : c.eval 1 ≠ 0)
    (hcK : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0) (r : ℕ)
    (A : HallAlgebra k) :
    rankInner r (labelChar T c) (A * constOne) = rankInner r (labelChar T c) A := by
  have hc : c ≠ 0 := ne_zero_of_coeff_ne_zero hc0
  rw [labelChar_apply_of_ne_zero T hc]
  -- `labelChar_apply_of_ne_zero` uses `Classical.propDecidable` inside `normalizedFactors c`,
  -- whereas the ambient section supplies `[DecidableEq k]`.
  convert rankInner_prod_greenTau_mul_constOne T
    (fun P hP ↦ hT P (irreducible_of_normalized_factor P hP) (dvd_of_mem_normalizedFactors hP))
    (fun P hP ↦ irreducible_of_normalized_factor P hP)
    (fun P hP ↦ coeff_zero_ne_zero_of_dvd (dvd_of_mem_normalizedFactors hP) hc0)
    (fun P hP h1 ↦ by
      obtain ⟨q, hq⟩ := dvd_of_mem_normalizedFactors hP
      exact hc1 (by simp [hq, h1]))
    (fun P hP ↦ hcK P (irreducible_of_normalized_factor P hP) (dvd_of_mem_normalizedFactors hP))
    r A

/-- *Orthonormality of Green's class functions $`\Xi_c`.* Let $`c, c' \in k[X]` be monic polynomials
with nonzero constant terms, and assume {lean}`c` is squarefree and for every irreducible factor
$`P` of {lean}`c`, {lean}`T` is injective on $`\{x \mid x^{|k|^{\deg P} - 1} = 1\}` and $`P` has a
root in {lean}`K`. Then $`\langle\Xi_c, \Xi_{c'}\rangle_{\deg c} = 1` if $`c = c'` and $`0`
otherwise. -/
theorem rankInner_labelChar {c c' : k[X]}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hc_monic : c.Monic) (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hcK : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0)
    (hc'_monic : c'.Monic) (hc'0 : c'.coeff 0 ≠ 0) :
    rankInner c.natDegree (labelChar T c) (labelChar T c') = if c = c' then 1 else 0 := by
  induction h_deg : c.natDegree using Nat.strong_induction_on generalizing c c' with
  | ind n ih =>
    by_cases hn : n = 0
    · obtain rfl : c = 1 := hc_monic.natDegree_eq_zero.mp (h_deg.trans hn)
      rcases eq_or_ne c' 1 with rfl | hc'1
      · simp [hn, rankInner_zero _ _ (by simp : (ofEnd (0 : Module.End k (Fin 0 → k))).dim = 0)]
      · rw [hn, map_one, ite_eq_right (Ne.symm hc'1)]
        exact rankInner_eq_zero_of_right _ fun x hx ↦ labelChar_eq_zero_of_dim_ne T c'
          (hx.trans_ne (Ne.symm (mt hc'_monic.natDegree_eq_zero.mp hc'1)))
    · -- Inductive step: peel off a monic irreducible factor `P` of `c = P * d`.
      obtain ⟨P, hP_mem⟩ := Multiset.exists_mem_of_ne_zero <| (normalizedFactors_eq_zero_iff
        hc_monic.ne_zero).not.mpr fun hu ↦ hn (h_deg.symm.trans (natDegree_eq_zero_of_isUnit hu))
      have hP := irreducible_of_normalized_factor P hP_mem
      have hPm := normalize_normalized_factor P hP_mem ▸ monic_normalize hP.ne_zero
      obtain ⟨d, rfl⟩ := dvd_of_mem_normalizedFactors hP_mem
      have hd_monic := hPm.of_mul_monic_left hc_monic
      have hP0 := coeff_zero_ne_zero_of_dvd (dvd_mul_right P d) hc0
      have hTP := hT P hP (dvd_mul_right P d)
      -- Transfer `τ_P = Ξ_P` to the right via `∂_{deg P, τ_P}` and split on `P ∣ c'`.
      rw [← h_deg, hPm.natDegree_mul hd_monic, map_mul, labelChar_eq_greenTau T hP,
        rankInner_mul_eq_rankInner_mulAdjoint _ (fun _ hx ↦ greenTau_eq_zero_of_dim_ne T P hx)]
      by_cases hPdvd : P ∣ c'
      · obtain ⟨e, d', hnd', rfl⟩ := WfDvdMonoid.max_power_factor hc'_monic.ne_zero hP
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := e) (by rintro rfl; simp_all)
        have h_ih : rankInner d.natDegree (labelChar T d) (labelChar T (P ^ m * d')) =
            if d = P ^ m * d' then 1 else 0 := ih d.natDegree
          (by have := hPm.natDegree_mul hd_monic; have := hP.natDegree_pos; omega)
          (fun Q hQ hQd ↦ hT Q hQ (hQd.mul_left P)) hd_monic hc_sq.of_mul_right
          (coeff_zero_ne_zero_of_dvd (dvd_mul_left d P) hc0) (fun Q hQ hQd ↦ hcK Q hQ
            (hQd.mul_left P)) ((hPm.pow m).mul ((hPm.pow _).of_mul_monic_left hc'_monic))
          (coeff_zero_ne_zero_of_dvd (mul_dvd_mul_right (pow_dvd_pow P m.le_succ) d') hc'0) rfl
        rw [mulAdjoint_greenTau_labelChar_pow_mul T hTP hP hP0 (hcK P hP (dvd_mul_right P d))
          (coeff_zero_ne_zero_of_dvd (dvd_mul_left d' _) hc'0) hnd' m, rankInner_smul_right, h_ih]
        cases m with
        | zero => simp [hP.ne_zero]
        | succ m =>
          have hne : d ≠ P ^ (m + 1) * d' := fun h ↦
            hP.isRelPrime_iff_not_dvd.mp (squarefree_mul_iff.mp hc_sq).left
              (h ▸ dvd_mul_of_dvd_left (dvd_pow_self P (Nat.succ_ne_zero m)) d')
          rw [ite_eq_right hne, mul_zero, ite_eq_right fun h ↦
            hne (mul_left_cancel₀ hP.ne_zero (by simpa [pow_succ', mul_assoc] using h))]
      · -- `¬ P ∣ c'`: `∂_{deg P, τ_P} Ξ_{c'} = 0` and `P * d ≠ c'`.
        rw [mulAdjoint_greenTau_labelChar_eq_zero T hTP hP hP0 (hcK P hP (dvd_mul_right P d))
          hc'0 hPdvd, ite_eq_right fun h : P * d = c' ↦ hPdvd (h ▸ dvd_mul_right P d),
          rankInner_eq_zero_of_right _ fun _ _ ↦ zero_apply _]
/-- *Orthonormality of Green's class functions $`\Xi_c` up to associates.* Let $`c, c' \in k[X]`
have nonzero constant terms, and assume {lean}`c` is squarefree and for every irreducible factor
$`P` of {lean}`c`, {lean}`T` is injective on $`\{x \mid x^{|k|^{\deg P} - 1} = 1\}` and $`P` has a
root in {lean}`K`. Then $`\langle\Xi_c, \Xi_{c'}\rangle_{\deg c} = 1` if
{lean}`normalize c = normalize c'` and $`0` otherwise. -/
theorem rankInner_labelChar_eq_ite_normalize {c c' : k[X]}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hcK : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0)
    (hc'0 : c'.coeff 0 ≠ 0) :
    rankInner c.natDegree (labelChar T c) (labelChar T c') =
      if normalize c = normalize c' then 1 else 0 := by
  have hc : c ≠ 0 := ne_zero_of_coeff_ne_zero hc0
  have hc' : c' ≠ 0 := ne_zero_of_coeff_ne_zero hc'0
  rw [← natDegree_normalize (p := c), ← labelChar_normalize T c, ← labelChar_normalize T c']
  exact rankInner_labelChar T
    (fun P hP hPd ↦ hT P hP (hPd.trans (associated_normalize c).symm.dvd)) (monic_normalize hc)
    (fun x hx ↦ hc_sq x (hx.trans (associated_normalize c).symm.dvd))
    (coeff_zero_ne_zero_of_dvd (associated_normalize c).symm.dvd hc0)
    (fun P hP hPd ↦ hcK P hP (hPd.trans (associated_normalize c).symm.dvd))
    (monic_normalize hc') (coeff_zero_ne_zero_of_dvd (associated_normalize c').symm.dvd hc'0)

end TauCeti.HallAlgebra
