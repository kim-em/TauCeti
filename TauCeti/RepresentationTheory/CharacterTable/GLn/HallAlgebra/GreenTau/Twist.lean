/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.RingTheory.Polynomial.ScaleRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant twisting and rank-one evaluation of Green's cuspidal functions $`\tau_P`

Let $`k` be a finite field, $`K` a field extension of $`k`, and
$`T : \operatorname{MulChar}(K, \mathbb{C})` a multiplicative character. This file relates
{name}`TauCeti.HallAlgebra.greenTau` to {name}`MulChar.detChar` and {name}`MulChar.detTwist`:

* {forward}`MulChar.greenTau_X_sub_C`: in degree $`1`, $`\tau_{X - a}` equals the rank-$`1` part of
  $`\operatorname{detChar}(\chi)` whenever $`\chi : \operatorname{MulChar}(k, \mathbb{C})` agrees
  with $`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(k, K, a))` on $`k`.
* {forward}`MulChar.rankPart_greenCuspidal_thetaChar_mul`: in any rank $`n`, multiplying an
  $`(|k|^n - 1)`-th root of unity $`y \in K` by a unit $`a : k^x` twists the rank-$`n` part of
  $`\operatorname{greenCuspidal}(K, \operatorname{thetaChar}(T, |k|^n - 1, y))` by
  $`\operatorname{detTwist}(\chi)`.
* {forward}`MulChar.greenTau_scaleRoots` and {forward}`MulChar.toClassFunction_greenTau_scaleRoots`:
  for an irreducible $`P \in k[X]` with $`\operatorname{coeff}(P, 0) \ne 0` that has a root in $`K`
  and $`a : k^x`, $`\tau_{\operatorname{scaleRoots}(P, a)} = \operatorname{detTwist}(\chi)(\tau_P)`,
  so on $`\operatorname{GL}_n(k)` scaling the roots of $`P` multiplies $`\tau_P` pointwise by
  $`\chi \circ \det`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from the source file Lib/LocalGL/Green/LabelCharacters.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): the source's
  lemma for the linear factor $`X - C(a)` and the irreducible-factor step of the source's
  determinant-twist lemma for label characters, formulated directly for
  {name}`TauCeti.HallAlgebra.greenTau` and {name}`MulChar.detTwist`.
-/

public section

open Polynomial TauCeti.HallAlgebra TauCeti.SimilarityClass

namespace MulChar

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

/-- In degree $`1`, Green's cuspidal function $`\tau_{X - a}` equals the rank-$`1` part of
{lean}`χ.detChar` for any multiplicative character {lean}`χ : MulChar k ℂ` agreeing with
$`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(k, K, a))` on {lean}`k`. -/
theorem greenTau_X_sub_C (T : MulChar K ℂ) (a : k) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K x)) :
    greenTau T (X - C a) = rankPart 1 χ.detChar := by
  rw [greenTau_eq T (irreducible_X_sub_C a) (by simp : aeval (algebraMap k K a) (X - C a) = 0),
    natDegree_X_sub_C, pow_one, pow_one]
  refine ext_ofEnd fun m g ↦ ?_
  rcases ne_or_eq m 1 with hm | rfl
  · simp [rankPart_apply, dim_ofEnd, hm]
  · simp only [neg_smul, one_smul, TauCeti.HallAlgebra.neg_apply, rankPart_apply, dim_ofEnd,
      Module.finrank_fin_fun, ↓reduceIte]
    have h1 := mul_apply_eq_zero_of_dim_lt
      (F := greenCuspidal (k := k) K (T.thetaChar (Nat.card k - 1) (algebraMap k K a)))
      (H := 1 - constOne)
      (fun c hc ↦ greenCuspidal_eq_zero_of_dim_eq_zero K _ (Nat.lt_one_iff.mp hc))
      (fun c hc ↦ by simpa using one_sub_constOne_pow_apply_eq_zero 1 c hc)
      (ofEnd g) (by simp [dim_ofEnd])
    simp only [mul_sub, mul_one, greenCuspidal_mul_constOne, sub_neg_eq_add,
      TauCeti.HallAlgebra.add_apply, add_eq_zero_iff_eq_neg] at h1
    have hdeg : (g.charpoly.map (algebraMap k K)).natDegree = 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective,
        g.charpoly_natDegree, Module.finrank_fin_fun]
    have hsplits : (g.charpoly.map (algebraMap k K)).Splits :=
      Polynomial.Splits.of_natDegree_le_one hdeg.le
    have hcard : (g.charpoly.aroots K).card = 1 := by
      rw [aroots_def, Polynomial.splits_iff_card_roots.mp hsplits, hdeg]
    obtain ⟨μ, hμ⟩ := Multiset.card_eq_one.mp hcard
    have hdet : algebraMap k K (LinearMap.det g) = μ := by
      rw [g.algebraMap_det_eq_prod_aroots_charpoly hsplits, hμ, Multiset.prod_singleton]
    rw [h1, neg_neg, eigenvalueSum_ofEnd, hμ, Multiset.map_singleton,
      Multiset.sum_singleton, detChar_ofEnd, hχ, hdet]

/-- In any rank {lean}`n`, multiplying an $`(|k|^n - 1)`-th root of unity $`y \in K` by a unit
$`a : k^x` twists the rank-{lean}`n` part of
$`\operatorname{greenCuspidal}(K, \operatorname{thetaChar}(T, |k|^n - 1, y))` by {lean}`χ.detTwist`,
where {lean}`χ` agrees with
$`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(k, K, a))` on {lean}`k`. -/
theorem rankPart_greenCuspidal_thetaChar_mul (T : MulChar K ℂ) (n : ℕ) (a : kˣ) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a : k)) (algebraMap k K x))
    {y : K} (hy : y ^ (Nat.card k ^ n - 1) = 1) :
    rankPart n (greenCuspidal (k := k) K
      (T.thetaChar (Nat.card k ^ n - 1) (algebraMap k K (a : k) * y))) =
      χ.detTwist (rankPart n (greenCuspidal (k := k) K (T.thetaChar (Nat.card k ^ n - 1) y))) := by
  have := Fintype.ofFinite k
  rw [detTwist_rankPart]
  rcases eq_or_ne n 0 with rfl | hn
  · ext c
    by_cases hc : c.dim = 0 <;>
      simp [rankPart_apply, hc, greenCuspidal_eq_zero_of_dim_eq_zero]
  refine ext_ofEnd fun m f ↦ ?_
  rcases ne_or_eq m n with hm | rfl
  · simp [rankPart_apply, dim_ofEnd, hm]
  · simp only [rankPart_apply, dim_ofEnd, Module.finrank_fin_fun, ↓reduceIte, detTwist_apply]
    refine greenCuspidal_ofEnd_eq_mul fun z h_aroots hz_fix ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hq : 2 ≤ Nat.card k := Finite.one_lt_card
      have hqd_sub : Nat.card k ^ m - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn hq)
      have hz_pow : z ^ (Nat.card k ^ m - 1) = 1 :=
        TauCeti.pow_sub_one_eq_one_of_pow_eq_self hz0 (by
          simpa [Module.finrank_fin_fun, Nat.card_eq_fintype_card] using hz_fix)
      have ha_pow : (algebraMap k K (a : k)) ^ (Nat.card k - 1) = 1 := by
        rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one _ a.ne_zero,
          map_one]
      have ha_pow_m : (algebraMap k K (a : k)) ^ (Nat.card k ^ m - 1) = 1 := by
        obtain ⟨c, hc⟩ := Nat.sub_one_dvd_pow_sub_one (Nat.card k) m
        rw [hc, pow_mul, ha_pow, one_pow]
      have hsplits : (f.charpoly.map (algebraMap k K)).Splits := by
        rw [Polynomial.splits_iff_card_roots, ← aroots_def, h_aroots,
          Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective,
          LinearMap.charpoly_natDegree]
        simp
      have hdet : algebraMap k K (LinearMap.det f) = z ^ ∑ i ∈ Finset.range m, Nat.card k ^ i := by
        rw [f.algebraMap_det_eq_prod_aroots_charpoly hsplits, h_aroots]
        simp [← Finset.range_val, Finset.prod_pow_eq_pow_sum, Nat.card_eq_fintype_card]
      rw [T.thetaChar_mul hqd_sub ha_pow_m hy hz_pow, detChar_ofEnd, hχ, hdet]
      simpa only [pow_one] using congrArg (· * T.thetaChar (Nat.card k ^ m - 1) y z)
        (T.thetaChar_eq_apply_norm_pow hq hn 1 ha_pow hz_pow)

/-- Scaling the roots of an irreducible polynomial $`P \in k[X]` with {lean}`P.coeff 0 ≠ 0` that has
a root in {lean}`K` by a unit $`a : k^x` twists Green's cuspidal function $`\tau_P` by
{lean}`χ.detTwist`, where {lean}`χ : MulChar k ℂ` agrees with
$`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(k, K, a))` on {lean}`k`. -/
theorem greenTau_scaleRoots (T : MulChar K ℂ) (a : kˣ) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a : k)) (algebraMap k K x))
    {P : k[X]} (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0) (hPK : ∃ x : K, aeval x P = 0) :
    greenTau T (P.scaleRoots (a : k)) = χ.detTwist (greenTau T P) := by
  obtain ⟨y, hy⟩ := hPK
  have hy_scaled : aeval (algebraMap k K (a : k) * y) (P.scaleRoots (a : k)) = 0 := by
    rw [aeval_def, scaleRoots_eval₂_mul, ← aeval_def, hy, mul_zero]
  have hy_pow : y ^ (Nat.card k ^ P.natDegree - 1) = 1 :=
    hP.pow_card_pow_natDegree_sub_one_eq_one hy hP0
  rw [greenTau_eq T hP hy, greenTau_eq T (hP.scaleRoots a.isUnit) hy_scaled, natDegree_scaleRoots,
    map_smul, T.rankPart_greenCuspidal_thetaChar_mul P.natDegree a χ hχ hy_pow]

/-- For an irreducible polynomial $`P \in k[X]` with {lean}`P.coeff 0 ≠ 0` and a root in {lean}`K`,
a unit $`a : k^x`, and {lean}`χ : MulChar k ℂ` agreeing with
$`\operatorname{thetaChar}(T, |k| - 1, \operatorname{algebraMap}(k, K, a))` on {lean}`k`, the value
of $`\tau_{\operatorname{scaleRoots}(P, a)}` at $`g \in \operatorname{GL}_n(k)` is
$`\chi(\det g) \cdot \tau_P(g)`. -/
theorem toClassFunction_greenTau_scaleRoots (T : MulChar K ℂ) (a : kˣ) (χ : MulChar k ℂ)
    (hχ : ∀ x : k,
      χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a : k)) (algebraMap k K x))
    {P : k[X]} (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0) (hPK : ∃ x : K, aeval x P = 0)
    {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    ((greenTau T (P.scaleRoots (a : k))).toClassFunction n).val g =
      χ (g : Matrix n n k).det * ((greenTau T P).toClassFunction n).val g := by
  rw [T.greenTau_scaleRoots a χ hχ hP hP0 hPK, toClassFunction_detTwist]

end MulChar
