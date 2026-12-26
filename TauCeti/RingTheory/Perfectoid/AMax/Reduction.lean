/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# $`A_{\max}` modulo $`p`, and regularity of $`\xi` in $`A_{\max}` and $`B^+_{\max}`

Let $`S` be a perfect ring of characteristic $`p`, $`\varepsilon : S`, and suppose that
$`\xi = xi p \varepsilon` is regular modulo $`p` in $`W(S)`. Then $`A_{\max} / p` is the polynomial
ring over $`W(S) / (p, \xi)` in the variable $`\xi / p`: the ring homomorphism
{forward (full := TauCeti.Perfectoid.AMax.reductionModP)}`AMax.reductionModP` from $`A_{\max}` to
$`(W(S) / (p, \xi))[X]` sends $`P(\xi / p)` to the reduction of $`P`, is surjective
and has kernel $`p A_{\max}`, so it induces a ring isomorphism
$`A_{\max} / p \simeq_{+*} (W(S) / (p, \xi))[X]`. Since monic polynomials are regular in a
polynomial ring, $`p^m \mid F(\xi / p) y` implies $`p^m \mid y` for monic $`F`, and $`F(\xi / p)` is
a nonzerodivisor of the $`p`-torsion-free, $`p`-adically separated ring $`A_{\max}`. In particular
$`\xi / p` and $`\xi` are nonzerodivisors of $`A_{\max}`, and $`\xi` is a nonzerodivisor of
$`B^+_{\max} = A_{\max}[1/p]`.

Comparing root multiplicities in the polynomial ring $`(W(S) / (p, \xi))[X]` then shows that
$`B^+_{\max}` is $`(\xi - p a)`-adically separated for every $`a \in W(S)`.

These results feed the proof that the cyclotomic period $`t` is nonzero in $`A_{\max}` and
$`B^+_{\max}`
({name (scope := "TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm")}`TauCeti.Perfectoid.toAMax_cyclotomicLogarithm_ne_zero`).
There $`t = (\xi / p) (p \varphi^{-1}(\mu) + (\xi / p) w)`: the regularity of $`\xi / p` cancels the
factor $`\xi / p`, and {forward (full := TauCeti.Perfectoid.AMax.reductionModP)}`AMax.reductionModP`
detects divisibility by $`p` before Fontaine's map is applied. Separatedness at $`a = 0` says that
an element of $`B^+_{\max}` divisible by every power of $`\xi` is zero.

## Main results

* {forward}`TauCeti.Perfectoid.AMax.reductionModP`,
  {forward}`TauCeti.Perfectoid.AMax.reductionModP_aeval`,
  {forward}`TauCeti.Perfectoid.AMax.reductionModP_surjective`,
  {forward}`TauCeti.Perfectoid.AMax.ker_reductionModP`: the reduction of $`A_{\max}` modulo $`p`
  onto $`(W(S) / (p, \xi))[X]`, with kernel $`p A_{\max}`.
* {forward}`TauCeti.Perfectoid.AMax.quotientSpanNatCastEquiv`: the induced ring isomorphism
  $`A_{\max} / p \simeq_{+*} (W(S) / (p, \xi))[X]`.
* {forward}`TauCeti.Perfectoid.AMax.natCast_pow_dvd_of_dvd_aeval_mul`: for monic $`F`,
  $`p^m \mid F(\xi / p) y` implies $`p^m \mid y` in $`A_{\max}`.
* {forward}`TauCeti.Perfectoid.AMax.aeval_xiDivP_mem_nonZeroDivisors`,
  {forward}`TauCeti.Perfectoid.AMax.xiDivP_mem_nonZeroDivisors`,
  {forward}`TauCeti.Perfectoid.AMax.algebraMap_xi_mem_nonZeroDivisors`,
  {forward}`TauCeti.Perfectoid.BMaxPlus.algebraMap_xi_mem_nonZeroDivisors`: regularity of
  $`F(\xi / p)` for monic $`F`, of $`\xi / p` and of $`\xi`.
* {forward}`TauCeti.Perfectoid.BMaxPlus.eq_zero_of_forall_pow_dvd`: an element of $`B^+_{\max}`
  divisible by every power of $`\xi - p a` is zero.

## Provenance

Ported from the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descending from grh-lean,
https://github.com/lsernau/grh-lean),
[src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings] (the source's lemma on the
reduction modulo $`p`, the source's divisibility lemma for monic evaluations, the source's
regularity lemma for $`\xi`, the source's separatedness lemma), rewritten for Tau Ceti's
{name (full := TauCeti.Perfectoid.AMax)}`AMax` at $`p` and $`\varepsilon` (the
$`p`-adic completion of $`W(S)[\xi/p] \subseteq W(S)[1/p]`) over an arbitrary perfect ring $`S`.
The reduction map is {name (full := TauCeti.Perfectoid.AMax.lift)}`AMax.lift` into the
polynomial ring, and the separatedness argument is the abstract
{name}`RingHom.eq_zero_of_forall_pow_dvd_of_isHausdorff`.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[CrystallineRings]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
-/

public section

open _root_.WittVector Polynomial

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

local notation "W" => WittVector p S

namespace AMax

variable (ε : S)
  (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))

local notation "Ipξ" => Ideal.span {(p : WittVector p S), xi p ε}

/-- {lean}`p` vanishes in the polynomial ring over $`W(S) / (p, \xi)`. -/
theorem natCast_eq_zero_quotient :
    (p : (W ⧸ Ipξ)[X]) = 0 := by
  rw [← map_natCast Polynomial.C, ← map_natCast (Ideal.Quotient.mk _),
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]

/-- The polynomial ring over $`W(S) / (p, \xi)` is {lean}`p`-adically complete, since {lean}`p`
vanishes there. -/
instance isAdicComplete_polynomial_quotient :
    IsAdicComplete (Ideal.span {(p : (W ⧸ Ipξ)[X])}) (W ⧸ Ipξ)[X] := by
  rw [natCast_eq_zero_quotient, Ideal.span_singleton_zero]
  infer_instance

/-- In $`(W(S) / (p, \xi))[X]` both $`\xi` and {lean}`p` vanish, so $`\xi = p X` there. -/
private theorem C_mk_xi_eq_natCast_mul_X :
    (Polynomial.C.comp (Ideal.Quotient.mk Ipξ)) (xi p ε) = (p : (W ⧸ Ipξ)[X]) * X := by
  rw [natCast_eq_zero_quotient, zero_mul, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]

/-- Reduction of $`A_{\max}` modulo {lean}`p`, for $`\xi` regular modulo {lean}`p` in $`W(S)`: the
ring homomorphism from $`A_{\max}` to $`(W(S) / (p, \xi))[X]` that reduces $`W(S)` and sends
$`\xi / p` to {name}`X`. It is surjective ({forward}`AMax.reductionModP_surjective`) with kernel
$`p A_{\max}` ({forward}`AMax.ker_reductionModP`). -/
noncomputable def reductionModP : AMax p ε →+* (W ⧸ Ipξ)[X] :=
  lift p ε hξ (Polynomial.C.comp (Ideal.Quotient.mk Ipξ)) X (C_mk_xi_eq_natCast_mul_X p ε)

/-- {name}`AMax.reductionModP` reduces $`W(S)` modulo $`(p, \xi)`. -/
@[simp]
theorem reductionModP_algebraMap (a : W) :
    reductionModP p ε hξ (algebraMap W (AMax p ε) a) = Polynomial.C (Ideal.Quotient.mk Ipξ a) :=
  lift_algebraMap ..

/-- {name}`AMax.reductionModP` sends $`\xi / p` to {name}`X`. -/
@[simp]
theorem reductionModP_xiDivP : reductionModP p ε hξ (xiDivP p ε) = X :=
  lift_xiDivP ..

/-- {name}`AMax.reductionModP` sends $`P(\xi / p)` to the reduction of {lean}`P` modulo $`(p, \xi)`.
-/
@[simp]
theorem reductionModP_aeval (P : W[X]) :
    reductionModP p ε hξ (aeval (xiDivP p ε) P) = P.map (Ideal.Quotient.mk Ipξ) := by
  have h : (reductionModP p ε hξ).comp (aeval (xiDivP p ε)).toRingHom =
      mapRingHom (Ideal.Quotient.mk Ipξ) :=
    Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  simpa using DFunLike.congr_fun h P

/-- {name}`AMax.reductionModP` kills $`p A_{\max}`. -/
theorem reductionModP_eq_zero_of_natCast_dvd {y : AMax p ε} (hy : (p : AMax p ε) ∣ y) :
    reductionModP p ε hξ y = 0 := by
  obtain ⟨z, rfl⟩ := hy
  rw [map_mul, map_natCast, natCast_eq_zero_quotient, zero_mul]

/-- The kernel of {name}`AMax.reductionModP` is $`p A_{\max}`. -/
theorem natCast_dvd_iff_reductionModP_eq_zero (y : AMax p ε) :
    (p : AMax p ε) ∣ y ↔ reductionModP p ε hξ y = 0 := by
  refine ⟨reductionModP_eq_zero_of_natCast_dvd p ε hξ, fun hy ↦ ?_⟩
  -- `y` is congruent modulo `p` to some `P(ξ / p)` with `P` over `W(S)`.
  obtain ⟨y₀, hy₀⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton _) 1 y
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.mem_span_singleton] at hy₀
  obtain ⟨P, rfl⟩ : ∃ P : W[X], aeval (AMaxPre.xiDivP p ε) P = y₀ := by
    refine (AlgHom.mem_range _).mp ?_
    rw [← Algebra.adjoin_singleton_eq_range_aeval, AMaxPre.adjoin_xiDivP_eq_top]
    exact Algebra.mem_top
  rw [← aeval_algebraMap_apply, algebraMap_xiDivP] at hy₀
  rw [← sub_add_cancel y (aeval (xiDivP p ε) P)]
  refine dvd_add hy₀ ?_
  -- The coefficients of `P` lie in `(p, ξ)`, and `ξ = p (ξ / p)` in `A_max`.
  have hP : P ∈ (Ipξ).map (Polynomial.C : W →+* W[X]) := by
    have hdiff := (reductionModP_eq_zero_of_natCast_dvd p ε hξ hy₀)
    rw [map_sub, hy, zero_sub, neg_eq_zero, reductionModP_aeval] at hdiff
    rw [← Ideal.mk_ker (I := Ipξ), ← ker_mapRingHom, RingHom.mem_ker,
      coe_mapRingHom, hdiff]
  have hle : (Ipξ).map (algebraMap W (AMax p ε)) ≤
      Ideal.span {(p : AMax p ε)} := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    refine ⟨by simp, ?_⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, ← natCast_mul_xiDivP]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h := Ideal.mem_map_of_mem (aeval (xiDivP p ε)).toRingHom hP
  rw [← Polynomial.algebraMap_eq, Ideal.map_map, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap] at h
  exact Ideal.mem_span_singleton.mp (hle h)

/-- The kernel of {name}`AMax.reductionModP` is the ideal $`p A_{\max}`. -/
theorem ker_reductionModP :
    RingHom.ker (reductionModP p ε hξ) = Ideal.span {(p : AMax p ε)} := by
  ext y
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, natCast_dvd_iff_reductionModP_eq_zero]

/-- {name}`AMax.reductionModP` is surjective: every polynomial over $`W(S) / (p, \xi)` lifts to one
over $`W(S)`, which {name}`AMax.reductionModP_aeval` hits. -/
theorem reductionModP_surjective : Function.Surjective (reductionModP p ε hξ) := fun f ↦ by
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective f
  exact ⟨_, reductionModP_aeval p ε hξ P⟩

/-- For $`\xi` regular modulo {lean}`p` in $`W(S)`, $`A_{\max} / p` is the polynomial ring over
$`W(S) / (p, \xi)` in $`\xi / p`: the ring isomorphism induced by {name}`AMax.reductionModP`. -/
noncomputable def quotientSpanNatCastEquiv :
    AMax p ε ⧸ Ideal.span {(p : AMax p ε)} ≃+* (W ⧸ Ipξ)[X] :=
  (Ideal.quotEquivOfEq (ker_reductionModP p ε hξ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (reductionModP_surjective p ε hξ))

/-- {name}`AMax.quotientSpanNatCastEquiv` sends the class of {lean}`y` to
{lean}`AMax.reductionModP p ε hξ y`. -/
@[simp]
theorem quotientSpanNatCastEquiv_mk (y : AMax p ε) :
    quotientSpanNatCastEquiv p ε hξ (Ideal.Quotient.mk _ y) = reductionModP p ε hξ y := by
  rw [quotientSpanNatCastEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

include hξ in
/-- If $`\xi` is regular modulo {lean}`p` in $`W(S)`, then for a monic polynomial {lean}`F` over
$`W(S)`, $`p^m \mid F(\xi / p) y` implies $`p^m \mid y` in $`A_{\max}`. -/
theorem natCast_pow_dvd_of_dvd_aeval_mul {F : W[X]} (hF : F.Monic) {m : ℕ} {y : AMax p ε}
    (h : (p : AMax p ε) ^ m ∣ aeval (xiDivP p ε) F * y) : (p : AMax p ε) ^ m ∣ y := by
  induction m generalizing y with
  | zero => exact one_dvd y
  | succ m ih =>
    have hy : (p : AMax p ε) ∣ y := by
      have h₁ := (dvd_pow_self (p : AMax p ε) m.succ_ne_zero).trans h
      rw [natCast_dvd_iff_reductionModP_eq_zero p ε hξ] at h₁ ⊢
      rwa [map_mul, reductionModP_aeval, (hF.map _).mul_right_eq_zero_iff] at h₁
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨c, hc⟩ := h
    have hz : aeval (xiDivP p ε) F * z = (p : AMax p ε) ^ m * c :=
      (mul_cancel_left_mem_nonZeroDivisors (natCast_mem_nonZeroDivisors p ε)).mp
        (by linear_combination hc)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨c, hz⟩)

include hξ in
/-- If $`\xi` is regular modulo {lean}`p` in $`W(S)`, then for a monic polynomial {lean}`F` over
$`W(S)`, $`F(\xi / p)` is a nonzerodivisor of $`A_{\max}`. -/
theorem aeval_xiDivP_mem_nonZeroDivisors {F : W[X]} (hF : F.Monic) :
    aeval (xiDivP p ε) F ∈ nonZeroDivisors (AMax p ε) :=
  mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ IsHausdorff.eq_zero_of_forall_pow_dvd (p : AMax p ε)
    fun m ↦ natCast_pow_dvd_of_dvd_aeval_mul p ε hξ hF (by rw [mul_comm, hy]; exact dvd_zero _)

include hξ in
/-- If $`\xi` is regular modulo {lean}`p` in $`W(S)`, then $`\xi / p` is a nonzerodivisor of
$`A_{\max}`. -/
theorem xiDivP_mem_nonZeroDivisors : xiDivP p ε ∈ nonZeroDivisors (AMax p ε) := by
  simpa using aeval_xiDivP_mem_nonZeroDivisors p ε hξ monic_X

include hξ in
/-- If $`\xi` is regular modulo {lean}`p` in $`W(S)`, then $`\xi` is a nonzerodivisor of
$`A_{\max}`. -/
theorem algebraMap_xi_mem_nonZeroDivisors :
    algebraMap W (AMax p ε) (xi p ε) ∈ nonZeroDivisors (AMax p ε) := by
  rw [← natCast_mul_xiDivP]
  exact mul_mem (natCast_mem_nonZeroDivisors p ε) (xiDivP_mem_nonZeroDivisors p ε hξ)

end AMax

namespace BMaxPlus

variable (ε : S)
  (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε))

include hξ in
/-- If $`\xi` is regular modulo {lean}`p` in $`W(S)`, then $`\xi` is a nonzerodivisor of
$`B^+_{\max}`.
-/
theorem algebraMap_xi_mem_nonZeroDivisors :
    algebraMap W (BMaxPlus p ε) (xi p ε) ∈ nonZeroDivisors (BMaxPlus p ε) := by
  rw [IsScalarTower.algebraMap_apply W (AMax p ε) (BMaxPlus p ε)]
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : AMax p ε)) _
    (AMax.algebraMap_xi_mem_nonZeroDivisors p ε hξ)

include hξ in
/-- If $`\xi` is regular modulo {lean}`p` in $`W(S)`, then $`B^+_{\max}` is $`(\xi - p a)`-adically
separated: an element divisible by every power of $`\xi - p a`, for some $`a \in W(S)`, is zero. -/
theorem eq_zero_of_forall_pow_dvd (a : W) {y : BMaxPlus p ε}
    (hy : ∀ m : ℕ, algebraMap W (BMaxPlus p ε) (xi p ε - p * a) ^ m ∣ y) : y = 0 := by
  have hp : IsUnit (algebraMap (AMax p ε) (BMaxPlus p ε) p) :=
    IsLocalization.Away.algebraMap_isUnit (p : AMax p ε)
  -- `ξ - p a = p (ξ / p - a)`, and `ξ / p - a` is the monic `X - a` evaluated at `ξ / p`
  have hxA : algebraMap W (AMax p ε) (xi p ε - p * a) =
      p * aeval (AMax.xiDivP p ε) (X - C a) := by
    rw [map_sub, map_mul, map_natCast, ← AMax.natCast_mul_xiDivP, aeval_sub, aeval_X, aeval_C]
    ring
  have hclear (z : BMaxPlus p ε) : ∃ (n : ℕ) (b : AMax p ε),
      algebraMap (AMax p ε) (BMaxPlus p ε) p ^ n * z = algebraMap (AMax p ε) (BMaxPlus p ε) b := by
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : AMax p ε) z
    exact ⟨n, b, by rw [mul_comm, hb]⟩
  -- an element of `A_max` divisible by every power of `ξ / p - a` reduces to `0` modulo `p`
  have hsep (c : AMax p ε) (hc : ∀ m : ℕ, aeval (AMax.xiDivP p ε) (X - C a) ^ m ∣ c) :
      (p : AMax p ε) ∣ c := by
    rw [AMax.natCast_dvd_iff_reductionModP_eq_zero p ε hξ]
    by_contra hc0
    refine pow_rootMultiplicity_not_dvd hc0 (Ideal.Quotient.mk _ a) ?_
    simpa using map_dvd (AMax.reductionModP p ε hξ) (hc (rootMultiplicity
      (Ideal.Quotient.mk _ a) (AMax.reductionModP p ε hξ c) + 1))
  -- divisibility by powers of `ξ / p - a` descends from `B⁺_max` to `A_max`
  have hdesc (m : ℕ) (c : AMax p ε)
      (hc : algebraMap (AMax p ε) (BMaxPlus p ε) (aeval (AMax.xiDivP p ε) (X - C a)) ^ m ∣
        algebraMap (AMax p ε) (BMaxPlus p ε) c) :
      aeval (AMax.xiDivP p ε) (X - C a) ^ m ∣ c := by
    obtain ⟨w, hw⟩ := hc
    obtain ⟨n, e, he⟩ := hclear w
    have hxe : aeval (AMax.xiDivP p ε) ((X - C a) ^ m) * e = (p : AMax p ε) ^ n * c :=
      algebraMap_injective p ε (by
        simp only [map_mul, map_pow]
        rw [← he, hw]
        ring)
    obtain ⟨e', rfl⟩ := AMax.natCast_pow_dvd_of_dvd_aeval_mul p ε hξ ((monic_X_sub_C a).pow m)
      ⟨c, hxe⟩
    refine ⟨e', (mul_cancel_left_mem_nonZeroDivisors
      (pow_mem (AMax.natCast_mem_nonZeroDivisors p ε) n)).mp ?_⟩
    simp only [← hxe, map_pow]
    ring
  refine (algebraMap (AMax p ε) (BMaxPlus p ε)).eq_zero_of_forall_pow_dvd_of_isHausdorff hp hclear
    hsep hdesc fun m ↦ ?_
  rw [← (hp.pow m).mul_left_dvd, ← mul_pow, ← map_mul, ← hxA,
    ← IsScalarTower.algebraMap_apply]
  exact hy m

end BMaxPlus

end TauCeti.Perfectoid
