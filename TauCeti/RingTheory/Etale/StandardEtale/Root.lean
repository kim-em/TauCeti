/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import scripts.DocRoles

set_option doc.verso true

/-!
# Local factorization and separation of roots for standard étale pairs

Let $`P = (f, g)` be a {name}`StandardEtalePair` over a commutative ring $`R`, and let $`S` be an
$`R`-algebra with a prime ideal $`m`. Suppose $`y \in S` is a root of $`f`, $`x \in S` is congruent
to $`y` modulo $`m`, and $`g` does not vanish modulo $`m` at $`y` or at $`x`. By the binomial
expansion of $`f` at $`x`, $`f(x) = r \cdot (x - y)` with $`r \equiv f'(x) \pmod{m}`, and the
standard étale relation $`f' \cdot p_1 + f \cdot p_2 = g^n` forces $`r \notin m`
({forward}`StandardEtalePair.exists_notMem_aeval_f_eq_mul_sub`).

Consequently, on a principal open neighbourhood $`D(a)` of $`m` ($`a \notin m`), $`g(y)` and $`g(x)`
are units and $`f(x)` is associated to $`x - y`
({forward}`StandardEtalePair.exists_notMem_associated_aeval_f`,
{forward}`StandardEtalePair.exists_notMem_hasMap_and_associated`). If $`x` is also a root of $`f`,
then $`x` and $`y` agree on a principal open neighbourhood of $`m`
({forward}`StandardEtalePair.exists_notMem_mul_sub_eq_zero`) and in {name}`Localization.AtPrime`
$`m` ({forward}`StandardEtalePair.algebraMap_localization_eq_of_aeval_f_eq_zero`). Over a local ring
$`S`, $`f(x)` is associated to $`x - y` in $`S` whenever $`x - y` lies in
{name}`IsLocalRing.maximalIdeal` $`S`
({forward}`StandardEtalePair.associated_aeval_f_of_sub_mem_maximalIdeal`).

## References

* [Stacks Project, Tag 00UE](https://stacks.math.columbia.edu/tag/00UE) (standard étale algebras).
* Mathlib's {module}`Mathlib.RingTheory.Etale.StandardEtale`, for {name}`StandardEtalePair` and
  {name}`StandardEtalePair.HasMap`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Duality/GoodPairs.lean][GoodPairs]
(the source's binomial-expansion lemma, the source's lemma on root pairs).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[GoodPairs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/GoodPairs.lean
-/

public section

namespace StandardEtalePair

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Near a prime ideal {lean}`m` of an {lean}`R`-algebra {lean}`S`, if {lean}`y` is a root of
{lean}`P.f`, $`x - y \in m`, and {lean}`P.g` lies outside {lean}`m` at {lean}`y` or at {lean}`x`,
then $`f(x) = r \cdot (x - y)` for some $`r \notin m` with $`r - f'(x) \in m`. -/
theorem exists_notMem_aeval_f_eq_mul_sub (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ r ∉ m, Polynomial.aeval x P.f = r * (x - y) ∧
      r - Polynomial.aeval x P.f.derivative ∈ m := by
  obtain ⟨k, hk⟩ := (P.f.map (algebraMap R S)).binom_expansion x (y - x)
  rw [add_sub_cancel, Polynomial.eval_map_algebraMap, hy, Polynomial.eval_map_algebraMap,
    Polynomial.derivative_map, Polynomial.eval_map_algebraMap] at hk
  refine ⟨Polynomial.aeval x P.f.derivative - k * (x - y), fun hr ↦ ?_,
    by linear_combination -hk, by simpa using m.neg_mem (m.mul_mem_left k hxy)⟩
  have hgx : Polynomial.aeval x P.g ∉ m := hg.elim (fun hgy hgx ↦ hgy <| by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y (P.g.map (algebraMap R S))
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hc
    exact (m.sub_mem_iff_right hgx).mp (hc ▸ m.mul_mem_right c hxy)) id
  obtain ⟨p₁, p₂, n, hcond⟩ := P.cond
  have hderiv : Polynomial.aeval x P.f.derivative ∈ m := by
    simpa using m.add_mem hr (m.mul_mem_left k hxy)
  have hf : Polynomial.aeval x P.f ∈ m := by
    have heq : Polynomial.aeval x P.f =
        (Polynomial.aeval x P.f.derivative - k * (x - y)) * (x - y) := by linear_combination -hk
    exact heq ▸ m.mul_mem_left _ hxy
  apply hgx
  refine Ideal.IsPrime.mem_of_pow_mem inferInstance n ?_
  rw [← map_pow, ← hcond, map_add, map_mul, map_mul]
  exact m.add_mem (m.mul_mem_right _ hderiv) (m.mul_mem_right _ hf)

/-- Near a prime ideal {lean}`m` of an {lean}`R`-algebra {lean}`S`, if {lean}`y` is a root of
{lean}`P.f`, $`x - y \in m`, and {lean}`P.g` lies outside {lean}`m` at {lean}`y` or at {lean}`x`,
then there is $`a \notin m` such that along every ring homomorphism $`\varphi` inverting $`a`,
$`\varphi(g(y))` and $`\varphi(g(x))` are units and $`\varphi(f(x))` is associated to
$`\varphi x - \varphi y`.
-/
theorem exists_notMem_associated_aeval_f (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] (φ : S →+* T), IsUnit (φ a) →
      IsUnit (φ (Polynomial.aeval y P.g)) ∧ IsUnit (φ (Polynomial.aeval x P.g)) ∧
        Associated (φ (Polynomial.aeval x P.f)) (φ x - φ y) := by
  obtain ⟨r, hr_notMem, hr_eq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy hg
  have hg_sub : Polynomial.aeval x P.g - Polynomial.aeval y P.g ∈ m := by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y (P.g.map (algebraMap R S))
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hc
    exact hc ▸ m.mul_mem_right c hxy
  obtain ⟨hgy, hgx⟩ : Polynomial.aeval y P.g ∉ m ∧ Polynomial.aeval x P.g ∉ m := hg.elim
    (fun h ↦ ⟨h, fun h' ↦ h ((m.sub_mem_iff_right h').mp hg_sub)⟩)
    (fun h ↦ ⟨fun h' ↦ h ((m.sub_mem_iff_left h').mp hg_sub), h⟩)
  refine ⟨Polynomial.aeval y P.g * Polynomial.aeval x P.g * r,
    Ideal.IsPrime.mul_notMem inferInstance
      (Ideal.IsPrime.mul_notMem inferInstance hgy hgx) hr_notMem, fun φ ha ↦ ?_⟩
  simp only [map_mul, IsUnit.mul_iff] at ha
  obtain ⟨⟨huy, hux⟩, hur⟩ := ha
  refine ⟨huy, hux, ?_⟩
  rw [hr_eq, map_mul, map_sub]
  exact associated_unit_mul_left (φ x - φ y) (φ r) hur

/-- {lean}`R`-algebra version of {name}`StandardEtalePair.exists_notMem_associated_aeval_f`: along
every {lean}`R`-algebra homomorphism $`\varphi` inverting $`a`, $`\varphi y` gives a map out of
{lean}`P.Ring`, $`g(\varphi(x))` is a unit, and $`f(\varphi(x))` is associated to
$`\varphi x - \varphi y`. -/
theorem exists_notMem_hasMap_and_associated (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T), IsUnit (φ a) →
      P.HasMap (φ y) ∧ IsUnit (Polynomial.aeval (φ x) P.g) ∧
        Associated (Polynomial.aeval (φ x) P.f) (φ x - φ y) := by
  obtain ⟨a, ha, h⟩ := P.exists_notMem_associated_aeval_f hy hxy hg
  refine ⟨a, ha, fun φ hφ ↦ ?_⟩
  obtain ⟨huy, hux, hassoc⟩ := h φ.toRingHom hφ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [Polynomial.aeval_algHom_apply] using congrArg φ hy
  · simpa [Polynomial.aeval_algHom_apply] using huy
  · simpa [Polynomial.aeval_algHom_apply] using hux
  · simpa [Polynomial.aeval_algHom_apply] using hassoc

/-- The difference of two roots of {lean}`P.f` congruent modulo a prime ideal {lean}`m`, with
{lean}`P.g` outside {lean}`m` at one of them, is annihilated by an element outside {lean}`m`. -/
theorem exists_notMem_mul_sub_eq_zero (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hx : Polynomial.aeval x P.f = 0)
    (hxy : x - y ∈ m) (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ r ∉ m, r * (x - y) = 0 := by
  obtain ⟨r, hr, heq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy hg
  exact ⟨r, hr, heq.symm.trans hx⟩

/-- Two roots of {lean}`P.f` congruent modulo a prime ideal {lean}`m`, with {lean}`P.g` outside
{lean}`m` at one of them, become equal in the localization {lean}`Localization.AtPrime m`. -/
theorem algebraMap_localization_eq_of_aeval_f_eq_zero (P : StandardEtalePair R)
    {m : Ideal S} [m.IsPrime] {x y : S} (hy : Polynomial.aeval y P.f = 0)
    (hx : Polynomial.aeval x P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    algebraMap S (Localization.AtPrime m) x = algebraMap S (Localization.AtPrime m) y := by
  obtain ⟨r, hr, hmul⟩ := P.exists_notMem_mul_sub_eq_zero hy hx hxy hg
  exact (IsLocalization.eq_iff_exists m.primeCompl _).mpr
    ⟨⟨r, hr⟩, by simpa [mul_sub, sub_eq_zero] using hmul⟩

/-- Over a local ring {lean}`S`, if {lean}`y` is a root of {lean}`P.f`, $`x - y` lies in the maximal
ideal, and {lean}`P.g` is a unit at {lean}`y` or at {lean}`x`, then $`f(x)` is associated to
$`x - y`. -/
theorem associated_aeval_f_of_sub_mem_maximalIdeal (P : StandardEtalePair R) [IsLocalRing S]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ IsLocalRing.maximalIdeal S)
    (hg : IsUnit (Polynomial.aeval y P.g) ∨ IsUnit (Polynomial.aeval x P.g)) :
    Associated (Polynomial.aeval x P.f) (x - y) := by
  obtain ⟨r, hr, heq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy
    (hg.imp (IsLocalRing.notMem_maximalIdeal.mpr ·) (IsLocalRing.notMem_maximalIdeal.mpr ·))
  rw [heq]
  exact associated_unit_mul_left (x - y) r (IsLocalRing.notMem_maximalIdeal.mp hr)

end StandardEtalePair
