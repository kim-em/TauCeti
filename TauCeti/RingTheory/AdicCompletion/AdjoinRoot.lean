/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal-adic completion of the affine blowup $`A[X] / (p X - \xi)`

For a commutative ring $`A` and elements $`p, \xi : A`, consider
$`S = \operatorname{AdjoinRoot}(C(p) \cdot X - C(\xi))` and its $`(p)`-adic completion
$`\hat{A}`, the {name}`AdicCompletion` of $`S` at the ideal spanned by {name}`AdjoinRoot.of` $`p`
(written {forward_lean}`Â` below), the general algebraic model of Colmez's period ring
$`A_{\max}`.

## Main definitions and results

* {forward}`AdicCompletion.algebraMap_mul_root_eq_adjoinRoot_C_mul_X_sub_C`:
  $`p \cdot (\xi / p) = \xi` in {forward_lean}`Â`.
* {forward}`RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C`,
  {forward}`RingTheory.Sequence.IsWeaklyRegular.isRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C`:
  $`[p, \xi]` weakly regular in $`A` implies $`p` regular on {forward_lean}`Â`.
* {forward}`AdicCompletion.pow_dvd_of_mem_span_pair_pow_adjoinRoot_C_mul_X_sub_C`: elements of
  $`(p, \xi)^n` are divisible by $`p^n` in {forward_lean}`Â`.
* {forward}`AdicCompletion.exists_pow_dvd_sub_eval₂_root_adjoinRoot_C_mul_X_sub_C`,
  {forward}`AdicCompletion.exists_algebraMap_eq_pow_mul_sub_adjoinRoot_C_mul_X_sub_C`: polynomial
  approximation and denominator clearing modulo $`p^n`.
* {forward}`AdicCompletion.liftAdjoinRootCMulXSubC`,
  {forward (full := AdicCompletion.liftAdjoinRootCMulXSubC_algebraMap_of)}`liftAdjoinRootCMulXSubC_algebraMap_of`,
  {forward (full := AdicCompletion.liftAdjoinRootCMulXSubC_algebraMap_root)}`liftAdjoinRootCMulXSubC_algebraMap_root`,
  {forward (full := AdicCompletion.ringHom_ext_adjoinRoot_C_mul_X_sub_C)}`ringHom_ext_adjoinRoot_C_mul_X_sub_C`,
  {forward (full := AdicCompletion.existsUnique_lift_adjoinRoot_C_mul_X_sub_C)}`existsUnique_lift_adjoinRoot_C_mul_X_sub_C`:
  universal property of {forward_lean}`Â`.

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), 485–571.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings] (the source's lemma
  that $`p \cdot X = \xi`, the source's lemma that $`p` is a non-zero-divisor in $`A_{\max}`, the
  source's lifting lemma for $`A_{\max}`, the source's lemma that elements of the $`n`-th power of
  the ideal $`(p)` of $`A_{\max}` are divisible by $`p^n`, the source's lemma that some power of
  $`p` divides the difference of an element and a polynomial evaluation, the source's lemma that
  some $`p^d \cdot (y - p^n \cdot w)` lies in the image of the algebra map).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
-/

public section

open AdicCompletion Polynomial

section

variable {A : Type*} [CommRing A] (p ξ : A)

local notation3 "S" => AdjoinRoot (C p * X - C ξ)
local notation3 "pS" => AdjoinRoot.of (C p * X - C ξ) p
local notation3 "J" => Ideal.span ({pS} : Set S)
local notation3 "Â" => AdicCompletion J S

/-- In the $`(p)`-adic completion of $`A[X] / (p X - \xi)`, {lean}`p` times the root equals
{lean}`ξ`. -/
theorem AdicCompletion.algebraMap_mul_root_eq_adjoinRoot_C_mul_X_sub_C :
    algebraMap S Â pS * algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)) =
      algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) ξ) := by
  rw [← map_mul]; congr 1
  have hmk := AdjoinRoot.mk_self (f := C p * X - C ξ)
  rwa [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, sub_eq_zero] at hmk

variable {p ξ}

/-- If $`[p, \xi]` is weakly regular in {lean}`A`, then {lean}`p` is regular on the $`(p)`-adic
completion {forward_lean}`Â`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C
    (hreg : RingTheory.Sequence.IsWeaklyRegular A [p, ξ]) : IsSMulRegular Â pS := by
  have hS : IsSMulRegular S pS := by
    simpa [IsSMulRegular, Algebra.smul_def, AdjoinRoot.algebraMap_eq] using
      hreg.isSMulRegular_adjoinRoot_C_mul_X_sub_C
  exact hS.adicCompletion

/-- If $`[p, \xi]` is weakly regular in {lean}`A`, then the image of {lean}`p` is a regular element
of {forward_lean}`Â`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C
    (hreg : RingTheory.Sequence.IsWeaklyRegular A [p, ξ]) :
    _root_.IsRegular (algebraMap S Â pS) := by
  have hreg' : IsSMulRegular Â pS :=
    RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C hreg
  exact (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr fun _ _ h ↦
    hreg' (by simpa [Algebra.smul_def] using h)

/-- Elements of $`(p, \xi)^n` in {lean}`A` become divisible by $`p^n` in {forward_lean}`Â`. -/
theorem AdicCompletion.pow_dvd_of_mem_span_pair_pow_adjoinRoot_C_mul_X_sub_C {n : ℕ} {a : A}
    (ha : a ∈ Ideal.span ({p, ξ} : Set A) ^ n) :
    algebraMap S Â pS ^ n ∣ algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a) := by
  let φ : A →+* Â := (algebraMap S Â).comp (AdjoinRoot.of (C p * X - C ξ))
  have hle : Ideal.span ({p, ξ} : Set A) ≤ (Ideal.span {algebraMap S Â pS}).comap φ := by
    rw [Ideal.span_le]
    rintro x (hx | hx)
    · rw [hx]; exact Ideal.mem_span_singleton_self _
    · rw [hx, SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)),
        (algebraMap_mul_root_eq_adjoinRoot_C_mul_X_sub_C p ξ).symm⟩
  simpa [φ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    Ideal.le_comap_pow φ n (Ideal.pow_right_mono hle n ha)

/-- Every element of {forward_lean}`Â` is congruent modulo $`p^n` to a polynomial in $`\xi / p` over
{lean}`A`. -/
theorem AdicCompletion.exists_pow_dvd_sub_eval₂_root_adjoinRoot_C_mul_X_sub_C (y : Â) (n : ℕ) :
    ∃ P : A[X], algebraMap S Â pS ^ n ∣
      y - P.eval₂ ((algebraMap S Â).comp (AdjoinRoot.of (C p * X - C ξ)))
        (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) := by
  obtain ⟨s, hs⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton pS) n y
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hs
  have hP : P.eval₂ (AdjoinRoot.of (C p * X - C ξ)) (AdjoinRoot.root (C p * X - C ξ)) =
      AdjoinRoot.mk (C p * X - C ξ) P := by
    rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  exact ⟨P, by rwa [← Polynomial.hom_eval₂, hP]⟩

/-- For every $`y \in \hat{A}` and $`n : \mathbb{N}`, some $`p^d \cdot (y - p^n \cdot w)` lies in
the image of {lean}`A`. -/
theorem AdicCompletion.exists_algebraMap_eq_pow_mul_sub_adjoinRoot_C_mul_X_sub_C (y : Â) (n : ℕ) :
    ∃ (d : ℕ) (a : A) (w : Â),
      algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a) =
        algebraMap S Â pS ^ d * (y - algebraMap S Â pS ^ n * w) := by
  obtain ⟨s, hs⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton pS) n y
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hs
  obtain ⟨w, hw⟩ := hs
  obtain ⟨d, a, ha⟩ := AdjoinRoot.exists_of_pow_mul_eq_of_C_mul_X_sub_C s
  refine ⟨d, a, w, ?_⟩
  have hmap := congrArg (algebraMap S Â) ha
  rw [map_mul, map_pow, map_pow] at hmap
  rw [← hmap, ← hw, sub_sub_cancel]

/-- The canonical lift (a ring map from $`\hat{A}` to $`R`) of a ring map {lean}`f : A →+* R` into
an {lean}`(f p)`-adically complete ring {lean}`R`, sending $`\xi / p` to {lean}`x` when
{lean}`f ξ = f p * x`. -/
noncomputable def AdicCompletion.liftAdjoinRootCMulXSubC {R : Type*} [CommRing R] (f : A →+* R)
    [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) : Â →+* R :=
  let F₀ : S →+* R := AdjoinRoot.lift f x (by simp [hξ])
  have hle : J ≤ (Ideal.span {f p}).comap F₀.toIntAlgHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simp [F₀]
  (AdicCompletion.ofAlgEquiv (Ideal.span {f p})).symm.toRingHom.comp
    (AdicCompletion.mapₐ F₀.toIntAlgHom hle).toRingHom

/-- {name}`liftAdjoinRootCMulXSubC` extends {lean}`f` on the image of {lean}`A`. -/
@[simp]
theorem AdicCompletion.liftAdjoinRootCMulXSubC_algebraMap_of {R : Type*} [CommRing R] (f : A →+* R)
    [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) (a : A) :
    liftAdjoinRootCMulXSubC f x hξ (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) = f a := by
  unfold liftAdjoinRootCMulXSubC
  exact (congrArg (AdicCompletion.ofAlgEquiv (Ideal.span {f p})).symm
    (AdicCompletion.mapₐ_of _ _ (AdjoinRoot.of (C p * X - C ξ) a))).trans (by simp)

/-- {name}`liftAdjoinRootCMulXSubC` sends the image of the root $`\xi / p` to {lean}`x`. -/
@[simp]
theorem AdicCompletion.liftAdjoinRootCMulXSubC_algebraMap_root {R : Type*} [CommRing R]
    (f : A →+* R) [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) :
    liftAdjoinRootCMulXSubC f x hξ (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) = x := by
  unfold liftAdjoinRootCMulXSubC
  exact (congrArg (AdicCompletion.ofAlgEquiv (Ideal.span {f p})).symm
    (AdicCompletion.mapₐ_of _ _ (AdjoinRoot.root (C p * X - C ξ)))).trans (by simp)

/-- Two ring maps $`G, H` from $`\hat{A}` to $`R` into an $`(r)`-adically separated ring {lean}`R`
sending {lean}`p` into $`(r)` are equal if they agree on {lean}`A` and on the root $`\xi / p`. -/
theorem AdicCompletion.ringHom_ext_adjoinRoot_C_mul_X_sub_C {R : Type*} [CommRing R] {r : R}
    [IsHausdorff (Ideal.span {r}) R] {G H : Â →+* R} (hGp : G (algebraMap S Â pS) = r)
    (hA : ∀ a : A, G (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) =
      H (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)))
    (hroot : G (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) =
      H (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)))) : G = H := by
  have hHp : H (algebraMap S Â pS) = r := (hA p).symm.trans hGp
  have hG : Ideal.map (algebraMap S Â) J ≤ (Ideal.span {r}).comap G := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hGp]
    exact Ideal.mem_span_singleton_self r
  have hH : Ideal.map (algebraMap S Â) J ≤ (Ideal.span {r}).comap H := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hHp]
    exact Ideal.mem_span_singleton_self r
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton pS) hG hH
    (AdjoinRoot.ringHom_ext (RingHom.ext hA) hroot)

/-- *Universal property of {forward_lean}`Â`.* A ring map {lean}`f : A →+* R` into an
{lean}`(f p)`-adically complete ring with {lean}`f ξ = f p * x` extends uniquely to a ring
homomorphism from {forward_lean}`Â` to {lean}`R` sending $`\xi / p` to {lean}`x`. -/
theorem AdicCompletion.existsUnique_lift_adjoinRoot_C_mul_X_sub_C {R : Type*} [CommRing R]
    (f : A →+* R) [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) :
    ∃! F : Â →+* R,
      (∀ a : A, F (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) = f a) ∧
        F (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) = x :=
  ⟨liftAdjoinRootCMulXSubC f x hξ,
    ⟨liftAdjoinRootCMulXSubC_algebraMap_of f x hξ, liftAdjoinRootCMulXSubC_algebraMap_root f x hξ⟩,
    fun _ ⟨hGa, hGr⟩ ↦ ringHom_ext_adjoinRoot_C_mul_X_sub_C (hGa p)
      (fun a ↦ (hGa a).trans (liftAdjoinRootCMulXSubC_algebraMap_of f x hξ a).symm)
      (hGr.trans (liftAdjoinRootCMulXSubC_algebraMap_root f x hξ).symm)⟩

end
