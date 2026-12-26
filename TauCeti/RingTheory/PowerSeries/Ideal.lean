/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Ideal
public import TauCeti.RingTheory.PowerSeries.Basic
-- Proof-only: coefficients of products of series with coefficients in ideals.
import Mathlib.RingTheory.PowerSeries.CoeffMulMem
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
-- Proof-only: Krull's principal ideal theorem, and noetherianity of `R⟦X⟧` for noetherian `R`.
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.QuotSMulTop
-- Proof-only: `prime_C_iff` is the one-variable case of the multivariate statement.
import TauCeti.RingTheory.MvPowerSeries.Dvd
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels of the coefficient maps of power series

The kernel of the constant coefficient (a ring homomorphism from $`R[\![X]\!]` to $`R`) is the ideal
$`(X)`, and the constant coefficient is a local homomorphism: a power series is a unit exactly when
its constant coefficient is.

For a ring homomorphism $`f` from $`R` to $`S` with finitely generated kernel, the kernel of the
induced map from $`R[\![X]\!]` to $`S[\![X]\!]` is the extension of $`\ker f` along the constant
embedding $`C`. This is the one-variable form of {name}`MvPowerSeries.ker_map_of_fg`. When
$`\ker f = (u)` is principal, the kernel of the induced map is the principal ideal $`(C(u))`.

Applied to the quotient map $`R \to R / (r)`, whose kernel is principal, this identifies
$`R[\![X]\!] / (r)` with $`(R / (r))[\![X]\!]`. Hence a constant series $`C(r)` is a prime element
of $`R[\![X]\!]` exactly when $`r` is a prime element of $`R`, as for polynomials
({name}`Polynomial.prime_C_iff`); this is the one-variable case of
{name}`MvPowerSeries.prime_C_iff`. Over a local domain with a prime $`\varpi`, a series with nonzero
reduction modulo the maximal ideal is not divisible by $`C \varpi`, so it acts injectively on
$`R[\![X]\!] / (\varpi^m)`.

A series whose coefficients lie in an ideal $`J` has square zero after mapping along any ring
homomorphism whose kernel contains $`J \cdot J`. For a finitely generated ideal $`I`, the same
kernel computation describes {name}`Ideal.map` of $`I` along $`C` by its coefficients and shows that
it is prime when $`I` is. Reducing to finitely generated subideals, $`X` is a nonzerodivisor modulo
{name}`Ideal.map` of $`I` along $`C` for every ideal $`I`.

Finally, the ideals $`(X^n)` intersect in $`0`, so a series is determined by its images in the
truncated rings $`R[\![X]\!] / (X^n)`.

## Main results

* {forward}`PowerSeries.ker_constantCoeff`, {forward}`PowerSeries.ker_constantCoeffAlgHom`,
  {forward}`PowerSeries.quotientSpanXAlgEquiv`: the constant coefficient, as an $`A`-algebra
  homomorphism from $`S[\![X]\!]` to $`S`, has kernel $`(X)`, giving the $`A`-algebra isomorphism
  between $`S[\![X]\!] / (X)` and $`S`. Through it, $`S[\![X]\!] / (X)` has characteristic $`p` and
  is perfect when $`S` is.
* {forward}`PowerSeries.quotientSpanXAlgEquiv_comp_mk`,
  {forward}`Polynomial.map_mk_span_X_eq_X_pow_iff`: the constant coefficient is reduction modulo
  $`(X)` followed by this isomorphism, so a polynomial over $`S[\![X]\!]` is congruent to $`X^n`
  modulo $`(X)` exactly when its constant coefficients form $`X^n`.
* {forward}`PowerSeries.isLeftRegular_natCast_quotient_span_X_iff`: a natural number is left-regular
  in $`S[\![X]\!] / (X)` exactly when it is left-regular in $`S`.
* {forward}`PowerSeries.rank_quotSMulTop_X_eq_rank_quotient`: through this isomorphism, the
  $`S`-rank of $`M / X M` for an $`S[\![X]\!]`-module $`M` is its rank over $`S[\![X]\!] / (X)`.
* {forward}`PowerSeries.height_span_X`: over a nontrivial noetherian ring, $`(X)` has height one.
* {forward}`PowerSeries.isLocalHom_constantCoeff`: the constant coefficient is a local homomorphism.
* {forward}`PowerSeries.ker_map_of_fg`:
  $`\ker(\operatorname{map}(f)) = \operatorname{map}(C, \ker f)` when $`\ker f` is finitely
  generated.
* {forward}`PowerSeries.ker_map_of_ker_eq_span_singleton`: $`\ker(\operatorname{map}(f)) = (C(u))`
  when $`\ker f = (u)`.
* {forward}`PowerSeries.mem_map_C_iff_of_fg`, {forward}`PowerSeries.isPrime_map_C_of_fg`: for a
  finitely generated ideal $`I`, the series in {name}`Ideal.map` of $`I` along $`C` are those with
  all coefficients in $`I`, and {name}`Ideal.map` of $`I` along $`C` is prime when $`I` is.
* {forward}`PowerSeries.quotientMapCEquiv`: for a finitely generated ideal $`I`, reducing
  coefficients modulo $`I` identifies $`R[\![X]\!] / \operatorname{map}(C, I)` with
  $`(R / I)[\![X]\!]`.
* {forward}`PowerSeries.X_pow_mul_mem_map_C_iff`: for any ideal $`I`, $`X^k` is a nonzerodivisor
  modulo {name}`Ideal.map` of $`I` along $`C`.
* {forward}`PowerSeries.prime_C_iff`: $`C(r)` is prime in $`R[\![X]\!]` if and only if $`r` is prime
  in $`R`.
* {forward}`PowerSeries.torsionBy_quotient_span_C_pow_eq_bot`: a series with nonzero reduction
  modulo the maximal ideal has no nonzero torsion on $`R[\![X]\!] / (\varpi^m)` for a prime
  $`\varpi` of a local domain.
* {forward}`PowerSeries.sq_map_eq_zero_of_coeff_mem`: a series with coefficients in $`J` squares to
  zero after mapping along a ring homomorphism whose kernel contains $`J \cdot J`.
* {forward}`PowerSeries.iInf_span_X_pow_eq_bot`,
  {forward}`PowerSeries.eq_of_forall_mk_span_X_pow_eq`: the ideals $`(X^n)` intersect in $`0`, so a
  series is determined by its images in all $`R[\![X]\!] / (X^n)`.
-/

public section

namespace PowerSeries

section ConstantCoeff

variable {R : Type*}

/-- The kernel of the constant coefficient map on {lean}`R⟦X⟧` is the ideal generated by {name}`X`.
-/
theorem ker_constantCoeff [Semiring R] :
    RingHom.ker (constantCoeff (R := R)) = Ideal.span {X} := by
  ext f
  rw [RingHom.mem_ker, ← X_dvd_iff, Ideal.mem_span_singleton']
  -- `X` is central, so left and right multiples of `X` agree.
  exact exists_congr fun g ↦ by rw [X_mul, eq_comm]

/-- The ideal $`(X)` of {lean}`R⟦X⟧` is two-sided, being the kernel of the constant coefficient. -/
instance _root_.TauCeti.PowerSeries.isTwoSided_span_X [Semiring R] :
    (Ideal.span {(X : R⟦X⟧)}).IsTwoSided := by
  rw [← ker_constantCoeff]
  infer_instance

/-- The kernel of {name}`PowerSeries.constantCoeffAlgHom` is the ideal generated by {name}`X`. -/
theorem ker_constantCoeffAlgHom {A S : Type*} [CommSemiring A] [Semiring S] [Algebra A S] :
    RingHom.ker (constantCoeffAlgHom A (S := S) : S⟦X⟧ →+* S) = Ideal.span {X} := by
  rw [constantCoeffAlgHom_toRingHom, ker_constantCoeff]

/-- The constant coefficient induces an {lean}`A`-algebra isomorphism between $`S[\![X]\!] / (X)`
and $`S`. -/
noncomputable def quotientSpanXAlgEquiv (A S : Type*) [CommSemiring A] [Ring S] [Algebra A S] :
    (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ≃ₐ[A] S :=
  (Ideal.quotientEquivAlgOfEq A ker_constantCoeffAlgHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (constantCoeffAlgHom A : S⟦X⟧ →ₐ[A] S))
      fun s ↦ (constantCoeff_surj s).imp fun f ↦ (constantCoeffAlgHom_apply f).trans)

section Ring

variable {A S : Type*} [CommSemiring A] [Ring S] [Algebra A S]

/-- {name}`PowerSeries.quotientSpanXAlgEquiv` sends the class of {lean}`f` to its constant
coefficient. -/
@[simp]
theorem quotientSpanXAlgEquiv_mk (f : S⟦X⟧) :
    quotientSpanXAlgEquiv A S (Ideal.Quotient.mk _ f) = constantCoeff f := by
  rw [quotientSpanXAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk _ f).trans (constantCoeffAlgHom_apply f)

/-- The inverse of {name}`PowerSeries.quotientSpanXAlgEquiv` sends $`s : S` to the class of
{lean}`C s`. -/
@[simp]
theorem quotientSpanXAlgEquiv_symm_apply (s : S) :
    (quotientSpanXAlgEquiv A S).symm s = Ideal.Quotient.mk _ (C s) := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanXAlgEquiv_mk, constantCoeff_C]

variable (A S) in
/-- The constant coefficient factors as reduction modulo $`(X)` followed by
{name}`PowerSeries.quotientSpanXAlgEquiv`. -/
theorem quotientSpanXAlgEquiv_comp_mk :
    ((quotientSpanXAlgEquiv A S : (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) →+* S).comp
      (Ideal.Quotient.mk _)) = constantCoeff :=
  RingHom.ext quotientSpanXAlgEquiv_mk

/-- A natural number is left-regular in {lean}`(S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ≃ S` exactly when it
is left-regular in {lean}`S`; for instance $`p` is a nonzerodivisor on
$`\mathbb{Z}_p[\![X]\!] / (X)`. -/
theorem isLeftRegular_natCast_quotient_span_X_iff (n : ℕ) :
    IsLeftRegular (n : S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ↔ IsLeftRegular (n : S) := by
  rw [← TauCeti.isLeftRegular_map_iff (quotientSpanXAlgEquiv ℕ S), map_natCast]

end Ring

/-- A polynomial over {lean}`S⟦X⟧` is congruent to $`X^n` modulo $`(X)` exactly when its constant
coefficients form $`X^n`. -/
theorem _root_.Polynomial.map_mk_span_X_eq_X_pow_iff {S : Type*} [CommRing S]
    {Q : Polynomial S⟦X⟧} {n : ℕ} :
    Q.map (Ideal.Quotient.mk (Ideal.span {(X : S⟦X⟧)})) = Polynomial.X ^ n ↔
      Q.map constantCoeff = Polynomial.X ^ n := by
  rw [← quotientSpanXAlgEquiv_comp_mk S S, ← Polynomial.map_map,
    ← (Polynomial.map_injective
      (quotientSpanXAlgEquiv S S : (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) →+* S)
      (quotientSpanXAlgEquiv S S).injective).eq_iff,
    Polynomial.map_pow, Polynomial.map_X]

/-- Through {lean}`(S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ≃ S`, the {lean}`S`-rank of $`M / X M` is its
rank over $`S[\![X]\!] / (X)`. -/
theorem rank_quotSMulTop_X_eq_rank_quotient {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S⟦X⟧ M] [Module S M] [IsScalarTower S S⟦X⟧ M] :
    Module.rank S (QuotSMulTop (X : S⟦X⟧) M) =
      Module.rank (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)})
        (M ⧸ Ideal.span {(X : S⟦X⟧)} • (⊤ : Submodule S⟦X⟧ M)) := by
  rw [(QuotSMulTop.quotSpanSingletonSMulTopEquiv (X : S⟦X⟧) M).rank_eq]
  refine rank_eq_of_equiv_equiv (quotientSpanXAlgEquiv S S).symm (.refl _)
    (quotientSpanXAlgEquiv S S).symm.bijective fun a m ↦ ?_
  induction m using Submodule.Quotient.induction_on with
  | H m =>
    rw [quotientSpanXAlgEquiv_symm_apply, AddEquiv.refl_apply, AddEquiv.refl_apply,
      QuotSMulTop.mk_smul_mk, ← Submodule.Quotient.mk_smul, ← algebraMap_smul S⟦X⟧ a m,
      algebraMap_eq]

/-- Over a nontrivial noetherian ring {lean}`R`, the ideal $`(X)` of {lean}`R⟦X⟧` has height one. -/
theorem height_span_X [CommRing R] [Nontrivial R] [IsNoetherianRing R] :
    (Ideal.span {(X : R⟦X⟧)}).height = 1 :=
  -- `X` is a nonzerodivisor, and not a unit since its constant coefficient is `0`.
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_left.mpr fun _ h ↦ X_mul_cancel (h.trans (mul_zero X).symm))
    fun h ↦ by simpa using isUnit_constantCoeff _ h

section CharP

variable {S : Type*} [CommRing S] (p : ℕ)

/-- The residue ring {lean}`(S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ≃ S` has the characteristic of
{lean}`S`. -/
instance charP_quotient_span_X [CharP S p] : CharP (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) p :=
  charP_of_injective_ringHom (f := (quotientSpanXAlgEquiv S S).symm.toRingEquiv.toRingHom)
    (quotientSpanXAlgEquiv S S).symm.injective p

/-- The residue ring {lean}`(S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ≃ S` is perfect when {lean}`S` is. -/
instance perfectRing_quotient_span_X [PerfectRing S p] :
    PerfectRing (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) p :=
  (quotientSpanXAlgEquiv S S).toRingEquiv.symm.toMulEquiv.perfectRing p

end CharP

/-- The constant coefficient is a local homomorphism: a power series is a unit exactly when its
constant coefficient is. -/
instance isLocalHom_constantCoeff [Ring R] : IsLocalHom (constantCoeff (R := R)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.mpr⟩

end ConstantCoeff

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If {lean}`f : R →+* S` has finitely generated kernel, the kernel of the coefficientwise map
{lean}`R⟦X⟧ →+* S⟦X⟧` is the extension of $`\ker f` along the constant embedding. -/
theorem ker_map_of_fg (f : R →+* S) (hf : (RingHom.ker f).FG) :
    RingHom.ker (map f) = (RingHom.ker f).map C := by
  -- `PowerSeries.map` is `MvPowerSeries.map` over `Unit`, and `C` is `MvPowerSeries.C`.
  rw [map, MvPowerSeries.ker_map_of_fg _ hf]
  rfl

/-- If {lean}`f : R →+* S` has principal kernel $`(u)`, the kernel of the coefficientwise map
{lean}`R⟦X⟧ →+* S⟦X⟧` is the principal ideal {lean}`(C u)`: a series reduces to zero exactly when it
is a multiple of {lean}`u`. -/
theorem ker_map_of_ker_eq_span_singleton {f : R →+* S} {u : R}
    (h : RingHom.ker f = Ideal.span {u}) : RingHom.ker (map f) = Ideal.span {C u} := by
  rw [ker_map_of_fg f (h ▸ Submodule.fg_span_singleton u), h, Ideal.map_span, Set.image_singleton]

/-- For a finitely generated ideal {lean}`I`, a power series lies in the extension {lean}`I.map C`
iff all of its coefficients lie in {lean}`I`. -/
theorem mem_map_C_iff_of_fg {I : Ideal R} (hI : I.FG) {f : R⟦X⟧} :
    f ∈ I.map C ↔ ∀ n, coeff n f ∈ I := by
  rw [← Ideal.mk_ker (I := I), ← ker_map_of_fg _ (by rwa [Ideal.mk_ker]), RingHom.mem_ker,
    PowerSeries.ext_iff]
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- Modulo the extension of an ideal of {lean}`R`, multiplication by a power of {name}`X` on
{lean}`R⟦X⟧` is injective. -/
@[simp]
theorem X_pow_mul_mem_map_C_iff {I : Ideal R} (k : ℕ) {a : R⟦X⟧} :
    X ^ k * a ∈ I.map C ↔ a ∈ I.map C := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ Ideal.mul_mem_left _ _ h⟩
  -- A membership witness involves finitely many elements of `I`; they span a finitely generated
  -- ideal `J ≤ I`, where membership is read off coefficientwise.
  rw [Ideal.map] at h
  obtain ⟨T, hT, hmem⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.mp hT
  have hJ : (Ideal.span (s : Set R)).FG := ⟨s, rfl⟩
  have hJmem : X ^ k * a ∈ (Ideal.span (s : Set R)).map C := by
    rwa [Ideal.map_span, ← Finset.coe_image]
  refine Ideal.map_mono (Ideal.span_le.mpr hs) ?_
  rw [mem_map_C_iff_of_fg hJ] at hJmem ⊢
  exact fun n ↦ by simpa [coeff_X_pow_mul'] using hJmem (n + k)

/-- The extension {lean}`I.map C` of a finitely generated prime ideal {lean}`I` of {lean}`R` is a
prime ideal of {lean}`R⟦X⟧`: it is the kernel of {lean}`R⟦X⟧ → (R ⧸ I)⟦X⟧`, whose target is a
domain. -/
theorem isPrime_map_C_of_fg {I : Ideal R} [I.IsPrime] (hI : I.FG) :
    (I.map (C : R →+* R⟦X⟧)).IsPrime := by
  rw [← Ideal.mk_ker (I := I), ← ker_map_of_fg _ (by rwa [Ideal.mk_ker])]
  exact RingHom.ker_isPrime _

/-- For a finitely generated ideal {lean}`I`, reduction of coefficients modulo {lean}`I` identifies
{lean}`R⟦X⟧ ⧸ I.map C` with {lean}`(R ⧸ I)⟦X⟧`, as the kernel of the coefficientwise reduction is
{lean}`I.map C`. -/
noncomputable def quotientMapCEquiv (I : Ideal R) (hI : I.FG) :
    R⟦X⟧ ⧸ I.map C ≃+* (R ⧸ I)⟦X⟧ :=
  (Ideal.quotEquivOfEq (by rw [ker_map_of_fg _ (by rwa [Ideal.mk_ker]), Ideal.mk_ker])).trans
    (RingHom.quotientKerEquivOfSurjective (map_surjective _ Ideal.Quotient.mk_surjective))

/-- {lean}`quotientMapCEquiv I hI` sends the class of a series to its reduction modulo {lean}`I`. -/
@[simp]
theorem quotientMapCEquiv_mk (I : Ideal R) (hI : I.FG) (f : R⟦X⟧) :
    quotientMapCEquiv I hI (Ideal.Quotient.mk _ f) = map (Ideal.Quotient.mk _) f := by
  simp [quotientMapCEquiv]

/-- The inverse of {lean}`quotientMapCEquiv I hI` sends {name}`X` to the class of {name}`X`. -/
@[simp]
theorem quotientMapCEquiv_symm_X (I : Ideal R) (hI : I.FG) :
    (quotientMapCEquiv I hI).symm X = Ideal.Quotient.mk _ X := by
  rw [RingEquiv.symm_apply_eq, quotientMapCEquiv_mk, map_X]

/-- A constant power series {lean}`C r` is a prime element of {lean}`R⟦X⟧` if and only if {lean}`r`
is a prime element of {lean}`R`. -/
theorem prime_C_iff {r : R} : Prime (C r) ↔ Prime r := by
  rw [C_apply]
  exact MvPowerSeries.prime_C_iff

/-- Over a local domain {lean}`R` with a prime {lean}`ϖ`, a power series {lean}`g` with nonzero
reduction modulo the maximal ideal acts injectively on $`R[\![X]\!] / (\varpi^m)`. In Iwasawa theory
these are the vertical blocks of an elementary module. -/
theorem torsionBy_quotient_span_C_pow_eq_bot [IsDomain R] [IsLocalRing R] {ϖ : R} (hϖ : Prime ϖ)
    {g : R⟦X⟧} (hg : g.map (IsLocalRing.residue R) ≠ 0) (m : ℕ) :
    Submodule.torsionBy R⟦X⟧ (R⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m)}) g = ⊥ := by
  rw [← isSMulRegular_iff_torsionBy_eq_bot, map_pow]
  refine (prime_C_iff.2 hϖ).isSMulRegular_quotient_span_pow (fun ⟨k, hk⟩ ↦ hg ?_) m
  -- `ϖ` lies in the maximal ideal, so `C ϖ * k` reduces to zero.
  rw [hk, map_mul, map_C, (IsLocalRing.residue_eq_zero_iff ϖ).2 hϖ.not_isUnit, map_zero, zero_mul]

/-- A series whose coefficients lie in an ideal {lean}`J` squares to zero after mapping along any
ring homomorphism whose kernel contains $`J \cdot J`. -/
theorem sq_map_eq_zero_of_coeff_mem {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    {J : Ideal A} (hJ : J * J ≤ RingHom.ker φ) {f : A⟦X⟧} (hf : ∀ n, coeff n f ∈ J) :
    (f.map φ) ^ 2 = 0 := by
  ext n
  rw [sq, ← map_mul, coeff_map, map_zero, ← RingHom.mem_ker]
  exact hJ (coeff_mul_mem_ideal_mul_ideal_of_coeff_mem_ideal' hf hf n)

section XPow

variable {R : Type*}

/-- The ideals $`(X^n)` of {lean}`R⟦X⟧` intersect in $`0`. -/
theorem iInf_span_X_pow_eq_bot [CommSemiring R] : ⨅ n : ℕ, Ideal.span {(X : R⟦X⟧) ^ n} = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot _).2 (ext fun m => ?_)
  rw [map_zero]
  exact X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.mem_iInf.1 hf (m + 1))) m m.lt_succ_self

/-- A power series is determined by its images in all the quotients $`R[\![X]\!] / (X^n)`. -/
theorem eq_of_forall_mk_span_X_pow_eq [CommRing R] {p q : R⟦X⟧}
    (h : ∀ n, Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ n}) p =
      Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ n}) q) : p = q := by
  have hmem : p - q ∈ ⨅ n : ℕ, Ideal.span {(X : R⟦X⟧) ^ n} :=
    Ideal.mem_iInf.2 fun n => Ideal.Quotient.eq.1 (h n)
  rwa [iInf_span_X_pow_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem

end XPow

end PowerSeries
