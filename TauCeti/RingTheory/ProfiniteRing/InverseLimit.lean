/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import TauCeti.RingTheory.Ideal.Span.Basic
public import TauCeti.RingTheory.ProfiniteRing
import TauCeti.RingTheory.Ideal.Quotient.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Characterization of profinite rings as inverse limits of finite quotients

A commutative ring $`R` is $`\mathbb{Z}`-adically profinite ({name}`TauCeti.IsProfiniteRing` $`R`)
if every sequence $`x : \mathbb{N} \to R` has a unique ultralimit along {lean}`Filter.hyperfilter ℕ`
for divisibility by nonzero integers. We identify
{name (full := TauCeti.IsProfiniteRing)}`IsProfiniteRing` $`R` with finiteness of every quotient
$`R / M R` ($`M : \mathbb{N}+`) and bijectivity of the canonical map into their inverse limit over
$`\mathbb{N}+` ordered by divisibility, and show independence of the non-principal ultrafilter on
$`\mathbb{N}`.

## Main definitions and results

* {forward (full := TauCeti.IsProfiniteRing.natQuotientLimit)}`natQuotientLimit`,
  {forward (full := TauCeti.IsProfiniteRing.mem_natQuotientLimit)}`mem_natQuotientLimit`,
  {forward (full := TauCeti.IsProfiniteRing.natQuotientLimitProj)}`natQuotientLimitProj`,
  {forward (full := TauCeti.IsProfiniteRing.natQuotientLimitProj_apply)}`natQuotientLimitProj_apply`,
  {forward (full := TauCeti.IsProfiniteRing.factor_comp_natQuotientLimitProj)}`factor_comp_natQuotientLimitProj`,
  {forward (full := TauCeti.IsProfiniteRing.natQuotientLimitLift)}`natQuotientLimitLift`,
  {forward (full := TauCeti.IsProfiniteRing.natQuotientLimitLift_apply_val)}`natQuotientLimitLift_apply_val`,
  {forward (full := TauCeti.IsProfiniteRing.natQuotientLimitProj_comp_natQuotientLimitLift)}`natQuotientLimitProj_comp_natQuotientLimitLift`,
  {forward (full := TauCeti.IsProfiniteRing.natQuotientLimit_hom_ext)}`natQuotientLimit_hom_ext`,
  {forward (full := TauCeti.IsProfiniteRing.toNatQuotientLimit)}`toNatQuotientLimit`,
  {forward (full := TauCeti.IsProfiniteRing.toNatQuotientLimit_apply_val)}`toNatQuotientLimit_apply_val`,
  {forward (full := TauCeti.IsProfiniteRing.natQuotientLimitProj_comp_toNatQuotientLimit)}`natQuotientLimitProj_comp_toNatQuotientLimit`,
  {forward (full := TauCeti.IsProfiniteRing.mk_eq_of_toNatQuotientLimit_eq)}`mk_eq_of_toNatQuotientLimit_eq`,
  {forward (full := TauCeti.IsProfiniteRing.equivNatQuotientLimit)}`equivNatQuotientLimit`,
  {forward (full := TauCeti.IsProfiniteRing.equivNatQuotientLimit_apply)}`equivNatQuotientLimit_apply`,
  {forward (full := TauCeti.IsProfiniteRing.mk_equivNatQuotientLimit_symm)}`mk_equivNatQuotientLimit_symm`:
  the inverse limit of $`R / M R` over $`M : \mathbb{N}+`, its universal property, and the canonical
  map.
* {forward (full := TauCeti.IsProfiniteRing.toNatQuotientLimit_bijective_of_forall_existsUnique_ultralim)}`toNatQuotientLimit_bijective_of_forall_existsUnique_ultralim`,
  {forward (full := TauCeti.IsProfiniteRing.forall_existsUnique_ultralim_of_finite_quotient_and_bijective)}`forall_existsUnique_ultralim_of_finite_quotient_and_bijective`,
  {forward (full := TauCeti.IsProfiniteRing.forall_existsUnique_ultralim_iff_finite_quotient_and_bijective)}`forall_existsUnique_ultralim_iff_finite_quotient_and_bijective`:
  characterization of unique $`u`-ultralimits modulo nonzero integers for any non-principal
  ultrafilter $`u` on $`\mathbb{N}`.
* {forward (full := TauCeti.IsProfiniteRing.isProfiniteRing_iff_finite_quotient_and_bijective)}`isProfiniteRing_iff_finite_quotient_and_bijective`,
  {forward (full := TauCeti.IsProfiniteRing.isProfiniteRing_iff_forall_ultrafilter)}`isProfiniteRing_iff_forall_ultrafilter`,
  {forward (full := TauCeti.IsProfiniteRing.isProfiniteRing_iff_exists_ultrafilter)}`isProfiniteRing_iff_exists_ultrafilter`:
  inverse-limit characterization and ultrafilter independence of
  {name (full := TauCeti.IsProfiniteRing)}`IsProfiniteRing` $`R`.

## Provenance

{name}`TauCeti.IsProfiniteRing` follows the source's profinite-ring definition in grh-lean
([https://github.com/lsernau/grh-lean][grhlean] at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/GaloisRep/BaseChange/Defs.lean][Defs]. The inverse-limit characterization and
ultrafilter independence are original to Tau Ceti.

[grhlean]: https://github.com/lsernau/grh-lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/Defs.lean
-/

public section

open Filter

namespace TauCeti.IsProfiniteRing

variable (R : Type*) [CommRing R]

/-- The inverse limit of $`R / M R` over $`M : \mathbb{N}+` ordered by divisibility. -/
def natQuotientLimit : Subring (∀ M : ℕ+, R ⧸ Ideal.span {(M.val : R)}) where
  carrier := {c | ∀ ⦃M N : ℕ+⦄ (h : M ∣ N),
    Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h)) (c N) = c M}
  mul_mem' {a b} ha hb _ _ h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  one_mem' _ _ _ := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb _ _ h := by simp only [Pi.add_apply, map_add, ha h, hb h]
  zero_mem' _ _ _ := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha _ _ h := by simp only [Pi.neg_apply, map_neg, ha h]

/-- Membership in {lean}`natQuotientLimit R` is compatibility under the quotient maps for
$`M \mid N`. -/
@[simp]
theorem mem_natQuotientLimit {c : ∀ M : ℕ+, R ⧸ Ideal.span {(M.val : R)}} :
    c ∈ natQuotientLimit R ↔ ∀ ⦃M N : ℕ+⦄ (h : M ∣ N),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (c N) = c M := by
  rfl

/-- The {lean}`M`-th coordinate projection from {lean}`natQuotientLimit R` to $`R / M R`. -/
def natQuotientLimitProj (M : ℕ+) :
    natQuotientLimit R →+* R ⧸ Ideal.span {(M.val : R)} :=
  (Pi.evalRingHom (fun M : ℕ+ ↦ R ⧸ Ideal.span {(M.val : R)}) M).comp
    (natQuotientLimit R).subtype

/-- Applying {lean}`natQuotientLimitProj R M` extracts the {lean}`M`-th coordinate. -/
@[simp]
theorem natQuotientLimitProj_apply (c : natQuotientLimit R) (M : ℕ+) :
    natQuotientLimitProj R M c = c.val M := by
  rfl

/-- Transition maps commute with the coordinate projections of {lean}`natQuotientLimit R`. -/
theorem factor_comp_natQuotientLimitProj {M N : ℕ+} (h : M ∣ N) :
    (Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))).comp
      (natQuotientLimitProj R N) = natQuotientLimitProj R M := by
  ext c
  exact c.property h

/-- Universal property of {lean}`natQuotientLimit R`: a compatible family of ring homomorphisms
$`f(M)` from $`S` to $`R / M R` lifts to a ring homomorphism {lean}`S →+* natQuotientLimit R`. -/
def natQuotientLimitLift {S : Type*} [NonAssocSemiring S]
    (f : ∀ M : ℕ+, S →+* R ⧸ Ideal.span {(M.val : R)})
    (hf : ∀ ⦃M N : ℕ+⦄ (h : M ∣ N) (s : S),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (f N s) = f M s) :
    S →+* natQuotientLimit R :=
  (RingHom.pi f).codRestrict (natQuotientLimit R) fun s _ _ h ↦ hf h s

/-- The {lean}`M`-th coordinate of {name}`natQuotientLimitLift` is {lean}`f M`. -/
@[simp]
theorem natQuotientLimitLift_apply_val {S : Type*} [NonAssocSemiring S]
    (f : ∀ M : ℕ+, S →+* R ⧸ Ideal.span {(M.val : R)})
    (hf : ∀ ⦃M N : ℕ+⦄ (h : M ∣ N) (s : S),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (f N s) = f M s) (s : S) (M : ℕ+) :
    (natQuotientLimitLift R f hf s).val M = f M s := by
  rfl

/-- Composing {name}`natQuotientLimitLift` with the {lean}`M`-th projection recovers {lean}`f M`. -/
@[simp]
theorem natQuotientLimitProj_comp_natQuotientLimitLift {S : Type*} [NonAssocSemiring S]
    (f : ∀ M : ℕ+, S →+* R ⧸ Ideal.span {(M.val : R)})
    (hf : ∀ ⦃M N : ℕ+⦄ (h : M ∣ N) (s : S),
      Ideal.Quotient.factor (Ideal.span_singleton_natCast_le_of_dvd (PNat.dvd_iff.mp h))
        (f N s) = f M s) (M : ℕ+) :
    (natQuotientLimitProj R M).comp (natQuotientLimitLift R f hf) = f M := by
  rfl

/-- Two ring homomorphisms into {lean}`natQuotientLimit R` are equal if their compositions with
all coordinate projections agree. -/
@[ext]
theorem natQuotientLimit_hom_ext {S : Type*} [NonAssocSemiring S]
    {g₁ g₂ : S →+* natQuotientLimit R}
    (h : ∀ M : ℕ+, (natQuotientLimitProj R M).comp g₁ = (natQuotientLimitProj R M).comp g₂) :
    g₁ = g₂ := by
  ext s M
  exact RingHom.congr_fun (h M) s

/-- The canonical ring homomorphism from {lean}`R` to {lean}`natQuotientLimit R`. -/
def toNatQuotientLimit : R →+* natQuotientLimit R :=
  natQuotientLimitLift R (fun M : ℕ+ ↦ Ideal.Quotient.mk (Ideal.span {(M.val : R)}))
    fun _ _ _ r ↦ Ideal.Quotient.factor_mk _ r

/-- The {lean}`M`-th component of {lean}`toNatQuotientLimit R r` is the residue class of {lean}`r`
modulo $`M R`. -/
@[simp]
theorem toNatQuotientLimit_apply_val (r : R) (M : ℕ+) :
    (toNatQuotientLimit R r).val M = Ideal.Quotient.mk (Ideal.span {(M.val : R)}) r := by
  rfl

/-- Composing {lean}`toNatQuotientLimit R` with the {lean}`M`-th projection gives the quotient map
to $`R / M R`. -/
@[simp]
theorem natQuotientLimitProj_comp_toNatQuotientLimit (M : ℕ+) :
    (natQuotientLimitProj R M).comp (toNatQuotientLimit R) =
      Ideal.Quotient.mk (Ideal.span {(M.val : R)}) := by
  rfl

variable {R}

/-- If {lean}`toNatQuotientLimit R r = c`, then the residue of {lean}`r` modulo $`M R` equals
{lean}`c.val M`. -/
theorem mk_eq_of_toNatQuotientLimit_eq {r : R} {c : natQuotientLimit R}
    (h : toNatQuotientLimit R r = c) (M : ℕ+) :
    Ideal.Quotient.mk (Ideal.span {(M.val : R)}) r = c.val M := by
  simpa only [natQuotientLimitProj_apply, toNatQuotientLimit_apply_val] using
    congrArg (natQuotientLimitProj R M) h

/-- Unique ultralimits along a non-principal ultrafilter on $`\mathbb{N}` imply
{lean}`toNatQuotientLimit R` is bijective. -/
theorem toNatQuotientLimit_bijective_of_forall_existsUnique_ultralim
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite)
    (h : ∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L) :
    Function.Bijective (toNatQuotientLimit R) := by
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨L, -, huniq⟩ := h fun _ ↦ 0
    have h0 : (0 : R) = L := huniq 0 fun _ _ ↦ .of_forall fun _ ↦ by simp
    have hsub : a - b = L := huniq (a - b) fun M hM ↦ .of_forall fun _ ↦ by
      have hmk := mk_eq_of_toNatQuotientLimit_eq hab ⟨M, Nat.pos_of_ne_zero hM⟩
      simpa only [toNatQuotientLimit_apply_val, PNat.mk_coe, zero_sub, dvd_neg] using
        Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mp hmk
    exact sub_eq_zero.mp (hsub.trans h0.symm)
  · obtain ⟨L, hL, -⟩ := h fun N ↦
      Function.surjInv Ideal.Quotient.mk_surjective (c.val ⟨N.factorial, Nat.factorial_pos N⟩)
    refine ⟨L, Subtype.ext (funext fun M ↦ ?_)⟩
    have hge : ∀ᶠ N in (u : Filter ℕ), M.val ≤ N :=
      hu (Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop M.val)
    obtain ⟨N, hN_le, hN_dvd⟩ := (hge.and (hL M.val M.ne_zero)).exists
    have hcompat := c.property (N := ⟨N.factorial, Nat.factorial_pos N⟩)
      (PNat.dvd_iff.mpr (Nat.dvd_factorial M.pos hN_le))
    rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective
      (c.val ⟨N.factorial, Nat.factorial_pos N⟩), Ideal.Quotient.factor_mk] at hcompat
    exact (Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mpr hN_dvd).symm.trans hcompat

/-- Finiteness of every $`R / M R` ($`M : \mathbb{N}+`) and bijectivity of
{lean}`toNatQuotientLimit R` imply unique ultralimits along every ultrafilter on $`\mathbb{N}`. -/
theorem forall_existsUnique_ultralim_of_finite_quotient_and_bijective
    (hfin : ∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)}))
    (hbij : Function.Bijective (toNatQuotientLimit R)) (u : Ultrafilter ℕ) (x : ℕ → R) :
    ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L := by
  have hpure (M : ℕ+) : ∃ a : R ⧸ Ideal.span {(M.val : R)},
      ∀ᶠ N in (u : Filter ℕ), Ideal.Quotient.mk _ (x N) = a := by
    have := hfin M
    exact Ultrafilter.eventually_exists_iff.mp (Filter.Eventually.of_forall fun N ↦ ⟨_, rfl⟩)
  choose c hc using hpure
  have hcompat : c ∈ natQuotientLimit R := fun M N _ ↦ by
    obtain ⟨k, hkM, hkN⟩ := ((hc M).and (hc N)).exists
    rw [← hkN, Ideal.Quotient.factor_mk, hkM]
  obtain ⟨L, hL⟩ := hbij.surjective ⟨c, hcompat⟩
  refine ⟨L, fun M hM ↦ (hc ⟨M, Nat.pos_of_ne_zero hM⟩).mono fun N hN ↦ ?_, fun L' hL' ↦ ?_⟩
  · exact Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mp
      (hN.trans (mk_eq_of_toNatQuotientLimit_eq hL ⟨M, Nat.pos_of_ne_zero hM⟩).symm)
  · refine hbij.injective (Subtype.ext (funext fun M ↦ ?_))
    obtain ⟨N, hN', hN⟩ := ((hL' M.val M.ne_zero).and (hc M)).exists
    exact (Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mpr hN').symm.trans
      (hN.trans (mk_eq_of_toNatQuotientLimit_eq hL M).symm)

/-- For any non-principal ultrafilter {lean}`u` on $`\mathbb{N}`, unique {lean}`u`-ultralimits
modulo nonzero integers are equivalent to finiteness of every $`R / M R` ($`M : \mathbb{N}+`) and
bijectivity of {lean}`toNatQuotientLimit R`. -/
theorem forall_existsUnique_ultralim_iff_finite_quotient_and_bijective
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite) :
    (∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L) ↔
      (∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)})) ∧
        Function.Bijective (toNatQuotientLimit R) :=
  ⟨fun h ↦ ⟨fun M ↦ finite_quotient_of_forall_exists_ultralim hu (fun x ↦ (h x).exists) M.ne_zero,
      toNatQuotientLimit_bijective_of_forall_existsUnique_ultralim hu h⟩,
    fun ⟨hfin, hbij⟩ ↦ forall_existsUnique_ultralim_of_finite_quotient_and_bijective hfin hbij u⟩

/-- {lean}`IsProfiniteRing R` holds iff every $`R / M R` ($`M : \mathbb{N}+`) is finite and
{lean}`toNatQuotientLimit R` is bijective. -/
theorem isProfiniteRing_iff_finite_quotient_and_bijective :
    IsProfiniteRing R ↔
      (∀ M : ℕ+, Finite (R ⧸ Ideal.span {(M.val : R)})) ∧
        Function.Bijective (toNatQuotientLimit R) :=
  ⟨fun h ↦ (forall_existsUnique_ultralim_iff_finite_quotient_and_bijective
      hyperfilter_le_cofinite).mp h.existsUnique_ultralim,
    fun h ↦ ⟨(forall_existsUnique_ultralim_iff_finite_quotient_and_bijective
      hyperfilter_le_cofinite).mpr h⟩⟩

/-- {lean}`IsProfiniteRing R` holds iff every sequence has a unique ultralimit along every
non-principal ultrafilter on $`\mathbb{N}`. -/
theorem isProfiniteRing_iff_forall_ultrafilter :
    IsProfiniteRing R ↔
      ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ cofinite →
        ∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L :=
  ⟨fun h _ hu ↦ (forall_existsUnique_ultralim_iff_finite_quotient_and_bijective hu).mpr
      (isProfiniteRing_iff_finite_quotient_and_bijective.mp h),
    fun h ↦ ⟨h (hyperfilter ℕ) hyperfilter_le_cofinite⟩⟩

/-- {lean}`IsProfiniteRing R` holds iff there exists a non-principal ultrafilter on $`\mathbb{N}`
giving unique ultralimits. -/
theorem isProfiniteRing_iff_exists_ultrafilter :
    IsProfiniteRing R ↔
      ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ cofinite ∧
        ∀ x : ℕ → R, ∃! L : R, ∀ M : ℕ, M ≠ 0 → ∀ᶠ N in (u : Filter ℕ), (M : R) ∣ x N - L :=
  ⟨fun h ↦ ⟨hyperfilter ℕ, hyperfilter_le_cofinite, h.existsUnique_ultralim⟩,
    fun ⟨_, hu, h⟩ ↦ isProfiniteRing_iff_finite_quotient_and_bijective.mpr
      ((forall_existsUnique_ultralim_iff_finite_quotient_and_bijective hu).mp h)⟩

variable (R) in
/-- A $`\mathbb{Z}`-adically profinite ring is canonically isomorphic to {lean}`natQuotientLimit R`.
-/
noncomputable def equivNatQuotientLimit [IsProfiniteRing R] : R ≃+* natQuotientLimit R :=
  RingEquiv.ofBijective (toNatQuotientLimit R)
    (isProfiniteRing_iff_finite_quotient_and_bijective.mp ‹_›).right

/-- Applying {lean}`equivNatQuotientLimit R` agrees with {lean}`toNatQuotientLimit R`. -/
@[simp]
theorem equivNatQuotientLimit_apply [IsProfiniteRing R] (r : R) :
    equivNatQuotientLimit R r = toNatQuotientLimit R r := by
  rfl

/-- The residue modulo $`M R` of {lean}`(equivNatQuotientLimit R).symm c` is the {lean}`M`-th
component {lean}`c.val M`. -/
@[simp]
theorem mk_equivNatQuotientLimit_symm [IsProfiniteRing R] (c : natQuotientLimit R) (M : ℕ+) :
    Ideal.Quotient.mk (Ideal.span {(M.val : R)}) ((equivNatQuotientLimit R).symm c) =
      c.val M :=
  mk_eq_of_toNatQuotientLimit_eq ((equivNatQuotientLimit R).apply_symm_apply c) M

end TauCeti.IsProfiniteRing
