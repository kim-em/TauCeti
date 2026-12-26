/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.Perfectoid.Chart.Ring

import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Adic.Hom
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius and Weierstrass division on the ring of a chart

Let $`A` be a $`p`-adically complete ring in which $`p` is not a unit,
$`A^\flat = \operatorname{PreTilt}(A, p)` its tilt, and $`c` (a term of
{name}`TauCeti.Perfectoid.Chart` with parameters $`p`, $`A`, $`f`) a chart in
$`A_{\inf} = W(A^\flat)` with constant ring
$`\Lambda = W(\operatorname{frobeniusFixedSubring}(A^\flat, p, f))`, Teichmüller coordinate
$`z = [\varpi^\flat]`, distinguished element $`E = z^e A(z) + p`, and chart ring
$`S \subseteq A_{\inf}`, the range of {name}`TauCeti.Perfectoid.Chart.seriesMap` of $`c`.

From the chart axioms alone, $`W(A^\flat)` is $`z`-adically separated: $`p \mid \theta(z)^e` makes
$`A^\flat` $`\varpi^\flat`-adically complete, {name}`WittVector.isHausdorff_span_p_teichmuller` then
gives $`(p, [\varpi^\flat])`-adic separatedness, and $`(z) \le (p, z)` (the instance
{name}`TauCeti.Perfectoid.Chart.isHausdorff_span_z`). Hence the Witt-vector Frobenius $`\varphi` of
$`W(A^\flat)` satisfies
$`\varphi(\operatorname{seriesMap}_c(F)) = \operatorname{seriesMap}_c(\operatorname{map}(\varphi, \operatorname{expand}(p, F)))`
for every power series $`F \in \Lambda[\![X]\!]`, by {name}`RingHom.ext_powerSeries_of_isHausdorff`:
both sides are ring homomorphisms in $`F` that agree on constants ({name}`WittVector.map_frobenius`)
and send $`X` to $`z^p` ($`\varphi([\varpi^\flat]) = [\varpi^\flat]^p`). In particular $`\varphi`
preserves {name}`TauCeti.Perfectoid.Chart.S` of $`c` and restricts to a ring endomorphism
{forward}`TauCeti.Perfectoid.Chart.frobenius` of $`c` (a ring homomorphism from
{name}`TauCeti.Perfectoid.Chart.S` of $`c` to itself) with $`\operatorname{frobenius}_c(z) = z^p`,
and the iterates $`\operatorname{frobE}_c(n) = \operatorname{frobenius}_c^n(E)` satisfy
$`\operatorname{frobE}_c(n) = z^{p^n e} U + p` for a unit $`U` of $`S`.

When in addition $`A^\flat` is a domain and $`(p : A) \ne 0`, $`\Lambda` is a complete discrete
valuation ring with maximal ideal $`(p)` and {name}`TauCeti.Perfectoid.Chart.seriesEquiv` of $`c`
identifies $`\Lambda[\![X]\!] \simeq_{+*} S`. Transporting Mathlib's Weierstrass division
({name}`PowerSeries.exists_isWeierstrassDivision`) along
{name}`TauCeti.Perfectoid.Chart.seriesEquiv` of $`c` yields unique Weierstrass division in
{name}`TauCeti.Perfectoid.Chart.S` of $`c` by {forward}`TauCeti.Perfectoid.Chart.frobE` of $`c` and
$`n` with remainder a polynomial over $`\Lambda` of degree strictly less than $`p^n \cdot e`.

## Main definitions

* {forward}`TauCeti.Perfectoid.Chart.frobenius`: the restriction of the Witt-vector Frobenius to
  {name}`TauCeti.Perfectoid.Chart.S` of $`c`.
* {forward}`TauCeti.Perfectoid.Chart.frobE`: the element $`\varphi^n(E)` of $`S`.

## Main results

* {forward}`TauCeti.Perfectoid.Chart.frobenius_seriesMap`:
  $`\varphi(\operatorname{seriesMap}_c(F)) = \operatorname{seriesMap}_c(\operatorname{map}(\varphi, \operatorname{expand}(p, F)))`.
* {forward}`TauCeti.Perfectoid.Chart.frobenius_mem_S`: the Witt-vector Frobenius preserves
  {name}`TauCeti.Perfectoid.Chart.S` of $`c`.
* {forward}`TauCeti.Perfectoid.Chart.frobenius_z`,
  {forward}`TauCeti.Perfectoid.Chart.frobenius_iterate_z`: $`\varphi(z) = z^p` and
  $`\varphi^n(z) = z^{p^n}` in {name}`TauCeti.Perfectoid.Chart.S` of $`c`.
* {forward}`TauCeti.Perfectoid.Chart.frobE_eq`,
  {forward}`TauCeti.Perfectoid.Chart.z_dvd_frobE_sub_p`:
  $`\varphi^n(E) = z^{p^n \cdot e} \cdot \varphi^n(A(z)) + p` and $`z \mid \varphi^n(E) - p` in
  {name}`TauCeti.Perfectoid.Chart.S` of $`c`.
* {forward}`TauCeti.Perfectoid.Chart.existsUnique_frobE_dvd_sub`: unique Weierstrass division by
  {forward}`TauCeti.Perfectoid.Chart.frobE` of $`c` and $`n` in {name}`TauCeti.Perfectoid.Chart.S`
  of $`c` with remainder of degree $`< p^n \cdot e`.
* {forward}`TauCeti.Perfectoid.Chart.exists_frobE_dvd_sub_sum_z_pow`: every element of $`S` is
  congruent modulo {forward}`TauCeti.Perfectoid.Chart.frobE` of $`c` and $`n` to a $`\Lambda`-linear
  combination of $`1, z, \ldots, z^{p^n e - 1}`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §4.
* Adapted from the source's Frobenius-preserves-the-chart-ring lemma, the source's lemma computing
  the Frobenius on series, the source's Frobenius endomorphism, the source's definition of the
  iterates of the Frobenius on E, the source's divisibility lemma for these iterates minus p, the
  source's Weierstrass division theorem, and the source's lemma on remainders as combinations of
  powers of z in the file src/Lib/PadicHodge/Kisin/Charts.lean of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
  $`O_C` to a $`p`-adically complete ring $`A` with $`p` not a unit in $`A` (and
  $`\operatorname{IsDomain}(\operatorname{PreTilt}(A, p))` with $`(p : A) \ne 0` for Weierstrass
  division).
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

section Frobenius

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- On the image of {lean}`c.seriesMap`, the Witt-vector Frobenius applies
{name}`WittVector.frobenius` to coefficients and substitutes $`X^p` for {name}`X`. -/
@[simp]
theorem frobenius_seriesMap
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    WittVector.frobenius (c.seriesMap F) =
      c.seriesMap (PowerSeries.map WittVector.frobenius
        (PowerSeries.expand p hp.out.ne_zero F)) := by
  let φ : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
      WittVector p (PreTilt A p) :=
    WittVector.frobenius.comp c.seriesMap
  let ψ : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
      WittVector p (PreTilt A p) :=
    c.seriesMap.comp ((PowerSeries.map WittVector.frobenius).comp
      (PowerSeries.expand p hp.out.ne_zero).toRingHom)
  have hφX : φ X = c.z ^ p := by
    simp [φ, c.seriesMap_X_eq_z, c.z_def, frobenius_teichmuller]
  have hψX : ψ X = c.z ^ p := by
    simp [ψ, c.seriesMap_X_eq_z]
  have hC (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) : φ (C a) = ψ (C a) := by
    simp only [φ, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.map_C, PowerSeries.expand_C, c.seriesMap_C]
    exact (WittVector.map_frobenius (frobeniusFixedSubring (PreTilt A p) p f).subtype a).symm
  have hmem : φ X ∈ span {c.z} := by
    rw [hφX, mem_span_singleton]
    exact dvd_pow_self c.z hp.out.ne_zero
  simpa [φ, ψ] using RingHom.congr_fun
    (RingHom.ext_powerSeries_of_isHausdorff hC (hφX.trans hψX.symm) hmem) F

/-- The Witt-vector Frobenius of $`W(A^\flat)` maps the chart ring {lean}`c.S` into itself. -/
theorem frobenius_mem_S {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    WittVector.frobenius s ∈ c.S := by
  obtain ⟨F, rfl⟩ := c.mem_S.mp hs
  rw [c.frobenius_seriesMap]
  exact c.seriesMap_mem_S _

/-- The ring endomorphism of {lean}`c.S` obtained by restricting the Witt-vector Frobenius of
$`W(A^\flat)`. -/
noncomputable def frobenius : c.S →+* c.S :=
  WittVector.frobenius.restrict c.S c.S fun _ hs ↦ c.frobenius_mem_S hs

/-- Coercing {lean}`c.frobenius s` to $`W(A^\flat)` equals
{lean}`WittVector.frobenius (s : WittVector p (PreTilt A p))`. -/
@[simp]
theorem coe_frobenius_apply (s : c.S) :
    (c.frobenius s : WittVector p (PreTilt A p)) = WittVector.frobenius (s : WittVector p _) :=
  RingHom.coe_restrict_apply _ _ _ _ s

/-- Coercing {lean}`c.frobenius^[n] s` to $`W(A^\flat)` equals
{lean}`WittVector.frobenius^[n] (s : WittVector p (PreTilt A p))`. -/
@[simp]
theorem coe_frobenius_iterate_apply (n : ℕ) (s : c.S) :
    (c.frobenius^[n] s : WittVector p (PreTilt A p)) =
      WittVector.frobenius^[n] (s : WittVector p _) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_frobenius_apply, ih]

/-- The Frobenius of {lean}`c.S` sends {name}`z` to $`z^p`. -/
@[simp]
theorem frobenius_z :
    c.frobenius ⟨c.z, c.z_mem_S⟩ = ⟨c.z, c.z_mem_S⟩ ^ p := by
  apply Subtype.ext
  simp only [coe_frobenius_apply, Subring.coe_pow]
  rw [c.z_def, frobenius_teichmuller]

/-- The {lean}`n`-th iterate of the Frobenius of {lean}`c.S` sends {name}`z` to $`z^{p^n}`. -/
@[simp]
theorem frobenius_iterate_z (n : ℕ) :
    c.frobenius^[n] ⟨c.z, c.z_mem_S⟩ = ⟨c.z, c.z_mem_S⟩ ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, frobenius_z, ← pow_mul, mul_comm, ← pow_succ]

/-- The element $`\varphi^n(E)` of the chart ring {lean}`c.S`. -/
noncomputable def frobE (n : ℕ) : c.S :=
  (c.frobenius ^ n) ⟨c.E, c.E_mem_S⟩

/-- At $`n = 0`, {lean}`c.frobE 0` is {name}`E`. -/
@[simp]
theorem frobE_zero : c.frobE 0 = ⟨c.E, c.E_mem_S⟩ := by
  simp [frobE]

/-- {lean}`c.frobE (n + 1)` is {lean}`c.frobenius (c.frobE n)`. -/
theorem frobE_succ (n : ℕ) : c.frobE (n + 1) = c.frobenius (c.frobE n) := by
  simp only [frobE, RingHom.coe_pow, Function.iterate_succ_apply']

/-- Coercing {lean}`c.frobE n` to $`W(A^\flat)` equals {lean}`WittVector.frobenius^[n] c.E`. -/
@[simp]
theorem coe_frobE (n : ℕ) :
    (c.frobE n : WittVector p (PreTilt A p)) = WittVector.frobenius^[n] c.E := by
  simpa only [frobE, RingHom.coe_pow] using c.coe_frobenius_iterate_apply n ⟨c.E, c.E_mem_S⟩

/-- Coercing {lean}`c.frobE n` to $`W(A^\flat)` equals
{lean}`(WittVector.frobeniusEquiv p (PreTilt A p) ^ n) c.E`. -/
theorem coe_frobE_eq_frobeniusEquiv_pow (n : ℕ) :
    (c.frobE n : WittVector p (PreTilt A p)) =
      (WittVector.frobeniusEquiv p (PreTilt A p) ^ n) c.E := by
  rw [c.coe_frobE, RingAut.coe_pow, WittVector.frobeniusEquiv_apply]

/-- The {lean}`n`-fold shifted Fontaine map kills {lean}`c.frobE n`. -/
theorem fontaineThetaShifted_frobE (n : ℕ) :
    TauCeti.WittVector.fontaineThetaShifted A p n (c.frobE n) = 0 := by
  rw [c.coe_frobE_eq_frobeniusEquiv_pow n]
  exact (c.frobeniusEquiv_pow_E_dvd_iff n).mp dvd_rfl

/-- Explicit formula $`\varphi^n(E) = z^{p^n \cdot e} \cdot \varphi^n(A(z)) + p` in {lean}`c.S`. -/
theorem frobE_eq (n : ℕ) :
    c.frobE n =
      ⟨c.z, c.z_mem_S⟩ ^ (p ^ n * c.e) * c.frobenius^[n] c.unitSeriesS + p := by
  have hE : (⟨c.E, c.E_mem_S⟩ : c.S) = ⟨c.z, c.z_mem_S⟩ ^ c.e * c.unitSeriesS + p :=
    Subtype.ext (by simp [c.E_def])
  rw [frobE, hE, map_add, map_mul, map_pow, map_natCast, RingHom.coe_pow, frobenius_iterate_z,
    ← pow_mul]

private theorem pow_mul_e_ne_zero (n : ℕ) : p ^ n * c.e ≠ 0 :=
  mul_ne_zero (pow_ne_zero n hp.out.ne_zero) c.e_ne_zero

/-- The element {name}`z` divides $`\varphi^n(E) - p` in {lean}`c.S`. -/
theorem z_dvd_frobE_sub_p (n : ℕ) : ⟨c.z, c.z_mem_S⟩ ∣ c.frobE n - p := by
  rw [c.frobE_eq n, add_sub_cancel_right]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (c.pow_mul_e_ne_zero n)) _

end Frobenius

section Weierstrass

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f) [IsDomain (PreTilt A p)]

/-- Under {lean}`c.seriesEquiv`, {lean}`c.frobenius` corresponds to applying
{name}`WittVector.frobenius` to coefficients and expanding $`X \mapsto X^p`. -/
@[simp]
theorem frobenius_seriesEquiv (hpA : (p : A) ≠ 0)
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    c.frobenius (c.seriesEquiv hpA F) =
      c.seriesEquiv hpA (PowerSeries.map WittVector.frobenius
        (PowerSeries.expand p hp.out.ne_zero F)) :=
  Subtype.ext (by rw [coe_frobenius_apply, coe_seriesEquiv_apply, coe_seriesEquiv_apply,
    c.frobenius_seriesMap])

/-- Under {lean}`c.seriesEquiv`, {lean}`c.unitSeries` maps to {lean}`c.unitSeriesS`. -/
@[simp]
theorem seriesEquiv_unitSeries (hpA : (p : A) ≠ 0) :
    c.seriesEquiv hpA c.unitSeries = c.unitSeriesS :=
  Subtype.ext (by rw [coe_seriesEquiv_apply, coe_unitSeriesS])

/-- *Weierstrass division by $`\varphi^n(E)` in {lean}`c.S`.* When $`A^\flat` is a domain and
$`(p : A) \ne 0`, every element {lean}`(s : WittVector p (PreTilt A p)) ∈ c.S` has a unique
remainder $`r` of degree $`< p^n \cdot e` over $`\Lambda` such that
{lean}`fun r : PowerSeries (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) ↦ c.frobE n ∣ s - c.seriesEquiv hpA r`
in {lean}`c.S`. -/
theorem existsUnique_frobE_dvd_sub (hpA : (p : A) ≠ 0) (n : ℕ) (s : c.S) :
    ∃! r : Polynomial.degreeLT
        (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) (p ^ n * c.e),
      c.frobE n ∣ s - c.seriesEquiv hpA (r.val : _⟦X⟧) := by
  let : Field (frobeniusFixedSubring (PreTilt A p) p f) :=
    (isField_frobeniusFixedSubring (A := PreTilt A p) (p := p) c.f_ne_zero).toField
  let : PerfectRing (frobeniusFixedSubring (PreTilt A p) p f) p :=
    perfectRing_frobeniusFixedSubring (PreTilt A p) p f c.f_ne_zero
  set Λ := WittVector p (frobeniusFixedSubring (PreTilt A p) p f)
  set G : Λ⟦X⟧ := (c.seriesEquiv hpA).symm (c.frobE n) with hG_def
  set U : Λ⟦X⟧ := (c.seriesEquiv hpA).symm (c.frobenius^[n] c.unitSeriesS)
  have hU_map : IsUnit (U.map (IsLocalRing.residue Λ)) := by
    have hU : IsUnit U := by
      simpa only [U, RingHom.coe_pow] using
        (c.isUnit_unitSeriesS.map (c.frobenius ^ n)).map (c.seriesEquiv hpA).symm
    exact hU.map (PowerSeries.map (IsLocalRing.residue Λ))
  have hG_map : G.map (IsLocalRing.residue Λ) =
      X ^ (p ^ n * c.e) * U.map (IsLocalRing.residue Λ) := by
    have hG_eq : G = X ^ (p ^ n * c.e) * U + (p : Λ⟦X⟧) := by
      simp only [G, U, c.frobE_eq n, map_add, map_mul, map_pow, map_natCast, c.seriesEquiv_symm_z]
    have hp_res : (p : (IsLocalRing.ResidueField Λ)⟦X⟧) = 0 := by
      simpa [map_natCast] using congrArg C
        ((IsLocalRing.residue_eq_zero_iff (p : Λ)).mpr (WittVector.irreducible p).not_isUnit)
    simp [hG_eq, hp_res]
  have hG_ne : G.map (IsLocalRing.residue Λ) ≠ 0 :=
    hG_map ▸ mul_ne_zero (pow_ne_zero _ X_ne_zero) hU_map.ne_zero
  have hG_ord : (G.map (IsLocalRing.residue Λ)).order.toNat = p ^ n * c.e := by
    rw [hG_map, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_isUnit hU_map, add_zero, ENat.toNat_natCast]
  have : IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ := by
    rw [(WittVector.irreducible p).maximalIdeal_eq]; infer_instance
  have h_iff (r : Polynomial Λ) : c.frobE n ∣ s - c.seriesEquiv hpA (r : Λ⟦X⟧) ↔
      ∃ q : Λ⟦X⟧, (c.seriesEquiv hpA).symm s = G * q + r := by
    rw [← map_dvd_iff (c.seriesEquiv hpA).symm, map_sub, RingEquiv.symm_apply_apply, ← hG_def,
      dvd_def]
    exact exists_congr fun _ ↦ sub_eq_iff_eq_add
  obtain ⟨q, r, H⟩ := PowerSeries.exists_isWeierstrassDivision ((c.seriesEquiv hpA).symm s) hG_ne
  refine ⟨⟨r, Polynomial.mem_degreeLT.mpr (hG_ord ▸ H.degree_lt)⟩,
    (h_iff r).mpr ⟨q, H.eq_mul_add⟩, fun r' hr' ↦ ?_⟩
  obtain ⟨q', hq'⟩ := (h_iff r'.val).mp hr'
  exact Subtype.ext
    (H.elim hG_ne ⟨hG_ord.symm ▸ Polynomial.mem_degreeLT.mp r'.property, hq'⟩).2.symm

/-- Every element of {lean}`c.S` is congruent modulo {lean}`c.frobE n` to a $`\Lambda`-linear
combination of $`1, z, \ldots, z^{p^n e - 1}`. -/
theorem exists_frobE_dvd_sub_sum_z_pow (hpA : (p : A) ≠ 0) (n : ℕ) (s : c.S) :
    ∃ w : Fin (p ^ n * c.e) → WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      c.frobE n ∣ s - ∑ i : Fin (p ^ n * c.e),
        c.seriesEquiv hpA (C (w i)) * ⟨c.z, c.z_mem_S⟩ ^ i.val := by
  obtain ⟨⟨r, hr⟩, hdvd⟩ := (c.existsUnique_frobE_dvd_sub hpA n s).exists
  refine ⟨fun i ↦ r.coeff i.val, ?_⟩
  have hpoly : r = ∑ i : Fin (p ^ n * c.e), Polynomial.C (r.coeff i) * Polynomial.X ^ (i : ℕ) :=
    ((Polynomial.sum_fin (fun i a ↦ Polynomial.C a * Polynomial.X ^ i) (by simp)
      (Polynomial.mem_degreeLT.mp hr)).trans r.sum_C_mul_X_pow_eq).symm
  have hser : c.seriesEquiv hpA (r : _⟦X⟧) = ∑ i : Fin (p ^ n * c.e),
      c.seriesEquiv hpA (C (r.coeff i.val)) * ⟨c.z, c.z_mem_S⟩ ^ i.val := by
    conv_lhs => rw [hpoly]
    -- View the polynomial-to-power-series coercion as the ring hom `coeToPowerSeries.ringHom`.
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [map_sum, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, c.seriesEquiv_X]
  rwa [← hser]

end Weierstrass

end TauCeti.Perfectoid.Chart
