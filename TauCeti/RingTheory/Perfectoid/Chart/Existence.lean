/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.WittVector.KisinMap

import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.Primitive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Construction of charts in $`A_{\inf}`

Let $`A` be a $`p`-adically complete integral perfectoid ring
({name (full := TauCeti.Perfectoid.IsIntegralPerfectoid)}`IsIntegralPerfectoid` for $`p` and $`A`)
in which $`p` is not a unit, with tilt $`A^\flat = \operatorname{PreTilt}(A, p)` and constant ring
$`\Lambda = W(\operatorname{frobeniusFixedSubring}(A^\flat, p, f))`.

Given $`u \in A^\flat` such that $`A^\flat` is $`u`-adically complete and
$`\operatorname{untilt}(u)^e \cdot v = -p` for a unit $`v : A^x`, evaluating power series via the
Kisin map $`\operatorname{kisinMap}(p, \operatorname{subtype}, u)`, a ring homomorphism from
$`\Lambda[[X]]` to $`W(A^\flat)` built from the inclusion of
$`\operatorname{frobeniusFixedSubring}(A^\flat, p, f)` sends $`X` to $`[u]`. For any unit series
$`\mathrm{unitSeries} \in \Lambda[[X]]^\times` with
$`\theta(\operatorname{kisinMap}(\mathrm{unitSeries})) = v`, the element
$`E = [u]^e \cdot \operatorname{kisinMap}(\mathrm{unitSeries}) + p` is distinguished in
$`\ker \theta`, producing a chart $`\operatorname{Chart}(p, A, f)`
({forward}`TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg`). Whenever $`x : A` lies in the range of
$`\operatorname{untilt} : A^\flat \to A` and satisfies $`x^e \cdot v = -p`, $`x` lifts to
$`u \in A^\flat` with $`p \mid \operatorname{untilt}(u)^e` (so $`A^\flat` is $`u`-adically
complete), and every unit series lifting $`v` under $`\theta` yields a chart
({forward}`TauCeti.Perfectoid.Chart.exists_of_pow_mul_eq_neg`).

## Main results

* {forward}`TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg` (with
  {forward (full := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_seriesMap)}`ofUntiltPowMulEqNeg_seriesMap`,
  {forward (full := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_uniformizer)}`ofUntiltPowMulEqNeg_uniformizer`,
  {forward (full := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_e)}`ofUntiltPowMulEqNeg_e`,
  {forward (full := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_unitSeries)}`ofUntiltPowMulEqNeg_unitSeries`,
  {forward (full := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_z)}`ofUntiltPowMulEqNeg_z`):
  explicit constructor for $`\operatorname{Chart}(p, A, f)` from
  $`\operatorname{untilt}(u)^e \cdot v = -p` and a unit series lifting $`v` under $`\theta` via
  {name}`TauCeti.WittVector.kisinMap`.
* {forward}`TauCeti.Perfectoid.Chart.exists_of_pow_mul_eq_neg`: a power-series map $`\mathrm{ev}`
  with $`\theta(ev X) = x` that becomes a chart for every unit series lifting $`v` under $`\theta`,
  whenever $`x` lies in the range of {name}`PreTilt.untilt` and $`x^e \cdot v = -p`.

## Provenance

Adapted from the source's lemma on lifting algebra homomorphisms with prescribed image of X and the
source's chart existence lemma from a relation of the form x^e v = -p in
[src/Lib/PadicHodge/Kisin/Charts.lean][Charts] of grh-lean (https://github.com/lsernau/grh-lean at
commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from $`O_C` to arbitrary integral perfectoid rings $`A` using
{name}`TauCeti.WittVector.kisinMap` and
{name (full := TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished)}`IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  Remark 3.11 and §4.

[Charts]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Charts.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] [IsIntegralPerfectoid p A]

section OfUntiltPowMulEqNeg

variable {f : ℕ} (hf : f ≠ 0) {u : PreTilt A p} [IsAdicComplete (span {u}) (PreTilt A p)]
  {e : ℕ} {v : Aˣ} (h : u.untilt ^ e * v = -(p : A))
  (unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ)
  (hunit : fontaineTheta A p
    (TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
      unitSeries) = v)

/-- Construct {lean}`Chart p A f` over an integral perfectoid ring {lean}`A` from
{lean}`u.untilt ^ e * v = -p` and a unit power series lifting {lean}`v` under $`\theta` along
{name}`TauCeti.WittVector.kisinMap`. -/
noncomputable def ofUntiltPowMulEqNeg : Chart p A f where
  f_ne_zero := hf
  seriesMap := TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
  seriesMap_comp_C := TauCeti.WittVector.kisinMap_comp_C _ u
  uniformizer := u
  seriesMap_X := TauCeti.WittVector.kisinMap_X _ u
  e := e
  unitSeries := unitSeries
  ker_fontaineTheta := by
    have he : e ≠ 0 := by
      rintro rfl
      have hp1 : (p : A) ∣ 1 := by
        rw [← neg_dvd, ← h, pow_zero, one_mul]
        exact v.isUnit.dvd
      exact (Fact.out : ¬IsUnit (p : A)) (isUnit_of_dvd_one hp1)
    have hker : teichmuller p u ^ e *
        TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
          unitSeries + (p : WittVector p (PreTilt A p)) ∈
        RingHom.ker (fontaineTheta A p) := by
      rw [RingHom.mem_ker, map_add, map_mul, map_pow, fontaineTheta_teichmuller, hunit,
        map_natCast, h, neg_add_cancel]
    have hdist : (teichmuller p u ^ e *
        TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
          unitSeries + (p : WittVector p (PreTilt A p))).IsDistinguished := by
      rw [add_comm, ← map_pow (teichmuller p)]
      exact WittVector.isDistinguished_p_add_teichmuller_mul_of_isAdicComplete
        ((span {u}).pow_mem_of_mem (mem_span_singleton_self u) e (Nat.pos_of_ne_zero he)) _
    exact (IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished hker).mpr hdist

/-- The {name}`seriesMap` of {name}`ofUntiltPowMulEqNeg` is {name}`TauCeti.WittVector.kisinMap`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_seriesMap :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).seriesMap =
      TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u :=
  (rfl)

/-- The {name}`uniformizer` of {name}`ofUntiltPowMulEqNeg` is {lean}`u`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_uniformizer :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).uniformizer = u :=
  (rfl)

/-- The exponent {name}`e` of {name}`ofUntiltPowMulEqNeg` is {name}`e`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_e :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).e = e :=
  (rfl)

/-- The {name}`unitSeries` of {name}`ofUntiltPowMulEqNeg` is {name}`unitSeries`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_unitSeries :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).unitSeries = unitSeries :=
  (rfl)

/-- The uniformizer coordinate {name}`z` of {name}`ofUntiltPowMulEqNeg` is $`[u]`. -/
@[simp]
theorem ofUntiltPowMulEqNeg_z :
    (ofUntiltPowMulEqNeg hf h unitSeries hunit).z = teichmuller p u := by
  simp [Chart.z_def]

end OfUntiltPowMulEqNeg

/-- *Charts from an Eisenstein relation, given a unit series.* Over an integral perfectoid ring
{lean}`A`, if $`x : A` lies in the range of {name}`PreTilt.untilt` and satisfies
$`x^e \cdot v = -p`, then there exists $`\mathrm{ev}`, a ring homomorphism from $`\Lambda[[X]]` to
$`W(A^\flat)`, with $`\theta(ev X) = x` such that every unit series
$`\mathrm{unitSeries} \in \Lambda[[X]]^\times` with $`\theta(\mathrm{ev}(\mathrm{unitSeries})) = v`
completes $`\mathrm{ev}` to a chart {lean}`Chart p A f`. -/
theorem exists_of_pow_mul_eq_neg {f : ℕ} (hf : f ≠ 0)
    {x : A} (hx : x ∈ Set.range (PreTilt.untilt : PreTilt A p → A))
    {e : ℕ} {v : Aˣ} (h : x ^ e * v = -(p : A)) :
    ∃ ev : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
        WittVector p (PreTilt A p),
      fontaineTheta A p (ev X) = x ∧
      ∀ unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ,
        fontaineTheta A p (ev unitSeries) = v →
        ∃ c : Chart p A f,
          c.seriesMap = ev ∧ c.uniformizer.untilt = x ∧ c.e = e ∧ c.unitSeries = unitSeries := by
  obtain ⟨u, rfl⟩ := hx
  have hdvd : (p : A) ∣ u.untilt ^ e := by
    refine v.isUnit.dvd_mul_right.mp ?_
    rw [h, dvd_neg]
  have : IsAdicComplete (span {u}) (PreTilt A p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow hdvd
  refine ⟨TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u,
    by simp [TauCeti.WittVector.kisinMap_X, fontaineTheta_teichmuller],
    fun unitSeries hunit ↦ ⟨ofUntiltPowMulEqNeg hf h unitSeries hunit, by simp⟩⟩

end TauCeti.Perfectoid.Chart
