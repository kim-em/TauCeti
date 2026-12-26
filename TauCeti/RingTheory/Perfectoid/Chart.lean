/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import scripts.DocRoles

set_option doc.verso true


/-!
# Charts in $`A_{\mathrm{inf}}`

Let $`A` be a $`p`-adically complete ring in which $`p` is not a unit,
$`A^\flat = \operatorname{PreTilt}(A, p)` its tilt, $`A_{\mathrm{inf}} = W(A^\flat)` and
$`\theta : A_{\mathrm{inf}} \to A` Fontaine's map. The motivating case is $`A = O_C`, the valuation
ring of $`\mathbb{C}_p`. For $`f \ge 1`, the _constants_ $`\mathbb{F}_{p^f} \subseteq A^\flat` are
the elements fixed by the $`p^f`-power Frobenius ({name}`TauCeti.frobeniusFixedSubring`), and
$`\Lambda = W(\mathbb{F}_{p^f})` maps into $`A_{\mathrm{inf}}` by functoriality of Witt vectors.
When $`A` is a domain, $`\mathbb{F}_{p^f}` is a finite field
({name}`TauCeti.isField_frobeniusFixedSubring`), with exactly $`p^f` elements when $`A^\flat` is
absolutely integrally closed, as it is for $`A = O_C`
({name (scope := "TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed")}`TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring`).

A _chart_ ({forward}`TauCeti.Perfectoid.Chart`) requires $`f \ne 0` and consists of a
$`\Lambda`-algebra map $`\Lambda[\![X]\!] \to A_{\mathrm{inf}}`, an element
$`\varpi^\flat \in A^\flat` with $`X \mapsto z = [\varpi^\flat]`, an integer $`e \ge 0` and a unit
$`A(X)` of $`\Lambda[\![X]\!]`, such that the image $`E = z^e A(z) + p` of $`X^e A(X) + p` generates
the kernel of $`\theta`. Its ring $`S \subseteq A_{\mathrm{inf}}` is the image of
$`\Lambda[\![X]\!]`. For $`A = O_C` the condition on
{forward (full := TauCeti.Perfectoid.Chart.E)}`E` says that
{forward (full := TauCeti.Perfectoid.Chart.E)}`E` is a unit multiple of the period $`\xi`
({forward}`TauCeti.Perfectoid.Chart.associated_E_xi`). A chart stands in for the embedding
$`W(k)[\![u]\!] \to A_{\mathrm{inf}}`, $`u \mapsto [\pi^\flat]`, attached to a uniformiser $`\pi` of
a $`p`-adic field and compatible $`p`-power roots of it.

Applying $`\theta` to {forward (full := TauCeti.Perfectoid.Chart.E)}`E` gives
$`\theta(z)^e \theta(A(z)) = -p` with $`\theta(A(z))` a unit of $`A`. Since $`p` is not a unit, this
forces $`e \ne 0` and shows that $`\theta(z)`, and hence
{forward (full := TauCeti.Perfectoid.Chart.z)}`z` and $`\varpi^\flat`, are not units; so a chart
need not require {forward (full := TauCeti.Perfectoid.Chart.z)}`z` to be a nonunit, as this follows
from the other conditions.

## Main definitions

* {forward}`TauCeti.Perfectoid.Chart`: a chart in $`A_{\mathrm{inf}}`.
* {forward}`TauCeti.Perfectoid.Chart.z`, {forward}`TauCeti.Perfectoid.Chart.E`,
  {forward}`TauCeti.Perfectoid.Chart.S`: the elements $`z = [\varpi^\flat]` and $`E = z^e A(z) + p`
  of $`A_{\mathrm{inf}}`, and the ring of the chart.

## Main results

* {forward}`TauCeti.Perfectoid.Chart.ext`: a chart is determined by its map,
  {forward (full := TauCeti.Perfectoid.Chart.e)}`e` and $`A(X)`.
* {forward}`TauCeti.Perfectoid.Chart.ker_fontaineTheta_eq_span_E`:
  {forward (full := TauCeti.Perfectoid.Chart.E)}`E` generates the kernel of $`\theta`, and
  {forward}`TauCeti.Perfectoid.Chart.associated_E_xi`: for $`A = O_C`,
  {forward (full := TauCeti.Perfectoid.Chart.E)}`E` is a unit multiple of $`\xi`.
* {forward}`TauCeti.Perfectoid.Chart.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_E`,
  {forward}`TauCeti.Perfectoid.Chart.frobeniusEquiv_pow_E_dvd_iff`: $`\varphi^n(E)` generates
  $`\ker \theta_n`, so $`\varphi^n(E) \mid a \leftrightarrow \theta_n(a) = 0`.
* {forward}`TauCeti.Perfectoid.Chart.untilt_pow_mul_fontaineTheta_unitSeries`:
  $`\theta(z)^e \theta(A(z)) = -p`, so $`p \mid \theta(z)^e`
  ({forward}`TauCeti.Perfectoid.Chart.natCast_dvd_untilt_uniformizer_pow`).
* {forward}`TauCeti.Perfectoid.Chart.isAdicComplete_span_uniformizer`,
  {forward}`TauCeti.Perfectoid.Chart.isHausdorff_span_z`: $`A^\flat` is $`\varpi^\flat`-adically
  complete and $`W(A^\flat)` is {forward (full := TauCeti.Perfectoid.Chart.z)}`z`-adically separated
  for every chart.
* {forward}`TauCeti.Perfectoid.Chart.isUnit_unitSeriesS`: $`A(z)` is a unit of
  {forward (full := TauCeti.Perfectoid.Chart.S)}`S`.
* {forward}`TauCeti.Perfectoid.Chart.e_ne_zero`, {forward}`TauCeti.Perfectoid.Chart.not_isUnit_z`:
  $`e \ne 0` and {forward (full := TauCeti.Perfectoid.Chart.z)}`z` is not a unit.
* {forward}`TauCeti.Perfectoid.Chart.uniformizer_ne_zero`,
  {forward}`TauCeti.Perfectoid.Chart.z_ne_zero`: when $`(p : A) \ne 0`, both $`\varpi^\flat` and
  {forward (full := TauCeti.Perfectoid.Chart.z)}`z` are nonzero.
* {forward}`TauCeti.Perfectoid.Chart.z_dvd_E_sub_p`,
  {forward}`TauCeti.Perfectoid.Chart.z_pow_mem_span_E_p`,
  {forward}`TauCeti.Perfectoid.Chart.seriesMap_eq_const_add_z_mul`,
  {forward}`TauCeti.Perfectoid.Chart.exists_eq_const_add_z_mul`: $`z \mid E - p`, $`z^e \in (E, p)`,
  and every $`s \in S` equals a constant in $`\Lambda` plus $`z \cdot t`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), for the embedding $`W(k)[\![u]\!] \to A_{\mathrm{inf}}`.
* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §4, for Breuil–Kisin rings inside $`A_{\mathrm{inf}}`.
* The definition follows the source's structure New.Lift.Chart of the formal proof grh-lean
  (https://github.com/lsernau/grh-lean,
  [src/Lib/PadicHodge/Kisin/Charts.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Charts.lean),
  Apache 2.0,
  Copyright 2026 Anthropic, PBC), with the condition on
  {forward (full := TauCeti.Perfectoid.Chart.E)}`E` stated through the kernel of $`\theta` instead
  of a chosen $`\xi`; {forward (full := TauCeti.Perfectoid.Chart.z_dvd_E_sub_p)}`z_dvd_E_sub_p`,
  {forward (full := TauCeti.Perfectoid.Chart.z_pow_mem_span_E_p)}`z_pow_mem_span_E_p`,
  {forward (full := TauCeti.Perfectoid.Chart.seriesMap_eq_const_add_z_mul)}`seriesMap_eq_const_add_z_mul`,
  and
  {forward (full := TauCeti.Perfectoid.Chart.exists_eq_const_add_z_mul)}`exists_eq_const_add_z_mul`
  are adapted from the source's lemma New.Lift.Chart.z\_dvd\_E\_sub\_p, the source's lemma
  New.Lift.Chart.z\_pow\_mem\_span, and the source's lemma
  New.Lift.Chart.exists\_eq\_const\_add\_z\_mul in the same file.
-/

public section

open PowerSeries WittVector

namespace TauCeti.Perfectoid

section Chart

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- A _chart_ in $`A_{\mathrm{inf}} = W(A^\flat)`, for $`A^\flat = \operatorname{PreTilt}(A, p)`,
with constants $`\Lambda = W(\mathbb{F}_{p^f})`, where $`\mathbb{F}_{p^f} \subseteq A^\flat` is the
subring of elements fixed by the $`p^f`-power Frobenius. It consists of a $`\Lambda`-algebra map
$`\Lambda[\![X]\!] \to A_{\mathrm{inf}}`, an element $`\varpi^\flat \in A^\flat` such that
$`X \mapsto z = [\varpi^\flat]`, an integer $`e \ge 0` and a unit $`A(X)` of {forward_lean}`Λ⟦X⟧`,
such that the image {forward (full := TauCeti.Perfectoid.Chart.E)}`E` of $`X^e A(X) + p` generates
the kernel of Fontaine's map $`\theta : A_{\mathrm{inf}} \to A`.

The image of {forward_lean}`Λ⟦X⟧` is the ring {forward}`TauCeti.Perfectoid.Chart.S` of the chart.
The conditions force $`e \ne 0` and that {forward (full := TauCeti.Perfectoid.Chart.z)}`z` is not a
unit ({forward}`TauCeti.Perfectoid.Chart.e_ne_zero`,
{forward}`TauCeti.Perfectoid.Chart.not_isUnit_z`). The constant-field exponent {lean}`f` is nonzero,
so the constants form a finite field when {lean}`A` is a domain. -/
structure Chart (f : ℕ) where
  /-- The constant-field exponent is positive. -/
  f_ne_zero : f ≠ 0
  /-- The map $`\Lambda[\![X]\!] \to A_{\mathrm{inf}}` of the chart. -/
  seriesMap : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+*
    WittVector p (PreTilt A p)
  /-- The map of the chart is $`\Lambda`-linear: on constants it is the inclusion
  $`\Lambda \to A_{\mathrm{inf}}`. -/
  seriesMap_comp_C :
    seriesMap.comp C = WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
  /-- The element $`\varpi^\flat` of the tilt with $`X \mapsto [\varpi^\flat]`. For the chart of a
  uniformiser $`\pi` of a {lean}`p`-adic field, $`\varpi^\flat` is a compatible system of
  {lean}`p`-power roots of $`\pi`. -/
  uniformizer : PreTilt A p
  /-- The map of the chart sends {name}`X` to the Teichmüller lift $`z = [\varpi^\flat]`. -/
  seriesMap_X : seriesMap X = teichmuller p uniformizer
  /-- The exponent {forward (full := TauCeti.Perfectoid.Chart.e)}`e` in $`E = z^e A(z) + p`. -/
  e : ℕ
  /-- The unit $`A(X)` in $`E = z^e A(z) + p`. -/
  unitSeries : ((WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)ˣ
  /-- The image $`E = z^e A(z) + p` of $`X^e A(X) + p` generates the kernel of $`\theta`. -/
  ker_fontaineTheta : RingHom.ker (fontaineTheta A p) =
    Ideal.span {teichmuller p uniformizer ^ e * seriesMap unitSeries + p}

namespace Chart

variable {p A} {f : ℕ} (c : Chart p A f)

/-- The element $`z = [\varpi^\flat]` of $`A_{\mathrm{inf}}`, the image of {name}`X` under the map
of the chart. -/
noncomputable def z : WittVector p (PreTilt A p) :=
  teichmuller p c.uniformizer

/-- The element $`E = z^e A(z) + p` of $`A_{\mathrm{inf}}`, the image of $`X^e A(X) + p`. -/
noncomputable def E : WittVector p (PreTilt A p) :=
  c.z ^ c.e * c.seriesMap c.unitSeries + p

/-- The ring $`S \subseteq A_{\mathrm{inf}}` of the chart: the image of {forward_lean}`Λ⟦X⟧`. -/
noncomputable def S : Subring (WittVector p (PreTilt A p)) :=
  c.seriesMap.range

/-- The element {name}`z` is the Teichmüller lift of $`\varpi^\flat`. -/
theorem z_def : c.z = teichmuller p c.uniformizer := (rfl)

/-- The element {name}`E` is $`z^e A(z) + p`. -/
theorem E_def : c.E = c.z ^ c.e * c.seriesMap c.unitSeries + p := (rfl)

/-- The ring of the chart is the image of {forward_lean}`Λ⟦X⟧`. -/
theorem S_def : c.S = c.seriesMap.range := (rfl)

/-- The map of the chart sends a constant $`a \in \Lambda` to its image in $`A_{\mathrm{inf}}`. -/
@[simp]
theorem seriesMap_C (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    c.seriesMap (C a) = WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a :=
  RingHom.congr_fun c.seriesMap_comp_C a

/-- The map of the chart sends {name}`X` to {name}`z`. -/
@[simp]
theorem seriesMap_X_eq_z : c.seriesMap X = c.z := by
  rw [c.seriesMap_X, z_def]

/-- The map of the chart sends $`X^e A(X) + p` to {name}`E`. -/
theorem seriesMap_X_pow_mul_add :
    c.seriesMap ((X : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) ^ c.e *
      c.unitSeries + p) = c.E := by
  rw [map_add, map_mul, map_pow, map_natCast, seriesMap_X_eq_z, E_def]

/-- *Extensionality for charts.* A chart is determined by its map, the exponent {name}`e` and the
unit $`A(X)`: the map determines $`\varpi^\flat` as the zeroth Witt coordinate of the image of
{name}`X`. -/
@[ext]
theorem ext {c d : Chart p A f} (hmap : c.seriesMap = d.seriesMap) (he : c.e = d.e)
    (hA : c.unitSeries = d.unitSeries) : c = d := by
  have hϖ : c.uniformizer = d.uniformizer := by
    rw [← teichmuller_coeff_zero p c.uniformizer, ← teichmuller_coeff_zero p d.uniformizer,
      ← c.seriesMap_X, ← d.seriesMap_X, hmap]
  cases c
  cases d
  simp_all

/-- Membership in the ring of a chart: being the image of a power series. -/
@[simp]
theorem mem_S {x : WittVector p (PreTilt A p)} : x ∈ c.S ↔ ∃ g, c.seriesMap g = x := by
  rw [S_def, RingHom.mem_range]

/-- The image of a power series lies in the ring of the chart. -/
theorem seriesMap_mem_S (g : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    c.seriesMap g ∈ c.S :=
  c.mem_S.mpr ⟨g, rfl⟩

/-- The unit power-series factor $`A(z)` $`=` {lean}`c.seriesMap c.unitSeries` as an element of
{lean}`c.S`. -/
noncomputable def unitSeriesS : c.S :=
  ⟨c.seriesMap c.unitSeries, c.seriesMap_mem_S _⟩

/-- Coercing {lean}`c.unitSeriesS` to $`W(A^\flat)` equals {lean}`c.seriesMap c.unitSeries`. -/
@[simp]
theorem coe_unitSeriesS :
    (c.unitSeriesS : WittVector p (PreTilt A p)) = c.seriesMap c.unitSeries := by
  simp [unitSeriesS]

/-- The factor {lean}`c.unitSeriesS` $`= A(z)` is a unit in {lean}`c.S`. -/
theorem isUnit_unitSeriesS : IsUnit c.unitSeriesS :=
  c.unitSeries.isUnit.map (c.seriesMap.codRestrict c.S c.seriesMap_mem_S)

/-- The constants $`\Lambda` lie in the ring of the chart. -/
theorem map_subtype_mem_S (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a ∈ c.S :=
  c.seriesMap_C a ▸ c.seriesMap_mem_S (C a)

/-- The element {name}`z` lies in the ring of the chart. -/
theorem z_mem_S : c.z ∈ c.S :=
  c.seriesMap_X_eq_z ▸ c.seriesMap_mem_S X

/-- The image of the chart generator {lean}`⟨c.z, c.z_mem_S⟩ : c.S` in
$`A_{\mathrm{inf}} = W(A^\flat)` is the Teichmüller lift {lean}`[c.uniformizer]`. -/
@[simp]
theorem algebraMap_z_S :
    algebraMap c.S (WittVector p (PreTilt A p)) ⟨c.z, c.z_mem_S⟩ = teichmuller p c.uniformizer := by
  simp [Algebra.algebraMap_eq_smul_one, Subring.smul_def, c.z_def]

/-- The element {name}`E` lies in the ring of the chart. -/
theorem E_mem_S : c.E ∈ c.S :=
  c.seriesMap_X_pow_mul_add ▸ c.seriesMap_mem_S _

/-- *{name}`E` generates the kernel of Fontaine's map.* -/
theorem ker_fontaineTheta_eq_span_E : RingHom.ker (fontaineTheta A p) = Ideal.span {c.E} := by
  rw [c.ker_fontaineTheta, E_def, z_def]

/-- For a chart {lean}`c`, $`\varphi^n(E)` generates the kernel of the {lean}`n`-fold shifted
Fontaine map $`\theta_n`. -/
theorem ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow_E (n : ℕ) :
    RingHom.ker (TauCeti.WittVector.fontaineThetaShifted A p n) =
      Ideal.span {(frobeniusEquiv p (PreTilt A p) ^ n) c.E} :=
  TauCeti.WittVector.ker_fontaineThetaShifted_eq_span_frobeniusEquiv_pow
    c.ker_fontaineTheta_eq_span_E n

/-- For a chart {lean}`c`, $`\varphi^n(E)` divides {lean}`a` in $`W(A^\flat)` if and only if
$`\theta_n(a) = 0`.
-/
theorem frobeniusEquiv_pow_E_dvd_iff (n : ℕ) {a : WittVector p (PreTilt A p)} :
    (frobeniusEquiv p (PreTilt A p) ^ n) c.E ∣ a ↔
      TauCeti.WittVector.fontaineThetaShifted A p n a = 0 :=
  TauCeti.WittVector.frobeniusEquiv_pow_dvd_iff_fontaineThetaShifted_eq_zero
    c.ker_fontaineTheta_eq_span_E n

/-- Fontaine's map kills {name}`E`. -/
@[simp]
theorem fontaineTheta_E : fontaineTheta A p c.E = 0 := by
  rw [← RingHom.mem_ker, ker_fontaineTheta_eq_span_E]
  exact Ideal.mem_span_singleton_self c.E

/-- Fontaine's map sends $`z = [\varpi^\flat]` to the untilt of $`\varpi^\flat`. -/
@[simp]
theorem fontaineTheta_z : fontaineTheta A p c.z = c.uniformizer.untilt := by
  rw [z_def, fontaineTheta_teichmuller]

/-- Fontaine's map sends the unit $`A(z)` to a unit of {lean}`A`. -/
theorem isUnit_fontaineTheta_unitSeries :
    IsUnit (fontaineTheta A p (c.seriesMap c.unitSeries)) :=
  (c.unitSeries.isUnit.map c.seriesMap).map (fontaineTheta A p)

/-- *The equation of a chart in {lean}`A`.* Applying Fontaine's map to {name}`E` gives
$`\theta(z)^e \theta(A(z)) = -p`, where $`\theta(z)` is the untilt of $`\varpi^\flat` and
$`\theta(A(z))` is a unit of {lean}`A`
({name}`TauCeti.Perfectoid.Chart.isUnit_fontaineTheta_unitSeries`). -/
theorem untilt_pow_mul_fontaineTheta_unitSeries :
    c.uniformizer.untilt ^ c.e * fontaineTheta A p (c.seriesMap c.unitSeries) = -p := by
  have h := c.fontaineTheta_E
  rw [E_def, map_add, map_mul, map_pow, map_natCast, fontaineTheta_z] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The chart equation $`\theta(z)^e \theta(A(z)) = -p` shows that {lean}`p` divides
$`(\varpi^{\flat\sharp})^e` in {lean}`A`. -/
theorem natCast_dvd_untilt_uniformizer_pow : (p : A) ∣ c.uniformizer.untilt ^ c.e :=
  c.isUnit_fontaineTheta_unitSeries.dvd_mul_right.mp
    (c.untilt_pow_mul_fontaineTheta_unitSeries ▸ dvd_neg.mpr dvd_rfl)

/-- Every chart makes the tilt $`A^\flat` $`\varpi^\flat`-adically complete, since
$`p \mid (\varpi^{\flat\sharp})^e`. -/
instance isAdicComplete_span_uniformizer :
    IsAdicComplete (Ideal.span {c.uniformizer}) (PreTilt A p) :=
  PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow c.natCast_dvd_untilt_uniformizer_pow

/-- Every chart makes $`W(A^\flat)` {name}`z`-adically separated: $`A^\flat` is
$`\varpi^\flat`-adically separated, so {name}`WittVector.isHausdorff_span_p_teichmuller` gives
$`(p, z)`-adic and hence {name}`z`-adic separatedness. -/
instance isHausdorff_span_z : IsHausdorff (Ideal.span {c.z}) (WittVector p (PreTilt A p)) := by
  have := isHausdorff_span_p_teichmuller (p := p) c.uniformizer
  have hle : Ideal.span {c.z} ≤
      Ideal.span {(p : WittVector p (PreTilt A p)), teichmuller p c.uniformizer} :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (c.z_def ▸ Ideal.subset_span (by simp)))
  exact IsHausdorff.of_le hle

/-- The untilt of $`\varpi^\flat` is not a unit of {lean}`A`: otherwise
$`-p = \theta(z)^e \theta(A(z))` would be one. -/
theorem not_isUnit_untilt_uniformizer : ¬IsUnit c.uniformizer.untilt := fun h ↦
  (Fact.out : ¬IsUnit (p : A)) <| (IsUnit.neg_iff _).mp <|
    c.untilt_pow_mul_fontaineTheta_unitSeries ▸ (h.pow c.e).mul c.isUnit_fontaineTheta_unitSeries

/-- The element $`\varpi^\flat` is not a unit of the tilt. -/
theorem not_isUnit_uniformizer : ¬IsUnit c.uniformizer := fun h ↦
  c.not_isUnit_untilt_uniformizer (h.map PreTilt.untilt)

/-- *The element {name}`z` is not a unit of $`A_{\mathrm{inf}}`.* -/
theorem not_isUnit_z : ¬IsUnit c.z := fun h ↦
  c.not_isUnit_untilt_uniformizer (c.fontaineTheta_z ▸ h.map (fontaineTheta A p))

/-- *The exponent of a chart is nonzero.* For $`e = 0` the equation of the chart would make
$`-p = \theta(A(z))` a unit of {lean}`A`. -/
theorem e_ne_zero : c.e ≠ 0 := fun he ↦ by
  have h := c.untilt_pow_mul_fontaineTheta_unitSeries
  rw [he, pow_zero, one_mul] at h
  exact (Fact.out : ¬IsUnit (p : A))
    ((IsUnit.neg_iff _).mp (h ▸ c.isUnit_fontaineTheta_unitSeries))

/-- When $`(p : A) \ne 0`, the uniformizer $`\varpi^\flat` of a chart is nonzero. -/
theorem uniformizer_ne_zero (hp : (p : A) ≠ 0) : c.uniformizer ≠ 0 := by
  intro h0
  have h := c.untilt_pow_mul_fontaineTheta_unitSeries
  rw [h0, PreTilt.untilt_zero, zero_pow c.e_ne_zero, zero_mul] at h
  exact hp (neg_eq_zero.mp h.symm)

/-- When $`(p : A) \ne 0`, the Teichmüller element $`z = [\varpi^\flat]` of a chart is nonzero. -/
theorem z_ne_zero (hp : (p : A) ≠ 0) : c.z ≠ 0 :=
  c.z_def ▸ teichmuller_ne_zero p (c.uniformizer_ne_zero hp)

/-- The element {name}`z` divides $`E - p` in $`W(A^\flat)`. -/
theorem z_dvd_E_sub_p : c.z ∣ c.E - p := by
  rw [c.E_def, add_sub_cancel_right]
  exact dvd_mul_of_dvd_left (dvd_pow_self c.z c.e_ne_zero) _

/-- The power $`z^e` lies in the ideal $`(E, p)` of $`W(A^\flat)`. -/
theorem z_pow_mem_span_E_p : c.z ^ c.e ∈ Ideal.span {c.E, (p : WittVector p (PreTilt A p))} := by
  have h : c.z ^ c.e = (c.E - p) * c.seriesMap (↑c.unitSeries⁻¹) := by
    rw [c.E_def, add_sub_cancel_right, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  rw [h]
  exact Ideal.mul_mem_right _ _
    (sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

/-- The image of a power series $`F \in \Lambda[\![X]\!]` under {lean}`c.seriesMap` decomposes as
the image of its constant term plus {lean}`c.z` times the image of its shifted series. -/
theorem seriesMap_eq_const_add_z_mul
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    c.seriesMap F =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype (constantCoeff F) +
        c.z * c.seriesMap (PowerSeries.mk fun n ↦ coeff (n + 1) F) := by
  conv_lhs => rw [F.eq_X_mul_shift_add_const]
  rw [map_add, map_mul, c.seriesMap_X_eq_z, c.seriesMap_C, add_comm]

/-- Every element of the chart ring {name}`S` is a constant in $`\Lambda` plus {name}`z` times an
element of {name}`S`. -/
theorem exists_eq_const_add_z_mul {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    ∃ (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f))
      (t : WittVector p (PreTilt A p)),
      t ∈ c.S ∧
        s = WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a + c.z * t := by
  obtain ⟨F, rfl⟩ := c.mem_S.mp hs
  exact ⟨constantCoeff F, c.seriesMap (PowerSeries.mk fun n ↦ coeff (n + 1) F),
    c.seriesMap_mem_S _, c.seriesMap_eq_const_add_z_mul F⟩

/-- The chart power-series map restricted in codomain to the chart ring {lean}`c.S`. -/
noncomputable def seriesMapS :
    (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ →+* c.S :=
  (RingEquiv.subringCongr c.S_def.symm).toRingHom.comp c.seriesMap.rangeRestrict

/-- Coercing {lean}`c.seriesMapS F` to $`W(A^\flat)` equals {lean}`c.seriesMap F`. -/
@[simp]
theorem coe_seriesMapS (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    (c.seriesMapS F : WittVector p (PreTilt A p)) = c.seriesMap F := by
  rfl

/-- {lean}`c.seriesMapS` is surjective onto {lean}`c.S`. -/
theorem seriesMapS_surjective : Function.Surjective c.seriesMapS :=
  (RingEquiv.subringCongr c.S_def.symm).surjective.comp c.seriesMap.rangeRestrict_surjective

/-- {lean}`c.seriesMapS` sends {name}`X` to {lean}`(⟨c.z, c.z_mem_S⟩ : c.S)`. -/
@[simp]
theorem seriesMapS_X : c.seriesMapS X = ⟨c.z, c.z_mem_S⟩ :=
  Subtype.ext c.seriesMap_X_eq_z

end Chart

end Chart

section PerfectoidField

open scoped _root_.NormedField Valued

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C] [Fact ¬IsUnit (p : 𝒪[C])]
  [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) 𝒪[C]] {f : ℕ}

/-- *{name (full := TauCeti.Perfectoid.Chart.E)}`E` is a unit multiple of $`\xi`.* For the valuation
ring $`O_C` of a complete perfectoid nonarchimedean field and $`\varepsilon \in O_C^\flat` such that
the untilt of $`\varepsilon^{1 / p}` is a primitive {lean}`p`-th root of unity, the element
{name (full := TauCeti.Perfectoid.Chart.E)}`E` of a chart is a unit multiple of the period $`\xi`
attached to {lean}`ε`. -/
theorem Chart.associated_E_xi (c : Chart p 𝒪[C] f) (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p) :
    Associated c.E (xi p ε) :=
  (PreTilt.ker_fontaineTheta_eq_span_iff_associated_xi ε hε).mp c.ker_fontaineTheta_eq_span_E

/-- For a chart {lean}`c` in $`W(\mathcal{O}_C^\flat)`, the product $`E \cdot \varphi^{-1}(\mu)` is
associated to $`\mu`. -/
theorem Chart.associated_E_mul_frobeniusEquiv_symm_mu (c : Chart p 𝒪[C] f) (ε : PreTilt 𝒪[C] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[C] p) p).symm ε)) p) :
    Associated (c.E * (WittVector.frobeniusEquiv p (PreTilt 𝒪[C] p)).symm (mu p ε))
      (mu p ε) := by
  conv_rhs => rw [mu_eq_xi_mul_frobeniusEquiv_symm p ε]
  exact (c.associated_E_xi ε hε).mul_right _

end PerfectoidField

end TauCeti.Perfectoid
