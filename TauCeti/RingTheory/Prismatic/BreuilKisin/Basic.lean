/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.DeltaRing.Log.MonoidFrobenius
public import TauCeti.RingTheory.DeltaRing.PowerSeries
public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
public import TauCeti.RingTheory.WittVector.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The Breuil–Kisin $`\delta`-ring and its distinguished Eisenstein polynomials

For a perfect ring $`k` of characteristic $`p`, the Breuil–Kisin ring $`\mathfrak{S} = W(k)[[u]]`
carries the $`\delta`-structure whose Frobenius applies the Witt vector Frobenius to the
coefficients and sends $`u` to $`u^p` ({forward}`TauCeti.instDeltaRingPowerSeriesWittVector`, an
instance of {name}`TauCeti.DeltaRing.powerSeries`). The prelog chart $`\mathbb{N} \to \mathfrak{S}`,
$`n \mapsto u^n`, has a rank-one $`\delta_{\log}`-structure and intertwines multiplication by $`p`
on $`\mathbb{N}` with the ring Frobenius.

For a perfect field $`k`, every Eisenstein polynomial $`E \in W(k)[u]` at $`(p)` of positive degree
is distinguished in $`W(k)[[u]]` ({forward}`TauCeti.isDistinguished_coe_of_isEisensteinAt`): $`W(k)`
is a discrete valuation ring with uniformizer $`p`, so the constant coefficient of $`E` is $`p`
times a unit, and $`\delta` of it is a unit. By the general criterion
{name}`TauCeti.DeltaRing.isDistinguished_of_constantCoeff_eq_mul` (over a $`\delta`-ring on which
$`p` is a nonzerodivisor and lies in the Jacobson radical, a power series whose constant coefficient
is a unit multiple of $`p` is distinguished), $`E` is distinguished. Consequently
$`p \in (E, \varphi(E))`, the condition $`p \in I + \varphi(I) A` on the ideal $`I = (E)` of the
Breuil–Kisin prism.

## Main definitions

* {forward}`TauCeti.instDeltaRingPowerSeriesWittVector`: the $`\delta`-structure on $`W(k)[[u]]`.
* {forward}`TauCeti.BreuilKisin.prelogChart`: the power chart $`n \mapsto u^n`.
* {forward}`TauCeti.BreuilKisin.deltaLogStructure`: the $`\delta_{\log}`-structure with
  $`\delta_{\log} = 0` on this chart.

## Main results

* {forward}`TauCeti.frobenius_powerSeries_wittVector`,
  {forward}`TauCeti.frobenius_X_powerSeries_wittVector`: its Frobenius
  $`\sum a_n u^n \mapsto \sum \sigma(a_n) u^{p n}` and $`\varphi(u) = u^p`.
* {forward}`TauCeti.BreuilKisin.deltaLogStructure_deltaLog_apply` computes the logarithmic delta as
  zero; {forward}`TauCeti.BreuilKisin.isRankOne_deltaLogStructure` shows that the structure is rank
  one.
* {forward}`TauCeti.BreuilKisin.prelogChart_comp_powMonoidHom` applies
  {name}`TauCeti.DeltaLogStructure.IsRankOne.comp_powMonoidHom` to show that the chart intertwines
  the $`p`-th power map (multiplication by $`p` on $`\mathbb{N}`) with the ring Frobenius.
* {forward}`TauCeti.isDistinguished_powerSeries_wittVector_iff`: a power series over $`W(k)` is
  distinguished exactly when its constant coefficient is.
* {forward}`TauCeti.isDistinguished_coe_of_isEisensteinAt`: Eisenstein polynomials are
  distinguished.
* {forward}`TauCeti.natCast_mem_span_frobenius_of_isEisensteinAt`: $`p \in (E, \varphi(E))`.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Example 2.20 (4).
* T. Koshikawa, _Logarithmic prismatic cohomology I_, arXiv:2007.14037v3 (2022),
  §2, Remark 2.3.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti

open DeltaRing

section PerfectRing

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The $`\delta`-structure on the Breuil–Kisin ring $`W(k)[[u]]`, whose Frobenius applies the Witt
vector Frobenius to the coefficients and sends $`u` to $`u^p`. -/
noncomputable instance instDeltaRingPowerSeriesWittVector : DeltaRing p (WittVector p k)⟦X⟧ :=
  powerSeries p _ WittVector.isRegular_natCast

/-- The Frobenius of $`W(k)[[u]]` is $`\sum a_n u^n \mapsto \sum \sigma(a_n) u^{p n}`, for the Witt
vector Frobenius $`\sigma`. -/
theorem frobenius_powerSeries_wittVector :
    frobenius p (WittVector p k)⟦X⟧ =
      (PowerSeries.map WittVector.frobenius).comp
        (PowerSeries.expand p hp.out.ne_zero :
          (WittVector p k)⟦X⟧ →ₐ[WittVector p k] (WittVector p k)⟦X⟧) := by
  rw [← frobenius_wittVector]
  exact frobenius_powerSeries WittVector.isRegular_natCast

/-- The Frobenius of $`W(k)[[u]]` sends $`u` to $`u^p`. -/
@[simp]
theorem frobenius_X_powerSeries_wittVector :
    frobenius p (WittVector p k)⟦X⟧ PowerSeries.X = PowerSeries.X ^ p :=
  frobenius_X_powerSeries WittVector.isRegular_natCast

/-- In $`W(k)[[u]]`, $`\delta u = 0`. -/
@[simp]
theorem delta_X_powerSeries_wittVector :
    delta p (PowerSeries.X : (WittVector p k)⟦X⟧) = 0 :=
  delta_X_powerSeries WittVector.isRegular_natCast

/-- In $`W(k)[[u]]`, the constant coefficient of $`\delta f` is $`\delta` of the constant
coefficient of {lean}`f`. -/
@[simp]
theorem constantCoeff_delta_powerSeries_wittVector (f : (WittVector p k)⟦X⟧) :
    PowerSeries.constantCoeff (delta p f) = delta p (PowerSeries.constantCoeff f) :=
  constantCoeff_delta_powerSeries WittVector.isRegular_natCast f

/-- A power series over $`W(k)` is distinguished exactly when its constant coefficient is. -/
theorem isDistinguished_powerSeries_wittVector_iff (f : (WittVector p k)⟦X⟧) :
    IsDistinguished p f ↔ IsDistinguished p (PowerSeries.constantCoeff f) :=
  isDistinguished_powerSeries_iff WittVector.isRegular_natCast f

end PerfectRing

namespace BreuilKisin

/-- The prelog chart of $`W(k)[[u]]` sends $`n` to $`u^n`. -/
def prelogChart (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k] :
    Multiplicative ℕ →* (WittVector p k)⟦X⟧ :=
  powersHom _ PowerSeries.X

/-- Evaluating the chart at {lean}`n` gives the corresponding power of $`u`. -/
@[simp]
theorem prelogChart_apply (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    (n : Multiplicative ℕ) : prelogChart p k n = PowerSeries.X ^ n.toAdd :=
  powersHom_apply _ _

/-- For a perfect ring {lean}`k` of characteristic {lean}`p`, the Breuil–Kisin chart has the
$`\delta_{\log}`-structure with $`\delta_{\log} = 0` because $`\delta` vanishes on all powers of
$`u`. -/
def deltaLogStructure (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k] [CharP k p]
    [PerfectRing k p] : DeltaLogStructure p (prelogChart p k) :=
  DeltaLogStructure.ofDeltaEqZero fun n => by
    simpa only [prelogChart_apply] using delta_pow_eq_zero delta_X_powerSeries_wittVector n.toAdd

/-- The logarithmic delta of every element of the Breuil–Kisin chart is zero. -/
@[simp]
theorem deltaLogStructure_deltaLog_apply (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    [CharP k p] [PerfectRing k p] (n : Multiplicative ℕ) :
    (deltaLogStructure p k).deltaLog n = 0 :=
  DeltaLogStructure.deltaLog_ofDeltaEqZero _ n

/-- The Breuil–Kisin $`\delta_{\log}`-structure is rank one. -/
theorem isRankOne_deltaLogStructure (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    [CharP k p] [PerfectRing k p] : (deltaLogStructure p k).IsRankOne :=
  DeltaLogStructure.isRankOne_ofDeltaEqZero _

/-- The Breuil–Kisin chart intertwines the {lean}`p`-th power map of the monoid with Frobenius on
$`W(k)[[u]]` for perfect {lean}`k` of characteristic {lean}`p` (Koshikawa, *Logarithmic prismatic
cohomology I*, Remark 2.3). -/
theorem prelogChart_comp_powMonoidHom (p : ℕ) (k : Type*) [Fact p.Prime] [CommRing k]
    [CharP k p] [PerfectRing k p] :
    (prelogChart p k).comp (powMonoidHom p) =
      (frobenius p (WittVector p k)⟦X⟧ : _ →* _).comp (prelogChart p k) :=
  (isRankOne_deltaLogStructure p k).comp_powMonoidHom

end BreuilKisin

section PerfectField

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- *Eisenstein polynomials are distinguished.* For a perfect field {lean}`k` of characteristic
{lean}`p`, an Eisenstein polynomial $`E \in W(k)[u]` at $`(p)` of positive degree is distinguished
in the Breuil–Kisin $`\delta`-ring $`W(k)[[u]]`: its constant coefficient is {lean}`p` times a unit.
-/
theorem isDistinguished_coe_of_isEisensteinAt {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) :
    IsDistinguished p (E : (WittVector p k)⟦X⟧) := by
  have hirr := WittVector.irreducible p (k := k)
  obtain ⟨u, hu⟩ := hirr.associated_of_dvd
    ((hirr.maximalIdeal_eq ▸ hE).irreducible_coeff_zero hE₀)
    (Ideal.mem_span_singleton.mp (hE.mem hE₀))
  exact isDistinguished_of_constantCoeff_eq_mul WittVector.isRegular_natCast
    WittVector.p_mem_jacobson u.isUnit (by rw [Polynomial.constantCoeff_coe, ← hu, mul_comm])

/-- For an Eisenstein polynomial {lean}`E` of positive degree over $`W(k)`, $`p \in (E, \varphi(E))`
in the Breuil–Kisin $`\delta`-ring $`W(k)[[u]]`: the condition $`p \in I + \varphi(I) A` for
$`I = (E)`. -/
theorem natCast_mem_span_frobenius_of_isEisensteinAt {E : Polynomial (WittVector p k)}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree) :
    (p : (WittVector p k)⟦X⟧) ∈
      Ideal.span {(E : (WittVector p k)⟦X⟧), frobenius p (WittVector p k)⟦X⟧ E} :=
  (isDistinguished_coe_of_isEisensteinAt hE hE₀).natCast_mem_span_frobenius

end PerfectField

end TauCeti
