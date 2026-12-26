/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Huber.Padic.Basic
public import TauCeti.RingTheory.Huber.Restricted.Comparison.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted power series over $`\mathbb{Z}_p`

The ring $`\mathbb{Z}_p\langle T_1, \ldots, T_n\rangle` of restricted power series over
$`\mathbb{Z}_p` — realised either as {name}`MvPowerSeries.IsRestricted.subring` at unit polyradius
or as {name}`TauCeti.Huber.restrictedMvPowerSeriesCompletion` of $`n` and $`\mathbb{Z}_p` — is
the coordinate ring of formal affine $`n`-space over $`\operatorname{Spf} \mathbb{Z}_p`. Unlike
$`\mathbb{Q}_p\langle T_1, \ldots, T_n\rangle`, neither carrier is a Tate ring: their topology is
$`(p)`-adic, so both are complete noetherian adic rings of finite ideal type, and reducing modulo
$`p^m` gives $`(\operatorname{ZMod}(p^m))[T_1, \ldots, T_n]` compatibly across the Gauss comparison.

## Main definitions and results

* {forward}`TauCeti.Huber.PadicInt.quotientSpanPowIsRestrictedEquivMvPolynomialZMod` and
  {forward}`TauCeti.Huber.PadicInt.quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod`: the
  ring isomorphisms
  $`\mathbb{Z}_p\langle T_1, \ldots, T_n\rangle / (p^m) \simeq_{+*} (\operatorname{ZMod}(p^m))[T_1, \ldots, T_n]`
  on both carriers.
* {forward (full := TauCeti.Huber.PadicInt.isAdic_span_p_isRestricted_subring)}`isAdic_span_p_isRestricted_subring`,
  {forward (full := TauCeti.Huber.PadicInt.isAdic_span_p_restrictedMvPowerSeriesCompletion)}`isAdic_span_p_restrictedMvPowerSeriesCompletion`,
  {forward (full := TauCeti.Huber.PadicInt.not_isTateRing_isRestricted_subring)}`not_isTateRing_isRestricted_subring`,
  and
  {forward (full := TauCeti.Huber.PadicInt.not_isTateRing_restrictedMvPowerSeriesCompletion)}`not_isTateRing_restrictedMvPowerSeriesCompletion`.
* {forward (full := TauCeti.Huber.PadicInt.coeff_quotientSpanPowIsRestrictedEquivMvPolynomialZMod_mk)}`coeff_quotientSpanPowIsRestrictedEquivMvPolynomialZMod_mk`,
  {forward (full := TauCeti.Huber.PadicInt.quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod_mk)}`quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod_mk`,
  and
  {forward (full := TauCeti.Huber.PadicInt.quotientSpanPowIsRestrictedEquivMvPolynomialZMod_quotientEquiv)}`quotientSpanPowIsRestrictedEquivMvPolynomialZMod_quotientEquiv`.

## References

* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique I_, Ch. 0, §7.5.1.
* T. Wedhorn, _Adic Spaces_, §§5.6 and 6.
-/

public section

namespace TauCeti.Huber.PadicInt

open IsLocalRing TauCeti.MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- The Gauss-normed restricted-series ring $`\mathbb{Z}_p\langle T_1, \ldots, T_n\rangle` carries
the $`(p)`-adic topology. -/
theorem isAdic_span_p_isRestricted_subring (n : ℕ) :
    IsAdic (Ideal.span {(p : MvPowerSeries.IsRestricted.subring (R := ℤ_[p])
      (fun _ : Fin n ↦ 1))}) := by
  rw [← _root_.PadicInt.map_maximalIdeal_eq_span_p (algebraMap ℤ_[p] _)]
  exact isAdic_map_algebraMap_isRestricted_subring (k := n) isAdic_maximalIdeal
    (maximalIdeal ℤ_[p]).fg_of_isNoetherianRing

/-- The completed Huber restricted-series ring over $`\mathbb{Z}_p` carries the $`(p)`-adic
topology. -/
theorem isAdic_span_p_restrictedMvPowerSeriesCompletion (n : ℕ) :
    IsAdic (Ideal.span {(p : restrictedMvPowerSeriesCompletion n ℤ_[p])}) := by
  rw [← _root_.PadicInt.map_maximalIdeal_eq_span_p (algebraMap ℤ_[p] _)]
  exact isAdic_map_algebraMap_restrictedMvPowerSeriesCompletion n isAdic_maximalIdeal
    (maximalIdeal ℤ_[p]).fg_of_isNoetherianRing

/-- $`\mathbb{Z}_p\langle T_1, \ldots, T_n\rangle` is not a Tate ring: its topology is adic for the
proper ideal $`(p)`. -/
theorem not_isTateRing_isRestricted_subring (n : ℕ) :
    ¬ IsTateRing (MvPowerSeries.IsRestricted.subring (R := ℤ_[p]) (fun _ : Fin n ↦ 1)) :=
  IsAdicRing.not_isTateRing

/-- The completed Huber restricted-series ring over $`\mathbb{Z}_p` is not a Tate ring. -/
theorem not_isTateRing_restrictedMvPowerSeriesCompletion (n : ℕ) :
    ¬ IsTateRing (restrictedMvPowerSeriesCompletion n ℤ_[p]) :=
  have := (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := ℤ_[p])).toEquiv.nontrivial
  IsAdicRing.not_isTateRing

private noncomputable def quotientMaximalIdealPowEquivZMod (m : ℕ) :
    (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m) ≃+* ZMod (p ^ m) :=
  (Ideal.quotEquivOfEq
    (by rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow])).trans
    (_root_.PadicInt.quotientSpanPowEquivZMod m)

/-- *Reduction of $`\mathbb{Z}_p\langle T_1, \ldots, T_n\rangle` modulo $`p^m` is
$`(\operatorname{ZMod}(p^m))[T_1, \ldots, T_n]`* on the Gauss-normed carrier. -/
noncomputable def quotientSpanPowIsRestrictedEquivMvPolynomialZMod (n m : ℕ) :
    (MvPowerSeries.IsRestricted.subring (R := ℤ_[p]) (fun _ : Fin n ↦ 1) ⧸
      Ideal.span {(p : MvPowerSeries.IsRestricted.subring (R := ℤ_[p])
        (fun _ : Fin n ↦ 1)) ^ m}) ≃+* MvPolynomial (Fin n) (ZMod (p ^ m)) :=
  ((Ideal.quotEquivOfEq (by
      rw [_root_.PadicInt.map_maximalIdeal_eq_span_p, Ideal.span_singleton_pow])).trans
    (quotientPowIsRestrictedEquivMvPolynomialQuotient (k := n) isAdic_maximalIdeal
      (maximalIdeal ℤ_[p]).fg_of_isNoetherianRing m).toRingEquiv).trans
    (MvPolynomial.mapEquiv (Fin n) (quotientMaximalIdealPowEquivZMod m))

/-- Reducing $`f \in \mathbb{Z}_p\langle T_1, \ldots, T_n\rangle` modulo $`p^m` applies
{name (full := _root_.PadicInt.toZModPow)}`PadicInt.toZModPow` at $`m` to each coefficient. -/
@[simp]
theorem coeff_quotientSpanPowIsRestrictedEquivMvPolynomialZMod_mk (n m : ℕ)
    (f : MvPowerSeries.IsRestricted.subring (R := ℤ_[p]) (fun _ : Fin n ↦ 1))
    (ν : Fin n →₀ ℕ) :
    (quotientSpanPowIsRestrictedEquivMvPolynomialZMod n m (Ideal.Quotient.mk _ f)).coeff ν =
      _root_.PadicInt.toZModPow m (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin n) ℤ_[p])) := by
  simp [quotientSpanPowIsRestrictedEquivMvPolynomialZMod, quotientMaximalIdealPowEquivZMod,
    MvPolynomial.coeff_map]

/-- *Reduction of {lean}`restrictedMvPowerSeriesCompletion n ℤ_[p]` modulo $`p^m` is
$`(\operatorname{ZMod}(p^m))[T_1, \ldots, T_n]`.* -/
noncomputable def quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod (n m : ℕ) :
    (restrictedMvPowerSeriesCompletion n ℤ_[p] ⧸
      Ideal.span {(p : restrictedMvPowerSeriesCompletion n ℤ_[p]) ^ m}) ≃+*
      MvPolynomial (Fin n) (ZMod (p ^ m)) :=
  ((Ideal.quotEquivOfEq (by
      rw [_root_.PadicInt.map_maximalIdeal_eq_span_p, Ideal.span_singleton_pow])).trans
    (quotientPowRestrictedCompletionEquivMvPolynomialQuotient (k := n) isAdic_maximalIdeal
      (maximalIdeal ℤ_[p]).fg_of_isNoetherianRing m).toRingEquiv).trans
    (MvPolynomial.mapEquiv (Fin n) (quotientMaximalIdealPowEquivZMod m))

/-- Reducing $`x \in \operatorname{restrictedMvPowerSeriesCompletion}(n, \mathbb{Z}_p)` modulo
$`p^m` applies {name (full := Ideal.restrictedCompletionReduction)}`restrictedCompletionReduction`
modulo $`(p^m)` followed by $`\operatorname{quotientSpanPowEquivZMod}(m)`. -/
@[simp]
theorem quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod_mk (n m : ℕ)
    (x : restrictedMvPowerSeriesCompletion n ℤ_[p]) :
    quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod n m (Ideal.Quotient.mk _ x) =
      MvPolynomial.map (_root_.PadicInt.quotientSpanPowEquivZMod m).toRingHom
        ((Ideal.span {(p : ℤ_[p]) ^ m}).restrictedCompletionReduction
          (by simpa only [← Ideal.span_singleton_pow, ← _root_.PadicInt.maximalIdeal_eq_span_p]
            using isAdic_maximalIdeal.isOpen_pow m) x) := by
  have hR : maximalIdeal ℤ_[p] ^ m = Ideal.span {(p : ℤ_[p]) ^ m} := by
    rw [_root_.PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  have hhom : (Ideal.quotEquivOfEq hR : _ →+* _) = Ideal.Quotient.factor (le_of_eq hR) := by
    ext q; simp
  simp only [quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod,
    quotientMaximalIdealPowEquivZMod, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.coe_toRingEquiv, quotientPowRestrictedCompletionEquivMvPolynomialQuotient_mk,
    MvPolynomial.mapEquiv_apply, RingEquiv.toRingHom_trans, ← MvPolynomial.map_map, hhom,
    RingEquiv.toRingHom_eq_coe]
  exact congrArg _ (map_restrictedCompletionReduction _ _ _ _)

/-- The {lean}`ZMod (p ^ m)`-polynomial quotient equivalences agree across {name}`Ideal.quotientMap`
of {name}`restrictedMvPowerSeriesCompletionGaussEquiv`. -/
@[simp]
theorem quotientSpanPowIsRestrictedEquivMvPolynomialZMod_quotientMap (n m : ℕ)
    (h : Ideal.span {(p : restrictedMvPowerSeriesCompletion n ℤ_[p]) ^ m} ≤
      Ideal.comap (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := ℤ_[p]) : _ →+* _)
        (Ideal.span {(p : MvPowerSeries.IsRestricted.subring (R := ℤ_[p])
          (fun _ : Fin n ↦ 1)) ^ m}))
    (q : restrictedMvPowerSeriesCompletion n ℤ_[p] ⧸
      Ideal.span {(p : restrictedMvPowerSeriesCompletion n ℤ_[p]) ^ m}) :
    quotientSpanPowIsRestrictedEquivMvPolynomialZMod n m
        (Ideal.quotientMap _
          (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := ℤ_[p]) : _ →+* _) h q) =
      quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod n m q := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp [quotientSpanPowIsRestrictedEquivMvPolynomialZMod,
    quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod]

/-- The {lean}`ZMod (p ^ m)`-polynomial quotient equivalences agree across
{name}`restrictedMvPowerSeriesCompletionGaussEquiv`. -/
theorem quotientSpanPowIsRestrictedEquivMvPolynomialZMod_quotientEquiv (n m : ℕ)
    (q : restrictedMvPowerSeriesCompletion n ℤ_[p] ⧸
      Ideal.span {(p : restrictedMvPowerSeriesCompletion n ℤ_[p]) ^ m}) :
    quotientSpanPowIsRestrictedEquivMvPolynomialZMod n m
        (Ideal.quotientEquiv _ _
          (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := ℤ_[p]))
          (by rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]) q) =
      quotientSpanPowRestrictedCompletionEquivMvPolynomialZMod n m q := by
  simp

end TauCeti.Huber.PadicInt
