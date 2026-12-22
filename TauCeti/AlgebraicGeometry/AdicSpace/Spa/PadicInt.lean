/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.DiscreteValuationRing
public import TauCeti.RingTheory.Huber.Padic.Basic

import Mathlib.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# The adic spectrum of $`\mathbb{Z}_p`

The $`p`-adic integers form a Huber ring that is not Tate
({name}`TauCeti.Huber.PadicInt.not_isTateRing`), and their adic spectrum shows the difference: it
has a non-analytic point. Precisely, $`\operatorname{Cont}(\mathbb{Z}_p)` has exactly two points,
the $`p`-adic valuation $`\eta` (the adic valuation
{name (full := IsDedekindDomain.HeightOneSpectrum.intValuation)}`intValuation` of the maximal ideal
$`p\mathbb{Z}_p`) and the trivial valuation $`s` of the maximal ideal, the first analytic and the
second not. Since $`\mathbb{Z}` is dense in $`\mathbb{Z}_p`, every continuous valuation is at most
$`1` on $`\mathbb{Z}_p`, so
$`\operatorname{Spa}(\mathbb{Z}_p, A^+) = \operatorname{Cont}(\mathbb{Z}_p)` for every plus ring
$`A^+`. These are the discrete valuation ring results of
{module}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.DiscreteValuationRing` for $`R = \mathbb{Z}_p`.

## Main results

* {forward}`TauCeti.ValuationSpectrum.cont_padicInt`:
  $`\operatorname{Cont}(\mathbb{Z}_p) = \{\eta, s\}`.
* {forward}`TauCeti.ValuationSpectrum.spa_padicInt`:
  $`\operatorname{Spa}(\mathbb{Z}_p, A^+) = \{\eta, s\}` for every subring $`A^+`.
* {forward}`TauCeti.ValuationSpectrum.spaAnalytic_padicInt`: the analytic locus of
  $`\operatorname{Spa}(\mathbb{Z}_p, A^+)` is $`\{\eta\}`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Definition 7.23 for
  $`\operatorname{Spa}` and Definition 7.39 for analytic points.
-/

public section

namespace TauCeti.ValuationSpectrum

open IsLocalRing

variable {p : ℕ} [Fact p.Prime]

/-- *The continuous valuations on $`\mathbb{Z}_p`*: $`\operatorname{Cont}(\mathbb{Z}_p)` consists of
the {lean}`p`-adic valuation and the trivial valuation of the maximal ideal. -/
theorem cont_padicInt :
    cont ℤ_[p] = {ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation,
      trivialSection (⊤ : PrimeSpectrum ℤ_[p])} := by
  rw [← spa_eq_cont_of_denseRange_intCast PadicInt.denseRange_intCast ⊤,
    IsDiscreteValuationRing.spa_top_eq Huber.PadicInt.isAdic_maximalIdeal]

/-- *The adic spectrum of $`\mathbb{Z}_p`*: for every plus ring $`A^+`,
$`\operatorname{Spa}(\mathbb{Z}_p, A^+)` consists of the {lean}`p`-adic valuation and the trivial
valuation of the maximal ideal. -/
theorem spa_padicInt (Aplus : Subring ℤ_[p]) :
    spa Aplus = {ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation,
      trivialSection (⊤ : PrimeSpectrum ℤ_[p])} := by
  rw [spa_eq_cont_of_denseRange_intCast PadicInt.denseRange_intCast, cont_padicInt]

/-- *The analytic locus of $`\operatorname{Spa}(\mathbb{Z}_p, A^+)`* is the single point of the
{lean}`p`-adic valuation, for every plus ring $`A^+`; the trivial valuation of the maximal ideal is
a non-analytic point. -/
theorem spaAnalytic_padicInt (Aplus : Subring ℤ_[p]) :
    spaAnalytic Aplus =
      {ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation} := by
  have hR := Huber.PadicInt.isAdic_maximalIdeal (p := p)
  rw [spaAnalytic_def, spa_padicInt, ← IsDiscreteValuationRing.spa_top_eq hR, ← spaAnalytic_def,
    IsDiscreteValuationRing.spaAnalytic_top_eq hR]

end TauCeti.ValuationSpectrum
