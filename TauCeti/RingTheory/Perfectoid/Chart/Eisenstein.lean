/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.Existence

import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.Polynomial.Eisenstein.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts in $`A_{\inf}` from Eisenstein polynomials

For a $`p`-adically complete integral perfectoid ring $`A` whose pretilt $`A^\flat` is a domain, the
constant ring $`\Lambda = W(\mathbb{F}_{[A, p, f]})` is a discrete valuation ring with uniformizer
$`p`. Applying {name}`Polynomial.IsEisensteinAt.exists_unitSeries_X_pow_mul_add_C_eq` to any monic
Eisenstein polynomial $`E \in \Lambda[X]` at $`(p)` of positive degree killed by
$`\theta \circ \operatorname{kisinMap}` at a uniformizer $`u \in A^\flat` yields a chart $`c`, a
{name}`TauCeti.Perfectoid.Chart` for $`p`, $`A`, $`f`,
({forward}`TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`) whose
{name}`TauCeti.Perfectoid.Chart.seriesMap` is {name}`TauCeti.WittVector.kisinMap`, whose
ramification degree is {name}`Polynomial.natDegree` of $`E`, whose distinguished element
{name}`TauCeti.Perfectoid.Chart.E` of $`c`, equal to $`z^{e} \cdot A(z) + p`, is a unit multiple of
the image of $`E`, and whose unit series satisfies $`(u^\sharp)^{e} \cdot \theta(A(z)) = -p`.

## Main results

* {forward}`TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`: constructs a
  {name}`TauCeti.Perfectoid.Chart` for $`p`, $`A`, $`f` from a monic Eisenstein polynomial
  $`E \in \Lambda[X]` killed by $`\theta \circ \operatorname{kisinMap}`, with
  {name}`TauCeti.Perfectoid.Chart.E` of $`c` a unit multiple of $`\operatorname{kisinMap}(E)` and
  $`\operatorname{untilt}(u)^{\operatorname{natDegree}(E)} \cdot \theta(\operatorname{seriesMap}_c(\operatorname{unitSeries}_c)) = -p`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §1.1.1 and §2.1.1.
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §4.
-/

public section

open Ideal Polynomial PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] [IsIntegralPerfectoid p A]

/-- *Charts from Eisenstein polynomials.* When $`A^\flat` is a domain and $`E \in \Lambda[X]` is a
monic Eisenstein polynomial at $`(p)` killed by $`\theta \circ \operatorname{kisinMap}` at a
uniformizer $`u \in A^\flat`, the Kisin map (a ring homomorphism from $`\Lambda[[X]]` to
$`W(A^\flat)`) completes to a chart $`c`, a {name}`TauCeti.Perfectoid.Chart` for $`p`, $`A`, $`f`,
whose distinguished element {name}`TauCeti.Perfectoid.Chart.E` of $`c`, equal to
$`z^{e} \cdot A(z) + p`, is a unit multiple of $`\operatorname{kisinMap}(E)` and whose unit series
satisfies
$`\operatorname{untilt}(u)^{\operatorname{natDegree}(E)} \cdot \theta(\operatorname{seriesMap}_c(\operatorname{unitSeries}_c)) = -p`.
-/
theorem exists_of_isEisensteinAt [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    {u : PreTilt A p} [IsAdicComplete (span {u}) (PreTilt A p)]
    {E : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))[X]}
    (hE : E.IsEisensteinAt (span {(p : WittVector p (frobeniusFixedSubring (PreTilt A p) p f))}))
    (hmo : E.Monic)
    (hroot : fontaineTheta A p
      (TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
        (E : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧)) = 0) :
    ∃ (c : Chart p A f) (uE : (WittVector p (PreTilt A p))ˣ),
      c.seriesMap =
        TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u ∧
      c.uniformizer = u ∧ c.e = E.natDegree ∧
      c.E = (uE : WittVector p (PreTilt A p)) * c.seriesMap (E : _⟦X⟧) ∧
      u.untilt ^ E.natDegree * fontaineTheta A p (c.seriesMap c.unitSeries) = -(p : A) := by
  have hdeg : 0 < E.natDegree := by
    refine hmo.natDegree_pos.mpr fun h1 ↦ ?_
    rw [h1, Polynomial.coe_one, map_one, map_one] at hroot
    have := subsingleton_of_zero_eq_one hroot.symm
    exact (Fact.out : ¬IsUnit (p : A)) (isUnit_of_subsingleton _)
  let _ : Field (frobeniusFixedSubring (PreTilt A p) p f) :=
    (TauCeti.isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have := TauCeti.finite_frobeniusFixedSubring (PreTilt A p) p f hf
  have hirr : Irreducible (p : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :=
    WittVector.irreducible p
  have hE' : E.IsEisensteinAt
      (IsLocalRing.maximalIdeal (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))) :=
    hirr.maximalIdeal_eq.symm ▸ hE
  obtain ⟨unitSeries, hunitEq⟩ := hE'.exists_unitSeries_X_pow_mul_add_C_eq hirr hmo hdeg
  set ι := TauCeti.WittVector.kisinMap p (frobeniusFixedSubring (PreTilt A p) p f).subtype u
  have hιEq : teichmuller p u ^ E.natDegree * ι unitSeries + (p : WittVector p (PreTilt A p)) =
      ι unitSeries * ι (E : _⟦X⟧) := by
    have hmap := congrArg ι hunitEq
    simpa only [map_add, map_mul, map_pow, ι, TauCeti.WittVector.kisinMap_X,
      TauCeti.WittVector.kisinMap_C, map_natCast] using hmap
  let v : Aˣ := Units.map ((fontaineTheta A p).comp ι).toMonoidHom unitSeries
  have hv : fontaineTheta A p (ι unitSeries) = v := by simp [v]
  have hrel : u.untilt ^ E.natDegree * v = -(p : A) := by
    have hθ := congrArg (fontaineTheta A p) hιEq
    simp only [map_add, map_mul, map_pow, fontaineTheta_teichmuller, map_natCast, hroot, mul_zero,
      hv] at hθ
    exact eq_neg_of_add_eq_zero_left hθ
  refine ⟨ofUntiltPowMulEqNeg hf hrel unitSeries hv, Units.map ι.toMonoidHom unitSeries,
    ofUntiltPowMulEqNeg_seriesMap .., ofUntiltPowMulEqNeg_uniformizer ..,
    ofUntiltPowMulEqNeg_e .., ?_, ?_⟩
  · simp only [Chart.E_def, ofUntiltPowMulEqNeg_z, ofUntiltPowMulEqNeg_e,
      ofUntiltPowMulEqNeg_seriesMap, ofUntiltPowMulEqNeg_unitSeries, Units.coe_map]
    exact hιEq
  · simp only [ofUntiltPowMulEqNeg_seriesMap, ofUntiltPowMulEqNeg_unitSeries]
    exact hrel

end TauCeti.Perfectoid.Chart
