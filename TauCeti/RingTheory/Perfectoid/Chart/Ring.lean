/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart

import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.WittVector.Domain
import TauCeti.RingTheory.WittVector.MapEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity and power-series isomorphism for the ring of a chart

Let $`A` be a $`p`-adically complete ring in which $`p` is not a unit, with tilt
$`A^\flat = \operatorname{PreTilt}(A, p)`, and let $`c`, a term of {name}`TauCeti.Perfectoid.Chart`
with parameters $`p`, $`A`, $`f`, be a chart in $`A_{\inf} = W(A^\flat)` with constant ring
$`\Lambda = W(\operatorname{frobeniusFixedSubring}(A^\flat, p, f))` (equal to $`W(\mathbb{F}_{p^f})`
when $`A^\flat` is absolutely integrally closed, as for $`A = O_C`), uniformizer
$`z = [\varpi^\flat]`, and chart ring $`S \subseteq A_{\inf}`, the range of
{name}`TauCeti.Perfectoid.Chart.seriesMap` for $`c`.

When $`A^\flat` is a domain (for instance $`A = O_C`, whose tilt $`O_C^\flat` is a valuation ring)
and $`(p : A) \ne 0`, this file proves that the series map of $`c`, a ring homomorphism from
$`\Lambda[[X]]` to $`A_{\inf}`, is injective and therefore induces a ring isomorphism
$`\Lambda[[X]] \simeq_{+*} S`. The proof factors a nonzero power series as $`X^n \cdot G` with
nonzero constant term and reduces modulo a maximal ideal $`M \subseteq A^\flat` containing the
nonunit $`\varpi^\flat`: reduction kills $`z = [\varpi^\flat]`, while it is injective on the field
$`\operatorname{frobeniusFixedSubring}(A^\flat, p, f)` and hence on $`\Lambda`.

## Main definitions

* {forward}`TauCeti.Perfectoid.Chart.seriesEquiv`: when $`A^\flat` is a domain and $`(p : A) \ne 0`,
  the ring isomorphism $`\Lambda[[X]] \simeq_{+*} S`, with $`S` the subring
  {name}`TauCeti.Perfectoid.Chart.S` of $`c`, induced by {name}`TauCeti.Perfectoid.Chart.seriesMap`
  of $`c`.

## Main results

* {forward}`TauCeti.Perfectoid.Chart.seriesMap_injective`: when $`A^\flat` is a domain and
  $`(p : A) \ne 0`, the series map of $`c`, a ring homomorphism from $`\Lambda[[X]]` to $`A_{\inf}`,
  is injective.
* {forward}`TauCeti.Perfectoid.Chart.coe_seriesEquiv_apply`,
  {forward}`TauCeti.Perfectoid.Chart.seriesEquiv_X`,
  {forward}`TauCeti.Perfectoid.Chart.seriesEquiv_symm_seriesMap`,
  {forward}`TauCeti.Perfectoid.Chart.seriesEquiv_symm_z`: evaluation of
  {forward (full := TauCeti.Perfectoid.Chart.seriesEquiv)}`seriesEquiv` and its inverse.

## References

* M. Kisin, _Crystalline representations and F-crystals_, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  §4.
* Adapted from the source's version of {forward}`TauCeti.Perfectoid.Chart.seriesMap_injective` and
  the source's version of {forward}`TauCeti.Perfectoid.Chart.seriesEquiv` in the file
  src/Lib/PadicHodge/Kisin/Charts.lean of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), generalized from $`O_C` to a $`p`-adically complete ring $`A` with
  $`p` not a unit in $`A`, $`(p : A) \ne 0`, and {name}`PreTilt` of $`A` at $`p` a domain.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f) [IsDomain (PreTilt A p)]

/-- *Injectivity of the chart map $`\Lambda[[X]] \to A_{\inf}`.* When $`A^\flat` is a domain and
$`(p : A) \ne 0`, {lean}`c.seriesMap` is injective. -/
theorem seriesMap_injective (hp : (p : A) ≠ 0) : Function.Injective c.seriesMap := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (span {c.uniformizer})
    (by rw [ne_eq, span_singleton_eq_top]; exact c.not_isUnit_uniformizer)
  let res : PreTilt A p →+* PreTilt A p ⧸ M := Ideal.Quotient.mk M
  have hres_z : WittVector.map res c.z = 0 := by
    rw [c.z_def, map_teichmuller,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (mem_span_singleton_self _)), teichmuller_zero]
  have hres_const : Function.Injective
      (WittVector.map (p := p) (res.comp (frobeniusFixedSubring (PreTilt A p) p f).subtype)) := by
    let : Field (frobeniusFixedSubring (PreTilt A p) p f) :=
      (isField_frobeniusFixedSubring (A := PreTilt A p) (p := p) c.f_ne_zero).toField
    exact WittVector.map_injective (p := p) _ (RingHom.injective _)
  refine (injective_iff_map_eq_zero _).mpr fun F hF ↦ ?_
  have hG : c.seriesMap F.divXPowOrder = 0 := by
    have hmul := congrArg c.seriesMap F.X_pow_order_mul_divXPowOrder
    rw [map_mul, map_pow, c.seriesMap_X_eq_z, hF] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (c.z_ne_zero hp))
  have hconst : WittVector.map (p := p) (res.comp (frobeniusFixedSubring (PreTilt A p) p f).subtype)
      (constantCoeff F.divXPowOrder) = 0 := by
    have h1 := congrArg (WittVector.map res) (c.seriesMap_eq_const_add_z_mul F.divXPowOrder)
    rw [hG, map_zero, map_add, map_mul, hres_z, zero_mul, add_zero] at h1
    rw [WittVector.map_comp, RingHom.comp_apply]
    exact h1.symm
  exact constantCoeff_divXPowOrder_eq_zero_iff.mp
    (hres_const (hconst.trans (map_zero _).symm))

/-- When $`A^\flat` is a domain and $`(p : A) \ne 0`, the ring isomorphism
$`\Lambda[[X]] \simeq_{+*} S` induced by {lean}`c.seriesMap`. -/
noncomputable def seriesEquiv (hp : (p : A) ≠ 0) :
    (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ ≃+* c.S :=
  RingEquiv.ofBijective c.seriesMapS
    ⟨fun _ _ h ↦ c.seriesMap_injective hp
        (by simpa [Chart.coe_seriesMapS] using congrArg Subtype.val h),
      c.seriesMapS_surjective⟩

/-- Coercing {lean}`c.seriesEquiv hp F` to $`W(A^\flat)` equals {lean}`c.seriesMap F`. -/
@[simp]
theorem coe_seriesEquiv_apply (hp : (p : A) ≠ 0)
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    (c.seriesEquiv hp F : WittVector p (PreTilt A p)) = c.seriesMap F := by
  exact c.coe_seriesMapS F

/-- {lean}`c.seriesEquiv hp` sends {name}`X` to {lean}`(⟨c.z, c.z_mem_S⟩ : c.S)`. -/
@[simp]
theorem seriesEquiv_X (hp : (p : A) ≠ 0) :
    c.seriesEquiv hp X = ⟨c.z, c.z_mem_S⟩ :=
  Subtype.ext (by rw [coe_seriesEquiv_apply, c.seriesMap_X_eq_z])

/-- The inverse of {lean}`c.seriesEquiv hp` sends
{lean}`(⟨c.seriesMap F, c.seriesMap_mem_S F⟩ : c.S)` back to {lean}`F`. -/
@[simp]
theorem seriesEquiv_symm_seriesMap (hp : (p : A) ≠ 0)
    (F : (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧) :
    (c.seriesEquiv hp).symm ⟨c.seriesMap F, c.seriesMap_mem_S F⟩ = F :=
  (RingEquiv.symm_apply_eq _).mpr (Subtype.ext (c.coe_seriesEquiv_apply hp F).symm)

/-- The inverse of {lean}`c.seriesEquiv hp` sends {lean}`(⟨c.z, c.z_mem_S⟩ : c.S)` to {name}`X`. -/
@[simp]
theorem seriesEquiv_symm_z (hp : (p : A) ≠ 0) :
    (c.seriesEquiv hp).symm ⟨c.z, c.z_mem_S⟩ = X := by
  rw [← c.seriesEquiv_symm_seriesMap hp X]
  congr 1
  exact Subtype.ext c.seriesMap_X_eq_z.symm

end TauCeti.Perfectoid.Chart
