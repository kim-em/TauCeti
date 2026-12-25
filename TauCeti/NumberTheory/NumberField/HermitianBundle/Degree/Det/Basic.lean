/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower

import TauCeti.RingTheory.PicardGroup.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Arakelov degree of a hermitian vector bundle

The determinant $`\det \bar{E} = \bigwedge^{\operatorname{rank} \bar{E}} \bar{E}` of a hermitian
vector bundle {forward_lean}`Ē` over $`\operatorname{Spec} \mathcal{O} K` is a hermitian line
({name}`TauCeti.HermitianBundle.instInvertibleDet`), so it has an Arakelov degree
({name}`TauCeti.HermitianMetric.lineDegree`). The *Arakelov degree* of {forward_lean}`Ē` is that of
its determinant, $`\widehat{\deg}(\bar{E}) = \widehat{\deg}(\det \bar{E})`. Dividing by
$`[K : \mathbb{Q}]` gives the *normalized degree*, which is invariant under base change, and
dividing by the rank gives the *slope* $`\hat{\mu}(\bar{E})`.

This file defines the three invariants and proves the properties that do not need further operations
on bundles: isometric bundles have the same degree, on a line the degree is the degree of the line,
a bundle of rank zero has degree zero, and rescaling every norm by $`e^{-c}` adds
$`\operatorname{rank} \bar{E} \cdot [K : \mathbb{Q}] \cdot c` to the degree, because the determinant
norm is rescaled by $`e^{-(\operatorname{rank} \bar{E}) c}`.

## Main definitions

* {forward}`TauCeti.HermitianBundle.degree`: the Arakelov degree
  $`\widehat{\deg}(\bar{E}) = \widehat{\deg}(\det \bar{E})`.
* {forward}`TauCeti.HermitianBundle.normalizedDegree`: the normalized degree
  $`\widehat{\deg}(\bar{E}) / [K : \mathbb{Q}]`.
* {forward}`TauCeti.HermitianBundle.slope`: the slope
  $`\hat{\mu}(\bar{E}) = \widehat{\deg}(\bar{E}) / \operatorname{rank} \bar{E}` of a bundle of
  positive rank. It takes a proof of $`\operatorname{rank} \bar{E} \ne 0`, so the zero bundle, which
  has degree zero, has no slope.

## Main results

* {forward}`TauCeti.HermitianBundle.degree_eq_lineDegree_of_isometryEquiv`: an isometry from
  $`\det \bar{E}` to a hermitian module computes the degree.
* {forward}`TauCeti.HermitianMetric.IsometryEquiv.degree_eq`: isometric bundles have the same
  degree.
* {forward}`TauCeti.HermitianBundle.degree_eq_lineDegree`: on a bundle of rank one, the degree is
  the degree of the line.
* {forward}`TauCeti.HermitianBundle.degree_eq_zero_of_rank_eq_zero`: a bundle of rank zero has
  degree zero.
* {forward}`TauCeti.HermitianBundle.degree_rescale`:
  $`\widehat{\deg}(\bar{E}(c)) = \widehat{\deg}(\bar{E}) + \operatorname{rank} \bar{E} \cdot [K : \mathbb{Q}] \cdot c`.
* {forward}`TauCeti.HermitianBundle.slope_rescale`:
  $`\hat{\mu}(\bar{E}(c)) = \hat{\mu}(\bar{E}) + [K : \mathbb{Q}] \cdot c` in positive rank.

## References

* P. Deligne, _Preuves des conjectures de Tate et de Shafarevitch_, Séminaire Bourbaki 616,
  §1.1.
* G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73,
  §3.
* J.-B. Bost, _Périodes et isogénies des variétés abéliennes sur les corps de nombres_,
  Séminaire Bourbaki 795, Appendice A.3.
-/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti

universe u v w

namespace HermitianBundle

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-- The *Arakelov degree* $`\widehat{\deg}(\bar{E})` of a hermitian vector bundle: the Arakelov
degree of its determinant line $`\det \bar{E} = \bigwedge^{\operatorname{rank} \bar{E}} \bar{E}`. -/
def degree : ℝ :=
  Ē.det.metric.lineDegree

theorem degree_def : Ē.degree = Ē.det.metric.lineDegree :=
  (rfl)

/-- *A determinant isometry computes the degree*: if the determinant line {lean}`det Ē` is isometric
to a hermitian module $`(F, h)`, then $`\widehat{\deg}(\bar{E}) = \widehat{\deg}(F, h)`. -/
theorem degree_eq_lineDegree_of_isometryEquiv {F : Type w} [AddCommGroup F] [Module (𝓞 K) F]
    {h : HermitianMetric K F} (e : HermitianMetric.IsometryEquiv Ē.det.metric h) :
    Ē.degree = h.lineDegree :=
  e.lineDegree_eq (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] Ē.det))

/-- The *normalized Arakelov degree* $`\widehat{\deg}(\bar{E}) / [K : \mathbb{Q}]`, invariant under
base change. -/
def normalizedDegree : ℝ :=
  Ē.degree / Module.finrank ℚ K

theorem normalizedDegree_def : Ē.normalizedDegree = Ē.degree / Module.finrank ℚ K :=
  (rfl)

/-- The *slope* $`\hat{\mu}(\bar{E}) = \widehat{\deg}(\bar{E}) / \operatorname{rank} \bar{E}` of a
hermitian vector bundle of positive rank. The hypothesis {lean}`Ē.rank ≠ 0` is not used in the
value; it keeps the zero bundle, which has no slope, out of the interface, rather than giving it the
value $`0` of the total division. -/
def slope (_hĒ : Ē.rank ≠ 0) : ℝ :=
  Ē.degree / Ē.rank

theorem slope_def (hĒ : Ē.rank ≠ 0) : Ē.slope hĒ = Ē.degree / Ē.rank :=
  (rfl)

end HermitianBundle

namespace HermitianMetric.IsometryEquiv

variable {K : Type u} [Field K] [NumberField K]

/-- *Isometric bundles have the same degree*: an isometry $`\bar{E} \cong F` induces an isometry
$`\det \bar{E} \cong \det F` of the determinant lines. -/
theorem degree_eq {Ē : HermitianBundle.{u, v} K} {F : HermitianBundle.{u, w} K}
    (e : IsometryEquiv Ē.metric F.metric) : Ē.degree = F.degree := by
  have hrank : Ē.rank = F.rank := by
    rw [HermitianBundle.rank_def, HermitianBundle.rank_def]
    exact e.toLinearEquiv.finrank_eq
  exact Ē.degree_eq_lineDegree_of_isometryEquiv
    ((e.exteriorPower Ē.rank).trans (F.metric.isometryEquivExteriorPowerOfEq hrank))

end HermitianMetric.IsometryEquiv

namespace HermitianBundle

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-- *On a line, the degree is the degree of the line*: if {lean}`rank Ē = 1`, then
$`\det \bar{E} = \bigwedge^1 \bar{E}` is isometric to {lean}`Ē`. -/
theorem degree_eq_lineDegree (hĒ : Ē.rank = 1) : Ē.degree = Ē.metric.lineDegree :=
  Ē.degree_eq_lineDegree_of_isometryEquiv
    ((Ē.metric.isometryEquivExteriorPowerOfEq hĒ).trans Ē.metric.isometryEquivExteriorPowerOne)

/-- *A bundle of rank zero has degree zero*: its determinant $`\bigwedge^0 \bar{E}` is the trivial
line. -/
theorem degree_eq_zero_of_rank_eq_zero (hĒ : Ē.rank = 0) : Ē.degree = 0 :=
  (Ē.degree_eq_lineDegree_of_isometryEquiv
    ((Ē.metric.isometryEquivExteriorPowerOfEq hĒ).trans
      Ē.metric.isometryEquivExteriorPowerZero)).trans HermitianMetric.lineDegree_trivial

variable (K) in
/-- The trivial hermitian line $`\bar{O}_K` has degree $`0`. -/
@[simp]
theorem degree_trivial : (trivial K).degree = 0 := by
  rw [degree_eq_lineDegree _ (rank_trivial K)]
  exact HermitianMetric.lineDegree_trivial

variable (K) in
/-- The zero bundle has degree $`0`. -/
@[simp]
theorem degree_zero : (zero.{u, v} K).degree = 0 :=
  degree_eq_zero_of_rank_eq_zero _ (rank_zero K)

/-- The degree is the rank times the slope. -/
theorem rank_mul_slope (hĒ : Ē.rank ≠ 0) : Ē.rank * Ē.slope hĒ = Ē.degree := by
  rw [slope_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hĒ)]

/-- On a line, the slope is the degree. -/
theorem slope_eq_degree (hĒ : Ē.rank = 1) : Ē.slope (hĒ.trans_ne one_ne_zero) = Ē.degree := by
  rw [slope_def, hĒ, Nat.cast_one, div_one]

/-- *The degree of a rescaled bundle*: multiplying every norm by $`e^{-c}` multiplies the norm of
the determinant by $`e^{-(\operatorname{rank} \bar{E}) c}`, so
$`\widehat{\deg}(\bar{E}(c)) = \widehat{\deg}(\bar{E}) + \operatorname{rank} \bar{E} \cdot [K : \mathbb{Q}] \cdot c`.
For a line this is {name}`TauCeti.HermitianMetric.lineDegree_rescale`. -/
@[simp]
theorem degree_rescale (c : ℝ) :
    (Ē.rescale c).degree = Ē.degree + Ē.rank * Module.finrank ℚ K * c := by
  -- The determinant of `Ē(c)` is `⋀^{rank Ē(c)}` of the rescaled metric, which is `⋀^{rank Ē}`
  -- since rescaling keeps the rank, and that power is the determinant metric rescaled by
  -- `(rank Ē) c`.
  have : Module.Invertible (𝓞 K) (⋀[𝓞 K]^Ē.rank Ē) := Ē.instInvertibleDet
  have := Module.Invertible.nontrivial (𝓞 K) (⋀[𝓞 K]^Ē.rank Ē)
  have e : HermitianMetric.IsometryEquiv (Ē.rescale c).det.metric
      ((Ē.metric.rescale c).exteriorPower Ē.rank) :=
    (Ē.metric.rescale c).isometryEquivExteriorPowerOfEq (Ē.rank_rescale c)
  rw [(Ē.rescale c).degree_eq_lineDegree_of_isometryEquiv e,
    HermitianMetric.exteriorPower_rescale, HermitianMetric.lineDegree_rescale]
  -- `Ē.degree` unfolds to the degree of `⋀^{rank Ē}` of `Ē.metric`, with the module instances
  -- stored in the bundle `Ē.det`; `rfl` identifies them with the exterior-power instances.
  have hdeg : (Ē.metric.exteriorPower Ē.rank).lineDegree = Ē.degree := (rfl)
  rw [hdeg]
  ring

/-- *The normalized degree of a rescaled bundle*:
$`\widehat{\deg}(\bar{E}(c)) / [K : \mathbb{Q}] = \widehat{\deg}(\bar{E}) / [K : \mathbb{Q}] + \operatorname{rank} \bar{E} \cdot c`.
-/
@[simp]
theorem normalizedDegree_rescale (c : ℝ) :
    (Ē.rescale c).normalizedDegree = Ē.normalizedDegree + Ē.rank * c := by
  have : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [normalizedDegree_def, normalizedDegree_def, degree_rescale]
  field_simp

/-- *The slope of a rescaled bundle*: in positive rank,
$`\hat{\mu}(\bar{E}(c)) = \hat{\mu}(\bar{E}) + [K : \mathbb{Q}] \cdot c`. -/
@[simp]
theorem slope_rescale (hĒ : Ē.rank ≠ 0) (c : ℝ) :
    (Ē.rescale c).slope ((Ē.rank_rescale c).trans_ne hĒ) =
      Ē.slope hĒ + Module.finrank ℚ K * c := by
  have : (Ē.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hĒ
  rw [slope_def, slope_def, degree_rescale, rank_rescale]
  field_simp

end HermitianBundle

end TauCeti
