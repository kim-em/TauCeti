/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Equiv
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import scripts.DocRoles

set_option doc.verso true

/-!
# Schwarz–Pick for the metric space {forward_lean (ns := TauCeti.PoincareDisc)}`PoincareDisc`

The Schwarz–Pick theorem and the hyperbolic (Poincaré) metric on the disc meet outside this file
only at the level of the scalar function {name}`TauCeti.hyperbolicDist`:
{name}`TauCeti.hyperbolicDist_map_le` says a holomorphic self-map of {lean}`Metric.ball (0 : ℂ) 1`
does not increase {forward_lean (ns := TauCeti.PoincareDisc)}`hyperbolicDist`, while the metric
space carrying that distance is the type synonym {name}`TauCeti.PoincareDisc` of
{module}`TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace`. This file states Schwarz–Pick
_for that metric space_, so that the theorem becomes a statement in the vocabulary of metric spaces
— {name}`LipschitzWith` with constant $`1` and {name}`Isometry` — that a metric-geometry consumer
can use without unfolding the distance.

The shape is the one
{module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification` already uses
for the isometries: a self-map
{forward_lean (ns := TauCeti.PoincareDisc)}`(F : PoincareDisc → PoincareDisc)` is related to a
scalar map $`f : \mathbb{C} \to \mathbb{C}` by the hypothesis
$`(\operatorname{toUnitDisc}(F(z)) : \mathbb{C}) = f(\operatorname{toUnitDisc}(z) : \mathbb{C})`, so
that the analytic hypothesis {name}`DifferentiableOn` is stated where holomorphy lives, on
$`\mathbb{C}`, and the conclusions are stated where the metric lives, on
{forward_lean (ns := TauCeti.PoincareDisc)}`PoincareDisc`. No new definition is introduced: $`F` is
whatever map the consumer already has, and the representation hypothesis is what a consumer holding
a holomorphic self-map of the disc can always supply. That hypothesis already forces $`f` to carry
the unit disc into itself — the value $`f(\operatorname{toUnitDisc}(z) : \mathbb{C})` is a
coordinate of {forward_lean (ns := TauCeti.PoincareDisc)}`PoincareDisc` — so none of the theorems
below asks for a separate {name}`Set.MapsTo` hypothesis.

## What the metric form adds

Two statements are genuinely new here rather than transcriptions.

The first is the sharpening of the isometry classification. On
{forward_lean (ns := TauCeti.PoincareDisc)}`PoincareDisc` the isometries are
$`\operatorname{Aut}(\mathbb{D})` _together with its orientation-reversing coset_ (the theorem
{name (scope := "TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification")}`TauCeti.PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv_or_comp_star`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification`),
conjugation being a hyperbolic isometry that is not holomorphic. Restricted to the maps that _are_
holomorphic, that coset disappears:
{forward}`TauCeti.PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv`
says a holomorphic self-map of the Poincaré disc is an isometry exactly when it is one of the
standard disc automorphisms. So $`\operatorname{Aut}(\mathbb{D})` is not merely a subgroup of the
isometry group; it is the whole of its holomorphic part.

The second is the dichotomy {forward}`TauCeti.PoincareDisc.forall_dist_lt_or_isometry`: a
holomorphic self-map either strictly decreases the Poincaré distance between _every_ pair of
distinct points, or preserves it between every pair. There is no intermediate behaviour — a single
pair at which the Schwarz–Pick inequality is an equality already forces the map to be a disc
automorphism, which is the rigidity
{name}`TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_hyperbolicDist_map_eq`
read in the metric.

## Main results

* {forward}`TauCeti.PoincareDisc.dist_map_le` and {forward}`TauCeti.PoincareDisc.lipschitzWith_one`
  — *Schwarz–Pick, metric form*: a holomorphic self-map of the disc is nonexpanding for the Poincaré
  metric.
* {forward}`TauCeti.PoincareDisc.exists_eq_unitDiscStandardAutomorphismIsometryEquiv_of_dist_eq` —
  *rigidity, metric form*: preserving the Poincaré distance between one pair of distinct points
  makes the map a standard disc automorphism.
* {forward}`TauCeti.PoincareDisc.isometry_of_dist_eq` — and hence an isometry.
* {forward}`TauCeti.PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv` —
  *the holomorphic isometries of the Poincaré disc are exactly $`\operatorname{Aut}(\mathbb{D})`*.
* {forward}`TauCeti.PoincareDisc.forall_dist_lt_or_isometry` — strict contraction everywhere, or
  isometry.

## Generality

The scalar map $`f` is a map of $`\mathbb{C}`. The domain is the unit disc rather than a general
disc because {forward_lean (ns := TauCeti.PoincareDisc)}`PoincareDisc` is the unit disc; the
hyperbolic metric of a domain biholomorphic to it is a separate transport question and is not
touched here.

## References

* L. V. Ahlfors, _Conformal Invariants: Topics in Geometric Function Theory_, Ch. 1.
* J. B. Garnett and D. E. Marshall, _Harmonic Measure_, Ch. I §1 (the hyperbolic metric and
  Schwarz–Pick).
-/

public section

namespace TauCeti

open Metric Set

namespace PoincareDisc

variable {F : PoincareDisc → PoincareDisc} {f : ℂ → ℂ}

/-- The representation hypothesis shared by the theorems below is satisfiable, so none of them is
vacuous, and this is how a consumer holding only a scalar map discharges it: a map `f` of `ℂ`
carrying the unit disc into itself is represented by the self-map of `PoincareDisc` that reads a
point as a complex number, applies `f`, and reads the result back. Holomorphy of `f` plays no part
in producing the representative; it is only the estimates that need it. -/
example (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∃ F : PoincareDisc → PoincareDisc,
      ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ) :=
  ⟨fun z => Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk (f (toUnitDisc z : ℂ))
    (mem_ball_zero_iff.mp (hmaps (coe_mem_ball z)))), fun _ => rfl⟩

/-- A map of $`\mathbb{C}` representing a self-map of {name}`PoincareDisc` carries the unit disc
into itself: each value {lean}`f x` is the coordinate of a point of {name}`PoincareDisc`. This is
what lets the theorems below ask only for the representation hypothesis, and it supplies the
{name}`MapsTo` hypothesis of their scalar inputs. -/
private lemma mapsTo_of_rep
    (hrep : ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ)) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun x hx => by
  have hx' := hrep (Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk x (mem_ball_zero_iff.mp hx)))
  rw [toUnitDisc_toPoincare, Complex.UnitDisc.coe_mk] at hx'
  exact hx' ▸ coe_mem_ball _

/-- *Schwarz–Pick for the Poincaré metric.* A self-map {lean}`F` of the Poincaré disc represented by
a holomorphic self-map {lean}`f` of the unit disc does not increase the Poincaré distance.

This is {name}`TauCeti.hyperbolicDist_map_le` read through the metric-space instance of
{name}`TauCeti.PoincareDisc`; the bundled {name}`LipschitzWith` form is
{forward}`TauCeti.PoincareDisc.lipschitzWith_one` below. -/
theorem dist_map_le (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hrep : ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ))
    (z w : PoincareDisc) : dist (F z) (F w) ≤ dist z w := by
  simp only [dist_eq, hrep]
  exact hyperbolicDist_map_le hf (mapsTo_of_rep hrep) (coe_mem_ball z) (coe_mem_ball w)

/-- *Schwarz–Pick, Lipschitz form.* A holomorphic self-map of the unit disc is a nonexpanding
map of the metric space {name}`TauCeti.PoincareDisc`.

Together with
{forward}`TauCeti.PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv`
this says that a holomorphic self-map of the Poincaré disc is nonexpanding, and is an isometry
precisely when it is a disc automorphism. -/
theorem lipschitzWith_one (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hrep : ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ)) :
    LipschitzWith 1 F :=
  LipschitzWith.of_dist_le_mul fun z w => by
    simpa using dist_map_le hf hrep z w

/-- *The equality case of Schwarz–Pick, bundled.* A holomorphic self-map of the unit disc that
preserves the Poincaré distance between one pair of distinct points _is_ a standard disc
automorphism, as a map of {name}`TauCeti.PoincareDisc`.

This is the bundled reading of
{name}`TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_hyperbolicDist_map_eq`,
whose conclusion is an identity of scalar functions on {name}`Complex.UnitDisc`; here it is an
identity of self-maps of the metric space, against the isometric equivalences
{name}`TauCeti.PoincareDisc.unitDiscStandardAutomorphismIsometryEquiv`. -/
theorem exists_eq_unitDiscStandardAutomorphismIsometryEquiv_of_dist_eq
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hrep : ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ))
    {z w : PoincareDisc} (hne : z ≠ w) (heq : dist (F z) (F w) = dist z w) :
    ∃ (u : Circle) (a : Complex.UnitDisc),
      ∀ ζ : PoincareDisc, F ζ = unitDiscStandardAutomorphismIsometryEquiv u a ζ := by
  have hne' : (toUnitDisc z : ℂ) ≠ (toUnitDisc w : ℂ) := fun h =>
    hne (toUnitDisc.injective (Complex.UnitDisc.coe_injective h))
  have heq' : hyperbolicDist (f (toUnitDisc z : ℂ)) (f (toUnitDisc w : ℂ))
      = hyperbolicDist (toUnitDisc z : ℂ) (toUnitDisc w : ℂ) := by
    simpa only [dist_eq, hrep] using heq
  obtain ⟨u, a, hua⟩ :=
    exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_hyperbolicDist_map_eq hf
      (mapsTo_of_rep hrep) (coe_mem_ball z) (coe_mem_ball w) hne' heq'
  refine ⟨u, a, fun ζ => toUnitDisc.injective (Complex.UnitDisc.coe_injective ?_)⟩
  rw [unitDiscStandardAutomorphismIsometryEquiv_apply, toUnitDisc_toPoincare, hrep ζ]
  exact hua (toUnitDisc ζ)

/-- *Schwarz–Pick rigidity for the Poincaré metric.* If a holomorphic self-map of the unit disc
preserves the Poincaré distance between a _single_ pair of distinct points, it preserves it between
every pair: the nonexpanding map of {name}`TauCeti.PoincareDisc.lipschitzWith_one` is an isometry.

This is the unbundled reading of
{name}`TauCeti.PoincareDisc.exists_eq_unitDiscStandardAutomorphismIsometryEquiv_of_dist_eq`, the
disc automorphism it produces being an isometric equivalence. -/
theorem isometry_of_dist_eq (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hrep : ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ))
    {z w : PoincareDisc} (hne : z ≠ w) (heq : dist (F z) (F w) = dist z w) : Isometry F := by
  obtain ⟨u, a, hcase⟩ :=
    exists_eq_unitDiscStandardAutomorphismIsometryEquiv_of_dist_eq hf hrep hne heq
  exact funext hcase ▸ (unitDiscStandardAutomorphismIsometryEquiv u a).isometry

/-- *The holomorphic isometries of the Poincaré disc are exactly the disc automorphisms.* A
holomorphic self-map of the unit disc is a Poincaré isometry if and only if it is one of the
standard automorphisms $`z \mapsto u \cdot (z - a) / (1 - \operatorname{conj}(a) \cdot z)`.

This sharpens the theorem
{name (scope := "TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification")}`TauCeti.PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv_or_comp_star`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification`, which
classifies _all_ Poincaré isometries and has to admit the orientation-reversing coset of
$`\operatorname{Aut}(\mathbb{D})`: the conjugation {name}`TauCeti.PoincareDisc.starIsometryEquiv` is
an isometry, so that alternative cannot be dropped there. It disappears here because holomorphy
excludes it. Hence the disc automorphisms are precisely the holomorphic part of the isometry group.
-/
theorem isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hrep : ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ)) :
    Isometry F ↔ ∃ (u : Circle) (a : Complex.UnitDisc),
      ∀ ζ : PoincareDisc, F ζ = unitDiscStandardAutomorphismIsometryEquiv u a ζ := by
  refine ⟨fun hF => ?_, ?_⟩
  · -- Spend the equality case at the pair of distinct points `0` and `1 / 2`, at which the
    -- isometry certainly preserves the distance.
    have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hne : Complex.UnitDisc.toPoincare 0 ≠
        Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk _ hhalf) := by
      intro h
      have h₀ : (0 : Complex.UnitDisc) = Complex.UnitDisc.mk _ hhalf := by
        simpa using congrArg toUnitDisc h
      have h₁ : ((0 : Complex.UnitDisc) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [h₀, Complex.UnitDisc.coe_mk]
      rw [Complex.UnitDisc.coe_zero] at h₁
      norm_num at h₁
    exact exists_eq_unitDiscStandardAutomorphismIsometryEquiv_of_dist_eq hf hrep hne
      (hF.dist_eq _ _)
  · rintro ⟨u, a, hcase⟩
    exact funext hcase ▸ (unitDiscStandardAutomorphismIsometryEquiv u a).isometry

/-- *A holomorphic self-map of the Poincaré disc is a strict contraction or an isometry.* For a
holomorphic self-map of the unit disc, either the Poincaré distance between _every_ pair of distinct
points strictly decreases, or it is preserved between every pair — in which case the map is one of
the disc automorphisms, by
{name}`TauCeti.PoincareDisc.isometry_iff_exists_eq_unitDiscStandardAutomorphismIsometryEquiv`.
Nothing in between occurs: one pair at which Schwarz–Pick is an equality decides the whole map.

The two alternatives cannot both hold, since {name}`PoincareDisc` has distinct points and an
isometry preserves the distance between them; the statement is left a plain disjunction because that
is the form a consumer case-splits on. -/
theorem forall_dist_lt_or_isometry (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hrep : ∀ z : PoincareDisc, (toUnitDisc (F z) : ℂ) = f (toUnitDisc z : ℂ)) :
    (∀ z w : PoincareDisc, z ≠ w → dist (F z) (F w) < dist z w) ∨ Isometry F := by
  by_cases h : ∃ z w : PoincareDisc, z ≠ w ∧ dist (F z) (F w) = dist z w
  · obtain ⟨z, w, hne, heq⟩ := h
    exact Or.inr (isometry_of_dist_eq hf hrep hne heq)
  · exact Or.inl fun z w hne =>
      lt_of_le_of_ne (dist_map_le hf hrep z w) fun heq => h ⟨z, w, hne, heq⟩

end PoincareDisc

end TauCeti
