/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Aleksandrov
import TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity
import TauCeti.Analysis.Convex.Subgradient.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# Caffarelli's strict convexity of Brenier potentials with a convex target

Let $`X` be a bounded open set and $`Y` a bounded convex set in a finite-dimensional real inner
product space $`E` with an additive Haar measure $`\rho`, and let $`\mu = f \cdot (\rho|_X)` and
$`\nu = g \cdot (\rho|_Y)` be probability laws with densities pinched between positive constants,
$`\lambda \le f \le \Lambda` on $`X` and $`m \le g \le M` on $`Y`. An optimal quadratic transport
map from $`\mu` to $`\nu` agrees almost everywhere on $`X` with the gradient of a convex potential
whose Aleksandrov Monge–Ampère measure is concentrated on $`X`
({name}`TauCeti.exists_mongeAmpereMeasure_ite_bounds_of_isKantorovichOptimalTransportMap`). Its
subgradients lie in the bounded set $`\operatorname{closure}(Y)`, so it is finite everywhere
({name}`TauCeti.ne_top_of_forall_norm_le_of_mem_subdifferential`), and its real representative $`u`
is a convex function on $`E` with $`(\lambda / M) \rho \le \operatorname{MA}_u` on $`X` and
$`\operatorname{MA}_u \le (\Lambda / m) \rho` on $`E`.

Caffarelli's strict convexity theorem for such global solutions
({name}`TauCeti.eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure`) then says that a plane
supporting $`u` at a point of $`X` touches it only there. The contact set is taken in all of $`E`.

## Main statements

* {forward}`TauCeti.exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap` —
  *strict convexity of the Brenier potential* at the points of $`X`, with the Monge–Ampère bounds
  for the same potential.

## Formalization provenance

The transport argument adapts G. Chazareix's SexionDasso/VarOpt formalization in
the file VarOpt/Regularity/BrenierRegularity.lean at revision 842ae3b.

## References

* L. A. Caffarelli, _The regularity of mappings with a convex potential_, J. Amer. Math. Soc. 5
  (1992), 99–104.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  Theorem 3.3 (arXiv pp. 25–26).
-/

public section

open MeasureTheory Measure Set
open scoped Gradient NNReal ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- The Brenier potential of an optimal map into a bounded convex target, with pinched densities, is
a real convex function on {lean}`E` whose Monge–Ampère measure is at least $`(\lambda / M) \rho` on
{lean}`X` and at most $`(\Lambda / m) \rho` on {lean}`E`: its subgradients lie in {lean}`closure Y`,
so it is finite everywhere. -/
private lemma exists_convexOn_ae_eq_gradient_and_mongeAmpereMeasure_bounds
    {X Y : Set E} {f g : E → ℝ≥0∞} {T : E → E} {lam Lam m M : ℝ≥0}
    (hX : IsOpen X) (hXb : Bornology.IsBounded X)
    (hY : Convex ℝ Y) (hYb : Bornology.IsBounded Y)
    (hf : AEMeasurable f (ρ.restrict X)) (hg : Measurable g)
    (hlam : 0 < lam) (hm : 0 < m)
    (hflo : ∀ᵐ x ∂ρ.restrict X, (lam : ℝ≥0∞) ≤ f x)
    (hfhi : ∀ᵐ x ∂ρ.restrict X, f x ≤ Lam)
    (hglo : ∀ᵐ y ∂ρ.restrict Y, (m : ℝ≥0∞) ≤ g y)
    (hghi : ∀ᵐ y ∂ρ.restrict Y, g y ≤ M)
    [IsProbabilityMeasure ((ρ.restrict X).withDensity f)]
    (hT : IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ.restrict X).withDensity f) ((ρ.restrict Y).withDensity g) T) :
    0 < lam / M ∧ ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ (T =ᵐ[ρ.restrict X] ∇ u) ∧
      ((lam / M : ℝ≥0) : ℝ≥0∞) • ρ.restrict X ≤ mongeAmpereMeasure ρ (fun y => (u y : EReal)) ∧
      mongeAmpereMeasure ρ (fun y => (u y : EReal)) ≤ ((Lam / m : ℝ≥0) : ℝ≥0∞) • ρ := by
  obtain ⟨hpos, u, hconv, hlsc, hbot, hTu, -, hXD, hsubcl, hlo, hhi, -⟩ :=
    exists_mongeAmpereMeasure_ite_bounds_of_isKantorovichOptimalTransportMap hX hXb hY hYb hf hg
      hlam hm hflo hfhi hglo hghi hT
  -- `X` is nonempty, since `μ` is a probability measure.
  obtain ⟨x₀, hx₀⟩ : X.Nonempty := ne_empty_iff_nonempty.1 fun hXe => by
    have h := measure_univ (μ := (ρ.restrict X).withDensity f)
    simp [hXe] at h
  -- The subgradients lie in the bounded set `closure Y`, so `u` is finite everywhere.
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hYb.closure
  have hfin := ne_top_of_forall_norm_le_of_mem_subdifferential hconv hbot hlsc
    ⟨x₀, interior_subset (hXD hx₀)⟩ fun x q hq => hR q (hsubcl x hq)
  have hu : (fun y => ((u y).toReal : EReal)) = u :=
    funext fun y => EReal.coe_toReal (hfin y) (hbot y)
  refine ⟨hpos, fun y => (u y).toReal, ?_, hTu, ?_, ?_⟩
  · simpa [hfin] using convexOn_toReal hconv hbot
  · rwa [hu]
  · rw [hu]
    refine hhi.trans ?_
    rw [← Measure.restrict_smul]
    exact Measure.restrict_le_self

/-- *Strict convexity of the Brenier potential* (Caffarelli). Let {lean}`X` be bounded and open,
{lean}`Y` bounded and convex, $`0 < \lambda` and $`0 < m`, with $`\lambda \le f \le \Lambda` almost
everywhere on {lean}`X` and $`m \le g \le M` almost everywhere on {lean}`Y`, where
$`\mu = f \cdot (\rho|_X)` is a probability measure. Any optimal quadratic transport map {lean}`T`
from $`\mu` to $`\nu = g \cdot (\rho|_Y)` agrees {lean}`ρ.restrict X`-almost everywhere with the
gradient of a convex $`u : E \to \mathbb{R}` that is strictly convex at every point of {lean}`X`: a
plane supporting $`u` at $`x \in X` touches $`u` only at $`x`. The same potential has Monge–Ampère
measure at least $`(\lambda / M) \rho` on {lean}`X`, with $`\lambda / M > 0`, and at most
$`(\Lambda / m) \rho` on {lean}`E`. The contact property holds in all of {lean}`E` for any bounded
open {lean}`X`. -/
theorem exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap
    {X Y : Set E} {f g : E → ℝ≥0∞} {T : E → E} {lam Lam m M : ℝ≥0}
    (hX : IsOpen X) (hXb : Bornology.IsBounded X)
    (hY : Convex ℝ Y) (hYb : Bornology.IsBounded Y)
    (hf : AEMeasurable f (ρ.restrict X)) (hg : Measurable g)
    (hlam : 0 < lam) (hm : 0 < m)
    (hflo : ∀ᵐ x ∂ρ.restrict X, (lam : ℝ≥0∞) ≤ f x)
    (hfhi : ∀ᵐ x ∂ρ.restrict X, f x ≤ Lam)
    (hglo : ∀ᵐ y ∂ρ.restrict Y, (m : ℝ≥0∞) ≤ g y)
    (hghi : ∀ᵐ y ∂ρ.restrict Y, g y ≤ M)
    [IsProbabilityMeasure ((ρ.restrict X).withDensity f)]
    (hT : IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ.restrict X).withDensity f) ((ρ.restrict Y).withDensity g) T) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ (T =ᵐ[ρ.restrict X] ∇ u) ∧
      0 < lam / M ∧
      ((lam / M : ℝ≥0) : ℝ≥0∞) • ρ.restrict X ≤ mongeAmpereMeasure ρ (fun y => (u y : EReal)) ∧
      mongeAmpereMeasure ρ (fun y => (u y : EReal)) ≤ ((Lam / m : ℝ≥0) : ℝ≥0∞) • ρ ∧
      ∀ x ∈ X, ∀ p : E, (∀ y, u x + ⟪y - x, p⟫ ≤ u y) →
        {y | u y = u x + ⟪y - x, p⟫}.Subsingleton := by
  obtain ⟨hpos, u, hu, hTu, hlo, hhi⟩ :=
    exists_convexOn_ae_eq_gradient_and_mongeAmpereMeasure_bounds hX hXb hY hYb hf hg hlam hm
      hflo hfhi hglo hghi hT
  refine ⟨u, hu, hTu, hpos, hlo, hhi, fun x hx p hp y₁ hy₁ y₂ hy₂ => ?_⟩
  rw [eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure ρ hX hpos hlo hhi hx hp hy₁,
    eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure ρ hX hpos hlo hhi hx hp hy₂]

end TauCeti
