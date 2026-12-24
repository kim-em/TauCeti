/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.CollisionKernel
public import TauCeti.Dynamics.HardSphere.Scattering.Reflection
import scripts.DocRoles

set_option doc.verso true

/-!
# Pre- and post-collisional variables

The change of variables $`\Theta(v, w, \omega) = (\sigma_{\omega}(v, w), -\omega)` passes between
pre- and post-collisional velocities: it scatters the two velocities along the unit normal $`\omega`
and reverses the normal. The fixed-normal identities {name}`TauCeti.HardSphere.scatter_tangential`
and {name}`TauCeti.HardSphere.scatter_inner` give tangential preservation and signed normal exchange
for $`\Theta` ({forward}`TauCeti.HardSphere.collisionScatter_tangent_fst`,
{forward}`TauCeti.HardSphere.collisionScatter_tangent_snd`,
{forward}`TauCeti.HardSphere.collisionScatter_normal_fst`, and
{forward}`TauCeti.HardSphere.collisionScatter_normal_snd`). It is an involution
({forward}`TauCeti.HardSphere.collisionScatter_involutive`), it preserves the hard-sphere collision
kernel $`((w - v)\cdot\omega)_+` ({forward}`TauCeti.HardSphere.collisionKernel_collisionScatter`),
and in finite dimension it preserves the product of a Haar measure on the velocities with an
antipodally invariant measure on the normals, in particular
$`\operatorname{vol} \otimes \operatorname{vol} \otimes \sigma_S`
({forward}`TauCeti.HardSphere.measurePreserving_collisionScatter_volume`). The particle exchange
$`(v, w, \omega) \mapsto (w, v, -\omega)` with the same properties is
{name}`TauCeti.HardSphere.collisionSwap`, and the two changes of variables commute
({forward}`TauCeti.HardSphere.collisionScatter_collisionSwap`).

See Gallagher, Saint-Raymond and Texier, _From Newton to Boltzmann_ (arXiv:1208.5753v2),
Chapter 2, for the involution and, at (2.2.1), for the unit Jacobian of the change of
variables.
-/

public section

open Function MeasureTheory Metric
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pre/post-collisional change of variables
$`\Theta(v, w, \omega) = (\sigma_{\omega}(v, w), -\omega)`: scatter the two velocities along the
unit normal $`\omega` and reverse the normal. -/
noncomputable def collisionScatter (z : (E × E) × sphere (0 : E) 1) :
    (E × E) × sphere (0 : E) 1 :=
  (scatter (z.2 : E) z.1, -z.2)

/-- $`\Theta(v, w, \omega)` is the scattered pair $`\sigma_{\omega}(v, w)` with the reversed normal
$`-\omega`. -/
theorem collisionScatter_def (z : (E × E) × sphere (0 : E) 1) :
    collisionScatter z = (scatter (z.2 : E) z.1, -z.2) := by
  unfold collisionScatter
  rfl

/-- The velocities of $`\Theta(v, w, \omega)` are the scattered pair $`\sigma_{\omega}(v, w)`. -/
@[simp]
theorem collisionScatter_fst (z : (E × E) × sphere (0 : E) 1) :
    (collisionScatter z).1 = scatter (z.2 : E) z.1 := by
  rw [collisionScatter_def]

/-- The normal of $`\Theta(v, w, \omega)` is $`-\omega`. -/
@[simp]
theorem collisionScatter_snd (z : (E × E) × sphere (0 : E) 1) :
    (collisionScatter z).2 = -z.2 := by
  rw [collisionScatter_def]

/-- The first post-collisional velocity has the second incoming velocity's signed normal
component with the sign reversed, since {name}`collisionScatter` reverses the unit normal. -/
theorem collisionScatter_normal_fst (z : (E × E) × sphere (0 : E) 1) :
    ⟪(collisionScatter z).1.1, ((collisionScatter z).2 : E)⟫_ℝ = -⟪z.1.2, (z.2 : E)⟫_ℝ := by
  rw [collisionScatter_fst, collisionScatter_snd]
  simp only [coe_neg_sphere, inner_neg_right,
    (scatter_inner (z.2 : E) (norm_eq_of_mem_sphere z.2) z.1).1]

/-- The second post-collisional velocity has the first incoming velocity's signed normal
component with the sign reversed, since {name}`collisionScatter` reverses the unit normal. -/
theorem collisionScatter_normal_snd (z : (E × E) × sphere (0 : E) 1) :
    ⟪(collisionScatter z).1.2, ((collisionScatter z).2 : E)⟫_ℝ = -⟪z.1.1, (z.2 : E)⟫_ℝ := by
  rw [collisionScatter_fst, collisionScatter_snd]
  simp only [coe_neg_sphere, inner_neg_right,
    (scatter_inner (z.2 : E) (norm_eq_of_mem_sphere z.2) z.1).2]

/-- For a unit collision normal, {name}`collisionScatter` preserves the first velocity's tangential
component, computed using the incoming and outgoing normals on the respective sides. -/
theorem collisionScatter_tangent_fst (z : (E × E) × sphere (0 : E) 1) :
    (collisionScatter z).1.1 -
        ⟪(collisionScatter z).1.1, ((collisionScatter z).2 : E)⟫_ℝ •
          ((collisionScatter z).2 : E) =
      z.1.1 - ⟪z.1.1, (z.2 : E)⟫_ℝ • (z.2 : E) := by
  rw [collisionScatter_fst, collisionScatter_snd]
  simpa only [coe_neg_sphere, inner_neg_right, neg_smul_neg] using
    (scatter_tangential (z.2 : E) (norm_eq_of_mem_sphere z.2) z.1).1

/-- For a unit collision normal, {name}`collisionScatter` preserves the second velocity's tangential
component, computed using the incoming and outgoing normals on the respective sides. -/
theorem collisionScatter_tangent_snd (z : (E × E) × sphere (0 : E) 1) :
    (collisionScatter z).1.2 -
        ⟪(collisionScatter z).1.2, ((collisionScatter z).2 : E)⟫_ℝ •
          ((collisionScatter z).2 : E) =
      z.1.2 - ⟪z.1.2, (z.2 : E)⟫_ℝ • (z.2 : E) := by
  rw [collisionScatter_fst, collisionScatter_snd]
  simpa only [coe_neg_sphere, inner_neg_right, neg_smul_neg] using
    (scatter_tangential (z.2 : E) (norm_eq_of_mem_sphere z.2) z.1).2

/-- The pre/post-collisional change of variables is an involution. -/
theorem collisionScatter_involutive : Involutive (collisionScatter (E := E)) := by
  rintro ⟨p, ω⟩
  have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
  simp only [collisionScatter_def, coe_neg_sphere, scatter_neg, scatter_scatter _ hω, neg_neg]

/-- Applying the pre/post-collisional change of variables twice gives the original variables. -/
@[simp]
theorem collisionScatter_collisionScatter (z : (E × E) × sphere (0 : E) 1) :
    collisionScatter (collisionScatter z) = z :=
  collisionScatter_involutive z

/-- The change of variables preserves the signed normal relative velocity $`(w - v)\cdot\omega`. -/
theorem collisionScatter_inner (z : (E × E) × sphere (0 : E) 1) :
    ⟪(collisionScatter z).1.2 - (collisionScatter z).1.1, ((collisionScatter z).2 : E)⟫_ℝ =
      ⟪z.1.2 - z.1.1, (z.2 : E)⟫_ℝ := by
  simp only [inner_sub_left, collisionScatter_normal_fst, collisionScatter_normal_snd,
    neg_sub_neg]

/-- The pre/post-collisional change of variables preserves the hard-sphere collision
kernel. -/
@[simp]
theorem collisionKernel_collisionScatter (z : (E × E) × sphere (0 : E) 1) :
    collisionKernel (collisionScatter z) = collisionKernel z := by
  rw [collisionKernel_def, collisionKernel_def, collisionScatter_inner]

/-- The pre/post-collisional change of variables commutes with the particle exchange. -/
theorem collisionScatter_collisionSwap (z : (E × E) × sphere (0 : E) 1) :
    collisionScatter (collisionSwap z) = collisionSwap (collisionScatter z) := by
  simp only [collisionScatter_def, collisionSwap_def, coe_neg_sphere, scatter_neg, scatter_swap]

/-- In finite dimension the pre/post-collisional change of variables preserves the product of
a Haar measure on the velocity pair with an antipodally invariant measure on the normals. -/
theorem measurePreserving_collisionScatter [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure (E × E)) [μ.IsAddHaarMeasure]
    (σ : Measure (sphere (0 : E) 1)) [σ.IsNegInvariant] [SFinite σ] :
    MeasurePreserving collisionScatter (μ.prod σ) (μ.prod σ) := by
  let skew := fun q : sphere (0 : E) 1 × (E × E) ↦ (q.1, scatter (q.1 : E) q.2)
  have hskew : MeasurePreserving skew (σ.prod μ) (σ.prod μ) :=
    (MeasurePreserving.id σ).skew_product (g := fun ω p ↦ scatter (ω : E) p)
      (by fun_prop)
      (ae_of_all _ fun ω ↦ (measurePreserving_scatter (ω : E) (norm_eq_of_mem_sphere ω) μ).map_eq)
  have hneg := (MeasurePreserving.id μ).prod σ.measurePreserving_neg
  have hcomp : (collisionScatter : (E × E) × sphere (0 : E) 1 → _) =
      Prod.map id Neg.neg ∘ Prod.swap ∘ skew ∘ Prod.swap := by
    funext z
    rw [collisionScatter_def]
    rfl
  rw [hcomp]
  exact hneg.comp (Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap))

/-- The pre/post-collisional change of variables preserves
$`\operatorname{vol} \otimes \operatorname{vol} \otimes \sigma_S`, the product of the ambient volume
on the velocities with its unit-sphere surface measure on the normal. -/
theorem measurePreserving_collisionScatter_volume [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] :
    MeasurePreserving collisionScatter
      ((volume.prod volume).prod (volume : Measure E).toSphere)
      ((volume.prod volume).prod (volume : Measure E).toSphere) :=
  measurePreserving_collisionScatter (volume.prod volume) (volume : Measure E).toSphere

end TauCeti.HardSphere
