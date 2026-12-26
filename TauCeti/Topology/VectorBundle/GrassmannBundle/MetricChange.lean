/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.GrassmannBundle.LinearEquiv
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The Grassmann bundle under a change of fibre metric

Let $`E \to B` be a real vector bundle of finite rank and let $`g`, $`h` be two continuous
Riemannian metrics on $`E`. The fibres of $`E` carrying $`g` or $`h` as their inner product are the
copies {name}`TauCeti.WithFiberMetric` $`g` and {name}`TauCeti.WithFiberMetric` $`h` of $`E`, with
Grassmann bundles $`G_k^g(E)` and $`G_k^h(E)` ({name}`TauCeti.grassmannBundle`), whose points
$`(x, P)` record a $`k`-plane $`S` of $`E_x` by its $`g`-orthogonal, respectively $`h`-orthogonal,
projection $`P^g_S`, $`P^h_S`.

The *canonical homeomorphism* $`G_k^g(E) \simeq_{t} G_k^h(E)`
({forward}`TauCeti.grassmannBundle.metricChangeHomeomorph`) keeps the plane and changes its
presentation: it sends $`(x, P^g_S)` to $`(x, P^h_S)`
({forward}`TauCeti.grassmannBundle.metricChangeHomeomorph_fiberIncl`,
{forward}`TauCeti.WithFiberMetric.grassmannianMap_metricChange_starProjection`). It is the map of
Grassmann bundles induced by the identity of the fibres, seen as continuous linear equivalences
$`\operatorname{WithFiberMetric}(g, x) \simeq_{L[\mathbb{R}]} \operatorname{WithFiberMetric}(h, x)`
({name}`TauCeti.WithFiberMetric.metricChange`, in
{module}`TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric`), which are constant in
coordinates ({name}`TauCeti.grassmannBundle.mapLinearEquivHomeomorph`). The homeomorphisms are
functorial: $`G_k^g \to G_k^g` is the identity
({forward}`TauCeti.grassmannBundle.metricChangeHomeomorph_self`), and
$`G_k^g \to G_k^h \to G_k^{h'}` is $`G_k^g \to G_k^{h'}`
({forward}`TauCeti.grassmannBundle.metricChangeHomeomorph_trans`). It differs from the homeomorphism
{name}`TauCeti.grassmannBundle.map` induced by the metric change isometries
{name (scope := "TauCeti.Topology.VectorBundle.Riemannian.MetricChange.Basic")}`Bundle.ContinuousRiemannianMetric.metricChangeIsometry`
of a continuous Riemannian bundle, which identifies its Grassmann bundle with $`G_k^h` but moves the
planes.

The canonical homeomorphism is not the identity on projections: the $`h`-orthogonal projection onto
a plane is in general not the $`g`-orthogonal one. It is when $`h = c^2 g` for a constant $`c`
({forward}`TauCeti.grassmannBundle.coe_metricChangeHomeomorph_of_inner_eq`): orthogonal projections
only depend on the inner product up to a constant factor.

On a Riemannian manifold $`(M, g)` these are the Grassmann bundles $`G_k(M)` of tangent $`k`-planes
for two Riemannian metrics, on which varifolds are measures (W. K. Allard, *On the first variation
of a varifold*, Section 3).

## Main declarations

* {forward}`TauCeti.grassmannBundle.metricChangeHomeomorph`: the canonical homeomorphism
  $`G_k^g(E) \simeq_{t} G_k^h(E)`, $`(x, P^g_S) \mapsto (x, P^h_S)`.

## Main results

* {forward}`TauCeti.WithFiberMetric.grassmannianMap_metricChange_starProjection`: the canonical map
  sends the $`g`-orthogonal projection onto $`S` to the $`h`-orthogonal projection onto $`S`.
* {forward}`TauCeti.grassmannBundle.metricChangeHomeomorph_trans`: functoriality in the metrics.
* {forward}`TauCeti.grassmannBundle.coe_metricChangeHomeomorph_of_inner_eq`: for $`h = c^2 g` the
  canonical homeomorphism is the identity on projections.

## References

* W. K. Allard, _On the first variation of a varifold_, Ann. of Math. (2) 95 (1972), 417–491,
  Section 3.
-/

public section

noncomputable section

open Bundle Filter Set Topology ContinuousLinearMap Module
open scoped InnerProductSpace

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

namespace WithFiberMetric

variable (g h : ContinuousRiemannianMetric F E) [∀ b, FiniteDimensional ℝ (E b)] {k : ℕ}

/-- *The change of metric sends $`P^g_S` to $`P^h_S`*: the map of Grassmannians induced by the
change of metric sends the {lean}`g`-orthogonal projection onto a {lean}`k`-plane {lean}`S` to the
{lean}`h`-orthogonal projection onto the same plane. -/
theorem grassmannianMap_metricChange_starProjection (b : B)
    (S : Submodule ℝ (WithFiberMetric g b))
    (hS : S.starProjection ∈ Euclidean.grassmannian ℝ (WithFiberMetric g b) k) :
    (metricChange g h b).grassmannianMap k ⟨S.starProjection, hS⟩ =
      ⟨(S.map (metricChange g h b : WithFiberMetric g b →ₗ[ℝ] WithFiberMetric h b)).starProjection,
        Euclidean.grassmannian.starProjection_mem (by
          rw [← Euclidean.grassmannian.finrank_range hS, Submodule.range_starProjection]
          exact (LinearEquiv.finrank_map_eq (metricChange g h b).toLinearEquiv S))⟩ := by
  refine Euclidean.grassmannian.ext_range ?_
  rw [ContinuousLinearEquiv.range_coe_grassmannianMap_apply]
  simp only [Submodule.range_starProjection]

end WithFiberMetric

namespace grassmannBundle

open WithFiberMetric

variable [∀ b, FiniteDimensional ℝ (E b)] (g h h' : ContinuousRiemannianMetric F E)

variable (k : ℕ)

/-- The *canonical homeomorphism between the Grassmann bundles of two fibre metrics* {lean}`g` and
{lean}`h`: a {lean}`k`-plane $`S` of $`E_x`, recorded by its {lean}`g`-orthogonal projection
$`P^g_S`, goes to the same plane recorded by its {lean}`h`-orthogonal projection $`P^h_S`. It is the
map induced by the changes of metric, which are the identity in coordinates. -/
def metricChangeHomeomorph :
    grassmannBundle F (WithFiberMetric g) k ≃ₜ grassmannBundle F (WithFiberMetric h) k :=
  mapLinearEquivHomeomorph k (metricChange g h) (continuousAt_inCoordinates_metricChange g h)

theorem coe_metricChangeHomeomorph :
    (metricChangeHomeomorph g h k :
        grassmannBundle F (WithFiberMetric g) k → grassmannBundle F (WithFiberMetric h) k) =
      mapLinearEquiv id (metricChange g h) :=
  coe_mapLinearEquivHomeomorph _ _

/-- The inverse of the canonical homeomorphism from {lean}`g` to {lean}`h` is the canonical
homeomorphism from {lean}`h` to {lean}`g`. -/
@[simp]
theorem metricChangeHomeomorph_symm :
    (metricChangeHomeomorph g h k).symm = metricChangeHomeomorph h g k := by
  refine Homeomorph.ext fun p ↦ ?_
  rw [coe_metricChangeHomeomorph, metricChangeHomeomorph, coe_mapLinearEquivHomeomorph_symm]
  simp only [metricChange_symm]

variable {k} in
/-- The canonical homeomorphism keeps the base point. -/
@[simp]
theorem proj_metricChangeHomeomorph (p : grassmannBundle F (WithFiberMetric g) k) :
    proj (metricChangeHomeomorph g h k p) = proj p := by
  rw [coe_metricChangeHomeomorph, proj_mapLinearEquiv, id_eq]

variable {k} in
/-- *The canonical homeomorphism sends $`(x, P)` to $`(x, P^h_{\operatorname{range} P})`*: over each
point it is the map of Grassmannians induced by the change of metric, which sends the
{lean}`g`-orthogonal projection onto a plane to the {lean}`h`-orthogonal projection onto the same
plane ({name}`TauCeti.WithFiberMetric.grassmannianMap_metricChange_starProjection`). -/
@[simp]
theorem metricChangeHomeomorph_fiberIncl (b : B)
    (P : Euclidean.grassmannian ℝ (WithFiberMetric g b) k) :
    metricChangeHomeomorph g h k (fiberIncl F (WithFiberMetric g) k b P) =
      fiberIncl F (WithFiberMetric h) k b ((metricChange g h b).grassmannianMap k P) := by
  rw [coe_metricChangeHomeomorph]
  exact mapLinearEquiv_fiberIncl id (metricChange g h) b P

/-- Changing the metric from {lean}`g` to itself is the identity of the Grassmann bundle. -/
@[simp]
theorem metricChangeHomeomorph_self :
    metricChangeHomeomorph g g k = Homeomorph.refl _ :=
  Homeomorph.ext fun p ↦ by
    rw [coe_metricChangeHomeomorph, show metricChange g g =
      fun x ↦ ContinuousLinearEquiv.refl ℝ (WithFiberMetric g x) from funext (metricChange_self g)]
    exact congrFun (mapLinearEquiv_id (F := F) (E := WithFiberMetric g) (k := k)) p

/-- *Functoriality in the metric.* Changing the metric from {lean}`g` to {lean}`h` and then to
{lean}`h'` is changing it from {lean}`g` to {lean}`h'`. -/
theorem metricChangeHomeomorph_trans :
    (metricChangeHomeomorph g h k).trans (metricChangeHomeomorph h h' k) =
      metricChangeHomeomorph g h' k :=
  Homeomorph.ext fun p ↦ by
    rw [Homeomorph.trans_apply, coe_metricChangeHomeomorph, coe_metricChangeHomeomorph,
      coe_metricChangeHomeomorph, ← Function.comp_apply (f := mapLinearEquiv id _),
      ← mapLinearEquiv_comp]
    exact congrArg (fun L ↦ mapLinearEquiv id L p) (funext fun x ↦ metricChange_trans g h h' x)

variable {g h k} in
/-- *For $`h = c^2 g` the canonical homeomorphism is the identity on projections*: when $`h = c^2 g`
with a constant {lean}`c`, the {lean}`h`-orthogonal projection onto a plane is its
{lean}`g`-orthogonal projection, so $`(x, P) \mapsto (x, P)`, the projection read through the change
of metric, which is the identity of the fibre. -/
theorem coe_metricChangeHomeomorph_of_inner_eq {c : ℝ}
    (hgh : ∀ b u v, h.inner b u v = c ^ 2 * g.inner b u v)
    (p : grassmannBundle F (WithFiberMetric g) k) :
    (metricChangeHomeomorph g h k p).val =
      ⟨p.val.proj, (metricChange g h p.val.proj : _ →L[ℝ] _) ∘L p.val.snd ∘L
        (metricChange h g p.val.proj : _ →L[ℝ] _)⟩ := by
  rw [coe_metricChangeHomeomorph, coe_mapLinearEquiv_of_inner_map_map id (metricChange g h)
    (fun b u v ↦ by rw [inner_metricChange, inner_eq]; exact hgh b u v) p, metricChange_symm]
  simp only [id_eq]

end grassmannBundle

end TauCeti
