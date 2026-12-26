/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Topology.VectorBundle.Riemannian.Induced
import TauCeti.Topology.VectorBundle.Riemannian.MetricChange.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphism invariance of the Stiefel–Whitney classes

The Stiefel–Whitney classes $`w_i(E)` of a real vector bundle $`E \to B` over a compact base
({name}`TauCeti.stiefelWhitneyClass`) are read off the projectivization of $`E`, which is built from
the orthonormal frames of a metric on $`E`, and isometric bundles have the same classes
({name}`TauCeti.stiefelWhitneyClass_eq_of_linearIsometryEquiv`). This file shows that the classes
depend on neither the metric nor an isometry: they are invariants of the isomorphism class of the
underlying vector bundle.

* For a bundle whose fibre inner products have continuously varying norms and any second continuous
  Riemannian metric $`h`, the classes computed with $`h` are those computed with the given inner
  products ({forward}`TauCeti.stiefelWhitneyClass_withFiberMetric`). The fibrewise inverse square
  root of the Riesz operator of $`h` is a continuous family of isometries from the given metric to
  $`h` ({name}`Bundle.ContinuousRiemannianMetric.metricChangeIsometry`).
* *Naturality under bundle isomorphisms*: for a continuous map $`f : B' \to B` and linear
  isomorphisms $`\Phi(b) : E'(b) \simeq_L E(f(b))` of the fibres, continuous as a map of total
  spaces and not necessarily isometric, $`f^* w_i(E) = w_i(E')`
  ({forward}`TauCeti.singularCohomologyMap_stiefelWhitneyClass_of_continuousLinearEquiv`). Pulling
  the metric of $`E` back along $`\Phi` ({name}`TauCeti.inducedMetric`) makes $`\Phi` an isometry,
  and the previous item changes the metric of $`E'` back to its own. Over the identity, isomorphic
  bundles have the same classes
  ({forward}`TauCeti.stiefelWhitneyClass_eq_of_continuousLinearEquiv`).
* For a vector bundle with no metric of its own, such as the tangent bundle of a manifold, the
  classes computed with the copies {name}`TauCeti.WithFiberMetric` $`g` of its fibres carrying a
  continuous Riemannian metric $`g` are natural under bundle isomorphisms over any continuous map of
  the bases, such as the differential of a diffeomorphism
  ({forward}`TauCeti.singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_of_continuousLinearEquiv`),
  and in particular do not depend on $`g`
  ({forward}`TauCeti.stiefelWhitneyClass_withFiberMetric_eq`).

## Main results

* {forward}`TauCeti.stiefelWhitneyClass_withFiberMetric`: changing the metric of a bundle with
  continuous fibre norms does not change its classes.
* {forward}`TauCeti.singularCohomologyMap_stiefelWhitneyClass_of_continuousLinearEquiv`: naturality,
  $`f^* w_i(E) = w_i(E')` for a bundle isomorphism $`E' \to E` over $`f`.
* {forward}`TauCeti.stiefelWhitneyClass_eq_of_continuousLinearEquiv`: isomorphic bundles have the
  same classes.
* {forward}`TauCeti.singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_of_continuousLinearEquiv`,
  {forward}`TauCeti.stiefelWhitneyClass_withFiberMetric_eq_of_continuousLinearEquiv`,
  {forward}`TauCeti.stiefelWhitneyClass_withFiberMetric_eq`: the same for bundles with no metric of
  their own, whatever the continuous Riemannian metrics used to compute the classes.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §2 (Euclidean vector bundles) and §4 (the Stiefel–Whitney classes of
  isomorphic bundles).
* A. Hatcher, _Vector Bundles and K-Theory_, §3.1.
-/

public section

open Bundle Module

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Fact (finrank ℝ V = finrank ℝ F)]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [Fact (finrank ℝ V = finrank ℝ F')]
  {B' : Type} [TopologicalSpace B'] [CompactSpace B']

section Riemannian

variable {E : B → Type} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

omit [Fact (finrank ℝ V = finrank ℝ F')] in
/-- *The Stiefel–Whitney classes do not depend on the metric.* For a bundle whose fibre inner
products have continuously varying norms, and a second continuous Riemannian metric {lean}`h`, the
classes of the copy {lean}`WithFiberMetric h` of the bundle carrying {lean}`h` are those of the
bundle: the metric change isometries are a continuous family of isometries between the two. -/
@[simp]
theorem stiefelWhitneyClass_withFiberMetric [ContinuousFiberNorm F E]
    (h : ContinuousRiemannianMetric F E) (i : ℕ) :
    stiefelWhitneyClass F (WithFiberMetric h) V i = stiefelWhitneyClass F E V i :=
  have := VectorBundle.finiteDimensional ℝ F E
  have := ContinuousFiberNorm.isContinuousRiemannianBundle (F := F) (E := E)
  stiefelWhitneyClass_eq_of_linearIsometryEquiv (F' := F)
    (Φ := fun b ↦ (h.metricChangeIsometry b).symm) h.continuous_metricChangeIsometry_symm i

/-- *Naturality of the Stiefel–Whitney classes under bundle isomorphisms.* Let $`f : B' \to B` be a
continuous map of compact spaces and $`\Phi(b) : E'(b) \simeq_L E(f(b))` linear isomorphisms of the
fibres, continuous as a map of total spaces. Then $`f^* w_i(E) = w_i(E')` for every {lean}`i`. The
fibre inner products of both bundles have continuously varying norms. The isomorphisms need not be
isometric: they are isometries for the metric on {lean}`E'` induced from {lean}`E`, which gives the
same classes as the inner products of {lean}`E'`. -/
theorem singularCohomologyMap_stiefelWhitneyClass_of_continuousLinearEquiv
    [ContinuousFiberNorm F E] {E' : B' → Type}
    [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {f : C(B', B)} {Φ : ∀ b, E' b ≃L[ℝ] E (f b)}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (f v.proj) (Φ v.proj v.snd))
    (i : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) i (stiefelWhitneyClass F E V i) =
      stiefelWhitneyClass F' E' V i := by
  let k := inducedMetric Φ hΦ
  -- For the induced metric `k`, every `Φ b` is an isometry onto the fibre of `E`.
  let Ψ (b : B') : WithFiberMetric k b ≃ₗᵢ[ℝ] E (f b) :=
    ((WithFiberMetric.toWithFiberMetric k b).symm.trans (Φ b)).toLinearEquiv.isometryOfInner
      fun u v ↦ by
        simp only [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
          WithFiberMetric.toWithFiberMetric_symm_apply]
        rw [WithFiberMetric.inner_eq]
        exact (inducedMetric_inner_apply Φ hΦ b u v).symm
  have hΨ : Continuous fun v : TotalSpace F' (WithFiberMetric k) ↦
      TotalSpace.mk' F (f v.proj) (Ψ v.proj v.snd) :=
    (hΦ.comp (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm k)).congr fun v ↦ by
      simp [Ψ]
  rw [← stiefelWhitneyClass_withFiberMetric k]
  exact singularCohomologyMap_stiefelWhitneyClass hΨ i

/-- *Isomorphic bundles have the same Stiefel–Whitney classes.* For linear isomorphisms
$`\Phi b : E' b \simeq L E b` of the fibres of two bundles over the same compact base, continuous as
a map of total spaces and not necessarily isometric, $`w_i(E') = w_i(E)` for every {lean}`i`. The
fibre inner products of both bundles have continuously varying norms. -/
theorem stiefelWhitneyClass_eq_of_continuousLinearEquiv [ContinuousFiberNorm F E] {E' : B → Type}
    [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃L[ℝ] E b}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd))
    (i : ℕ) : stiefelWhitneyClass F' E' V i = stiefelWhitneyClass F E V i := by
  rw [← singularCohomologyMap_stiefelWhitneyClass_of_continuousLinearEquiv
    (f := ContinuousMap.id B) hΦ i]
  exact congrArg (· (stiefelWhitneyClass F E V i)) (TopCat.singularCohomologyMap_id _ i)

end Riemannian

section WithFiberMetric

variable {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- *Naturality under bundle isomorphisms for bundles with no metric of their own.* Let
$`f : B' \to B` be a continuous map of compact spaces and $`\Phi(b) : E'(b) \simeq_L E(f(b))` linear
isomorphisms of the fibres of two vector bundles, continuous as a map of total spaces, such as the
differential of a diffeomorphism. For continuous Riemannian metrics {lean}`g'` on {lean}`E'` and
{lean}`g` on {lean}`E`, the pull-backs along {lean}`f` of the classes of {lean}`E` computed with
{lean}`g` are the classes of {lean}`E'` computed with {lean}`g'`. -/
theorem singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_of_continuousLinearEquiv
    {E' : B' → Type}
    [TopologicalSpace (TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    (g' : ContinuousRiemannianMetric F' E') (g : ContinuousRiemannianMetric F E)
    {f : C(B', B)} {Φ : ∀ b, E' b ≃L[ℝ] E (f b)}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (f v.proj) (Φ v.proj v.snd))
    (i : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) i
        (stiefelWhitneyClass F (WithFiberMetric g) V i) =
      stiefelWhitneyClass F' (WithFiberMetric g') V i := by
  let Ψ (b : B') : WithFiberMetric g' b ≃L[ℝ] WithFiberMetric g (f b) :=
    (WithFiberMetric.toWithFiberMetric g' b).symm.trans
      ((Φ b).trans (WithFiberMetric.toWithFiberMetric g (f b)))
  have hΨ : Continuous fun v : TotalSpace F' (WithFiberMetric g') ↦
      TotalSpace.mk' F (E := WithFiberMetric g) (f v.proj) (Ψ v.proj v.snd) :=
    ((WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_iff g
      (p := fun v : TotalSpace F' (WithFiberMetric g') ↦ f v.proj)
      (s := fun v ↦ Φ v.proj ((WithFiberMetric.toWithFiberMetric g' v.proj).symm v.snd))).2
      (hΦ.comp (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm g'))).congr
        fun v ↦ by simp [Ψ]
  exact singularCohomologyMap_stiefelWhitneyClass_of_continuousLinearEquiv hΨ i

/-- *Isomorphism invariance for bundles with no metric of their own.* Let
$`\Phi b : E' b \simeq L E b` be linear isomorphisms of the fibres of two vector bundles, continuous
as a map of total spaces. For continuous Riemannian metrics {lean}`g'` on {lean}`E'` and {lean}`g`
on {lean}`E`, the classes of {lean}`E'` computed with {lean}`g'` are those of {lean}`E` computed
with {lean}`g`. -/
theorem stiefelWhitneyClass_withFiberMetric_eq_of_continuousLinearEquiv {E' : B → Type}
    [TopologicalSpace (TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    (g' : ContinuousRiemannianMetric F' E') (g : ContinuousRiemannianMetric F E)
    {Φ : ∀ b, E' b ≃L[ℝ] E b}
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd))
    (i : ℕ) : stiefelWhitneyClass F' (WithFiberMetric g') V i =
      stiefelWhitneyClass F (WithFiberMetric g) V i := by
  rw [← singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_of_continuousLinearEquiv g' g
    (f := ContinuousMap.id B) hΦ i]
  exact congrArg (· (stiefelWhitneyClass F (WithFiberMetric g) V i))
    (TopCat.singularCohomologyMap_id _ i)

omit [Fact (finrank ℝ V = finrank ℝ F')] in
/-- *The Stiefel–Whitney classes of a vector bundle do not depend on the metric used to compute
them.* For any two continuous Riemannian metrics {lean}`g` and {lean}`h` on a vector bundle, the
classes of the copies of the bundle carrying {lean}`g` and {lean}`h` agree. -/
theorem stiefelWhitneyClass_withFiberMetric_eq (g h : ContinuousRiemannianMetric F E) (i : ℕ) :
    stiefelWhitneyClass F (WithFiberMetric g) V i = stiefelWhitneyClass F (WithFiberMetric h) V i :=
  stiefelWhitneyClass_withFiberMetric_eq_of_continuousLinearEquiv (F' := F) g h
    (Φ := fun b ↦ ContinuousLinearEquiv.refl ℝ (E b)) (continuous_id.congr fun v ↦ by simp) i

end WithFiberMetric

end TauCeti
