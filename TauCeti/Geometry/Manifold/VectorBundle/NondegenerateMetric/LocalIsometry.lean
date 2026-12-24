/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local isometries of nondegenerate metrics

Let $`g` and $`g'` be smooth symmetric nondegenerate metrics on $`M` and $`N`, of any signature. A
_local isometry_ $`f : M \to N` from $`g` to $`g'` is a smooth map whose differential at every point
is invertible and pulls $`g'` back to $`g`:

$`g'_{f x}(df_x v, df_x w) = g_x(v, w)`.

It need not be injective or surjective: a diffeomorphism preserving the metrics is a local
isometry, and so is a covering map whose target metric pulls back to the source metric.

The Levi-Civita connection is natural under local isometries: if $`\nabla` and $`\nabla'` are
Levi-Civita connections of $`g` and $`g'`, then for a vector field $`Y` on $`N` differentiable at
$`f(x)`,

$`df_x(\nabla_v(f^* Y)) = \nabla'_{df_x v} Y`,

where $`f^* Y`, given by {name}`VectorField.mpullback` applied to $`I`, $`J`, $`f` and $`Y`, is the
pullback vector field. The proof transports the Koszul expression along $`f` and concludes by the
nondegeneracy of $`g'`. Since a Levi-Civita connection of a nondegenerate metric is unique on
differentiable vector fields, this determines how any construction of it behaves under
metric-preserving diffeomorphisms.

For metrics coming from Riemannian bundle instances, local isometries are exactly the local
Riemannian isometries {name}`TauCeti.IsLocalRiemannianIsometry`.

## Main definitions and results

In the namespace {name}`TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry)}`IsLocalIsometry`:
  a smooth map with invertible differentials pulling one nondegenerate metric back to another.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.mfderiv_apply_mpullback)}`IsLocalIsometry.mfderiv_apply_mpullback`:
  the differential cancels the pullback of a vector field.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.id)}`IsLocalIsometry.id`
  and
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.comp)}`IsLocalIsometry.comp`:
  the identity and composites.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.isLocalIsometry_ofRiemannianBundle_iff)}`isLocalIsometry_ofRiemannianBundle_iff`:
  for Riemannian metrics, local isometries are the local Riemannian isometries.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.koszul_mpullback)}`IsLocalIsometry.koszul_mpullback`:
  the Koszul expression is natural under local isometries.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.two_apply_mfderiv_eq_koszul)}`IsLocalIsometry.two_apply_mfderiv_eq_koszul`:
  the Koszul formula of a Levi-Civita connection of the source metric, read in the target through
  the differential; it needs no connection of the target metric.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.mfderiv_apply_mpullback_of_isLeviCivitaConnection)}`IsLocalIsometry.mfderiv_apply_mpullback_of_isLeviCivitaConnection`:
  *naturality of Levi-Civita connections* under local isometries.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.mpullback_apply_mpullback_of_isLeviCivitaConnection)}`IsLocalIsometry.mpullback_apply_mpullback_of_isLeviCivitaConnection`:
  the vector-field form $`\nabla_{f^* Y}(f^* Z) = f^*(\nabla'_Y Z)`.

## References

* B. O'Neill, _Semi-Riemannian Geometry with Applications to Relativity_, Academic Press, 1983,
  Ch. 3 (isometries preserve Levi-Civita connections).
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Prop. 5.13.
* {module -checked}`TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita`: the positive-definite
  argument for local Riemannian isometries, adapted here with the inner product replaced by $`g` and
  positivity by nondegeneracy.
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A smooth map $`f : M \to N` is a _local isometry_ from the nondegenerate metric {lean}`g` on
{lean}`M` to the nondegenerate metric {lean}`g'` on {lean}`N` if its differential at every point is
invertible and pulls {lean}`g'` back to {lean}`g`. -/
structure IsLocalIsometry (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := J) (M := N)) (f : M → N) : Prop where
  /-- A local isometry is smooth. -/
  contMDiff : ContMDiff I J ∞ f
  /-- The differential of a local isometry is invertible at every point. -/
  isInvertible_mfderiv (x : M) : (mfderiv I J f x).IsInvertible
  /-- The differential of a local isometry pulls the target metric back to the source metric. -/
  apply_mfderiv (x : M) (v w : TangentSpace I x) :
    g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w

namespace IsLocalIsometry

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}

/-- The differential of a local isometry sends the pullback of a vector field at {lean}`x` to the
value of the field at {lean}`f x`. -/
theorem mfderiv_apply_mpullback (hf : g.IsLocalIsometry g' f) (V : Π y : N, TangentSpace J y)
    (x : M) : mfderiv I J f x (mpullback I J f V x) = V (f x) :=
  (hf.isInvertible_mfderiv x).self_apply_inverse _

/-- Pulling back vector fields along a local isometry preserves their pointwise pairing. -/
theorem apply_mpullback (hf : g.IsLocalIsometry g' f) (V W : Π y : N, TangentSpace J y) (x : M) :
    g x (mpullback I J f V x) (mpullback I J f W x) = g' (f x) (V (f x)) (W (f x)) := by
  rw [← hf.apply_mfderiv, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

variable (g) in
/-- The identity map is a local isometry from a nondegenerate metric to itself. -/
protected theorem id : g.IsLocalIsometry g id where
  contMDiff := contMDiff_id
  isInvertible_mfderiv x := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  apply_mfderiv x v w := by
    simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  {g'' : ContMDiffNondegenerateMetric (I := K) (M := P)}

/-- The composite of two local isometries of nondegenerate metrics is a local isometry. -/
protected theorem comp {f' : N → P} (hf' : g'.IsLocalIsometry g'' f')
    (hf : g.IsLocalIsometry g' f) : g.IsLocalIsometry g'' (f' ∘ f) where
  contMDiff := hf'.contMDiff.comp hf.contMDiff
  isInvertible_mfderiv x := by
    rw [mfderiv_comp x (hf'.contMDiff.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp))]
    exact (hf'.isInvertible_mfderiv (f x)).comp (hf.isInvertible_mfderiv x)
  apply_mfderiv x v w := by
    rw [mfderiv_comp_apply x (hf'.contMDiff.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_comp_apply x (hf'.contMDiff.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)), Function.comp_apply, hf'.apply_mfderiv,
      hf.apply_mfderiv]

end IsLocalIsometry

/-- For the metrics of smooth Riemannian bundle instances, a local isometry is exactly a local
Riemannian isometry. -/
theorem isLocalIsometry_ofRiemannianBundle_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] {f : M → N} :
    (ofRiemannianBundle I M).IsLocalIsometry (ofRiemannianBundle J N) f ↔
      IsLocalRiemannianIsometry I J f := by
  constructor
  · intro hf
    exact ⟨hf.contMDiff, hf.isInvertible_mfderiv, fun x v w ↦ by
      simpa only [ofRiemannianBundle_apply] using hf.apply_mfderiv x v w⟩
  · intro hf
    exact ⟨hf.contMDiff, hf.isInvertible_mfderiv, fun x v w ↦ by
      simpa only [ofRiemannianBundle_apply] using hf.inner_mfderiv x v w⟩

namespace IsLocalIsometry

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
  {X Y Z : Π y : N, TangentSpace J y} {x : M}

/-- Pulling back a vector field differentiable at {lean}`f x` along a local isometry gives a vector
field differentiable at {lean}`x`. -/
theorem mdifferentiableAt_mpullback [CompleteSpace E] (hf : g.IsLocalIsometry g' f)
    (hY : MDiffAt (T% Y) (f x)) :
    MDiffAt (T% (mpullback I J f Y)) x :=
  hY.mpullback_vectorField hf.contMDiff.contMDiffAt (hf.isInvertible_mfderiv x) (by simp)

/-- *Naturality of the Koszul expression.* The Koszul expression of {lean}`g` on the pullbacks of
three vector fields along a local isometry {lean}`f` is the Koszul expression of {lean}`g'` on the
fields themselves, evaluated at the image point. -/
theorem koszul_mpullback [CompleteSpace E] (hf : g.IsLocalIsometry g' f)
    (hX : MDiffAt (T% X) (f x)) (hY : MDiffAt (T% Y) (f x)) (hZ : MDiffAt (T% Z) (f x)) :
    g.koszul (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x =
      g'.koszul X Y Z (f x) := by
  have h := koszulBilinear_mpullback (b := g) (b' := g') (hf.contMDiff.contMDiffAt.of_le (by simp))
    hf.isInvertible_mfderiv (fun y v w ↦ (hf.apply_mfderiv y v w).symm)
    (fun _ _ hV hW ↦ g'.mdifferentiableAt_apply (by simp) hV hW) hX hY hZ
  rw [koszul_apply, koszul_apply]
  simpa only [koszulBilinear_apply] using h

variable [FiniteDimensional ℝ E] {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- *The Koszul formula through a local isometry.* Let $`\nabla` be a Levi-Civita connection of
{lean}`g` and {lean}`f` a local isometry from {lean}`g` to {lean}`g'`. For vector fields {lean}`X`,
{lean}`Y`, {lean}`Z` on {lean}`N` differentiable at {lean}`f x` with $`X(f(x)) = df_x(v)`,
$`2 g'(df_x(\nabla_v(f^* Y)), Z)` at {lean}`f x` is the Koszul expression of {lean}`g'` on
{lean}`X`, {lean}`Y`, {lean}`Z` at {lean}`f x`. No Levi-Civita connection of {lean}`g'` is needed.
-/
theorem two_apply_mfderiv_eq_koszul (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (hX : MDiffAt (T% X) (f x)) (hY : MDiffAt (T% Y) (f x))
    (hZ : MDiffAt (T% Z) (f x)) {v : TangentSpace I x} (hXv : X (f x) = mfderiv I J f x v) :
    2 * g' (f x) (mfderiv I J f x (cov (mpullback I J f Y) x v)) (Z (f x)) =
      g'.koszul X Y Z (f x) := by
  have hXx : mpullback I J f X x = v := by
    rw [mpullback_apply, hXv, (hf.isInvertible_mfderiv x).inverse_apply_self]
  have hk := h.two_apply_eq_koszul (hf.mdifferentiableAt_mpullback hX)
    (hf.mdifferentiableAt_mpullback hY) (hf.mdifferentiableAt_mpullback hZ)
  rw [hf.koszul_mpullback hX hY hZ, hXx] at hk
  rw [← hk, ← hf.apply_mfderiv, hf.mfderiv_apply_mpullback]

variable [FiniteDimensional ℝ F] {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}

/-- *Naturality of Levi-Civita connections under local isometries.* If $`\nabla` and $`\nabla'` are
Levi-Civita connections of the nondegenerate metrics {lean}`g` and {lean}`g'` and {lean}`f` is a
local isometry from {lean}`g` to {lean}`g'`, then $`df_x(\nabla_v(f^* Y)) = \nabla'_{df_x v} Y` for
every vector field {lean}`Y` on {lean}`N` differentiable at {lean}`f x`. -/
theorem mfderiv_apply_mpullback_of_isLeviCivitaConnection (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov')
    (hY : MDiffAt (T% Y) (f x)) (v : TangentSpace I x) :
    mfderiv I J f x (cov (mpullback I J f Y) x v) = cov' Y (f x) (mfderiv I J f x v) := by
  -- Realize the direction `df_x v` by a vector field on `N` and compare both Koszul formulas.
  set X : Π y : N, TangentSpace J y := extend F (mfderiv I J f x v)
  have hX : MDiffAt (T% X) (f x) := mdifferentiableAt_extend J F _
  have hXv : X (f x) = mfderiv I J f x v := extend_apply_self F _
  refine g'.injective_apply_mdifferentiableAt_vectorField (f x) ?_
  ext Z hZ
  have hk := hf.two_apply_mfderiv_eq_koszul h hX hY hZ hXv
  have hk' := h'.two_apply_eq_koszul hX hY hZ
  rw [hXv] at hk'
  dsimp only
  linarith

/-- The covariant derivative of a pulled-back vector field in a pulled-back direction is the
pullback of the covariant derivative: $`\nabla_{f^* Y}(f^* Z) = f^*(\nabla'_Y Z)` at {lean}`x`, for
Levi-Civita connections $`\nabla` and $`\nabla'` of {lean}`g` and {lean}`g'` and a local isometry
{lean}`f` from {lean}`g` to {lean}`g'`. -/
theorem mpullback_apply_mpullback_of_isLeviCivitaConnection (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov')
    (hZ : MDiffAt (T% Z) (f x)) :
    cov (mpullback I J f Z) x (mpullback I J f Y x) =
      mpullback I J f (fun y ↦ cov' Z y (Y y)) x := by
  apply (hf.isInvertible_mfderiv x).injective
  rw [hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h h' hZ, hf.mfderiv_apply_mpullback,
    hf.mfderiv_apply_mpullback]

end IsLocalIsometry

end TauCeti.Manifold.ContMDiffNondegenerateMetric
