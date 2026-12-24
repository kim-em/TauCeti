/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.SecondFundamentalForm.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Convexity of the boundary of a Riemannian manifold

Let $`M` be a Riemannian manifold with boundary modelled on the half-space
$`\mathcal{R}\partial (n + 1)`, and let $`\mathrm{II}_q` be the second fundamental form of the
boundary at $`q \in \partial M` ({name}`TauCeti.boundarySecondFundamentalForm`), with the sign for
which the closed unit ball has $`\mathrm{II} = h`. The boundary is

* _strictly convex at $`q`_ ({forward}`TauCeti.IsStrictlyConvexAt`) if $`\mathrm{II}_q(u, u) > 0`
  for every nonzero $`u \in T_q\partial M`, that is, the quadratic form of $`\mathrm{II}_q` is
  positive definite ({name}`QuadraticMap.PosDef`);
* _convex at $`q`_ ({forward}`TauCeti.IsConvexAt`) if $`\mathrm{II}_q(u, u) \ge 0` for every
  $`u \in T_q\partial M`, that is, $`\mathrm{II}_q` is nonnegative ({name}`LinearMap.IsNonneg`);
* _strictly concave at $`q`_ ({forward}`TauCeti.IsStrictlyConcaveAt`) if $`\mathrm{II}_q(u, u) < 0`
  for every nonzero $`u \in T_q\partial M`, that is, the quadratic form of $`-\mathrm{II}_q` is
  positive definite.

{forward}`TauCeti.IsStrictlyConvexOn` applied to $`S` asks for strict convexity at every point of
$`S \subseteq \partial M`, and {forward}`TauCeti.IsStrictlyConvexBoundary` at every point of
$`\partial M`.

## Main statements

* {forward}`TauCeti.IsStrictlyConvexAt.isConvexAt`: strict convexity implies convexity.
* {forward}`TauCeti.IsStrictlyConvexAt.not_isStrictlyConcaveAt`: for $`n \ge 1`, strict convexity
  and strict concavity at a point exclude each other.
* {forward}`TauCeti.isStrictlyConvexAt_iff_of_eq_mul`,
  {forward (full := TauCeti.isConvexAt_iff_of_eq_mul)}`isConvexAt_iff_of_eq_mul` and
  {forward (full := TauCeti.isStrictlyConcaveAt_iff_of_eq_mul)}`isStrictlyConcaveAt_iff_of_eq_mul`:
  for $`n \ge 1`, at a point where $`\mathrm{II}_q(u, u) = c\, b(u, u)` for a constant $`c` and a
  positive definite form $`b` such as an induced metric, the boundary is strictly convex, convex or
  strictly concave exactly when $`0 < c`, $`0 \le c` or $`c < 0`.
* {forward}`TauCeti.isStrictlyConvexAt_iff_true_of_subsingleton_boundaryTangentSpace` and
  {forward}`TauCeti.isStrictlyConcaveAt_iff_true_of_subsingleton_boundaryTangentSpace`: both
  predicates are vacuous when $`T_q\partial M` is subsingleton, as in dimension one ($`n = 0`). The
  uniform bound $`\mathrm{II}_q(u, u) \ge c\, h_q(u, u)` holds for every $`c` there
  ({forward}`TauCeti.mul_boundaryInducedForm_le_boundarySecondFundamentalForm_of_eq_zero`).
* {forward}`TauCeti.RiemannianIsometry.isStrictlyConvexAt_iff`,
  {forward (full := TauCeti.RiemannianIsometry.isConvexAt_iff)}`isConvexAt_iff`,
  {forward (full := TauCeti.RiemannianIsometry.isStrictlyConcaveAt_iff)}`isStrictlyConcaveAt_iff`,
  {forward (full := TauCeti.RiemannianIsometry.isStrictlyConvexOn_iff)}`isStrictlyConvexOn_iff` and
  {forward (full := TauCeti.RiemannianIsometry.isStrictlyConvexBoundary_iff)}`isStrictlyConvexBoundary_iff`:
  the predicates are invariant under isometries of Riemannian manifolds with boundary, since
  corresponding tangent vectors of the boundaries ({name}`TauCeti.BoundaryTangentCorr`) have the
  same second fundamental form.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Definition 3.1.7.
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The boundary is *strictly convex at* $`q \in \partial M` if $`\mathrm{II}_q(u, u) > 0` for every
nonzero $`u \in T_q\partial M`, that is, the quadratic form of $`\mathrm{II}_q` is positive
definite. -/
def IsStrictlyConvexAt (q : (𝓡∂ (n + 1)).boundary M) : Prop :=
  (boundarySecondFundamentalForm q).toQuadraticMap.PosDef

/-- The boundary is *convex at* $`q \in \partial M` if $`\mathrm{II}_q(u, u) \ge 0` for every
$`u \in T_q\partial M`, that is, $`\mathrm{II}_q` is nonnegative. -/
def IsConvexAt (q : (𝓡∂ (n + 1)).boundary M) : Prop :=
  LinearMap.IsNonneg (boundarySecondFundamentalForm q)

/-- The boundary is *strictly concave at* $`q \in \partial M` if $`\mathrm{II}_q(u, u) < 0` for
every nonzero $`u \in T_q\partial M`, that is, the quadratic form of $`-\mathrm{II}_q` is positive
definite. -/
def IsStrictlyConcaveAt (q : (𝓡∂ (n + 1)).boundary M) : Prop :=
  (-(boundarySecondFundamentalForm q).toQuadraticMap).PosDef

/-- The boundary is *strictly convex on* $`S \subseteq \partial M` if it is strictly convex at every
point of {lean}`S`. -/
def IsStrictlyConvexOn (S : Set ((𝓡∂ (n + 1)).boundary M)) : Prop :=
  ∀ q ∈ S, IsStrictlyConvexAt q

variable (n M) in
/-- The boundary of {lean}`M` is *strictly convex* if it is strictly convex at every point of
$`\partial M`. -/
def IsStrictlyConvexBoundary : Prop :=
  ∀ q : (𝓡∂ (n + 1)).boundary M, IsStrictlyConvexAt q

/-- Strict convexity at {lean}`q` is positive definiteness of the quadratic form of
$`\mathrm{II}_q`. -/
theorem isStrictlyConvexAt_iff_posDef {q : (𝓡∂ (n + 1)).boundary M} :
    IsStrictlyConvexAt q ↔ (boundarySecondFundamentalForm q).toQuadraticMap.PosDef :=
  Iff.rfl

/-- Strict convexity at {lean}`q`: $`\mathrm{II}_q(u, u) > 0` for every nonzero
$`u \in T_q\partial M`. -/
theorem isStrictlyConvexAt_iff {q : (𝓡∂ (n + 1)).boundary M} :
    IsStrictlyConvexAt q ↔ ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
      0 < boundarySecondFundamentalForm q u u := by
  simp only [isStrictlyConvexAt_iff_posDef, QuadraticMap.PosDef,
    LinearMap.BilinMap.toQuadraticMap_apply]

/-- Convexity at {lean}`q` is nonnegativity of $`\mathrm{II}_q`. -/
theorem isConvexAt_iff_isNonneg {q : (𝓡∂ (n + 1)).boundary M} :
    IsConvexAt q ↔ LinearMap.IsNonneg (boundarySecondFundamentalForm q) :=
  Iff.rfl

/-- Convexity at {lean}`q`: $`\mathrm{II}_q(u, u) \ge 0` for every $`u \in T_q\partial M`. -/
theorem isConvexAt_iff {q : (𝓡∂ (n + 1)).boundary M} :
    IsConvexAt q ↔ ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
      0 ≤ boundarySecondFundamentalForm q u u :=
  LinearMap.isNonneg_def

/-- Strict concavity at {lean}`q` is positive definiteness of the quadratic form of
$`-\mathrm{II}_q`. -/
theorem isStrictlyConcaveAt_iff_posDef {q : (𝓡∂ (n + 1)).boundary M} :
    IsStrictlyConcaveAt q ↔ (-(boundarySecondFundamentalForm q).toQuadraticMap).PosDef :=
  Iff.rfl

/-- Strict concavity at {lean}`q`: $`\mathrm{II}_q(u, u) < 0` for every nonzero
$`u \in T_q\partial M`. -/
theorem isStrictlyConcaveAt_iff {q : (𝓡∂ (n + 1)).boundary M} :
    IsStrictlyConcaveAt q ↔ ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
      boundarySecondFundamentalForm q u u < 0 := by
  simp only [isStrictlyConcaveAt_iff_posDef, QuadraticMap.PosDef, neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, neg_pos]

/-- Strict convexity on {lean}`S`: strict convexity at every point of {lean}`S`. -/
theorem isStrictlyConvexOn_iff {S : Set ((𝓡∂ (n + 1)).boundary M)} :
    IsStrictlyConvexOn S ↔ ∀ q ∈ S, IsStrictlyConvexAt q :=
  Iff.rfl

/-- Strict convexity of the boundary: strict convexity at every point of $`\partial M`. -/
theorem isStrictlyConvexBoundary_iff :
    IsStrictlyConvexBoundary n M ↔ ∀ q : (𝓡∂ (n + 1)).boundary M, IsStrictlyConvexAt q :=
  Iff.rfl

/-- The boundary is strictly convex on all of $`\partial M` exactly when it is strictly convex. -/
@[simp]
theorem isStrictlyConvexOn_univ_iff :
    IsStrictlyConvexOn (Set.univ : Set ((𝓡∂ (n + 1)).boundary M)) ↔
      IsStrictlyConvexBoundary n M :=
  ⟨fun h q ↦ h q (Set.mem_univ q), fun h q _ ↦ h q⟩

/-- Strict convexity at a point implies convexity there. -/
theorem IsStrictlyConvexAt.isConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (h : IsStrictlyConvexAt q) : IsConvexAt q :=
  isConvexAt_iff.2 fun u ↦ (h.nonneg u).trans_eq (LinearMap.BilinMap.toQuadraticMap_apply _ u)

/-- For $`n \ge 1`, the boundary is not both strictly convex and strictly concave at a point: the
tangent space of the boundary has a nonzero vector. -/
theorem IsStrictlyConvexAt.not_isStrictlyConcaveAt [NeZero n] {q : (𝓡∂ (n + 1)).boundary M}
    (h : IsStrictlyConvexAt q) : ¬ IsStrictlyConcaveAt q := fun h' ↦ by
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  exact (isStrictlyConvexAt_iff.1 h u hu).not_gt (isStrictlyConcaveAt_iff.1 h' u hu)

/-- *Strict convexity where $`\mathrm{II}` is a multiple of a positive form.* For $`n \ge 1`, if
$`\mathrm{II}_q(u, u) = c\, b(u, u)` for all $`u`, for a constant {lean}`c` and a bilinear form
{lean}`b` on $`T_q\partial M` with $`b(u, u) > 0` for $`u \ne 0` (for instance the induced metric
$`h_q`, of this or of any other Riemannian metric on {lean}`M`), the boundary is strictly convex at
{lean}`q` exactly when $`0 < c`. -/
theorem isStrictlyConvexAt_iff_of_eq_mul [NeZero n] {q : (𝓡∂ (n + 1)).boundary M} {c : ℝ}
    {b : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)}
    (hb : ∀ u, u ≠ 0 → 0 < b u u) (h : ∀ u, boundarySecondFundamentalForm q u u = c * b u u) :
    IsStrictlyConvexAt q ↔ 0 < c := by
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  simp only [isStrictlyConvexAt_iff, h]
  exact ⟨fun H ↦ (mul_pos_iff_of_pos_right (hb u hu)).1 (H u hu),
    fun hc v hv ↦ mul_pos hc (hb v hv)⟩

/-- *Convexity where $`\mathrm{II}` is a multiple of a positive form.* For $`n \ge 1`, if
$`\mathrm{II}_q(u, u) = c\, b(u, u)` for all $`u`, for a constant {lean}`c` and a bilinear form
{lean}`b` on $`T_q\partial M` with $`b(u, u) > 0` for $`u \ne 0`, the boundary is convex at
{lean}`q` exactly when $`0 \le c`. -/
theorem isConvexAt_iff_of_eq_mul [NeZero n] {q : (𝓡∂ (n + 1)).boundary M} {c : ℝ}
    {b : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)}
    (hb : ∀ u, u ≠ 0 → 0 < b u u) (h : ∀ u, boundarySecondFundamentalForm q u u = c * b u u) :
    IsConvexAt q ↔ 0 ≤ c := by
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  simp only [isConvexAt_iff, h]
  refine ⟨fun H ↦ (mul_nonneg_iff_of_pos_right (hb u hu)).1 (H u), fun hc v ↦ ?_⟩
  obtain rfl | hv := eq_or_ne v 0
  · simp
  · exact mul_nonneg hc (hb v hv).le

/-- *Strict concavity where $`\mathrm{II}` is a multiple of a positive form.* For $`n \ge 1`, if
$`\mathrm{II}_q(u, u) = c\, b(u, u)` for all $`u`, for a constant {lean}`c` and a bilinear form
{lean}`b` on $`T_q\partial M` with $`b(u, u) > 0` for $`u \ne 0`, the boundary is strictly concave
at {lean}`q` exactly when $`c < 0`. -/
theorem isStrictlyConcaveAt_iff_of_eq_mul [NeZero n] {q : (𝓡∂ (n + 1)).boundary M} {c : ℝ}
    {b : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)}
    (hb : ∀ u, u ≠ 0 → 0 < b u u) (h : ∀ u, boundarySecondFundamentalForm q u u = c * b u u) :
    IsStrictlyConcaveAt q ↔ c < 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  simp only [isStrictlyConcaveAt_iff, h]
  exact ⟨fun H ↦ neg_of_mul_neg_left (H u hu) (hb u hu).le,
    fun hc v hv ↦ mul_neg_of_neg_of_pos hc (hb v hv)⟩

/-- Strict convexity at {lean}`q` is vacuous when the boundary tangent space has no nonzero vector.
-/
@[simp] theorem isStrictlyConvexAt_iff_true_of_subsingleton_boundaryTangentSpace
    {q : (𝓡∂ (n + 1)).boundary M} [Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)] :
    IsStrictlyConvexAt q ↔ True := by
  have h : IsStrictlyConvexAt q :=
    isStrictlyConvexAt_iff.2 fun u hu ↦ (hu (Subsingleton.elim u 0)).elim
  exact iff_true_intro h

/-- Strict concavity at {lean}`q` is vacuous when the boundary tangent space has no nonzero vector.
-/
@[simp] theorem isStrictlyConcaveAt_iff_true_of_subsingleton_boundaryTangentSpace
    {q : (𝓡∂ (n + 1)).boundary M} [Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)] :
    IsStrictlyConcaveAt q ↔ True := by
  have h : IsStrictlyConcaveAt q :=
    isStrictlyConcaveAt_iff.2 fun u hu ↦ (hu (Subsingleton.elim u 0)).elim
  exact iff_true_intro h

/-- In dimension one ($`n = 0`) the tangent space of the boundary is zero, so the boundary is
strictly convex at every point. -/
theorem isStrictlyConvexAt_of_eq_zero (hn : n = 0) (q : (𝓡∂ (n + 1)).boundary M) :
    IsStrictlyConvexAt q := by
  subst hn
  exact isStrictlyConvexAt_iff_true_of_subsingleton_boundaryTangentSpace.2 trivial

/-- In dimension one ($`n = 0`) the tangent space of the boundary is zero, so the boundary is
strictly concave at every point. -/
theorem isStrictlyConcaveAt_of_eq_zero (hn : n = 0) (q : (𝓡∂ (n + 1)).boundary M) :
    IsStrictlyConcaveAt q := by
  subst hn
  exact isStrictlyConcaveAt_iff_true_of_subsingleton_boundaryTangentSpace.2 trivial

/-- In dimension one ($`n = 0`) the tangent space of the boundary is zero, so the uniform bound
$`\mathrm{II}_q(u, u) \ge c\, h_q(u, u)` holds for every constant {lean}`c`. -/
theorem mul_boundaryInducedForm_le_boundarySecondFundamentalForm_of_eq_zero (hn : n = 0) (c : ℝ)
    (q : (𝓡∂ (n + 1)).boundary M) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    c * boundaryInducedForm q u u ≤ boundarySecondFundamentalForm q u u := by
  subst hn
  rw [Subsingleton.elim u 0, map_zero, map_zero, mul_zero]

/-! ### Invariance under isometries -/

variable [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) 2 M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M' ↦ TangentSpace (𝓡∂ (n + 1)) x)]

namespace RiemannianIsometry

variable (Φ : RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) M M') (q : (𝓡∂ (n + 1)).boundary M)

/-- An isometry {lean}`Φ` transfers a condition on the vanishing of a tangent vector of the boundary
and on its second fundamental form between $`T_{\Phi q}\partial M'` and $`T_q\partial M`, through
corresponding vectors. -/
private theorem forall_boundaryTangent_iff (p : Prop → ℝ → Prop) :
    (∀ u' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (⟨Φ q, Φ.apply_mem_boundary q.property⟩ : (𝓡∂ (n + 1)).boundary M'),
        p (u' = 0) (boundarySecondFundamentalForm _ u' u')) ↔
      ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
        p (u = 0) (boundarySecondFundamentalForm q u u) := by
  refine ⟨fun h u ↦ ?_, fun h u' ↦ ?_⟩
  · obtain ⟨u', hc⟩ := exists_boundaryTangentCorr (by simp) Φ.toDiffeomorph q u
    rw [← hc.eq_zero_iff (Φ.mfderiv_injective q),
      ← Φ.boundarySecondFundamentalForm_map q u u u' u' hc hc]
    exact h u'
  · obtain ⟨u, hc⟩ := exists_boundaryTangentCorr_symm (by simp) Φ.toDiffeomorph q u'
    rw [hc.eq_zero_iff (Φ.mfderiv_injective q),
      Φ.boundarySecondFundamentalForm_map q u u u' u' hc hc]
    exact h u

/-- Strict convexity of the boundary at a point is invariant under isometries. -/
@[simp]
theorem isStrictlyConvexAt_iff :
    IsStrictlyConvexAt (⟨Φ q, Φ.apply_mem_boundary q.property⟩ : (𝓡∂ (n + 1)).boundary M') ↔
      IsStrictlyConvexAt q := by
  simp only [TauCeti.isStrictlyConvexAt_iff, ne_eq]
  exact Φ.forall_boundaryTangent_iff q fun z r ↦ ¬z → 0 < r

/-- Strict concavity of the boundary at a point is invariant under isometries. -/
@[simp]
theorem isStrictlyConcaveAt_iff :
    IsStrictlyConcaveAt (⟨Φ q, Φ.apply_mem_boundary q.property⟩ : (𝓡∂ (n + 1)).boundary M') ↔
      IsStrictlyConcaveAt q := by
  simp only [TauCeti.isStrictlyConcaveAt_iff, ne_eq]
  exact Φ.forall_boundaryTangent_iff q fun z r ↦ ¬z → r < 0

/-- Convexity of the boundary at a point is invariant under isometries. -/
@[simp]
theorem isConvexAt_iff :
    IsConvexAt (⟨Φ q, Φ.apply_mem_boundary q.property⟩ : (𝓡∂ (n + 1)).boundary M') ↔
      IsConvexAt q := by
  rw [TauCeti.isConvexAt_iff, TauCeti.isConvexAt_iff]
  exact Φ.forall_boundaryTangent_iff q fun _ r ↦ 0 ≤ r

/-- Strict convexity of the boundary on a set is invariant under isometries: $`\partial M'` is
strictly convex on {lean}`S'` exactly when $`\partial M` is strictly convex on the preimage of
{lean}`S'` under {lean}`Φ`. -/
theorem isStrictlyConvexOn_iff (Φ : RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) M M')
    {S' : Set ((𝓡∂ (n + 1)).boundary M')} :
    IsStrictlyConvexOn S' ↔ IsStrictlyConvexOn
      {q : (𝓡∂ (n + 1)).boundary M | ⟨Φ q, Φ.apply_mem_boundary q.property⟩ ∈ S'} := by
  simp only [TauCeti.isStrictlyConvexOn_iff, Set.mem_ofPred_eq]
  refine ⟨fun h q hq ↦ (Φ.isStrictlyConvexAt_iff q).1 (h _ hq), fun h q' hq' ↦ ?_⟩
  have hq : Φ.symm (q' : M') ∈ (𝓡∂ (n + 1)).boundary M :=
    Φ.symm.apply_mem_boundary q'.property
  have hΦq : (⟨Φ (Φ.symm q'), Φ.apply_mem_boundary hq⟩ : (𝓡∂ (n + 1)).boundary M') = q' :=
    Subtype.ext (Φ.apply_symm_apply _)
  rw [← hΦq] at hq' ⊢
  exact (Φ.isStrictlyConvexAt_iff ⟨_, hq⟩).2 (h _ hq')

/-- Strict convexity of the boundary is invariant under isometries. -/
theorem isStrictlyConvexBoundary_iff (Φ : RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) M M') :
    IsStrictlyConvexBoundary n M' ↔ IsStrictlyConvexBoundary n M := by
  rw [← isStrictlyConvexOn_univ_iff, ← isStrictlyConvexOn_univ_iff, Φ.isStrictlyConvexOn_iff]
  simp only [Set.mem_univ, Set.ofPred_true]

end RiemannianIsometry

end TauCeti
