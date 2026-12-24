/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Topology.Bases
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensions and inextendibility of nondegenerate metrics

Let $`g` be a symmetric nondegenerate metric of class $`C^k`, of any signature, on a manifold $`M`.
An _extension of class $`C^l`_ of $`(M, g)` is a smooth embedding $`\iota : M \to M'` into a
manifold with the same model, carrying a nondegenerate metric $`g'` of class $`C^l` with
$`\iota^* g' = g`, such that $`\iota` is not surjective. The pair $`(M, g)` is $`C^l`-_inextendible_
if it has no extension of class $`C^l` into a connected Hausdorff manifold in the universe of $`M`.
Inextendibility results such as the $`C^0`-inextendibility of the Schwarzschild spacetime are stated
in these terms, and the regularity $`l` of the extended metric is part of the statement.

On a finite-dimensional model, an extension preserves the signature, and the connectedness of
the target forces the same signature everywhere on it; an extension of a manifold without
boundary is moreover a local diffeomorphism, so its image is open. A proper open subset of a
manifold, with the restricted metric, extends to the whole manifold, and extensions of a manifold
without boundary on a finite-dimensional model compose with isometric smooth embeddings. An
extension whose target is cut down to an open subset containing its image, but not contained in
it, is again an extension. Since a higher regularity of the extended metric is a stronger
requirement on the extension, $`C^l`-inextendibility implies $`C^{l'}`-inextendibility for
$`l \le l'`.

The main result reduces inextendibility to second-countable targets: a connected, second-countable
manifold without boundary on a finite-dimensional model is $`C^l`-inextendible as soon as it has no
$`C^l` extension into a connected, second-countable Hausdorff manifold. Given any extension
$`\iota : M \to M'`, the image $`\iota(M)` is open, nonempty and different from the connected $`M'`,
so it is not closed and has a frontier point $`p`. The union of $`\iota(M)` with a connected chart
neighbourhood of $`p` is a connected, second-countable open subset of $`M'`, strictly larger than
$`\iota(M)`, and $`\iota` into it with the restricted metric is again an extension.

## Main definitions and results

In the namespace {name}`TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsExtension)}`IsExtension`
  applied to $`g`, $`g'` and $`\iota`: $`\iota` is an extension of $`(M, g)` into $`(M', g')`.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsInextendible)}`IsInextendible`
  applied to $`l` and $`g`: $`(M, g)` has no extension of class $`C^l` into a connected Hausdorff
  manifold of the same universe and model;
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.isInextendible_iff)}`isInextendible_iff`
  unfolds it.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsInextendible.mono)}`IsInextendible.mono`:
  $`C^l`-inextendibility implies $`C^{l'}`-inextendibility for $`l \le l'`.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsExtension.isLocalDiffeomorph)}`IsExtension.isLocalDiffeomorph`,
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsExtension.isOpen_range)}`IsExtension.isOpen_range`:
  an extension of a manifold without boundary with finite-dimensional model is a local
  diffeomorphism with open image.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsExtension.signature_apply)}`IsExtension.signature_apply`,
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsExtension.signature_eq)}`IsExtension.signature_eq`:
  an extension with finite-dimensional model preserves the signature, and the extended metric has
  the signature of $`g` at every point of a connected target.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.isExtension_subtypeVal)}`isExtension_subtypeVal`,
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.not_isInextendible_restrictOpenTangentSpace)}`not_isInextendible_restrictOpenTangentSpace`:
  a proper open subset, with the restricted metric, extends to the ambient manifold, so it is not
  inextendible when the ambient manifold is connected and Hausdorff.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsExtension.comp)}`IsExtension.comp`:
  for a manifold without boundary on a finite-dimensional model, extensions compose with isometric
  smooth embeddings.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsExtension.codRestrict)}`IsExtension.codRestrict`:
  an extension cut down to an open subset of the target that contains its image and some point
  outside it.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.isInextendible_iff_forall_secondCountable)}`isInextendible_iff_forall_secondCountable`:
  for a connected second-countable manifold without boundary on a finite-dimensional model,
  inextendibility needs to exclude only second-countable extensions.

## References

* J. Sbierski, *The $`C^0`-inextendibility of the Schwarzschild spacetime and the spacelike
  diameter in Lorentzian geometry*, J. Differential Geom. 108 (2018), §1 (extensions of a
  Lorentzian manifold by isometric embeddings into manifolds of the same dimension).
* G. J. Galloway, E. Ling, J. Sbierski, *Timelike completeness as an obstruction to
  $`C^0`-extensions*, Comm. Math. Phys. 359 (2018).
-/

public section

open Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

universe u

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k l : ℕ∞ω}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-- An _extension_ of class $`C^l` of a nondegenerate metric {lean}`g` on {lean}`M`: a smooth
embedding $`\iota : M \to M'` into a manifold with the same model, carrying a nondegenerate metric
{lean}`g'` of class $`C^l` that pulls back to {lean}`g` along {lean}`ι`, such that {lean}`ι` is not
surjective. No signature is prescribed. -/
structure IsExtension (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (g' : ContMDiffNondegenerateMetric (I := I) (M := M') l) (ι : M → M') : Prop where
  /-- An extension is a smooth embedding. -/
  isSmoothEmbedding : IsSmoothEmbedding I I ∞ ι
  /-- The extended metric pulls back to the original metric. -/
  apply_mfderiv (x : M) (v w : TangentSpace I x) :
    g' (ι x) (mfderiv I I ι x v) (mfderiv I I ι x w) = g x v w
  /-- An extension is not surjective. -/
  range_ne_univ : range ι ≠ univ

/-- A nondegenerate metric {lean}`g` on {lean}`M` is $`C^l`-_inextendible_ if it has no extension of
class $`C^l` into a connected Hausdorff manifold in the universe of {lean}`M`, modelled on the same
model with corners. -/
def IsInextendible (l : ℕ∞ω) (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) : Prop :=
  ∀ (M' : Type u) [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] [T2Space M']
    [ConnectedSpace M'] (g' : ContMDiffNondegenerateMetric (I := I) (M := M') l) (ι : M → M'),
    ¬ g.IsExtension g' ι

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}

/-- A metric is $`C^l`-inextendible exactly when it has no extension of class $`C^l` into a
connected Hausdorff manifold in its universe. -/
theorem isInextendible_iff :
    g.IsInextendible l ↔ ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace H N]
      [IsManifold I ∞ N] [T2Space N] [ConnectedSpace N]
      (g' : ContMDiffNondegenerateMetric (I := I) (M := N) l) (ι : M → N),
      ¬ g.IsExtension g' ι :=
  Iff.rfl

/-- An inextendible metric has no extension into a connected Hausdorff manifold of its universe. -/
theorem IsInextendible.not_isExtension (h : g.IsInextendible l) {N : Type u} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [ConnectedSpace N]
    (g' : ContMDiffNondegenerateMetric (I := I) (M := N) l) (ι : M → N) : ¬ g.IsExtension g' ι :=
  h N g' ι

/-- A metric with an extension into a connected Hausdorff manifold of its universe is not
inextendible. -/
theorem IsExtension.not_isInextendible {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [ConnectedSpace N]
    {g' : ContMDiffNondegenerateMetric (I := I) (M := N) l} {ι : M → N}
    (h : g.IsExtension g' ι) : ¬ g.IsInextendible l :=
  fun hg ↦ hg.not_isExtension g' ι h

namespace IsExtension

variable {g' : ContMDiffNondegenerateMetric (I := I) (M := M') l} {ι : M → M'}

/-- An extension of class $`C^l` is an extension of every lower class. -/
theorem ofLE (h : g.IsExtension g' ι) {l' : ℕ∞ω} (hl : l' ≤ l) :
    g.IsExtension (g'.ofLE hl) ι where
  isSmoothEmbedding := h.isSmoothEmbedding
  apply_mfderiv x v w := by rw [ofLE_apply, h.apply_mfderiv]
  range_ne_univ := h.range_ne_univ

/-- An extension $`\iota : M \to M'` whose image lies in an open subset {lean}`V` of {lean}`M'`
restricts to an extension into {lean}`V`, with the restricted metric, as long as {lean}`V` contains
a point outside the image of {lean}`ι`. -/
theorem codRestrict (h : g.IsExtension g' ι) (V : Opens M') (hιV : ∀ x, ι x ∈ V)
    (hV : ∃ y ∈ V, y ∉ range ι) :
    g.IsExtension (g'.restrictOpenTangentSpace V) fun x ↦ (⟨ι x, hιV x⟩ : V) where
  isSmoothEmbedding := h.isSmoothEmbedding.codRestrict V hιV
  apply_mfderiv x v w := by
    rw [restrictOpenTangentSpace_apply, tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply,
      ← mfderiv_subtype_val_comp_apply, ← mfderiv_subtype_val_comp_apply]
    exact h.apply_mfderiv x v w
  range_ne_univ hrange := by
    obtain ⟨y, hyV, hy⟩ := hV
    obtain ⟨x, hx⟩ := hrange.symm ▸ mem_univ (⟨y, hyV⟩ : V)
    exact hy ⟨x, congrArg Subtype.val hx⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- An extension with finite-dimensional model preserves the signature of the metric. -/
theorem signature_apply (h : g.IsExtension g' ι) (x : M) : g'.signature (ι x) = g.signature x := by
  -- The differential of `ι` at `x` is a linear isometry from `g x` onto `g' (ι x)`.
  let e := LinearMap.linearEquivOfInjective
    (mfderiv I I ι x : TangentSpace I x →ₗ[ℝ] TangentSpace I (ι x))
    (h.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x) rfl
  have he (v : TangentSpace I x) : e v = mfderiv I I ι x v :=
    LinearMap.linearEquivOfInjective_apply _ _ v
  have hQ : (g x).toBilinForm.toQuadraticMap =
      (g' (ι x)).toBilinForm.toQuadraticMap.comp (e : _ →ₗ[ℝ] _) := by
    ext v
    simp only [QuadraticMap.comp_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply, LinearEquiv.coe_toLinearMap, he]
    exact (h.apply_mfderiv x v v).symm
  have hequiv : QuadraticMap.Equivalent (g' (ι x)).toBilinForm.toQuadraticMap
      (g x).toBilinForm.toQuadraticMap :=
    hQ ▸ ⟨QuadraticMap.isometryEquivOfCompLinearEquiv _ e⟩
  ext
  · rw [signature_fst, signature_fst, hequiv.sigPos_eq]
  · rw [signature_snd, signature_snd, hequiv.sigNeg_eq]

/-- On a preconnected extension with finite-dimensional model, the extended metric has, at every
point, the signature of the original metric. -/
theorem signature_eq [PreconnectedSpace M'] (h : g.IsExtension g' ι) (y : M') (x : M) :
    g'.signature y = g.signature x := by
  rw [g'.signature_eq y (ι x), h.signature_apply x]

variable [BoundarylessManifold I M]

/-- An extension of a manifold without boundary with finite-dimensional model is a local
diffeomorphism. -/
theorem isLocalDiffeomorph (h : g.IsExtension g' ι) : IsLocalDiffeomorph I I ∞ ι :=
  h.isSmoothEmbedding.isImmersion.isLocalDiffeomorph rfl (by simp)

/-- An extension of a manifold without boundary with finite-dimensional model has open image. -/
theorem isOpen_range (h : g.IsExtension g' ι) : IsOpen (range ι) :=
  h.isLocalDiffeomorph.isOpen_range

/-- *Extensions compose with isometric embeddings.* If {lean}`ι` is an extension of $`(M, g)` into
$`(M', g')`, with {lean}`M` without boundary and modelled on a finite-dimensional space, and
$`j : M' \to M''` is a smooth embedding pulling {lean}`g''` back to {lean}`g'`, then
$`j \circ \iota` is an extension of $`(M, g)` into $`(M'', g'')`. -/
theorem comp {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I ∞ M'']
    {m : ℕ∞ω} {g'' : ContMDiffNondegenerateMetric (I := I) (M := M'') m} {j : M' → M''}
    (h : g.IsExtension g' ι) (hj : IsSmoothEmbedding I I ∞ j)
    (hjg : ∀ (y : M') (v w : TangentSpace I y),
      g'' (j y) (mfderiv I I j y v) (mfderiv I I j y w) = g' y v w) :
    g.IsExtension g'' (j ∘ ι) where
  isSmoothEmbedding := isSmoothEmbedding_comp_isLocalDiffeomorph h.isLocalDiffeomorph
    h.isSmoothEmbedding.isEmbedding hj
  apply_mfderiv x v w := by
    have hjd := hj.contMDiff.mdifferentiableAt (x := ι x) (by simp)
    have hιd := h.isSmoothEmbedding.contMDiff.mdifferentiableAt (x := x) (by simp)
    rw [mfderiv_comp_apply x hjd hιd, mfderiv_comp_apply x hjd hιd, Function.comp_apply, hjg,
      h.apply_mfderiv]
  range_ne_univ := by
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).mp h.range_ne_univ
    refine (ne_univ_iff_exists_notMem _).mpr ⟨j y, ?_⟩
    rintro ⟨x, hx⟩
    exact hy ⟨x, hj.isEmbedding.injective hx⟩

end FiniteDimensional

end IsExtension

/-- If a metric is $`C^l`-inextendible, it is $`C^{l'}`-inextendible for every $`l \le l'`. -/
theorem IsInextendible.mono (h : g.IsInextendible l) {l' : ℕ∞ω} (hl : l ≤ l') :
    g.IsInextendible l' :=
  fun _ _ _ _ _ _ g' ι hι ↦ h.not_isExtension (g'.ofLE hl) ι (hι.ofLE hl)

/-- A proper open subset {lean}`U` of a manifold, with the restricted metric, extends to the whole
manifold along the inclusion. -/
theorem isExtension_subtypeVal (g' : ContMDiffNondegenerateMetric (I := I) (M := M') l)
    {U : Opens M'} (hU : (U : Set M') ≠ univ) :
    (g'.restrictOpenTangentSpace U).IsExtension g' (Subtype.val : U → M') where
  isSmoothEmbedding := .of_opens U
  apply_mfderiv x v w := by
    simp only [restrictOpenTangentSpace_apply, mfderiv_subtype_val_apply,
      tangentSpaceOpenEquiv_apply]
  range_ne_univ := by rwa [Subtype.range_coe]

/-- A proper open subset of a connected Hausdorff manifold, with the restricted metric, is not
inextendible: the ambient manifold extends it. -/
theorem not_isInextendible_restrictOpenTangentSpace {N : Type u} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [ConnectedSpace N]
    (g' : ContMDiffNondegenerateMetric (I := I) (M := N) l) {U : Opens N}
    (hU : (U : Set N) ≠ univ) : ¬ (g'.restrictOpenTangentSpace U).IsInextendible l :=
  (isExtension_subtypeVal g' hU).not_isInextendible

/-- *Inextendibility is tested on second-countable extensions.* A connected, second-countable
manifold without boundary with finite-dimensional model is $`C^l`-inextendible exactly when it has
no extension of class $`C^l` into a connected, second-countable Hausdorff manifold of its universe.
-/
theorem isInextendible_iff_forall_secondCountable [FiniteDimensional ℝ E] [I.Boundaryless]
    [SecondCountableTopology M] [ConnectedSpace M] (l : ℕ∞ω)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) :
    g.IsInextendible l ↔
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
        [ConnectedSpace N] [SecondCountableTopology N]
        (g' : ContMDiffNondegenerateMetric (I := I) (M := N) l) (ι : M → N),
        ¬ g.IsExtension g' ι := by
  refine ⟨fun h N _ _ _ _ _ _ g' ι ↦ h.not_isExtension g' ι, fun h N _ _ _ _ _ g' ι hι ↦ ?_⟩
  -- The image of `ι` is open, nonempty and not everything, so not closed in the connected `N`.
  have hopen := hι.isOpen_range
  have hnclosed : ¬ IsClosed (range ι) := fun hclosed ↦
    (isClopen_iff.mp ⟨hclosed, hopen⟩).elim (range_nonempty ι).ne_empty hι.range_ne_univ
  obtain ⟨p, hpcl, hpι⟩ := not_subset.mp (mt closure_subset_iff_isClosed.mp hnclosed)
  -- A connected open neighbourhood `U` of the frontier point `p` inside a chart domain.
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace H N
  obtain ⟨U, ⟨hUo, hpU, hUc⟩, hUsub⟩ := (LocallyConnectedSpace.open_connected_basis p).mem_iff.mp
    ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))
  -- The enlarged open set `V = ι(M) ∪ U`, into which `ι` restricts to an extension.
  let V : Opens N := ⟨range ι ∪ U, hopen.union hUo⟩
  have hιV (x : M) : ι x ∈ V := Or.inl (mem_range_self x)
  have hext := hι.codRestrict V hιV ⟨p, Or.inr hpU, hpι⟩
  -- `V` is connected: `ι(M)` and `U` are connected and meet, since `p ∈ closure ι(M)`.
  have : ConnectedSpace V := isConnected_iff_connectedSpace.mp <|
    (isConnected_range hι.isSmoothEmbedding.contMDiff.continuous).union
      (inter_comm U _ ▸ mem_closure_iff.mp hpcl U hUo hpU) hUc
  -- `V` is second countable: `ι(M)` is homeomorphic to `M`, and `U` lies in a chart domain.
  have : SecondCountableTopology H :=
    I.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (range ι) :=
    hι.isSmoothEmbedding.isEmbedding.toHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology U :=
    ((chartAt H p).isOpenEmbedding_restrict.isEmbedding.comp
      (IsEmbedding.inclusion hUsub)).secondCountableTopology
  have : SecondCountableTopology V := TauCeti.secondCountableTopology_union hopen hUo
  exact h V _ _ hext

end TauCeti.Manifold.ContMDiffNondegenerateMetric
