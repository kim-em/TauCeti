/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Equiv
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Bundle
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic normal bundle as a subbundle of the ambient tangent bundle

Let $`\sigma` be a nondegenerate two-form on a finite-dimensional manifold $`N`, and let
$`f : M \to N` be a smooth embedding with symplectic tangent images, so that $`f` parametrizes a
symplectic submanifold. At $`x : M` the *symplectic normal space*
({name}`TauCeti.SmoothEmbedding.symplecticNormalSpace`) is the symplectic complement

$`(T_x M)^{\sigma} = \{w \in T_{f(x)} N \mid \sigma(df_x u, w) = 0 \text{ for all } u \in T_x M\}`

of the tangent space. It is a symplectic subspace, complementary to $`df_x(T_x M)`, of dimension
$`\dim N - \dim M`. This file makes these spaces a smooth vector bundle $`TM^{\sigma}` over $`M`, a
subbundle of the pulled-back tangent bundle $`f^{*}TN`, carrying the restriction of $`\sigma` as its
fibre form.

The projection of $`T_{f x} N` onto $`(T_x M)^{\sigma}` along the tangent space
({forward}`TauCeti.SmoothEmbedding.symplecticNormalProjection`) sends $`v` to the symplectic
representative of its normal class. With the tangential part
({name}`TauCeti.SmoothEmbedding.symplecticTangentialPart`) it splits $`T_{f x} N` as
$`T_x M \times (T_x M)^{\sigma}`
({forward}`TauCeti.SmoothEmbedding.isInvertible_symplecticTangentialPart_prod_symplecticNormalProjection`).
For a $`C^n` embedding with $`m + 1 \le n` and $`m + 1 \le \infty` (so $`m` is finite or $`\infty`,
not analytic) it is a $`C^m` self-map of $`f^{*}TN`, since the symplectic representatives are
({name}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalRepresentative_normalClass`). The
symplectic normal spaces are its ranges, of constant rank, so they have $`C^m` local frames by
{name}`TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range`, and with the
subspace topology of $`f^{*}TN` they form a $`C^m` vector bundle
({forward}`TauCeti.SmoothEmbedding.symplecticNormalFiberBundle`,
{forward}`TauCeti.SmoothEmbedding.symplecticNormalVectorBundle`,
{forward}`TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`). As for the orthogonal
normal bundle of a Riemannian immersion
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle")}`TauCeti.orthogonalNormalFiberBundle`),
the fibre bundle structure is a definition installed with {tactic}`letI`, since it depends on the
regularity hypotheses.

The inclusions of $`TM^{\sigma}` into $`f^{*}TN` and into $`TN` are $`C^m`, a map with symplectic
normal values is $`C^k` into $`TM^{\sigma}` exactly when it is $`C^k` into $`f^{*}TN`, for
$`k \le m` ({forward}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpace_mk_iff`), and the
projection $`f^{*}TN \to TM^{\sigma}` is $`C^m`
({forward}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalProjection`). The projections kill
exactly the tangent spaces, so the map $`w \mapsto [w]` is a $`C^m` diffeomorphism from
$`TM^{\sigma}` onto the intrinsic normal bundle $`f^{*}TN / df(TM)` of the embedding, linear on
fibres, whose inverse takes symplectic representatives
({forward}`TauCeti.SmoothEmbedding.symplecticNormalBundleDiffeomorph`).

The fibre form of $`TM^{\sigma}` is $`\sigma` restricted to the symplectic normal spaces
({forward}`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`). It is a $`C^m` section of the bundle
of bilinear forms on $`TM^{\sigma}`
({forward}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpaceFlat`), nondegenerate on every
fibre ({forward}`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_injective`), and the symplectic
projection carries it to the normal symplectic form
{name}`TauCeti.SmoothEmbedding.symplecticNormalFlat` of the intrinsic normal bundle
({forward}`TauCeti.SmoothEmbedding.symplecticNormalFlat_normalClass_normalClass`). So the comparison
diffeomorphism is a fibrewise linear symplectic isomorphism from $`(TM^{\sigma}, \sigma)` onto the
intrinsic normal bundle with its normal symplectic form. No compactness of $`M`, closedness of
$`\sigma` or choice of normal frame is used.

## Main definitions

* {forward}`TauCeti.SmoothEmbedding.symplecticNormalProjection`: the projection onto the symplectic
  normal space along the tangent space.
* {forward}`TauCeti.SmoothEmbedding.symplecticNormalFiberBundle`: the symplectic normal bundle
  $`TM^{\sigma}`, a subbundle of $`f^{*}TN`.
* {forward}`TauCeti.SmoothEmbedding.symplecticNormalBundleDiffeomorph`: its identification with the
  intrinsic normal bundle.
* {forward}`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`: its fibre form.

## Main results

* {forward}`TauCeti.SmoothEmbedding.isInvertible_symplecticTangentialPart_prod_symplecticNormalProjection`:
  the tangential part and the symplectic projection split the ambient tangent space.
* {forward}`TauCeti.SmoothEmbedding.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace`: the
  symplectic normal spaces have $`C^m` local frames in $`f^{*}TN`.
* {forward}`TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`: they form a $`C^m`
  vector bundle of rank $`\dim N - \dim M`.
* {forward}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpace_mk_iff`: maps into
  $`TM^{\sigma}` are $`C^k` exactly when they are $`C^k` into $`f^{*}TN`.
* {forward}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalProjection`: the symplectic projection
  is a $`C^m` map $`f^{*}TN \to TM^{\sigma}`.
* {forward}`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpaceFlat`,
  {forward}`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_injective`: the fibre form is a smooth
  nondegenerate section.
* {forward}`TauCeti.SmoothEmbedding.exists_contMDiffOn_symplecticNormalSpaceFlat_symm_apply_eq`:
  near every point, $`TM^{\sigma}` has a $`C^m` local frame in which its fibre form has constant
  coefficients.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic normal bundle).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 7.
-/

public noncomputable section

open Bundle Manifold Module Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate}

/-! ### The symplectic normal spaces -/

section Pointwise

/-- The symplectic normal space has the codimension of the embedding:
$`\dim (T_x M)^{\sigma} + \dim M = \dim N`. -/
theorem finrank_symplecticNormalSpace_add_finrank (f : SmoothEmbedding I J n M N)
    (hσ : σ.IsNondegenerate) (x : M) (hn : n ≠ 0) :
    finrank ℝ (f.symplecticNormalSpace hσ x hn) + finrank ℝ E = finrank ℝ V := by
  rw [symplecticNormalSpace_def, IsImmersion.tangentRange_def, add_comm]
  exact hσ.finrank_add_finrank_orthogonal_range_mfderiv (f.isImmersion.mfderiv_injective hn x)

/-- The *symplectic projection* at {lean}`x`: the projection of $`T_{f x} N` onto the symplectic
normal space along the tangent space of the symplectic submanifold
({name}`Submodule.projectionOntoL`). It sends $`v` to the symplectic representative of the normal
class of $`v`. -/
def symplecticNormalProjection (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    TangentSpace J (f x) →L[ℝ] f.symplecticNormalSpace hσ x hn :=
  (f.symplecticNormalSpace hσ x hn).projectionOntoL (f.isImmersion.tangentRange x hn)
    (f.isTopCompl_tangentRange_symplecticNormalSpace h x hn).symm

/-- The symplectic projection of {lean}`v` is the symplectic representative of its normal class. -/
@[simp]
theorem coe_symplecticNormalProjection_apply (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    (f.symplecticNormalProjection h x hn v : TangentSpace J (f x)) =
      f.symplecticNormalRepresentative h x hn (f.isImmersion.normalClass x hn v) := by
  refine ((f.symplecticNormalRepresentative_eq_iff h x hn _ _).2
    ⟨(f.symplecticNormalProjection h x hn v).property, ?_⟩).symm
  rw [IsImmersion.normalClass_eq_iff, ← neg_sub]
  exact neg_mem (Submodule.sub_projection_mem _ v)

/-- The symplectic projection kills exactly the tangent space. -/
theorem symplecticNormalProjection_eq_zero_iff (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    f.symplecticNormalProjection h x hn v = 0 ↔ v ∈ f.isImmersion.tangentRange x hn :=
  Submodule.projectionOntoL_apply_eq_zero_iff _

/-- The symplectic projection kills the tangent vectors of the embedded submanifold. -/
@[simp]
theorem symplecticNormalProjection_mfderiv (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (u : TangentSpace I x) :
    f.symplecticNormalProjection h x hn (mfderiv I J f x u) = 0 :=
  (f.symplecticNormalProjection_eq_zero_iff h x hn _).2 ⟨u, rfl⟩

/-- The symplectic projection fixes the symplectic normal space. -/
@[simp]
theorem symplecticNormalProjection_coe (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (w : f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalProjection h x hn w = w :=
  Submodule.projectionOntoL_apply_left _ w

/-- The symplectic projection is surjective. -/
theorem symplecticNormalProjection_surjective (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    Surjective (f.symplecticNormalProjection h x hn) :=
  Submodule.projectionOntoL_surjective _

/-- An ambient tangent vector is the image of its tangential part plus its symplectic projection:
$`v = df_x u + w` with $`u \in T_x M` and $`w \in (T_x M)^{\sigma}`. -/
theorem mfderiv_symplecticTangentialPart_add_symplecticNormalProjection [FiniteDimensional ℝ E]
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    mfderiv I J f x (symplecticTangentialPart σ f x v) +
      (f.symplecticNormalProjection h x hn v : TangentSpace J (f x)) = v := by
  rw [mfderiv_symplecticTangentialPart f h x hn, coe_symplecticNormalProjection_apply,
    sub_add_cancel]

/-- The tangential part and the symplectic projection split the ambient tangent space along a
symplectic submanifold: together they form an invertible map
$`T_{f x} N \to T_x M \times (T_x M)^{\sigma}`. -/
theorem isInvertible_symplecticTangentialPart_prod_symplecticNormalProjection
    [FiniteDimensional ℝ E] (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    ((symplecticTangentialPart σ f x).prod (f.symplecticNormalProjection h x hn)).IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq ?_).2 <|
    (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  · rw [Module.finrank_prod, add_comm]
    exact (f.finrank_symplecticNormalSpace_add_finrank hσ x hn).symm
  -- A vector with zero symplectic projection is tangent, `df_x u`, and its tangential part is `u`.
  obtain ⟨u, rfl⟩ := (f.symplecticNormalProjection_eq_zero_iff h x hn v).1 (congrArg Prod.snd hv)
  have hu := congrArg Prod.fst hv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_coe,
    symplecticTangentialPart_mfderiv f h x hn] at hu
  simp [hu]

end Pointwise

/-! ### The symplectic normal bundle -/

section Bundle

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {m : ℕ∞ω}

/-- *The symplectic projection is smooth.* For a $`C^n` symplectic submanifold embedding with
$`m + 1 \le n` and $`m + 1 \le \infty`, the symplectic projection is a $`C^m` self-map of the
pulled-back tangent bundle $`f^{*}TN`. Both the base point and the ambient vector may vary. -/
theorem contMDiff_coe_symplecticNormalProjection (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) :
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, (f.symplecticNormalProjection h p.proj hn p.snd : TangentSpace J (f p.proj))⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) := by
  have hrep := f.contMDiff_symplecticNormalRepresentative_normalClass h hn hm hm'
  intro p
  refine (Pullback.contMDiffAt_iff f ((f.contMDiff.of_le (le_self_add.trans hm)) p.proj)).2
    ⟨contMDiffAt_proj _, (hrep p).congr_of_eventuallyEq <| .of_forall fun q ↦
      congrArg (TotalSpace.mk (f q.proj))
        (f.coe_symplecticNormalProjection_apply h q.proj hn q.snd)⟩

/-- *Local frames of the symplectic normal bundle.* For a $`C^n` symplectic submanifold embedding
with $`m + 1 \le n`, $`m + 1 \le \infty` and $`\dim N = \dim M + r`, the symplectic normal spaces
have $`C^m` local frames of size {lean}`r` in the pulled-back tangent bundle $`f^{*}TN`. -/
theorem hasLocalContMDiffSubbundleFrames_symplecticNormalSpace {r : ℕ}
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0)
    (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) (hr : finrank ℝ V = finrank ℝ E + r) :
    HasLocalContMDiffSubbundleFrames I m V (Fin r) (E := (f : M → N) *ᵖ (TangentSpace J))
      (fun x ↦ f.symplecticNormalSpace hσ x hn) := by
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  -- Elaborate in the fibres `TangentSpace J (f x)`, not in the pullback fibres.
  have hrange (x : M) : LinearMap.range ((f.symplecticNormalSpace hσ x hn).subtype ∘ₗ
      (f.symplecticNormalProjection h x hn).toLinearMap :
        TangentSpace J (f x) →ₗ[ℝ] TangentSpace J (f x)) = f.symplecticNormalSpace hσ x hn :=
    Submodule.range_projection _
  have hfin (x : M) : finrank ℝ (f.symplecticNormalSpace hσ x hn) = r := by
    have := f.finrank_symplecticNormalSpace_add_finrank hσ x hn
    omega
  exact hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range
    (E₁ := (f : M → N) *ᵖ (TangentSpace J)) (E₂ := (f : M → N) *ᵖ (TangentSpace J)) _
    (f.contMDiff_coe_symplecticNormalProjection h hn hm hm') hrange hfin

/-- The total space of the symplectic normal spaces of {lean}`f` carries the subspace topology
({name}`TauCeti.subbundleTopology`) of the pulled-back tangent bundle $`f^{*}TN`. The model-fibre
parameter {lean}`P` of {name}`Bundle.TotalSpace` plays no role. -/
instance instTopologicalSpaceTotalSpaceSymplecticNormalSpace (P : Type*)
    (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate) (hn : n ≠ 0) :
    TopologicalSpace (TotalSpace P fun x ↦ f.symplecticNormalSpace hσ x hn) :=
  subbundleTopology V (E := (f : M → N) *ᵖ (TangentSpace J))
    (fun x ↦ f.symplecticNormalSpace hσ x hn)

/-- *The symplectic normal bundle $`TM^{\sigma}`.* For a $`C^n` symplectic submanifold embedding
with $`m + 1 \le n`, $`m + 1 \le \infty` and $`\dim N = \dim M + r`, the symplectic normal spaces
form a fibre bundle over {lean}`M` with model fibre {lean}`Fin r → ℝ`, carrying the subspace
topology from $`f^{*}TN`. Install this definition locally with {tactic}`letI`. Its trivializations
are those of the $`C^m` local frames of the symplectic normal spaces, so the structure depends on
{lean}`m`. -/
@[instance_reducible]
def symplecticNormalFiberBundle {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    FiberBundle (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn :=
  (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr).fiberBundle

/-- The fibre bundle structure of $`TM^{\sigma}` is the one given by its $`C^m` local frames
({name}`TauCeti.HasLocalContMDiffSubbundleFrames.fiberBundle`); its trivializations are described by
{name}`TauCeti.HasLocalContMDiffSubbundleFrames.mem_trivializationAtlas_fiberBundle_iff`. -/
theorem symplecticNormalFiberBundle_def {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    f.symplecticNormalFiberBundle h hn hm hm' hr =
      (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr).fiberBundle :=
  (rfl)

/-- *The symplectic normal bundle is a topological vector bundle*, with the fibre bundle structure
{name}`TauCeti.SmoothEmbedding.symplecticNormalFiberBundle` installed by {tactic}`letI`. -/
theorem symplecticNormalVectorBundle {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    VectorBundle ℝ (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn :=
  (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr).vectorBundle

/-- *The symplectic normal bundle is a $`C^m` vector bundle*, a $`C^m` subbundle of $`f^{*}TN` of
rank $`r = \dim N - \dim M`, with the structures
{name}`TauCeti.SmoothEmbedding.symplecticNormalFiberBundle` and
{name}`TauCeti.SmoothEmbedding.symplecticNormalVectorBundle` installed by {tactic}`letI`. -/
theorem symplecticNormalContMDiffVectorBundle {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiffVectorBundle m (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) I := by
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  exact (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr
    ).contMDiffVectorBundle

/-- The canonical inclusion $`TM^{\sigma} \to f^{*}TN` of the symplectic normal bundle is $`C^m`. -/
theorem contMDiff_symplecticNormalSpace_inclusion {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, V)) m
      (fun v : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
        (⟨v.proj, (v.snd : TangentSpace J (f v.proj))⟩ :
          TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) := by
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  exact (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr
    ).contMDiff_totalSpace_inclusion

/-- The map $`TM^{\sigma} \to TN` sending a symplectic normal vector at {lean}`x` to the same vector
at $`f(x)` is $`C^m`. -/
theorem contMDiff_symplecticNormalSpace_inclusion_tangentBundle {r : ℕ}
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0)
    (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (J.prod 𝓘(ℝ, V)) m
      (fun v : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
        (⟨f v.proj, (v.snd : TangentSpace J (f v.proj))⟩ : TangentBundle J N)) := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  exact (Pullback.contMDiff_lift f (f.contMDiff.of_le (le_self_add.trans hm))
    (E := fun y : N ↦ TangentSpace J y)).comp
    (f.contMDiff_symplecticNormalSpace_inclusion h hn hm hm' hr)

section UniversalProperty

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] {k : ℕ∞ω}

/-- *Universal property of $`TM^{\sigma}` in $`f^{*}TN`.* For $`k \le m`, a map with symplectic
normal values is $`C^k` at {lean}`z₀` into $`TM^{\sigma}` exactly when it is $`C^k` at {lean}`z₀`
into $`f^{*}TN`. -/
theorem contMDiffAt_symplecticNormalSpace_mk_iff {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hk : k ≤ m) {b : X → M}
    {w : ∀ z, TangentSpace J (f (b z))} {z₀ : X}
    (hmem : ∀ z, w z ∈ f.symplecticNormalSpace hσ (b z) hn) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiffAt IX (I.prod 𝓘(ℝ, Fin r → ℝ)) k
        (fun z ↦ (⟨b z, ⟨w z, hmem z⟩⟩ :
          TotalSpace (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn)) z₀ ↔
      ContMDiffAt IX (I.prod 𝓘(ℝ, V)) k
        (fun z ↦ (⟨b z, w z⟩ : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) z₀ := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  have : IsManifold J (m + 1) N := .of_le hm'
  have := TangentBundle.contMDiffVectorBundle (I := J) (M := N) (n := m)
  have := Pullback.contMDiffVectorBundle (F := V) (E := TangentSpace J)
    (f.contMDiff.of_le (le_self_add.trans hm))
  exact ⟨fun hw ↦ ((f.contMDiff_symplecticNormalSpace_inclusion h hn hm hm' hr).of_le hk _
      ).comp z₀ hw,
    fun hw ↦ (f.hasLocalContMDiffSubbundleFrames_symplecticNormalSpace h hn hm hm' hr
      ).contMDiffWithinAt_totalSpace_mk hk hw hmem⟩

/-- *Universal property of $`TM^{\sigma}` in $`f^{*}TN`.* For $`k \le m`, a map with symplectic
normal values is $`C^k` into $`TM^{\sigma}` exactly when it is $`C^k` into $`f^{*}TN`. -/
theorem contMDiff_symplecticNormalSpace_mk_iff {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hk : k ≤ m) {b : X → M}
    {w : ∀ z, TangentSpace J (f (b z))}
    (hmem : ∀ z, w z ∈ f.symplecticNormalSpace hσ (b z) hn) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff IX (I.prod 𝓘(ℝ, Fin r → ℝ)) k
        (fun z ↦ (⟨b z, ⟨w z, hmem z⟩⟩ :
          TotalSpace (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn)) ↔
      ContMDiff IX (I.prod 𝓘(ℝ, V)) k
        (fun z ↦ (⟨b z, w z⟩ : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)))) :=
  forall_congr' fun _ ↦ f.contMDiffAt_symplecticNormalSpace_mk_iff h hn hm hm' hr hk hmem

end UniversalProperty

/-- *The symplectic projection into $`TM^{\sigma}` is smooth.* The projection of the pulled-back
tangent bundle $`f^{*}TN` onto the symplectic normal bundle along the tangent spaces is $`C^m`. -/
theorem contMDiff_symplecticNormalProjection {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, Fin r → ℝ)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, f.symplecticNormalProjection h p.proj hn p.snd⟩ :
          TotalSpace (Fin r → ℝ) fun x ↦ f.symplecticNormalSpace hσ x hn)) := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  exact (f.contMDiff_symplecticNormalSpace_mk_iff (IX := I.prod 𝓘(ℝ, V)) h hn hm hm' hr le_rfl
    (b := fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦ p.proj)
    (w := fun p ↦ (f.symplecticNormalProjection h p.proj hn p.snd : TangentSpace J (f p.proj)))
    fun p ↦ (f.symplecticNormalProjection h p.proj hn p.snd).property).2
    (f.contMDiff_coe_symplecticNormalProjection h hn hm hm')

/-! ### Comparison with the intrinsic normal bundle -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- *The symplectic normal bundle is the intrinsic normal bundle.* For a $`C^n` symplectic
submanifold embedding with $`m + 1 \le n` and $`m + 1 \le \infty`, the map $`w \mapsto [w]` from the
symplectic normal bundle $`TM^{\sigma}` to the intrinsic normal bundle $`f^{*}TN / df(TM)` is a
$`C^m` diffeomorphism of total spaces, over the identity of {lean}`M` and linear on fibres. Its
inverse takes symplectic representatives. The model fibres are {lean}`Fin r → ℝ` for $`TM^{\sigma}`
and any {lean}`P` of dimension $`r = \dim N - \dim M` for the intrinsic bundle. -/
def symplecticNormalBundleDiffeomorph {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hP : finrank ℝ P = r) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
    TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ≃ₘ^m⟮I.prod 𝓘(ℝ, Fin r → ℝ),
      I.prod 𝓘(ℝ, P)⟯ TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) :=
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  haveI : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  haveI : IsManifold I (m + 1) M := .of_le hm'
  haveI : IsManifold J (m + 1) N := .of_le hm'
  letI := f.symplecticNormalFiberBundle h hn hm hm' hr
  letI := f.symplecticNormalVectorBundle h hn hm hm' hr
  letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
  (f.normalBundleDiffeomorphOfKer (P := P) hn hm (by omega)
    (fun x ↦ f.symplecticNormalProjection h x hn)
    (f.symplecticNormalProjection_eq_zero_iff h · hn)
    (fun x ↦ (f.normalSpaceSymplecticComplementEquiv h x hn).toLinearEquiv.finrank_eq)
    (f.contMDiff_symplecticNormalProjection h hn hm hm' hr)).symm

/-- The comparison diffeomorphism takes a symplectic normal vector to its normal class, over the
same base point. -/
@[simp]
theorem symplecticNormalBundleDiffeomorph_apply {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hP : finrank ℝ P = r)
    (p : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn)) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
    f.symplecticNormalBundleDiffeomorph h hn hm hm' hr hP p =
      ⟨p.proj, f.isImmersion.normalClass p.proj hn p.snd⟩ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  rw [symplecticNormalBundleDiffeomorph, normalBundleDiffeomorphOfKer_symm_apply]
  refine congrArg (TotalSpace.mk p.proj) ?_
  conv_lhs => rw [← f.symplecticNormalProjection_coe h p.proj hn p.snd]
  exact IsImmersion.normalSpaceEquivOfKer_symm_apply ..

/-- The inverse comparison diffeomorphism takes a normal class to its symplectic representative,
over the same base point. -/
@[simp]
theorem symplecticNormalBundleDiffeomorph_symm_apply {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) (hP : finrank ℝ P = r)
    (p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.normalSpaceFiberBundle (P := P) hn (by omega)
    (f.symplecticNormalBundleDiffeomorph h hn hm hm' hr hP).symm p =
      ⟨p.proj, ⟨f.symplecticNormalRepresentative h p.proj hn p.snd,
        f.symplecticNormalRepresentative_mem_symplecticNormalSpace h p.proj hn p.snd⟩⟩ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  obtain ⟨x, w⟩ := p
  obtain ⟨v, rfl⟩ := f.isImmersion.normalClass_surjective x hn w
  rw [symplecticNormalBundleDiffeomorph]
  -- The double inverse of a diffeomorphism is the diffeomorphism itself, by structure eta.
  refine (normalBundleDiffeomorphOfKer_apply ..).trans (congrArg (TotalSpace.mk x) (Subtype.ext ?_))
  rw [IsImmersion.normalSpaceEquivOfKer_normalClass, coe_symplecticNormalProjection_apply]

end Bundle

/-! ### The fibre form -/

section Flat

/-- The fibre form of the symplectic normal bundle at {lean}`x`: the restriction of $`\sigma_{f x}`
to the symplectic normal space, as a continuous bilinear form. -/
def symplecticNormalSpaceFlat (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate) (x : M)
    (hn : n ≠ 0) :
    f.symplecticNormalSpace hσ x hn →L[ℝ] f.symplecticNormalSpace hσ x hn →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (f.symplecticNormalSpace hσ x hn).subtypeL).comp
    ((σ.flat (f x)).comp (f.symplecticNormalSpace hσ x hn).subtypeL)

omit [FiniteDimensional ℝ V] in
/-- The fibre form of the symplectic normal bundle evaluates as {lean}`σ`. -/
@[simp]
theorem symplecticNormalSpaceFlat_apply (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
    (x : M) (hn : n ≠ 0) (v w : f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalSpaceFlat hσ x hn v w = SmoothBundleForm.eval₂ σ (f x) v w := by
  simp [symplecticNormalSpaceFlat]

omit [FiniteDimensional ℝ V] in
/-- The fibre form of the symplectic normal bundle is skew-symmetric. -/
theorem symplecticNormalSpaceFlat_swap (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
    (x : M) (hn : n ≠ 0) (v w : f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalSpaceFlat hσ x hn v w = -f.symplecticNormalSpaceFlat hσ x hn w v := by
  rw [symplecticNormalSpaceFlat_apply, symplecticNormalSpaceFlat_apply,
    SmoothBundleForm.eval₂_swap]

/-- *The fibre form is nondegenerate.* On the symplectic normal space of a symplectic submanifold
embedding, the flat map of {lean}`σ` is injective: a vector pairing to zero under {lean}`σ` with
every symplectic normal vector is zero. -/
theorem symplecticNormalSpaceFlat_injective (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    Injective (f.symplecticNormalSpaceFlat hσ x hn) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    (f.isSymplectic_symplecticNormalSpace h x hn).nondegenerate_restrict.1 v fun w ↦ ?_
  simpa using congrArg (· w) hv

/-- The normal symplectic form pairs two normal classes as the fibre form of the symplectic normal
bundle pairs the symplectic projections of their representatives. So the comparison
diffeomorphism {name}`TauCeti.SmoothEmbedding.symplecticNormalBundleDiffeomorph` is symplectic on
fibres. -/
theorem symplecticNormalFlat_normalClass_normalClass (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v w : TangentSpace J (f x)) :
    f.symplecticNormalFlat h x hn (f.isImmersion.normalClass x hn v)
        (f.isImmersion.normalClass x hn w) =
      f.symplecticNormalSpaceFlat hσ x hn (f.symplecticNormalProjection h x hn v)
        (f.symplecticNormalProjection h x hn w) := by
  rw [symplecticNormalFlat_apply, symplecticNormalForm_apply, symplecticNormalSpaceFlat_apply,
    coe_symplecticNormalProjection_apply, coe_symplecticNormalProjection_apply]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {m : ℕ∞ω}

/-- *The fibre form of the symplectic normal bundle is smooth.* For a $`C^n` symplectic submanifold
embedding with $`m + 1 \le n` and $`m + 1 \le \infty`, the restrictions of {lean}`σ` to the
symplectic normal spaces are a $`C^m` section of the bundle of bilinear forms on $`TM^{\sigma}`. -/
theorem contMDiff_symplecticNormalSpaceFlat {r : ℕ} (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hr : finrank ℝ V = finrank ℝ E + r) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)) m
      (fun x ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)
        (E := fun x ↦ f.symplecticNormalSpace hσ x hn →L[ℝ] f.symplecticNormalSpace hσ x hn →L[ℝ] ℝ)
        x (f.symplecticNormalSpaceFlat hσ x hn)) := by
  have : ENat.LEInfty m := ⟨le_self_add.trans hm'⟩
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm hm' hr
  exact σ.contMDiff_precomp_comp_flat_comp (fun x ↦ (f.symplecticNormalSpace hσ x hn).subtypeL)
    (f.contMDiff_symplecticNormalSpace_inclusion_tangentBundle h hn hm hm' hr)

/-- *Local symplectic frames of the symplectic normal bundle.* For a $`C^n` embedding of a
symplectic submanifold with $`\dim N = \dim M + r`, $`m + 1 \le n` and $`m + 1 \le \infty`, every
point {lean}`x₀` has an open neighbourhood $`U` in the base set of the preferred trivialization $`e`
of the symplectic normal bundle $`TM^{\sigma}` at {lean}`x₀`, and a $`C^m` family $`P` of invertible
operators on $`\mathbb{R}^r`, equal to the identity at {lean}`x₀` and with $`C^m` inverses, in whose
frame $`u \mapsto e^{-1}(y, P(y, u))` the restriction of {lean}`σ` to the fibres of $`TM^{\sigma}`
has the constant coefficients it has at {lean}`x₀` in $`e`. -/
theorem exists_contMDiffOn_symplecticNormalSpaceFlat_symm_apply_eq {r : ℕ}
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0)
    (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) (hr : finrank ℝ V = finrank ℝ E + r) (x₀ : M) :
    letI := f.symplecticNormalFiberBundle h hn hm hm' hr
    letI := f.symplecticNormalVectorBundle h hn hm hm' hr
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      U ⊆ (trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).baseSet ∧
      ∃ P : M → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ), P x₀ = 1 ∧
        ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) m P U ∧
        ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) m (fun y ↦ (P y).inverse) U ∧
        (∀ y ∈ U, (P y).IsInvertible) ∧
        ∀ y ∈ U, ∀ u v, f.symplecticNormalSpaceFlat hσ y hn
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm y
              (P y u))
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm y
              (P y v)) =
          f.symplecticNormalSpaceFlat hσ x₀ hn
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm x₀ u)
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm x₀
              v) := by
  let := f.symplecticNormalFiberBundle h hn hm hm' hr
  let := f.symplecticNormalVectorBundle h hn hm hm' hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm hm' hr
  exact Bundle.Trivialization.exists_contMDiffOn_bilinear_symm_apply_eq
    (trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀)
    (f.contMDiff_symplecticNormalSpaceFlat h hn hm hm' hr).contMDiffOn (-1)
    (fun x _ u v ↦ by simpa using f.symplecticNormalSpaceFlat_swap hσ x hn u v)
    (mem_baseSet_trivializationAt _ _ x₀) (f.symplecticNormalSpaceFlat_injective h x₀ hn)

end Flat

end TauCeti.SmoothEmbedding
