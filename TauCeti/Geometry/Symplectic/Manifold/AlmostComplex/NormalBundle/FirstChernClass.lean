/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Topology.VectorBundle.Complex.Structure.Prod
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The tangent and normal bundles of a pseudoholomorphic embedding

Let $`f : M \to N` be a pseudoholomorphic embedding of an almost complex manifold $`(M, j)` into an
almost complex manifold $`(N, J)`, for instance an embedded $`J`-holomorphic curve $`C` in an almost
complex four-manifold. Its tangent spaces are $`J`-invariant, so $`J` descends to a complex
structure $`J_N` on the intrinsic normal bundle $`N_f = f^* TN / df(TM)`
({name}`TauCeti.SmoothEmbedding.normalComplexStructure`). This file shows that the restricted
tangent bundle splits as a sum of complex vector bundles,

$`f^* (TN, J) \simeq (TM, j) \oplus (N_f, J_N)`,

and derives the corresponding identity of first Chern classes in $`H^2(M; \mathbb{Z})`.

*The splitting.* For a Riemannian metric on $`TN`, every normal class $`\nu \in N_f` has a unique
representative $`r(\nu)` orthogonal to $`df(TM)`
({name}`TauCeti.SmoothEmbedding.normalRepresentative`), and

$`(v, \nu) \mapsto df_x v + r(\nu)`

is a real linear isomorphism $`T_x M \times (N_f)_x \simeq T_{f x} N`
({name}`TauCeti.SmoothEmbedding.tangentProdNormalEquiv`), the orthogonal splitting of the exact
sequence $`0 \to TM \to f^* TN \to N_f \to 0`. When $`J` is orthogonal for the metric, the
orthogonal complement of the $`J`-invariant subspace $`df(TM)` is $`J`-invariant, so
$`r \circ J_N = J \circ r`, while the Cauchy–Riemann equation gives $`df \circ j = J \circ df`. So
the splitting intertwines $`j \times J_N` with $`J`
({name}`TauCeti.SmoothEmbedding.tangentProdNormalEquiv_apply_commute`) and is a complex linear
isomorphism of fibres ({forward}`TauCeti.SmoothEmbedding.tangentProdNormalComplexEquiv`). It is
continuous on total spaces
({forward}`TauCeti.SmoothEmbedding.continuous_tangentProdNormalComplexEquiv`), because the tangent
map of $`f` and the orthogonal representatives are.

*First Chern classes.* Metrics for which $`J` is orthogonal exist on a Hausdorff σ-compact $`N`
({name}`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffRiemannianMetric_compatible`). By
naturality of the first Chern class under complex linear bundle maps,

$`c_1((TM, j) \oplus (N_f, J_N)) = f^* c_1(TN, J)`

({forward}`TauCeti.SmoothEmbedding.firstChernClass_prod_normal_eq_singularCohomologyMap`), with no
condition on the dimension of $`M`. The Whitney sum formula
({name}`TauCeti.firstChernClass_prod_eq_add`) splits the left side:

$`c_1(TM, j) + c_1(N_f, J_N) = f^* c_1(TN, J)`

({forward}`TauCeti.SmoothEmbedding.firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap`).
This is the identity of characteristic classes behind the adjunction formula for an embedded
pseudoholomorphic curve $`C` of genus $`g` in a symplectic four-manifold with canonical class
$`\kappa`: evaluated on the fundamental class of $`C`, its left side is $`(2 - 2g) + C \cdot C` and
its right side is $`-\kappa \cdot C`. The evaluation of the tangent term is
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.Adjunction")}`TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`;
the identification of the normal term with $`C \cdot C` is not made there.

## Main definitions

* {forward}`TauCeti.SmoothEmbedding.tangentProdNormalComplexEquiv`: the same splitting as a complex
  linear isomorphism of the fibres of $`(TM, j) \oplus (N_f, J_N)` and $`f^* (TN, J)`.

## Main results

* {forward}`TauCeti.SmoothEmbedding.continuous_tangentProdNormalComplexEquiv`: the complex splitting
  is continuous on total spaces.
* {forward}`TauCeti.SmoothEmbedding.firstChernClass_prod_normal_eq_singularCohomologyMap`:
  $`c_1((TM, j) \oplus (N_f, J_N)) = f^* c_1(TN, J)`.
* {forward}`TauCeti.SmoothEmbedding.firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap`:
  $`c_1(TM, j) + c_1(N_f, J_N) = f^* c_1(TN, J)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 2.6 (the adjunction formula).
* J. W. Milnor and J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (naturality and the Whitney sum formula for Chern classes).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

/-! ### The complex splitting -/

section Complex

variable {E V P H G M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]
  {n : ℕ∞ω} {f : SmoothEmbedding I I' n M N} (hn : n ≠ 0)
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' N} {k k' : ℕ∞}
  (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsPseudoholomorphic j J f)

section Metric

variable [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  (hJg : ∀ y (v w : TangentSpace I' y), inner ℝ (J y v) (J y w) = inner ℝ v w)

/-- *The complex splitting of the restricted tangent bundle of a pseudoholomorphic embedding*:
for a metric on $`TN` for which {lean}`J` is orthogonal, the orthogonal splitting
$`(v, \nu) \mapsto df_x v + r(\nu)` as a complex linear isomorphism from the fibre of
$`(TM, j) \oplus (N_f, J_N)` at {lean}`x` to the fibre of $`(TN, J)` at {lean}`f x`. -/
def tangentProdNormalComplexEquiv (x : M) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((j.toContMDiff k).toContinuousComplexStructure.Fiber x ×
      (f.normalComplexStructure hn J hdim fun x ↦
        mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber x) ≃L[ℂ]
      (J.toContMDiff k').toContinuousComplexStructure.Fiber (f x) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  Bundle.ContinuousComplexStructure.prodFiberEquivOfIntertwines _ _ _
    (f.tangentProdNormalEquiv hn) (fun x v ν ↦ by
      simpa only [ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply, normalComplexStructure_apply] using
        tangentProdNormalEquiv_apply_commute (hf.isPseudoholomorphicAt x) (hJg (f x)) (v, ν)) x

/-- The complex splitting is $`(v, \nu) \mapsto df_x v + r(\nu)` on the underlying tangent vectors.
-/
@[simp]
theorem fiberEquiv_tangentProdNormalComplexEquiv (x : M)
    (p : (j.toContMDiff k).toContinuousComplexStructure.Fiber x ×
      (letI := f.normalSpaceFiberBundle hn hdim
       letI := f.normalSpaceVectorBundle hn hdim
       (f.normalComplexStructure hn J hdim fun x ↦
        mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber x)) :
    (J.toContMDiff k').toContinuousComplexStructure.fiberEquiv (f x)
        (tangentProdNormalComplexEquiv hn hdim hf hJg x p) =
      mfderiv I I' f x ((j.toContMDiff k).toContinuousComplexStructure.fiberEquiv x p.1) +
        f.normalRepresentative x hn
          (letI := f.normalSpaceFiberBundle hn hdim
           letI := f.normalSpaceVectorBundle hn hdim
           (f.normalComplexStructure hn J hdim fun x ↦
            mapsTo_tangentRange_of_isPseudoholomorphicAt hn
              (hf.isPseudoholomorphicAt x)).fiberEquiv x p.2) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact (Bundle.ContinuousComplexStructure.fiberEquiv_prodFiberEquivOfIntertwines _ _ _ _ _ x
    p).trans (f.tangentProdNormalEquiv_apply hn x _)

variable [IsContMDiffRiemannianBundle I' 0 V (fun y : N ↦ TangentSpace I' y)]
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ P = 2 * finrank ℂ G₂)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]

/-- The complex splitting is continuous on total spaces, from $`(TM, j) \oplus (N_f, J_N)` to
$`(TN, J)` over {lean}`f`, for a continuous metric on $`TN` and any complex model fibres. -/
theorem continuous_tangentProdNormalComplexEquiv :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    Continuous fun p : TotalSpace (G₁ × G₂) ((j.toContMDiff k).toContinuousComplexStructure.Fiber ×ᵇ
        (f.normalComplexStructure hn J hdim fun x ↦
          mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber) ↦
      TotalSpace.mk' G' (f p.proj)
        (tangentProdNormalComplexEquiv (k' := k') hn hdim hf hJg p.proj p.snd) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hn₁ : (0 : ℕ∞ω) + 1 ≤ n := by
    rw [zero_add]
    exact ENat.one_le_iff_ne_zero_withTop.2 hn
  refine Bundle.ContinuousComplexStructure.continuous_prodFiberEquivOfIntertwines _ _ _ _ _
    G₁ G₂ G' ?_
  -- On the real bundles the splitting is the sum of the tangent map of `f` and the orthogonal
  -- representatives, read off the two factors of `TM ⊕ N_f`.
  have hd := (FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type)
    P (fun x ↦ f.isImmersion.NormalSpace x hn)).continuous
  simp only [tangentProdNormalEquiv_apply]
  refine Continuous.add_totalSpace ℝ ?_ ?_
  · exact (f.contMDiff.continuous_tangentMap (by simpa using hn₁)).comp (continuous_fst.comp hd)
  · exact (f.contMDiff_normalRepresentative (m := 0) hn hn₁ hdim).continuous.comp
      (continuous_snd.comp hd)

end Metric

variable [T2Space N] [SigmaCompactSpace N]
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ P = 2 * finrank ℂ G₂)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]

/-- *The first Chern class of the restricted tangent bundle of a pseudoholomorphic embedding*: for a
pseudoholomorphic embedding $`f : (M, j) \to (N, J)` into a Hausdorff σ-compact manifold,
$`c_1((TM, j) \oplus (N_f, J_N)) = f^* c_1(TN, J)` in $`H^2(M; \mathbb{Z})`, for any complex model
fibres. -/
theorem firstChernClass_prod_normal_eq_singularCohomologyMap :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    firstChernClass (G₁ × G₂) ((j.toContMDiff k).toContinuousComplexStructure.Fiber ×ᵇ
        (f.normalComplexStructure hn J hdim fun x ↦
          mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff k').toContinuousComplexStructure.Fiber) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- An auxiliary metric on `TN` for which `J` is orthogonal gives the complex splitting.
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := 0)
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have := Bundle.instIsContMDiffRiemannianBundle g
  exact firstChernClass_eq_singularCohomologyMap_of_fiberwise
    (continuous_tangentProdNormalComplexEquiv hn hdim hf hg G₁ G₂ G')

/-- *Tangent and normal first Chern classes of a pseudoholomorphic embedding.* For a
pseudoholomorphic embedding $`f : (M, j) \to (N, J)` into a Hausdorff σ-compact manifold, such as an
embedded pseudoholomorphic curve, $`c_1(TM, j) + c_1(N_f, J_N) = f^* c_1(TN, J)` in
$`H^2(M; \mathbb{Z})`. -/
theorem firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    firstChernClass G₁ (j.toContMDiff k).toContinuousComplexStructure.Fiber +
        firstChernClass G₂ (f.normalComplexStructure hn J hdim fun x ↦
          mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff k').toContinuousComplexStructure.Fiber) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [← firstChernClass_prod_normal_eq_singularCohomologyMap (k := k) hn hdim hf G₁ G₂ G',
    firstChernClass_prod_eq_add]

end Complex

end TauCeti.SmoothEmbedding
