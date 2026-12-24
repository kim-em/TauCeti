/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Covector
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.TensorProduct.Cone
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.CutoffFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Gluing
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ReproducingFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# External tensor products of distributional sections of vector bundles

Let $`M` and $`N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces $`E` and $`E'`, with $`M \times N` given the Euclidean product model
$`\operatorname{prodWithLp}(I, J)`, and let $`V` over $`M` and $`W` over $`N` be smooth real vector
bundles of finite rank. For distributional sections $`S` of $`V` and $`T` of $`W`
({name}`TauCeti.BundleDistribution`), this file constructs their *external tensor product*
$`S \boxtimes T` ({forward}`TauCeti.BundleDistribution.externalTensorProduct`), a distributional
section of the external tensor product bundle $`V \boxtimes W` ({name}`TauCeti.ExternalTensor`),
whose fibre at $`(x, y)` is $`V x \otimes W y`. This is the tensor product of distributions
(Hörmander I, Theorem 5.1.1 and §6.3) for distributional sections of vector bundles; the scalar case
is {name}`TauCeti.BundleDistribution.tensorProduct`.

The external tensor product is characterized by contraction with external tensor products of
covector fields. Smooth sections $`\alpha` of $`V^* = \operatorname{Hom}(V, \mathbb{R})` and
$`\beta` of $`W^*` give the covector field $`\alpha \boxtimes \beta` of $`V \boxtimes W`,
$`v \otimes w \mapsto \alpha(v) \cdot \beta(w)` ({name}`TauCeti.externalTensorCovector`, smooth by
{name}`TauCeti.contMDiff_externalTensorCovector`, in
{module}`TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Covector`). Then

$`\langle S \boxtimes T, \alpha \boxtimes \beta\rangle = \langle S, \alpha\rangle \otimes \langle T, \beta\rangle`

for all such $`\alpha` and $`\beta`
({forward}`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_externalTensorProduct`), and
this determines $`S \boxtimes T`
({forward}`TauCeti.BundleDistribution.eq_externalTensorProduct_iff`). The external tensor product is
bilinear. Its wave front set obeys Hörmander's bound (Hörmander I, Theorem 8.2.9)

$`\operatorname{WF}(S \boxtimes T) \subseteq \operatorname{WF}(S) \boxtimes \operatorname{WF}(T)`,

for the tensor cone $`\Gamma_1 \boxtimes \Gamma_2` ({name}`TauCeti.BundleDistribution.tensorCone`)
of the nonzero covectors $`\zeta` at $`(x, y)` whose restrictions to $`T_x M` and $`T_y N` are each
$`0` or a covector of $`\Gamma_1` or $`\Gamma_2`
({forward}`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset`). The cone depends
only on $`\Gamma_1` and $`\Gamma_2`, so $`\operatorname{WF}(S) \subseteq \Gamma_1` and
$`\operatorname{WF}(T) \subseteq \Gamma_2` give
$`\operatorname{WF}(S \boxtimes T) \subseteq \Gamma_1 \boxtimes \Gamma_2`
({forward}`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset_tensorCone`), the
fixed target cone of the external tensor product on Hörmander's spaces $`\mathcal{D}'_{\Gamma}`.

## The construction

The construction follows that of the bundle product
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct")}`TauCeti.BundleDistribution.bundleProduct`
({module -checked}`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct`), with
its frame expansion, gluing and wave front argument adapted from frames over $`M` to pairs of frames
over $`M \times N`.

Take cut-off frames $`e_i = \psi t^{-1} b_i` of $`V` near a point $`x` and
$`f_j = \psi' t'^{-1} c_j` of $`W` near $`y`, with cut-off dual frames $`\varepsilon^i` and
$`\varphi^j` ({name}`TauCeti.FrameCutoff`). The external tensor products $`e_i \boxtimes f_j` and
$`\varepsilon^i \boxtimes \varphi^j` satisfy
$`\sum_{i,j} (\varepsilon^i \boxtimes \varphi^j)(u)\, e_i \boxtimes f_j = \psi(x')^2 \psi'(y')^2 u`
for $`u \in V x' \otimes W y'`. Over the open set where $`\psi \circ pr_1 = \psi' \circ pr_2 = 1`
the external tensor product is

$`\sum_{i,j} (\langle S, \varepsilon^i\rangle \otimes \langle T, \varphi^j\rangle)\, e_i \boxtimes f_j`,

the scalar tensor products of the contractions spread along the frame $`e_i \boxtimes f_j` of
$`V \boxtimes W`. Contracted with $`\alpha \boxtimes \beta`, this is
$`\sum_{i,j} (\alpha(e_i) \langle S, \varepsilon^i\rangle) \otimes (\beta(f_j) \langle T, \varphi^j\rangle)`,
since multiplying a scalar tensor product by $`(x, y) \mapsto f x g y` multiplies its factors by
$`f` and $`g` ({name}`TauCeti.BundleDistribution.smulLeftDualCLM_tensorProduct`), and the scalar
tensor product is bilinear. As
$`\sum_i \alpha(e_i) \langle S, \varepsilon^i\rangle = \psi^2 \langle S, \alpha\rangle`
({name}`TauCeti.FrameCutoff.sum_smulLeftDualCLM_mapCLM_dualFrame`), it is
$`(\psi^2 \boxtimes \psi'^2) (\langle S, \alpha\rangle \otimes \langle T, \beta\rangle)`, which is
$`\langle S, \alpha\rangle \otimes \langle T, \beta\rangle` where both cutoffs are $`1`. Expanding a
test in the frame of a second pair of cutoffs then shows that the local products of two pairs agree
on their overlap, so they glue ({name}`TauCeti.BundleTest.glue`) to $`S \boxtimes T`. Near each
point the wave front set of $`S \boxtimes T` is that of a finite sum of scalar tensor products
$`\langle S, \varepsilon^i\rangle \otimes \langle T, \varphi^j\rangle` spread along smooth sections,
so the scalar bound {name}`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone`
applies, since contractions do not enlarge wave front sets.

## Main declarations

* {forward}`TauCeti.BundleDistribution.externalTensorProduct`: the external tensor product
  $`S \boxtimes T`, a distributional section of $`V \boxtimes W`.
* {forward}`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_externalTensorProduct`,
  {forward}`TauCeti.BundleDistribution.eq_externalTensorProduct_iff`:
  $`\langle S \boxtimes T, \alpha \boxtimes \beta\rangle = \langle S, \alpha\rangle \otimes \langle T, \beta\rangle`,
  and this characterizes $`S \boxtimes T`.
* {forward}`TauCeti.BundleDistribution.smulLeftDualCLM_mapCLM_externalTensorProduct`: near a point,
  the contraction of $`S \boxtimes T` with any smooth covector field $`\gamma` of $`V \boxtimes W`
  is
  $`\sum_{i,j} \gamma(e_i \boxtimes f_j) (\langle S, \varepsilon^i\rangle \otimes \langle T, \varphi^j\rangle)`,
  for the external tensor products $`e_i \boxtimes f_j` of cut-off frames
  ({forward}`TauCeti.FrameCutoff.externalTensorFrame`).
* {forward}`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset`,
  {forward}`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset_tensorCone`:
  Hörmander's bound for the wave front set of $`S \boxtimes T`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 5.1.1 (the tensor product of distributions), §6.3 (distributions on
  manifolds, with values in vector bundles) and Theorem 8.2.9 (the wave front set of a tensor
  product).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 4.6.
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace WithLp
open scoped ContDiff Manifold Topology CompactConvergenceCLM TensorProduct

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]

/-! ### External tensor products of cut-off frames -/

namespace FrameCutoff

/-- The external tensor product $`e_i \boxtimes f_j` of the cut-off frames of a pair of frame
cutoffs of {lean}`V` and {lean}`W`, a smooth section of $`V \boxtimes W` for the Euclidean product
model of $`M \times N`. -/
def externalTensorFrame (d : FrameCutoff I F V × FrameCutoff J F' W)
    (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ F')) :
    Cₛ^∞⟮I.prodWithLp J; ProjectiveTensor ℝ F F', ExternalTensor ℝ V W⟯ :=
  ContMDiffSection.toTransContinuousLinearEquiv (prodContinuousLinearEquiv 2 ℝ E E').symm
    ((d.1.frame i).externalTensor (d.2.frame j))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [T2Space N]
  [IsManifold J ∞ N] in
@[simp]
theorem externalTensorFrame_apply (d : FrameCutoff I F V × FrameCutoff J F' W)
    (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ F')) (p : M × N) :
    externalTensorFrame d i j p =
      (d.1.frame i p.1 ⊗ₜ d.2.frame j p.2 : ExternalTensor ℝ V W p) := by
  simp [externalTensorFrame]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [T2Space N]
  [IsManifold J ∞ N] in
/-- *Expansion in a pair of cut-off frames.* The frames $`e_i \boxtimes f_j` and the dual frames
$`\varepsilon^i \boxtimes \varphi^j` of a pair of cutoffs $`\psi`, $`\psi'` reproduce a vector of
$`V \boxtimes W` at {lean}`p` up to the factor $`\psi(p_1)^2 \psi'(p_2)^2`. -/
private theorem sum_sum_externalTensorCovector_smul_externalTensorFrame
    (d : FrameCutoff I F V × FrameCutoff J F' W) (p : M × N) (u : ExternalTensor ℝ V W p) :
    ∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p u •
        externalTensorFrame d i j p = (d.1.cutoff p.1 ^ 2 * d.2.cutoff p.2 ^ 2) • u := by
  -- The pure tensors of the fibre `(fst*V) p ⊗ (snd*W) p` are those of `V p.1 ⊗ W p.2`, in which
  -- the frame expansions of `V` and `W` are stated.
  have key (v : V p.1) (w : W p.2) :
      ∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p
          (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) • externalTensorFrame d i j p =
        (d.1.cutoff p.1 ^ 2 * d.2.cutoff p.2 ^ 2) • (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) := by
    have hv := d.1.sum_dualFrame_smul_frame p.1 v
    have hw := d.2.sum_dualFrame_smul_frame p.2 w
    calc ∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p
            (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p) • externalTensorFrame d i j p
        = ∑ i, ∑ j, ((d.1.dualFrame i p.1 v • d.1.frame i p.1) ⊗ₜ[ℝ]
            (d.2.dualFrame j p.2 w • d.2.frame j p.2) : ExternalTensor ℝ V W p) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [externalTensorCovector_tmul, externalTensorFrame_apply,
              ExternalTensor.smul_tmul_smul]
      _ = ((∑ i, d.1.dualFrame i p.1 v • d.1.frame i p.1) ⊗ₜ[ℝ]
            (∑ j, d.2.dualFrame j p.2 w • d.2.frame j p.2) : ExternalTensor ℝ V W p) :=
          ((ExternalTensor.sum_tmul _ _ _).trans
            (Finset.sum_congr rfl fun i _ ↦ ExternalTensor.tmul_sum _ _ _)).symm
      _ = ((d.1.cutoff p.1 ^ 2 • v) ⊗ₜ[ℝ] (d.2.cutoff p.2 ^ 2 • w) : ExternalTensor ℝ V W p) :=
          congrArg₂ (fun a b ↦ (a ⊗ₜ[ℝ] b : ExternalTensor ℝ V W p)) hv hw
      _ = _ := ExternalTensor.smul_tmul_smul _ _ v w
  induction u using TensorProduct.inductionOn with
  | tmul v w => exact key v w
  | add u u' hu hu' =>
    simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, hu, hu']

end FrameCutoff

/-! ### The external tensor product over the domain of a pair of cut-off frames -/

namespace BundleDistribution

open BundleTest FrameCutoff

variable [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (S : BundleDistribution I M F V) (T : BundleDistribution J N F' W)

/-- The external tensor product over the domain of a pair {lean}`d` of cut-off frames of {lean}`V`
and {lean}`W`:
$`\sum_{i,j} (\langle S, \varepsilon^i\rangle \otimes \langle T, \varphi^j\rangle)\, e_i \boxtimes f_j`,
for the cut-off frames $`e_i`, $`f_j` and dual frames $`\varepsilon^i`, $`\varphi^j`. -/
private def localTensor (d : FrameCutoff I F V × FrameCutoff J F' W) :
    BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  ∑ i, ∑ j, mapCLM (contMDiff_toSpanSingletonSection (externalTensorFrame d i j))
    ((mapCLM (d.1.contMDiff_dualFrame i) S).tensorProduct (mapCLM (d.2.contMDiff_dualFrame j) T))

/-- *The local external tensor product on contracted tests.* Over the set where the cutoffs of a
pair of cut-off frames are both $`1`, the local external tensor product contracted with
$`\alpha \boxtimes \beta` is the tensor product of the contractions of {lean}`S` with {lean}`α` and
of {lean}`T` with {lean}`β`. -/
private theorem localTensor_precompCLM (d : FrameCutoff I F V × FrameCutoff J F' W)
    {α : ∀ x, V x →L[ℝ] Trivial M ℝ x} {β : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y)))
    (φ : DualDensityTest (I.prodWithLp J) (M × N) ℝ (Trivial (M × N) ℝ))
    (hφ : ∀ p, φ p ≠ 0 → d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1) :
    localTensor S T d (precompCLM (contMDiff_externalTensorCovector hα hβ) φ) =
      (mapCLM hα S).tensorProduct (mapCLM hβ T) φ := by
  set A := fun i ↦ BundleTest.smulLeftDualCLM (contractSection hα (d.1.frame i))
    (mapCLM (d.1.contMDiff_dualFrame i) S)
  set B := fun j ↦ BundleTest.smulLeftDualCLM (contractSection hβ (d.2.frame j))
    (mapCLM (d.2.contMDiff_dualFrame j) T)
  -- Each term of the local external tensor product is the tensor product of the weighted
  -- contractions.
  have hterm (i j) : (mapCLM (contMDiff_toSpanSingletonSection (externalTensorFrame d i j))
      ((mapCLM (d.1.contMDiff_dualFrame i) S).tensorProduct
        (mapCLM (d.2.contMDiff_dualFrame j) T)))
        (precompCLM (contMDiff_externalTensorCovector hα hβ) φ) =
      tensorProduct (A i) (B j) φ := by
    rw [mapCLM_apply, BundleTest.precompCLM_toSpanSingletonSection_precompCLM,
      ← BundleTest.smulLeftDualCLM_apply, smulLeftDualCLM_tensorProduct _ _ _ _ _ fun p ↦ ?_]
    simp [contractSection_apply, externalTensorFrame_apply]
  -- Summing, the weighted contractions add up to `ψ² ⟨S, α⟩` and `ψ'² ⟨T, β⟩`.
  have hA : ∑ i, A i = BundleTest.smulLeftDualCLM (d.1.cutoff * d.1.cutoff) (mapCLM hα S) :=
    d.1.sum_smulLeftDualCLM_mapCLM_dualFrame hα S
  have hB : ∑ j, B j = BundleTest.smulLeftDualCLM (d.2.cutoff * d.2.cutoff) (mapCLM hβ T) :=
    d.2.sum_smulLeftDualCLM_mapCLM_dualFrame hβ T
  calc localTensor S T d (precompCLM (contMDiff_externalTensorCovector hα hβ) φ)
      = ∑ i, ∑ j, tensorProduct (A i) (B j) φ := by
        simp only [localTensor, _root_.sum_apply, hterm]
    _ = (tensorProduct (∑ i, A i) (∑ j, B j)) φ := by
        rw [sum_tensorProduct, _root_.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tensorProduct_sum, _root_.sum_apply]
    _ = BundleTest.smulLeftDualCLM ((d.1.cutoff * d.1.cutoff).comp (fstWithLp I M J N) *
          (d.2.cutoff * d.2.cutoff).comp (sndWithLp I M J N))
          ((mapCLM hα S).tensorProduct (mapCLM hβ T)) φ := by
        rw [hA, hB, smulLeftDualCLM_tensorProduct _ _ (d.1.cutoff * d.1.cutoff)
          (d.2.cutoff * d.2.cutoff) _ fun p ↦ by simp]
    _ = _ := by
        rw [BundleTest.smulLeftDualCLM_apply]
        congr 1
        refine BundleTest.ext fun p ↦ ?_
        rw [BundleTest.smulLeftCLM_apply]
        by_cases hp : φ p = 0
        · simp [hp]
        · simp [(hφ p hp).1, (hφ p hp).2]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless]
  [J.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- *Expansion in a pair of cut-off frames.* Where the cutoffs of a pair of cut-off frames are both
$`1`, a dual-density test of $`V \boxtimes W` is the sum over the frames of its contractions with
$`e_i \boxtimes f_j`, spread back along $`\varepsilon^i \boxtimes \varphi^j`. -/
private theorem sum_sum_precompCLM_externalTensorCovector
    (d : FrameCutoff I F V × FrameCutoff J F' W)
    (τ : DualDensityTest (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W))
    (hτ : ∀ p, τ p ≠ 0 → d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1) :
    ∑ i, ∑ j, precompCLM (contMDiff_externalTensorCovector (d.1.contMDiff_dualFrame i)
        (d.2.contMDiff_dualFrame j)) (precompCLM (contMDiff_toSpanSingletonSection
          (externalTensorFrame d i j)) τ) = τ := by
  refine BundleTest.ext fun p ↦ ContinuousLinearMap.ext fun u ↦ ?_
  simp only [BundleTest.sum_apply, FunLike.coe_sum, Finset.sum_apply,
    precompCLM_apply, ContinuousLinearMap.comp_apply, toSpanSingletonSection_apply]
  simp_rw [← map_sum]
  calc τ p (∑ i, ∑ j, externalTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) p u •
        externalTensorFrame d i j p)
      = τ p ((d.1.cutoff p.1 ^ 2 * d.2.cutoff p.2 ^ 2) • u) := by
        rw [sum_sum_externalTensorCovector_smul_externalTensorFrame]
    _ = τ p u := by
        by_cases hp : τ p = 0
        · rw [hp, _root_.zero_apply, _root_.zero_apply]
        · rw [(hτ p hp).1, (hτ p hp).2, one_pow, one_mul, one_smul]

/-- *Agreement with the local external tensor product.* Let {lean}`τ` be a test supported where the
cutoffs of a pair {lean}`d` of cut-off frames are both $`1`. A distributional section {lean}`R` of
$`V \boxtimes W` whose contractions with $`\varepsilon^i \boxtimes \varphi^j`, on the tests
vanishing where {lean}`τ` does, are the tensor products
$`\langle S, \varepsilon^i\rangle \otimes \langle T, \varphi^j\rangle`, agrees with the local
external tensor product of {lean}`d` on {lean}`τ`. -/
private theorem apply_eq_localTensor (d : FrameCutoff I F V × FrameCutoff J F' W)
    {R : BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W)}
    {τ : DualDensityTest (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W)}
    (hτ : ∀ p, τ p ≠ 0 → d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1)
    (hR : ∀ i j (φ : DualDensityTest (I.prodWithLp J) (M × N) ℝ (Trivial (M × N) ℝ)),
      (∀ p, φ p ≠ 0 → τ p ≠ 0) →
        R (precompCLM (contMDiff_externalTensorCovector (d.1.contMDiff_dualFrame i)
          (d.2.contMDiff_dualFrame j)) φ) =
          (mapCLM (d.1.contMDiff_dualFrame i) S).tensorProduct
            (mapCLM (d.2.contMDiff_dualFrame j) T) φ) :
    R τ = localTensor S T d τ := by
  conv_lhs => rw [← sum_sum_precompCLM_externalTensorCovector d τ hτ]
  simp only [map_sum]
  rw [localTensor, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- A contraction of `τ` vanishes where `τ` does.
  rw [hR i j _ fun p hp h0 ↦ hp (precompCLM_apply_eq_zero _ h0), mapCLM_apply]

/-- *Compatibility of local external tensor products.* On the tests supported where the cutoffs
of two pairs of cut-off frames are all $`1`, their local external tensor products agree. -/
private theorem localTensor_eq_localTensor (d d' : FrameCutoff I F V × FrameCutoff J F' W)
    (τ : DualDensityTest (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W))
    (hτ : ∀ p, τ p ≠ 0 →
      (d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1) ∧ d'.1.cutoff p.1 = 1 ∧ d'.2.cutoff p.2 = 1) :
    localTensor S T d τ = localTensor S T d' τ :=
  apply_eq_localTensor S T d' (fun p hp ↦ (hτ p hp).2) fun _ _ φ hφ ↦
    localTensor_precompCLM S T d _ _ φ fun p hp ↦ (hτ p (hφ p hp)).1

omit [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless] in
/-- The open set of $`M \times N` where the cutoffs of a pair of cut-off frames are both $`1`. -/
private def frameSet (d : FrameCutoff I F V × FrameCutoff J F' W) : Opens (M × N) :=
  ⟨interior {x | d.1.cutoff x = 1} ×ˢ interior {y | d.2.cutoff y = 1},
    isOpen_interior.prod isOpen_interior⟩

omit [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [∀ x, Module ℝ (V x)] [∀ y, Module ℝ (W y)]
  [∀ x, AddCommGroup (V x)] [∀ y, AddCommGroup (W y)] in
variable (I J F V F' W) in
/-- The sets of the pairs of cut-off frames cover $`M \times N`. -/
private theorem iSup_frameSet :
    ⨆ d : FrameCutoff I F V × FrameCutoff J F' W, frameSet d = ⊤ := by
  refine top_le_iff.1 fun p _ ↦ ?_
  obtain ⟨d₁, hd₁⟩ := FrameCutoff.exists_mem_interior (I := I) F V p.1
  obtain ⟨d₂, hd₂⟩ := FrameCutoff.exists_mem_interior (I := J) F' W p.2
  exact Opens.mem_iSup.2 ⟨(d₁, d₂), hd₁, hd₂⟩

omit [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [T2Space N]
  [IsManifold J ∞ N]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul ℝ (W y)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W J]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [∀ x, Module ℝ (V x)] [∀ y, Module ℝ (W y)]
  [∀ x, AddCommGroup (V x)] [∀ y, AddCommGroup (W y)] in
/-- A test supported in the set of a pair of cut-off frames sits where both cutoffs are $`1`. -/
private theorem eq_one_of_tsupport_subset {d : FrameCutoff I F V × FrameCutoff J F' W}
    {U : M × N → Type*} [∀ p, Zero (U p)] {τ : (p : M × N) → U p}
    (hτ : closure {p | τ p ≠ 0} ⊆ frameSet d) {p : M × N} (hp : τ p ≠ 0) :
    d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1 :=
  ⟨interior_subset (hτ (subset_closure hp)).1, interior_subset (hτ (subset_closure hp)).2⟩

/-- The local external tensor products agree on the tests supported in the overlaps of the sets
of their pairs of cut-off frames. -/
private theorem localTensor_compatible (d d' : FrameCutoff I F V × FrameCutoff J F' W)
    (τ : DualDensityTest (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ V W))
    (hτ : closure {p | τ p ≠ 0} ⊆ (frameSet d : Set (M × N)) ∩ frameSet d') :
    localTensor S T d τ = localTensor S T d' τ :=
  localTensor_eq_localTensor S T d d' τ fun _ hp ↦
    ⟨eq_one_of_tsupport_subset (hτ.trans inter_subset_left) hp,
      eq_one_of_tsupport_subset (hτ.trans inter_subset_right) hp⟩

/-! ### The external tensor product -/

/-- *The external tensor product of distributional sections* (Hörmander I, Theorem 5.1.1 and §6.3,
for distributional sections of vector bundles). For distributional sections {lean}`S` of {lean}`V`
over {lean}`M` and {lean}`T` of {lean}`W` over {lean}`N`, $`S \boxtimes T` is the distributional
section of $`V \boxtimes W` over $`M \times N`, with the Euclidean product model, whose contraction
with the external tensor product $`\alpha \boxtimes \beta` of smooth covector fields of {lean}`V`
and {lean}`W` is the tensor product $`\langle S, \alpha\rangle \otimes \langle T, \beta\rangle` of
the scalar contractions
({forward}`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_externalTensorProduct`,
{forward}`TauCeti.BundleDistribution.eq_externalTensorProduct_iff`). Near each point it is
$`\sum_{i,j} (\langle S, \varepsilon^i\rangle \otimes \langle T, \varphi^j\rangle)\, e_i \boxtimes f_j`
for local frames $`e_i` of {lean}`V` and $`f_j` of {lean}`W` with dual frames $`\varepsilon^i` and
$`\varphi^j`. -/
def externalTensorProduct :
    BundleDistribution (I.prodWithLp J) (M × N) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  BundleTest.glue (iSup_frameSet I J F V F' W) (localTensor_compatible S T)

variable {S T}

/-- *The external tensor product contracted with an external tensor product of covector fields.* For
smooth covector fields {lean}`α` of {lean}`V` and {lean}`β` of {lean}`W`, the contraction of
$`S \boxtimes T` with $`\alpha \boxtimes \beta` is the tensor product of the contractions
$`\langle S, \alpha\rangle` and $`\langle T, \beta\rangle`. -/
@[simp]
theorem mapCLM_externalTensorCovector_externalTensorProduct {α : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    {β : ∀ y, W y →L[ℝ] Trivial N ℝ y}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y))) :
    mapCLM (contMDiff_externalTensorCovector hα hβ) (S.externalTensorProduct T) =
      (mapCLM hα S).tensorProduct (mapCLM hβ T) := by
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet I J F V F' W) fun d φ hφ ↦ ?_
  rw [mapCLM_apply, externalTensorProduct, BundleTest.glue_apply_of_tsupport_subset _ _ d,
    localTensor_precompCLM S T d hα hβ φ fun p hp ↦ eq_one_of_tsupport_subset hφ hp]
  refine (closure_mono fun p hp ↦ ?_).trans hφ
  -- A contraction of `φ` vanishes where `φ` does.
  exact fun h0 ↦ hp (precompCLM_apply_eq_zero _ h0)

/-- *Characterization of the external tensor product.* A distributional section {lean}`R` of
$`V \boxtimes W` is $`S \boxtimes T` exactly when, for all smooth covector fields $`\alpha` of
{lean}`V` and $`\beta` of {lean}`W`, its contraction with $`\alpha \boxtimes \beta` is the tensor
product of the contractions $`\langle S, \alpha\rangle` and $`\langle T, \beta\rangle`. -/
theorem eq_externalTensorProduct_iff {R : BundleDistribution (I.prodWithLp J) (M × N)
      (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)} :
    R = S.externalTensorProduct T ↔ ∀ (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (β : ∀ y, W y →L[ℝ] Trivial N ℝ y)
      (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
      (hβ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] Trivial N ℝ y) y (β y))),
      mapCLM (contMDiff_externalTensorCovector hα hβ) R =
        (mapCLM hα S).tensorProduct (mapCLM hβ T) := by
  refine ⟨fun hR α β hα hβ ↦ hR ▸ mapCLM_externalTensorCovector_externalTensorProduct hα hβ,
    fun hR ↦ ?_⟩
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet I J F V F' W) fun d τ hτ ↦ ?_
  rw [externalTensorProduct, BundleTest.glue_apply_of_tsupport_subset _ _ d hτ]
  exact apply_eq_localTensor S T d (fun p hp ↦ eq_one_of_tsupport_subset hτ hp)
    fun _ _ φ _ ↦ by rw [← mapCLM_apply, hR]

/-! ### Contraction with a covector field of $`V \boxtimes W` -/

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless]
  [J.Boundaryless] [SigmaCompactSpace M] [SigmaCompactSpace N] [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [T2Space N] [IsManifold J ∞ N] in
/-- *A covector field of $`V \boxtimes W` in a pair of cut-off frames.* Where the cutoffs of a pair
of cut-off frames $`e_i` of {lean}`V` and $`f_j` of {lean}`W` are both $`1`, a covector field
{lean}`γ` of $`V \boxtimes W` is
$`\sum_{i,j} \gamma(e_i \boxtimes f_j)\, \varepsilon^i \boxtimes \varphi^j`, for the dual frames
$`\varepsilon^i` and $`\varphi^j`. -/
private theorem sum_contractSection_smul_externalTensorCovector
    (d : FrameCutoff I F V × FrameCutoff J F' W)
    {γ : ∀ p : M × N, ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p}
    (hγ : ContMDiff (I.prodWithLp J)
      ((I.prodWithLp J).prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p) p (γ p)))
    {p : M × N} (hp : d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1) :
    ∑ ij : Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F'),
        contractSection hγ (externalTensorFrame d ij.1 ij.2) p •
          externalTensorCovector (d.1.dualFrame ij.1) (d.2.dualFrame ij.2) p = γ p := by
  simp only [contractSection_apply]
  refine ContinuousLinearMap.sum_apply_smul_eq_of_forall_sum_smul_eq (γ p)
    (e := fun ij : Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F') ↦
      externalTensorFrame d ij.1 ij.2 p)
    (δ := fun ij ↦ externalTensorCovector (d.1.dualFrame ij.1) (d.2.dualFrame ij.2) p)
    (fun u ↦ ?_)
  rw [Fintype.sum_prod_type, sum_sum_externalTensorCovector_smul_externalTensorFrame d p u, hp.1,
    hp.2, one_pow, one_mul, one_smul]

/-- *The contraction of an external tensor product in a pair of cut-off frames.* Let $`e_i` and
$`f_j` be cut-off frames of {lean}`V` and {lean}`W`, with dual frames $`\varepsilon^i` and
$`\varphi^j`, and {lean}`ρ` a smooth function on $`M \times N` supported where both cutoffs are
$`1`. For every smooth section {lean}`γ` of $`(V \boxtimes W)^*`,
$`\rho \langle S \boxtimes T, \gamma\rangle = \sum_{i,j} \rho\, \gamma(e_i \boxtimes f_j) (\langle S, \varepsilon^i\rangle \otimes \langle T, \varphi^j\rangle)`.
-/
theorem smulLeftDualCLM_mapCLM_externalTensorProduct (d : FrameCutoff I F V × FrameCutoff J F' W)
    {ρ : C^∞⟮I.prodWithLp J, M × N; ℝ⟯}
    (hρ : ∀ p, ρ p ≠ 0 → d.1.cutoff p.1 = 1 ∧ d.2.cutoff p.2 = 1)
    {γ : ∀ p : M × N, ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p}
    (hγ : ContMDiff (I.prodWithLp J)
      ((I.prodWithLp J).prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] Trivial (M × N) ℝ p) p (γ p))) :
    BundleTest.smulLeftDualCLM ρ (mapCLM hγ (S.externalTensorProduct T)) =
      ∑ i, ∑ j, BundleTest.smulLeftDualCLM (ρ * contractSection hγ (externalTensorFrame d i j))
        ((mapCLM (d.1.contMDiff_dualFrame i) S).tensorProduct
          (mapCLM (d.2.contMDiff_dualFrame j) T)) := by
  let ι := Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F')
  -- Where `ρ ≠ 0`, both cutoffs are `1` and the cut-off frames reproduce `γ`.
  have hAB (p : M × N) : ρ p • γ p = ∑ ij : ι,
      (ρ * contractSection hγ (externalTensorFrame d ij.1 ij.2)) p •
        externalTensorCovector (d.1.dualFrame ij.1) (d.2.dualFrame ij.2) p := by
    rcases eq_or_ne (ρ p) 0 with hp | hp
    · simp [hp]
    · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, mul_smul, ← Finset.smul_sum]
      rw [sum_contractSection_smul_externalTensorCovector d hγ (hρ p hp)]
  rw [← mapCLM_eq_smulLeftDualCLM (ρ.contMDiff.smul_section hγ) ρ hγ fun _ ↦ rfl,
    mapCLM_eq_sum_smulLeftDualCLM (ρ.contMDiff.smul_section hγ) Finset.univ _
      (fun ij : ι ↦ contMDiff_externalTensorCovector (d.1.contMDiff_dualFrame ij.1)
        (d.2.contMDiff_dualFrame ij.2)) hAB, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [mapCLM_externalTensorCovector_externalTensorProduct]

/-! ### Bilinearity -/

/-- The external tensor product is additive in the first factor. -/
@[simp]
theorem add_externalTensorProduct (S' : BundleDistribution I M F V) :
    (S + S').externalTensorProduct T = S.externalTensorProduct T + S'.externalTensorProduct T := by
  refine (eq_externalTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_add, mapCLM_externalTensorCovector_externalTensorProduct,
    mapCLM_externalTensorCovector_externalTensorProduct, map_add, add_tensorProduct]

/-- The external tensor product is additive in the second factor. -/
@[simp]
theorem externalTensorProduct_add (T' : BundleDistribution J N F' W) :
    S.externalTensorProduct (T + T') = S.externalTensorProduct T + S.externalTensorProduct T' := by
  refine (eq_externalTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_add, mapCLM_externalTensorCovector_externalTensorProduct,
    mapCLM_externalTensorCovector_externalTensorProduct, map_add, tensorProduct_add]

/-- The external tensor product is homogeneous in the first factor. -/
@[simp]
theorem smul_externalTensorProduct (a : ℝ) :
    (a • S).externalTensorProduct T = a • S.externalTensorProduct T := by
  refine (eq_externalTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_smul, mapCLM_externalTensorCovector_externalTensorProduct, map_smul, smul_tensorProduct]

/-- The external tensor product is homogeneous in the second factor. -/
@[simp]
theorem externalTensorProduct_smul (a : ℝ) :
    S.externalTensorProduct (a • T) = a • S.externalTensorProduct T := by
  refine (eq_externalTensorProduct_iff.2 fun α β hα hβ ↦ ?_).symm
  rw [map_smul, mapCLM_externalTensorCovector_externalTensorProduct, map_smul, tensorProduct_smul]

variable (S T)

/-- The external tensor product with zero on the left vanishes. -/
@[simp]
theorem zero_externalTensorProduct :
    (0 : BundleDistribution I M F V).externalTensorProduct T = 0 := by
  simpa using smul_externalTensorProduct (S := (0 : BundleDistribution I M F V)) (T := T) 0

/-- The external tensor product with zero on the right vanishes. -/
@[simp]
theorem externalTensorProduct_zero :
    S.externalTensorProduct (0 : BundleDistribution J N F' W) = 0 := by
  simpa using externalTensorProduct_smul (S := S) (T := (0 : BundleDistribution J N F' W)) 0

/-! ### The wave front set of the external tensor product -/

/-- *The wave front set of an external tensor product* (Hörmander I, Theorem 8.2.9, for
distributional sections of vector bundles). Every covector $`\zeta` at $`(x, y)` of the wave front
set of $`S \boxtimes T` lies in the tensor cone
$`\operatorname{WF}(S) \boxtimes \operatorname{WF}(T)`: its restriction to $`T_x M` is $`0` or a
covector of $`\operatorname{WF}(S)` at $`x`, and its restriction to $`T_y N` is $`0` or a covector
of $`\operatorname{WF}(T)` at $`y`. -/
theorem waveFrontSet_externalTensorProduct_subset :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.externalTensorProduct T) ⊆
      tensorCone (BundleTest.waveFrontSet I S) (BundleTest.waveFrontSet J T) := by
  rintro ⟨p, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns ?_
  obtain ⟨d, hd⟩ := Opens.mem_iSup.1
    ((iSup_frameSet I J F V F' W).symm ▸ Opens.mem_top p : p ∈ ⨆ d, frameSet d)
  -- Near `p`, the external tensor product is the local one of the pair of cut-off frames `d`.
  rw [externalTensorProduct, BundleTest.isMicrolocallySmoothAt_glue_iff _ _ hd]
  refine BundleTest.IsMicrolocallySmoothAt.sum _ fun i _ ↦
    BundleTest.IsMicrolocallySmoothAt.sum _ fun j _ ↦ ?_
  rw [mapCLM_eq_localOperatorDualCLM]
  refine BundleTest.IsMicrolocallySmoothAt.localOperatorDualCLM_mapLinearMap _ ?_
  -- The tensor product of the contractions is microlocally smooth at `ζ`, by the scalar bound,
  -- since the contractions do not enlarge the wave front sets.
  by_contra hns'
  exact hcon (tensorCone_mono (waveFrontSet_mapCLM_subset _ S) (waveFrontSet_mapCLM_subset _ T)
    (waveFrontSet_tensorProduct_subset_tensorCone subset_rfl subset_rfl
      (BundleTest.mem_waveFrontSet_iff.2 ⟨hζ, hns'⟩)))

variable {S T}

/-- *The wave front set of an external tensor product in a fixed cone.* If
$`\operatorname{WF}(S) \subseteq \Gamma_1` and $`\operatorname{WF}(T) \subseteq \Gamma_2`, then the
wave front set of $`S \boxtimes T` lies in the cone $`\Gamma_1 \boxtimes \Gamma_2`, which does not
depend on {lean}`S` and {lean}`T`. -/
theorem waveFrontSet_externalTensorProduct_subset_tensorCone {Γ₁ : Set (CotangentBundle I M)}
    {Γ₂ : Set (CotangentBundle J N)} (hS : BundleTest.waveFrontSet I S ⊆ Γ₁)
    (hT : BundleTest.waveFrontSet J T ⊆ Γ₂) :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.externalTensorProduct T) ⊆ tensorCone Γ₁ Γ₂ :=
  (waveFrontSet_externalTensorProduct_subset S T).trans (tensorCone_mono hS hT)

end BundleDistribution

end TauCeti
