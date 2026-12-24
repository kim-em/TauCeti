/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock
public import TauCeti.Geometry.Manifold.Morse.Bott.NegativeDisc
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.VectorBundle.Thom.SegmentHomotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic map of a normal form under a fibrewise linear map and a change of metric

Let $`i : S \to M` be a compact Morse–Bott submanifold of a smooth function $`f`, with a smooth
fibre metric $`g` on its normal bundle $`\nu`, negative normal bundle $`\nu^-` of rank $`r` and
normal Hessian $`\operatorname{Hess}_s`. Let $`\Theta` be a map from an open neighbourhood $`O` of
the zero section of $`\nu` to $`M`, continuous there, which puts $`f` in the Morse–Bott normal form
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` on $`O`. For small $`\varepsilon > 0`
crossing the level $`c` attaches the negative disc bundle $`D_{\varepsilon}` through the
characteristic map
$`\psi_{\Theta} : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
of $`\Theta` ({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`),
read on the disc-sphere pair of the gauge of size $`\varepsilon` of $`\nu^-`.

Let $`L` be a fibrewise linear map of $`\nu`, continuous on the total space, which preserves the
normal Hessian of the negative normal vectors:
$`\operatorname{Hess}_s(L(v), L(v)) = \operatorname{Hess}_s(v, v)` for $`v \in \nu^-`. Then
$`\Theta \circ L` is again a normal form on small negative disc bundles, with its own characteristic
map $`\psi_{\Theta \circ L}`, but $`L` need not preserve $`\nu^-`. Comparing two normal forms of the
same submanifold leads to this situation, with $`L` the linearization along the fibres of their
transition, as in Milnor's comparison of the cells attached by two Morse charts.

This file computes the effect of $`L` on homology. Its negative block $`A`, the restriction of
$`P^- \circ L` to $`\nu^-` where $`P^-` is the projection onto $`\nu^-` along the positive normal
bundle
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv)}`IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv`),
is a fibrewise automorphism of $`\nu^-`, and for all small $`\varepsilon`

$`(\psi_{\Theta \circ L})_* = j_* \gg A_* \gg j_*^{-1} \gg (\psi_{\Theta})_*`

on relative singular homology, where
$`j : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` is the inclusion of the
disc-sphere pair into the Thom pair ({name}`TauCeti.gaugeDiscSpherePairMap`), an isomorphism on
homology, and $`A_*` is the map of Thom pairs of $`A` ({name}`TauCeti.thomPairMapOfFiberwise`). So
on homology $`\Theta \circ L` attaches $`D_{\varepsilon}` as $`\Theta` does, up to the action of a
bundle automorphism of $`\nu^-` on its Thom pair.

The proof deforms $`\Theta \circ L` on $`D_{\varepsilon}`, keeping $`S_{\varepsilon}` below the
level $`c - \varepsilon`, to $`\Theta \circ R`
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_homotopy_comp_negativeComponentRescale)}`IsNondegenerateCriticalSubmanifold.exists_homotopy_comp_negativeComponentRescale`),
where the rescaled negative component $`R(v)` of $`L(v)` is a self-map of
$`(D_{\varepsilon}, S_{\varepsilon})`. At each $`v \in S_{\varepsilon}` it is a positive multiple of
$`A(v)`, so in the Thom pair the fibrewise segment from $`A(v)` to $`R(v)` avoids the zero section
and is a homotopy of maps of pairs ({name}`TauCeti.thomPairSmulHomotopy`).

The same argument compares the characteristic maps of one normal form $`\Theta` for two smooth fibre
metrics $`g` and $`g'`. The normal form
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` does not involve the metric, but the
negative normal bundles $`\nu^-_g` and $`\nu^-_{g'}`, their disc bundles and so the characteristic
maps $`\psi_g` and $`\psi_{g'}` do. Let $`B : \nu^-_g \simeq \nu^-_{g'}` be the projection onto
$`\nu^-_{g'}` along the positive normal bundle of $`g'`
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquiv)}`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquiv`).
For all small $`\varepsilon`

$`(\psi_g)_* = j_* \gg B_* \gg j'^{-1}_* \gg (\psi_{g'})_*`

on relative singular homology, with $`j` and $`j'` the inclusions of the disc-sphere pairs of $`g`
and $`g'` into their Thom pairs, and dually

$`(\psi_g)^* = (\psi_{g'})^* \gg (j'^*)^{-1} \gg B^* \gg j^*`

on relative singular cohomology. Here $`\Theta` on the disc bundle $`D_{\varepsilon}` for $`g` is
deformed, with the identity of the normal bundle in the role of $`L`, to $`\Theta` composed with the
rescaled negative component $`\sigma` for $`g'`, which maps $`(D_{\varepsilon}, S_{\varepsilon})`
for $`g` to $`(D_{\varepsilon}, S_{\varepsilon})` for $`g'` and is a positive multiple of $`B` on
the sphere bundle, so that $`j \gg B` is homotopic to $`\sigma \gg j'`. Both identities come from
these two homotopies of maps of pairs. So the homology and the cohomology across the level that the
attachment of the negative disc bundle computes do not depend on the fibre metric, up to the action
of $`B` on the Thom pairs.

## Main results

In the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_negativeDiscCharacteristicMap_comp_eq)}`exists_singularHomologyMap_negativeDiscCharacteristicMap_comp_eq`:
  the characteristic maps of $`\Theta \circ L` and $`\Theta` differ on homology by the map of Thom
  pairs of the negative block of $`L`.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv)}`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv`:
  the characteristic maps of $`\Theta` for two fibre metrics differ on homology by the map of Thom
  pairs of the identification of their negative normal bundles.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv)}`exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv`:
  the same comparison on cohomology.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- The rescaled negative component of a map {lean}`T` of the normal bundle for a smooth fibre
metric {lean}`g` ({name}`IsNondegenerateCriticalSubmanifold.negativeComponentRescale`), as a map
from the disc-sphere pair of the gauge of size {lean}`ε` of the negative normal bundle for a fibre
metric {lean}`g₀` to that for {lean}`g`, for {lean}`T` continuous on the negative disc bundle
$`D_{\varepsilon}` for {lean}`g₀` and not raising the normal Hessian there. For $`g_0 = g` it is a
self-map of the disc-sphere pair. -/
private def negativeDiscRescale (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    {g₀ : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F₀ F'' : Type*) {ε : ℝ} (hε : 0 < ε)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn T (h.negativeDiscBundle hn P g₀ ε))
    (hTH : ∀ v ∈ h.negativeDiscBundle hn P g₀ ε,
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g₀ F₀ ε) ⟶
      gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
  letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let D := h.negativeDiscBundle hn P g₀ ε
  let R := h.negativeComponentRescale hn g.toRiemannianMetric T
  have hι := isEmbedding_totalSpace_subbundle P F'' (h.negativeNormalSpace hn g.toRiemannianMetric)
  have hι₀ := isEmbedding_totalSpace_subbundle P F₀ (h.negativeNormalSpace hn g₀)
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g₀ F₀ ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ D :=
    (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  have hRD : MapsTo R D (h.negativeDiscBundle hn P g.toRiemannianMetric ε) :=
    h.mapsTo_negativeComponentRescale_negativeDiscBundle hn _ T hTH
  have hRc : ContinuousOn R D := h.continuousOn_negativeComponentRescale hn hfs hdim g hT
    fun v hv ↦ ⟨h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g₀
      (IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv), hTH v hv⟩
  -- The rescaled vector, as a vector of the negative normal bundle for `g`.
  let R' (v : gaugeDiscBundle (h.negativeNormalGauge hn g₀ F₀ ε)) :
      TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s :=
    ⟨(R ⟨v.val.proj, v.val.snd⟩).proj,
      ⟨(R ⟨v.val.proj, v.val.snd⟩).snd, h.negativeComponentRescale_snd_mem hn _ T _⟩⟩
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨R' v, (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).2
        (hRD (hD v))⟩,
      (hι.continuous_iff.2 ((hRc.comp_continuous
        (hι₀.continuous.comp continuous_subtypeVal) hD).congr fun _ ↦ rfl)).subtype_mk _⟩
    fun _ hv ↦ (IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).2
      (h.mapsTo_negativeComponentRescale_negativeSphereBundle hn _ T
        (fun w hw ↦ hTH w (h.negativeSphereBundle_subset_negativeDiscBundle hn P _ ε hw))
        ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).1 hv))

/-- The value of {name}`negativeDiscRescale` at a vector of the disc bundle of the gauge is the
rescaled negative component of {lean}`T` there, read in the normal bundle. -/
private theorem negativeDiscRescale_fst_apply (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    {g₀ : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F₀ F'' : Type*) {ε : ℝ} (hε : 0 < ε)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn T (h.negativeDiscBundle hn P g₀ ε))
    (hTH : ∀ v ∈ h.negativeDiscBundle hn P g₀ ε,
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g₀ F₀ ε),
      (⟨(TopPair.Hom.fst (h.negativeDiscRescale hn hfs hdim g F₀ F'' hε hT hTH) v).val.proj,
          (TopPair.Hom.fst (h.negativeDiscRescale hn hfs hdim g F₀ F'' hε hT hTH) v).val.snd⟩ :
        TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) =
        h.negativeComponentRescale hn g.toRiemannianMetric T ⟨v.val.proj, v.val.snd⟩ :=
  fun v ↦ by
    rw [negativeDiscRescale, TopPair.ofInclusionMap_fst_apply]
    -- `R'` only repackages the rescaled vector `R ⟨v.proj, v.snd⟩` as `⟨proj, ⟨snd, _⟩⟩`, so
    -- reading it back in the normal bundle is the eta rule of `TotalSpace` and `Subtype`.
    rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ S] in
/-- On the sphere bundle of the gauge of size $`\varepsilon > 0` of the negative normal bundle,
$`-\tfrac{1}{2} \operatorname{Hess}_s(v, v) = \varepsilon`. -/
private theorem neg_half_normalHessian_eq_of_mem_gaugeSphereBundle
    (h : i.IsNondegenerateCriticalSubmanifold f)
    {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn} {F'' : Type*} {ε : ℝ}
    (hε : 0 < ε) {v : TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g s}
    (hv : v ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F'' ε)) :
    -(2⁻¹ * h.normalHessian hn v.proj v.snd v.snd) = ε := by
  rwa [mem_gaugeSphereBundle, IsCriticalSubmanifold.negativeNormalGauge_apply, Real.sqrt_eq_one,
    div_eq_one_iff_eq hε.ne'] at hv

/-- *$`\Theta \circ T` attaches the negative disc bundle as {lean}`Θ` composed with the rescaling,
up to homotopy.* Let {lean}`ψ` be a map of pairs
$`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
from the disc-sphere pair of the gauge of size {lean}`ε` for a fibre metric {lean}`g₀` which is
$`\Theta \circ T` on the disc bundle, and let {lean}`H` be a homotopy on the negative disc bundle
$`D_{\varepsilon}` for {lean}`g₀` from $`\Theta \circ T` to $`\Theta \circ R`, with $`R` the
rescaled negative component of {lean}`T` for a smooth fibre metric {lean}`g`, along which
$`f(H(t, v)) \le c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`. Then {lean}`ψ` is homotopic, as a
map of pairs, to {name}`negativeDiscRescale` followed by the characteristic map of {lean}`Θ` for
{lean}`g`. -/
private theorem nonempty_homotopy_negativeDiscRescale_comp
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    {g₀ : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F₀ F'' : Type*) {ε : ℝ} (hε : 0 < ε)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn T (h.negativeDiscBundle hn P g₀ ε))
    (hTH : ∀ v ∈ h.negativeDiscBundle hn P g₀ ε,
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd)
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    (hΘc : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
    (hΘf : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (ψ : letI := i.normalSpaceFiberBundle hn hdim
      letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
      gaugeDiscSpherePair (h.negativeNormalGauge hn g₀ F₀ ε) ⟶
        sublevelPair f (a := c - ε) (b := c + ε) (by linarith))
    (hψ : letI := i.normalSpaceFiberBundle hn hdim
      letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
      ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g₀ F₀ ε),
        (TopPair.Hom.fst ψ v).val = Θ (T ⟨v.val.proj, v.val.snd⟩))
    (H : letI := i.normalSpaceFiberBundle hn hdim
      C(unitInterval × h.negativeDiscBundle hn P g₀ ε, M))
    (hH₀ : ∀ v, H (0, v) = Θ (T v))
    (hH₁ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v, H (1, v) = Θ (h.negativeComponentRescale hn g.toRiemannianMetric T v))
    (hHf : ∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
    Nonempty (TopPair.Homotopy ψ (h.negativeDiscRescale hn hfs hdim g F₀ F'' hε hT hTH ≫
      h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F'' hε hΘc hΘf)) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
  let := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let ρ := h.negativeNormalGauge hn g₀ F₀ ε
  let D := h.negativeDiscBundle hn P g₀ ε
  let φ := h.negativeDiscRescale hn hfs hdim g F₀ F'' hε hT hTH ≫
    h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F'' hε hΘc hΘf
  have hι := isEmbedding_totalSpace_subbundle P F₀ (h.negativeNormalSpace hn g₀)
  -- The vectors of the gauge disc bundle, as vectors of `D`.
  let ι : C(gaugeDiscBundle ρ, D) :=
    ⟨fun v ↦ ⟨⟨v.val.proj, v.val.snd⟩,
        (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property⟩,
      (hι.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hHle (t : unitInterval) (v : gaugeDiscBundle ρ) : f (H (t, ι v)) ≤ c + ε := by
    have h₁ : f (H (t, ι v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd :=
      hHf t (ι v)
    have h₂ := h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g₀
      v.val.snd.property
    linarith
  -- The homotopy `H`, read on the gauge disc bundle with values in `{f ≤ c + ε}`.
  let F : ContinuousMap.Homotopy (TopPair.Hom.fst ψ).hom (TopPair.Hom.fst φ).hom :=
    { toFun := fun p ↦ ⟨H (p.1, ι p.2), hHle p.1 p.2⟩
      continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
        (ι.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun v ↦ Subtype.ext ((hH₀ (ι v)).trans (hψ v).symm)
      map_one_left := fun v ↦ Subtype.ext ((hH₁ (ι v)).trans
        ((congrArg Θ
          (h.negativeDiscRescale_fst_apply hn hfs hdim g F₀ F'' hε hT hTH v).symm).trans
          (IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ hε hΘc hΘf
            _).symm)) }
  -- Along it the sphere bundle stays in `{f ≤ c - ε}`, where `-½ Hessₛ (v, v) = ε`.
  have hhom := TopPair.ofInclusionHomotopy (hst := gaugeSphereBundle_subset_gaugeDiscBundle ρ)
      (hst' := sublevel_mono f (by linarith : c - ε ≤ c + ε)) F fun t v hv ↦ by
    have hS := h.neg_half_normalHessian_eq_of_mem_gaugeSphereBundle hn hε hv
    have h₁ : f (H (t, ι v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd :=
      hHf t (ι v)
    -- The goal is membership of `F (t, v)` in the sublevel `{x | f x ≤ c - ε}`, an applied
    -- set-builder whose element is the value `⟨H (t, ι v), _⟩` of the structure `F`; `change`
    -- unfolds both, which `Set.mem_ofPred_eq` alone does not, so that `linarith` sees `h₁`.
    change f (H (t, ι v)) ≤ c - ε
    linarith
  exact ⟨by convert hhom using 1 <;>
    exact TopPair.hom_ext_of_fst _ (TopPair.ofInclusionMap_fst _ _).symm⟩

/-- *On the Thom pair, the rescaling of a fibrewise linear map is homotopic to its negative block.*
Let {lean}`L` be a fibrewise linear map of the normal bundle, continuous on the total space and not
raising the normal Hessian on the negative disc bundle $`D_{\varepsilon}` for a fibre metric
{lean}`g₀`, and let {lean}`A` be a continuous family of isomorphisms $`\nu^-_{g_0} \simeq \nu^-_g`
onto the negative normal spaces of a smooth fibre metric {lean}`g` with $`A v = P^- (L v)`, the
projection being that of {lean}`g`. Then the inclusion $`j_0` of the disc-sphere pair of the gauge
for {lean}`g₀` into the Thom pair of $`\nu^-_{g_0}`, followed by the map of Thom pairs of {lean}`A`,
is homotopic as a map of pairs to the rescaled negative component of {lean}`L`
({name}`negativeDiscRescale`) followed by the inclusion $`j` for {lean}`g`: at every vector of the
sphere bundle, the rescaled vector is a positive multiple of the image under {lean}`A`. -/
private theorem nonempty_homotopy_gaugeDiscSpherePairMap_comp_thomPairMapOfFiberwise
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    {g₀ : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g.toRiemannianMetric))
    (F₀ : Type*) {ε : ℝ} (hε : 0 < ε)
    {L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn}
    (hLc : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hTH : ∀ v ∈ h.negativeDiscBundle hn P g₀ ε,
        h.normalHessian hn v.proj (L v.proj v.snd) (L v.proj v.snd) ≤
          h.normalHessian hn v.proj v.snd v.snd)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g₀ s ≃L[ℝ] h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hAc : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
      letI := subbundleTopology P (F' := κ → ℝ)
        (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace F₀ (fun s ↦ h.negativeNormalSpace hn g₀ s) ↦
        TotalSpace.mk' (κ → ℝ)
          (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) v.proj (A v.proj v.snd))
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s (v : h.negativeNormalSpace hn g₀ s), (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v))
    (hρ₀ : letI := i.normalSpaceFiberBundle hn hdim
      letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
      IsFiberGauge (h.negativeNormalGauge hn g₀ F₀ ε))
    (hρ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    Nonempty (TopPair.Homotopy
      (gaugeDiscSpherePairMap hρ₀ ≫ thomPairMapOfFiberwise (g := ContinuousMap.id S) hAc)
      (h.negativeDiscRescale hn hfs hdim g F₀ (κ → ℝ) hε
        (T := fun v ↦ TotalSpace.mk' P v.proj (L v.proj v.snd)) hLc.continuousOn hTH ≫
          gaugeDiscSpherePairMap hρ)) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F₀) (h.negativeNormalSpace hn g₀)
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have := hV.vectorBundle
  let Pm := h.negativeNormalProjection hn g.toRiemannianMetric
  let D := gaugeDiscBundle (h.negativeNormalGauge hn g₀ F₀ ε)
  refine ⟨thomPairSmulHomotopy
    (b := fun v : D ↦ v.val.proj) (s := fun v : D ↦ A v.val.proj v.val.snd)
    (c := fun v : D ↦ √(h.normalHessian hn v.val.proj v.val.snd v.val.snd /
      h.normalHessian hn v.val.proj (Pm v.val.proj (L v.val.proj v.val.snd))
        (Pm v.val.proj (L v.val.proj v.val.snd)))) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)⟩
  · rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    exact (congrArg (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id S) _))
      (gaugeDiscSpherePairMap_fst_apply hρ₀ x)).trans
        (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id S) _ _)
  · rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    refine (gaugeDiscSpherePairMap_fst_apply hρ _).trans ?_
    have := h.negativeDiscRescale_fst_apply hn hfs hdim g F₀ (κ → ℝ) hε hLc.continuousOn hTH x
    rw [negativeComponentRescale_def] at this
    refine injective_totalSpace_subbundle P (κ → ℝ) _ (this.trans ?_)
    simp [Pm, hA, TotalSpace.mk']
  -- On the sphere bundle `Hessₛ (v, v) = -2ε < 0`, and `P⁻ (L v) = A v` is a nonzero negative
  -- normal vector, so `Hessₛ (P⁻ (L v), P⁻ (L v)) < 0` too.
  · have hS := h.neg_half_normalHessian_eq_of_mem_gaugeSphereBundle hn hε x.property
    have hq : h.normalHessian hn x.val.proj x.val.snd x.val.snd < 0 := by linarith
    have hv0 : x.val.snd ≠ 0 := fun h0 ↦ by simp [h0] at hq
    have hp := h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g.toRiemannianMetric
      (A x.val.proj x.val.snd).property fun h0 ↦ hv0 ((A x.val.proj).map_eq_zero_iff.1
        (Subtype.ext h0))
    rw [hA] at hp
    exact Real.sqrt_pos.2 (div_pos_of_neg_of_neg hq hp)

/-- *Composing a Morse–Bott normal form with a fibrewise linear map changes its characteristic map
on homology by the negative block.* Let {lean}`i` be a compact nondegenerate critical submanifold of
a smooth function {lean}`f` on a boundaryless manifold, with a smooth fibre metric {lean}`g` on its
normal bundle, whose negative normal spaces have continuous local frames indexed by a finite type
{lean}`κ`, so that they form a vector bundle $`\nu^-` of rank $`|\kappa|`. Let {lean}`Θ` be a map
from the total space of the normal bundle to {lean}`M`, continuous on an open neighbourhood
{lean}`O` of the zero section, with $`f(\Theta(x)) = c + \tfrac{1}{2} \operatorname{Hess}_s(x, x)`
on {lean}`O`. Let {lean}`L` be a fibrewise linear map of the normal bundle, continuous on the total
space, with $`\operatorname{Hess}_s(L(v), L(v)) = \operatorname{Hess}_s(v, v)` for the negative
normal vectors $`v`, and let $`A` be its negative block
({name}`negativeBlockContinuousLinearEquiv`), a fibrewise automorphism of $`\nu^-`.

Then there is a $`\delta > 0` such that {lean}`Θ` and $`\Theta \circ L` are defined on the negative
disc bundle $`D_{\delta}`, with values of $`\Theta \circ L` taken on {lean}`O`, and for every
$`0 < \varepsilon \le \delta` the characteristic maps
$`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
of $`\Theta \circ L` and of {lean}`Θ` ({name}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`),
read on the disc-sphere pair of the gauge of size $`\varepsilon` of $`\nu^-`, satisfy

$`(\psi_{\Theta \circ L})_* = j_* \gg A_* \gg j_*^{-1} \gg (\psi_{\Theta})_*`

on relative singular homology, with coefficients in any abelian category with coproducts, in every
degree. Here $`j : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` is the
inclusion into the Thom pair ({name}`TauCeti.gaugeDiscSpherePairMap`), an isomorphism on homology
({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`), and $`A_*` is induced by the map
of Thom pairs of $`A` ({name}`TauCeti.thomPairMapOfFiberwise`). The conditions under which these
maps are defined are taken as arguments, and any proofs of them may be supplied: the continuity and
normal-form conditions of the characteristic maps follow from those on $`D_{\delta}`, and the gauge
is a fibre gauge ({name}`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`). -/
theorem exists_singularHomologyMap_negativeDiscCharacteristicMap_comp_eq [T2Space S]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn}
    (hLc : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLH : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) = h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O ∧
      (∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric δ,
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj
          (L v.proj v.snd) ∈ O) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘf' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘLc : ContinuousOn
          (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
            Θ (TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj
              (L v.proj v.snd))) (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘLf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ (TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) x.proj
            (L x.proj x.snd))) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε))
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
        letI := hV.fiberBundle
        haveI := Fintype.ofFinite κ
        haveI := hV.vectorBundle
        haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
        TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘLc hΘLf) R n =
          TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
            TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S)
              (h.continuous_negativeBlockContinuousLinearEquiv hn (fun s ↦ hfs (i s)) hdim g hLc
                (fun s v hv hv0 ↦ (hLH s v hv).trans_lt
                  (h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn _ hv hv0))
                (κ → ℝ))) R n ≫
              inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n) ≫
                TopPair.singularHomologyMap
                  (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘc hΘf')
                  R n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn :=
    fun v ↦ TotalSpace.mk' P v.proj (L v.proj v.snd)
  -- `T` fixes the zero section and preserves the normal Hessian of negative normal vectors.
  have hTz (s : S) : (T (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s)).snd = 0 := by
    simp only [T, zeroSection, TotalSpace.mk']
    exact map_zero (L s)
  obtain ⟨δ, hδ, hδW, hH⟩ := h.exists_homotopy_comp_negativeComponentRescale hn hfs hdim g hO hzO
    hΘ hΘf (hO.inter (hO.preimage hLc)) (fun s ↦ ⟨hzO s, by
      rw [mem_preimage]
      convert hzO s using 1
      exact congrArg (TotalSpace.mk s) (hTz s)⟩) hLc.continuousOn hTz
    fun v _ hv ↦ (hLH v.proj v.snd hv).le
  refine ⟨δ, hδ, fun v hv ↦ (hδW hv).1, fun v hv ↦ (hδW hv).2,
    fun ε hε hεδ hΘc hΘf' hΘLc hΘLf hρ C _ _ _ R n ↦ ?_⟩
  obtain ⟨H, hH₀, hH₁, hHf⟩ := hH ε hεδ
  have hTH (v) (hv : v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε) :
      h.normalHessian hn v.proj (L v.proj v.snd) (L v.proj v.snd) ≤
        h.normalHessian hn v.proj v.snd v.snd :=
    (hLH v.proj v.snd
      (IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv)).le
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have := hV.vectorBundle
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
  -- `ψ_{Θ ∘ L}` is homotopic to `σ ≫ ψ_Θ`, and `j ≫ A` to `σ ≫ j`, for the rescaling `σ`.
  obtain ⟨G₁⟩ := h.nonempty_homotopy_negativeDiscRescale_comp hn hfs hdim g (κ → ℝ)
    (κ → ℝ) hε (T := T) hLc.continuousOn hTH hΘc hΘf' _
    (IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ hε hΘLc hΘLf)
    H hH₀ hH₁ hHf
  obtain ⟨G₂⟩ := h.nonempty_homotopy_gaugeDiscSpherePairMap_comp_thomPairMapOfFiberwise hn hfs
    hdim g hV (κ → ℝ) hε hLc hTH _ (coe_negativeBlockContinuousLinearEquiv_apply hn _) hρ hρ
  have h₂ := G₂.congr_singularHomologyMap R n
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at h₂
  rw [G₁.congr_singularHomologyMap R n, TopPair.singularHomologyMap_comp, reassoc_of% h₂,
    IsIso.hom_inv_id_assoc]


/-- *The homotopies comparing the characteristic maps of a normal form for two fibre metrics.* Under
the hypotheses of
{forward}`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv`,
there is a $`\delta > 0` such that the negative disc bundles $`D_{\delta}` for {lean}`g` and for
{lean}`g'` lie in {lean}`O`, and for every $`0 < \varepsilon \le \delta` there is a map of pairs
$`\sigma : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (D'_{\varepsilon}, S'_{\varepsilon})`
from the disc-sphere pair of the gauge of size $`\varepsilon` for {lean}`g` to that for {lean}`g'`
such that the characteristic map $`\psi_g` is homotopic to $`\sigma \gg \psi_{g'}`, and $`j \gg B`
is homotopic to $`\sigma \gg j'`, where $`j` and $`j'` are the inclusions into the Thom pairs and
$`B : \nu^-_g \simeq \nu^-_{g'}` is {name}`negativeNormalSpaceEquiv`. The map $`\sigma` is the
rescaled negative component for {lean}`g'` ({name}`negativeDiscRescale`). -/
private theorem exists_homotopy_negativeDiscCharacteristicMap_negativeNormalSpaceEquiv
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type*} [Finite κ]
    (hV' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g'.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O ∧
      h.negativeDiscBundle hn P g'.toRiemannianMetric δ ⊆ O ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘc' : ContinuousOn Θ (h.negativeDiscBundle hn P g'.toRiemannianMetric ε))
        (hΘf' : ∀ x ∈ h.negativeDiscBundle hn P g'.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε))
        (hρ' : IsFiberGauge (h.negativeNormalGauge hn g'.toRiemannianMetric (κ → ℝ) ε)),
        letI := hV'.fiberBundle
        haveI := Fintype.ofFinite κ
        haveI := hV'.vectorBundle
        haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
        haveI : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
        ∃ σ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε) ⟶
            gaugeDiscSpherePair (h.negativeNormalGauge hn g'.toRiemannianMetric (κ → ℝ) ε),
          Nonempty (TopPair.Homotopy
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘc hΘf)
            (σ ≫ h.negativeDiscCharacteristicMap hn g'.toRiemannianMetric (κ → ℝ) hε hΘc'
              hΘf')) ∧
          Nonempty (TopPair.Homotopy
            (gaugeDiscSpherePairMap hρ ≫ thomPairMapOfFiberwise (g := ContinuousMap.id S)
              (φ := fun s ↦ (h.negativeNormalSpaceEquiv hn g.toRiemannianMetric
                g'.toRiemannianMetric s).toContinuousLinearEquiv)
              (h.continuous_negativeNormalSpaceEquiv_of_hasLocalSubbundleFrames hn hfs hdim g g'
                hV' _))
            (σ ≫ gaugeDiscSpherePairMap hρ')) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  -- The identity of the normal bundle, as a fibrewise linear map.
  let L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn :=
    fun _ ↦ ContinuousLinearMap.id ℝ _
  let T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn :=
    fun v ↦ TotalSpace.mk' P v.proj (L v.proj v.snd)
  have hL : ∀ s v, L s v = v := fun _ _ ↦ ContinuousLinearMap.id_apply _
  have hT : ∀ v, T v = v := fun v ↦ by simp [T, hL]
  have hLc : Continuous T := continuous_id.congr fun v ↦ (hT v).symm
  -- Deform `Θ` on `D_ε` for `g` to `Θ` composed with the rescaled negative component for `g'`.
  obtain ⟨δ₁, hδ₁, hδ₁O, hH⟩ := h.exists_homotopy_comp_negativeComponentRescale hn hfs hdim
    (g₀ := g) g' hO hzO hΘ hΘf hO hzO hLc.continuousOn (fun s ↦ map_zero (L s))
    fun v _ _ ↦ by rw [hT]
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g' hO hzO
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (h.negativeDiscBundle_mono hn P g.toRiemannianMetric (min_le_left _ _)).trans hδ₁O,
    (h.negativeDiscBundle_mono hn P g'.toRiemannianMetric (min_le_right _ _)).trans hδ₂O,
    fun ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ' ↦ ?_⟩
  obtain ⟨H, hH₀, hH₁, hHf⟩ := hH ε (hεδ.trans (min_le_left _ _))
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
  let := hV'.fiberBundle
  have := Fintype.ofFinite κ
  have := hV'.vectorBundle
  exact ⟨_, h.nonempty_homotopy_negativeDiscRescale_comp hn hfs hdim g' (κ → ℝ) (κ → ℝ)
      hε (T := T) hLc.continuousOn (fun v _ ↦ by rw [hT]) hΘc' hΘf' _
      (IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ hε hΘc hΘf₁)
      H hH₀ hH₁ hHf,
    h.nonempty_homotopy_gaugeDiscSpherePairMap_comp_thomPairMapOfFiberwise hn hfs hdim g' hV'
      (κ → ℝ) hε hLc (fun v _ ↦ by rw [hL]) _
      (fun s v ↦ h.coe_negativeNormalSpaceEquiv_apply hn _ _ v) hρ hρ'⟩

/-- *Changing the fibre metric changes the characteristic map of a Morse–Bott normal form on
homology by the identification of the negative normal bundles.* Let {lean}`i` be a compact
nondegenerate critical submanifold of a smooth function {lean}`f` on a boundaryless manifold, and
let {lean}`g` and {lean}`g'` be two smooth fibre metrics on its normal bundle, whose negative normal
bundles $`\nu^-_g` and $`\nu^-_{g'}` are vector bundles of rank $`r`: the negative normal spaces of
{lean}`g'` have continuous local frames indexed by a finite type {lean}`κ` with $`r` elements, so
$`r` is the Morse index along {lean}`i`, and both negative normal bundles are read with the model
fibre $`\kappa \to \mathbb{R}`. Let {lean}`Θ` be a map from the total space of the normal bundle to
{lean}`M`, continuous on an open neighbourhood {lean}`O` of the zero section, with
$`f(\Theta(x)) = c + \tfrac{1}{2} \operatorname{Hess}_s(x, x)` on {lean}`O`; this normal form does
not involve the fibre metric. Let $`B : \nu^-_g \simeq \nu^-_{g'}` be the projection onto
$`\nu^-_{g'}` along the positive normal bundle of {lean}`g'` ({name}`negativeNormalSpaceEquiv`).

Then there is a $`\delta > 0` such that the negative disc bundles $`D_{\delta}` for {lean}`g` and
for {lean}`g'` lie in {lean}`O`, and for every $`0 < \varepsilon \le \delta` the characteristic maps
$`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
of {lean}`Θ` for {lean}`g` and for {lean}`g'`
({name}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), read on the disc-sphere pairs of the
gauges of size $`\varepsilon`, satisfy

$`(\psi_g)_* = j_* \gg B_* \gg j'^{-1}_* \gg (\psi_{g'})_*`

on relative singular homology, with coefficients in any abelian category with coproducts, in every
degree. Here $`j : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-_g, (\nu^-_g)_0)` and
$`j'` are the inclusions of the disc-sphere pairs into the Thom pairs
({name}`TauCeti.gaugeDiscSpherePairMap`), $`j'` an isomorphism on homology
({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`), and $`B_*` is induced by the map
of Thom pairs of $`B` ({name}`TauCeti.thomPairMapOfFiberwise`), which is continuous on the total
spaces ({name}`continuous_negativeNormalSpaceEquiv`). So on homology the attachment of the negative
disc bundle across the level does not depend on the fibre metric, up to the action of $`B` on the
Thom pairs. The conditions under which the maps are defined are taken as arguments, and any proofs
of them may be supplied: the continuity and normal-form conditions of the characteristic maps follow
from those on $`D_{\delta}`, and the gauges are fibre gauges
({name}`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`). -/
theorem exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type*} [Finite κ]
    (hV' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g'.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O ∧
      h.negativeDiscBundle hn P g'.toRiemannianMetric δ ⊆ O ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘc' : ContinuousOn Θ (h.negativeDiscBundle hn P g'.toRiemannianMetric ε))
        (hΘf' : ∀ x ∈ h.negativeDiscBundle hn P g'.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε))
        (hρ' : IsFiberGauge (h.negativeNormalGauge hn g'.toRiemannianMetric (κ → ℝ) ε))
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
        letI := hV'.fiberBundle
        haveI := Fintype.ofFinite κ
        haveI := hV'.vectorBundle
        haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ' R n
        haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
        haveI : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
        TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘc hΘf) R n =
          TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
            TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S)
              (φ := fun s ↦ (h.negativeNormalSpaceEquiv hn g.toRiemannianMetric
                g'.toRiemannianMetric s).toContinuousLinearEquiv)
              (h.continuous_negativeNormalSpaceEquiv_of_hasLocalSubbundleFrames hn hfs hdim g g'
                hV' _)) R n ≫
              inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ') R n) ≫
                TopPair.singularHomologyMap
                  (h.negativeDiscCharacteristicMap hn g'.toRiemannianMetric (κ → ℝ) hε hΘc'
                    hΘf') R n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨δ, hδ, hδO, hδO', hmain⟩ :=
    h.exists_homotopy_negativeDiscCharacteristicMap_negativeNormalSpaceEquiv hn hfs hdim g g' hV'
      hO hzO hΘ hΘf
  refine ⟨δ, hδ, hδO, hδO', fun ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ' C _ _ _ R n ↦ ?_⟩
  obtain ⟨σ, ⟨G₁⟩, ⟨G₂⟩⟩ := hmain ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ'
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
  let := hV'.fiberBundle
  have := Fintype.ofFinite κ
  have := hV'.vectorBundle
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ' R n
  have h₂ := G₂.congr_singularHomologyMap R n
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at h₂
  rw [G₁.congr_singularHomologyMap R n, TopPair.singularHomologyMap_comp, reassoc_of% h₂,
    IsIso.hom_inv_id_assoc]

/-- *Changing the fibre metric changes the characteristic map of a Morse–Bott normal form on
cohomology by the identification of the negative normal bundles.* Under the hypotheses of
{name}`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv`, there
is a $`\delta > 0` such that the negative disc bundles $`D_{\delta}` for {lean}`g` and for
{lean}`g'` lie in {lean}`O`, and for every $`0 < \varepsilon \le \delta` the characteristic maps
$`\psi_g` and $`\psi_{g'}` of {lean}`Θ` for the two metrics satisfy

$`(\psi_g)^* = (\psi_{g'})^* \gg (j'^*)^{-1} \gg B^* \gg j^*`

on relative singular cohomology, with coefficients in any abelian category with coproducts, in every
degree. Here $`j` and $`j'` are the inclusions of the disc-sphere pairs of the gauges of size
$`\varepsilon` into the Thom pairs of $`\nu^-_g` and $`\nu^-_{g'}`, $`j'^*` an isomorphism
({name}`TauCeti.isIso_singularCohomologyMap_gaugeDiscSpherePairMap`), and $`B^*` is induced by the
map of Thom pairs of $`B : \nu^-_g \simeq \nu^-_{g'}` ({name}`negativeNormalSpaceEquiv`). So on
cohomology, too, the attachment of the negative disc bundle across the level does not depend on the
fibre metric, up to the action of $`B` on the Thom pairs. -/
theorem exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type*} [Finite κ]
    (hV' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g'.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O ∧
      h.negativeDiscBundle hn P g'.toRiemannianMetric δ ⊆ O ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘc' : ContinuousOn Θ (h.negativeDiscBundle hn P g'.toRiemannianMetric ε))
        (hΘf' : ∀ x ∈ h.negativeDiscBundle hn P g'.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε))
        (hρ' : IsFiberGauge (h.negativeNormalGauge hn g'.toRiemannianMetric (κ → ℝ) ε))
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*)
        [Ring K] [Linear K C] (N : C) (k : ℕ),
        letI := hV'.fiberBundle
        haveI := Fintype.ofFinite κ
        haveI := hV'.vectorBundle
        haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ' R K N k
        haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
        haveI : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
        TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘc hΘf) k =
          TopPair.singularCohomologyMap
              (h.negativeDiscCharacteristicMap hn g'.toRiemannianMetric (κ → ℝ) hε hΘc'
                hΘf') k ≫
            inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
              (gaugeDiscSpherePairMap hρ') k) ≫
              TopPair.singularCohomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S)
                (φ := fun s ↦ (h.negativeNormalSpaceEquiv hn g.toRiemannianMetric
                  g'.toRiemannianMetric s).toContinuousLinearEquiv)
                (h.continuous_negativeNormalSpaceEquiv_of_hasLocalSubbundleFrames hn hfs hdim g g'
                  hV' _)) k ≫
                TopPair.singularCohomologyMap (gaugeDiscSpherePairMap hρ) k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨δ, hδ, hδO, hδO', hmain⟩ :=
    h.exists_homotopy_negativeDiscCharacteristicMap_negativeNormalSpaceEquiv hn hfs hdim g g' hV'
      hO hzO hΘ hΘf
  refine ⟨δ, hδ, hδO, hδO', fun ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ' C _ _ _ R K _ _ N k ↦ ?_⟩
  obtain ⟨σ, ⟨G₁⟩, ⟨G₂⟩⟩ := hmain ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ'
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
  let := hV'.fiberBundle
  have := Fintype.ofFinite κ
  have := hV'.vectorBundle
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ' R K N k
  -- `B^* ≫ j^* = j'^* ≫ σ^*` and `(ψ_g)^* = (ψ_{g'})^* ≫ σ^*`.
  have h₂ := G₂.congr_singularCohomologyMap R K N k
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp] at h₂
  rw [G₁.congr_singularCohomologyMap R K N k, TopPair.singularCohomologyMap_comp, h₂,
    IsIso.inv_hom_id_assoc]

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
