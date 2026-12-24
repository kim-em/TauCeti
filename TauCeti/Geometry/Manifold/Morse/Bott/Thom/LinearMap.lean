/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import TauCeti.Geometry.Manifold.Morse.Bott.NegativeDisc
import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Automorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# A Morse–Bott normal form composed with a fibrewise linear map, across a level

Let $`i : S \to M` be a compact Morse–Bott submanifold of a smooth function $`f`, with a smooth
fibre metric $`g` on its normal bundle $`\nu`, negative normal bundle $`\nu^-` of rank $`r`, normal
Hessian $`\operatorname{Hess}_s` and projection $`P^-` onto $`\nu^-` along the positive normal
bundle. Let $`\Theta` be a Morse–Bott normal form of $`f` along $`i`, continuous on an open
neighbourhood $`O` of the zero section with
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` on $`O`. For $`\varepsilon > 0` its
characteristic map
$`\chi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`) attaches the
negative disc bundle $`D_{\varepsilon}` across the level $`c`, read on the disc-sphere pair of the
gauge $`\sqrt{-\tfrac{1}{2} \operatorname{Hess}_s(v, v) / \varepsilon}` of $`\nu^-`.

When two normal forms $`\Theta_0` and $`\Theta_1` of the same submanifold are compared, as Milnor
compares the cells attached by two Morse charts, the attaching map of $`\Theta_1` is first deformed
to $`\Theta_0 \circ L` for a continuous fibrewise linear map $`L` of $`\nu` which does not raise the
normal Hessian on $`\nu^-`, such as the linearization of $`\Theta_0^{-1} \circ \Theta_1` along the
fibres. This file computes the map that $`\Theta_0 \circ L` induces on homology across the level.
Let $`A` be a fibrewise continuous linear automorphism of $`\nu^-`, continuous on the total space,
with $`A v = P^- (L v)` on $`\nu^-`; the negative block of $`L` is one
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv`
and
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.continuous_negativeBlockContinuousLinearEquiv`,
in {module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock`). Unqualified names here
are in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`. For all
small $`\varepsilon > 0`, every map of pairs
$`\psi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
given by $`v \mapsto \Theta(L(v))` induces

$`\psi_* = \iota_* \gg A_* \gg \iota_*^{-1} \gg \chi_*`

on relative singular homology, where
$`\iota : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` is the inclusion of
the disc-sphere pair into the Thom pair ({name}`TauCeti.gaugeDiscSpherePairMap`) and $`A_*` is the
map of Thom pairs of $`A` ({name}`TauCeti.thomPairMapOfFiberwise`)
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap)}`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`),
and dually in cohomology
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap)}`exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap`).
So the effect of $`L` on the homology across the level is the effect of its negative block on the
homology of the Thom pair of $`\nu^-`, which the Thom isomorphism computes. In particular no
compactness of the band is needed and $`\chi` need not be an isomorphism.

Over every commutative ring $`K`, $`\mathbb{Z}` included, and with no orientation of $`\nu^-`, the
twisted Thom isomorphism computes $`A_*` from the signs of the determinants of the $`A(s)`
({name}`TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_id_of_det_pos`,
{name}`TauCeti.singularHomologyMap_thomPairMapOfFiberwise_eq_neg_id_of_det_neg`). So
$`\psi_* = \chi_*` when every $`A(s)` preserves orientation
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_negativeDiscCharacteristicMap_of_det_pos)}`exists_singularHomologyMap_eq_negativeDiscCharacteristicMap_of_det_pos`),
$`\psi_* = -\chi_*` when every $`A(s)` reverses it
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_neg_negativeDiscCharacteristicMap_of_det_neg)}`exists_singularHomologyMap_eq_neg_negativeDiscCharacteristicMap_of_det_neg`),
and over a preconnected $`S` one of the two holds
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_units_smul_negativeDiscCharacteristicMap)}`exists_singularHomologyMap_eq_units_smul_negativeDiscCharacteristicMap`).
Once the attaching map of a second normal form $`\Theta_1` is deformed to that of
$`\Theta_0 \circ L`, this says that $`\Theta_0` and $`\Theta_1` induce the same map on homology
across the level, or opposite ones, over a connected critical submanifold.

The proof composes two deformations. On the manifold, the positive component of $`L(v)` is
contracted and its negative component rescaled to the normal Hessian of $`v`
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_homotopy_comp_negativeComponentRescale)}`exists_homotopy_comp_negativeComponentRescale`),
which deforms $`\psi` to $`\chi` precomposed with the self-map $`\sigma` of
$`(D_{\varepsilon}, S_{\varepsilon})` sending $`v` to the rescaled negative component
$`\sqrt{\operatorname{Hess}_s(v, v) / \operatorname{Hess}_s(A(v), A(v))} \cdot A(v)`
({name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeComponentRescale`). In
the Thom pair $`(\nu^-, \nu^-_0)`, $`\sigma v` is a positive multiple of $`A(v)` over
$`S_{\varepsilon}`, so $`\sigma` acts on homology as $`A` acts on the Thom pair
({name}`TauCeti.gaugeDiscSpherePair_singularHomologyMap_eq_of_pos_smul`).

## Main results

In the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap)}`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`:
  $`\Theta \circ L` induces $`\iota_* \gg A_* \gg \iota_*^{-1} \gg \chi_*` on relative singular
  homology across the level.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap)}`exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap`:
  $`\Theta \circ L` induces $`\chi^* \gg (\iota^*)^{-1} \gg A^* \gg \iota^*` on relative singular
  cohomology across the level.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_negativeDiscCharacteristicMap_of_det_pos)}`exists_singularHomologyMap_eq_negativeDiscCharacteristicMap_of_det_pos`,
  {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_neg_negativeDiscCharacteristicMap_of_det_neg)}`exists_singularHomologyMap_eq_neg_negativeDiscCharacteristicMap_of_det_neg`:
  with coefficients in a commutative ring, $`\Theta \circ L` induces $`\chi_*` or $`-\chi_*` across
  the level when the negative block of $`L` preserves or reverses the orientations of the fibres of
  $`\nu^-`.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_singularHomologyMap_eq_units_smul_negativeDiscCharacteristicMap)}`exists_singularHomologyMap_eq_units_smul_negativeDiscCharacteristicMap`:
  over a preconnected critical submanifold, $`\Theta \circ L` induces $`\pm\chi_*` across the level.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module Set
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

/-- The self-map of the disc-sphere pair of the gauge of size {lean}`ε` of the negative normal
bundle which sends $`v` to the rescaled negative component of $`L(v)`,
$`\sqrt{\operatorname{Hess}_s(v, v) / \operatorname{Hess}_s(P^-(L(v)), P^-(L(v)))} \cdot P^-(L(v))`,
for a continuous fibrewise linear map {lean}`L` of the normal bundle which does not raise the normal
Hessian on the negative normal spaces. -/
private def negativeRescalePairMap (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ⟶
      gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let T := fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
    TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd)
  let R := h.negativeComponentRescale hn g.toRiemannianMetric T
  let D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  have hTD (v) (hv : v ∈ D) := hLQ v.proj v.snd
    (IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv)
  have hRc : ContinuousOn R D := h.continuousOn_negativeComponentRescale hn hfs hdim g
    hL.continuousOn fun v hv ↦
      ⟨h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g.toRiemannianMetric
        (IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv), hTD v hv⟩
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ D :=
    (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  -- The rescaled negative component, as a vector of the negative normal bundle.
  let σ := fun v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ↦
    (⟨(R ⟨v.val.proj, v.val.snd⟩).proj, ⟨(R ⟨v.val.proj, v.val.snd⟩).snd,
      h.negativeComponentRescale_snd_mem hn _ T _⟩⟩ :
        TotalSpace F' fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
  have hσ : Continuous σ := (isEmbedding_totalSpace_subbundle P F' _).continuous_iff.2
    (hRc.comp_continuous ((isEmbedding_totalSpace_subbundle P F' _).continuous.comp
      continuous_subtypeVal) hD)
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨σ v, (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).2
        (h.mapsTo_negativeComponentRescale_negativeDiscBundle hn _ T hTD (hD v))⟩,
      hσ.subtype_mk _⟩
    fun _ hv ↦ (IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).2
      (h.mapsTo_negativeComponentRescale_negativeSphereBundle hn _ T
        (fun w hw ↦ hTD w (h.negativeSphereBundle_subset_negativeDiscBundle hn P _ ε hw))
        ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).1 hv))

/-- The rescaled negative component of {lean}`L`, read through {name}`negativeRescalePairMap` as a
normal vector. -/
private theorem negativeRescalePairMap_fst_apply (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
      (⟨(TopPair.Hom.fst (negativeRescalePairMap hn h hfs hdim g F' L hL hLQ hε) v).val.proj,
          (TopPair.Hom.fst (negativeRescalePairMap hn h hfs hdim g F' L hL hLQ hε) v).val.snd⟩ :
          TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) =
        h.negativeComponentRescale hn g.toRiemannianMetric
          (fun w ↦ TotalSpace.mk' P w.proj (L w.proj w.snd)) ⟨v.val.proj, v.val.snd⟩ :=
  -- The `rfl` unfolds the `let`s in the body of `negativeRescalePairMap` and uses eta for
  -- `TotalSpace` and for the subtype of the negative normal space.
  fun _ ↦ by rw [negativeRescalePairMap, TopPair.ofInclusionMap_fst_apply]; rfl

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- A homotopy {lean}`H` on the disc bundle of the gauge of size {lean}`ε` along which
$`f(H(t, v)) \le c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` is a homotopy of maps of pairs into
$`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`: the normal Hessian is nonpositive on the
negative normal spaces and equals $`-2\varepsilon` on the sphere bundle. -/
private theorem nonempty_homotopy_of_le_normalHessian (h : i.IsCriticalSubmanifold f)
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*) {c ε : ℝ}
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ {φ₀ φ₁ : gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
        sublevelPair f (a := c - ε) (b := c + ε) (by linarith)}
      (H : C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε), M)),
      (∀ v, (TopPair.Hom.fst φ₀ v).val = H (0, v)) → (∀ v, (TopPair.Hom.fst φ₁ v).val = H (1, v)) →
      (∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd) →
      Nonempty (TopPair.Homotopy φ₀ φ₁) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro φ₀ φ₁ H hH₀ hH₁ hHf
  let ρ := h.negativeNormalGauge hn g F' ε
  -- `H` stays in `{f ≤ c + ε}`, since the normal Hessian is nonpositive on `ν⁻`.
  have hHc (t : unitInterval) (v : gaugeDiscBundle ρ) : f (H (t, v)) ≤ c + ε := (hHf t v).trans (by
    linarith [h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g v.val.snd.property])
  let G : C(unitInterval × gaugeDiscBundle ρ, {y | f y ≤ c + ε}) :=
    ⟨fun p ↦ ⟨H p, hHc p.1 p.2⟩, H.continuous.subtype_mk _⟩
  let F : ContinuousMap.Homotopy (G.comp ⟨fun v ↦ (0, v), by fun_prop⟩)
      (G.comp ⟨fun v ↦ (1, v), by fun_prop⟩) :=
    { toContinuousMap := G
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  -- On the sphere bundle `-½ Hessₛ (v, v) = ε`, so `H` stays in `{f ≤ c - ε}`.
  have hF (τ : unitInterval) (x : gaugeDiscBundle ρ) (hx : x.val ∈ gaugeSphereBundle ρ) :
      (F (τ, x) : M) ∈ {y | f y ≤ c - ε} := by
    have hx' := ((IsCriticalSubmanifold.mem_negativeSphereBundle hn).1
      ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge (P := P) hn hε).1 hx)).2
    exact (hHf τ x).trans (by linarith)
  -- `φ₀` and `φ₁` are the ends of the homotopy `F`.
  have hend (t : unitInterval) {φ : gaugeDiscSpherePair ρ ⟶
      sublevelPair f (a := c - ε) (b := c + ε) (by linarith)}
      (hφ : ∀ v, (TopPair.Hom.fst φ v).val = H (t, v)) :
      φ = TopPair.ofInclusionMap (X := TopCat.of (TotalSpace F' _)) (Y := TopCat.of M)
        (gaugeSphereBundle_subset_gaugeDiscBundle ρ) (sublevel_mono f (by linarith : c - ε ≤ c + ε))
        (G.comp ⟨fun v ↦ (t, v), by fun_prop⟩) fun x hx ↦ hF t x hx := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.ofInclusionMap_fst]
    exact TopCat.ext fun v ↦ Subtype.ext (hφ v)
  rw [hend 0 hH₀, hend 1 hH₁]
  exact ⟨TopPair.ofInclusionHomotopy F hF⟩

/-- *Deforming $`\Theta \circ L` to the characteristic map of {lean}`Θ` after a self-map of the
disc-sphere pair.* For all small $`\varepsilon > 0`, every map of pairs
$`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
given by $`v \mapsto \Theta(L(v))` is homotopic to the characteristic map of {lean}`Θ` precomposed
with {name}`negativeRescalePairMap`. -/
private theorem exists_homotopy_negativeRescalePairMap [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        Nonempty (TopPair.Homotopy ψ (negativeRescalePairMap hn h hfs hdim g F' L hL hLQ hε ≫
          h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε
            (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
            fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx))) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  obtain ⟨δ₁, hδ₁, -, hH⟩ := h.exists_homotopy_comp_negativeComponentRescale hn hfs hdim g hO hzO
    hΘ hΘf (T := fun w ↦ TotalSpace.mk' P w.proj (L w.proj w.snd)) isOpen_univ
    (fun _ ↦ mem_univ _) hL.continuousOn (fun s ↦ (L s).map_zero) fun v _ hv ↦ hLQ v.proj v.snd hv
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g hO hzO
  have hδ := (h.negativeDiscBundle_mono hn P g.toRiemannianMetric (min_le_right δ₁ δ₂)).trans hδ₂O
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, hδ, fun ε hε hεδ ψ hψ ↦ ?_⟩
  obtain ⟨H, hH₀, hH₁, hHf⟩ := hH ε (hεδ.trans (min_le_left _ _))
  -- The disc bundle of the gauge, read as the negative disc bundle of normal vectors.
  let e : C(gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
      h.negativeDiscBundle hn P g.toRiemannianMetric ε) :=
    ⟨fun v ↦ ⟨⟨v.val.proj, v.val.snd⟩,
      (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property⟩,
      ((isEmbedding_totalSpace_subbundle P F' _).continuous.comp
        continuous_subtypeVal).subtype_mk _⟩
  refine nonempty_homotopy_of_le_normalHessian hn h.toIsCriticalSubmanifold
    g.toRiemannianMetric F' hε (H.comp (.prodMap (.id _) e)) (fun v ↦ (hψ v).trans (hH₀ (e v)).symm)
    (fun v ↦ ?_) fun t v ↦ hHf t (e v)
  rw [TopPair.Hom.fst_comp, TopCat.comp_app]
  exact ((h.coe_negativeDiscCharacteristicMap_fst_apply hn g.toRiemannianMetric F' hε _ _ _).trans
    (congrArg Θ (negativeRescalePairMap_fst_apply hn h hfs hdim g F' L hL hLQ hε v))).trans
      (hH₁ (e v)).symm

/-- *{name}`negativeRescalePairMap` is a positive multiple of the negative block.* For a fibrewise
automorphism {lean}`A` of $`\nu^-` with $`A v = P^- (L v)`, the self-map
{name}`negativeRescalePairMap` sends $`v` to
$`\sqrt{\operatorname{Hess}_s(v, v) / \operatorname{Hess}_s(A(v), A(v))} \cdot A(v)`, and this
factor is positive on the sphere bundle, where $`\operatorname{Hess}_s(v, v) = -2\varepsilon < 0`.
-/
private theorem exists_negativeRescalePairMap_fst_eq_smul
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
      h.negativeNormalProjection hn g.toRiemannianMetric s (L s v))
    {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ c : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) → ℝ,
      (∀ v, (TopPair.Hom.fst (negativeRescalePairMap hn h hfs hdim g F' L hL hLQ hε) v).val =
        TotalSpace.mk' F' v.val.proj (c v • A v.val.proj v.val.snd)) ∧
      ∀ v : (gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)).snd,
        0 < c ((gaugeDiscSpherePair
          (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)).map v) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  refine ⟨fun x ↦ √(h.normalHessian hn x.val.proj x.val.snd x.val.snd /
      h.normalHessian hn x.val.proj
        (h.negativeNormalProjection hn g.toRiemannianMetric x.val.proj (L x.val.proj x.val.snd))
        (h.negativeNormalProjection hn g.toRiemannianMetric x.val.proj (L x.val.proj x.val.snd))),
    fun x ↦ injective_totalSpace_subbundle P F' _ ?_, fun x ↦ ?_⟩
  · refine (negativeRescalePairMap_fst_apply hn h hfs hdim g F' L hL hLQ hε x).trans ?_
    rw [negativeComponentRescale_def]
    simp [hAL]
  -- On the sphere bundle `Hessₛ (w, w) = -2ε < 0`, so `w ≠ 0`, and then `A w ≠ 0`.
  set w := ((gaugeDiscSpherePair
    (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)).map x).val
  have hw : -(2⁻¹ * h.normalHessian hn w.proj w.snd w.snd) = ε :=
    ((IsCriticalSubmanifold.mem_negativeSphereBundle hn).1
      ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge (P := P) hn hε).1
        x.property)).2
  have hw0 : h.normalHessian hn w.proj w.snd w.snd < 0 := by linarith
  have hA0 : (A w.proj w.snd : i.isImmersion.NormalSpace w.proj hn) ≠ 0 := by
    refine (Submodule.coe_eq_zero.not).2 ((A w.proj).map_ne_zero_iff.2 fun h0 ↦ ?_)
    simp [h0] at hw0
  refine Real.sqrt_pos.2 (div_pos_of_neg_of_neg hw0 ?_)
  rw [← hAL]
  exact h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g.toRiemannianMetric
    (A w.proj w.snd).property hA0

/-- *A normal form composed with a fibrewise linear map, on homology across a Morse–Bott level.* Let
$`i : S \to M` be a nondegenerate critical submanifold of a smooth function {lean}`f` on a
finite-dimensional boundaryless manifold, with {lean}`S` compact and Hausdorff, and let {lean}`g` be
a smooth fibre metric on its normal bundle. Suppose that the negative normal spaces have continuous
local frames of size {lean}`r`, so that, with the topology of a subspace of the normal bundle, they
form a vector bundle $`\nu^-` of rank {lean}`r`. Let {lean}`Θ` be continuous on an open
neighbourhood {lean}`O` of the zero section, with
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` on {lean}`O`. Let {lean}`L` be a
fibrewise continuous linear map of the normal bundle, continuous on the total space, with
$`\operatorname{Hess}_s(L(v), L(v)) \le \operatorname{Hess}_s(v, v)` on $`\nu^-`, and let {lean}`A`
be a fibrewise continuous linear automorphism of $`\nu^-`, continuous on the total space, with
$`A v = P^- (L v)` for $`v \in \nu^-`, where $`P^-` projects onto $`\nu^-` along the positive normal
bundle.

Then there is a $`\delta > 0`, with the negative disc bundle $`D_{\delta}` inside {lean}`O`, such
that for $`0 < \varepsilon \le \delta` every map of pairs
$`\psi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
from the disc-sphere pair of the gauge of size $`\varepsilon` given by $`v \mapsto \Theta(L(v))`
induces on relative singular homology, with coefficients in any abelian category with coproducts, in
every degree,

$`\psi_* = \iota_* \gg A_* \gg \iota_*^{-1} \gg \chi_*`,

where $`\iota : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` is the
inclusion into the Thom pair, $`A_*` is induced by the map of Thom pairs of {lean}`A`, and $`\chi`
is the characteristic map of {lean}`Θ`
({name}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`). The negative block of {lean}`L` is
such an {lean}`A`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv`,
continuous by
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.continuous_negativeBlockContinuousLinearEquiv`).
-/
theorem exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        ∀ {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : ℕ),
          haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap
            (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε) R k
          TopPair.singularHomologyMap ψ R k =
            TopPair.singularHomologyMap (gaugeDiscSpherePairMap
              (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) R k ≫
              TopPair.singularHomologyMap
                (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA) R k ≫
              inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap
                (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) R k) ≫
              TopPair.singularHomologyMap
                (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
              (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
              fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx)) R k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  obtain ⟨δ, hδ, hδO, hmain⟩ :=
    exists_homotopy_negativeRescalePairMap hn h hfs hdim g (Fin r → ℝ) hO hzO hΘ hΘf L hL hLQ
  refine ⟨δ, hδ, hδO, fun ε hε hεδ ψ hψ C _ _ _ R k ↦ ?_⟩
  obtain ⟨G⟩ := hmain ε hε hεδ ψ hψ
  -- `ψ` is homotopic to `σ ≫ χ`, and in the Thom pair `σ` acts as `A`.
  obtain ⟨c, hσ, hc⟩ :=
    exists_negativeRescalePairMap_fst_eq_smul hn h hfs hdim g (Fin r → ℝ) L hL hLQ hAL hε
  rw [G.congr_singularHomologyMap R k, TopPair.singularHomologyMap_comp,
    gaugeDiscSpherePair_singularHomologyMap_eq_of_pos_smul
      (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn h.toIsCriticalSubmanifold
        g.toRiemannianMetric (F' := Fin r → ℝ) (by simp) (fun s ↦ (hfs (i s)).of_le (by simp))
        hdim hε) hA hσ hc R k]
  simp only [Category.assoc]

/-- The map that $`\Theta \circ L` induces across the level is $`z \cdot \chi_*` whenever the
negative block {lean}`A` acts on the homology of the Thom pair of $`\nu^-` by $`z \cdot 𝟙`, for an
integer {lean}`z`, with coefficients in every commutative ring. -/
private theorem exists_singularHomologyMap_eq_zsmul_negativeDiscCharacteristicMap
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v))
    (z : ℤ)
    (hz : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      ∀ (K : Type u) [CommRing K] (k : ℕ),
        TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA)
          (ModuleCat.of K K) k = z • 𝟙 _) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        ∀ (K : Type u) [CommRing K] (k : ℕ),
          TopPair.singularHomologyMap ψ (ModuleCat.of K K) k =
            z • TopPair.singularHomologyMap
              (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
                (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
                fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx))
              (ModuleCat.of K K) k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  obtain ⟨δ, hδ, hδO, hmain⟩ :=
    exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap
      hn h hfs hdim g hV hO hzO hΘ hΘf L hL hLQ hA hAL
  refine ⟨δ, hδ, hδO, fun ε hε hεδ ψ hψ K _ k ↦ ?_⟩
  rw [hmain ε hε hεδ ψ hψ (ModuleCat.of K K) k, hz K k]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    IsIso.hom_inv_id_assoc]

/-- *A normal form composed with a fibrewise linear map whose negative block preserves orientations
induces the same map on homology across a Morse–Bott level.* Under the hypotheses of
{name}`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`, suppose moreover that
every $`A(s)` has positive determinant. Then there is a $`\delta > 0`, with the negative disc bundle
$`D_{\delta}` inside {lean}`O`, such that for $`0 < \varepsilon \le \delta` every map of pairs
$`\psi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
given by $`v \mapsto \Theta(L(v))` induces on relative singular homology, with coefficients in any
commutative ring $`K`, $`\mathbb{Z}` included, in every degree, the same map $`\psi_* = \chi_*` as
the characteristic map $`\chi` of {lean}`Θ`. No orientation of $`\nu^-` is assumed. -/
theorem exists_singularHomologyMap_eq_negativeDiscCharacteristicMap_of_det_pos
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v))
    (hdet : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, 0 < LinearMap.det ((A s).toLinearEquiv :
        h.negativeNormalSpace hn g.toRiemannianMetric s →ₗ[ℝ]
          h.negativeNormalSpace hn g.toRiemannianMetric s)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        ∀ (K : Type u) [CommRing K] (k : ℕ),
          TopPair.singularHomologyMap ψ (ModuleCat.of K K) k =
            TopPair.singularHomologyMap
              (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
                (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
                fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx))
              (ModuleCat.of K K) k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  simpa only [one_smul] using
    exists_singularHomologyMap_eq_zsmul_negativeDiscCharacteristicMap
      hn h hfs hdim g hV hO hzO hΘ hΘf L hL hLQ hA hAL
      1 fun K _ k ↦
        (singularHomologyMap_thomPairMapOfFiberwise_eq_id_of_det_pos hA K hdet k).trans
          (one_smul ℤ _).symm

/-- *A normal form composed with a fibrewise linear map whose negative block reverses orientations
induces the opposite map on homology across a Morse–Bott level.* Under the hypotheses of
{name}`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`, suppose moreover that
every $`A(s)` has negative determinant. Then there is a $`\delta > 0`, with the negative disc bundle
$`D_{\delta}` inside {lean}`O`, such that for $`0 < \varepsilon \le \delta` every map of pairs
$`\psi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
given by $`v \mapsto \Theta(L(v))` induces on relative singular homology, with coefficients in any
commutative ring $`K`, $`\mathbb{Z}` included, in every degree, the map $`\psi_* = -\chi_*`, where
$`\chi` is the characteristic map of {lean}`Θ`. No orientation of $`\nu^-` is assumed. -/
theorem exists_singularHomologyMap_eq_neg_negativeDiscCharacteristicMap_of_det_neg
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v))
    (hdet : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, LinearMap.det ((A s).toLinearEquiv :
        h.negativeNormalSpace hn g.toRiemannianMetric s →ₗ[ℝ]
          h.negativeNormalSpace hn g.toRiemannianMetric s) < 0) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        ∀ (K : Type u) [CommRing K] (k : ℕ),
          TopPair.singularHomologyMap ψ (ModuleCat.of K K) k =
            -TopPair.singularHomologyMap
              (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
                (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
                fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx))
              (ModuleCat.of K K) k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  simpa only [neg_smul, one_smul] using
    exists_singularHomologyMap_eq_zsmul_negativeDiscCharacteristicMap
      hn h hfs hdim g hV hO hzO hΘ hΘf L hL hLQ hA hAL
      (-1) fun K _ k ↦
        (singularHomologyMap_thomPairMapOfFiberwise_eq_neg_id_of_det_neg hA K hdet k).trans
          (by rw [neg_smul, one_smul])

/-- *Over a connected critical submanifold, a normal form composed with a fibrewise linear map
induces $`\pm` the map of the normal form on homology across a Morse–Bott level.* Under the
hypotheses of {name}`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`, with
{lean}`S` preconnected, there are a sign $`u = \pm1` and a $`\delta > 0`, with the negative disc
bundle $`D_{\delta}` inside {lean}`O`, such that for $`0 < \varepsilon \le \delta` every map of
pairs
$`\psi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
given by $`v \mapsto \Theta(L(v))` induces on relative singular homology, with coefficients in any
commutative ring $`K`, $`\mathbb{Z}` included, in every degree, $`\psi_* = u \cdot \chi_*`, where
$`\chi` is the characteristic map of {lean}`Θ`. This statement does not say which sign $`u` is. The
sign rule is given by {name}`exists_singularHomologyMap_eq_negativeDiscCharacteristicMap_of_det_pos`
($`\psi_* = \chi_*` when {lean}`A` preserves the orientations of the fibres of $`\nu^-`) and
{name}`exists_singularHomologyMap_eq_neg_negativeDiscCharacteristicMap_of_det_neg`
($`\psi_* = -\chi_*` when {lean}`A` reverses them); over a preconnected base one of the two cases
holds ({name}`TauCeti.forall_det_pos_or_forall_det_neg_of_fiberwise`). -/
theorem exists_singularHomologyMap_eq_units_smul_negativeDiscCharacteristicMap [PreconnectedSpace S]
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v))
 :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ u : ℤˣ,
      ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
        ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
        ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
            sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
          (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
          ∀ (K : Type u) [CommRing K] (k : ℕ),
            TopPair.singularHomologyMap ψ (ModuleCat.of K K) k =
              (u : ℤ) • TopPair.singularHomologyMap
                (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
                  (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
                  fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx))
                (ModuleCat.of K K) k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  rcases forall_det_pos_or_forall_det_neg_of_fiberwise hA with hdet | hdet
  · refine ⟨1, ?_⟩
    simpa only [Units.val_one, one_smul] using
      exists_singularHomologyMap_eq_negativeDiscCharacteristicMap_of_det_pos
        hn h hfs hdim g hV hO hzO hΘ hΘf L hL hLQ hA hAL hdet
  · refine ⟨-1, ?_⟩
    simpa only [Units.val_neg, Units.val_one, neg_smul, one_smul] using
      exists_singularHomologyMap_eq_neg_negativeDiscCharacteristicMap_of_det_neg
        hn h hfs hdim g hV hO hzO hΘ hΘf L hL hLQ hA hAL hdet

/-- *A normal form composed with a fibrewise linear map, on cohomology across a Morse–Bott level.*
Under the hypotheses of {name}`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`,
there is a $`\delta > 0`, with the negative disc bundle $`D_{\delta}` inside {lean}`O`, such that
for $`0 < \varepsilon \le \delta` every map of pairs
$`\psi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
given by $`v \mapsto \Theta(L(v))` induces on relative singular cohomology, with arbitrary
coefficients, in every degree,

$`\psi^* = \chi^* \gg (\iota^*)^{-1} \gg A^* \gg \iota^*`,

where $`\iota : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` is the
inclusion into the Thom pair, $`A^*` is induced by the map of Thom pairs of {lean}`A`, and $`\chi`
is the characteristic map of {lean}`Θ`. -/
theorem exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        ∀ {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*)
          [Ring K] [Linear K C] (N : C) (k : ℕ),
          haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
            (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε) R K N k
          TopPair.singularCohomologyMap (R := R) (k := K) (M := N) ψ k =
            TopPair.singularCohomologyMap
                (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
              (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
              fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx)) k ≫
              inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
                (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) k) ≫
              TopPair.singularCohomologyMap
                (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA) k ≫
              TopPair.singularCohomologyMap (gaugeDiscSpherePairMap
                (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  obtain ⟨δ, hδ, hδO, hmain⟩ :=
    exists_homotopy_negativeRescalePairMap hn h hfs hdim g (Fin r → ℝ) hO hzO hΘ hΘf L hL hLQ
  refine ⟨δ, hδ, hδO, fun ε hε hεδ ψ hψ C _ _ _ R K _ _ N k ↦ ?_⟩
  obtain ⟨G⟩ := hmain ε hε hεδ ψ hψ
  -- `ψ` is homotopic to `σ ≫ χ`, and in the Thom pair `σ` acts as `A`.
  obtain ⟨c, hσ, hc⟩ :=
    exists_negativeRescalePairMap_fst_eq_smul hn h hfs hdim g (Fin r → ℝ) L hL hLQ hAL hε
  rw [G.congr_singularCohomologyMap R K N k, TopPair.singularCohomologyMap_comp,
    gaugeDiscSpherePair_singularCohomologyMap_eq_of_pos_smul
      (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn h.toIsCriticalSubmanifold
        g.toRiemannianMetric (F' := Fin r → ℝ) (by simp) (fun s ↦ (hfs (i s)).of_le (by simp))
        hdim hε) hA hσ hc R K N k]

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
