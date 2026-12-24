/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Geometry.Manifold.Morse.Deformation.Homology
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair
public import TauCeti.Topology.VectorBundle.Thom.SegmentHomotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Shrinking the negative disc bundle of a Morse–Bott characteristic map

Let $`i : S \to M` be a critical submanifold of $`f` with critical value $`c`, $`g` a fibre metric
on its normal bundle, and $`\Theta` a Morse–Bott normal form, continuous on the negative disc bundle
$`D_{\varepsilon}` with $`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` there. For
every size $`0 < \varepsilon' \le \varepsilon` the restriction of $`\Theta` to $`D_{\varepsilon}'`
is a characteristic map
$`\chi_{\varepsilon}' : (D_{\varepsilon}', S_{\varepsilon}') \longrightarrow (\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\})`
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`), and crossing
the level is read through it. This file shows that the result does not depend on the size: the
characteristic maps of sizes $`\varepsilon'` and $`\varepsilon` are compatible with the inclusions
of sublevel pairs across the regular band between the levels $`c - \varepsilon` and
$`c - \varepsilon'`.

Write $`\rho_{\varepsilon}(v) = \sqrt{-\tfrac{1}{2} \operatorname{Hess}_s(v, v) / \varepsilon}` for
the gauge on the negative normal spaces $`\nu^-` whose disc and sphere bundles are
$`D_{\varepsilon}` and $`S_{\varepsilon}`. Scaling by $`\sqrt{\varepsilon / \varepsilon'}` carries
$`\rho_{\varepsilon}` back to $`\rho_{\varepsilon}'`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGauge_sqrt_div_smul)}`IsCriticalSubmanifold.negativeNormalGauge_sqrt_div_smul`),
so it is a map of disc-sphere pairs
$`\varphi : (D_{\varepsilon}', S_{\varepsilon}') \longrightarrow (D_{\varepsilon}, S_{\varepsilon})`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGaugeRescale)}`IsCriticalSubmanifold.negativeNormalGaugeRescale`),
an isomorphism of pairs with inverse the rescaling back
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isIso_negativeNormalGaugeRescale)}`IsCriticalSubmanifold.isIso_negativeNormalGaugeRescale`).
The straight line from $`v` to $`\sqrt{\varepsilon / \varepsilon'} \cdot v`, read through $`\Theta`,
stays below the level $`c` and keeps $`S_{\varepsilon}'` in $`\{f \le c - \varepsilon'\}`, so it is
a homotopy of maps of pairs into $`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})` between
$`\chi_{\varepsilon}'` followed by the inclusion $`j` and $`\varphi`, $`\chi_{\varepsilon}` and the
inclusion $`k`:

$`(\chi_{\varepsilon}')_* \gg j_* = \varphi_* \gg (\chi_{\varepsilon})_* \gg k_*`

({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion)}`singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion`
and in cohomology
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap)}`singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap`).
When the bands $`f^{-1}[c - \varepsilon, c - \varepsilon']` and
$`f^{-1}[c + \varepsilon', c + \varepsilon]` are compact and free of critical points, $`j` and $`k`
induce isomorphisms on relative homology, by the deformation across a regular band.

The disc-sphere pairs are compared with the Thom pair $`(\nu^-, \nu^-_0)` of the negative normal
bundle by the inclusions
$`\iota_{\varepsilon} : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)`
({name}`TauCeti.gaugeDiscSpherePairMap`), which induce isomorphisms on homology, and
$`\iota_{\varepsilon} \circ \varphi` differs from $`\iota_{\varepsilon}'` by a positive rescaling of
each vector. So the identifications of the Thom pair homology with the homology across the level
through the two sizes agree:

$`(\iota_{\varepsilon}')_*^{-1} \gg (\chi_{\varepsilon}')_* \gg j_* = (\iota_{\varepsilon})_*^{-1} \gg (\chi_{\varepsilon})_* \gg k_*`

({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion)}`inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion`,
with its cohomology counterpart). This is the compatibility of the Morse–Bott attachment with the
deformation across a regular band: the identification of the homology across a critical level with
that of the Thom pair of $`\nu^-` through a characteristic map does not depend on the size of the
disc bundle.

Composed with the Thom isomorphism with coefficients in the orientation local system $`o(\nu^-)`,
which does not see the size either, this says that the twisted readings
$`H_p(S; o(\nu^-) \otimes K) \cong H_{p+r}(D_{\delta}, S_{\delta}; K)` of the two sizes, followed by
$`\chi_{\delta}` and the inclusions, agree, over every commutative ring $`K` and with no orientation
of $`\nu^-`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap)}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap`).

The same holds for finitely many critical submanifolds $`i(j)` on the level $`c` at once, with
coefficients twisted by the orientation local systems $`o(\nu^- j)` of their negative normal
bundles, over every commutative ring $`K`, $`\mathbb{Z}` included, and with no orientation of the
$`\nu^- j`. If the characteristic maps of normal forms $`\Theta j` of size $`\varepsilon` decompose
the homology across the level, so do those of every size $`\varepsilon' \le \varepsilon`, provided
the bands $`f^{-1}[c - \varepsilon, c - \varepsilon']` and
$`f^{-1}[c + \varepsilon', c + \varepsilon]` are compact and free of critical points
({forward (full := TauCeti.SmoothEmbedding.isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le)}`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le`,
in the namespace {name}`TauCeti.SmoothEmbedding`), since the rescalings $`\varphi j` and the
inclusions of $`(\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\})` and
$`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})` into
$`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})` are then isomorphisms on homology. The
resulting identifications
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong \bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu^- j) \otimes K)`,
for the negative normal bundles $`\nu^- j` of ranks $`|\kappa j|`
({name (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`,
in the namespace {name}`TauCeti.VectorBundleOrientationCover`), and the same for $`\varepsilon'`,
agree after these two inclusions, piece by piece through the Thom-pair readings above. Across the
regular bands they therefore differ exactly by the identification of
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K)` with
$`H_d(\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\}; K)` that cuts off the regular collars
({name}`TauCeti.singularHomologySublevelPairIsoOfCollars`). So Bott's twisted description of the
homology across a critical level is compatible with the deformation across regular bands.

## Main definitions

* {forward}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGaugeRescale`: the rescaling
  $`(D_{\varepsilon}', S_{\varepsilon}') \longrightarrow (D_{\varepsilon}, S_{\varepsilon})`,
  $`v \mapsto \sqrt{\varepsilon / \varepsilon'} \cdot v`.

## Main results

In the namespace {name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold`:

* {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion)}`singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion`
  and
  {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap)}`singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap`:
  the characteristic maps of sizes $`\varepsilon'` and $`\varepsilon` agree up to the rescaling and
  the inclusions of sublevel pairs.
* {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion)}`inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion`
  and
  {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap_comp_inv)}`singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap_comp_inv`:
  read on the Thom pair of the negative normal bundle, they agree up to the inclusions.
* {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap)}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap`:
  read on the homology of the base with orientation-twisted coefficients, they agree up to the
  inclusions.

In the namespace {name}`TauCeti.SmoothEmbedding`, for finitely many critical submanifolds:

* {forward (full := TauCeti.SmoothEmbedding.isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le)}`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le`:
  if the characteristic maps of size $`\varepsilon` decompose the homology across the level, so do
  those of any smaller size across regular bands.
* The twisted descriptions through the two sizes agree after the inclusions of sublevel pairs into
  $`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})`:
  {forward (full := TauCeti.SmoothEmbedding.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp_of_le)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp_of_le`.
* {forward (full := TauCeti.SmoothEmbedding.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_eq_comp)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_eq_comp`:
  across regular bands, the twisted description through size $`\varepsilon` is the one through size
  $`\varepsilon'` after cutting off the regular collars.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorem 15.4.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M}
  {hn : n ≠ 0} {P : Type*} {h : i.IsCriticalSubmanifold f}
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn} {F' : Type*}
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε ε' : ℝ}

/-- Rescaling a negative normal vector by $`\sqrt{\varepsilon / \varepsilon'}` carries the gauge of
the negative disc bundle of size {lean}`ε` back to the gauge of size {lean}`ε'`:
$`\rho_{\varepsilon} (\sqrt{\varepsilon / \varepsilon'} \cdot v) = \rho_{\varepsilon}' v`. -/
theorem negativeNormalGauge_sqrt_div_smul (hε' : 0 < ε') (hε : 0 < ε)
    (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) :
    h.negativeNormalGauge hn g F' ε (TotalSpace.mk' F' v.proj (√(ε / ε') • v.snd)) =
      h.negativeNormalGauge hn g F' ε' v := by
  have ht : √(ε / ε') ^ 2 = ε / ε' := Real.sq_sqrt (div_nonneg hε.le hε'.le)
  simp only [negativeNormalGauge_apply, TotalSpace.mk', Submodule.coe_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  congr 1
  field_simp
  rw [ht]
  field_simp

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 1 S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

variable (hn h g F') in
/-- *Rescaling the negative disc-sphere pair from size {lean}`ε'` to size {lean}`ε`.* Give the
negative normal spaces $`\nu^-` the topology of a subspace of the normal bundle. For
$`\varepsilon, \varepsilon' > 0`, scaling every vector by $`\sqrt{\varepsilon / \varepsilon'}` maps
the disc-sphere pair $`(D_{\varepsilon}', S_{\varepsilon}')` of the gauge
{name}`IsCriticalSubmanifold.negativeNormalGauge` of size {lean}`ε'` onto that of size {lean}`ε`,
since it carries the one gauge to the other
({name}`IsCriticalSubmanifold.negativeNormalGauge_sqrt_div_smul`). It is the map of disc-sphere
pairs {name}`TauCeti.gaugeDiscSpherePairMapOfFiberwise` of this scalar multiplication. -/
def negativeNormalGaugeRescale
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε') ⟶
      gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) :=
  letI := i.normalSpaceFiberBundle hn hdim
  haveI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id S)
    (φ := fun _ ↦ ContinuousLinearEquiv.smulLeft (Units.mk0 √(ε / ε')
      (Real.sqrt_pos.2 (div_pos hε hε')).ne'))
    ((continuous_smul_subbundle ℝ P F' (h.negativeNormalSpace hn g)).comp
      (continuous_const.prodMk continuous_id))
    (negativeNormalGauge_sqrt_div_smul hε' hε)

@[simp]
theorem coe_negativeNormalGaugeRescale_fst_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε'),
      (TopPair.Hom.fst (h.negativeNormalGaugeRescale hn g F' hdim hε' hε) v).val =
        TotalSpace.mk' F' v.val.proj (√(ε / ε') • v.val.snd) :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply _ _

@[simp]
theorem coe_negativeNormalGaugeRescale_snd_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F' ε'),
      (TopPair.Hom.snd (h.negativeNormalGaugeRescale hn g F' hdim hε' hε) v).val =
        TotalSpace.mk' F' v.val.proj (√(ε / ε') • v.val.snd) :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  coe_gaugeDiscSpherePairMapOfFiberwise_snd_apply _ _

/-- The rescaling of the negative disc-sphere pair from size {lean}`ε'` to size {lean}`ε` is an
isomorphism of pairs, with inverse the rescaling by
$`\sqrt{\varepsilon / \varepsilon'}^{-1} = \sqrt{\varepsilon' / \varepsilon}`: it is the forward map
of the isomorphism of disc-sphere pairs of the fibrewise scalar multiplication
({name}`TauCeti.gaugeDiscSpherePairIsoOfFiberwise`). -/
theorem isIso_negativeNormalGaugeRescale
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    IsIso (h.negativeNormalGaugeRescale hn g F' hdim hε' hε) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  set u := Units.mk0 √(ε / ε') (Real.sqrt_pos.2 (div_pos hε hε')).ne'
  -- The inverse of scaling by `√(ε / ε')` is scaling by `√(ε' / ε)`.
  have hsymm (s : S) (w : h.negativeNormalSpace hn g s) :
      (ContinuousLinearEquiv.smulLeft (M₁ := h.negativeNormalSpace hn g s) (R₁ := ℝ) u).symm w =
        √(ε' / ε) • w := by
    rw [ContinuousLinearEquiv.symm_apply_eq, ContinuousLinearEquiv.smulLeft_apply_apply,
      Units.smul_def, smul_smul]
    rw [Units.val_mk0, ← Real.sqrt_mul (div_nonneg hε.le hε'.le), div_mul_div_comm, mul_comm ε ε',
      div_self (mul_pos hε' hε).ne', Real.sqrt_one, one_smul]
  have hc : Continuous fun v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s ↦
      TotalSpace.mk' F' (E := fun s ↦ h.negativeNormalSpace hn g s) v.proj (√(ε' / ε) • v.snd) :=
    (continuous_smul_subbundle ℝ P F' (h.negativeNormalSpace hn g)).comp
      ((continuous_const (y := √(ε' / ε))).prodMk continuous_id)
  -- The forward map of this isomorphism is the rescaling by definition.
  have hiso := (gaugeDiscSpherePairIsoOfFiberwise (φ := fun _ ↦ ContinuousLinearEquiv.smulLeft u)
    ((continuous_smul_subbundle ℝ P F' (h.negativeNormalSpace hn g)).comp
      (continuous_const.prodMk continuous_id))
    (by simpa only [hsymm] using hc) (negativeNormalGauge_sqrt_div_smul hε' hε)
    (fun v ↦ by simpa only [hsymm] using negativeNormalGauge_sqrt_div_smul hε hε' v)).isIso_hom
  convert hiso using 1
  exact (gaugeDiscSpherePairIsoOfFiberwise_hom _ _ _ _).symm

/-! ### Comparing the characteristic maps of two sizes -/

/-- For $`\varepsilon' \le \varepsilon` and $`\tau \in [0, 1]`, the factor
$`1 - \tau + \tau \sqrt{\varepsilon / \varepsilon'}` lies between $`1` and
$`\sqrt{\varepsilon / \varepsilon'}`. -/
private theorem one_le_shrinkFactor_and_le (hε' : 0 < ε') (hεε' : ε' ≤ ε) (τ : unitInterval) :
    1 ≤ 1 - (τ : ℝ) + τ * √(ε / ε') ∧ 1 - (τ : ℝ) + τ * √(ε / ε') ≤ √(ε / ε') := by
  have ht : 1 ≤ √(ε / ε') := Real.one_le_sqrt.2 ((one_le_div hε').2 hεε')
  obtain ⟨hτ0, hτ1⟩ := τ.property
  constructor <;> nlinarith

variable (hn h g F' ε ε') in
/-- The fibrewise straight line from $`v` to $`\sqrt{\varepsilon / \varepsilon'} \cdot v`, for $`v`
in the disc bundle of the gauge of size {lean}`ε'`, as a path of normal vectors. -/
private def shrinkPath
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε'),
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :=
  letI := i.normalSpaceFiberBundle hn hdim
  haveI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  ⟨fun p ↦ TotalSpace.mk' P p.2.val.proj
      (((1 - (p.1 : ℝ) + p.1 * √(ε / ε')) • p.2.val.snd : h.negativeNormalSpace hn g _) :
        i.isImmersion.NormalSpace _ hn),
    (isEmbedding_totalSpace_subbundle P F' (h.negativeNormalSpace hn g)).continuous.comp <|
      (continuous_smul_subbundle ℝ P F' (h.negativeNormalSpace hn g)).comp
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
          ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)).prodMk
            (continuous_subtypeVal.comp continuous_snd))⟩

private theorem shrinkPath_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ p, h.shrinkPath hn g F' ε ε' hdim p = TotalSpace.mk' P p.2.val.proj
      ((1 - (p.1 : ℝ) + p.1 * √(ε / ε')) • (p.2.val.snd : i.isImmersion.NormalSpace _ hn)) :=
  fun _ ↦ (rfl)

/-- Along the straight line from $`v \in D_{\varepsilon}'` to
$`\sqrt{\varepsilon / \varepsilon'} \cdot v`, the vector stays in $`D_{\varepsilon}`. -/
private theorem shrinkPath_mem_negativeDiscBundle
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ p, h.shrinkPath hn g F' ε ε' hdim p ∈ h.negativeDiscBundle hn P g ε := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro p
  have hfac := one_le_shrinkFactor_and_le hε' hεε' p.1
  exact mk_smul_mem_negativeDiscBundle hn (hε'.trans_le hεε').le
    ((abs_of_nonneg (zero_le_one.trans hfac.1)).trans_le hfac.2)
    ((mem_gaugeDiscBundle_negativeNormalGauge hn hε').1 p.2.property)

variable (hn h g F') in
/-- The straight line from $`v` to $`\sqrt{\varepsilon / \varepsilon'} \cdot v`, read through a
Morse–Bott normal form {lean}`Θ` on $`D_{\varepsilon}`. It stays below the critical level, so in
$`\{f \le c + \varepsilon\}`. -/
private def shrinkHomotopyMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε'), {y | f y ≤ c + ε}) :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  have hD := shrinkPath_mem_negativeDiscBundle (h := h) (F' := F') hdim hε' hεε'
  ⟨fun p ↦ ⟨Θ (h.shrinkPath hn g F' ε ε' hdim p),
      (apply_le_of_mem_negativeDiscBundle hΘf (hD p)).trans (by linarith [hε'.trans_le hεε'])⟩,
    (hΘc.comp_continuous (h.shrinkPath hn g F' ε ε' hdim).continuous hD).subtype_mk _⟩

@[simp]
private theorem coe_shrinkHomotopyMap_apply
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ p, (h.shrinkHomotopyMap hn g F' hdim hε' hεε' hΘc hΘf p : M) =
      Θ (h.shrinkPath hn g F' ε ε' hdim p) :=
  fun _ ↦ (rfl)

/-- The straight line from {lean}`v` to $`\sqrt{\varepsilon / \varepsilon'} \cdot v`, read through
the normal form, keeps the sphere bundle $`S_{\varepsilon}'` in the lower sublevel
$`\{f \le c - \varepsilon'\}`.
-/
private theorem shrinkHomotopyMap_mem_sublevel
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ (τ : unitInterval) (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε')),
      (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) ∈
          gaugeSphereBundle (h.negativeNormalGauge hn g F' ε') →
        ((h.shrinkHomotopyMap hn g F' hdim hε' hεε' hΘc hΘf (τ, v)) : M) ∈ {y | f y ≤ c - ε'} := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro τ v hv
  have hfac := one_le_shrinkFactor_and_le hε' hεε' τ
  have hq := ((mem_negativeSphereBundle hn).1
    ((mem_gaugeSphereBundle_negativeNormalGauge (P := P) hn hε').1 hv)).2
  have hfΘ := hΘf _ (shrinkPath_mem_negativeDiscBundle (h := h) (F' := F') hdim hε' hεε' (τ, v))
  rw [Set.mem_ofPred_eq, coe_shrinkHomotopyMap_apply, hfΘ, shrinkPath_apply]
  simp only [TotalSpace.mk', normalHessian_smul_smul]
  have ha2 : 1 ≤ (1 - (τ : ℝ) + τ * √(ε / ε')) ^ 2 := one_le_pow₀ hfac.1
  have hH : 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd = -ε' := by
    simp only at hq
    linarith
  nlinarith [hH]

/-- *The characteristic maps of two sizes are homotopic up to the regular band.* For
$`0 < \varepsilon' \le \varepsilon`, the characteristic map $`\chi_{\varepsilon}'` followed by the
inclusion
$`j : (\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})`
is homotopic, as a map of pairs, to the rescaling
$`(D_{\varepsilon}', S_{\varepsilon}') \longrightarrow (D_{\varepsilon}, S_{\varepsilon})` followed
by $`\chi_{\varepsilon}` and the inclusion
$`k : (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})`,
through the straight line from $`v` to $`\sqrt{\varepsilon / \varepsilon'} \cdot v` read through
{lean}`Θ`. -/
private theorem nonempty_homotopy_negativeDiscCharacteristicMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    Nonempty (TopPair.Homotopy
      (h.negativeDiscCharacteristicMap hn g F' hε'
        (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
        (fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) ≫
      sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε') (by linarith : c - ε' ≤ c + ε) le_rfl
        (by linarith : c + ε' ≤ c + ε))
      (h.negativeNormalGaugeRescale hn g F' hdim hε' (hε'.trans_le hεε') ≫
      h.negativeDiscCharacteristicMap hn g F' (hε'.trans_le hεε') hΘc hΘf ≫
      sublevelPairInclusion f (by linarith : c - ε ≤ c + ε) (by linarith : c - ε' ≤ c + ε)
        (by linarith : c - ε ≤ c - ε') le_rfl)) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  let H := h.shrinkHomotopyMap hn g F' hdim hε' hεε' hΘc hΘf
  let F : ContinuousMap.Homotopy (H.curry 0) (H.curry 1) := ⟨H, fun _ ↦ rfl, fun _ ↦ rfl⟩
  convert Nonempty.intro (TopPair.ofInclusionHomotopy
    (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s)) (Y := TopCat.of M)
    (hst := gaugeSphereBundle_subset_gaugeDiscBundle _)
    (hst' := sublevel_mono f (by linarith : c - ε' ≤ c + ε)) (F := F)
    (hF := h.shrinkHomotopyMap_mem_sublevel (F' := F') hdim hε' hεε' hΘc hΘf)) using 2
  -- Both maps of pairs are `Θ` of the straight line, at its ends `v` and `√(ε / ε') • v`.
  all_goals
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ Subtype.ext ?_)
    simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    -- Term mode, since `rw` and `simp` cannot match `ofInclusionMap` here: the inclusions are
    -- `sublevel_mono` facts stated as `≤`, so the goal only type-checks after unfolding to `⊆`.
    refine .trans ?_ ((congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply
      (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s)) (Y := TopCat.of M)
      _ _ v)).trans (coe_shrinkHomotopyMap_apply hdim hε' hεε' hΘc hΘf _)).symm
    refine (congrArg Subtype.val
      (ConcreteCategory.congr_hom (sublevelPairInclusion_fst f _ _ _ _) _)).trans <|
      (Set.coe_inclusion (sublevel_mono f (by linarith)) _).trans <|
        (coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ _ _ _ _).trans (congrArg Θ ?_)
  · simp [shrinkPath_apply]
  · rw [coe_negativeNormalGaugeRescale_fst_apply hdim hε' (hε'.trans_le hεε') v]
    simp [shrinkPath_apply]

/-- *The characteristic maps of two sizes agree on homology up to the regular band.* Let {lean}`i`
be a critical submanifold of {lean}`f`, {lean}`g` a fibre metric on its normal bundle, and {lean}`Θ`
continuous on the negative disc bundle $`D_{\varepsilon}` with
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` there. Give the negative normal
spaces the topology of a subspace of the normal bundle. For $`0 < \varepsilon' \le \varepsilon`, the
characteristic map $`\chi_{\varepsilon}'` of {lean}`Θ` on $`D_{\varepsilon}'`, followed by the
inclusion
$`j : (\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})`,
induces on relative singular homology the map induced by the rescaling
$`\varphi : (D_{\varepsilon}', S_{\varepsilon}') \longrightarrow (D_{\varepsilon}, S_{\varepsilon})`,
$`v \mapsto \sqrt{\varepsilon / \varepsilon'} \cdot v`, followed by the characteristic map
$`\chi_{\varepsilon}` of {lean}`Θ` on $`D_{\varepsilon}` and the inclusion
$`k : (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})`:
$`(\chi_{\varepsilon}')_* \gg j_* = \varphi_* \gg (\chi_{\varepsilon})_* \gg k_*`. -/
theorem singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g F' hε'
        (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
        fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) R k ≫
      TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε')
        (by linarith : c - ε' ≤ c + ε) le_rfl (by linarith : c + ε' ≤ c + ε)) R k =
    TopPair.singularHomologyMap
        (h.negativeNormalGaugeRescale hn g F' hdim hε' (hε'.trans_le hεε')) R k ≫
      TopPair.singularHomologyMap
        (h.negativeDiscCharacteristicMap hn g F' (hε'.trans_le hεε') hΘc hΘf) R k ≫
      TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε ≤ c + ε)
        (by linarith : c - ε' ≤ c + ε) (by linarith : c - ε ≤ c - ε') le_rfl) R k := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  obtain ⟨H⟩ := nonempty_homotopy_negativeDiscCharacteristicMap (h := h) (F' := F') hdim hε' hεε'
    hΘc hΘf
  simp only [← TopPair.singularHomologyMap_comp]
  exact H.congr_singularHomologyMap R k

/-- *The characteristic maps of two sizes agree on cohomology up to the regular band.* Under the
hypotheses of {name}`singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion`,
on relative singular cohomology
$`j^* \gg (\chi_{\varepsilon}')^* = k^* \gg (\chi_{\varepsilon})^* \gg \varphi^*`. -/
theorem singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε' : 0 < ε')
    (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε')
          (by linarith : c - ε' ≤ c + ε) le_rfl (by linarith : c + ε' ≤ c + ε)) k ≫
      TopPair.singularCohomologyMap (h.negativeDiscCharacteristicMap hn g F' hε'
        (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
        fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) k =
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (sublevelPairInclusion f (by linarith : c - ε ≤ c + ε) (by linarith : c - ε' ≤ c + ε)
          (by linarith : c - ε ≤ c - ε') le_rfl) k ≫
      TopPair.singularCohomologyMap
        (h.negativeDiscCharacteristicMap hn g F' (hε'.trans_le hεε') hΘc hΘf) k ≫
      TopPair.singularCohomologyMap
        (h.negativeNormalGaugeRescale hn g F' hdim hε' (hε'.trans_le hεε')) k := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  obtain ⟨H⟩ := nonempty_homotopy_negativeDiscCharacteristicMap (h := h) (F' := F') hdim hε' hεε'
    hΘc hΘf
  simp only [← TopPair.singularCohomologyMap_comp]
  exact H.congr_singularCohomologyMap R K N k

/-! ### Reading the characteristic maps on the Thom pair -/

/-- Followed by the inclusion into the Thom pair $`(\nu^-, \nu^-_0)`, the rescaling
$`(D_{\varepsilon}', S_{\varepsilon}') \longrightarrow (D_{\varepsilon}, S_{\varepsilon})` induces
on homology the inclusion of $`(D_{\varepsilon}', S_{\varepsilon}')`: the two maps into the Thom
pair differ by a positive rescaling of each vector. -/
private theorem singularHomologyMap_negativeNormalGaugeRescale_comp_gaugeDiscSpherePairMap
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hε : 0 < ε) {C : Type v} [Category.{w} C] [HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    TopPair.singularHomologyMap (h.negativeNormalGaugeRescale hn g (κ → ℝ) hdim hε' hε) R k ≫
        TopPair.singularHomologyMap
          (gaugeDiscSpherePairMap
            (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε)) R k =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) R k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  let D := gaugeDiscBundle (h.negativeNormalGauge hn g (κ → ℝ) ε')
  rw [← TopPair.singularHomologyMap_comp]
  refine (thomPair_singularHomologyMap_eq_of_forall_pos_smul (b := fun x : D ↦ x.val.proj)
    (s := fun x : D ↦ x.val.snd) (c := fun _ ↦ √(ε / ε'))
    (fun x ↦ gaugeDiscSpherePairMap_fst_apply _ x) (fun x ↦ ?_)
    (fun _ ↦ Real.sqrt_pos.2 (div_pos hε hε')) R k).symm
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  exact (gaugeDiscSpherePairMap_fst_apply _ _).trans
    (coe_negativeNormalGaugeRescale_fst_apply hdim hε' hε x)

/-- Followed by the inclusion into the Thom pair $`(\nu^-, \nu^-_0)`, the rescaling
$`(D_{\varepsilon}', S_{\varepsilon}') \longrightarrow (D_{\varepsilon}, S_{\varepsilon})` induces
on cohomology the inclusion of $`(D_{\varepsilon}', S_{\varepsilon}')`. -/
private theorem singularCohomologyMap_gaugeDiscSpherePairMap_comp_negativeNormalGaugeRescale
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hε : 0 < ε) {C : Type v} [Category.{w} C] [HasCoproducts.{u} C]
    [Abelian C] (R : C) (K : Type*) [Ring K] [Linear K C] (N : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε)) k ≫
        TopPair.singularCohomologyMap (h.negativeNormalGaugeRescale hn g (κ → ℝ) hdim hε' hε) k =
      TopPair.singularCohomologyMap (gaugeDiscSpherePairMap
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  let D := gaugeDiscBundle (h.negativeNormalGauge hn g (κ → ℝ) ε')
  rw [← TopPair.singularCohomologyMap_comp]
  refine (thomPair_singularCohomologyMap_eq_of_forall_pos_smul (b := fun x : D ↦ x.val.proj)
    (s := fun x : D ↦ x.val.snd) (c := fun _ ↦ √(ε / ε'))
    (fun x ↦ gaugeDiscSpherePairMap_fst_apply _ x) (fun x ↦ ?_)
    (fun _ ↦ Real.sqrt_pos.2 (div_pos hε hε')) R K N k).symm
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  exact (gaugeDiscSpherePairMap_fst_apply _ _).trans
    (coe_negativeNormalGaugeRescale_fst_apply hdim hε' hε x)

/-- *The Thom-pair readings of the characteristic maps of two sizes agree.* Let {lean}`i` be a
critical submanifold of a function {lean}`f` which is $`C^2` along it, with a fibre metric {lean}`g`
on its normal bundle, and suppose that the negative normal spaces have continuous local frames
indexed by {lean}`κ`, so that they form a vector bundle $`\nu^-`. Let {lean}`Θ` be continuous on the
negative disc bundle $`D_{\varepsilon}` with
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` there, and
$`0 < \varepsilon' \le \varepsilon`. The inclusions
$`\iota_{\varepsilon} : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` of the
negative disc-sphere pairs into the Thom pair induce isomorphisms on homology, and the
identifications of $`H_k(\nu^-, \nu^-_0)` with the homology across the level through the
characteristic maps $`\chi_{\varepsilon}'` and $`\chi_{\varepsilon}` agree in
$`H_k(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})`:

$`(\iota_{\varepsilon}')_*^{-1} \gg (\chi_{\varepsilon}')_* \gg j_* = (\iota_{\varepsilon})_*^{-1} \gg (\chi_{\varepsilon})_* \gg k_*`,

where $`j` and {lean}`k` are the inclusions of
$`(\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\})` and
$`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})` into
$`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\})`. -/
theorem inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') R k
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε')) R k
    inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) R k) ≫
        TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g (κ → ℝ) hε'
          (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
          fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) R k ≫
        TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε')
          (by linarith : c - ε' ≤ c + ε) le_rfl (by linarith : c + ε' ≤ c + ε)) R k =
      inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε'))) R k) ≫
        TopPair.singularHomologyMap
          (h.negativeDiscCharacteristicMap hn g (κ → ℝ) (hε'.trans_le hεε') hΘc hΘf) R k ≫
        TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε ≤ c + ε)
          (by linarith : c - ε' ≤ c + ε) (by linarith : c - ε ≤ c - ε') le_rfl) R k := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  rw [singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion hdim hε' hεε' hΘc
      hΘf, IsIso.inv_comp_eq,
    ← singularHomologyMap_negativeNormalGaugeRescale_comp_gaugeDiscSpherePairMap hk hf hdim hV hε'
      (hε'.trans_le hεε'), Category.assoc, IsIso.hom_inv_id_assoc]

/-- *The Thom-pair readings of the characteristic maps of two sizes agree in cohomology.* Under the
hypotheses of
{name}`inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion`, the
inclusions
$`\iota_{\varepsilon} : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` induce
isomorphisms on cohomology, and
$`j^* \gg (\chi_{\varepsilon}')^* \gg ((\iota_{\varepsilon}')^*)^{-1} = k^* \gg (\chi_{\varepsilon})^* \gg ((\iota_{\varepsilon})^*)^{-1}`
as maps
$`H^k(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\}) \longrightarrow H^k(\nu^-, \nu^-_0)`.
-/
theorem singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap_comp_inv
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    letI := Fintype.ofFinite κ
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') R K N k
    haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
      (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε'))
        R K N k
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε')
          (by linarith : c - ε' ≤ c + ε) le_rfl (by linarith : c + ε' ≤ c + ε)) k ≫
        TopPair.singularCohomologyMap (h.negativeDiscCharacteristicMap hn g (κ → ℝ) hε'
          (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
          fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) k ≫
        inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) k) =
      TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (sublevelPairInclusion f (by linarith : c - ε ≤ c + ε) (by linarith : c - ε' ≤ c + ε)
          (by linarith : c - ε ≤ c - ε') le_rfl) k ≫
        TopPair.singularCohomologyMap
          (h.negativeDiscCharacteristicMap hn g (κ → ℝ) (hε'.trans_le hεε') hΘc hΘf) k ≫
        inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε'))) k) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := Fintype.ofFinite κ
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
    (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') R K N k
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
    (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε'))
      R K N k
  have hφ : TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (h.negativeNormalGaugeRescale hn g (κ → ℝ) hdim hε' (hε'.trans_le hεε')) k ≫
        inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε')) k) =
      inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε'))) k) := by
    rw [IsIso.comp_inv_eq,
      ← singularCohomologyMap_gaugeDiscSpherePairMap_comp_negativeNormalGaugeRescale hk hf hdim hV
        hε' (hε'.trans_le hεε'), IsIso.inv_hom_id_assoc]
  rw [← Category.assoc,
    singularCohomologyMap_sublevelPairInclusion_comp_negativeDiscCharacteristicMap hdim hε' hεε' hΘc
      hΘf, Category.assoc, Category.assoc, hφ]

/-! ### Reading the characteristic maps with orientation-twisted coefficients -/

/-- *The twisted readings of the characteristic maps of two sizes agree.* Let {lean}`i` be a
critical submanifold of a function {lean}`f` which is $`C^2` along it, with a fibre metric {lean}`g`
on its normal bundle, and suppose that the negative normal spaces have continuous local frames
indexed by {lean}`κ`, so that they form a vector bundle $`\nu^-` of rank $`r = |\kappa|`. Let
{lean}`Θ` be continuous on the negative disc bundle $`D_{\varepsilon}` with
$`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` there,
$`0 < \varepsilon' \le \varepsilon`, and {lean}`K` a commutative ring, for instance $`\mathbb{Z}`.
Read $`H_{p+r}(D_{\delta}, S_{\delta}; K)` as $`H_p(S; o(\nu^-) \otimes K)` for
$`\delta = \varepsilon'` and $`\delta = \varepsilon`
({name}`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`).
Then the two resulting maps
$`H_p(S; o(\nu^-) \otimes K) \longrightarrow H_{p+r}(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\}; K)`,
through the characteristic maps $`\chi_{\varepsilon}'` and $`\chi_{\varepsilon}` followed by the
inclusions $`j` and $`k` of $`(\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\})` and
$`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`, agree. No orientation of $`\nu^-` is
assumed. -/
theorem
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_inv_comp_negativeDiscCharacteristicMap
    (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') {κ : Type u}
    [Fintype κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g))
    (hε' : 0 < ε') (hεε' : ε' ≤ ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (K : Type u) [CommRing K] (o : Orientation ℝ (κ → ℝ) (Fin (Fintype.card κ))) (p : ℕ) :
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
    letI := hV.fiberBundle
    haveI : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
    (VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology
        ((Fintype.card_fin _).trans (Module.finrank_fintype_fun_eq_card ℝ).symm) K o
        (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε') p).inv ≫
        TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g (κ → ℝ) hε'
          (hΘc.mono (h.negativeDiscBundle_mono hn P g hεε'))
          fun x hx ↦ hΘf x (h.negativeDiscBundle_mono hn P g hεε' hx)) (ModuleCat.of K K)
          (p + Module.finrank ℝ (κ → ℝ)) ≫
        TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε')
          (by linarith : c - ε' ≤ c + ε) le_rfl (by linarith : c + ε' ≤ c + ε)) (ModuleCat.of K K)
          (p + Module.finrank ℝ (κ → ℝ)) =
      (VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology
          ((Fintype.card_fin _).trans (Module.finrank_fintype_fun_eq_card ℝ).symm) K o
          (h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim
            (hε'.trans_le hεε')) p).inv ≫
        TopPair.singularHomologyMap
          (h.negativeDiscCharacteristicMap hn g (κ → ℝ) (hε'.trans_le hεε') hΘc hΘf)
          (ModuleCat.of K K) (p + Module.finrank ℝ (κ → ℝ)) ≫
        TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε ≤ c + ε)
          (by linarith : c - ε' ≤ c + ε) (by linarith : c - ε ≤ c - ε') le_rfl) (ModuleCat.of K K)
          (p + Module.finrank ℝ (κ → ℝ)) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have : VectorBundle ℝ (κ → ℝ) fun s ↦ h.negativeNormalSpace hn g s := hV.vectorBundle
  have hκ := (Fintype.card_fin (Fintype.card κ)).trans (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hρ' := h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim hε'
  have hρ := h.isFiberGauge_negativeNormalGauge (F' := κ → ℝ) hn g hk hf hdim (hε'.trans_le hεε')
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of K K)
    (p + Module.finrank ℝ (κ → ℝ))
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ' (ModuleCat.of K K)
    (p + Module.finrank ℝ (κ → ℝ))
  -- Both readings are the inclusion into the Thom pair `(ν⁻, ν⁻₀)` followed by one Thom
  -- isomorphism `T`, which does not see the size. So `T = (ι_ε)_*⁻¹ ≫ (reading at ε)`, and the
  -- claim becomes the Thom-pair comparison
  -- `inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion`.
  have hT := (IsIso.eq_inv_comp _).2
    (VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom hκ K
      o hρ p).symm
  rw [Iso.inv_comp_eq,
    VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom hκ K o
      hρ' p, hT, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion hk hf
      hdim hV hε' hεε' hΘc hΘf, IsIso.hom_inv_id_assoc]

end TauCeti.SmoothEmbedding.IsCriticalSubmanifold

/-! ### Several critical submanifolds, with orientation-twisted coefficients -/

namespace TauCeti.SmoothEmbedding

open Module TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover

section Twisted

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) 1 (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {n : ℕ∞ω} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M} (hn : n ≠ 0)
  (h : ∀ j, (i j).IsCriticalSubmanifold f) (hk : 1 ≤ n)
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : ∀ j, RiemannianMetric fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {κ : ι → Type u} [∀ j, Fintype (κ j)]
  (hV : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
    HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g j)))
  {Θ : ∀ j, TotalSpace (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) → M} {c ε ε' : ℝ}
  (hε' : 0 < ε') (hεε' : ε' ≤ ε)
  (hΘc : ∀ j, ContinuousOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j) ε))
  (hΘf : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j) ε,
    f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
  (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))

include hV in
/-- *The twisted homology across a level of several Morse–Bott submanifolds does not depend on the
size of the negative disc bundles.* Let $`i(j)` be finitely many critical submanifolds of a function
{lean}`f` which is $`C^2` along them, with fibre metrics $`g(j)` on their normal bundles, and
suppose that the negative normal spaces have continuous local frames indexed by $`\kappa j`, so that
they form vector bundles $`\nu^- j` of ranks $`|\kappa j|`. Let $`\Theta j` be continuous on the
negative disc bundles $`D_{\varepsilon} j` with
$`f((\Theta j)(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` there, and
$`0 < \varepsilon' \le \varepsilon`. Suppose that the characteristic maps of the $`\Theta j` of both
sizes decompose the homology across the level in degree {lean}`d`, so that, over a commutative ring
{lean}`K`,
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong \bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu^- j) \otimes K)`
({name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the namespace
{name}`TauCeti.VectorBundleOrientationCover`), and likewise for {lean}`ε'`. Then the inverses of
these identifications agree in $`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon'\}; K)`:
followed by the maps induced by the inclusions of
$`(\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\})` and of
$`(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`, they are the same map. No orientation of
the bundles $`\nu^- j` is assumed. -/
theorem
    singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp_of_le
    [Finite ι] (hf : ∀ j s, ContMDiffAt I 𝓘(ℝ) 2 f (i j s)) (d : ℕ)
    (hψ' : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
        fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε'
          ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
          fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx))
        (ModuleCat.of K K) d))
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
        fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) (hε'.trans_le hεε') (hΘc j)
          (hΘf j)) (ModuleCat.of K K) d)) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    haveI := hψ'
    haveI := hψ
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs (B := S)
        (F := fun j ↦ κ j → ℝ) (E := fun j s ↦ (h j).negativeNormalSpace hn (g j) s)
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ (h j).isFiberGauge_negativeNormalGauge (F' := κ j → ℝ) hn (g j) hk (hf j)
          (hdim j) hε')
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε'
          ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
          fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx)) d).inv ≫
      TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε')
        (by linarith : c - ε' ≤ c + ε) le_rfl (by linarith : c + ε' ≤ c + ε)) (ModuleCat.of K K) d =
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs (B := S)
        (F := fun j ↦ κ j → ℝ) (E := fun j s ↦ (h j).negativeNormalSpace hn (g j) s)
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ (h j).isFiberGauge_negativeNormalGauge (F' := κ j → ℝ) hn (g j) hk (hf j)
          (hdim j) (hε'.trans_le hεε'))
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) (hε'.trans_le hεε')
          (hΘc j) (hΘf j)) d).inv ≫
      TopPair.singularHomologyMap (sublevelPairInclusion f (by linarith : c - ε ≤ c + ε)
        (by linarith : c - ε' ≤ c + ε) (by linarith : c - ε ≤ c - ε') le_rfl) (ModuleCat.of K K)
        d := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  have := hψ'
  have := hψ
  -- Piece by piece, the Thom-pair readings of the characteristic maps of the two sizes agree.
  exact singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp _ K o
    _ _ _ d _ _ _ _ fun j _ ↦ by
      exact
        (h j).inv_singularHomologyMap_comp_negativeDiscCharacteristicMap_comp_sublevelPairInclusion
          hk (hf j) (hdim j) (hV j) hε' hεε' (hΘc j) (hΘf j) (ModuleCat.of K K) d

end Twisted

section Collars

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {ι : Type*}
  {E' H' P : ι → Type*} {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)]
  [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) 1 (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {n : ℕ∞ω} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M} (hn : n ≠ 0)
  (h : ∀ j, (i j).IsCriticalSubmanifold f) (hk : 1 ≤ n)
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : ∀ j, RiemannianMetric fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {κ : ι → Type u} [∀ j, Fintype (κ j)]
  (hV : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
    HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g j)))
  {Θ : ∀ j, TotalSpace (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) → M} {c ε ε' : ℝ}
  (hε' : 0 < ε') (hεε' : ε' ≤ ε)
  (hΘc : ∀ j, ContinuousOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j) ε))
  (hΘf : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j) ε,
    f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
  (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))

include hdim in
/-- *The characteristic maps of smaller negative disc bundles still decompose the homology across
the level.* Let $`i(j)` be finitely many critical submanifolds of a smooth function {lean}`f`, with
fibre metrics $`g(j)` on their normal bundles, and give the total space of the negative normal
spaces, labelled by any model fibre $`F''(j)`, the topology of a subspace of the normal bundle. Let
$`\Theta j` be continuous on the negative disc bundles $`D_{\varepsilon} j` with
$`f((\Theta j)(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` there, let
$`0 < \varepsilon' \le \varepsilon`, and let the bands $`f^{-1}[c - \varepsilon, c - \varepsilon']`
and $`f^{-1}[c + \varepsilon', c + \varepsilon]` be compact and free of critical points. If the
characteristic maps of the $`\Theta j` of size {lean}`ε` together induce an isomorphism
$`\bigoplus_j H_d(D_{\varepsilon} j, S_{\varepsilon} j) \cong H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`,
then so do those of size {lean}`ε'`. -/
theorem isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le
    [Finite ι] (F'' : ι → Type*) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcompact₁ : IsCompact (f ⁻¹' Icc (c - ε) (c - ε')))
    (hcompact₂ : IsCompact (f ⁻¹' Icc (c + ε') (c + ε)))
    (hreg₁ : ∀ x, c - ε ≤ f x → f x ≤ c - ε' → mfderiv I 𝓘(ℝ) f x ≠ 0)
    (hreg₂ : ∀ x, c + ε' ≤ f x → f x ≤ c + ε → mfderiv I 𝓘(ℝ) f x ≠ 0)
    {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] [HasFiniteBiproducts C]
    (R : C) (d : ℕ)
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (F'' j)
          fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
        fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h j).negativeDiscCharacteristicMap hn (g j) (F'' j) (hε'.trans_le hεε') (hΘc j)
          (hΘf j)) R d)) :
    letI : ∀ j, TopologicalSpace (TotalSpace (F'' j)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
      ((h j).negativeDiscCharacteristicMap hn (g j) (F'' j) hε'
        ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
        fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx)) R d) := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := subbundleTopology (P j) (F' := F'' j) ((h j).negativeNormalSpace hn (g j))
  have := hψ
  -- The characteristic maps `χ_ε' j` of size `ε'`.
  let χ' (j : ι) := (h j).negativeDiscCharacteristicMap hn (g j) (F'' j) hε'
    ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
    fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx)
  -- The inclusions `jm` of `({f ≤ c + ε'}, {f ≤ c - ε'})` and `km` of `({f ≤ c + ε}, {f ≤ c - ε})`
  -- into `({f ≤ c + ε}, {f ≤ c - ε'})` are isomorphisms on homology across the regular bands.
  let jm := sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε') (by linarith : c - ε' ≤ c + ε)
    le_rfl (by linarith : c + ε' ≤ c + ε)
  let km := sublevelPairInclusion f (by linarith : c - ε ≤ c + ε) (by linarith : c - ε' ≤ c + ε)
    (by linarith : c - ε ≤ c - ε') le_rfl
  have : IsIso (TopPair.singularHomologyMap jm R d) :=
    isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero hfs
      (by linarith : c - ε' ≤ c + ε') (by linarith : c + ε' ≤ c + ε) hcompact₂ hreg₂ R d
  have : IsIso (TopPair.singularHomologyMap km R d) := by
    rw [← show _ = TopPair.singularHomologyMap km R d from
      singularHomologySublevelPairIsoOfCollars_hom_comp_singularHomologyMap_sublevelPairInclusion
        hfs (by linarith : c - ε ≤ c - ε') (by linarith : c - ε' ≤ c + ε')
        (by linarith : c + ε' ≤ c + ε) hcompact₁ hcompact₂ hreg₁ hreg₂ R d]
    infer_instance
  -- The rescalings `φ j : (D_ε' j, S_ε' j) ⟶ (D_ε j, S_ε j)` are isomorphisms of pairs.
  let φ (j : ι) :=
    (h j).negativeNormalGaugeRescale hn (g j) (F'' j) (hdim j) hε' (hε'.trans_le hεε')
  have (j : ι) : IsIso (φ j) := (h j).isIso_negativeNormalGaugeRescale (hdim j) hε' _
  have : IsIso (biproduct.map fun j ↦ TopPair.singularHomologyMap (φ j) R d) :=
    (biproduct.mapIso fun j ↦ TopPair.singularHomologyMapIso R (asIso (φ j)) d).isIso_hom
  -- Piece by piece, `(χ_ε' j)_* ≫ jm_* = (φ j)_* ≫ (χ_ε j)_* ≫ km_*`.
  have hsq : (biproduct.desc fun j ↦ TopPair.singularHomologyMap (χ' j) R d) ≫
        TopPair.singularHomologyMap jm R d =
      biproduct.map (fun j ↦ TopPair.singularHomologyMap (φ j) R d) ≫
        (biproduct.desc fun j ↦ TopPair.singularHomologyMap
          ((h j).negativeDiscCharacteristicMap hn (g j) (F'' j) (hε'.trans_le hεε') (hΘc j)
            (hΘf j)) R d) ≫ TopPair.singularHomologyMap km R d := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    rw [biproduct.ι_desc_assoc, biproduct.ι_map_assoc, biproduct.ι_desc_assoc]
    unfold jm km
    exact (h j).singularHomologyMap_negativeDiscCharacteristicMap_comp_sublevelPairInclusion
      (hdim j) hε' hεε' (hΘc j) (hΘf j) R d
  have : IsIso ((biproduct.desc fun j ↦ TopPair.singularHomologyMap (χ' j) R d) ≫
      TopPair.singularHomologyMap jm R d) :=
    hsq ▸ inferInstance
  exact IsIso.of_isIso_comp_right (biproduct.desc fun j ↦ TopPair.singularHomologyMap (χ' j) R d)
    (TopPair.singularHomologyMap jm R d)

include hV in
/-- *The twisted homology across a level of several Morse–Bott submanifolds is compatible with the
deformation across regular bands.* In the setting of
{name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp_of_le`,
let {lean}`f` be smooth and let the bands $`f^{-1}[c - \varepsilon, c - \varepsilon']` and
$`f^{-1}[c + \varepsilon', c + \varepsilon]` be compact and free of critical points. If the
characteristic maps of size {lean}`ε` decompose the homology across the level in degree {lean}`d`,
so do those of size {lean}`ε'`
({name}`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le`), and the
identification
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong \bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu^- j) \otimes K)`
through the characteristic maps of size {lean}`ε` is the identification of
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K)` with
$`H_d(\{f \le c + \varepsilon'\}, \{f \le c - \varepsilon'\}; K)` obtained by cutting off these
regular collars ({name}`TauCeti.singularHomologySublevelPairIsoOfCollars`), followed by the
identification through the characteristic maps of size {lean}`ε'`. -/
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_eq_comp
    [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcompact₁ : IsCompact (f ⁻¹' Icc (c - ε) (c - ε')))
    (hcompact₂ : IsCompact (f ⁻¹' Icc (c + ε') (c + ε)))
    (hreg₁ : ∀ x, c - ε ≤ f x → f x ≤ c - ε' → mfderiv I 𝓘(ℝ) f x ≠ 0)
    (hreg₂ : ∀ x, c + ε' ≤ f x → f x ≤ c + ε → mfderiv I 𝓘(ℝ) f x ≠ 0) (d : ℕ)
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
        fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) (hε'.trans_le hεε') (hΘc j)
          (hΘf j)) (ModuleCat.of K K) d)) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le hn h hdim
      g hε' hεε' hΘc hΘf (fun j ↦ κ j → ℝ) hfs hcompact₁ hcompact₂ hreg₁ hreg₂
      (ModuleCat.of K K) d hψ
    haveI := hψ
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs (B := S)
        (F := fun j ↦ κ j → ℝ) (E := fun j s ↦ (h j).negativeNormalSpace hn (g j) s)
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ (h j).isFiberGauge_negativeNormalGauge (F' := κ j → ℝ) hn (g j) hk
          (fun _ ↦ hfs.contMDiffAt.of_le (by simp)) (hdim j) (hε'.trans_le hεε'))
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) (hε'.trans_le hεε')
          (hΘc j) (hΘf j)) d).hom =
      (singularHomologySublevelPairIsoOfCollars hfs (by linarith : c - ε ≤ c - ε')
          (by linarith : c - ε' ≤ c + ε') (by linarith : c + ε' ≤ c + ε) hcompact₁ hcompact₂
          hreg₁ hreg₂ (ModuleCat.of K K) d).hom ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs (B := S)
          (F := fun j ↦ κ j → ℝ) (E := fun j s ↦ (h j).negativeNormalSpace hn (g j) s)
          (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
          (fun j ↦ (h j).isFiberGauge_negativeNormalGauge (F' := κ j → ℝ) hn (g j) hk
            (fun _ ↦ hfs.contMDiffAt.of_le (by simp)) (hdim j) hε')
          (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
          (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε'
            ((hΘc j).mono ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε'))
            fun x hx ↦ hΘf j x ((h j).negativeDiscBundle_mono hn (P j) (g j) hεε' hx)) d).hom := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  have hψ' := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_le hn h hdim
    g hε' hεε' hΘc hΘf (fun j ↦ κ j → ℝ) hfs hcompact₁ hcompact₂ hreg₁ hreg₂
    (ModuleCat.of K K) d hψ
  have := hψ
  -- Both identifications, followed by the inclusions into `({f ≤ c + ε}, {f ≤ c - ε'})`, agree,
  -- and the inclusion of `({f ≤ c + ε'}, {f ≤ c - ε'})` is an isomorphism on homology since the
  -- band `f⁻¹[c + ε', c + ε]` is regular.
  have := isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero hfs
    (by linarith : c - ε' ≤ c + ε') (by linarith : c + ε' ≤ c + ε) hcompact₂ hreg₂
    (ModuleCat.of K K) d
  have key :=
    singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv_comp_eq_inv_comp_of_le
      hn h hk hdim g hV hε' hεε' hΘc hΘf K o (fun _ _ ↦ hfs.contMDiffAt.of_le (by simp)) d hψ' hψ
  have hΦ :=
    singularHomologySublevelPairIsoOfCollars_hom_comp_singularHomologyMap_sublevelPairInclusion hfs
      (by linarith : c - ε ≤ c - ε') (by linarith : c - ε' ≤ c + ε') (by linarith : c + ε' ≤ c + ε)
      hcompact₁ hcompact₂ hreg₁ hreg₂ (ModuleCat.of K K) d
  refine ((Iso.eq_comp_inv _).1 ((Iso.inv_comp_eq _).1 ((cancel_mono (TopPair.singularHomologyMap
    (sublevelPairInclusion f (by linarith : c - ε' ≤ c + ε') (by linarith : c - ε' ≤ c + ε) le_rfl
      (by linarith : c + ε' ≤ c + ε)) (ModuleCat.of K K) d)).1 ?_))).symm
  exact (Category.assoc _ _ _).trans ((_ ≫= hΦ).trans key.symm)

end Collars

end TauCeti.SmoothEmbedding
