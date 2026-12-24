/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Adjunction
public import TauCeti.Topology.Order.Sublevel
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Subbundle
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic map of the negative disc bundle

Let $`i : S \to M` be a critical submanifold of a function $`f` on a boundaryless manifold, with a
fibre metric $`g` on its normal bundle $`\nu`, and give the negative normal spaces $`\nu^-` the
topology of a subspace of $`\nu` ({name}`TauCeti.subbundleTopology`). For $`\varepsilon > 0` the
negative disc bundle
$`D_{\varepsilon} = \{v \in \nu^- \mid -\tfrac{1}{2}\operatorname{Hess}_s(v, v) \le \varepsilon\}`
and its boundary $`S_{\varepsilon}` are the disc and sphere bundles of the fibre gauge
$`\rho_{\varepsilon}(v) = \sqrt{-\tfrac{1}{2}\operatorname{Hess}_s(v, v) / \varepsilon}` on $`\nu^-`
({forward}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGauge`,
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge)}`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`,
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge)}`IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge`,
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge)}`IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge`).

A map $`\Theta` from the total space of $`\nu` to $`M` which is continuous on $`D_{\varepsilon}` and
puts $`f` in the Morse–Bott normal form
$`f(\Theta(v)) = c + \tfrac{1}{2}\operatorname{Hess}_s(v, v)` there sends $`D_{\varepsilon}` below
the level $`c` and $`S_{\varepsilon}` into the level $`c - \varepsilon`. So it is a map of pairs
$`(D_{\rho_{\varepsilon}}(\nu^-), S_{\rho_{\varepsilon}}(\nu^-)) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`,
the characteristic map of $`\Theta`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap)}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`),
whose restriction to $`S_{\varepsilon}` attaches $`D_{\varepsilon}` to the lower sublevel. It is the
case $`U = \{f \le c + \varepsilon\}` of the map of pairs
$`(D_{\rho_{\varepsilon}}(\nu^-), S_{\rho_{\varepsilon}}(\nu^-)) \longrightarrow (U, \{f \le c - \varepsilon\})`
given by $`\Theta`, for any set $`U` containing $`\{f \le c - \varepsilon\}` and
$`\Theta (D_{\varepsilon})`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscAttachingMap)}`IsCriticalSubmanifold.negativeDiscAttachingMap`);
for instance $`U` can be the lower sublevel with the disc bundles of several critical submanifolds
attached. It is the only map of pairs into $`(U, \{f \le c - \varepsilon\})` which is $`\Theta` on
$`D_{\varepsilon}`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.eq_negativeDiscAttachingMap)}`IsCriticalSubmanifold.eq_negativeDiscAttachingMap`),
and its range is the preimage of $`\Theta (D_{\varepsilon})`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.range_negativeDiscAttachingMap_fst)}`IsCriticalSubmanifold.range_negativeDiscAttachingMap_fst`).
If $`\Theta` is injective on $`D_{\varepsilon}` and $`D_{\varepsilon}` is compact, $`\Theta` embeds
$`D_{\varepsilon}` in $`M` as a closed set
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isClosedEmbedding_domRestrict_negativeNormalGauge)}`IsCriticalSubmanifold.isClosedEmbedding_domRestrict_negativeNormalGauge`
and
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isClosedEmbedding_negativeDiscAttachingMap_fst)}`IsCriticalSubmanifold.isClosedEmbedding_negativeDiscAttachingMap_fst`),
and it carries a point of $`D_{\varepsilon}` into $`\{f \le c - \varepsilon\}` exactly when the
point lies in $`S_{\varepsilon}`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le)}`IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le`).
Over a compact Morse–Bott submanifold $`D_{\varepsilon}` is compact
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.compactSpace_gaugeDiscBundle_negativeNormalGauge)}`IsNondegenerateCriticalSubmanifold.compactSpace_gaugeDiscBundle_negativeNormalGauge`).

Crossing the level of a compact Morse–Bott submanifold, for any smooth normal form there is an
$`\varepsilon_0 > 0` such that for $`0 < \varepsilon < \varepsilon_0` with the band
$`f^{-1}[c - \varepsilon, c + \varepsilon]` compact and all its critical points on $`i`, the
characteristic map is an isomorphism on relative singular homology and cohomology
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`
and
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_isIso_singularCohomologyMap_negativeDiscCharacteristicMap`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`, in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair`). It is the only map of pairs
whose map of ambient spaces is $`\Theta`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.eq_negativeDiscCharacteristicMap)}`IsCriticalSubmanifold.eq_negativeDiscCharacteristicMap`),
so composites of maps of pairs, such as those induced by a diffeomorphism of $`M`, can be compared
with it through their values on $`D_{\varepsilon}`. A homotopy from $`\Theta` to another normal form
$`\Theta'` on a neighbourhood of $`D_{\varepsilon}`, along which $`f` keeps its value at each point,
is a homotopy of maps of pairs between their characteristic maps
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.nonempty_homotopy_negativeDiscCharacteristicMap_of_homotopy)}`IsCriticalSubmanifold.nonempty_homotopy_negativeDiscCharacteristicMap_of_homotopy`),
so the two induce the same maps on relative homology and cohomology.

The model fibre labelling the total space of $`\nu^-` is a free parameter: the subspace topology and
the gauge do not see it. For two labels the identity on vectors is an isomorphism of the disc-sphere
pairs
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairModelIso)}`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`)
through which the two characteristic maps of $`\Theta` agree
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap)}`IsCriticalSubmanifold.negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap`),
also read on relative singular homology and cohomology
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.singularHomologyMap_negativeDiscCharacteristicMap_eq_comp)}`IsCriticalSubmanifold.singularHomologyMap_negativeDiscCharacteristicMap_eq_comp`,
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.singularCohomologyMap_negativeDiscCharacteristicMap_eq_comp)}`IsCriticalSubmanifold.singularCohomologyMap_negativeDiscCharacteristicMap_eq_comp`).
This lets the characteristic maps be read with a model fibre in the universe of $`M`, as the
orientation-twisted homology of disc-sphere pairs requires, while the vector bundle structure of
$`\nu^-` is built from frames indexed by {forward_lean}`Fin r`.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorem 15.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace SmoothEmbedding

section Gauge

variable {E S : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0) {P F' : Type*}

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold f)
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)

/-- The *gauge of the negative disc bundle* of size {lean}`ε` of a critical submanifold, relative to
a fibre metric {lean}`g` on its normal spaces: the function
$`v \mapsto \sqrt{-\tfrac{1}{2}\operatorname{Hess}_s(v, v) / \varepsilon}` on the total space of the
negative normal spaces $`\nu^- s`, where $`\operatorname{Hess}_s` is the normal Hessian. For
$`\varepsilon > 0` it is a fibre gauge
({forward}`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`) whose disc and sphere bundles
are the negative disc and sphere bundles of size {lean}`ε`
({forward}`IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge`). The model fibre
{lean}`F'` of the total space plays no role. -/
def negativeNormalGauge (F' : Type*) (ε : ℝ) :
    TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g s) → ℝ :=
  fun v ↦ √(-(2⁻¹ * h.normalHessian hn v.proj v.snd v.snd) / ε)

@[simp]
theorem negativeNormalGauge_apply {ε : ℝ}
    (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) :
    h.negativeNormalGauge hn g F' ε v = √(-(2⁻¹ * h.normalHessian hn v.proj v.snd v.snd) / ε) :=
  (rfl)

variable {h g}

/-- A vector of the negative normal bundle lies in the disc bundle of the gauge of size
$`\varepsilon > 0` exactly when, as a normal vector, it lies in the negative disc bundle of size
{lean}`ε`. -/
theorem mem_gaugeDiscBundle_negativeNormalGauge {ε : ℝ} (hε : 0 < ε)
    {v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s} :
    v ∈ gaugeDiscBundle (h.negativeNormalGauge hn g F' ε) ↔
      (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε := by
  rw [mem_gaugeDiscBundle, negativeNormalGauge_apply, Real.sqrt_le_one, div_le_one hε,
    mem_negativeDiscBundle]
  exact (and_iff_right v.snd.property).symm

/-- A vector of the negative normal bundle lies in the sphere bundle of the gauge of size
$`\varepsilon > 0` exactly when, as a normal vector, it lies in the negative sphere bundle of size
{lean}`ε`. -/
theorem mem_gaugeSphereBundle_negativeNormalGauge {ε : ℝ} (hε : 0 < ε)
    {v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s} :
    v ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F' ε) ↔
      (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeSphereBundle hn P g ε := by
  rw [mem_gaugeSphereBundle, negativeNormalGauge_apply, Real.sqrt_eq_one, div_eq_one_iff_eq hε.ne',
    mem_negativeSphereBundle]
  exact (and_iff_right v.snd.property).symm

variable (h g) in
/-- The inclusion of the negative normal bundle into the normal bundle carries the disc bundle of
the gauge of size $`\varepsilon > 0` onto the negative disc bundle of size {lean}`ε`. -/
theorem image_gaugeDiscBundle_negativeNormalGauge {ε : ℝ} (hε : 0 < ε) :
    (fun v : TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g s) ↦
        (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)) ''
      gaugeDiscBundle (h.negativeNormalGauge hn g F' ε) = h.negativeDiscBundle hn P g ε := by
  ext x
  refine ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 hv,
    fun hx ↦ ⟨⟨x.proj, ⟨x.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx⟩⟩,
      (mem_gaugeDiscBundle_negativeNormalGauge hn hε).2 hx, rfl⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [IsManifold J 1 S]

variable (h g) in
/-- *The gauge of the negative disc bundle is a fibre gauge.* Let {lean}`i` be a critical
submanifold of a function {lean}`f` which is $`C^2` along it, with a fibre metric {lean}`g` on its
normal bundle, and give the negative normal spaces the topology of a subspace of the normal bundle.
For $`\varepsilon > 0` the function
$`v \mapsto \sqrt{-\tfrac{1}{2}\operatorname{Hess}_s(v, v) / \varepsilon}` is continuous, positively
homogeneous on each fibre and positive off the zero section, since the normal Hessian is negative
definite on the negative normal spaces. -/
theorem isFiberGauge_negativeNormalGauge (hk : 1 ≤ n) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hdim : Module.finrank ℝ E'' = Module.finrank ℝ E - Module.finrank ℝ E') {ε : ℝ}
    (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := subbundleTopology E'' (F' := F') (h.negativeNormalSpace hn g)
    IsFiberGauge (h.negativeNormalGauge hn g F' ε) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := subbundleTopology E'' (F' := F') (h.negativeNormalSpace hn g)
  have : IsManifold I (0 + 2) M := by simpa using ‹IsManifold I 2 M›
  have : IsManifold J (0 + 1) S := by simpa using ‹IsManifold J 1 S›
  have hH := h.contMDiff_normalHessian_apply_self hn (k := 0) (by simpa using hk)
    (fun s ↦ by simpa using hf s) hdim
  rw [show h.negativeNormalGauge hn g F' ε = _ from funext (negativeNormalGauge_apply hn h g)]
  refine isFiberGauge_sqrt ?_ (fun {t} _ v ↦ ?_) fun {v} hv ↦ ?_
  · -- The quadratic form of the normal Hessian is continuous on the normal bundle, which contains
    -- the negative normal spaces as a subspace.
    exact ((continuous_const.mul (hH.continuous.comp
      (isEmbedding_totalSpace_subbundle E'' F' _).continuous)).neg).div_const ε
  · simp only [TotalSpace.mk', Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · have hneg := h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g v.snd.property
      fun h0 ↦ hv (Subtype.ext h0)
    exact div_pos (by linarith) hε

end IsCriticalSubmanifold

end Gauge

section CharacteristicMap

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M}
  (hn : n ≠ 0) {P : Type*}

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold f)
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ}

omit [FiniteDimensional ℝ E] in
variable {h g F'} in
/-- A vector of the disc bundle of the gauge of size $`\varepsilon > 0` is carried by a Morse–Bott
normal form {lean}`Θ` into the lower sublevel $`\{f \le c - \varepsilon\}` exactly when it lies in
the sphere bundle of the gauge. -/
theorem mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le (hε : 0 < ε)
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s}
    (hv : v ∈ gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
    v ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F' ε) ↔ f (Θ ⟨v.proj, v.snd⟩) ≤ c - ε := by
  rw [mem_gaugeSphereBundle_negativeNormalGauge hn hε (P := P)]
  exact mem_negativeSphereBundle_iff_apply_le hΘf
    ((mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 hv)

omit [FiniteDimensional ℝ E] in
/-- If {lean}`Θ` is continuous and injective on the negative disc bundle of size $`\varepsilon > 0`,
and the disc bundle of the gauge of size {lean}`ε` is compact, then $`v \mapsto \Theta v` embeds the
disc bundle of the gauge into {lean}`M` as a closed subset. -/
theorem isClosedEmbedding_domRestrict_negativeNormalGauge [T2Space M] (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘi : InjOn Θ (h.negativeDiscBundle hn P g ε)) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    CompactSpace (gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) →
      IsClosedEmbedding ((gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)).domRestrict
        fun v ↦ Θ ⟨v.proj, v.snd⟩) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro _
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε (P := P)).1 v.property
  exact (hΘc.comp_continuous ((isEmbedding_totalSpace_subbundle P F'
    (h.negativeNormalSpace hn g)).continuous.comp continuous_subtypeVal) hD).isClosedEmbedding
      fun v w hvw ↦ Subtype.ext (injective_totalSpace_subbundle P F' _ (hΘi (hD v) (hD w) hvw))

/-- The *characteristic map of the negative disc bundle with values in a set {lean}`U`.* Let
{lean}`Θ` be a map from the total space of the normal bundle of a critical submanifold to {lean}`M`
which is continuous on the negative disc bundle $`D_{\varepsilon}`, $`\varepsilon > 0`, and puts
{lean}`f` in the Morse–Bott normal form
$`f(\Theta(v)) = c + \tfrac{1}{2}\operatorname{Hess}_s(v, v)` there, and let {lean}`U` be a set
containing the lower sublevel $`\{f \le c - \varepsilon\}` and the image
$`\Theta (D_{\varepsilon})`. Give the negative normal spaces the topology of a subspace of the
normal bundle. Then $`v \mapsto \Theta v` is the map of pairs
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (U, \{f \le c - \varepsilon\})` from the
disc-sphere pair of the gauge $`\rho` = {name}`IsCriticalSubmanifold.negativeNormalGauge` of size
{lean}`ε`, whose disc and sphere bundles are $`D_{\varepsilon}` and $`S_{\varepsilon}`: the normal
form puts the boundary $`S_{\varepsilon}` on the level $`c - \varepsilon`. Such maps attach the
negative disc bundles to $`\{f \le c - \varepsilon\}` inside {lean}`U`.

For $`U = \{f \le c + \varepsilon\}` it is the characteristic map of {lean}`Θ`
({forward}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), and enlarging {lean}`U` composes
it with the inclusion
({forward}`IsCriticalSubmanifold.negativeDiscAttachingMap_comp_ofInclusionMap`). -/
def negativeDiscAttachingMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
      TopPair.ofInclusion (X := TopCat.of M) hXU :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨Θ ⟨v.val.proj, v.val.snd⟩, hDU (mem_image_of_mem Θ (hD v))⟩,
      (hΘc.comp_continuous ((isEmbedding_totalSpace_subbundle P F'
        (h.negativeNormalSpace hn g)).continuous.comp continuous_subtypeVal) hD).subtype_mk _⟩
    fun v hv ↦ (mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le hn hε hΘf v.property).1 hv

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_negativeDiscAttachingMap_fst_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ := by
  simp [negativeDiscAttachingMap]

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_negativeDiscAttachingMap_snd_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.snd (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ := by
  simp [negativeDiscAttachingMap]

omit [FiniteDimensional ℝ E] in
/-- A map of pairs
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (U, \{f \le c - \varepsilon\})` which is
{lean}`Θ` on the disc bundle is the characteristic map of {lean}`Θ` with values in {lean}`U`. -/
theorem eq_negativeDiscAttachingMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
        TopPair.ofInclusion (X := TopCat.of M) hXU,
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
        (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, v.val.snd⟩) →
      ψ = h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro ψ hψ
  refine TopPair.hom_ext_of_fst _ ?_
  ext v
  exact Subtype.ext ((hψ v).trans
    (h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU v).symm)

omit [FiniteDimensional ℝ E] in
/-- Followed by the inclusion
$`(U, \{f \le c - \varepsilon\}) \longrightarrow (U', \{f \le c - \varepsilon\})` into a larger set
{lean}`U'`, the characteristic map of {lean}`Θ` with values in {lean}`U` is the one with values in
{lean}`U'`.
-/
@[simp, reassoc]
theorem negativeDiscAttachingMap_comp_ofInclusionMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U U' : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U)
    (hUU' : U ⊆ U') :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU ≫
        TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) hXU (hXU.trans hUU')
          (ContinuousMap.inclusion hUU') (fun _ hx ↦ hx) =
      h.negativeDiscAttachingMap hn g F' hε hΘc hΘf (hXU.trans hUU') (hDU.trans hUU') := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  refine h.eq_negativeDiscAttachingMap hn g F' hε hΘc hΘf _ _ _ fun v ↦ ?_
  rw [TopPair.Hom.fst_comp]
  exact (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply (X := TopCat.of M)
    (Y := TopCat.of M) (hst := hXU) (hst' := hXU.trans hUU') _ _ _)).trans
      (h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU v)

omit [FiniteDimensional ℝ E] in
/-- The range of {name}`IsCriticalSubmanifold.negativeDiscAttachingMap` is the image of the negative
disc bundle under {lean}`Θ`. -/
theorem range_negativeDiscAttachingMap_fst (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    range (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU)) =
      Subtype.val ⁻¹' (Θ '' h.negativeDiscBundle hn P g ε) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  ext u
  have hφ := h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU
  refine ⟨?_, fun ⟨x, hx, hxu⟩ ↦ ⟨⟨⟨x.proj,
    ⟨x.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx⟩⟩,
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).2 hx⟩, Subtype.ext ((hφ _).trans hxu)⟩⟩
  rintro ⟨v, rfl⟩
  exact ⟨_, (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property, (hφ v).symm⟩

omit [FiniteDimensional ℝ E] in
/-- If {lean}`Θ` is injective on the negative disc bundle, and the disc bundle of the gauge is
compact, then {name}`IsCriticalSubmanifold.negativeDiscAttachingMap` is a closed embedding of it. -/
theorem isClosedEmbedding_negativeDiscAttachingMap_fst [T2Space M] (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘi : InjOn Θ (h.negativeDiscBundle hn P g ε))
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    CompactSpace (gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) →
      IsClosedEmbedding
        (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU)) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro hc
  -- Followed by the inclusion of `U` into `M`, the map is `v ↦ Θ v`.
  have hM : Subtype.val ∘ TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) =
      (gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)).domRestrict fun v ↦ Θ ⟨v.proj, v.snd⟩ :=
    funext (h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU)
  exact .of_comp .subtypeVal
    (hM ▸ h.isClosedEmbedding_domRestrict_negativeNormalGauge hn g F' hε hΘc hΘi hc)

/-- The *characteristic map of the negative disc bundle* through a Morse–Bott normal form. Let
{lean}`Θ` be a map from the total space of the normal bundle of a critical submanifold to {lean}`M`
which is continuous on the negative disc bundle $`D_{\varepsilon}`, $`\varepsilon > 0`, and puts
{lean}`f` in the Morse–Bott normal form
$`f(\Theta(v)) = c + \tfrac{1}{2}\operatorname{Hess}_s(v, v)` there. Give the negative normal spaces
the topology of a subspace of the normal bundle. Then $`v \mapsto \Theta v` is the map of pairs
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
from the disc-sphere pair of the gauge $`\rho` = {name}`IsCriticalSubmanifold.negativeNormalGauge`
of size {lean}`ε`, whose disc and sphere bundles are $`D_{\varepsilon}` and $`S_{\varepsilon}`: the
normal form puts $`D_{\varepsilon}` below the level {lean}`c` and its boundary $`S_{\varepsilon}` on
the level $`c - \varepsilon`. It is {name}`IsCriticalSubmanifold.negativeDiscAttachingMap` with
values in $`\{f \le c + \varepsilon\}`.

For a smooth normal form across the level of a compact Morse–Bott submanifold there is an
$`\varepsilon_0 > 0` such that for $`0 < \varepsilon < \varepsilon_0` with the band
$`f^{-1}[c - \varepsilon, c + \varepsilon]` compact and all its critical points on {lean}`i`, it is
an isomorphism on relative singular homology and cohomology
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`
and
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_isIso_singularCohomologyMap_negativeDiscCharacteristicMap`,
in the namespace {name}`IsNondegenerateCriticalSubmanifold`). -/
def negativeDiscCharacteristicMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
      sublevelPair f (a := c - ε) (b := c + ε) (by linarith) :=
  h.negativeDiscAttachingMap hn g F' hε hΘc hΘf (sublevel_mono f (by linarith))
    (image_subset_iff.2 fun _ hx ↦ (apply_le_of_mem_negativeDiscBundle hΘf hx).trans (by linarith))

@[simp]
theorem coe_negativeDiscCharacteristicMap_fst_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.fst (h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ :=
  h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf _ _

@[simp]
theorem coe_negativeDiscCharacteristicMap_snd_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.snd (h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ :=
  h.coe_negativeDiscAttachingMap_snd_apply hn g F' hε hΘc hΘf _ _

/-- A map of pairs
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
which is {lean}`Θ` on the disc bundle is the characteristic map of {lean}`Θ`. -/
theorem eq_negativeDiscCharacteristicMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
        sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
        (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, v.val.snd⟩) →
      ψ = h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf :=
  h.eq_negativeDiscAttachingMap hn g F' hε hΘc hΘf _ _

omit [FiniteDimensional ℝ E] in
/-- The gauge of the negative disc bundle does not see the model fibre labelling the total space
of the negative normal spaces. -/
theorem negativeNormalGauge_mk' (F₁ F₂ : Type*) (ε : ℝ)
    (v : TotalSpace F₁ fun s ↦ h.negativeNormalSpace hn g s) :
    h.negativeNormalGauge hn g F₂ ε (TotalSpace.mk' F₂ v.proj v.snd) =
      h.negativeNormalGauge hn g F₁ ε v := by
  simp only [negativeNormalGauge_apply]

omit [FiniteDimensional ℝ E] in
variable (P) in
/-- *The negative disc-sphere pair does not depend on the model fibre.* For two model fibres
{lean}`F₁` and {lean}`F₂` labelling the total space of the negative normal spaces, each with the
topology of a subspace of the normal bundle, the identity on vectors
({name}`TauCeti.subbundleTotalSpaceModelHomeomorph`) is an isomorphism between the disc-sphere pairs
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-))` of the gauges $`\rho` =
{name}`IsCriticalSubmanifold.negativeNormalGauge` of size {lean}`ε`: the isomorphism of disc-sphere
pairs ({name}`TauCeti.gaugeDiscSpherePairIsoOfFiberwise`) of the identity of every fibre. It carries
the characteristic map of a Morse–Bott normal form for the label {lean}`F₁` to the one for
{lean}`F₂`
({forward}`IsCriticalSubmanifold.negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap`).
So a statement about characteristic maps proved for one label, such as {forward_lean}`Fin r → ℝ`,
holds for every other, for instance for a model fibre in the universe of the manifold, as the
orientation-twisted homology of disc-sphere pairs requires
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair")}`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`).
-/
def negativeDiscSpherePairModelIso (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F₁ ε) ≅
      gaugeDiscSpherePair (h.negativeNormalGauge hn g F₂ ε) :=
  letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  -- The hypotheses are elaborated against their expected types, which mention
  -- `ContinuousLinearEquiv.refl`, so that the `_hom` and `_inv` simp lemmas of
  -- `gaugeDiscSpherePairIsoOfFiberwise` match this isomorphism.
  gaugeDiscSpherePairIsoOfFiberwise (φ := fun _ ↦ ContinuousLinearEquiv.refl ℝ _)
    ((subbundleTotalSpaceModelHomeomorph P F₁ F₂ _).continuous.congr
      (subbundleTotalSpaceModelHomeomorph_apply P F₁ F₂ _))
    ((subbundleTotalSpaceModelHomeomorph P F₂ F₁ _).continuous.congr
      (subbundleTotalSpaceModelHomeomorph_apply P F₂ F₁ _))
    (fun v ↦ Eq.trans rfl (h.negativeNormalGauge_mk' hn g F₁ F₂ ε v))
    (fun v ↦ Eq.trans rfl (h.negativeNormalGauge_mk' hn g F₂ F₁ ε v))

omit [FiniteDimensional ℝ E] in
variable (P) in
@[simp]
theorem coe_negativeDiscSpherePairModelIso_hom_fst_apply (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F₁ ε),
      (TopPair.Hom.fst (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom v).val =
        TotalSpace.mk' F₂ v.val.proj v.val.snd := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  intro v
  rw [negativeDiscSpherePairModelIso, gaugeDiscSpherePairIsoOfFiberwise_hom]
  exact coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply _ _ v

omit [FiniteDimensional ℝ E] in
variable (P) in
@[simp]
theorem coe_negativeDiscSpherePairModelIso_hom_snd_apply (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    ∀ v : gaugeSphereBundle (h.negativeNormalGauge hn g F₁ ε),
      (TopPair.Hom.snd (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom v).val =
        TotalSpace.mk' F₂ v.val.proj v.val.snd := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  intro v
  rw [negativeDiscSpherePairModelIso, gaugeDiscSpherePairIsoOfFiberwise_hom]
  exact coe_gaugeDiscSpherePairMapOfFiberwise_snd_apply _ _ v

omit [FiniteDimensional ℝ E] in
variable (P) in
/-- The inverse morphism of the relabelling $`F_1 \to F_2` of the negative disc-sphere pair is the
relabelling $`F_2 \to F_1`, so the component lemmas of the relabelling apply to it. -/
@[simp]
theorem negativeDiscSpherePairModelIso_inv (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).inv =
      (h.negativeDiscSpherePairModelIso hn P g F₂ F₁ ε).hom := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  simp only [negativeDiscSpherePairModelIso, gaugeDiscSpherePairIsoOfFiberwise_inv,
    gaugeDiscSpherePairIsoOfFiberwise_hom, ContinuousLinearEquiv.refl_symm]

omit [FiniteDimensional ℝ E] in
variable (P) in
/-- The inverse of the relabelling $`F_1 \to F_2` of the negative disc-sphere pair is the
relabelling $`F_2 \to F_1`. -/
@[simp]
theorem negativeDiscSpherePairModelIso_symm (F₁ F₂ : Type*) (ε : ℝ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).symm =
      h.negativeDiscSpherePairModelIso hn P g F₂ F₁ ε :=
  Iso.ext (h.negativeDiscSpherePairModelIso_inv hn P g F₁ F₂ ε)

/-- *The characteristic map of a normal form for two model fibres.* The relabelling of the negative
disc-sphere pair from the model fibre {lean}`F₁` to {lean}`F₂`
({name}`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`) followed by the characteristic map of
{lean}`Θ` for {lean}`F₂` is the characteristic map of {lean}`Θ` for {lean}`F₁`. -/
@[reassoc (attr := simp)]
theorem negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap (F₁ F₂ : Type*)
    (hε : 0 < ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom ≫
        h.negativeDiscCharacteristicMap hn g F₂ hε hΘc hΘf =
      h.negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf := by
  let := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
  let := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
  refine h.eq_negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf _ fun v ↦ ?_
  rw [TopPair.Hom.fst_comp]
  refine (h.coe_negativeDiscCharacteristicMap_fst_apply hn g F₂ hε hΘc hΘf
    (TopPair.Hom.fst (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε).hom v)).trans ?_
  rw [coe_negativeDiscSpherePairModelIso_hom_fst_apply]

/-- On relative singular homology, the characteristic map of {lean}`Θ` for the model fibre
{lean}`F₁` is the relabelling isomorphism to {lean}`F₂`
({name}`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`) followed by the characteristic map of
{lean}`Θ` for {lean}`F₂`. -/
@[reassoc]
theorem singularHomologyMap_negativeDiscCharacteristicMap_eq_comp (F₁ F₂ : Type*)
    (hε : 0 < ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf) R k =
      (TopPair.singularHomologyMapIso R (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε) k).hom ≫
        TopPair.singularHomologyMap (h.negativeDiscCharacteristicMap hn g F₂ hε hΘc hΘf) R k := by
  rw [TopPair.singularHomologyMapIso_hom, ← TopPair.singularHomologyMap_comp,
    negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap]

/-- On relative singular cohomology, the characteristic map of {lean}`Θ` for the model fibre
{lean}`F₁` is the characteristic map of {lean}`Θ` for {lean}`F₂` followed by the relabelling
isomorphism from {lean}`F₂` ({name}`IsCriticalSubmanifold.negativeDiscSpherePairModelIso`). -/
@[reassoc]
theorem singularCohomologyMap_negativeDiscCharacteristicMap_eq_comp (F₁ F₂ : Type*)
    (hε : 0 < ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type*} [Category C] [Limits.HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    letI := subbundleTopology P (F' := F₁) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P (F' := F₂) (h.negativeNormalSpace hn g)
    TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
        (h.negativeDiscCharacteristicMap hn g F₁ hε hΘc hΘf) k =
      TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
          (h.negativeDiscCharacteristicMap hn g F₂ hε hΘc hΘf) k ≫
        (TopPair.singularCohomologyMapIso R K N
          (h.negativeDiscSpherePairModelIso hn P g F₁ F₂ ε) k).hom := by
  rw [TopPair.singularCohomologyMapIso_hom, ← TopPair.singularCohomologyMap_comp,
    negativeDiscSpherePairModelIso_hom_comp_negativeDiscCharacteristicMap]

/-- *Normal forms joined by a homotopy fixing {lean}`f` have homotopic characteristic maps.* Let
{lean}`Θ` and {lean}`Θ'` be maps from the total space of the normal bundle to {lean}`M` which are
continuous on the negative disc bundle $`D_{\varepsilon}`, $`\varepsilon > 0`, and put {lean}`f` in
the Morse–Bott normal form $`f(\Theta(v)) = c + \tfrac{1}{2}\operatorname{Hess}_s(v, v)` there. Let
{lean}`H` be a homotopy from {lean}`Θ` to {lean}`Θ'` on a set {lean}`W` containing
$`D_{\varepsilon}`, along which {lean}`f` keeps its value at each point:
$`f(H(t, v)) = f(\Theta(v))`. Then the characteristic maps
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
of {lean}`Θ` and {lean}`Θ'` are homotopic as maps of pairs: along {lean}`H`, the disc bundle stays
below the level {lean}`c` and its boundary on the level $`c - \varepsilon`. -/
theorem nonempty_homotopy_negativeDiscCharacteristicMap_of_homotopy
    {Θ' : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ'c : ContinuousOn Θ' (h.negativeDiscBundle hn P g ε))
    (hΘ'f : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ' x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {W : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hW : h.negativeDiscBundle hn P g ε ⊆ W) (H : C(unitInterval × W, M))
    (hH₀ : ∀ v, H (0, v) = Θ v) (hH₁ : ∀ v, H (1, v) = Θ' v)
    (hHf : ∀ t v, f (H (t, v)) = f (Θ v)) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    Nonempty (TopPair.Homotopy (h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf)
      (h.negativeDiscCharacteristicMap hn g F' hε hΘ'c hΘ'f)) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  -- The vectors of the disc bundle of the gauge, read in the normal bundle, lie in `D_ε ⊆ W`.
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  have hι : Continuous fun v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε) ↦
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) :=
    (isEmbedding_totalSpace_subbundle P F' _).continuous.comp continuous_subtypeVal
  -- Along `H` the disc bundle of the gauge stays below the level `c`.
  have hGm (p : unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
      H (p.1, ⟨_, hW (hD p.2)⟩) ∈ {y | f y ≤ c + ε} := by
    rw [mem_ofPred_eq, hHf]
    exact (apply_le_of_mem_negativeDiscBundle hΘf (hD p.2)).trans (by linarith)
  let G : C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε), {y | f y ≤ c + ε}) :=
    ⟨fun p ↦ ⟨H (p.1, ⟨_, hW (hD p.2)⟩), hGm p⟩, (H.continuous.comp (continuous_fst.prodMk
      ((hι.comp continuous_snd).subtype_mk fun p ↦ hW (hD p.2)))).subtype_mk hGm⟩
  -- It keeps the sphere bundle in the lower sublevel `{f ≤ c - ε}`.
  have hGs (τ : unitInterval) (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε))
      (hv : (v : TotalSpace F' _) ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F' ε)) :
      (G (τ, v) : M) ∈ {y | f y ≤ c - ε} := by
    rw [mem_ofPred_eq]
    exact (hHf τ _).trans_le
      ((mem_gaugeSphereBundle_negativeNormalGauge_iff_apply_le hn hε hΘf v.property).1 hv)
  let F : ContinuousMap.Homotopy (G.curry 0) (G.curry 1) := ⟨G, fun _ ↦ rfl, fun _ ↦ rfl⟩
  -- The ends of the homotopy of pairs are the two characteristic maps, by their values on `D_ε`.
  have e₀ := h.eq_negativeDiscCharacteristicMap hn g F' hε hΘc hΘf
    (TopPair.ofInclusionMap (gaugeSphereBundle_subset_gaugeDiscBundle _)
      (sublevel_mono f (by linarith : c - ε ≤ c + ε)) (G.curry 0) fun x hx ↦ hGs 0 x hx)
    fun v ↦ (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply
      (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s))
      (Y := TopCat.of M) _ _ v)).trans (hH₀ _)
  have e₁ := h.eq_negativeDiscCharacteristicMap hn g F' hε hΘ'c hΘ'f
    (TopPair.ofInclusionMap (gaugeSphereBundle_subset_gaugeDiscBundle _)
      (sublevel_mono f (by linarith : c - ε ≤ c + ε)) (G.curry 1) fun x hx ↦ hGs 1 x hx)
    fun v ↦ (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply
      (X := TopCat.of (TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s))
      (Y := TopCat.of M) _ _ v)).trans (hH₁ _)
  rw [← e₀, ← e₁]
  exact ⟨TopPair.ofInclusionHomotopy (F := F) fun τ x hx ↦ hGs τ x hx⟩

end IsCriticalSubmanifold

end CharacteristicMap

section Compact

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsNondegenerateCriticalSubmanifold

/-- *The disc bundle of the gauge of the negative disc bundle is compact* over a compact Morse–Bott
submanifold. Let $`i : S \to M` be a nondegenerate critical submanifold of a smooth function, with
{lean}`S` compact and Hausdorff, let {lean}`g` be a smooth fibre metric on its normal bundle, and
give the negative normal spaces the topology of a subspace of the normal bundle. Then for
$`\varepsilon > 0` the disc bundle of the gauge {name}`IsCriticalSubmanifold.negativeNormalGauge` of
size {lean}`ε`, which is the negative disc bundle $`D_{\varepsilon}`
({name}`isCompact_negativeDiscBundle`), is compact. -/
theorem compactSpace_gaugeDiscBundle_negativeNormalGauge [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    CompactSpace (gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  refine isCompact_iff_compactSpace.1 <|
    (isEmbedding_totalSpace_subbundle P F' _).isCompact_iff.2 ?_
  rw [IsCriticalSubmanifold.image_gaugeDiscBundle_negativeNormalGauge hn _ _ hε]
  exact h.isCompact_negativeDiscBundle hn hfs hdim g ε

end IsNondegenerateCriticalSubmanifold

end Compact

end SmoothEmbedding

end TauCeti
