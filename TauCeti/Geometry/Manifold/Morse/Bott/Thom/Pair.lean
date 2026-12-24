/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Geometry.Manifold.Morse.Bott.Adjunction
public import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
public import TauCeti.Geometry.Manifold.Morse.Bott.Homology
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Topology.VectorBundle.Attachment
public import TauCeti.Topology.VectorBundle.Subbundle
public import TauCeti.Topology.Order.Sublevel
import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Family
import TauCeti.Geometry.Manifold.Morse.Deformation.Cohomology
import TauCeti.Topology.VectorBundle.Riemannian.FiniteDimensional
import TauCeti.Topology.VectorBundle.Thom.Attachment.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The negative disc bundle and the Thom pair of the negative normal bundle

Let $`i : S \to M` be a critical submanifold of a function $`f` on a boundaryless manifold, and let
$`g` be a fibre metric on its normal bundle $`\nu`. The metric selects the negative normal spaces
$`\nu^-`, on which the normal Hessian $`\operatorname{Hess}_s` is negative definite
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalSpace`). For $`\varepsilon > 0`
the negative disc bundle
$`D_{\varepsilon} = \{v \in \nu^- \mid -\tfrac{1}{2} \operatorname{Hess}_s(v, v) \le \varepsilon\}`
({name}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscBundle`) and its boundary, the
negative sphere bundle
$`S_{\varepsilon} = \{v \in D_{\varepsilon} \mid -\tfrac{1}{2} \operatorname{Hess}_s(v, v) = \varepsilon\}`,
form the negative disc-sphere pair $`(D_{\varepsilon}, S_{\varepsilon})`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePair)}`IsCriticalSubmanifold.negativeDiscSpherePair`).
Crossing the level of a compact Morse–Bott submanifold attaches $`D_{\varepsilon}` along
$`S_{\varepsilon}` to the lower sublevel
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_sublevel_union_negativeDiscBundle_deformation)}`IsNondegenerateCriticalSubmanifold.exists_sublevel_union_negativeDiscBundle_deformation`).

This file identifies the relative homology of such an attachment with that of the Thom pair
$`(\nu^-, \nu^-_0)` of $`\nu^-`, where $`\nu^-_0` is the complement of the zero section. Here
$`\nu^-` is the vector bundle of rank $`r` whose total space carries the topology of a subspace of
the normal bundle ({name}`TauCeti.subbundleTopology`) and whose local trivializations come from
continuous local frames ({name}`TauCeti.HasLocalSubbundleFrames`). For a Morse–Bott submanifold of
constant index $`r` and a smooth fibre metric such frames exist
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace)}`IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace`).

* The inclusion $`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)`
  ({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscThomPairMap)}`IsCriticalSubmanifold.negativeDiscThomPairMap`)
  induces isomorphisms on relative singular homology and cohomology, with arbitrary coefficients, in
  every degree
  ({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isIso_singularHomologyMap_negativeDiscThomPairMap)}`IsCriticalSubmanifold.isIso_singularHomologyMap_negativeDiscThomPairMap`
  and
  {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isIso_singularCohomologyMap_negativeDiscThomPairMap)}`IsCriticalSubmanifold.isIso_singularCohomologyMap_negativeDiscThomPairMap`).
* If $`Z` is obtained from a closed subset $`X` by attaching $`D_{\varepsilon}` along
  $`S_{\varepsilon}`, then the attaching map induces isomorphisms
  $`H_k(D_{\varepsilon}, S_{\varepsilon}) \cong H_k(Z, X)` and
  $`H^k(Z, X) \cong H^k(D_{\varepsilon}, S_{\varepsilon})`
  ({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isIso_singularHomologyMap_of_attach_negativeDiscBundle)}`IsCriticalSubmanifold.isIso_singularHomologyMap_of_attach_negativeDiscBundle`
  and
  {forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isIso_singularCohomologyMap_of_attach_negativeDiscBundle)}`IsCriticalSubmanifold.isIso_singularCohomologyMap_of_attach_negativeDiscBundle`).
* Through this attachment theorem, $`(D_{\varepsilon}, S_{\varepsilon})` has the homology of the
  lower sublevel with the image of $`D_{\varepsilon}` under a Morse–Bott normal form attached, and
  so of the region across the level
  ({module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.Thom.DiscSpherePair`).
* If $`Z` is obtained from $`X` by attaching the negative disc bundles $`D a \varepsilon` of
  finitely many critical submanifolds, with pairwise disjoint images outside $`X`, then the
  attaching maps induce isomorphisms
  $`\bigoplus a, H_k(D a \varepsilon, S a \varepsilon) \cong H_k(Z, X)` and
  $`H^k(Z, X) \cong \bigoplus a, H^k(D a \varepsilon, S a \varepsilon)`
  ({forward}`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_negativeDiscBundles` and
  {forward}`TauCeti.isIso_biproductLift_singularCohomologyMap_of_attach_negativeDiscBundles`). This
  is the situation across a critical level carrying several Morse–Bott submanifolds.

So whenever the region across a level is such an attachment of the negative disc bundle of a
critical submanifold, its relative homology is that of the Thom pair of the negative normal bundle,
which the Thom isomorphism computes from the homology of the submanifold with coefficients twisted
by the orientation local system of $`\nu^-`, shifted by the index.

For a compact Morse–Bott submanifold the attachment is realized by a Morse–Bott normal form
$`\Theta`. The function
$`\rho_{\varepsilon}(v) = \sqrt{-\tfrac{1}{2} \operatorname{Hess}_s(v, v) / \varepsilon}` on
$`\nu^-`
({name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalGauge)}`IsCriticalSubmanifold.negativeNormalGauge`)
is a fibre gauge
({name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge)}`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`)
whose disc and sphere bundles are carried onto $`D_{\varepsilon}` and $`S_{\varepsilon}` by the
inclusion of $`\nu^-` into $`\nu`
({name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge)}`IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge`,
{name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge)}`IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge`).
With it, $`\Theta` restricted to $`\nu^-` is a map of pairs
$`(D_{\rho_{\varepsilon}}(\nu^-), S_{\rho_{\varepsilon}}(\nu^-)) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`,
the characteristic map of $`\Theta`
({name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap)}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`).
For every such normal form $`\Theta` there is an $`\varepsilon_0 > 0` such that for
$`0 < \varepsilon < \varepsilon_0` with the band $`f^{-1}[c - \varepsilon, c + \varepsilon]` compact
and all its critical points on $`i`, it is an isomorphism on relative singular homology and on
relative singular cohomology
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap)}`exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`
and
{forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_isIso_singularCohomologyMap_negativeDiscCharacteristicMap)}`exists_isIso_singularCohomologyMap_negativeDiscCharacteristicMap`,
in the namespace
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold)}`IsNondegenerateCriticalSubmanifold`).
Hence for regular levels $`a < c < b` around the critical level $`c` with compact band
$`f^{-1}[a, b]` whose critical points lie on the submanifold,
$`H_n(\{f \le b\}, \{f \le a\}) \cong H_n(\nu^-, \nu^-_0)` for coefficients in any abelian category
with coproducts
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_singularHomology_sublevelPair_iso_thomPair)}`IsNondegenerateCriticalSubmanifold.nonempty_singularHomology_sublevelPair_iso_thomPair`),
and likewise $`H^n(\{f \le b\}, \{f \le a\}) \cong H^n(\nu^-, \nu^-_0)` in cohomology
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_singularCohomology_sublevelPair_iso_thomPair)}`IsNondegenerateCriticalSubmanifold.nonempty_singularCohomology_sublevelPair_iso_thomPair`):
the band is narrowed to $`f^{-1}[c - \varepsilon, c + \varepsilon]` by cutting off its regular
collars ({name}`TauCeti.singularHomologySublevelPairIsoSymmetricBand`,
{name}`TauCeti.singularCohomologySublevelPairIsoSymmetricBand`). For an isolated nondegenerate
critical point of index $`r` the Thom pair is $`(\mathbb{R}^r, \mathbb{R}^r \setminus \{0\})`.

The same holds for the disc bundle attached through any map $`\Theta` which is continuous and
injective on $`D_{\varepsilon}` and puts $`f` in the Morse–Bott normal form there:
$`H_n(\{f \le c - \varepsilon\} \cup \Theta(D_{\varepsilon}), \{f \le c - \varepsilon\})` is
$`H_n(\nu^-, \nu^-_0)`
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_singularHomology_union_image_negativeDiscBundle_iso_thomPair)}`nonempty_singularHomology_union_image_negativeDiscBundle_iso_thomPair`,
in the namespace
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold)}`IsNondegenerateCriticalSubmanifold`).
A level of a Morse–Bott function generally carries several critical submanifolds, of different
indices $`r(j)`, and the relative homology across it splits over them
({name}`TauCeti.SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_negativeDiscBundle`),
each summand being one such attachment. So $`H_n(\{f \le b\}, \{f \le a\})` is the coproduct over
the critical submanifolds on the level of the homologies $`H_n(\nu^- j, (\nu^- j)_0)` of the Thom
pairs of their negative normal bundles, for finitely many disjoint compact Morse–Bott submanifolds
({forward}`TauCeti.SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair`) and
for every compact band with a single critical value of a Morse–Bott function
({forward}`TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair`).
The Thom isomorphism then computes each summand from the homology of the critical submanifold,
shifted by its index.

The proof equips $`\nu^-` with the inner product $`-(2\varepsilon)^{-1} \operatorname{Hess}_s`,
which is positive definite and so defines the topology of the finite-dimensional fibres
({name}`Bundle.RiemannianMetric.ofFiniteDimensional`). Its unit disc and sphere bundles are
$`D_{\varepsilon}` and $`S_{\varepsilon}`, read through the inclusion of the total space of $`\nu^-`
into the normal bundle, and its fibre norm is continuous because the quadratic form of the normal
Hessian is
({name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.contMDiff_normalHessian_apply_self)}`IsCriticalSubmanifold.contMDiff_normalHessian_apply_self`).
The comparison of the disc-sphere pair of a normed vector bundle with its Thom pair
({name}`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`, for the fibre gauge
{name}`TauCeti.isFiberGauge_norm`) and the attachment theorem for disc bundles
({name}`TauCeti.isIso_singularHomologyMap_of_attach_gaugeDiscBundle`) then apply. The metric and its
norm and inner product structures
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalMetric)}`IsCriticalSubmanifold.negativeNormalMetric`,
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalNorm)}`IsCriticalSubmanifold.negativeNormalNorm`,
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalInnerProductSpace)}`IsCriticalSubmanifold.negativeNormalInnerProductSpace`)
are not instances, and no homology statement below involves them. Their inner product is
$`-(2\varepsilon)^{-1} \operatorname{Hess}_s`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.inner_negativeNormalInnerProductSpace)}`IsCriticalSubmanifold.inner_negativeNormalInnerProductSpace`),
and they make $`D_{\varepsilon}` and $`S_{\varepsilon}` the unit disc and sphere bundles of $`\nu^-`
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_discBundle_iff_mem_negativeDiscBundle)}`IsCriticalSubmanifold.mem_discBundle_iff_mem_negativeDiscBundle`
and
{forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.mem_sphereBundle_iff_mem_negativeSphereBundle)}`IsCriticalSubmanifold.mem_sphereBundle_iff_mem_negativeSphereBundle`),
with continuous fibre norm
({forward (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.continuous_norm_negativeNormalNorm)}`IsCriticalSubmanifold.continuous_norm_negativeNormalNorm`),
so that constructions on the unit disc bundle of a normed vector bundle, such as its cells over a CW
complex, apply to $`D_{\varepsilon}`. A set of vectors of $`\nu^-` is homeomorphic to the set of
normal vectors it consists of ({name}`TauCeti.subbundleTotalSpaceHomeomorph`).

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorem 15.4.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (the Thom pair $`(E, E_0)` and the Thom isomorphism).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsCriticalSubmanifold

variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} {S : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0)
  [I.Boundaryless] [IsManifold I 2 M] (h : i.IsCriticalSubmanifold f)
  (P : Type*) (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) {ε : ℝ}

/-- The *negative disc-sphere pair* of a critical submanifold, of size {lean}`ε`, relative to a
fibre metric {lean}`g` on the normal spaces: the negative disc bundle
$`D_{\varepsilon} = \{v \in \nu^- \mid -\tfrac{1}{2} \operatorname{Hess}_s(v, v) \le \varepsilon\}`
({name}`IsCriticalSubmanifold.negativeDiscBundle`) relative to its boundary
$`\{v \in D_{\varepsilon} \mid -\tfrac{1}{2} \operatorname{Hess}_s(v, v) = \varepsilon\}`, the
negative sphere bundle. -/
abbrev negativeDiscSpherePair (ε : ℝ) : TopPair.{u} :=
  TopPair.ofInclusion (X := TopCat.of (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn))
    (inter_subset_left : h.negativeDiscBundle hn P g ε ∩
        {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε} ⊆ h.negativeDiscBundle hn P g ε)

variable (r : ℕ)

/-- The inclusion of the negative disc bundle $`D_{\varepsilon}` into the total space of the
negative normal bundle $`\nu^-`, with the topology of a subspace of the normal bundle. -/
private def negativeDiscBundleInclusion :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    C(h.negativeDiscBundle hn P g ε, TotalSpace (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g s) :=
  letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  ⟨fun x ↦ ⟨x.val.proj,
      ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn x.property⟩⟩,
    (isEmbedding_totalSpace_subbundle P (Fin r → ℝ) (h.negativeNormalSpace hn g)).continuous_iff.2
      continuous_subtypeVal⟩

/-- The inclusion $`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` of the
negative disc-sphere pair into the Thom pair of the negative normal bundle $`\nu^-`, whose total
space carries the topology of a subspace of the normal bundle ({name}`TauCeti.subbundleTopology`). A
vector of $`D_{\varepsilon}` is a vector of the negative normal space, and for $`\varepsilon > 0`
the vectors of $`S_{\varepsilon}` are nonzero. -/
def negativeDiscThomPairMap (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    h.negativeDiscSpherePair hn P g ε ⟶
      thomPair (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g s :=
  letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let ι := h.negativeDiscBundleInclusion hn P g r (ε := ε)
  TopPair.ofHom (TopCat.ofHom ι)
    (TopCat.ofHom ⟨fun x ↦ ⟨ι (inclusion inter_subset_left x), mem_zeroSectionCompl.2 fun h0 ↦
        hε.ne' <| by
          have h0' : x.val.snd = 0 := congrArg Subtype.val h0
          rw [← x.property.2, h0']
          simp⟩,
      (ι.continuous.comp (continuous_inclusion inter_subset_left)).subtype_mk _⟩)
    (by ext; rfl)

@[simp]
theorem negativeDiscThomPairMap_fst_apply (hε : 0 < ε) (x : h.negativeDiscBundle hn P g ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    TopPair.Hom.fst (h.negativeDiscThomPairMap hn P g r hε) x =
      ⟨x.val.proj, ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn x.property⟩⟩ :=
  (rfl)

/-- The inclusion $`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` sends a
vector of $`D_{\varepsilon}` written as a negative normal vector {lean}`w` over {lean}`p` to
{lean}`w` in the total space of $`\nu^-`. -/
theorem negativeDiscThomPairMap_fst_apply_of_eq (hε : 0 < ε)
    (x : h.negativeDiscBundle hn P g ε) {p : S} {w : h.negativeNormalSpace hn g p}
    (hx : x.val = TotalSpace.mk' P p (w : i.isImmersion.NormalSpace p hn)) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    TopPair.Hom.fst (h.negativeDiscThomPairMap hn P g r hε) x =
      TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g s) p w := by
  obtain ⟨⟨p', w'⟩, hx'⟩ := x
  obtain ⟨rfl, hw⟩ := TotalSpace.mk.inj hx
  obtain rfl := eq_of_heq hw
  exact h.negativeDiscThomPairMap_fst_apply hn P g r hε _

theorem negativeDiscThomPairMap_snd_apply (hε : 0 < ε)
    (x : ↥(h.negativeDiscBundle hn P g ε ∩
      {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε})) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    (TopPair.Hom.snd (h.negativeDiscThomPairMap hn P g r hε) x).val =
      ⟨x.val.proj,
        ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn x.property.1⟩⟩ :=
  (rfl)

section Comparison

variable [FiniteDimensional ℝ E]

/-- The inner product $`-(2\varepsilon)^{-1} \operatorname{Hess}_s` on the negative normal spaces,
for $`\varepsilon > 0`. Its unit disc bundle is the negative disc bundle $`D_{\varepsilon}`
({forward}`IsCriticalSubmanifold.mem_discBundle_iff_mem_negativeDiscBundle`). -/
def negativeNormalMetric (hε : 0 < ε) :
    RiemannianMetric fun s ↦ h.negativeNormalSpace hn g s :=
  .ofFiniteDimensional
    (fun s ↦ -(2 * ε)⁻¹ • (h.normalHessian hn s).compl₁₂ (h.negativeNormalSpace hn g s).subtype
      (h.negativeNormalSpace hn g s).subtype)
    (fun s ↦
        ⟨fun v w ↦ by simp
            [(h.isSymm_normalHessian hn s).eq (v : i.isImmersion.NormalSpace s hn) w]⟩)
    (fun s v hv ↦ by
      have hneg := h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g v.property
        (by simpa using hv)
      simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, Submodule.subtype_apply,
        smul_eq_mul]
      exact mul_pos_of_neg_of_neg (neg_neg_iff_pos.2 (inv_pos.2 (by positivity))) hneg)

/-- The norm on the negative normal spaces given by {name}`negativeNormalMetric`; it induces the
existing topology. It is not an instance; install it with {tactic}`letI`. -/
abbrev negativeNormalNorm (hε : 0 < ε) (s : S) :
    NormedAddCommGroup (h.negativeNormalSpace hn g s) :=
  ((h.negativeNormalMetric hn g hε).toCore s).toNormedAddCommGroupOfTopology
    ((h.negativeNormalMetric hn g hε).continuousAt s)
    ((h.negativeNormalMetric hn g hε).isVonNBounded s)

/-- The normed space structure on the negative normal spaces given by {name}`negativeNormalMetric`.
-/
private abbrev negativeNormalNormedSpace (hε : 0 < ε) (s : S) :
    letI := h.negativeNormalNorm hn g hε s
    NormedSpace ℝ (h.negativeNormalSpace hn g s) :=
  ((h.negativeNormalMetric hn g hε).toCore s).toNormedSpaceOfTopology
    ((h.negativeNormalMetric hn g hε).continuousAt s)
    ((h.negativeNormalMetric hn g hε).isVonNBounded s)

/-- The inner product space structure on the negative normal spaces given by
{name}`negativeNormalMetric`, whose norm is {name}`negativeNormalNorm`. It is not an instance;
install it with {tactic}`letI`. -/
abbrev negativeNormalInnerProductSpace (hε : 0 < ε) (s : S) :
    letI := h.negativeNormalNorm hn g hε s
    InnerProductSpace ℝ (h.negativeNormalSpace hn g s) :=
  .ofCoreOfTopology ((h.negativeNormalMetric hn g hε).toCore s)
    ((h.negativeNormalMetric hn g hε).continuousAt s)
    ((h.negativeNormalMetric hn g hε).isVonNBounded s)

/-- The inner product of {name}`negativeNormalInnerProductSpace` is
$`-(2\varepsilon)^{-1} \operatorname{Hess}_s`. -/
theorem inner_negativeNormalInnerProductSpace (hε : 0 < ε) {s : S}
    (v w : h.negativeNormalSpace hn g s) :
    letI := h.negativeNormalNorm hn g hε s
    letI := h.negativeNormalInnerProductSpace hn g hε s
    inner ℝ v w = -(2 * ε)⁻¹ * h.normalHessian hn s v w := by
  -- The inner product of `InnerProductSpace.ofCoreOfTopology` is that of the metric.
  change (h.negativeNormalMetric hn g hε).inner s v w = _
  simp only [negativeNormalMetric, RiemannianMetric.ofFiniteDimensional_inner, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, Submodule.subtype_apply, smul_eq_mul]

/-- The square of the norm {name}`negativeNormalNorm` is
$`-\tfrac{1}{2} \operatorname{Hess}_s(v, v) / \varepsilon`. -/
theorem norm_sq_negativeNormalNorm (hε : 0 < ε) {s : S}
    (v : h.negativeNormalSpace hn g s) :
    letI := h.negativeNormalNorm hn g hε s
    ‖v‖ ^ 2 = -(2⁻¹ * h.normalHessian hn s v v) / ε := by
  let := h.negativeNormalNorm hn g hε s
  let := h.negativeNormalInnerProductSpace hn g hε s
  rw [← real_inner_self_eq_norm_sq, h.inner_negativeNormalInnerProductSpace hn g hε]
  ring

/-- For the norm {name}`negativeNormalNorm`, a negative normal vector has norm at most one exactly
when it lies in the negative disc bundle $`D_{\varepsilon}`:
$`-\tfrac{1}{2} \operatorname{Hess}_s(v, v) \le \varepsilon`. -/
theorem norm_negativeNormalNorm_le_one_iff (hε : 0 < ε) {s : S} (v : h.negativeNormalSpace hn g s) :
    letI := h.negativeNormalNorm hn g hε s
    ‖v‖ ≤ 1 ↔ -(2⁻¹ * h.normalHessian hn s v v) ≤ ε := by
  let := h.negativeNormalNorm hn g hε s
  rw [← sq_le_one_iff₀ (norm_nonneg v), h.norm_sq_negativeNormalNorm hn g hε, div_le_one hε]

/-- For the norm {name}`negativeNormalNorm`, a negative normal vector has norm one exactly when it
lies in the negative sphere bundle $`S_{\varepsilon}`:
$`-\tfrac{1}{2} \operatorname{Hess}_s(v, v) = \varepsilon`. -/
theorem norm_negativeNormalNorm_eq_one_iff (hε : 0 < ε) {s : S} (v : h.negativeNormalSpace hn g s) :
    letI := h.negativeNormalNorm hn g hε s
    ‖v‖ = 1 ↔ -(2⁻¹ * h.normalHessian hn s v v) = ε := by
  let := h.negativeNormalNorm hn g hε s
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero, h.norm_sq_negativeNormalNorm hn g hε,
    div_eq_one_iff_eq hε.ne']

/-- For the norm {name}`negativeNormalNorm`, the unit disc bundle of the negative normal bundle
$`\nu^-` is the negative disc bundle $`D_{\varepsilon}`, read through the inclusion of $`\nu^-` in
the normal bundle. -/
theorem mem_discBundle_iff_mem_negativeDiscBundle (hε : 0 < ε)
    (v : TotalSpace (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g s) :
    letI := h.negativeNormalNorm hn g hε
    v ∈ discBundle (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↔
      (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε := by
  let := h.negativeNormalNorm hn g hε
  exact ⟨fun hv ↦ (mem_negativeDiscBundle hn).2
      ⟨v.snd.property,
        (h.norm_negativeNormalNorm_le_one_iff hn g hε v.snd).1 (mem_discBundle.1 hv)⟩,
    fun hv ↦ mem_discBundle.2 <|
      (h.norm_negativeNormalNorm_le_one_iff hn g hε v.snd).2 ((mem_negativeDiscBundle hn).1 hv).2⟩

/-- For the norm {name}`negativeNormalNorm`, the unit sphere bundle of the negative normal bundle
$`\nu^-` is the negative sphere bundle $`S_{\varepsilon}`, read through the inclusion of $`\nu^-` in
the normal bundle. -/
theorem mem_sphereBundle_iff_mem_negativeSphereBundle (hε : 0 < ε)
    (v : TotalSpace (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g s) :
    letI := h.negativeNormalNorm hn g hε
    v ∈ sphereBundle (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↔
      (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeSphereBundle hn P g ε := by
  let := h.negativeNormalNorm hn g hε
  exact ⟨fun hv ↦ (mem_negativeSphereBundle hn).2
      ⟨v.snd.property,
        (h.norm_negativeNormalNorm_eq_one_iff hn g hε v.snd).1 (mem_sphereBundle.1 hv)⟩,
    fun hv ↦ mem_sphereBundle.2 <|
      (h.norm_negativeNormalNorm_eq_one_iff hn g hε v.snd).2 ((mem_negativeSphereBundle hn).1 hv).2⟩

/-- With the norms {name}`negativeNormalNorm`, the inclusion of the total space of the negative
normal bundle $`\nu^-` into the normal bundle carries its unit disc-sphere pair onto the negative
disc-sphere pair $`(D_{\varepsilon}, S_{\varepsilon})`. -/
private def discSpherePairIso (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := h.negativeNormalNorm hn g hε
    gaugeDiscSpherePair
        (fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖) ≅
      h.negativeDiscSpherePair hn P g ε :=
  letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  letI := h.negativeNormalNorm hn g hε
  let eD := subbundleTotalSpaceHomeomorph P (h.negativeNormalSpace hn g)
    (gaugeDiscBundle
      fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖)
    (h.negativeDiscBundle hn P g ε)
    (fun v ↦ ((mem_gaugeDiscBundle (v := v)).trans mem_discBundle.symm).trans
      (h.mem_discBundle_iff_mem_negativeDiscBundle hn P g r hε v))
    fun _ hx ↦ mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx
  let eS := subbundleTotalSpaceHomeomorph P (h.negativeNormalSpace hn g)
    (gaugeSphereBundle
      fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖)
    (h.negativeDiscBundle hn P g ε ∩ {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε})
    (fun v ↦ ⟨fun hv ↦ ⟨(h.mem_discBundle_iff_mem_negativeDiscBundle hn P g r hε v).1
          (mem_discBundle.2
            (mem_gaugeDiscBundle.1 (gaugeSphereBundle_subset_gaugeDiscBundle _ hv))),
        (h.norm_negativeNormalNorm_eq_one_iff hn g hε v.snd).1 (mem_gaugeSphereBundle.1 hv)⟩,
      fun hv ↦ mem_gaugeSphereBundle.2
        ((h.norm_negativeNormalNorm_eq_one_iff hn g hε v.snd).2 hv.2)⟩)
    fun _ hx ↦ mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx.1
  have hD (v : _) : (eD v : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) =
      ⟨v.val.proj, v.val.snd⟩ :=
    coe_subbundleTotalSpaceHomeomorph_apply ..
  have hS (v : _) : (eS v : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) =
      ⟨v.val.proj, v.val.snd⟩ :=
    coe_subbundleTotalSpaceHomeomorph_apply ..
  have hD' (x : _) : (eD.symm x : TotalSpace (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g s) =
      ⟨x.val.proj, ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn x.property⟩⟩ :=
    coe_subbundleTotalSpaceHomeomorph_symm_apply ..
  have hS' (x : _) : (eS.symm x : TotalSpace (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g s) =
      ⟨x.val.proj,
        ⟨x.val.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn x.property.1⟩⟩ :=
    coe_subbundleTotalSpaceHomeomorph_symm_apply ..
  { hom := TopPair.ofHom (TopCat.ofHom ⟨eD, eD.continuous⟩) (TopCat.ofHom ⟨eS, eS.continuous⟩)
      (by
        ext x
        exact Subtype.ext <| (hS x).trans
          (hD ⟨x.val, gaugeSphereBundle_subset_gaugeDiscBundle _ x.property⟩).symm)
    inv := TopPair.ofHom (TopCat.ofHom ⟨eD.symm, eD.symm.continuous⟩)
      (TopCat.ofHom ⟨eS.symm, eS.symm.continuous⟩) (by
        ext x
        exact Subtype.ext <| (hS' x).trans (hD' ⟨x.val, x.property.1⟩).symm)
    hom_inv_id := by
      ext : 2
      exacts [eS.symm_apply_apply _, eD.symm_apply_apply _]
    inv_hom_id := by
      ext : 2
      exacts [eS.apply_symm_apply _, eD.apply_symm_apply _] }

/-- The first component of {name}`discSpherePairIso` keeps the underlying normal vector. -/
private theorem coe_discSpherePairIso_hom_fst_apply (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := h.negativeNormalNorm hn g hε
    ∀ v : gaugeDiscBundle
        (fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖),
      (TopPair.Hom.fst (h.discSpherePairIso hn P g r hε).hom v).val = ⟨v.val.proj, v.val.snd⟩ :=
  fun _ ↦ coe_subbundleTotalSpaceHomeomorph_apply ..

/-- The second component of {name}`discSpherePairIso` keeps the underlying normal vector. -/
private theorem coe_discSpherePairIso_hom_snd_apply (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := h.negativeNormalNorm hn g hε
    ∀ v : gaugeSphereBundle
        (fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖),
      (TopPair.Hom.snd (h.discSpherePairIso hn P g r hε).hom v).val = ⟨v.val.proj, v.val.snd⟩ :=
  fun _ ↦ coe_subbundleTotalSpaceHomeomorph_apply ..

/-- The inclusion of the negative disc-sphere pair into the Thom pair of $`\nu^-` is the disc-sphere
pair of the norms {name}`negativeNormalNorm`, read through {name}`discSpherePairIso`. -/
private theorem discSpherePairIso_hom_comp_negativeDiscThomPairMap (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := h.negativeNormalNorm hn g hε
    ∀ hρ : IsFiberGauge
        (fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖),
      (h.discSpherePairIso hn P g r hε).hom ≫ h.negativeDiscThomPairMap hn P g r hε =
        gaugeDiscSpherePairMap hρ := by
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := h.negativeNormalNorm hn g hε
  intro hρ
  let ι := fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦
    (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)
  have hι := injective_totalSpace_subbundle P (Fin r → ℝ) (h.negativeNormalSpace hn g)
  -- On both sides, the vector `x` read in the normal bundle.
  ext x : 2
  · exact Subtype.ext (hι ((h.coe_discSpherePairIso_hom_snd_apply hn P g r hε x).trans
      (congrArg ι (gaugeDiscSpherePairMap_snd_apply hρ x)).symm))
  · exact hι ((h.coe_discSpherePairIso_hom_fst_apply hn P g r hε x).trans
      (congrArg ι (gaugeDiscSpherePairMap_fst_apply hρ x)).symm)

/-- The hypotheses of the attachment theorems
{name}`TauCeti.isIso_singularHomologyMap_of_attach_gaugeDiscBundle` and
{name}`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles` for the
disc-sphere pair of the norms {name}`negativeNormalNorm`, given those of an attachment of the
negative disc bundle: the composite with {name}`discSpherePairIso` is a closed embedding meeting
{lean}`X` only along the sphere bundle, with the same range as {lean}`φ`. -/
private theorem attach_discSpherePairIso_hom_comp (hε : 0 < ε) {Z : Type u} [TopologicalSpace Z]
    {X : Set Z} (φ : h.negativeDiscSpherePair hn P g ε ⟶ TopPair.ofSubset (X := TopCat.of Z) X)
    (hφ : IsClosedEmbedding (TopPair.Hom.fst φ))
    (hφX : ∀ x : h.negativeDiscBundle hn P g ε, TopPair.Hom.fst φ x ∈ X →
      -(2⁻¹ * h.normalHessian hn x.val.proj x.val.snd x.val.snd) = ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := h.negativeNormalNorm hn g hε
    IsClosedEmbedding (TopPair.Hom.fst ((h.discSpherePairIso hn P g r hε).hom ≫ φ)) ∧
      (∀ v : gaugeDiscBundle
          (fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖),
        TopPair.Hom.fst ((h.discSpherePairIso hn P g r hε).hom ≫ φ) v ∈ X →
          (v : TotalSpace (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g s) ∈
            gaugeSphereBundle
              (fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖)) ∧
      range (TopPair.Hom.fst ((h.discSpherePairIso hn P g r hε).hom ≫ φ)) =
        range (TopPair.Hom.fst φ) := by
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := h.negativeNormalNorm hn g hε
  let e := TopCat.homeoOfIso (TopPair.proj₁.mapIso (h.discSpherePairIso hn P g r hε))
  -- `e` is the first component of `discSpherePairIso` as a homeomorphism: `TopCat.homeoOfIso`,
  -- `Functor.mapIso` and `TopPair.proj₁` keep the underlying function of `TopPair.Hom.fst`, and
  -- the first component of a composite of maps of pairs is the composite of first components.
  have he : ⇑(TopPair.Hom.fst ((h.discSpherePairIso hn P g r hε).hom ≫ φ)) =
      TopPair.Hom.fst φ ∘ e := rfl
  refine ⟨he ▸ hφ.comp e.isClosedEmbedding, fun v hv ↦ ?_,
    (congrArg range he).trans (e.surjective.range_comp _)⟩
  have hv' := hφX (TopPair.Hom.fst (h.discSpherePairIso hn P g r hε).hom v) hv
  rw [h.coe_discSpherePairIso_hom_fst_apply hn P g r hε v] at hv'
  exact mem_gaugeSphereBundle.2 ((h.norm_negativeNormalNorm_eq_one_iff hn g hε _).2 hv')

/-- The isomorphism {name}`discSpherePairIso` induces isomorphisms on relative singular cohomology,
by functoriality of {name}`TopPair.singularCohomologyFunctor`. -/
private theorem isIso_singularCohomologyMap_discSpherePairIso_hom (hε : 0 < ε) {C : Type*}
    [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K] [Linear K C]
    (N : C) (k : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
      (h.discSpherePairIso hn P g r hε).hom k) :=
  ((TopPair.singularCohomologyFunctor R K N k).mapIso
    (h.discSpherePairIso hn P g r hε).op).isIso_hom

end Comparison

section Thom

variable {P} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 1 S]

/-- With the norms {name}`negativeNormalNorm`, the fibre norm is continuous on the total space of
the negative normal bundle. -/
theorem continuous_norm_negativeNormalNorm
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E') (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := h.negativeNormalNorm hn g hε
    Continuous fun v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s) ↦ ‖v.snd‖ := by
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := h.negativeNormalNorm hn g hε
  have hnorm (v : TotalSpace (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g s)) :
      ‖v.snd‖ = √(-(2⁻¹ * h.normalHessian hn v.proj v.snd v.snd) / ε) := by
    rw [← h.norm_sq_negativeNormalNorm hn g hε, Real.sqrt_sq (norm_nonneg _)]
  simp only [hnorm]
  have hι := isEmbedding_totalSpace_subbundle P (Fin r → ℝ) (h.negativeNormalSpace hn g)
  exact ((((h.continuous_normalHessian_apply_self hn hdim).comp hι.continuous).const_mul
    _).neg.div_const _).sqrt

/-- *The negative disc-sphere pair computes the homology of the Thom pair of $`\nu^-`.* Let
{lean}`i` be a critical submanifold of {lean}`f`, let {lean}`g` be a fibre metric on its normal
bundle, and suppose that the negative normal spaces have continuous local frames of size {lean}`r`,
so that they form a vector bundle $`\nu^-` of rank {lean}`r`. Then for $`\varepsilon > 0` the
inclusion $`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` of the negative
disc-sphere pair into the Thom pair induces isomorphisms
$`H_k(D_{\varepsilon}, S_{\varepsilon}) \cong H_k(\nu^-, \nu^-_0)` on relative singular homology,
with coefficients in any abelian category with coproducts, in every degree. -/
theorem isIso_singularHomologyMap_negativeDiscThomPairMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (h.negativeDiscThomPairMap hn P g r hε) R k) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := hV.vectorBundle
  let := h.negativeNormalNorm hn g hε
  let := h.negativeNormalNormedSpace hn g hε
  have hρ := isFiberGauge_norm (h.continuous_norm_negativeNormalNorm hn g r hdim hε)
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R k
  rw [← h.discSpherePairIso_hom_comp_negativeDiscThomPairMap hn P g r hε hρ,
    TopPair.singularHomologyMap_comp] at this
  exact IsIso.of_isIso_comp_left
    (TopPair.singularHomologyMap (h.discSpherePairIso hn P g r hε).hom R k) _

/-- *The negative disc-sphere pair computes the cohomology of the Thom pair of $`\nu^-`.* Under the
hypotheses of {name}`isIso_singularHomologyMap_negativeDiscThomPairMap`, the inclusion
$`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` induces isomorphisms
$`H^k(\nu^-, \nu^-_0) \cong H^k(D_{\varepsilon}, S_{\varepsilon})` on relative singular cohomology,
with arbitrary coefficients, in every degree. -/
theorem isIso_singularCohomologyMap_negativeDiscThomPairMap
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*)
    [Ring K] [Linear K C] (N : C) (k : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
      (h.negativeDiscThomPairMap hn P g r hε) k) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := hV.vectorBundle
  let := h.negativeNormalNorm hn g hε
  let := h.negativeNormalNormedSpace hn g hε
  have hρ := isFiberGauge_norm (h.continuous_norm_negativeNormalNorm hn g r hdim hε)
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ R K N k
  have hiso := h.isIso_singularCohomologyMap_discSpherePairIso_hom hn P g r hε R K N k
  rwa [← h.discSpherePairIso_hom_comp_negativeDiscThomPairMap hn P g r hε hρ,
    TopPair.singularCohomologyMap_comp, isIso_comp_right_iff] at this

/-- *Attaching the negative disc bundle induces isomorphisms on relative homology.* Let {lean}`Z` be
obtained from a closed subset {lean}`X` by attaching the negative disc bundle $`D_{\varepsilon}`,
$`\varepsilon > 0`, along $`S_{\varepsilon}`: a map of pairs
$`\varphi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (Z, X)` which is a closed embedding
of $`D_{\varepsilon}`, sends a point of $`D_{\varepsilon}` into {lean}`X` only if it lies in
$`S_{\varepsilon}`, and whose image covers {lean}`Z` together with {lean}`X`. Then {lean}`φ` induces
isomorphisms $`H_k(D_{\varepsilon}, S_{\varepsilon}) \cong H_k(Z, X)` on relative singular homology,
with coefficients in any abelian category with coproducts, in every degree. -/
theorem isIso_singularHomologyMap_of_attach_negativeDiscBundle
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) {Z : Type u} [TopologicalSpace Z] {X : Set Z} (hX : IsClosed X)
    (φ : h.negativeDiscSpherePair hn P g ε ⟶ TopPair.ofSubset (X := TopCat.of Z) X)
    (hφ : IsClosedEmbedding (TopPair.Hom.fst φ))
    (hφX : ∀ x : h.negativeDiscBundle hn P g ε, TopPair.Hom.fst φ x ∈ X →
      -(2⁻¹ * h.normalHessian hn x.val.proj x.val.snd x.val.snd) = ε)
    (hφcover : X ∪ range (TopPair.Hom.fst φ) = univ)
    {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap φ R k) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := hV.vectorBundle
  let := h.negativeNormalNorm hn g hε
  let := h.negativeNormalNormedSpace hn g hε
  obtain ⟨h₁, h₂, h₃⟩ := h.attach_discSpherePairIso_hom_comp hn P g r hε φ hφ hφX
  have := isIso_singularHomologyMap_of_attach_gaugeDiscBundle
    (isFiberGauge_norm (h.continuous_norm_negativeNormalNorm hn g r hdim hε)) hX R k h₁ h₂
    (h₃ ▸ hφcover)
  rw [TopPair.singularHomologyMap_comp] at this
  exact IsIso.of_isIso_comp_left
    (TopPair.singularHomologyMap (h.discSpherePairIso hn P g r hε).hom R k) _

/-- *Attaching the negative disc bundle induces isomorphisms on relative cohomology.* Under the
hypotheses of {name}`isIso_singularHomologyMap_of_attach_negativeDiscBundle`, the map of pairs
$`\varphi : (D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (Z, X)` induces isomorphisms
$`H^k(Z, X) \cong H^k(D_{\varepsilon}, S_{\varepsilon})` on relative singular cohomology, with
arbitrary coefficients, in every degree. -/
theorem isIso_singularCohomologyMap_of_attach_negativeDiscBundle
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g))
    (hε : 0 < ε) {Z : Type u} [TopologicalSpace Z] {X : Set Z} (hX : IsClosed X)
    (φ : h.negativeDiscSpherePair hn P g ε ⟶ TopPair.ofSubset (X := TopCat.of Z) X)
    (hφ : IsClosedEmbedding (TopPair.Hom.fst φ))
    (hφX : ∀ x : h.negativeDiscBundle hn P g ε, TopPair.Hom.fst φ x ∈ X →
      -(2⁻¹ * h.normalHessian hn x.val.proj x.val.snd x.val.snd) = ε)
    (hφcover : X ∪ range (TopPair.Hom.fst φ) = univ)
    {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) φ k) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := hV.fiberBundle
  have := hV.vectorBundle
  let := h.negativeNormalNorm hn g hε
  let := h.negativeNormalNormedSpace hn g hε
  obtain ⟨h₁, h₂, h₃⟩ := h.attach_discSpherePairIso_hom_comp hn P g r hε φ hφ hφX
  have := isIso_singularCohomologyMap_of_attach_gaugeDiscBundle
    (isFiberGauge_norm (h.continuous_norm_negativeNormalNorm hn g r hdim hε)) hX R k K N h₁ h₂
    (h₃ ▸ hφcover)
  have hiso := h.isIso_singularCohomologyMap_discSpherePairIso_hom hn P g r hε R K N k
  rwa [TopPair.singularCohomologyMap_comp, isIso_comp_right_iff] at this

end Thom

end TauCeti.SmoothEmbedding.IsCriticalSubmanifold

open Function

namespace TauCeti

namespace SmoothEmbedding

section Attachment

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsNondegenerateCriticalSubmanifold

/-- Crossing the level of a compact Morse–Bott submanifold, every Morse–Bott normal form attaches
the disc bundle of its negative normal bundle, through a map of pairs which is an isomorphism on
relative singular homology and on relative singular cohomology. -/
private theorem exists_isIso_negativeNormalGauge [T2Space M] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r)
    (Θ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M ∞)
    (hΘz : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ.source)
    (hΘi : ∀ s, Θ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘf : ∀ x ∈ Θ.source, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ → IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) →
      criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ range i →
      ∃ hD : h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Θ.source,
        (∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
          IsIso (TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
              (Θ.contMDiffOn.continuousOn.mono hD) fun x hx ↦ hΘf x (hD hx)) R n)) ∧
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
          (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
          IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
              (Θ.contMDiffOn.continuousOn.mono hD) fun x hx ↦ hΘf x (hD hx)) n) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  -- This is the case of a level carrying one submanifold, indexed by `Unit`.
  obtain ⟨ε₁, hε₁, hhom⟩ :=
    exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap (ι := Unit)
      (S := fun _ ↦ S) (P := fun _ ↦ P) (J := fun _ ↦ J) (i := fun _ ↦ i) hn (fun _ ↦ h) hfs
      Subsingleton.pairwise (fun _ ↦ hdim) (fun _ ↦ g) (r := fun _ ↦ r) (fun _ ↦ hr)
      (fun _ ↦ Fin r → ℝ) (fun _ ↦ Θ) (fun _ ↦ hΘz) (fun _ ↦ hΘi) (fun _ ↦ hΘf)
  obtain ⟨ε₂, hε₂, hcohom⟩ :=
    exists_isIso_biproductLift_singularCohomologyMap_negativeDiscCharacteristicMap (ι := Unit)
      (S := fun _ ↦ S) (P := fun _ ↦ P) (J := fun _ ↦ J) (i := fun _ ↦ i) hn (fun _ ↦ h) hfs
      Subsingleton.pairwise (fun _ ↦ hdim) (fun _ ↦ g) (r := fun _ ↦ r) (fun _ ↦ hr)
      (fun _ ↦ Fin r → ℝ) (fun _ ↦ Θ) (fun _ ↦ hΘz) (fun _ ↦ hΘi) (fun _ ↦ hΘf)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεε₀ hcompact hcrit ↦ ?_⟩
  rw [← iUnion_const (ι := Unit) (range i)] at hcrit
  obtain ⟨hD, hhom⟩ := hhom ε hε (hεε₀.trans_le (min_le_left _ _)) hcompact hcrit
  obtain ⟨_, hcohom⟩ := hcohom ε hε (hεε₀.trans_le (min_le_right _ _)) hcompact hcrit
  refine ⟨hD (), fun {C} _ _ _ R n ↦ ?_, fun R k _ _ N n ↦ ?_⟩
  · have := Abelian.hasFiniteBiproducts (C := C)
    have h₁ := hhom R n
    rwa [isIso_biproductDesc_iff_of_unique] at h₁
  · have h₁ := hcohom R k N n
    rwa [isIso_biproductLift_iff_of_unique] at h₁

/-- *Every Morse–Bott normal form attaches the disc bundle of the negative normal bundle across the
level of a compact Morse–Bott submanifold.* Let $`i : S \to M` be a nondegenerate critical
submanifold of a smooth function {lean}`f` on a Hausdorff, finite-dimensional, boundaryless
manifold, with {lean}`S` compact and Morse index {lean}`r` at every point of {lean}`i`, and let
{lean}`g` be a smooth fibre metric on its normal bundle. Give the total space of the negative normal
spaces relative to {lean}`g`, labelled by any model fibre {lean}`F'`, the topology of a subspace of
the normal bundle; with the label {lean}`Fin r → ℝ` they form a vector bundle $`\nu^-` of rank
{lean}`r` over {lean}`S` ({name}`hasLocalContMDiffSubbundleFrames_negativeNormalSpace`). Let
{lean}`Θ` be any smooth partial diffeomorphism from the total space of the normal bundle to
{lean}`M`, defined on the zero section and sending it to {lean}`i`, which puts {lean}`f` in the
Morse–Bott normal form $`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` on its source.

Then there is an $`\varepsilon_0 > 0` with the following property. Let
$`0 < \varepsilon < \varepsilon_0` be such that the band $`f^{-1}[c - \varepsilon, c + \varepsilon]`
is compact and all its critical points lie on {lean}`i`. Then the negative disc bundle
$`D_{\varepsilon}` lies in the source of {lean}`Θ`, and the characteristic map
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
of {lean}`Θ`, from the disc-sphere pair of the gauge $`\rho` =
{name}`IsCriticalSubmanifold.negativeNormalGauge` of size $`\varepsilon` on $`\nu^-`
({name}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), is an isomorphism on relative
singular homology, with coefficients in any abelian category with coproducts, in every degree. The
label {lean}`F'` only names the total space, for instance {lean}`Fin r → ℝ`, or a model fibre in the
universe of {lean}`M` as the orientation-twisted homology of disc-sphere pairs requires. -/
theorem exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap [T2Space M]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r) (F' : Type*)
    (Θ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M ∞)
    (hΘz : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ.source)
    (hΘi : ∀ s, Θ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘf : ∀ x ∈ Θ.source, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ → IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) →
      criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ range i →
      ∃ hD : h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Θ.source,
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
          IsIso (TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε
              (Θ.contMDiffOn.continuousOn.mono hD) fun x hx ↦ hΘf x (hD hx)) R n) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  -- The universe of the unused cohomology coefficient ring is irrelevant; take it to be `0`.
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    h.exists_isIso_negativeNormalGauge.{u, v, w, _, _, _, _, 0} hn hfs hdim g hr Θ hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦ ?_⟩
  obtain ⟨hD, hhom, -⟩ := hmain ε hε hεε₀ hcompact hcrit
  refine ⟨hD, fun R n ↦ ?_⟩
  have := hhom R n
  -- Relabelling the model fibre `Fin r → ℝ` as `F'` composes the characteristic map with an
  -- isomorphism.
  rw [IsCriticalSubmanifold.singularHomologyMap_negativeDiscCharacteristicMap_eq_comp
    hn h.toIsCriticalSubmanifold g.toRiemannianMetric F' (Fin r → ℝ)]
  infer_instance

/-- *Every Morse–Bott normal form attaches the disc bundle of the negative normal bundle across the
level of a compact Morse–Bott submanifold, in cohomology.* Under the hypotheses of
{name}`exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`, there is an
$`\varepsilon_0 > 0` such that for $`0 < \varepsilon < \varepsilon_0` with the band
$`f^{-1}[c - \varepsilon, c + \varepsilon]` compact and all its critical points on {lean}`i`, the
negative disc bundle $`D_{\varepsilon}` lies in the source of {lean}`Θ`, and the characteristic map
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
of {lean}`Θ` ({name}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`) is an isomorphism on
relative singular cohomology, with arbitrary coefficients, in every degree. -/
theorem exists_isIso_singularCohomologyMap_negativeDiscCharacteristicMap [T2Space M]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r) (F' : Type*)
    (Θ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M ∞)
    (hΘz : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ.source)
    (hΘi : ∀ s, Θ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘf : ∀ x ∈ Θ.source, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ → IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) →
      criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ range i →
      ∃ hD : h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Θ.source,
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
          (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
          IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε
              (Θ.contMDiffOn.continuousOn.mono hD) fun x hx ↦ hΘf x (hD hx)) n) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  obtain ⟨ε₀, hε₀, hmain⟩ := h.exists_isIso_negativeNormalGauge hn hfs hdim g hr Θ hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦ ?_⟩
  obtain ⟨hD, -, hcohom⟩ := hmain ε hε hεε₀ hcompact hcrit
  refine ⟨hD, fun R k _ _ N n ↦ ?_⟩
  have := hcohom R k N n
  -- Relabelling the model fibre `Fin r → ℝ` as `F'` composes the characteristic map with an
  -- isomorphism.
  rw [IsCriticalSubmanifold.singularCohomologyMap_negativeDiscCharacteristicMap_eq_comp
    hn h.toIsCriticalSubmanifold g.toRiemannianMetric F' (Fin r → ℝ)]
  infer_instance

/-- A compact band $`f^{-1}[a, b]` around the level {lean}`c` of a compact Morse–Bott submanifold,
holding no other critical points, contains a narrow band $`f^{-1}[c - \varepsilon, c + \varepsilon]`
across which a Morse–Bott normal form attaches the disc bundle of the negative normal bundle,
through a map of pairs which is an isomorphism on relative singular homology and cohomology. -/
private theorem exists_isIso_negativeNormalGauge_of_band [T2Space M]
    [SecondCountableTopology M] [J.Boundaryless] [Nonempty S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
    (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ ε, ∃ hε : 0 < ε, ε ≤ min (c - a) (b - c) ∧
      ∃ ψ : gaugeDiscSpherePair
          (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
          IsIso (TopPair.singularHomologyMap ψ R n)) ∧
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
          (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
          IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := N) ψ n) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  have := h.toIsCriticalSubmanifold.compactSpace_of_isCompact_preimage_Icc (hfs.of_le (by simp))
    hc hac.le hcb.le hcompact hcrit
  obtain ⟨Θ, hΘz, hΘi, hΘf⟩ :=
    h.exists_morseBott_partialDiffeomorph_normalBundle_of_forall_apply_eq hn hdim hfs hc
  obtain ⟨ε₀, hε₀, hmain⟩ := h.exists_isIso_negativeNormalGauge hn hfs hdim g hr Θ hΘz hΘi hΘf
  -- Choose a width `ε` below `ε₀` with `[c - ε, c + ε] ⊆ [a, b]`.
  set ε := min ε₀ (min (c - a) (b - c)) / 2
  have hm : 0 < min ε₀ (min (c - a) (b - c)) := lt_min hε₀ (lt_min (by linarith) (by linarith))
  have hε : 0 < ε := half_pos hm
  have hεm : ε < min ε₀ (min (c - a) (b - c)) := half_lt_self hm
  obtain ⟨hε', hcompact'⟩ :=
    Icc_subset_and_isCompact_preimage_Icc hfs.continuous hcompact
      (hεm.trans_le (min_le_right _ _)).le
  obtain ⟨_, hψ⟩ := hmain ε hε (hεm.trans_le (min_le_left _ _)) hcompact'
    fun x hx ↦ hcrit ⟨hx.1, hε' hx.2⟩
  exact ⟨ε, hε, (hεm.trans_le (min_le_right _ _)).le, _, hψ⟩

/-- *The relative homology across the level of a compact Morse–Bott submanifold is that of the Thom
pair of its negative normal bundle.* Let $`i : S \to M` be a nondegenerate critical submanifold of a
smooth function {lean}`f` on a Hausdorff, second-countable, finite-dimensional, boundaryless
manifold, with {lean}`S` nonempty, $`f = c` along {lean}`i` and Morse index {lean}`r` at every point
of {lean}`i`, and let {lean}`g` be a smooth fibre metric on its normal bundle. Let $`a < c < b` be
such that the band $`f^{-1}[a, b]` is compact and all its critical points lie on {lean}`i`. Give the
total space of the negative normal spaces relative to {lean}`g` the topology of a subspace of the
normal bundle; with it they form a vector bundle $`\nu^-` of rank {lean}`r` over {lean}`S`
({name}`hasLocalContMDiffSubbundleFrames_negativeNormalSpace`).

Then the relative singular homology $`H_n(\{f \le b\}, \{f \le a\})` is isomorphic to the relative
homology $`H_n(\nu^-, \nu^-_0)` of the Thom pair of $`\nu^-`, with $`\nu^-_0` the complement of the
zero section, for coefficients in any abelian category with coproducts and in every degree. -/
theorem nonempty_singularHomology_sublevelPair_iso_thomPair [T2Space M]
    [SecondCountableTopology M] [J.Boundaryless] [Nonempty S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
    (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (n : ℕ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology R n ≅
      (thomPair (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s
        ).singularHomology R n) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  have := h.toIsCriticalSubmanifold.compactSpace_of_isCompact_preimage_Icc (hfs.of_le (by simp))
    hc hac.le hcb.le hcompact hcrit
  have hV := h.hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞) (by simp)
    (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g hr
  let := hV.fiberBundle
  have := hV.vectorBundle
  -- Every critical point of the band lies on the submanifold, hence on the level `c`.
  have hlev : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c := fun x hx hfx ↦ by
    obtain ⟨s, rfl⟩ := hcrit ⟨hx, hfx⟩
    exact hc s
  -- The universe of the unused cohomology coefficient ring is irrelevant; take it to be `0`.
  obtain ⟨ε, hε, hεδ, φ, hφ, -⟩ :=
    h.exists_isIso_negativeNormalGauge_of_band.{u, v, w, _, _, _, _, 0} hn hfs hc hac hcb hcompact
      hcrit hdim g hr
  have hρ := IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn h.toIsCriticalSubmanifold
    g.toRiemannianMetric (F' := Fin r → ℝ) (by simp) (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
  exact ⟨singularHomologySublevelPairIsoSymmetricBand hfs hac hcb hcompact hlev hε hεδ R n ≪≫
    (@asIso _ _ _ _ _ (hφ R n)).symm ≪≫
    asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n)⟩

/-- *Attaching the negative disc bundle through a normal form gives the homology of the Thom pair of
the negative normal bundle.* Let $`i : S \to M` be a compact nondegenerate critical submanifold of a
smooth function {lean}`f` on a Hausdorff manifold, with Morse index {lean}`r` at every point of
{lean}`i`, let {lean}`g` be a smooth fibre metric on its normal bundle and $`\varepsilon > 0`, and
let {lean}`Θ` be a map from the total space of the normal bundle to {lean}`M` which is continuous
and injective on the negative disc bundle $`D_{\varepsilon}` and puts {lean}`f` in the Morse–Bott
normal form $`f(\Theta(v)) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)` there. Give the total
space of the negative normal spaces relative to {lean}`g` the topology of a subspace of the normal
bundle; with it they form a vector bundle $`\nu^-` of rank {lean}`r` over {lean}`S`
({name}`hasLocalContMDiffSubbundleFrames_negativeNormalSpace`).

Then the relative homology
$`H_n(\{f \le c - \varepsilon\} \cup \Theta(D_{\varepsilon}), \{f \le c - \varepsilon\})` of the
lower sublevel with $`D_{\varepsilon}` attached through {lean}`Θ` is isomorphic to the relative
homology $`H_n(\nu^-, \nu^-_0)` of the Thom pair of $`\nu^-`, with $`\nu^-_0` the complement of the
zero section, for coefficients in any abelian category with coproducts and in every degree. -/
theorem nonempty_singularHomology_union_image_negativeDiscBundle_iso_thomPair [T2Space M]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r)
    {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ} (hε : 0 < ε)
    (hΘc : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
    (hΘi : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      InjOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
    (hΘf : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (n : ℕ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    Nonempty ((TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
        {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
          Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε)).singularHomology R n ≅
      (thomPair (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s
        ).singularHomology R n) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  have hV := (h.hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞) (by simp)
    (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g hr).hasLocalSubbundleFrames
  have : T2Space S := i.isEmbedding.t2Space
  set D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  set X : Set M := {y | f y ≤ c - ε}
  have : CompactSpace D :=
    isCompact_iff_compactSpace.1 (h.isCompact_negativeDiscBundle hn hfs hdim g ε)
  -- The attaching map `(D_ε, S_ε) ⟶ (X ∪ Θ (D_ε), X)` induced by `Θ`.
  let φ₀ : C(D, ↥(X ∪ Θ '' D)) := ⟨fun x ↦ ⟨Θ x, Or.inr (mem_image_of_mem Θ x.property)⟩,
    (hΘc.comp_continuous continuous_subtypeVal Subtype.property).subtype_mk _⟩
  have hS (x : ↥(D ∩ {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε})) :
      φ₀ (inclusion inter_subset_left x) ∈ Subtype.val ⁻¹' X := by
    have h₁ := hΘf x x.property.1
    have h₂ : -(2⁻¹ * h.normalHessian hn x.val.proj x.val.snd x.val.snd) = ε := x.property.2
    -- By definition `φ₀` evaluates to `Θ`, and membership in `X` is the inequality defining it.
    change f (Θ x) ≤ c - ε
    linarith
  let φ : h.negativeDiscSpherePair hn P g.toRiemannianMetric ε ⟶
      TopPair.ofSubset (X := TopCat.of ↥(X ∪ Θ '' D)) (Subtype.val ⁻¹' X) :=
    TopPair.ofHom (TopCat.ofHom φ₀) (TopCat.ofHom ⟨fun x ↦ ⟨_, hS x⟩,
      (φ₀.continuous.comp (continuous_inclusion inter_subset_left)).subtype_mk _⟩) (by ext; rfl)
  have hφ : IsClosedEmbedding (TopPair.Hom.fst φ) :=
    φ₀.continuous.isClosedEmbedding fun x y hxy ↦
      Subtype.ext (hΘi x.property y.property (congrArg Subtype.val hxy))
  -- A point of `D_ε` is carried into `X` only if it lies in `S_ε`.
  have hφX (x : D) (hx : TopPair.Hom.fst φ x ∈ Subtype.val ⁻¹' X) :
      -(2⁻¹ * h.normalHessian hn x.val.proj x.val.snd x.val.snd) = ε := by
    have h₁ := hΘf x x.property
    have h₂ := ((IsCriticalSubmanifold.mem_negativeDiscBundle hn).1 x.property).2
    -- By definition `φ` evaluates to `Θ`, and membership in `X` is the inequality defining it.
    change f (Θ x) ≤ c - ε at hx
    linarith
  have hcover : Subtype.val ⁻¹' X ∪ range (TopPair.Hom.fst φ) = univ :=
    eq_univ_of_forall fun y ↦ y.property.imp _root_.id fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have h₁ := IsCriticalSubmanifold.isIso_singularHomologyMap_of_attach_negativeDiscBundle
    (h := h.toIsCriticalSubmanifold) (P := P) (g := g.toRiemannianMetric) hn r hdim hV hε
    ((isClosed_le hfs.continuous continuous_const).preimage continuous_subtypeVal) φ hφ hφX
    hcover R n
  have h₂ := IsCriticalSubmanifold.isIso_singularHomologyMap_negativeDiscThomPairMap
    (h := h.toIsCriticalSubmanifold) (P := P) (g := g.toRiemannianMetric) hn r hdim hV hε R n
  exact ⟨(TopPair.singularHomologyMapIso R (TopPair.ofSubsetPreimageValIso
    (subset_union_left : X ⊆ X ∪ Θ '' D)) n).symm ≪≫
      (asIso (TopPair.singularHomologyMap φ R n)).symm ≪≫
      asIso (TopPair.singularHomologyMap (IsCriticalSubmanifold.negativeDiscThomPairMap
        (h := h.toIsCriticalSubmanifold) (P := P) (g := g.toRiemannianMetric) hn r hε) R n)⟩

/-- *The relative cohomology across the level of a compact Morse–Bott submanifold is that of the
Thom pair of its negative normal bundle.* Under the hypotheses of
{name}`nonempty_singularHomology_sublevelPair_iso_thomPair`, the relative singular cohomology
$`H^n(\{f \le b\}, \{f \le a\})` is isomorphic to the relative cohomology $`H^n(\nu^-, \nu^-_0)` of
the Thom pair of the negative normal bundle $`\nu^-`, with arbitrary coefficients and in every
degree. -/
theorem nonempty_singularCohomology_sublevelPair_iso_thomPair [T2Space M]
    [SecondCountableTopology M] [J.Boundaryless] [Nonempty S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
    (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (N : C) (n : ℕ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology R k N n ≅
      (thomPair (Fin r → ℝ) fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s
        ).singularCohomology R k N n) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  have hV := h.hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞) (by simp)
    (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g hr
  let := hV.fiberBundle
  have := hV.vectorBundle
  -- Every critical point of the band lies on the submanifold, hence on the level `c`.
  have hlev : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c := fun x hx hfx ↦ by
    obtain ⟨s, rfl⟩ := hcrit ⟨hx, hfx⟩
    exact hc s
  obtain ⟨ε, hε, hεδ, φ, -, hφ⟩ :=
    h.exists_isIso_negativeNormalGauge_of_band hn hfs hc hac hcb hcompact hcrit hdim g hr
  have hρ := IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn h.toIsCriticalSubmanifold
    g.toRiemannianMetric (F' := Fin r → ℝ) (by simp) (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε
  have := hφ R k N n
  have := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ R k N n
  -- Cutting off the regular collars `f⁻¹[a, c - ε]` and `f⁻¹[c + ε, b]` narrows the band.
  exact ⟨singularCohomologySublevelPairIsoSymmetricBand R k N hfs hac hcb hcompact hlev hε hεδ n ≪≫
    asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := N) φ n) ≪≫
    (asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      (gaugeDiscSpherePairMap hρ) n)).symm⟩

end IsNondegenerateCriticalSubmanifold

end Attachment

end SmoothEmbedding

section Family

variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I 2 M] {ι : Type*} [Finite ι] {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  [∀ a, FiniteDimensional ℝ (E' a)] [∀ a, TopologicalSpace (H' a)]
  {J : ∀ a, ModelWithCorners ℝ (E' a) (H' a)} [∀ a, TopologicalSpace (S a)]
  [∀ a, ChartedSpace (H' a) (S a)] [∀ a, IsManifold (J a) 1 (S a)]
  [∀ a, NormedAddCommGroup (P a)] [∀ a, NormedSpace ℝ (P a)] [∀ a, FiniteDimensional ℝ (P a)]
  {f : M → ℝ} {n : ℕ∞ω} {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} (hn : n ≠ 0)
  {h : ∀ a, (i a).IsCriticalSubmanifold f}
  {g : ∀ a, RiemannianMetric fun s ↦ (i a).isImmersion.NormalSpace s hn} {ε : ℝ}
  (hdim : ∀ a, Module.finrank ℝ (P a) = Module.finrank ℝ E - Module.finrank ℝ (E' a)) {r : ι → ℕ}
  (hV : ∀ a, letI := (i a).normalSpaceFiberBundle hn (hdim a)
    HasLocalSubbundleFrames (P a) (Fin (r a)) ((h a).negativeNormalSpace hn (g a)))
  (hε : 0 < ε) {Z : Type u} [TopologicalSpace Z] {X : Set Z} (hX : IsClosed X)
  {φ : ∀ a, (h a).negativeDiscSpherePair hn (P a) (g a) ε ⟶ TopPair.ofSubset (X := TopCat.of Z) X}
  (hφ : ∀ a, IsClosedEmbedding (TopPair.Hom.fst (φ a)))
  (hφX : ∀ a (x : (h a).negativeDiscBundle hn (P a) (g a) ε), TopPair.Hom.fst (φ a) x ∈ X →
    -(2⁻¹ * (h a).normalHessian hn x.val.proj x.val.snd x.val.snd) = ε)
  (hdisj : Pairwise fun a b ↦
    Disjoint (range (TopPair.Hom.fst (φ a)) \ X) (range (TopPair.Hom.fst (φ b)) \ X))
  (hφcover : X ∪ ⋃ a, range (TopPair.Hom.fst (φ a)) = univ)

omit [Finite ι] [∀ a, FiniteDimensional ℝ (E' a)] [∀ a, IsManifold (J a) 1 (S a)]
  [∀ a, NormedAddCommGroup (P a)] [∀ a, NormedSpace ℝ (P a)] [∀ a, FiniteDimensional ℝ (P a)] in
include hφ hφX hdisj hφcover in
/-- The hypotheses of the attachment theorems for finite families of gauge disc bundles
({name}`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles` and
{name}`TauCeti.isIso_biproductLift_singularCohomologyMap_of_attach_gaugeDiscBundles`) for the
disc-sphere pairs of the norms
{name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeNormalNorm)}`negativeNormalNorm`,
given those of an attachment of the negative disc bundles: the composites with
{name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.discSpherePairIso)}`discSpherePairIso`
are closed embeddings meeting {lean}`X` only along the sphere bundles, with pairwise disjoint images
outside {lean}`X`, covering {lean}`Z` together with {lean}`X`. -/
private theorem attach_discSpherePairIso_hom_comp_family :
    letI : ∀ a, TopologicalSpace
        (TotalSpace (Fin (r a) → ℝ) fun s ↦ (h a).negativeNormalSpace hn (g a) s) :=
      fun a ↦ subbundleTopology (P a) ((h a).negativeNormalSpace hn (g a))
    letI := fun a ↦ (h a).negativeNormalNorm hn (g a) hε
    (∀ a, IsClosedEmbedding
        (TopPair.Hom.fst (((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom ≫ φ a))) ∧
      (∀ a (v : gaugeDiscBundle (fun v : TotalSpace (Fin (r a) → ℝ)
          (fun s ↦ (h a).negativeNormalSpace hn (g a) s) ↦ ‖v.snd‖)),
        TopPair.Hom.fst (((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom ≫ φ a) v ∈ X →
          (v : TotalSpace (Fin (r a) → ℝ) fun s ↦ (h a).negativeNormalSpace hn (g a) s) ∈
            gaugeSphereBundle (fun v : TotalSpace (Fin (r a) → ℝ)
              (fun s ↦ (h a).negativeNormalSpace hn (g a) s) ↦ ‖v.snd‖)) ∧
      (Pairwise fun a b ↦ Disjoint
        (range (TopPair.Hom.fst (((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom ≫ φ a)) \ X)
        (range (TopPair.Hom.fst (((h b).discSpherePairIso hn (P b) (g b) (r b) hε).hom ≫ φ b)) \
          X)) ∧
      X ∪ ⋃ a, range
        (TopPair.Hom.fst (((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom ≫ φ a)) = univ := by
  let _ (a : ι) : TopologicalSpace
      (TotalSpace (Fin (r a) → ℝ) fun s ↦ (h a).negativeNormalSpace hn (g a) s) :=
    subbundleTopology (P a) ((h a).negativeNormalSpace hn (g a))
  let _ (a : ι) := (h a).negativeNormalNorm hn (g a) hε
  choose h₁ h₂ h₃ using fun a ↦
    (h a).attach_discSpherePairIso_hom_comp hn (P a) (g a) (r a) hε (φ a) (hφ a) (hφX a)
  exact ⟨h₁, h₂,
    fun a b hab ↦ (congrArg₂ (fun s t ↦ Disjoint (s \ X) (t \ X)) (h₃ a) (h₃ b)).mpr (hdisj hab),
    (congrArg (X ∪ ·) (iUnion_congr h₃)).trans hφcover⟩

include hdim hV hε hX hφ hφX hdisj hφcover in
/-- *Attaching the negative disc bundles of finitely many critical submanifolds induces direct-sum
isomorphisms on relative homology.* Let $`i a : S a \to M`, for $`a` in a finite index type, be
critical submanifolds of {lean}`f`, each modelled on its own space, with fibre metrics $`g(a)` on
their normal bundles for which the negative normal spaces form vector bundles $`\nu^- a` of rank
$`r(a)`. Let {lean}`Z` be obtained from a closed subset {lean}`X` by attaching the negative disc
bundles $`D a \varepsilon`, $`\varepsilon > 0`, along their boundaries $`S a \varepsilon`: maps of
pairs $`\varphi a : (D a \varepsilon, S a \varepsilon) \longrightarrow (Z, X)` which are closed
embeddings of $`D a \varepsilon`, send a point of $`D a \varepsilon` into {lean}`X` only if it lies
in $`S a \varepsilon`, have pairwise disjoint images outside {lean}`X`, and cover {lean}`Z` together
with {lean}`X`. Then the maps $`\varphi a` induce an isomorphism
$`\bigoplus a, H_k(D a \varepsilon, S a \varepsilon) \cong H_k(Z, X)` on relative singular homology,
with coefficients in any abelian category with coproducts, in every degree. -/
theorem isIso_biproductDesc_singularHomologyMap_of_attach_negativeDiscBundles
    {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] [HasFiniteBiproducts C] (R : C)
    (k : ℕ) :
    IsIso (biproduct.desc fun a ↦ TopPair.singularHomologyMap (φ a) R k) := by
  let _ (a : ι) : FiberBundle (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
    (i a).normalSpaceFiberBundle hn (hdim a)
  have _ (a : ι) : VectorBundle ℝ (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
    (i a).normalSpaceVectorBundle hn (hdim a)
  let _ (a : ι) : TopologicalSpace
      (TotalSpace (Fin (r a) → ℝ) fun s ↦ (h a).negativeNormalSpace hn (g a) s) :=
    subbundleTopology (P a) ((h a).negativeNormalSpace hn (g a))
  let _ (a : ι) := (hV a).fiberBundle
  have _ (a : ι) := (hV a).vectorBundle
  let _ (a : ι) := (h a).negativeNormalNorm hn (g a) hε
  let _ (a : ι) := (h a).negativeNormalNormedSpace hn (g a) hε
  -- Read each attachment through the disc-sphere pair of the norms `negativeNormalNorm`, and apply
  -- the attachment theorem for finite families of gauge disc bundles.
  have hρ (a : ι) := isFiberGauge_norm
    ((h a).continuous_norm_negativeNormalNorm hn (g a) (r a) (hdim a) hε)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := attach_discSpherePairIso_hom_comp_family hn hε hφ hφX hdisj hφcover
  have key := isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles hρ h₁ hX h₂ h₃ h₄
    R k
  have hmap : IsIso (biproduct.map fun a ↦ TopPair.singularHomologyMap
      ((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom R k) :=
    (biproduct.mapIso fun a ↦ TopPair.singularHomologyMapIso R
      ((h a).discSpherePairIso hn (P a) (g a) (r a) hε) k).isIso_hom
  simp only [TopPair.singularHomologyMap_comp, ← biproduct.map_desc] at key
  exact IsIso.of_isIso_comp_left (biproduct.map fun a ↦ TopPair.singularHomologyMap
    ((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom R k) _

include hdim hV hε hX hφ hφX hdisj hφcover in
/-- *Attaching the negative disc bundles of finitely many critical submanifolds induces direct-sum
isomorphisms on relative cohomology.* Under the hypotheses of
{name}`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_negativeDiscBundles`, the maps
$`\varphi a : (D a \varepsilon, S a \varepsilon) \longrightarrow (Z, X)` induce an isomorphism
$`H^k(Z, X) \cong \bigoplus a, H^k(D a \varepsilon, S a \varepsilon)` on relative singular
cohomology, with arbitrary coefficients, in every degree. -/
theorem isIso_biproductLift_singularCohomologyMap_of_attach_negativeDiscBundles
    {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*) [Ring K]
    [Linear K C] (N : C) (k : ℕ) :
    IsIso (biproduct.lift fun a ↦
      TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (φ a) k) := by
  let _ (a : ι) : FiberBundle (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
    (i a).normalSpaceFiberBundle hn (hdim a)
  have _ (a : ι) : VectorBundle ℝ (P a) fun s ↦ (i a).isImmersion.NormalSpace s hn :=
    (i a).normalSpaceVectorBundle hn (hdim a)
  let _ (a : ι) : TopologicalSpace
      (TotalSpace (Fin (r a) → ℝ) fun s ↦ (h a).negativeNormalSpace hn (g a) s) :=
    subbundleTopology (P a) ((h a).negativeNormalSpace hn (g a))
  let _ (a : ι) := (hV a).fiberBundle
  have _ (a : ι) := (hV a).vectorBundle
  let _ (a : ι) := (h a).negativeNormalNorm hn (g a) hε
  let _ (a : ι) := (h a).negativeNormalNormedSpace hn (g a) hε
  have hρ (a : ι) := isFiberGauge_norm
    ((h a).continuous_norm_negativeNormalNorm hn (g a) (r a) (hdim a) hε)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := attach_discSpherePairIso_hom_comp_family hn hε hφ hφX hdisj hφcover
  have key := isIso_biproductLift_singularCohomologyMap_of_attach_gaugeDiscBundles hρ h₁ hX h₂ h₃ h₄
    R K N k
  have hmap : IsIso (biproduct.map fun a ↦ TopPair.singularCohomologyMap (R := R) (k := K)
      (M := N) ((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom k) :=
    (biproduct.mapIso fun a ↦ @asIso _ _ _ _ _
      ((h a).isIso_singularCohomologyMap_discSpherePairIso_hom hn (P a) (g a) (r a) hε
        R K N k)).isIso_hom
  simp only [TopPair.singularCohomologyMap_comp, ← biproduct.lift_map] at key
  exact IsIso.of_isIso_comp_right _ (biproduct.map fun a ↦ TopPair.singularCohomologyMap
    (R := R) (k := K) (M := N) ((h a).discSpherePairIso hn (P a) (g a) (r a) hε).hom k)

end Family

section Level

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- *The relative homology across a level of finitely many Morse–Bott submanifolds is the sum of the
homologies of the Thom pairs of their negative normal bundles.* Let $`i j : S j \to M`, for $`j` in
a finite index type, be nondegenerate critical submanifolds of a smooth function {lean}`f` on a
Hausdorff, second-countable, finite-dimensional, boundaryless manifold, each modelled on its own
boundaryless model, with $`S(j)` compact and nonempty, pairwise disjoint images, $`f = c` along each
of them and Morse index $`r(j)` at every point of $`i(j)`. Let $`g(j)` be a smooth fibre metric on
the normal bundle of $`i(j)`, and give the total space of the negative normal spaces relative to
$`g(j)` the topology of a subspace of the normal bundle, so that they form a vector bundle
$`\nu^- j` of rank $`r(j)` over $`S(j)`. Let $`a < c < b` be such that the band $`f^{-1}[a, b]`
is compact and all its critical points lie on the submanifolds.

Then the relative singular homology $`H_n(\{f \le b\}, \{f \le a\})` is isomorphic to the coproduct
over $`j` of the relative homologies $`H_n(\nu^- j, (\nu^- j)_0)` of the Thom pairs, for
coefficients in any abelian category with coproducts and in every degree. -/
theorem SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b c : ℝ} (hc : ∀ j s, f (i j s) = c) (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology R n ≅
      ∐ fun j ↦ (thomPair (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s).singularHomology R n) := by
  let : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  obtain ⟨Θ, -, -, hΘf, ε₀, hε₀, hmain⟩ :=
    nonempty_singularHomology_sublevelPair_iso_sigma_negativeDiscBundle hn h hfs hc hd hac hcb
      hcompact hcrit hdim g
  have hε : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨half_pos hε₀, half_lt_self hε₀⟩
  obtain ⟨hD, -, hiso⟩ := hmain _ hε
  obtain ⟨e⟩ := hiso R n
  -- Each summand, the lower sublevel with one negative disc bundle attached, is a Thom pair.
  exact ⟨e ≪≫ Sigma.mapIso fun j ↦
    ((h j).nonempty_singularHomology_union_image_negativeDiscBundle_iso_thomPair hn hfs (hdim j)
      (g j) (hr j) hε.1 ((Θ j).contMDiffOn_toFun.continuousOn.mono (hD j))
      ((Θ j).injOn.mono (hD j)) (fun x hx ↦ hΘf j x (hD j hx)) R n).some⟩

/-- *The relative homology across a critical level of a Morse–Bott function is the sum of the
homologies of the Thom pairs of the negative normal bundles on that level.* Let the family
$`i j : S j \to M` exhibit {lean}`f` as a Morse–Bott function ({name}`TauCeti.IsMorseBottFamily`) on
a Hausdorff second-countable boundaryless manifold, not necessarily compact, with pieces modelled on
boundaryless models and Morse index $`r(j)` at every point of $`i(j)`, and let $`g(j)` be a smooth
fibre metric on the normal bundle of $`i(j)`. Give the total space of the negative normal spaces
relative to $`g(j)` the topology of a subspace of the normal bundle, so that they form a vector
bundle $`\nu^- j` of rank $`r(j)` over $`S(j)`. Let $`a < c < b` be such that the band
$`f^{-1}[a, b]` is compact and {lean}`c` is its only critical value, and index the pieces on the
level $`f = c` by {lean}`{j // ∀ s, f (i j s) = c}`; they lie in the band, so they are finitely many
and compact.

Then the relative singular homology $`H_n(\{f \le b\}, \{f \le a\})` is isomorphic to the coproduct
over the pieces on the level {lean}`c` of the relative homologies $`H_n(\nu^- j, (\nu^- j)_0)` of
their Thom pairs, for coefficients in any abelian category with coproducts and in every degree. If
{lean}`c` is not a critical value there are no such pieces, and the coproduct is zero. -/
theorem IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    -- The pieces are finitely many, so the coproduct exists in the abelian category `C`.
    haveI := h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ id
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology R n ≅
      ∐ fun j : {j // ∀ s, f (i j s) = c} ↦ (thomPair (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s).singularHomology R n) := by
  -- The pieces on the level `c` lie in the compact band, so they are finitely many and compact.
  have := h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ id
  have (j : ι) : Nonempty (S j) := h.nonempty j
  have (j : {j // ∀ s, f (i j s) = c}) : CompactSpace (S j) :=
    h.compactSpace_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ j.property
  refine SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair
    (ι := {j // ∀ s, f (i j s) = c}) (S := fun j ↦ S j) (P := fun j ↦ P j) (J := fun j ↦ J j)
    (i := fun j ↦ i j) hn (fun j ↦ h.isNondegenerateCriticalSubmanifold j) h.contMDiff
    (fun j ↦ j.property) (fun j k hjk ↦ h.pairwise_disjoint_range fun he ↦ hjk (Subtype.ext he))
    hac hcb hcompact (fun x ⟨hx, hfx⟩ ↦ ?_)
    (fun j ↦ hdim j) (fun j ↦ g j) (fun j ↦ hr j) R n
  -- A critical point in the band has value `c`, so its piece lies on the level `c`.
  exact h.mem_iUnion_range_of_apply_eq hn hx (hcrit _ hx hfx)

end Level

end TauCeti
