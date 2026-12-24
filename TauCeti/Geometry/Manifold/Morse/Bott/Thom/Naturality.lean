/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Negative disc-sphere pairs and Thom pairs along a map

Let $`\sigma : M \to M'` be a $`C^1` map between boundaryless manifolds, $`f : M' \to \mathbb{R}`,
and let $`i : S \to M` and $`i' : S \to M'` be embeddings with $`\sigma \circ i = i'`, such that
$`i` is a critical submanifold of $`f \circ \sigma` and $`i'` one of $`f`, and suppose that
$`\sigma` is $`C^2` with invertible differential at the points of $`i`. The main case is a
diffeomorphism $`\sigma` and a critical submanifold $`i'` of $`f`, with $`i = \sigma^{-1} \circ i'`.
Let $`g` and $`g'` be fibre metrics on the normal bundles of $`i` and $`i'` which correspond under
the normal maps induced by $`d\sigma`; for every $`g'` there is such a $`g`, namely $`g'` pulled
back along these normal maps.

The map of normal bundles induced by $`d\sigma` ({name}`TauCeti.SmoothEmbedding.normalBundleMap`)
then carries the negative disc bundle $`D_{\varepsilon}` of $`f \circ \sigma` into that of $`f`, and
the negative sphere bundle $`S_{\varepsilon}` into that of $`f`, because it carries the normal
Hessian of $`f` back to that of $`f \circ \sigma`. So it is a map of negative disc-sphere pairs
$`(D_{\varepsilon}(f \circ \sigma), S_{\varepsilon}(f \circ \sigma)) \longrightarrow (D_{\varepsilon}(f), S_{\varepsilon}(f))`
({forward}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairMap`).

When both submanifolds are nondegenerate, their negative normal bundles $`\nu^-` are identified by
the fibrewise isomorphisms
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp)}`negativeNormalSpaceEquivOfComp`,
the normal map induced by $`d\sigma` followed by the projection onto the negative normal space of
$`g'`. For corresponding metrics the normal map already carries negative normal vectors to negative
normal vectors, so these isomorphisms are the normal map itself
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq)}`IsNondegenerateCriticalSubmanifold.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq`),
and they are continuous on the total spaces of the negative normal bundles, whatever model fibre
labels them
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.continuous_negativeNormalSpaceEquivOfComp)}`IsNondegenerateCriticalSubmanifold.continuous_negativeNormalSpaceEquivOfComp`).
The inclusions of the negative disc-sphere pairs into the Thom pairs $`(\nu^-, \nu^-_0)` of the
negative normal bundles then form a commutative square with the map of disc-sphere pairs above and
the map of Thom pairs of these fibrewise isomorphisms ({name}`TauCeti.thomPairMapOfFiberwise`)
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeDiscSpherePairMap_comp_negativeDiscThomPairMap)}`IsNondegenerateCriticalSubmanifold.negativeDiscSpherePairMap_comp_negativeDiscThomPairMap`).

The relative homology across a critical level is computed through the negative disc-sphere pair, its
inclusion into the Thom pair of $`\nu^-`, and the twisted Thom isomorphism of $`\nu^-`. The square
here is the step of the comparison of these identifications for $`f \circ \sigma` and for $`f` that
passes from the disc-sphere pairs to the Thom pairs; on the Thom pairs, the fibrewise isomorphisms
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp)}`negativeNormalSpaceEquivOfComp`
are those which identify the orientation local systems of the two negative normal bundles
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceSignLocalSystemIsoOfComp)}`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceSignLocalSystemIsoOfComp`).

For corresponding metrics, these fibrewise isomorphisms also carry the gauge
$`v \mapsto \sqrt{-\tfrac{1}{2} \operatorname{Hess}_s(v, v) / \varepsilon}` of the negative disc
bundles of $`f \circ \sigma` to that of $`f`
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalGauge_negativeNormalSpaceEquivOfComp)}`IsNondegenerateCriticalSubmanifold.negativeNormalGauge_negativeNormalSpaceEquivOfComp`),
so they map the disc-sphere pairs of these gauges, the sources of the characteristic maps
({name (full := TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap)}`IsCriticalSubmanifold.negativeDiscCharacteristicMap`),
to one another. For a diffeomorphism $`\sigma`, a Morse–Bott normal form $`\Theta` of $`f` pulls
back to the normal form $`\Theta_{\sigma} = \sigma^{-1} \circ \Theta \circ d\sigma` of
$`f \circ \sigma` ({name}`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`). On the
negative disc bundles, $`\sigma` carries the characteristic map of $`\Theta_{\sigma}` at a vector to
the characteristic map of $`\Theta` at its image under these isomorphisms
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph)}`apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`). This is the
comparison, through $`\sigma`, of the attachments of the negative disc bundles of $`f \circ \sigma`
and of $`f` across a critical level, by which the relative homology across the level is identified
with that of the disc-sphere pairs. As maps of pairs, the characteristic map $`\psi'` of
$`\Theta_{\sigma}` followed by the map of sublevel pairs $`\sigma_*` induced by $`\sigma`
({name}`TauCeti.sublevelPairMap`) is the map $`\varphi_*` of gauge disc-sphere pairs of these
isomorphisms ({name}`TauCeti.gaugeDiscSpherePairMapOfFiberwise`) followed by the characteristic map
$`\psi` of $`\Theta`, $`\psi' \gg \sigma_* = \varphi_* \gg \psi`
({forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap)}`negativeDiscCharacteristicMap_comp_sublevelPairMap`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`). This is the
hypothesis under which the twisted homology of disc-bundle attachments is natural along bundle
isomorphisms
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair")}`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality`,
in the namespace {name}`TauCeti.VectorBundleOrientationCover`), so through it $`\sigma` acts on the
twisted description of the homology across the level by the change of coefficients along the
identification of the orientation local systems.

## Main definitions

* {forward}`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairMap`: the map of
  negative disc-sphere pairs induced by $`d\sigma`.

## Main results

In the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeDiscSpherePairMap_comp_negativeDiscThomPairMap)}`negativeDiscSpherePairMap_comp_negativeDiscThomPairMap`:
  the square of maps of pairs $`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)`
  commutes.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalGauge_negativeNormalSpaceEquivOfComp)}`negativeNormalGauge_negativeNormalSpaceEquivOfComp`
  and
  {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.mk_negativeNormalSpaceEquivOfComp_mem_gaugeDiscBundle_iff)}`mk_negativeNormalSpaceEquivOfComp_mem_gaugeDiscBundle_iff`:
  the identifications of the negative normal bundles preserve the gauges of the negative disc
  bundles and their disc bundles.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph)}`apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph`:
  $`\sigma` carries the characteristic map of the pulled-back normal form to that of the normal
  form.
* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap)}`negativeDiscCharacteristicMap_comp_sublevelPairMap`:
  the same comparison as a square of maps of pairs, $`\psi' \gg \sigma_* = \varphi_* \gg \psi`.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (bundle maps) and §9 (the Thom pair $`(E, E_0)`).
-/

public section

noncomputable section

open Bundle CategoryTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothEmbedding

variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  {E' : Type u} {H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']
  {F G : Type*} {S : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S]
  {f : M' → ℝ} {n n' : ℕ∞ω} {i : SmoothEmbedding J I n S M} {i' : SmoothEmbedding J I' n' S M'}
  (hn : n ≠ 0) (hn' : n' ≠ 0) {σ : M → M'} (hσi : σ ∘ i = i')
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
  {g' : RiemannianMetric fun s ↦ i'.isImmersion.NormalSpace s hn'} (P P' : Type*) {ε : ℝ}

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold (f ∘ σ)) (h' : i'.IsCriticalSubmanifold f)

include h h' in
/-- For corresponding metrics, the map of normal bundles induced by {lean}`σ` carries the subspace
$`D_{\varepsilon} \cap \{-\tfrac{1}{2} \operatorname{Hess}_s(v, v) = \varepsilon\}` of the negative
disc-sphere pair of $`f \circ \sigma` relative to {lean}`g` into that of {lean}`f` relative to
{lean}`g'`. -/
private theorem normalBundleMap_mem_negativeDiscBundle_inter
    (hσ : ∀ s, ContMDiffAt I I' 2 σ (i s)) (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hx : x ∈ h.negativeDiscBundle hn P g ε ∩
      {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε}) :
    i.normalBundleMap (K' := P') i' hn hn' (u := fun s ↦ s) hσi x ∈
      h'.negativeDiscBundle hn' P' g' ε ∩
        {x | -(2⁻¹ * h'.normalHessian hn' x.proj x.snd x.snd) = ε} := by
  refine ⟨(h.preimage_normalBundleMap_negativeDiscBundle hn hn' hσi h' hσ hσs hg ε).ge hx.1, ?_⟩
  rw [Set.mem_ofPred_eq, normalBundleMap_apply,
    h.normalHessian_normalMap hn hn' hσi h' (hσ x.proj)]
  exact hx.2

/-- *The map of negative disc-sphere pairs along a map.* Let {lean}`σ` be a $`C^1` map with
$`\sigma \circ i = i'`, where {lean}`i` is a critical submanifold of $`f \circ \sigma` and
{lean}`i'` one of {lean}`f`, and suppose that {lean}`σ` is $`C^2` with invertible differential at
the points of {lean}`i` and that the normal maps induced by $`d\sigma` carry the fibre metric
{lean}`g` to {lean}`g'`. Then the map of normal bundles induced by $`d\sigma` is a map of negative
disc-sphere pairs
$`(D_{\varepsilon}(f \circ \sigma), S_{\varepsilon}(f \circ \sigma)) \longrightarrow (D_{\varepsilon}(f), S_{\varepsilon}(f))`,
the pairs taken relative to {lean}`g` and to {lean}`g'`. -/
def negativeDiscSpherePairMap (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    h.negativeDiscSpherePair hn P g ε ⟶ h'.negativeDiscSpherePair hn' P' g' ε :=
  TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨i.normalBundleMap (K' := P') i' hn hn' (u := fun s ↦ s) hσi x.val,
        (h.preimage_normalBundleMap_negativeDiscBundle hn hn' hσi h' hσ₂ hσs hg
          ε).ge x.property⟩,
      ((i.continuous_normalBundleMap i' hn hn' hσ hσi).comp
        continuous_subtypeVal).subtype_mk _⟩
    fun _ hx ↦ normalBundleMap_mem_negativeDiscBundle_inter hn hn' hσi P P' h h'
      hσ₂ hσs hg hx

/-- On the negative disc bundle, the map of negative disc-sphere pairs along {lean}`σ` is the map of
normal bundles induced by $`d\sigma`. -/
@[simp]
theorem coe_negativeDiscSpherePairMap_fst_apply (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    (x : h.negativeDiscBundle hn P g ε) :
    (TopPair.Hom.fst (h.negativeDiscSpherePairMap hn hn' hσi P P' h' hσ hσ₂ hσs hg ε) x).val =
      i.normalBundleMap i' hn hn' (u := fun s ↦ s) hσi x.val := by
  rw [negativeDiscSpherePairMap, TopPair.ofInclusionMap_fst_apply]
  rfl

/-- On the negative sphere bundle, the map of negative disc-sphere pairs along {lean}`σ` is the map
of normal bundles induced by $`d\sigma`. -/
@[simp]
theorem coe_negativeDiscSpherePairMap_snd_apply (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    (x : ↥(h.negativeDiscBundle hn P g ε ∩
      {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε})) :
    (TopPair.Hom.snd (h.negativeDiscSpherePairMap hn hn' hσi P P' h' hσ hσ₂ hσs hg ε) x).val =
      i.normalBundleMap i' hn hn' (u := fun s ↦ s) hσi x.val := by
  rw [negativeDiscSpherePairMap, TopPair.ofInclusionMap_snd_apply]
  rfl

end IsCriticalSubmanifold

namespace IsNondegenerateCriticalSubmanifold

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (h : i.IsNondegenerateCriticalSubmanifold (f ∘ σ))
  (h' : i'.IsNondegenerateCriticalSubmanifold f)

/-- *The negative disc-sphere pairs and the Thom pairs along a map.* Let {lean}`σ` be a $`C^1` map
with $`\sigma \circ i = i'`, where {lean}`i` is a Morse–Bott submanifold of $`f \circ \sigma` and
{lean}`i'` one of {lean}`f`, and suppose that {lean}`σ` is $`C^2` with invertible differential at
the points of {lean}`i` and that the normal maps induced by $`d\sigma` carry the fibre metric
{lean}`g` to {lean}`g'`. Let {lean}`r` be the rank of the negative normal bundles and
$`\varepsilon > 0`. Then the inclusions
$`(D_{\varepsilon}, S_{\varepsilon}) \longrightarrow (\nu^-, \nu^-_0)` of the negative disc-sphere
pairs into the Thom pairs of the negative normal bundles intertwine the map of disc-sphere pairs
induced by $`d\sigma` with the map of Thom pairs of the fibrewise isomorphisms
{name}`negativeNormalSpaceEquivOfComp`. -/
@[reassoc]
theorem negativeDiscSpherePairMap_comp_negativeDiscThomPairMap (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (r : ℕ)
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P' (F' := Fin r → ℝ) (h'.negativeNormalSpace hn' g')
    h.negativeDiscSpherePairMap hn hn' hσi P P' h'.toIsCriticalSubmanifold hσ hσ₂ hσs hg ε ≫
        h'.negativeDiscThomPairMap hn' P' g' r hε =
      h.negativeDiscThomPairMap hn P g r hε ≫
        thomPairMapOfFiberwise (g := ContinuousMap.id S)
          (φ := fun s ↦ (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ s)
            (isRegularPoint_iff.2 (hσs s).surjective)).toContinuousLinearEquiv)
          (h.continuous_negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' P P' hσ hσ₂ hσs hg
            (Fin r → ℝ)) := by
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := subbundleTopology P' (F' := Fin r → ℝ) (h'.negativeNormalSpace hn' g')
  refine TopPair.hom_ext_of_fst _
    (TopCat.ext fun (x : h.negativeDiscBundle hn P g ε) ↦ ?_)
  -- The carriers of the pairs are the disc bundles and total spaces only up to unfolding, so
  -- first split each composite into its evaluations at `x`.
  change TopPair.Hom.fst (h'.negativeDiscThomPairMap hn' P' g' r hε)
      (TopPair.Hom.fst (h.negativeDiscSpherePairMap hn hn' hσi P P' h'.toIsCriticalSubmanifold hσ
        hσ₂ hσs hg ε) x) =
    TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id S)
      (φ := fun s ↦ (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ s)
        (isRegularPoint_iff.2 (hσs s).surjective)).toContinuousLinearEquiv)
      (h.continuous_negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' P P' hσ hσ₂ hσs hg
        (Fin r → ℝ)))
      (TopPair.Hom.fst (h.negativeDiscThomPairMap hn P g r hε) x)
  refine (IsCriticalSubmanifold.negativeDiscThomPairMap_fst_apply hn' _ P' g' r hε _).trans ?_
  rw [IsCriticalSubmanifold.negativeDiscThomPairMap_fst_apply]
  refine Eq.trans ?_ (thomPairMapOfFiberwise_fst_apply _ _).symm
  -- Compare the two vectors in the normal bundle of `i'`, where both are `dσ` of `x`.
  refine injective_totalSpace_subbundle P' (Fin r → ℝ) (h'.negativeNormalSpace hn' g') ?_
  refine (h.coe_negativeDiscSpherePairMap_fst_apply hn hn' hσi P P' h'.toIsCriticalSubmanifold hσ
    hσ₂ hσs hg x).trans ?_
  rw [normalBundleMap_apply]
  simp only [ContinuousMap.id_apply]
  exact congrArg (TotalSpace.mk _)
    ((h.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq hn hn' hσi h' g g' (hσ₂ x.val.proj)
      (hσs x.val.proj) (hg x.val.proj)
        ⟨x.val.snd, IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn
          x.property⟩).symm.trans
      (congrArg Subtype.val
        (congrFun (LinearEquiv.coe_toContinuousLinearEquiv' _) _).symm))

/-- *The gauges of the negative disc bundles along a map.* Let {lean}`σ` be $`C^2` with invertible
differential at the points of {lean}`i`, with $`\sigma \circ i = i'`, where {lean}`i` is a
Morse–Bott submanifold of $`f \circ \sigma` and {lean}`i'` one of {lean}`f`, and let the normal maps
induced by $`d\sigma` carry the fibre metric {lean}`g` to {lean}`g'`. Then the identifications
{name}`negativeNormalSpaceEquivOfComp` of the negative normal bundles carry the gauge
$`v \mapsto \sqrt{-\tfrac{1}{2} \operatorname{Hess}_s(v, v) / \varepsilon}` of the negative disc
bundles of $`f \circ \sigma` relative to {lean}`g` to that of {lean}`f` relative to {lean}`g'`,
whatever model fibre {lean}`F''` labels the negative normal bundles. So they carry the disc and
sphere bundles of the one gauge onto those of the other.
-/
theorem negativeNormalGauge_negativeNormalSpaceEquivOfComp
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (F'' : Type*)
    (ε : ℝ) (v : TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g s) :
    h'.negativeNormalGauge hn' g' F'' ε (TotalSpace.mk' F'' v.proj
        (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ v.proj)
          (isRegularPoint_iff.2 (hσs v.proj).surjective) v.snd)) =
      h.negativeNormalGauge hn g F'' ε v := by
  simp only [IsCriticalSubmanifold.negativeNormalGauge_apply]
  rw [h.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq hn hn' hσi h' g g' (hσ₂ v.proj)
      (hσs v.proj) (hg v.proj),
    h.normalHessian_normalMap hn hn' hσi h'.toIsCriticalSubmanifold (hσ₂ v.proj)]

/-- In the setting of {name}`negativeNormalGauge_negativeNormalSpaceEquivOfComp`, the identification
{name}`negativeNormalSpaceEquivOfComp` of the negative normal bundles carries a vector into the disc
bundle of the gauge of size {lean}`ε` of {lean}`f` exactly when the vector lies in that of
$`f \circ \sigma`. -/
theorem mk_negativeNormalSpaceEquivOfComp_mem_gaugeDiscBundle_iff
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (F'' : Type*)
    (ε : ℝ) {v : TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g s} :
    TotalSpace.mk' F'' v.proj (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ v.proj)
        (isRegularPoint_iff.2 (hσs v.proj).surjective) v.snd) ∈
        gaugeDiscBundle (h'.negativeNormalGauge hn' g' F'' ε) ↔
      v ∈ gaugeDiscBundle (h.negativeNormalGauge hn g F'' ε) := by
  rw [mem_gaugeDiscBundle, mem_gaugeDiscBundle,
    h.negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' hσi h' hσ₂ hσs hg]

end IsNondegenerateCriticalSubmanifold

end TauCeti.SmoothEmbedding

/-! ### The characteristic map of a pulled-back normal form -/

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M E' M' S : Type u} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S]
  {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  {f : M' → ℝ} {n n' r m : ℕ∞ω} {i : SmoothEmbedding J I n S M}
  {i' : SmoothEmbedding J I' n' S M'} [IsManifold J (r + 1) S] [IsManifold I (r + 1) M]
  [IsManifold I' (r + 1) M'] (hn : n ≠ 0) (hn' : n' ≠ 0) (hnr : r + 1 ≤ n) (hnr' : r + 1 ≤ n')
  (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ F)
  (hdim' : Module.finrank ℝ P' = Module.finrank ℝ E' - Module.finrank ℝ F)
  (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : r + 1 ≤ m) (hm2 : 2 ≤ m) (hσi : σ ∘ i = i')
  (h : i.IsNondegenerateCriticalSubmanifold (f ∘ σ))
  (h' : i'.IsNondegenerateCriticalSubmanifold f)
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
  {g' : RiemannianMetric fun s ↦ i'.isImmersion.NormalSpace s hn'}
  (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
    (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
  (Θ : haveI : IsManifold J 1 S := .of_le (n := r + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
    letI := i'.normalSpaceFiberBundle hn' hdim'
    PartialDiffeomorph (J.prod 𝓘(ℝ, P')) I'
      (TotalSpace P' (fun s ↦ i'.isImmersion.NormalSpace s hn')) M' r)
  (F'' : Type*) {c ε : ℝ} (hε : 0 < ε)
  (hΘc : ContinuousOn Θ (h'.negativeDiscBundle hn' P' g' ε))
  (hΘf : ∀ x ∈ h'.negativeDiscBundle hn' P' g' ε,
    f (Θ x) = c + 2⁻¹ * h'.normalHessian hn' x.proj x.snd x.snd)

include hg in
/-- *The characteristic maps of a normal form and of its pullback along a diffeomorphism.* Let
$`\sigma : M \to M'` be a diffeomorphism with $`\sigma \circ i = i'`, where {lean}`i` is a
Morse–Bott submanifold of $`f \circ \sigma` and {lean}`i'` one of {lean}`f`, and let the normal maps
induced by $`d\sigma` carry the fibre metric {lean}`g` to {lean}`g'`. Let {lean}`Θ` be a partial
diffeomorphism from the normal bundle of {lean}`i'` to {lean}`M'` which is continuous on the
negative disc bundle $`D_{\varepsilon}(f)`, $`\varepsilon > 0`, and puts {lean}`f` in the Morse–Bott
normal form there, and let $`\Theta_{\sigma} = \sigma^{-1} \circ \Theta \circ d\sigma` be its
pullback, which does the same for $`f \circ \sigma` on $`D_{\varepsilon}(f \circ \sigma)`. Then
{lean}`σ` carries the characteristic map
$`(D_{\rho}(\nu^-), S_{\rho}(\nu^-)) \longrightarrow (\{f \circ \sigma \le c + \varepsilon\}, \{f \circ \sigma \le c - \varepsilon\})`
of $`\Theta_{\sigma}` at each vector {lean}`v` to the characteristic map of {lean}`Θ` at the image
of {lean}`v` under the identification {name}`negativeNormalSpaceEquivOfComp` of the negative normal
bundles, which preserves the gauges ({name}`negativeNormalGauge_negativeNormalSpaceEquivOfComp`).
This is the square comparing the attachments of the negative disc bundles of $`f \circ \sigma` and
of {lean}`f` across the level {lean}`c` through {lean}`σ`, read on the disc bundle. -/
theorem apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph
    (v : gaugeDiscBundle (h.negativeNormalGauge hn g F'' ε)) :
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g)
    letI := subbundleTopology P' (F' := F'') (h'.negativeNormalSpace hn' g')
    σ (TopPair.Hom.fst (h.negativeDiscCharacteristicMap hn g F'' hε
        (h.continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr hnr'
          hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘc)
        (h.comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn' hnr
          hnr' hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘf)) v).val =
      (TopPair.Hom.fst (h'.negativeDiscCharacteristicMap hn' g' F'' hε hΘc hΘf)
        ⟨_, (h.mk_negativeNormalSpaceEquivOfComp_mem_gaugeDiscBundle_iff hn hn' hσi h'
          (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
          (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'' ε).2
          v.property⟩).val := by
  rw [IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply,
    IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply,
    apply_comapNormalBundlePartialDiffeomorph, normalBundleMap_apply]
  exact congrArg Θ (congrArg (TotalSpace.mk _)
    (h.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq hn hn' hσi h' g g' _
      (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg _) _).symm)

include hg in
/-- *The characteristic maps of a normal form and of its pullback, as maps of pairs.* In the setting
of {name}`apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph`, the
characteristic map $`\psi'` of the pulled-back normal form
$`\Theta_{\sigma} = \sigma^{-1} \circ \Theta \circ d\sigma`, followed by the map of sublevel pairs
$`(\{f \circ \sigma \le c + \varepsilon\}, \{f \circ \sigma \le c - \varepsilon\}) \longrightarrow (\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\})`
induced by {lean}`σ`, is the map of disc-sphere pairs $`\varphi_*` of the identification
$`\varphi =` {name}`negativeNormalSpaceEquivOfComp` of the negative normal bundles, followed by the
characteristic map $`\psi` of {lean}`Θ`:

$`\psi' \gg \sigma_* = \varphi_* \gg \psi`.

So {lean}`σ` intertwines the attachments of the negative disc bundles of $`f \circ \sigma` and of
{lean}`f` across the level {lean}`c`, and with it the identifications of the relative homology
across the level that these attachments give. -/
@[reassoc]
theorem negativeDiscCharacteristicMap_comp_sublevelPairMap :
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g)
    letI := subbundleTopology P' (F' := F'') (h'.negativeNormalSpace hn' g')
    h.negativeDiscCharacteristicMap hn g F'' hε
        (h.continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr hnr'
          hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘc)
        (h.comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn' hnr
          hnr' hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘf) ≫
        sublevelPairMap (f := f ∘ σ) (f' := f) σ.toHomeomorph.toContinuousMap
          (fun _ ↦ le_rfl) _ =
      gaugeDiscSpherePairMapOfFiberwise (F := F'') (F' := F'')
          (E := fun s ↦ h'.negativeNormalSpace hn' g' s)
          (E' := fun s ↦ h.negativeNormalSpace hn g s) (g := ContinuousMap.id S)
          (φ := fun s ↦ (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g'
            (σ.contMDiff.of_le hm2).contMDiffAt
            (isRegularPoint_iff.2
              (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
            ).toContinuousLinearEquiv)
          (h.continuous_negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' P P'
            (σ.contMDiff.of_le (one_le_two.trans hm2))
            (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
            (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'')
          (h.negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' hσi h'
            (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
            (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'' ε) ≫
        h'.negativeDiscCharacteristicMap hn' g' F'' hε hΘc hΘf := by
  let := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g)
  let := subbundleTopology P' (F' := F'') (h'.negativeNormalSpace hn' g')
  refine TopPair.hom_ext_of_fst _
    (TopCat.ext fun (v : gaugeDiscBundle (h.negativeNormalGauge hn g F'' ε)) ↦ Subtype.ext ?_)
  -- Both sides evaluate composites of maps of pairs at `v`. The carriers of the pairs are the
  -- sublevels and disc bundles only up to unfolding, so the evaluation lemmas of `σ_*` and `φ_*`
  -- are chained by `Eq.trans` and `congrArg` instead of rewriting the composites.
  refine ((coe_sublevelPairMap_fst_apply _ _ _ _).trans
    (h.apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph hn hn' hnr hnr'
      hdim hdim' σ hm hm2 hσi h' hg Θ F'' hε hΘc hΘf v)).trans
    (congrArg (fun w ↦ (TopPair.Hom.fst (h'.negativeDiscCharacteristicMap hn' g' F'' hε hΘc
      hΘf) w).val) (Subtype.ext ?_))
  -- The evaluation lemma of `φ_*`, its arguments read off the goal, gives the point
  -- `(ContinuousMap.id S v.proj, φ.toContinuousLinearEquiv v.snd)`. It is the point
  -- `(v.proj, φ v.snd)` of the goal by `ContinuousMap.id_apply` and
  -- `LinearEquiv.coe_toContinuousLinearEquiv'`, which hold by `rfl`. The second cannot be
  -- rewritten with, by `rw` or `simp`: the fibre of the point depends on its base point, and the
  -- goal typechecks only up to unfolding the carriers.
  exact Eq.symm (coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply _ _ v)

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
