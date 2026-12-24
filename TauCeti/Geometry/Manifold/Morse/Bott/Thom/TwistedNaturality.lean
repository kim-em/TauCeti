/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Naturality
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair
public import TauCeti.Geometry.Manifold.Morse.SpectralSequence
import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted homology across a Morse–Bott level under diffeomorphisms

Let $`\sigma : M \to M'` be a diffeomorphism and $`f : M' \to \mathbb{R}`. Let $`i' j : S j \to M'`,
for $`j` in a finite type, be Morse–Bott submanifolds of $`f` and $`i j : S j \to M` the
corresponding Morse–Bott submanifolds of $`f \circ \sigma`, with $`\sigma \circ i j = i' j`, and
give their normal bundles fibre metrics $`g j` and $`g' j` which correspond under the normal maps
induced by $`d\sigma`. Let $`\Theta j` be normal forms of $`f` on the negative disc bundles
$`D_{\varepsilon}(f)`, $`f(\Theta j v) = c + \frac{1}{2} \operatorname{Hess}_s(v, v)`, and
$`\Theta_\sigma j = \sigma^{-1} \circ \Theta j \circ d\sigma` their pullbacks, which are normal
forms of $`f \circ \sigma` on $`D_{\varepsilon}(f \circ \sigma)`
({name}`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`). Their characteristic maps
$`\psi j` and $`\psi' j` attach the negative disc bundles across the level $`c`, and $`\sigma`
intertwines them: $`\psi' j \gg \sigma_* = \varphi_* \gg \psi j`, where $`\varphi j` identifies the
negative normal bundles of $`i j` and $`i' j`
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap)}`IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap`,
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp)}`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp`).

Suppose that the negative normal spaces have local frames indexed by finite types $`\kappa j`, so
that they form vector bundles $`\nu^- j` over $`S j` for $`f \circ \sigma` and $`\nu'^- j` for $`f`,
of rank $`|\kappa j|`, and that the $`\psi j` decompose the homology across the level of $`f` with
coefficients in a commutative ring $`K`, as the characteristic maps of small negative disc bundles
do
({name (full := TauCeti.SmoothEmbedding.exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap)}`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`,
in the namespace {name}`TauCeti.SmoothEmbedding`). Then this file proves, over every commutative
ring $`K`, $`\mathbb{Z}` included, and with no orientation of the negative normal bundles:

* The $`\psi' j` decompose the homology across the level of $`f \circ \sigma` as well
  ({forward (full := TauCeti.SmoothEmbedding.isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp)}`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp`):
  $`\sigma` induces an isomorphism of the sublevel pairs
  ({name}`TauCeti.sublevelPairIsoOfHomeomorph`), and $`\varphi j` an isomorphism on the homology of
  the disc-sphere pairs
  ({name (full := TauCeti.VectorBundleOrientationCover.isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise)}`isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`).
* Bott's description of the homology across the level,
  $`H_n(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong \bigoplus_{|\kappa j| \le n} H_{n - |\kappa j|}(S j; o(\nu'^- j) \otimes K)`,
  read through the $`\psi j`
  ({name (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`,
  in the namespace {name}`TauCeti.VectorBundleOrientationCover`), is natural in $`\sigma`: the map
  $`\sigma_*` of sublevel pairs corresponds to the direct sum of the changes of coefficients along
  the isomorphisms $`o(\nu^- j) \cong o(\nu'^- j)` of orientation local systems induced by
  $`d\sigma`
  ({forward (full := TauCeti.SmoothEmbedding.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp`).
* The same holds on the first page of the critical-band spectral sequence. Let
  $`a : \mathbb{Z} \to \mathbb{R}` be monotone, with the band $`f^{-1}[a q, a (q + 1)]` compact and
  its critical values in $`(c - \varepsilon, c + \varepsilon) \subseteq [a q, a (q + 1)]`. Read the
  objects at $`(p, q)` on the first pages of $`f \circ \sigma` and of $`f` through the critical
  parts of the bands ({name}`TauCeti.filteredSpaceSpectralSequenceFirstPageXIsoOfCollars`) and then
  through these descriptions. Then the isomorphism of spectral sequences induced by $`\sigma`
  ({name}`TauCeti.filteredSpaceSpectralSequenceSublevelCompIso`) is, at $`(p, q)`, the direct sum of
  the changes of coefficients along $`o(\nu^- j) \cong o(\nu'^- j)`
  ({forward (full := TauCeti.SmoothEmbedding.filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp)}`filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp`).
  In the homological indexing ({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), where the
  band is $`f^{-1}[a (p - 1), a p]` and the objects $`E^1_{p,q}` with $`p + q = d` are read through
  {name}`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars`, the isomorphism
  {name}`TauCeti.filteredSpaceHomologicalSpectralSequenceSublevelCompIso` is the same direct sum
  ({forward (full := TauCeti.SmoothEmbedding.filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality_of_comp)}`filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality_of_comp`).

The identifications $`\varphi j`, as continuous linear equivalences of the fibres, are
{forward (full := TauCeti.SmoothEmbedding.negativeNormalSpaceEquivOfDiffeomorph)}`negativeNormalSpaceEquivOfDiffeomorph`.

For a Morse–Bott function, given by a family $`i'` exhibiting $`f` as one
({name}`TauCeti.IsMorseBottFamily`), the decomposition hypothesis is discharged: for any smooth
normal forms $`\Theta j` of $`f` along the pieces on a critical level $`c` that is the only critical
value of a compact band $`f^{-1}[a q, a (q + 1)]`, every small $`\varepsilon` puts
$`[c - \varepsilon, c + \varepsilon]` inside the band and the negative disc bundles
$`D_{\varepsilon}(f)` inside the sources of the $`\Theta j`, the characteristic maps then decompose
the homology across the level, and the square of first pages holds
({forward}`TauCeti.IsMorseBottFamily.exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality`),
in the homological indexing as well, with the band $`f^{-1}[a (p - 1), a p]`
({forward (full := TauCeti.IsMorseBottFamily.exists_filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality)}`exists_filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality`,
in the namespace {name}`TauCeti.IsMorseBottFamily`).

Over $`\mathbb{Z}` the twisted groups can have torsion, such as
$`H_0(S^1; o(\nu^-)) \cong \mathbb{Z}/2` for a Möbius negative normal line, so these squares say
more than any comparison of ranks.

## Main results

In the namespace {name}`TauCeti.SmoothEmbedding`:

* {forward (full := TauCeti.SmoothEmbedding.isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp)}`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp`:
  the characteristic maps of pulled-back normal forms decompose the homology across the level of
  $`f \circ \sigma` when those of the normal forms decompose the homology across the level of $`f`.
* {forward (full := TauCeti.SmoothEmbedding.singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp)}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp`:
  the twisted description of the homology across a Morse–Bott level is natural under
  diffeomorphisms.
* {forward (full := TauCeti.SmoothEmbedding.filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp)}`filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp`:
  so is its reading on the first page of the critical-band spectral sequence.
* {forward (full := TauCeti.SmoothEmbedding.filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality_of_comp)}`filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality_of_comp`:
  the same on $`E^1` of the homological spectral sequence.

In the namespace {name}`TauCeti.IsMorseBottFamily`:

* {forward (full := TauCeti.IsMorseBottFamily.exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality)}`exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality`:
  for a Morse–Bott function and any smooth normal forms along the pieces on a critical level, the
  first-page square holds at every small size of the negative disc bundles.
* {forward (full := TauCeti.IsMorseBottFamily.exists_filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality)}`exists_filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality`:
  the same on $`E^1` of the homological spectral sequence.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorems 15.4 and 15.6.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module Set
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothEmbedding

variable {E M E' M' : Type u} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']
  {ι : Type*} {F G P P' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (G j)] {J : ∀ j, ModelWithCorners ℝ (F j) (G j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (G j) (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  [∀ j, NormedAddCommGroup (P' j)] [∀ j, NormedSpace ℝ (P' j)] [∀ j, FiniteDimensional ℝ (P' j)]
  {f : M' → ℝ} {n n' r m : ℕ∞ω} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M}
  {i' : ∀ j, SmoothEmbedding (J j) I' n' (S j) M'} [∀ j, IsManifold (J j) (r + 1) (S j)]
  [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] (hn : n ≠ 0) (hn' : n' ≠ 0)
  (hnr : r + 1 ≤ n) (hnr' : r + 1 ≤ n')
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
  (hdim' : ∀ j, finrank ℝ (P' j) = finrank ℝ E' - finrank ℝ (F j))
  (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : r + 1 ≤ m) (hm2 : 2 ≤ m) (hσi : ∀ j, σ ∘ i j = i' j)
  (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold (f ∘ σ))
  (h' : ∀ j, (i' j).IsNondegenerateCriticalSubmanifold f)
  {g : ∀ j, RiemannianMetric fun s ↦ (i j).isImmersion.NormalSpace s hn}
  {g' : ∀ j, RiemannianMetric fun s ↦ (i' j).isImmersion.NormalSpace s hn'}
  (hg : ∀ j s v w,
    (g' j).inner s ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn' (.of_eq (hσi j)) v)
      ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn' (.of_eq (hσi j)) w) = (g j).inner s v w)
  (Θ : ∀ j, haveI : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
    letI := (i' j).normalSpaceFiberBundle hn' (hdim' j)
    PartialDiffeomorph ((J j).prod 𝓘(ℝ, P' j)) I'
      (TotalSpace (P' j) (fun s ↦ (i' j).isImmersion.NormalSpace s hn')) M' r)
  {κ : ι → Type u} [∀ j, Fintype (κ j)]
  (hV : ∀ j, haveI : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
    letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g j)))
  (hV' : ∀ j, haveI : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
    letI := (i' j).normalSpaceFiberBundle hn' (hdim' j)
    letI := (i' j).normalSpaceVectorBundle hn' (hdim' j)
    HasLocalSubbundleFrames (P' j) (κ j) ((h' j).negativeNormalSpace hn' (g' j)))
  {c ε : ℝ} (hε : 0 < ε)
  (hΘc : ∀ j, ContinuousOn (Θ j) ((h' j).negativeDiscBundle hn' (P' j) (g' j) ε))
  (hΘf : ∀ j, ∀ x ∈ (h' j).negativeDiscBundle hn' (P' j) (g' j) ε,
    f (Θ j x) = c + 2⁻¹ * (h' j).normalHessian hn' x.proj x.snd x.snd)
  (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))

variable (g g') in
/-- The identification
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp)}`negativeNormalSpaceEquivOfComp`
of the negative normal spaces at {lean}`s` of the Morse–Bott submanifolds {lean}`i j` of
$`f \circ \sigma` and {lean}`i' j` of {lean}`f`, along the diffeomorphism {lean}`σ`, as a continuous
linear equivalence. -/
abbrev negativeNormalSpaceEquivOfDiffeomorph (j : ι) (s : S j) :
    (h j).negativeNormalSpace hn (g j) s ≃L[ℝ] (h' j).negativeNormalSpace hn' (g' j) s :=
  ((h j).negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
    (σ.contMDiff.of_le hm2).contMDiffAt
    (isRegularPoint_iff.2 (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
    ).toContinuousLinearEquiv

omit [∀ j, FiniteDimensional ℝ (F j)] [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] in
include hg in
/-- For fibre metrics corresponding under $`d\sigma`, the identifications
{name}`negativeNormalSpaceEquivOfDiffeomorph` form a continuous map between the total spaces of the
negative normal bundles of {lean}`i j` and {lean}`i' j`, each with the topology of a subspace of its
normal bundle ({name}`TauCeti.subbundleTopology`), whatever model fibre {lean}`F''` labels them
({name}`IsNondegenerateCriticalSubmanifold.continuous_negativeNormalSpaceEquivOfComp`). -/
theorem continuous_negativeNormalSpaceEquivOfDiffeomorph (Q Q' : Type*) (j : ι) (F'' : Type*) :
    letI := subbundleTopology Q (F' := F'') ((h j).negativeNormalSpace hn (g j))
    letI := subbundleTopology Q' (F' := F'') ((h' j).negativeNormalSpace hn' (g' j))
    Continuous fun v : TotalSpace F'' (fun s ↦ (h j).negativeNormalSpace hn (g j) s) ↦
      TotalSpace.mk' F'' (E := fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) v.proj
        (negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j v.proj v.snd) :=
  (h j).continuous_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j) Q Q'
    (σ.contMDiff.of_le (one_le_two.trans hm2)) (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) F''

omit [∀ j, FiniteDimensional ℝ (F j)] [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] in
include hg in
/-- For fibre metrics corresponding under $`d\sigma`, the identifications
{name}`negativeNormalSpaceEquivOfDiffeomorph` carry the gauge of the negative disc bundles of
$`f \circ \sigma` to that of {lean}`f`
({name}`IsNondegenerateCriticalSubmanifold.negativeNormalGauge_negativeNormalSpaceEquivOfComp`). -/
theorem negativeNormalGauge_negativeNormalSpaceEquivOfDiffeomorph (j : ι) (F'' : Type*)
    (δ : ℝ) (v : TotalSpace F'' fun s ↦ (h j).negativeNormalSpace hn (g j) s) :
    (h' j).negativeNormalGauge hn' (g' j) F'' δ (TotalSpace.mk' F'' v.proj
        (negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j v.proj v.snd)) =
      (h j).negativeNormalGauge hn (g j) F'' δ v :=
  (h j).negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j)
    (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) F'' δ v

omit [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] [∀ j, Fintype (κ j)] in
include hnr hnr' hdim hdim' hV hV' hε in
/-- *The identifications of the negative normal bundles along a diffeomorphism act by isomorphisms
on the homology of the negative disc-sphere pairs.* Let $`\sigma : M \to M'` be a diffeomorphism
with {lean}`σ ∘ i j = i' j`, where {lean}`i j` is a Morse–Bott submanifold of $`f \circ \sigma` and
{lean}`i' j` one of {lean}`f`, with fibre metrics {lean}`g j` and {lean}`g' j` corresponding under
$`d\sigma` and negative normal spaces with local frames indexed by {lean}`κ j`. The identification
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp)}`negativeNormalSpaceEquivOfComp`
of the negative normal bundles carries the gauge of the negative disc bundle of size {lean}`ε` of
$`f \circ \sigma` to that of {lean}`f`, and the map
$`(D_{\varepsilon}(f \circ \sigma), S_{\varepsilon}(f \circ \sigma)) \longrightarrow (D_{\varepsilon}(f), S_{\varepsilon}(f))`
of disc-sphere pairs it induces is an isomorphism on $`H_d(-; K)` in every degree {lean}`d`, over
every commutative ring {lean}`K`. -/
theorem
  isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise_negativeNormalSpaceEquivOfDiffeomorph
    [∀ j, Finite (κ j)] (j : ι) (d : ℕ) :
    letI := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
    letI := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
    IsIso (TopPair.singularHomologyMap
      (gaugeDiscSpherePairMapOfFiberwise (F := κ j → ℝ) (F' := κ j → ℝ)
        (E := fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s)
        (E' := fun s ↦ (h j).negativeNormalSpace hn (g j) s) (g := ContinuousMap.id (S j))
        (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j)
        (continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j) j _)
        (negativeNormalGauge_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg j _ ε))
      (ModuleCat.of K K) d) := by
  let := Fintype.ofFinite (κ j)
  have : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
  let := (i j).normalSpaceFiberBundle hn (hdim j)
  have := (i j).normalSpaceVectorBundle hn (hdim j)
  let := (i' j).normalSpaceFiberBundle hn' (hdim' j)
  have := (i' j).normalSpaceVectorBundle hn' (hdim' j)
  let := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
  let := (hV j).fiberBundle
  have := (hV j).vectorBundle
  let := (hV' j).fiberBundle
  have := (hV' j).vectorBundle
  exact isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise K
    (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn' (h' j).toIsCriticalSubmanifold
      (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt (hdim' j) hε) _
    (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn (h j).toIsCriticalSubmanifold
      (g j) (le_add_self.trans hnr) (h j).contMDiffAt (hdim j) hε) _ d

omit [∀ j, Fintype (κ j)] in
include hg hV hV' in
/-- *Pulled-back characteristic maps decompose the homology across the level.* Let
$`\sigma : M \to M'` be a diffeomorphism with $`\sigma \circ i j = i' j`, where the $`i j` are
Morse–Bott submanifolds of $`f \circ \sigma` and the $`i' j` Morse–Bott submanifolds of {lean}`f`,
with fibre metrics $`g j` and $`g' j` corresponding under $`d\sigma` and negative normal spaces with
local frames indexed by $`\kappa j`. Let $`\Theta j` be normal forms of {lean}`f`, continuous on the
negative disc bundles $`D_{\varepsilon}(f)` with
$`f(\Theta j v) = c + \frac{1}{2} \operatorname{Hess}_s(v, v)` there, and let {lean}`K` be a
commutative ring. If the characteristic maps of the $`\Theta j` induce an isomorphism
$`\bigoplus_j H_d(D_{\varepsilon} j(f), S_{\varepsilon} j(f); K) \cong H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K)`,
then so do the characteristic maps of the pulled-back normal forms
$`\sigma^{-1} \circ \Theta j \circ d\sigma` for $`f \circ \sigma`. -/
theorem isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp
    [Finite ι] [∀ j, Finite (κ j)] (d : ℕ)
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
        fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        (ModuleCat.of K K) d)) :
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
      ((h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
        ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr hnr'
          (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
          (hΘc j))
        ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
          hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
          (hg j) (hΘf j)))
      (ModuleCat.of K K) d) := by
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let _ (j : ι) := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
  -- In homology, the square `ψ' j ≫ σ_* = φ_* ≫ ψ j` of characteristic maps exhibits the map
  -- `σ_*`, which is an isomorphism, as carrying the sum of the `ψ' j` to the sum of the `ψ j`
  -- precomposed with the sum of the maps `φ_*` of disc-sphere pairs, which are isomorphisms.
  have hsq (j : ι) := congrArg (TopPair.singularHomologyMap · (ModuleCat.of K K) d)
    (IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap hn hn'
      hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h j) (h' j) (hg j) (Θ j) (κ j → ℝ) hε (hΘc j)
      (hΘf j))
  simp only [TopPair.singularHomologyMap_comp] at hsq
  have :=
   isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise_negativeNormalSpaceEquivOfDiffeomorph
      hn hn' hnr hnr' hdim hdim' σ hm2 hσi h h' hg hV hV' hε K
  -- `σ` induces an isomorphism of the sublevel pairs, with inverse induced by `σ⁻¹`.
  have : IsIso (TopPair.singularHomologyMap (sublevelPairMap (f := f ∘ σ) (f' := f)
      σ.toHomeomorph.toContinuousMap (fun _ ↦ le_rfl) (by linarith : c - ε ≤ c + ε))
      (ModuleCat.of K K) d) :=
    (TopPair.singularHomologyMapIso _ (sublevelPairIsoOfHomeomorph σ.toHomeomorph f _) d).isIso_hom
  exact (isIso_biproductDesc_iff_of_comp_eq _ _ hsq).2 hψ

include hg hV hV' in
/-- *The twisted description of the homology across a Morse–Bott level is natural under
diffeomorphisms.* In the setting of
{name}`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp`, the negative
normal spaces of the $`i j` and of the $`i' j` form vector bundles $`\nu^- j` and $`\nu'^- j` of
rank $`|\kappa j|`. Through the characteristic maps of the normal forms $`\Theta j` of {lean}`f`,
and of their pullbacks for $`f \circ \sigma`, the homologies across the level are
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K) \cong \bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu'^- j) \otimes K)`
and
$`H_d(\{f \circ \sigma \le c + \varepsilon\}, \{f \circ \sigma \le c - \varepsilon\}; K) \cong \bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu^- j) \otimes K)`
({name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the namespace
{name}`TauCeti.VectorBundleOrientationCover`, for the orientations $`o j` of the model fibres).
Under these identifications the map of sublevel pairs induced by {lean}`σ` is the direct sum of the
changes of coefficients along the isomorphisms $`o(\nu^- j) \cong o(\nu'^- j)` of orientation local
systems induced by the identifications
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp)}`negativeNormalSpaceEquivOfComp`
of the negative normal bundles. This holds over every commutative ring {lean}`K`, $`\mathbb{Z}`
included, with no orientation of the negative normal bundles. -/
@[reassoc]
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp
    [Finite ι] (d : ℕ)
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
        fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        (ModuleCat.of K K) d)) :
    haveI : ∀ j, IsManifold (J j) 1 (S j) := fun _ ↦ .of_le (n := r + 1) le_add_self
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn' (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn' (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
      fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).vectorBundle
    haveI := hψ
    haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp hn hn'
      hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K d hψ
    TopPair.singularHomologyMap (sublevelPairMap (f := f ∘ σ) (f' := f)
          σ.toHomeomorph.toContinuousMap (fun _ ↦ le_rfl) (by linarith : c - ε ≤ c + ε))
        (ModuleCat.of K K) d ≫
      (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn'
          (h' j).toIsCriticalSubmanifold (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt
          (hdim' j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        d).hom =
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          (h j).toIsCriticalSubmanifold (g j) (le_add_self.trans hnr) (h j).contMDiffAt
          (hdim j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
          ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr
            hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
            (hΘc j))
          ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
            hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
            (hg j) (hΘf j)))
        d).hom ≫
      biproduct.map fun j : {j // Fintype.card (κ j) ≤ d} ↦ twistedHomologyCoefficientMap
        (signLocalSystemIsoOfFiberwise K _ _
          (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j)
          (continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j) j
            _)).inv
        (d - Fintype.card (κ j)) := by
  have (j : ι) : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := (i' j).normalSpaceFiberBundle hn' (hdim' j)
  have _ (j : ι) := (i' j).normalSpaceVectorBundle hn' (hdim' j)
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let _ (j : ι) := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  let _ (j : ι) := (hV' j).fiberBundle
  have _ (j : ι) := (hV' j).vectorBundle
  have := hψ
  have := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp hn hn'
    hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K d hψ
  exact singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality
    (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
    (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn'
      (h' j).toIsCriticalSubmanifold (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt
      (hdim' j) hε)
    (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
    (fun j ↦ (h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
    (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
      (h j).toIsCriticalSubmanifold (g j) (le_add_self.trans hnr) (h j).contMDiffAt
      (hdim j) hε)
    (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
      ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr
        hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
        (hΘc j))
      ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
        hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
        (hg j) (hΘf j)))
    (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g')
    (fun j ↦ continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j)
      j _)
    (fun j ↦ negativeNormalGauge_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg j _
      ε)
    (sublevelPairMap (f := f ∘ σ) (f' := f) σ.toHomeomorph.toContinuousMap (fun _ ↦ le_rfl)
      (by linarith : c - ε ≤ c + ε))
    (fun j ↦ IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap
      hn hn' hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h j) (h' j) (hg j) (Θ j) (κ j → ℝ) hε
      (hΘc j) (hΘf j)) d

include hg hV hV' in
/-- *The twisted description of the first page of the critical-band spectral sequence is natural
under diffeomorphisms.* In the setting of
{name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp`,
let {lean}`σ` and {lean}`f` be smooth, and let $`a : \mathbb{Z} \to \mathbb{R}` be monotone, with
the band $`f^{-1}[a q, a (q + 1)]` compact and the critical values of {lean}`f` in
$`[a q, a (q + 1)]` lying in $`(c - \varepsilon, c + \varepsilon) \subseteq [a q, a (q + 1)]`; the
same then holds for $`f \circ \sigma`. Read the objects at $`(p, q)`, $`p + q = -d`, on the first
pages of the spectral sequences of the sublevel filtrations of $`f \circ \sigma` and of {lean}`f`
with coefficients in {lean}`K` through the critical parts
$`H_d(\{\cdot \le c + \varepsilon\}, \{\cdot \le c - \varepsilon\})` of the bands
({name}`TauCeti.filteredSpaceSpectralSequenceFirstPageXIsoOfCollars`) and then through the twisted
descriptions of the homology across the level. Under these identifications the isomorphism of
spectral sequences induced by {lean}`σ`
({name}`TauCeti.filteredSpaceSpectralSequenceSublevelCompIso`) is, at $`(p, q)`, the direct sum of
the changes of coefficients along the isomorphisms $`o(\nu^- j) \cong o(\nu'^- j)` induced by
$`d\sigma`.
-/
theorem filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp
    [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] [Finite ι] (hm' : ∞ ≤ m)
    (hfs : ContMDiff I' 𝓘(ℝ) ∞ f) {a : ℤ → ℝ} (ha : Monotone a) (pq : ℤ × ℤ) (d : ℕ)
    (hpq : pq.1 + pq.2 = -d) (hcompact : IsCompact (f ⁻¹' Icc (a pq.2) (a (pq.2 + 1))))
    (hs : a pq.2 ≤ c - ε) (ht : c + ε ≤ a (pq.2 + 1))
    (hcrit : ∀ x ∈ criticalPoints I' f, f x ∈ Icc (a pq.2) (a (pq.2 + 1)) →
      f x ∈ Ioo (c - ε) (c + ε))
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
        fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        (ModuleCat.of K K) d)) :
    haveI : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
    haveI : ∀ j, IsManifold (J j) 1 (S j) := fun _ ↦ .of_le (n := r + 1) le_add_self
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn' (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn' (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
      fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).vectorBundle
    haveI := hψ
    haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp hn hn'
      hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K d hψ
    ((filteredSpaceSpectralSequenceSublevelCompIso (ModuleCat.of K K) (f' := f) σ.toHomeomorph
          ha).hom.hom 2 le_rfl).f pq ≫
        (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K) hfs ha pq d hpq
          hcompact hs (by linarith) ht hcrit).hom ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn'
          (h' j).toIsCriticalSubmanifold (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt
          (hdim' j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        d).hom =
      (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K)
          (hfs.comp (σ.contMDiff.of_le hm')) ha pq d hpq
          (σ.toHomeomorph.isCompact_preimage.2 hcompact) hs (by linarith) ht
          fun x hx hfx ↦ hcrit (σ x)
            (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (one_le_two.trans hm2)).1 hx)
            hfx).hom ≫
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          (h j).toIsCriticalSubmanifold (g j) (le_add_self.trans hnr) (h j).contMDiffAt
          (hdim j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
          ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr
            hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
            (hΘc j))
          ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
            hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
            (hg j) (hΘf j)))
        d).hom ≫
      biproduct.map fun j : {j // Fintype.card (κ j) ≤ d} ↦ twistedHomologyCoefficientMap
        (signLocalSystemIsoOfFiberwise K _ _
          (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j)
          (continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j) j
            _)).inv
        (d - Fintype.card (κ j)) := by
  have : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
  -- The collar identifications turn the map of first pages into the map `σ_*` of the critical
  -- parts of the bands. The filtrations of `f ∘ σ.toHomeomorph` and of `f ∘ σ` agree by
  -- definition but not syntactically, so this naturality is applied through `Eq.trans` rather than
  -- rewritten with.
  have hcol := filteredSpaceSpectralSequenceFirstPageXIsoOfCollars_hom_naturality
    (ModuleCat.of K K) (hfs.comp (σ.contMDiff.of_le hm')) hfs σ.toHomeomorph.toContinuousMap
    (fun _ ↦ le_rfl) ha pq d hpq (σ.toHomeomorph.isCompact_preimage.2 hcompact) hcompact hs
    (by linarith) ht (fun x hx hfx ↦ hcrit (σ x)
      (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (one_le_two.trans hm2)).1 hx) hfx)
    hcrit
  rw [filteredSpaceSpectralSequenceSublevelCompIso_hom, ← Category.assoc]
  refine (hcol =≫ _).trans ?_
  rw [Category.assoc,
    singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp
      hn hn' hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K o d hψ]

include hg hV hV' in
/-- *The twisted description of the homological first page of the critical-band spectral sequence is
natural under diffeomorphisms.* In the setting of
{name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp`,
let {lean}`σ` and {lean}`f` be smooth, and let $`a : \mathbb{Z} \to \mathbb{R}` be monotone, with
the band $`f^{-1}[a (p - 1), a p]` compact and the critical values of {lean}`f` in
{lean}`[a (p - 1), a p]` lying in $`(c - \varepsilon, c + \varepsilon) \subseteq [a (p - 1), a p]`;
the same then holds for $`f \circ \sigma`. Read the objects $`E^1_{p,q}`, $`p + q = d`, of the
homological spectral sequences of the sublevel filtrations of $`f \circ \sigma` and of {lean}`f`
with coefficients in {lean}`K` ({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`) through
the critical parts $`H_d(\{\cdot \le c + \varepsilon\}, \{\cdot \le c - \varepsilon\})` of the bands
({name}`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars`) and then through
the twisted descriptions of the homology across the level. Under these identifications the
isomorphism of homological spectral sequences induced by {lean}`σ`
({name}`TauCeti.filteredSpaceHomologicalSpectralSequenceSublevelCompIso`) is, at $`(p, q)`, the
direct sum of the changes of coefficients along the isomorphisms $`o(\nu^- j) \cong o(\nu'^- j)`
induced by $`d\sigma`. This is
{name}`filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp` in the homological
indexing. -/
theorem filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality_of_comp
    [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] [Finite ι] (hm' : ∞ ≤ m)
    (hfs : ContMDiff I' 𝓘(ℝ) ∞ f) {a : ℤ → ℝ} (ha : Monotone a) (p q : ℤ) (d : ℕ)
    (hpq : p + q = d) (hcompact : IsCompact (f ⁻¹' Icc (a (p - 1)) (a p)))
    (hs : a (p - 1) ≤ c - ε) (ht : c + ε ≤ a p)
    (hcrit : ∀ x ∈ criticalPoints I' f, f x ∈ Icc (a (p - 1)) (a p) →
      f x ∈ Ioo (c - ε) (c + ε))
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
        fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        (ModuleCat.of K K) d)) :
    haveI : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
    haveI : ∀ j, IsManifold (J j) 1 (S j) := fun _ ↦ .of_le (n := r + 1) le_add_self
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn' (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn' (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
      fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).vectorBundle
    haveI := hψ
    haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp hn hn'
      hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K d hψ
    ((filteredSpaceHomologicalSpectralSequenceSublevelCompIso (ModuleCat.of K K) (f' := f)
          σ.toHomeomorph ha).hom.hom 1 le_rfl).f (p, q) ≫
        (filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K) hfs ha p
          q d hpq hcompact hs (by linarith) ht hcrit).hom ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn'
          (h' j).toIsCriticalSubmanifold (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt
          (hdim' j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        d).hom =
      (filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K)
          (hfs.comp (σ.contMDiff.of_le hm')) ha p q d hpq
          (σ.toHomeomorph.isCompact_preimage.2 hcompact) hs (by linarith) ht
          fun x hx hfx ↦ hcrit (σ x)
            (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (one_le_two.trans hm2)).1 hx)
            hfx).hom ≫
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          (h j).toIsCriticalSubmanifold (g j) (le_add_self.trans hnr) (h j).contMDiffAt
          (hdim j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
          ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr
            hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
            (hΘc j))
          ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
            hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
            (hg j) (hΘf j)))
        d).hom ≫
      biproduct.map fun j : {j // Fintype.card (κ j) ≤ d} ↦ twistedHomologyCoefficientMap
        (signLocalSystemIsoOfFiberwise K _ _
          (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j)
          (continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j) j
            _)).inv
        (d - Fintype.card (κ j)) := by
  have : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
  -- As in `filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp`, the collar
  -- identifications turn the map of first pages into the map `σ_*` of the critical parts of the
  -- bands, applied through `Eq.trans`.
  have hcol := filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars_hom_naturality
    (ModuleCat.of K K) (hfs.comp (σ.contMDiff.of_le hm')) hfs σ.toHomeomorph.toContinuousMap
    (fun _ ↦ le_rfl) ha p q d hpq (σ.toHomeomorph.isCompact_preimage.2 hcompact) hcompact hs
    (by linarith) ht (fun x hx hfx ↦ hcrit (σ x)
      (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (one_le_two.trans hm2)).1 hx) hfx)
    hcrit
  rw [filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom, ← Category.assoc]
  refine (hcol =≫ _).trans ?_
  rw [Category.assoc,
    singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp
      hn hn' hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K o d hψ]

end TauCeti.SmoothEmbedding

/-! ### Morse–Bott families

For a Morse–Bott function, the pieces on a critical level, their normal forms and the sizes for
which the characteristic maps decompose the homology across the level are all supplied by the
family, so the naturality square of the first page holds for every small size without a
decomposition hypothesis. -/

namespace TauCeti.IsMorseBottFamily

open SmoothEmbedding

variable {E M E' M' : Type u} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {ι : Type*} {F G P P' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (G j)] {J : ∀ j, ModelWithCorners ℝ (F j) (G j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (G j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  [∀ j, NormedAddCommGroup (P' j)] [∀ j, NormedSpace ℝ (P' j)] [∀ j, FiniteDimensional ℝ (P' j)]
  {f : M' → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  {i' : ∀ j, SmoothEmbedding (J j) I' ∞ (S j) M'} {m : ℕ∞ω}

section Naturality

variable [T2Space M']
    (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i' f) (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m)
    (hi : ∀ j, ⇑(i' j) = σ ∘ i j) (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
    (g : ∀ j, RiemannianMetric fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, HasLocalSubbundleFrames (P j) (κ j)
        (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j)))
    (hdim' : ∀ j, finrank ℝ (P' j) = finrank ℝ E' - finrank ℝ (F j))
    (g' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn)
    (hV' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j, HasLocalSubbundleFrames (P' j) (κ j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric))
    (hg : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j s v w, (g' j).inner s
          ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn (.of_eq (hi j).symm) v)
          ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn (.of_eq (hi j).symm) w) =
        (g j).inner s v w)
omit [∀ j, Fintype (κ j)] in
include hV' in
/-- For a Morse–Bott function, let {lean}`c` be the only critical value of a compact band
$`f^{-1}[b_0, b_1]`, with $`b_0 < c < b_1`, and let $`\Theta j` be smooth normal forms of {lean}`f`
along the pieces on the level {lean}`c`. Then for every small $`\varepsilon > 0` the interval
$`[c - \varepsilon, c + \varepsilon]` lies in $`[b_0, b_1]`, the negative disc bundles of size
$`\varepsilon` lie in the sources of the $`\Theta j`, and their characteristic maps decompose the
homology across the level with coefficients in every commutative ring, in every degree. This is the
choice of sizes shared by the first-page naturality squares in both indexings. -/
private theorem exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_Ioo
    [∀ j, Finite (κ j)] {b₀ b₁ c : ℝ} (hc : c ∈ Ioo b₀ b₁) (hcompact : IsCompact (f ⁻¹' Icc b₀ b₁))
    (hcrit : ∀ x ∈ criticalPoints I' f, f x ∈ Icc b₀ b₁ → f x = c)
    (Θ : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      ∀ j : {j // ∀ s, f (i' j s) = c}, PartialDiffeomorph ((J j.val).prod 𝓘(ℝ, P' j.val)) I'
        (TotalSpace (P' j.val) fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) M' ∞)
    (hΘz : ∀ j s, zeroSection (P' j.val) (fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) s ∈
      (Θ j).source)
    (hΘi : ∀ j s,
      Θ j (zeroSection (P' j.val) (fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) s) = i' j.val s)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source, f (Θ j x) =
      c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j.val).normalHessian hn x.proj x.snd x.snd) :
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P' j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
    haveI : Finite {j // ∀ s, f (i' j s) = c} :=
      h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∃ (_ : b₀ ≤ c - ε) (_ : c + ε ≤ b₁)
        (hD : ∀ j : {j // ∀ s, f (i' j s) = c},
          (h.isNondegenerateCriticalSubmanifold j.val).negativeDiscBundle hn (P' j.val)
            (g' j.val).toRiemannianMetric ε ⊆ (Θ j).source),
      ∀ (K : Type u) [CommRing K] (d : ℕ),
        IsIso (biproduct.desc fun j : {j // ∀ s, f (i' j s) = c} ↦
          TopPair.singularHomologyMap
            ((h.isNondegenerateCriticalSubmanifold j.val).negativeDiscCharacteristicMap hn
              (g' j.val).toRiemannianMetric (κ j.val → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx))
            (ModuleCat.of K K) d) := by
  have (j : ι) : Fintype (κ j) := .ofFinite _
  let _ (j : ι) := (i' j).normalSpaceFiberBundle hn (hdim' j)
  have _ (j : ι) := (i' j).normalSpaceVectorBundle hn (hdim' j)
  -- The pieces on the level `c` lie in the compact band, so they are finitely many and compact.
  have hcI : c ∈ Icc b₀ b₁ := Ioo_subset_Icc_self hc
  have : Finite {j // ∀ s, f (i' j s) = c} :=
    h.finite_subtype_of_forall_apply_eq hcompact hcI fun _ ↦ id
  have (j : {j // ∀ s, f (i' j s) = c}) : CompactSpace (S j.val) :=
    h.compactSpace_of_forall_apply_eq hcompact hcI j.property
  -- For small sizes the characteristic maps of the normal forms decompose the band of `f`.
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap
      (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i' j.val) hn
      (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val) h.contMDiff
      (fun j k hjk ↦ h.pairwise_disjoint_range fun he ↦ hjk (Subtype.ext he))
      (fun j ↦ hdim' j.val) (fun j ↦ g' j.val)
      (fun j ↦ (h.isNondegenerateCriticalSubmanifold j.val)
        |>.manifoldMorseIndex_eq_card_of_hasLocalSubbundleFrames hn (g' j.val).toRiemannianMetric
          (hV' j.val))
      (fun j ↦ κ j.val → ℝ) Θ hΘz hΘi hΘf
  -- Take `ε₀` small enough that `[c - ε, c + ε]` lies in the band as well.
  refine ⟨min ε₀ (min (c - b₀) (b₁ - c)),
    lt_min hε₀ (lt_min (by linarith [hc.1]) (by linarith [hc.2])), fun ε hε hεε₀ ↦ ?_⟩
  have hs : b₀ ≤ c - ε := by
    linarith [hεε₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have ht : c + ε ≤ b₁ := by
    linarith [hεε₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  obtain ⟨hD, hψ⟩ := hmain ε hε (hεε₀.trans_le (min_le_left _ _))
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage h.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc hs ht)))
    fun x ⟨hx, hfx⟩ ↦ h.mem_iUnion_range_of_apply_eq hn hx
      (hcrit x hx ⟨hs.trans hfx.1, hfx.2.trans ht⟩)
  exact ⟨hs, ht, hD, fun K _ d ↦ hψ (ModuleCat.of K K) d⟩

include hn h σ hm hi hdim g hV hdim' g' hV' hg

/-- *The first page of the critical-band spectral sequence of a Morse–Bott function is natural under
diffeomorphisms.* Let $`\sigma : M \to M'` be a smooth diffeomorphism and let the family {lean}`i'`
exhibit $`f : M' \to \mathbb{R}` as a Morse–Bott function, so that the family {lean}`i` with
$`i' j = \sigma \circ i j` exhibits $`f \circ \sigma` as one
({name}`TauCeti.IsMorseBottFamily.comp_diffeomorph`). Let $`g' j` be smooth fibre metrics on the
normal bundles of the pieces of {lean}`i'`, and $`g j` fibre metrics on those of {lean}`i`
corresponding to them under the normal maps induced by $`d\sigma`, such as their pullbacks
({name (scope := "TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric")}`TauCeti.SmoothEmbedding.comapNormalContMDiffRiemannianMetric`).
Let the negative normal spaces have local frames indexed by finite types $`\kappa j`, so that they
form the negative normal bundles $`\nu^- j` of $`f \circ \sigma` and $`\nu'^- j` of {lean}`f`; when
the $`g j` are smooth, the frames for $`f \circ \sigma` follow from those for {lean}`f`
({name}`TauCeti.IsMorseBottFamily.hasLocalSubbundleFrames_negativeNormalSpace_comp_diffeomorph`).
Let $`a : \mathbb{Z} \to \mathbb{R}` be monotone and $`a q < c < a (q + 1)` such that the band
$`f^{-1}[a q, a (q + 1)]` is compact with {lean}`c` its only critical value, and let $`\Theta j` be
smooth Morse–Bott normal forms of {lean}`f` along the pieces on the level {lean}`c`, defined on the
zero sections with $`f(\Theta j v) = c + \frac{1}{2} \operatorname{Hess}_s(v, v)` on their sources,
as
{name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_morseBott_partialDiffeomorph_normalBundle_of_forall_apply_eq)}`exists_morseBott_partialDiffeomorph_normalBundle_of_forall_apply_eq`
provides (in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`).

Then there is $`\varepsilon_0 > 0`, independent of the coefficients and the degree, such that for
every $`0 < \varepsilon < \varepsilon_0`, every commutative ring $`K`, $`\mathbb{Z}` included, and
every $`d`, the following hold. The interval $`[c - \varepsilon, c + \varepsilon]` lies in
$`[a q, a (q + 1)]`, the negative disc bundles $`D_{\varepsilon} j` of {lean}`f` lie in the sources
of the $`\Theta j`, and the characteristic maps of the $`\Theta j` decompose
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K)`. Read the objects at $`(p, q)`,
$`p + q = -d`, on the first pages of {lean}`f` and of $`f \circ \sigma` through the collar
identifications ({name}`TauCeti.filteredSpaceSpectralSequenceFirstPageXIsoOfCollars`) and then
through Bott's descriptions
$`\bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu'^- j) \otimes K)` and
$`\bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu^- j) \otimes K)`
({name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the namespace
{name}`TauCeti.VectorBundleOrientationCover`), given by the characteristic maps of the $`\Theta j`
and of their pullbacks $`\sigma^{-1} \circ \Theta j \circ d\sigma`. Under these identifications the
isomorphism of spectral sequences induced by {lean}`σ`
({name}`TauCeti.filteredSpaceSpectralSequenceSublevelCompIso`) is the direct sum of the changes of
coefficients along the isomorphisms $`o(\nu^- j) \cong o(\nu'^- j)` of orientation local systems
induced by $`d\sigma`. No orientation of the negative normal bundles is assumed.
-/
theorem exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality
    {a : ℤ → ℝ} (ha : Monotone a) (pq : ℤ × ℤ) {c : ℝ} (hc : c ∈ Ioo (a pq.2) (a (pq.2 + 1)))
    (hcompact : IsCompact (f ⁻¹' Icc (a pq.2) (a (pq.2 + 1))))
    (hcrit : ∀ x ∈ criticalPoints I' f, f x ∈ Icc (a pq.2) (a (pq.2 + 1)) → f x = c)
    (Θ : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      ∀ j : {j // ∀ s, f (i' j s) = c}, PartialDiffeomorph ((J j.val).prod 𝓘(ℝ, P' j.val)) I'
        (TotalSpace (P' j.val) fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) M' ∞)
    (hΘz : ∀ j s, zeroSection (P' j.val) (fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) s ∈
      (Θ j).source)
    (hΘi : ∀ j s,
      Θ j (zeroSection (P' j.val) (fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) s) = i' j.val s)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source, f (Θ j x) =
      c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j.val).normalHessian hn x.proj x.snd x.snd) :
    haveI : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    haveI : IsManifold I' (∞ + 1) M' := .of_le (n := ∞) (by simp)
    haveI : ∀ j, IsManifold (J j) (∞ + 1) (S j) := fun j ↦ .of_le (n := ∞) (by simp)
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j) s) :=
      fun j ↦ subbundleTopology (P j)
        (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j))
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P' j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s :=
      fun j ↦ (hV' j).vectorBundle
    -- The pieces on the level `c` lie in the compact band, so they are finitely many.
    haveI : Finite {j // ∀ s, f (i' j s) = c} :=
      h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∃ (hs : a pq.2 ≤ c - ε) (ht : c + ε ≤ a (pq.2 + 1))
        (hD : ∀ j : {j // ∀ s, f (i' j s) = c},
          (h.isNondegenerateCriticalSubmanifold j.val).negativeDiscBundle hn (P' j.val)
            (g' j.val).toRiemannianMetric ε ⊆ (Θ j).source),
      ∀ (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))
        (d : ℕ) (hpq : pq.1 + pq.2 = -d),
      ∃ (hψ : IsIso (biproduct.desc fun j : {j // ∀ s, f (i' j s) = c} ↦
          TopPair.singularHomologyMap
            ((h.isNondegenerateCriticalSubmanifold j.val).negativeDiscCharacteristicMap hn
              (g' j.val).toRiemannianMetric (κ j.val → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx))
            (ModuleCat.of K K) d)),
        haveI := hψ
        haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp
          (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (r := ∞) (g := fun j ↦ g j.val)
          (g' := fun j ↦ (g' j.val).toRiemannianMetric) hn hn (by simp) (by simp)
          (fun j ↦ hdim j.val) (fun j ↦ hdim' j.val) σ (by simpa using hm)
          (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
          (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
          (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val) (fun j ↦ hg j.val) Θ
          (fun j ↦ hV j.val) (fun j ↦ hV' j.val) hε
          (fun j ↦ (Θ j).contMDiffOn.continuousOn.mono (hD j))
          (fun j x hx ↦ hΘf j x (hD j hx)) K d hψ
        ((filteredSpaceSpectralSequenceSublevelCompIso (ModuleCat.of K K) (f' := f) σ.toHomeomorph
              ha).hom.hom 2 le_rfl).f pq ≫
            (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K) h.contMDiff ha
              pq d hpq hcompact hs (by linarith) ht fun x hx hfx ↦ by
                rw [hcrit x hx hfx]; exact ⟨by linarith, by linarith⟩).hom ≫
            (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K
              (fun j ↦ o j.val)
              (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                (h.isNondegenerateCriticalSubmanifold j.val).toIsCriticalSubmanifold
                (g' j.val).toRiemannianMetric (by simp)
                (fun s ↦ (h.contMDiff (i' j.val s)).of_le (by simp)) (hdim' j.val) hε)
              (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ (h.isNondegenerateCriticalSubmanifold j.val).negativeDiscCharacteristicMap hn
                (g' j.val).toRiemannianMetric (κ j.val → ℝ) hε
                ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx))
              d).hom =
          (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K)
              (h.contMDiff.comp (σ.contMDiff.of_le hm)) ha pq d hpq
              (σ.toHomeomorph.isCompact_preimage.2 hcompact) hs (by linarith) ht
              fun x hx hfx ↦ by
                rw [Function.comp_apply, hcrit (σ x)
                  (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff
                    (le_trans (by simp) hm)).1 hx) hfx]
                exact ⟨by linarith, by linarith⟩).hom ≫
            (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K
              (fun j ↦ o j.val)
              (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).toIsCriticalSubmanifold (g j.val) (by simp)
                (fun s ↦ ((h.comp_diffeomorph σ hm hn hi).contMDiff (i j.val s)).of_le (by simp))
                (hdim j.val) hε)
              (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).negativeDiscCharacteristicMap hn (g j.val) (κ j.val → ℝ) hε
                (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn
                  (r := ∞) (g := g j.val) (g' := (g' j.val).toRiemannianMetric)
                  (by simp) (by simp) (hdim j.val) (hdim' j.val) σ (by simpa using hm)
                  (le_trans (by simp) hm) (hi j.val).symm
                  (h.isNondegenerateCriticalSubmanifold j.val).toIsCriticalSubmanifold (Θ j)
                  (hg j.val) ((Θ j).contMDiffOn.continuousOn.mono (hD j)))
                (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle
                  hn hn (r := ∞) (g := g j.val) (g' := (g' j.val).toRiemannianMetric)
                  (by simp) (by simp) (hdim j.val) (hdim' j.val) σ (by simpa using hm)
                  (le_trans (by simp) hm) (hi j.val).symm
                  (h.isNondegenerateCriticalSubmanifold j.val).toIsCriticalSubmanifold (Θ j)
                  (hg j.val) fun x hx ↦ hΘf j x (hD j hx)))
              d).hom ≫
            biproduct.map fun j : {j : {j // ∀ s, f (i' j s) = c} // Fintype.card (κ j.val) ≤ d} ↦
              twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise K _ _
                (φ := negativeNormalSpaceEquivOfDiffeomorph
                  (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (i' := fun j ↦ i' j.val)
                  hn hn σ (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
                  (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
                  (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val)
                  (fun j ↦ g j.val) (fun j ↦ (g' j.val).toRiemannianMetric) j.val)
                (continuous_negativeNormalSpaceEquivOfDiffeomorph
                  (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (i' := fun j ↦ i' j.val)
                  (g := fun j ↦ g j.val) (g' := fun j ↦ (g' j.val).toRiemannianMetric) hn hn σ
                  (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
                  (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
                  (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val) (fun j ↦ hg j.val)
                  (P j.val.val) (P' j.val.val) j.val _)).inv
                (d - Fintype.card (κ j.val.val)) := by
  have : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  have : IsManifold I' (∞ + 1) M' := .of_le (n := ∞) (by simp)
  have (j : ι) : IsManifold (J j) (∞ + 1) (S j) := .of_le (n := ∞) (by simp)
  let _ (j : ι) := (i' j).normalSpaceFiberBundle hn (hdim' j)
  have _ (j : ι) := (i' j).normalSpaceVectorBundle hn (hdim' j)
  have : Finite {j // ∀ s, f (i' j s) = c} :=
    h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_Ioo hn h hdim'
      g' hV' hc hcompact hcrit Θ hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ ↦ ?_⟩
  obtain ⟨hs, ht, hD, hψ⟩ := hmain ε hε hεε₀
  refine ⟨hs, ht, hD, fun K _ o d hpq ↦ ⟨hψ K d, ?_⟩⟩
  -- The square is the first-page naturality of the pieces on the level, at this size.
  exact filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp
    (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (r := ∞) (g := fun j ↦ g j.val)
    (g' := fun j ↦ (g' j.val).toRiemannianMetric)
    hn hn (by simp) (by simp) (fun j ↦ hdim j.val) (fun j ↦ hdim' j.val) σ (by simpa using hm)
    (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
    (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
    (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val) (fun j ↦ hg j.val) Θ
    (fun j ↦ hV j.val) (fun j ↦ hV' j.val) hε
    (fun j ↦ (Θ j).contMDiffOn.continuousOn.mono (hD j)) (fun j x hx ↦ hΘf j x (hD j hx)) K
    (fun j ↦ o j.val) hm h.contMDiff ha pq d hpq hcompact hs ht
    (fun x hx hfx ↦ by rw [hcrit x hx hfx]; exact ⟨by linarith, by linarith⟩)
    (hψ K d)

/-- *The homological first page of the critical-band spectral sequence of a Morse–Bott function is
natural under diffeomorphisms.* In the setting of
{name}`exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality`, let
$`a : \mathbb{Z} \to \mathbb{R}` be monotone and $`a (p - 1) < c < a p` such that the band
$`f^{-1}[a (p - 1), a p]` is compact with {lean}`c` its only critical value, and let $`\Theta j` be
smooth Morse–Bott normal forms of {lean}`f` along the pieces on the level {lean}`c`.

Then there is $`\varepsilon_0 > 0`, independent of the coefficients, such that for every
$`0 < \varepsilon < \varepsilon_0`, every commutative ring $`K`, $`\mathbb{Z}` included, and
$`d = p + q`, the following hold. The interval $`[c - \varepsilon, c + \varepsilon]` lies in
{lean}`[a (p - 1), a p]`, the negative disc bundles $`D_{\varepsilon} j` of {lean}`f` lie in the
sources of the $`\Theta j`, and the characteristic maps of the $`\Theta j` decompose
$`H_d(\{f \le c + \varepsilon\}, \{f \le c - \varepsilon\}; K)`. Read the objects $`E^1_{p,q}` of
the homological spectral sequences of {lean}`f` and of $`f \circ \sigma`
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`) through the collar identifications
({name}`TauCeti.filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars`) and then through
Bott's descriptions $`\bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu'^- j) \otimes K)`
and $`\bigoplus_{|\kappa j| \le d} H_{d - |\kappa j|}(S j; o(\nu^- j) \otimes K)`
({name}`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the namespace
{name}`TauCeti.VectorBundleOrientationCover`), given by the characteristic maps of the $`\Theta j`
and of their pullbacks $`\sigma^{-1} \circ \Theta j \circ d\sigma`. Under these identifications the
isomorphism of homological spectral sequences induced by {lean}`σ`
({name}`TauCeti.filteredSpaceHomologicalSpectralSequenceSublevelCompIso`) is the direct sum of the
changes of coefficients along the isomorphisms $`o(\nu^- j) \cong o(\nu'^- j)` of orientation local
systems induced by $`d\sigma`. No orientation of the negative normal bundles is assumed. -/
theorem exists_filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality
    {a : ℤ → ℝ} (ha : Monotone a) (p q : ℤ) {c : ℝ} (hc : c ∈ Ioo (a (p - 1)) (a p))
    (hcompact : IsCompact (f ⁻¹' Icc (a (p - 1)) (a p)))
    (hcrit : ∀ x ∈ criticalPoints I' f, f x ∈ Icc (a (p - 1)) (a p) → f x = c)
    (Θ : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      ∀ j : {j // ∀ s, f (i' j s) = c}, PartialDiffeomorph ((J j.val).prod 𝓘(ℝ, P' j.val)) I'
        (TotalSpace (P' j.val) fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) M' ∞)
    (hΘz : ∀ j s, zeroSection (P' j.val) (fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) s ∈
      (Θ j).source)
    (hΘi : ∀ j s,
      Θ j (zeroSection (P' j.val) (fun s ↦ (i' j.val).isImmersion.NormalSpace s hn) s) = i' j.val s)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source, f (Θ j x) =
      c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j.val).normalHessian hn x.proj x.snd x.snd) :
    haveI : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    haveI : IsManifold I' (∞ + 1) M' := .of_le (n := ∞) (by simp)
    haveI : ∀ j, IsManifold (J j) (∞ + 1) (S j) := fun j ↦ .of_le (n := ∞) (by simp)
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j) s) :=
      fun j ↦ subbundleTopology (P j)
        (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j))
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P' j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s :=
      fun j ↦ (hV' j).vectorBundle
    -- The pieces on the level `c` lie in the compact band, so they are finitely many.
    haveI : Finite {j // ∀ s, f (i' j s) = c} :=
      h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ →
      ∃ (hs : a (p - 1) ≤ c - ε) (ht : c + ε ≤ a p)
        (hD : ∀ j : {j // ∀ s, f (i' j s) = c},
          (h.isNondegenerateCriticalSubmanifold j.val).negativeDiscBundle hn (P' j.val)
            (g' j.val).toRiemannianMetric ε ⊆ (Θ j).source),
      ∀ (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))
        (d : ℕ) (hpq : p + q = d),
      ∃ (hψ : IsIso (biproduct.desc fun j : {j // ∀ s, f (i' j s) = c} ↦
          TopPair.singularHomologyMap
            ((h.isNondegenerateCriticalSubmanifold j.val).negativeDiscCharacteristicMap hn
              (g' j.val).toRiemannianMetric (κ j.val → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx))
            (ModuleCat.of K K) d)),
        haveI := hψ
        haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp
          (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (r := ∞) (g := fun j ↦ g j.val)
          (g' := fun j ↦ (g' j.val).toRiemannianMetric) hn hn (by simp) (by simp)
          (fun j ↦ hdim j.val) (fun j ↦ hdim' j.val) σ (by simpa using hm)
          (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
          (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
          (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val) (fun j ↦ hg j.val) Θ
          (fun j ↦ hV j.val) (fun j ↦ hV' j.val) hε
          (fun j ↦ (Θ j).contMDiffOn.continuousOn.mono (hD j))
          (fun j x hx ↦ hΘf j x (hD j hx)) K d hψ
        ((filteredSpaceHomologicalSpectralSequenceSublevelCompIso (ModuleCat.of K K) (f' := f)
              σ.toHomeomorph ha).hom.hom 1 le_rfl).f (p, q) ≫
            (filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K)
              h.contMDiff ha p q d hpq hcompact hs (by linarith) ht fun x hx hfx ↦ by
                rw [hcrit x hx hfx]; exact ⟨by linarith, by linarith⟩).hom ≫
            (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K
              (fun j ↦ o j.val)
              (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                (h.isNondegenerateCriticalSubmanifold j.val).toIsCriticalSubmanifold
                (g' j.val).toRiemannianMetric (by simp)
                (fun s ↦ (h.contMDiff (i' j.val s)).of_le (by simp)) (hdim' j.val) hε)
              (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ (h.isNondegenerateCriticalSubmanifold j.val).negativeDiscCharacteristicMap hn
                (g' j.val).toRiemannianMetric (κ j.val → ℝ) hε
                ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx))
              d).hom =
          (filteredSpaceHomologicalSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K)
              (h.contMDiff.comp (σ.contMDiff.of_le hm)) ha p q d hpq
              (σ.toHomeomorph.isCompact_preimage.2 hcompact) hs (by linarith) ht
              fun x hx hfx ↦ by
                rw [Function.comp_apply, hcrit (σ x)
                  (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff
                    (le_trans (by simp) hm)).1 hx) hfx]
                exact ⟨by linarith, by linarith⟩).hom ≫
            (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K
              (fun j ↦ o j.val)
              (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).toIsCriticalSubmanifold (g j.val) (by simp)
                (fun s ↦ ((h.comp_diffeomorph σ hm hn hi).contMDiff (i j.val s)).of_le (by simp))
                (hdim j.val) hε)
              (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).negativeDiscCharacteristicMap hn (g j.val) (κ j.val → ℝ) hε
                (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn
                  (r := ∞) (g := g j.val) (g' := (g' j.val).toRiemannianMetric)
                  (by simp) (by simp) (hdim j.val) (hdim' j.val) σ (by simpa using hm)
                  (le_trans (by simp) hm) (hi j.val).symm
                  (h.isNondegenerateCriticalSubmanifold j.val).toIsCriticalSubmanifold (Θ j)
                  (hg j.val) ((Θ j).contMDiffOn.continuousOn.mono (hD j)))
                (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
                  j.val).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle
                  hn hn (r := ∞) (g := g j.val) (g' := (g' j.val).toRiemannianMetric)
                  (by simp) (by simp) (hdim j.val) (hdim' j.val) σ (by simpa using hm)
                  (le_trans (by simp) hm) (hi j.val).symm
                  (h.isNondegenerateCriticalSubmanifold j.val).toIsCriticalSubmanifold (Θ j)
                  (hg j.val) fun x hx ↦ hΘf j x (hD j hx)))
              d).hom ≫
            biproduct.map fun j : {j : {j // ∀ s, f (i' j s) = c} // Fintype.card (κ j.val) ≤ d} ↦
              twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise K _ _
                (φ := negativeNormalSpaceEquivOfDiffeomorph
                  (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (i' := fun j ↦ i' j.val)
                  hn hn σ (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
                  (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
                  (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val)
                  (fun j ↦ g j.val) (fun j ↦ (g' j.val).toRiemannianMetric) j.val)
                (continuous_negativeNormalSpaceEquivOfDiffeomorph
                  (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (i' := fun j ↦ i' j.val)
                  (g := fun j ↦ g j.val) (g' := fun j ↦ (g' j.val).toRiemannianMetric) hn hn σ
                  (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
                  (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
                  (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val) (fun j ↦ hg j.val)
                  (P j.val.val) (P' j.val.val) j.val _)).inv
                (d - Fintype.card (κ j.val.val)) := by
  have : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  have : IsManifold I' (∞ + 1) M' := .of_le (n := ∞) (by simp)
  have (j : ι) : IsManifold (J j) (∞ + 1) (S j) := .of_le (n := ∞) (by simp)
  let _ (j : ι) := (i' j).normalSpaceFiberBundle hn (hdim' j)
  have _ (j : ι) := (i' j).normalSpaceVectorBundle hn (hdim' j)
  have : Finite {j // ∀ s, f (i' j s) = c} :=
    h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_Ioo hn h hdim'
      g' hV' hc hcompact hcrit Θ hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ ↦ ?_⟩
  obtain ⟨hs, ht, hD, hψ⟩ := hmain ε hε hεε₀
  refine ⟨hs, ht, hD, fun K _ o d hpq ↦ ⟨hψ K d, ?_⟩⟩
  -- The square is the first-page naturality of the pieces on the level, at this size.
  exact filteredSpaceHomologicalSpectralSequenceSublevelCompIso_hom_naturality_of_comp
    (i := fun j : {j // ∀ s, f (i' j s) = c} ↦ i j.val) (r := ∞) (g := fun j ↦ g j.val)
    (g' := fun j ↦ (g' j.val).toRiemannianMetric)
    hn hn (by simp) (by simp) (fun j ↦ hdim j.val) (fun j ↦ hdim' j.val) σ (by simpa using hm)
    (le_trans (by simp) hm) (fun j ↦ (hi j.val).symm)
    (fun j ↦ (h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j.val)
    (fun j ↦ h.isNondegenerateCriticalSubmanifold j.val) (fun j ↦ hg j.val) Θ
    (fun j ↦ hV j.val) (fun j ↦ hV' j.val) hε
    (fun j ↦ (Θ j).contMDiffOn.continuousOn.mono (hD j)) (fun j x hx ↦ hΘf j x (hD j hx)) K
    (fun j ↦ o j.val) hm h.contMDiff ha p q d hpq hcompact hs ht
    (fun x hx hfx ↦ by rw [hcrit x hx hfx]; exact ⟨by linarith, by linarith⟩)
    (hψ K d)

end Naturality

end TauCeti.IsMorseBottFamily
