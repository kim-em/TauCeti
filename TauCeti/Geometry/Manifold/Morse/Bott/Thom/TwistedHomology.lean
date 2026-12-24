/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Family.NegativeOrientation
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology across a Morse–Bott level with orientation-twisted coefficients

Let $`i j : S j \to M` be finitely many disjoint compact nondegenerate critical submanifolds of a
smooth function $`f` on the level $`f = c`, with negative normal bundles $`\nu^- j` of ranks $`r j`,
the Morse indices of the pieces, and let $`a < c < b` be such that the band $`f^{-1}[a, b]` is
compact and all its critical points lie on the pieces. Crossing the level attaches the negative disc
bundles of the pieces, so the relative homology across the level is the direct sum of the homologies
of the Thom pairs $`(\nu^- j, (\nu^- j)_0)`
({name}`TauCeti.SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair`). This
file applies the Thom isomorphism with orientation-twisted coefficients
({name (full := TauCeti.VectorBundleOrientationCover.nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem)}`nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem`,
in the namespace {name}`TauCeti.VectorBundleOrientationCover`) to every summand. For every
commutative ring $`K`, $`\mathbb{Z}` included, this gives Bott's description of the homology across
the level with no orientation of the negative normal bundles:

$`H_n(\{f \le b\}, \{f \le a\}; K) \cong \bigoplus_{r j \le n} H_{n - r j}(S j; o(\nu^- j) \otimes K)`,

where $`o(\nu^- j)` is the orientation local system of $`\nu^- j`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`). A piece of index $`r j > n`
contributes nothing in degree $`n`, because the homology of a Thom pair vanishes below the rank
({name}`TauCeti.isZero_singularHomology_thomPair`). An orientation of $`\nu^- j` trivializes
$`o(\nu^- j)` ({name}`TauCeti.VectorBundleOrientation.signLocalSystemIso`); without one the twist
matters. For a critical circle whose negative normal bundle is a Möbius line,
$`H_0(S^1; o(\nu^-)) \cong \mathbb{Z}/2` with integral coefficients and
$`H_0(S^1; o(\nu^-) \otimes \mathbb{Q}) = 0`, so in degree $`r j` the circle contributes
$`\mathbb{Z}/2` over $`\mathbb{Z}` and nothing over $`\mathbb{Q}`, where constant coefficients would
give $`\mathbb{Z}` and $`\mathbb{Q}`.

This is the identification of the first page of the critical-band spectral sequence of a Morse–Bott
function with the twisted homology of its critical submanifolds
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.SpectralSequence")}`TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology`,
in the namespace {name}`TauCeti.IsMorseBottFamily`, in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.SpectralSequence`).

The statements hold in every universe $`u` containing the manifolds, their model spaces and the
ring. In the family statements the negative normal bundle is given its model fibre
$`\kappa j \to \mathbb{R}` from local frames indexed by a finite type $`\kappa j` in that universe,
and its rank is $`r j = |\kappa j|`. Frames indexed by $`\operatorname{Fin}(r j)`, which exist when
$`r j` is the index
({name (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.hasLocalSubbundleFrames_negativeNormalSpace)}`IsNondegenerateCriticalSubmanifold.hasLocalSubbundleFrames_negativeNormalSpace`,
in the namespace {name}`TauCeti.SmoothEmbedding`), give frames indexed by
$`\operatorname{ULift}(\operatorname{Fin}(r j))` ({name}`TauCeti.HasLocalSubbundleFrames.of_equiv`).
The Thom pairs of the attachment theorem carry the model fibres
$`\operatorname{Fin}(r j) \to \mathbb{R}`; relabelling the model fibre of the same subspaces
({name}`TauCeti.subbundleTotalSpaceModelHomeomorph`) identifies them with the Thom pairs used here.

For a single critical submanifold $`i : S \to M` of index $`r`, with frames indexed by
{forward_lean}`Fin r`, the same identification reads
$`H_{r+p}(\{f \le b\}, \{f \le a\}; K) \cong H_p(S; o(\nu^-) \otimes K)` in every degree $`p`, and
needs neither compactness nor nonemptiness of $`S` as a hypothesis (in the namespace
{name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`,
{forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_singularHomology_sublevelPair_iso_twistedHomology)}`nonempty_singularHomology_sublevelPair_iso_twistedHomology`).
Its cohomology form is
{name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.Cohomology")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_singularCohomology_sublevelPair_iso_twistedCohomology`,
in {module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Cohomology`.

## Main results

* {forward (full := TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_singularHomology_sublevelPair_iso_twistedHomology)}`nonempty_singularHomology_sublevelPair_iso_twistedHomology`,
  in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`: the relative
  homology across the level of a single Morse–Bott submanifold of index $`r` is its twisted homology
  shifted by $`r`.
* {forward}`TauCeti.SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology`:
  at a compact band whose critical points lie on finitely many compact Morse–Bott submanifolds on
  one level, the relative homology across the level is the direct sum of the twisted homologies of
  the submanifolds of index at most $`n`, shifted by their indices.
* {forward}`TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology`:
  the same for the pieces on a critical level of a Morse–Bott function inside a compact band.
* {forward (full := TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand)}`nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand`,
  in the namespace {name}`TauCeti.IsMorseBottFamily`: for a critical band $`f^{-1}[s, t]`
  ({name}`TauCeti.IsCriticalBand`), the same coproduct over the pieces with values in $`(s, t]`.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorem 15.4.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Module Set
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover
open scoped ContDiff Manifold

namespace TauCeti

universe u

/-- The Thom pairs of a family {lean}`V` of subspaces of the fibres of {lean}`E` for two model-fibre
parameters {lean}`F₁` and {lean}`F₂`, both with the topology of a subspace of the total space of
{lean}`E`, are isomorphic by the identity on vectors ({name}`subbundleTotalSpaceModelHomeomorph`).
-/
private def subbundleThomPairModelIso {𝕜 : Type*} {B : Type u} [Semiring 𝕜] (F : Type*)
    {E : B → Type u} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] (F₁ F₂ : Type*) (V : Π x, Submodule 𝕜 (E x)) :
    letI := subbundleTopology F (F' := F₁) V
    letI := subbundleTopology F (F' := F₂) V
    thomPair F₁ (fun x ↦ V x) ≅ thomPair F₂ (fun x ↦ V x) :=
  letI := subbundleTopology F (F' := F₁) V
  letI := subbundleTopology F (F' := F₂) V
  TopPair.ofSubsetIso (subbundleTotalSpaceModelHomeomorph F F₁ F₂ V) fun _ ↦ by simp

/-- *The Thom pairs of finitely many bundles, with orientation-twisted coefficients.* For finitely
many vector bundles $`V j` over bases $`S j`, with model fibres $`\kappa j \to \mathbb{R}` for
finite types $`\kappa j`, so of ranks $`|\kappa j|`, and a commutative ring {lean}`K`, the coproduct
of the homologies $`H_n(V j, (V j)_0; K)` of the Thom pairs is the coproduct, over the bundles of
rank $`|\kappa j| \le n`, of the homologies $`H_{n - |\kappa j|}(S j; o(V j) \otimes K)` with
coefficients in the orientation local systems. -/
private theorem nonempty_sigma_singularHomology_thomPair_iso_sigma_twistedHomology
    {ι : Type*} [Finite ι] {S : ι → Type u} [∀ j, TopologicalSpace (S j)]
    {κ : ι → Type u} [∀ j, Fintype (κ j)] {V : ∀ j, S j → Type u}
    [∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) (V j))] [∀ j s, AddCommMonoid (V j s)]
    [∀ j s, Module ℝ (V j s)] [∀ j s, TopologicalSpace (V j s)]
    [∀ j, FiberBundle (κ j → ℝ) (V j)] [∀ j, VectorBundle ℝ (κ j → ℝ) (V j)]
    (K : Type u) [CommRing K] (n : ℕ) :
    Nonempty ((∐ fun j ↦ (thomPair (κ j → ℝ) (V j)).singularHomology (ModuleCat.of K K) n) ≅
      ∐ fun j : {j // Fintype.card (κ j) ≤ n} ↦ twistedHomology (signLocalSystem (κ j → ℝ) (V j) K
        ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
        (n - Fintype.card (κ j))) := by
  let W (j : ι) : ModuleCat K :=
    (thomPair (κ j → ℝ) (V j)).singularHomology (ModuleCat.of K K) n
  -- Below the rank the homology of a Thom pair vanishes, so only the bundles of rank `|κ j| ≤ n`
  -- contribute.
  have hW (j : ι) (hj : ¬Fintype.card (κ j) ≤ n) : IsZero (W j) :=
    isZero_singularHomology_thomPair _ (by rw [finrank_fintype_fun_eq_card]; omega)
  -- From rank `|κ j|` on, the twisted Thom isomorphism shifts the twisted homology of the base up
  -- by the rank.
  have T (j : {j // Fintype.card (κ j) ≤ n}) : W j ≅ twistedHomology (signLocalSystem (κ j → ℝ)
      (V j) K ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
      (n - Fintype.card (κ j)) :=
    eqToIso (by rw [finrank_fintype_fun_eq_card, Nat.sub_add_cancel j.property]) ≪≫
      (nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem (F := κ j → ℝ)
        (E := V j) ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K
        (n - Fintype.card (κ j))).some
  exact ⟨(biproduct.isoCoproduct W).symm ≪≫
    (biproductSubtypeIsoOfIsZero W (fun j ↦ Fintype.card (κ j) ≤ n) hW).symm ≪≫
    biproduct.mapIso T ≪≫ biproduct.isoCoproduct _⟩

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- *The relative homology across a level of finitely many Morse–Bott submanifolds, with
orientation-twisted coefficients.* Let $`i j : S j \to M`, for $`j` in a finite index type, be
nondegenerate critical submanifolds of a smooth function {lean}`f` on a Hausdorff, second-countable,
finite-dimensional, boundaryless manifold, each modelled on its own boundaryless model, with $`S j`
compact and nonempty, pairwise disjoint images and $`f = c` along each of them. Let $`g j` be a
smooth fibre metric on the normal bundle of $`i j`, and suppose that the negative normal spaces
relative to $`g j` have continuous local frames indexed by a finite type $`\kappa j`, so that they
form the negative normal bundle $`\nu^- j` of rank $`|\kappa j|`. Let $`a < c < b` be such that the
band $`f^{-1}[a, b]` is compact and all its critical points lie on the submanifolds, and let
{lean}`K` be a commutative ring, for instance $`\mathbb{Z}`. The manifolds, the frame index types
and the ring lie in one universe.

Then $`H_n(\{f \le b\}, \{f \le a\}; K)` is isomorphic to the coproduct, over the submanifolds of
index $`|\kappa j| \le n`, of the homologies $`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K)` with
coefficients in the orientation local systems $`o(\nu^- j)`. No orientation of the bundles
$`\nu^- j` is assumed. -/
theorem SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b c : ℝ} (hc : ∀ j s, f (i j s) = c) (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, HasLocalSubbundleFrames (P j) (κ j)
        ((h j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (K : Type u) [CommRing K] (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology (ModuleCat.of K K) n ≅
      ∐ fun j : {j // Fintype.card (κ j) ≤ n} ↦ twistedHomology (signLocalSystem (κ j → ℝ)
        (fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) K
        ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
        (n - Fintype.card (κ j))) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  set V : ∀ j, S j → Type u := fun j s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s
  let _ : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) (V j)) :=
    fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, TopologicalSpace (TotalSpace (Fin (Fintype.card (κ j)) → ℝ) (V j)) :=
    fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, FiberBundle (κ j → ℝ) (V j) := fun j ↦ (hV j).fiberBundle
  have (j : ι) : VectorBundle ℝ (κ j → ℝ) (V j) := (hV j).vectorBundle
  -- The band has the homology of the direct sum of the Thom pairs of the submanifolds, whose
  -- ranks are the indices. Those pairs carry the model fibres `Fin |κ j| → ℝ`, which differ from
  -- `κ j → ℝ` only as labels of the same subspaces.
  obtain ⟨e⟩ := nonempty_singularHomology_sublevelPair_iso_sigma_thomPair hn h hfs hc hd hac hcb
    hcompact hcrit hdim g (fun j ↦ (h j).manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _
      ((hV j).of_equiv (Fintype.equivFin (κ j))))
    (ModuleCat.of K K) n
  let R (j : ι) : thomPair (Fin (Fintype.card (κ j)) → ℝ) (V j) ≅ thomPair (κ j → ℝ) (V j) :=
    subbundleThomPairModelIso (P j) _ _ ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  exact ⟨e ≪≫ Sigma.mapIso (fun j ↦ TopPair.singularHomologyMapIso _ (R j) n) ≪≫
    (nonempty_sigma_singularHomology_thomPair_iso_sigma_twistedHomology K n).some⟩

/-- *The relative homology across a critical level of a Morse–Bott function, with
orientation-twisted coefficients.* Let the family $`i j : S j \to M` exhibit {lean}`f` as a
Morse–Bott function ({name}`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless
manifold, not necessarily compact, with pieces modelled on boundaryless models, and let $`g j` be a
smooth fibre metric on the normal bundle of $`i j`. Suppose that the negative normal spaces relative
to $`g j` have continuous local frames indexed by a finite type $`\kappa j`, so that they form the
negative normal bundle $`\nu^- j` of rank $`|\kappa j|`, the index of the piece. Let $`a < c < b` be
such that the band $`f^{-1}[a, b]` is compact and {lean}`c` is its only critical value, and let
{lean}`K` be a commutative ring, for instance $`\mathbb{Z}`. The manifolds, the frame index types
and the ring lie in one universe.

Then $`H_n(\{f \le b\}, \{f \le a\}; K)` is isomorphic to the coproduct, over the pieces on the
level $`f = c` of index $`|\kappa j| \le n`, of the homologies
$`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K)` with coefficients in the orientation local systems
$`o(\nu^- j)`. No orientation of the bundles $`\nu^- j` is assumed. If {lean}`c` is not a critical
value there are no such pieces, and the coproduct is zero. -/
theorem IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, HasLocalSubbundleFrames (P j) (κ j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (K : Type u) [CommRing K] (n : ℕ) :
    -- The pieces on the level `c` are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ And.left
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology (ModuleCat.of K K) n ≅
      ∐ fun j : {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} ↦
        twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
          (n - Fintype.card (κ j))) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  set V : ∀ j, S j → Type u := fun j s ↦
    (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric s
  let _ : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) (V j)) :=
    fun j ↦ subbundleTopology (P j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, TopologicalSpace (TotalSpace (Fin (Fintype.card (κ j)) → ℝ) (V j)) :=
    fun j ↦ subbundleTopology (P j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, FiberBundle (κ j → ℝ) (V j) := fun j ↦ (hV j).fiberBundle
  have (j : ι) : VectorBundle ℝ (κ j → ℝ) (V j) := (hV j).vectorBundle
  -- The pieces on the level `c` lie in the compact band, so they are finitely many.
  have := h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ id
  have : Finite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} :=
    h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ And.left
  -- The band has the homology of the direct sum of the Thom pairs of the pieces on the level `c`,
  -- whose ranks are the indices. Those pairs carry the model fibres `Fin |κ j| → ℝ`, which differ
  -- from `κ j → ℝ` only as labels of the same subspaces.
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair hn hac hcb hcompact
    hcrit hdim g
    (fun j ↦ (h.isNondegenerateCriticalSubmanifold j)
      |>.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _
        ((hV j).of_equiv (Fintype.equivFin (κ j))))
    (ModuleCat.of K K) n
  let R (j : ι) : thomPair (Fin (Fintype.card (κ j)) → ℝ) (V j) ≅ thomPair (κ j → ℝ) (V j) :=
    subbundleThomPairModelIso (P j) _ _
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  -- Reindex the pieces of index at most `n` among those on the level `c`.
  exact ⟨e ≪≫ Sigma.mapIso (fun j ↦ TopPair.singularHomologyMapIso _ (R j) n) ≪≫
    (nonempty_sigma_singularHomology_thomPair_iso_sigma_twistedHomology
      (V := fun j : {j // ∀ s, f (i j s) = c} ↦ V j) K n).some ≪≫
    Sigma.reindex (C := ModuleCat.{u} K)
      (Equiv.subtypeSubtypeEquivSubtypeInter _ fun j ↦ Fintype.card (κ j) ≤ n)
      fun j ↦ twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
        (n - Fintype.card (κ j))⟩

namespace IsMorseBottFamily

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, IsManifold (J j) ∞ (S j)] in
/-- In a band $`f^{-1}[s, t]` whose only critical value is {lean}`c`, strictly between {lean}`s` and
{lean}`t`, a piece of a Morse–Bott family lies in $`f^{-1}(s, t]` exactly when it lies on the level
{lean}`c`. -/
theorem forall_mem_Ioc_iff_forall_eq (h : IsMorseBottFamily i f) {s t c : ℝ}
    (hc : c ∈ Ioo s t) (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc s t → f x = c) (j : ι) :
    (∀ x, f (i j x) ∈ Ioc s t) ↔ ∀ x, f (i j x) = c :=
  ⟨fun hj x ↦ hcrit _ ((h.isNondegenerateCriticalSubmanifold j).mem_criticalPoints x)
    (Ioc_subset_Icc_self (hj x)), fun hj x ↦ hj x ▸ Ioo_subset_Ioc_self hc⟩

/-- *The relative homology of a critical band over any ring.* Let the family $`i j : S j \to M`
exhibit {lean}`f` as a Morse–Bott function on a Hausdorff second-countable boundaryless manifold,
with pieces modelled on boundaryless models, let $`g j` be smooth fibre metrics on the normal
bundles of the pieces, and let the negative normal spaces relative to $`g j` have continuous local
frames indexed by a finite type $`\kappa j`, so that they form the negative normal bundle $`\nu^- j`
of rank $`|\kappa j|`. Let {lean}`K` be a commutative ring and $`f^{-1}[s, t]` a critical band of
{lean}`f`. Then $`H_n(\{f \le t\}, \{f \le s\}; K)` is the coproduct of the twisted homologies
$`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K)` over the pieces with values in $`(s, t]` of index
at most {lean}`n`. -/
theorem nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f)
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, HasLocalSubbundleFrames (P j) (κ j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (K : Type u) [CommRing K] {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ x, f (i j x) ∈ Ioc s t) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc hst.isCompact fun _ hj x ↦ Ioc_subset_Icc_self (hj.1 x)
    Nonempty ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n ≅
      (∐ fun j : {j // (∀ x, f (i j x) ∈ Ioc s t) ∧ Fintype.card (κ j) ≤ n} ↦
        twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
          (n - Fintype.card (κ j)))) := by
  obtain ⟨c, hc, hcrit⟩ := hst.exists_mem_Ioo_forall_eq
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology hn hc.1 hc.2
    hst.isCompact hcrit hdim g hV K n
  -- In the band, the pieces with values in `(s, t]` are those on the level `c`.
  let ε := Equiv.subtypeEquivRight fun j ↦
    and_congr_left' (c := Fintype.card (κ j) ≤ n) (h.forall_mem_Ioc_iff_forall_eq hc hcrit j).symm
  have : Finite {j // (∀ x, f (i j x) = c) ∧ Fintype.card (κ j) ≤ n} :=
    h.finite_subtype_of_forall_apply_eq hst.isCompact (Ioo_subset_Icc_self hc) fun _ ↦ And.left
  have := Finite.of_equiv _ ε
  refine ⟨e ≪≫ Sigma.whiskerEquiv ε fun _ ↦ ?_⟩
  exact Iso.refl _

end IsMorseBottFamily

/-! ### A single critical submanifold -/

section Single

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ} {i : SmoothEmbedding J I ∞ S M}
  (hn : (∞ : ℕ∞ω) ≠ 0)

namespace SmoothEmbedding.IsNondegenerateCriticalSubmanifold

/-- *The relative homology across the level of a Morse–Bott submanifold, with orientation-twisted
coefficients.* Let $`i : S \to M` be a nondegenerate critical submanifold of a smooth function
{lean}`f` on a Hausdorff, second-countable, finite-dimensional, boundaryless manifold, with $`f = c`
along {lean}`i`, and let {lean}`g` be a smooth fibre metric on its normal bundle. Let $`a < c < b`
be such that the band $`f^{-1}[a, b]` is compact and all its critical points lie on {lean}`i`.
Suppose that the negative normal spaces relative to {lean}`g` have continuous local frames of size
{lean}`r`, so that they form the negative normal bundle $`\nu^-` of rank {lean}`r`; the Morse index
of {lean}`f` along {lean}`i` is then {lean}`r`, and conversely such frames exist when the Morse
index is {lean}`r` at every point of {lean}`i`
({name}`IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace`).
Then $`H_{r+p}(\{f \le b\}, \{f \le a\}; K) \cong H_p(S; o(\nu^-) \otimes K)` in every degree
{lean}`p`, for every commutative ring {lean}`K`, for instance $`\mathbb{Z}`, where $`o(\nu^-)` is
the orientation local system of $`\nu^-`. No orientation of $`\nu^-` is assumed. The manifolds and
the ring lie in any one universe.
-/
theorem nonempty_singularHomology_sublevelPair_iso_twistedHomology
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
    (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    (K : Type u) [CommRing K] {p m : ℕ} (hm : r + p = m) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularHomology (ModuleCat.of K K) m ≅
      twistedHomology (signLocalSystem (Fin r → ℝ)
        (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) K
        ((Fintype.card_fin r).trans (finrank_fin_fun ℝ).symm)) p) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  cases isEmpty_or_nonempty S with
  | inl _ =>
    -- Over an empty critical submanifold the band has no critical points, and both groups vanish.
    have : IsEmpty (TopCat.of S) := inferInstanceAs (IsEmpty S)
    exact ⟨(isZero_singularHomology_sublevelPair_of_isEmpty hfs (hac.trans hcb).le hcompact hcrit
      _ _).iso (isZero_twistedHomology_of_isEmpty _ p)⟩
  | inr _ =>
    -- The band has the homology of the Thom pair of `ν⁻`, whose rank is the index, and the twisted
    -- Thom isomorphism computes it.
    obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_thomPair hn hfs hc hac hcb hcompact
      hcrit hdim g (h.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _ hV) (ModuleCat.of K K) m
    obtain ⟨e'⟩ := nonempty_singularHomology_thomPair_iso_twistedHomology_signLocalSystem
      (F := Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
      ((Fintype.card_fin r).trans (finrank_fin_fun ℝ).symm) K p
    have hpm : p + finrank ℝ (Fin r → ℝ) = m := by rw [finrank_fin_fun]; omega
    rw [hpm] at e'
    exact ⟨e ≪≫ e'⟩

end SmoothEmbedding.IsNondegenerateCriticalSubmanifold

end Single

end TauCeti
