/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Homological
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Class
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.TwistedHomology
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import scripts.DocRoles

set_option doc.verso true

/-!
# The first page of the critical-band spectral sequence of a Morse–Bott function

Let the family $`i j : S j \to M` exhibit $`f` as a Morse–Bott function
({name}`TauCeti.IsMorseBottFamily`) on a compact boundaryless manifold $`M`, and let
$`a : \mathbb{Z} \to \mathbb{R}` be monotone. The sublevels $`M_{a(q)} = \{f \le a(q)\}` filter
$`M`, and the spectral sequence of this filtered space
({name}`TauCeti.filteredSpaceSpectralSequence`) has on its first page (numbered $`2` in the
cohomological indexing used there) at $`(p, q)` the relative homology $`H_n(M_{a (q + 1)}, M_{a q})`
of the $`q`th band, where $`p + q = -n`. Such a function has finitely many critical values
({name}`TauCeti.IsMorseBottFamily.finite_image_criticalPoints`), so it has a critical-band cut
({name}`TauCeti.exists_isCriticalBandCut_of_finite_image_criticalPoints`): a sequence $`a` whose
bands each contain at most one critical value, starting below and ending above all values of $`f`,
so that the filtration is finite and its spectral sequence converges to the singular homology of
$`M` ({name}`TauCeti.filteredSpaceSpectralSequencePageXIsoGradedOfFinite`). Over any ring $`K`, in
the homological indexing, the objects of every late page are the graded pieces
$`F_p H_n(M; K) / F_{p-1} H_n(M; K)` of the filtration of the homology of $`M` by the images of the
homologies of the sublevels $`\{f \le a(p)\}`
({name (scope := "TauCeti.Geometry.Manifold.Morse.SpectralSequence")}`TauCeti.nonempty_filteredSpaceHomologicalSpectralSequence_page_X_iso_quotient_sublevel`).

This file identifies the first page with the attachments of Bott's theorem. If every critical value
of $`f` in $`[a(q), a(q + 1)]` equals $`c`, with $`a(q) < c < a(q + 1)`, then crossing the level
$`c` attaches the negative disc bundles $`D j \varepsilon` of the critical submanifolds on that
level, through Morse–Bott normal forms $`\Theta j` of $`f` on their normal bundles
({name}`TauCeti.IsMorseBottFamily.exists_sublevel_union_iUnion_negativeDiscBundle_deformation`). So
the object at $`(p, q)` is the relative homology
$`H_n(M_{c - \varepsilon} \cup \bigcup_j \Theta j(D j \varepsilon), M_{c - \varepsilon})` of the
lower sublevel with these disc bundles attached, for all small $`\varepsilon > 0`
({forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle`,
in the namespace {name}`TauCeti.IsMorseBottFamily`). In the homological indexing
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), where the band $`f^{-1}[a (p - 1), a p]`
sits at the position $`p`, this reads: the relative homology of the attachment across $`c` in degree
$`n` is $`E^1_{p,q}` with $`p + q = n`
({forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`,
in the same namespace). When the band contains no critical value there are no pieces on the level
$`c`, nothing is attached, and the object is zero, as for any smooth function
({name (scope := "TauCeti.Geometry.Manifold.Morse.SpectralSequence")}`TauCeti.isZero_filteredSpaceSpectralSequence_page_two_X_of_forall_notMem`).
When every piece is a point, each disc bundle is a disc of dimension the Morse index, as in Milnor's
cell attachment theorem, through which the first page of a Morse function is free on its critical
points
({name (scope := "TauCeti.Geometry.Manifold.Morse.SpectralSequence")}`TauCeti.IsMorse.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma`).

The attachments split over the critical submanifolds, and each contributes the homology of the Thom
pair of its negative normal bundle. If the pieces $`i j` have Morse indices $`r j`, so that their
negative normal spaces form vector bundles $`\nu^- j` of rank $`r j`, the object at $`(p, q)` is the
coproduct of the groups $`H_n(\nu^- j, (\nu^- j)_0)` over the pieces on the level $`c`
({forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair`,
in the namespace {name}`TauCeti.IsMorseBottFamily`). This is the form in which the Thom isomorphism
computes the first page from the homology of the critical submanifolds, shifted by their indices.
When each $`\nu^- j` has a Thom class with coefficients in a commutative ring $`K`, for instance
when it is oriented, the object at $`(p, q)` with coefficients in $`K` is
$`\coprod H_{n - r j}(S j; K)` over the pieces on the level $`c` with $`r j \le n`
({forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass`,
in the namespace {name}`TauCeti.IsMorseBottFamily`). An oriented bundle has a Thom class over every
$`K` ({name}`TauCeti.VectorBundleOrientation.exists_isThomClass`), so for oriented negative normal
bundles this computes the first page over $`\mathbb{Z}`, as in Cohen, Iga and Norbury, Theorem 15.6.
Over every commutative ring $`K`, $`\mathbb{Z}` included, and with no orientation of the negative
normal bundles, the twisted Thom isomorphism does so: the object at $`(p, q)` is the coproduct of
the groups $`H_{n - r j}(S j; o(\nu^- j) \otimes K)` over the pieces on the level $`c` of index
$`r j \le n`, with coefficients in the orientation local systems $`o(\nu^- j)` of their negative
normal bundles
({forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology`,
in the namespace {name}`TauCeti.IsMorseBottFamily`). In the homological indexing
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), when $`f^{-1}[a (p - 1), a p]` is a
critical band, the object $`E^1_{p,q}` is the coproduct of the groups
$`H_{p + q - r j}(S j; o(\nu^- j) \otimes K)` over the pieces with values in $`(a(p - 1), a(p)]` of
index $`r j \le p + q`
({forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_sigma_twistedHomology)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_sigma_twistedHomology`,
in the namespace {name}`TauCeti.IsMorseBottFamily`): the relative homology of the attachment across
the $`p`th critical level is $`E^1` at the position $`p` of its band, and its total degree is the
degree of the homology.

Over every commutative ring $`K` this first page bounds the homology of $`M`, with no hypothesis on
the differentials. Filter $`H_n(M; K)` by the images $`F_q H_n(M; K)` of the homology of the
sublevels $`\{f \le a(q)\}` of a critical-band cut $`a`. Then every graded piece
$`F_{q+1} H_n(M; K) / F_q H_n(M; K)` is a subquotient of the coproduct of the groups
$`H_{n - r j}(S j; o(\nu^- j) \otimes K)` over the pieces with values in $`(a(q), a(q + 1)]` of
index at most $`n`
({forward (full := TauCeti.IsMorseBottFamily.nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap)}`nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap`,
in the namespace {name}`TauCeti.IsMorseBottFamily`), since each graded piece of the abutment of a
spectral sequence is a subquotient of the first page
({name (full := CategoryTheory.Abelian.SpectralObject.nonempty_subquotientPresentation_page_two_X_cokernel_abutmentFiltrationMap)}`nonempty_subquotientPresentation_page_two_X_cokernel_abutmentFiltrationMap`,
in the namespace {name}`CategoryTheory.Abelian.SpectralObject`). When $`a` starts below and ends
above all values of $`f`, so that $`M` is compact, this filtration runs from $`0` to $`H_n(M; K)`.

The identification of one band needs no compact manifold: for a Morse–Bott function it holds at
every compact band $`f^{-1}[a q, a (q + 1)]` with a single critical value, and more generally
whenever the critical points of a compact band lie on finitely many disjoint compact nondegenerate
critical submanifolds on a level $`c` inside it, with no global Morse–Bott family
({forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle`
and its homological form
{forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`,
in the namespace {name}`TauCeti.SmoothEmbedding`).

The field-valued dimension formulas for these pages and their graded pieces, and the rank formulas
over noetherian rings such as $`\mathbb{Z}` that follow from the lacunary principle below, are in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Bott.SpectralSequence.Dimension`.

Over any commutative ring $`K`, $`\mathbb{Z}` included, the lacunary principle holds for the twisted
homology groups themselves, not only for their dimensions. Suppose that for every $`n`, either
$`H_{n - r j}(S j; o(\nu^- j) \otimes K) = 0` for every piece of index at most $`n`, or
$`H_{n + 1 - r j}(S j; o(\nu^- j) \otimes K) = 0` for every piece of index at most $`n + 1`. Then,
in the namespace {name}`TauCeti.IsMorseBottFamily`, the spectral sequence of a critical-band cut
degenerates
({forward (full := TauCeti.IsMorseBottFamily.filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero)}`filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero`),
and the graded piece $`F_{q+1} H_n(M; K) / F_q H_n(M; K)` is the coproduct of the groups
$`H_{n - r j}(S j; o(\nu^- j) \otimes K)` over the pieces with values in $`(a(q), a(q + 1)]` of
index at most $`n`
({forward (full := TauCeti.IsMorseBottFamily.nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero)}`nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero`).
Over $`\mathbb{Z}` the hypothesis asks for the vanishing of groups, so a piece whose twisted
homology is a nonzero torsion group, such as $`H_0(S^1; o(\nu^-)) \cong \mathbb{Z}/2` for a Möbius
negative normal line, counts as present even though its twisted Betti numbers over $`\mathbb{Q}`
vanish. This is the Morse–Bott counterpart of
{name (scope := "TauCeti.Geometry.Manifold.Morse.SpectralSequence")}`TauCeti.IsMorse.nonempty_cokernel_abutmentFiltrationMap_iso_sigma_of_forall_ne_add_one`,
in which every piece is a point.

## Main results

In the namespace {name}`TauCeti.SmoothEmbedding`:

* {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle`:
  at a compact band whose critical points lie on finitely many compact Morse–Bott submanifolds on
  one level, the first page of the spectral sequence of the sublevel filtration is the relative
  homology of the lower sublevel with their negative disc bundles attached.
* {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`:
  the same in the homological indexing, with this relative homology in degree $`p + q` as
  $`E^1_{p,q}` for the band at the position $`p`.

In the namespace {name}`TauCeti.IsMorseBottFamily`:

* {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle`:
  at a compact band of a Morse–Bott function with one critical value $`c`, the first page of the
  spectral sequence of the sublevel filtration is the relative homology of the lower sublevel with
  the negative disc bundles of the critical submanifolds on the level $`c` attached.
* {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle)}`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`:
  the same in the homological indexing, with this relative homology in degree $`p + q` as
  $`E^1_{p,q}` for the band at the position $`p`.
* {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair`:
  at such a band, the first page is the coproduct over the critical submanifolds on the level $`c`
  of the homologies of the Thom pairs of their negative normal bundles.
* {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass`:
  when the negative normal bundles have Thom classes over a commutative ring $`K`, the first page
  with coefficients in $`K` is the coproduct of the homologies $`H_{n - r j}(S j; K)` of the pieces
  on the level $`c`.
* {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology`:
  at such a band, with coefficients in any commutative ring, $`\mathbb{Z}` included, the first page
  is the coproduct over the critical submanifolds on the level $`c` of index at most $`n` of their
  homologies in degree $`n - r j` with coefficients in the orientation local systems of their
  negative normal bundles.
* The same for the $`q`th band of a critical-band cut, indexed by the pieces with values in
  $`(a(q), a(q + 1)]`, is
  {forward (full := TauCeti.IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut)}`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut`
* {forward (full := TauCeti.IsMorseBottFamily.nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap)}`nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap`:
  with coefficients in any commutative ring, each graded piece of the homology of $`M` for the
  sublevels of a critical-band cut is a subquotient of the twisted homology of the pieces in that
  band.
* {forward (full := TauCeti.IsMorseBottFamily.filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero)}`filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero`
  and
  {forward (full := TauCeti.IsMorseBottFamily.nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero)}`nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero`:
  over any commutative ring, degeneration and the graded pieces of the homology of $`M` as
  coproducts of twisted homology groups, when in each pair of consecutive total degrees the twisted
  homology of the pieces vanishes in one of them.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse theory: lecture notes_, 2006,
  Theorems 15.4 and 15.6.
* R. Bott, _Lectures on Morse theory, old and new_, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

section Attachment

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' S P : ι → Type*}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace SmoothEmbedding

/-- *The first page of the critical-band spectral sequence at a band of finitely many compact
Morse–Bott submanifolds.* Let $`i j : S j \to M`, for $`j` in a finite index type, be nondegenerate
critical submanifolds of a smooth function {lean}`f` on a Hausdorff, second-countable,
finite-dimensional, boundaryless manifold, each modelled on its own boundaryless model, with $`S j`
compact and nonempty, pairwise disjoint images and $`f = c` along each of them. Let $`g j` be a
smooth fibre metric on the normal bundle of $`i j`. Let $`a : \mathbb{Z} \to \mathbb{R}` be
monotone, with $`a(q) < c < a(q + 1)`, such that the band $`f^{-1}[a q, a (q + 1)]` is compact and
all its critical points lie on the submanifolds.

Then there are smooth partial diffeomorphisms $`\Theta j` from the total spaces of the normal
bundles to {lean}`M`, each defined on a neighbourhood of the zero section and sending it to $`i j`,
which put {lean}`f` in the Morse–Bott normal form
$`f(\Theta j v) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and an $`\varepsilon_0 > 0` with
the following property. For every $`0 < \varepsilon < \varepsilon_0` each negative disc bundle
$`D j \varepsilon` relative to $`g j` lies in the source of $`\Theta j`, and on the first page of
the spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}`, the object at $`(p, q)` with
$`p + q = -n` is the relative singular homology
$`H_n(\{f \le c - \varepsilon\} \cup \bigcup_j \Theta j(D j \varepsilon), \{f \le c - \varepsilon\})`,
for every coefficient object. -/
theorem nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ} (hc : ∀ j s, f (i j s) = c)
    (hd : Pairwise (Disjoint on fun j ↦ range (i j))) (hcq : c ∈ Ioo (a q) (a (q + 1)))
    (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (a q) (a (q + 1)) ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ j s, Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j, ∀ x ∈ (Θ j).source, f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (pq : ℤ × ℤ),
          pq.2 = q → ∀ n : ℕ, pq.1 + pq.2 = -n →
            Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 2).X pq ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε)
                ).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn h hfs hc hd hcq.1
      hcq.2 hcompact hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R pq hq n hpq ↦ ?_⟩
  subst hq
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-- *The homological first page at a band of finitely many compact Morse–Bott submanifolds.* Let
$`i j : S j \to M`, for $`j` in a finite index type, be nondegenerate critical submanifolds of a
smooth function {lean}`f` on a Hausdorff, second-countable, finite-dimensional, boundaryless
manifold, each modelled on its own boundaryless model, with $`S j` compact and nonempty, pairwise
disjoint images and $`f = c` along each of them. Let $`g j` be a smooth fibre metric on the normal
bundle of $`i j`. Let $`a : \mathbb{Z} \to \mathbb{R}` be monotone, with $`a(p - 1) < c < a(p)`,
such that the band $`f^{-1}[a (p - 1), a p]` is compact and all its critical points lie on the
submanifolds.

Then there are smooth partial diffeomorphisms $`\Theta j` from the total spaces of the normal
bundles to {lean}`M`, each defined on a neighbourhood of the zero section and sending it to $`i j`,
which put {lean}`f` in the Morse–Bott normal form
$`f(\Theta j v) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and an $`\varepsilon_0 > 0` with
the following property. For every $`0 < \varepsilon < \varepsilon_0` each negative disc bundle
$`D j \varepsilon` relative to $`g j` lies in the source of $`\Theta j`, and in the homological
spectral sequence of the filtration $`p \mapsto \{f \le a(p)\}`
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), the object $`E^1_{p,q}` is the relative
singular homology
$`H_{p+q}(\{f \le c - \varepsilon\} \cup \bigcup_j \Theta j(D j \varepsilon), \{f \le c - \varepsilon\})`,
for every coefficient object. So the relative homology of the attachment across the level {lean}`c`
is $`E^1` at the position {lean}`p` of its band, and its degree is the total degree $`p + q`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a : ℤ → ℝ} (ha : Monotone a) {p : ℤ} {c : ℝ} (hc : ∀ j s, f (i j s) = c)
    (hd : Pairwise (Disjoint on fun j ↦ range (i j))) (hcp : c ∈ Ioo (a (p - 1)) (a p))
    (hcompact : IsCompact (f ⁻¹' Icc (a (p - 1)) (a p)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (a (p - 1)) (a p) ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ j s, Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j, ∀ x ∈ (Θ j).source, f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (q : ℤ)
          (n : ℕ), p + q = n →
            Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 1).X (p, q) ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε)
                ).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn h hfs hc hd hcp.1
      hcp.2 hcompact hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R q n hpq ↦ ?_⟩
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) p q (p - 1) p rfl rfl n hpq ≪≫ e⟩

end SmoothEmbedding

namespace IsMorseBottFamily

/-- *The first page of the critical-band spectral sequence of a Morse–Bott function.* Let the family
$`i j : S j \to M` exhibit {lean}`f` as a Morse–Bott function ({name}`TauCeti.IsMorseBottFamily`) on
a Hausdorff second-countable boundaryless manifold, not necessarily compact, with pieces modelled on
boundaryless models, and let $`g j` be a smooth fibre metric on the normal bundle of $`i j`. Let
$`a : \mathbb{Z} \to \mathbb{R}` be monotone, and let $`a(q) < c < a(q + 1)` be such that the band
$`f^{-1}[a q, a (q + 1)]` is compact and every critical point of {lean}`f` in it lies on the level
{lean}`c`. Index the pieces on that level by {lean}`{j // ∀ s, f (i j s) = c}`.

Then there are smooth partial diffeomorphisms $`\Theta j` from the total spaces of the normal
bundles of these pieces to {lean}`M`, each defined on a neighbourhood of the zero section and
sending it to $`i j`, which put {lean}`f` in the Morse–Bott normal form
$`f(\Theta j v) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and an $`\varepsilon_0 > 0` with
the following property. For every $`0 < \varepsilon < \varepsilon_0` each negative disc bundle
$`D j \varepsilon` relative to $`g j` lies in the source of $`\Theta j`, and on the first page of
the spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}`, the object at $`(p, q)` with
$`p + q = -n` is the relative singular homology
$`H_n(\{f \le c - \varepsilon\} \cup \bigcup_j \Theta j(D j \varepsilon), \{f \le c - \varepsilon\})`,
for every coefficient object. -/
theorem nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j : {j // ∀ s, f (i j s) = c}, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j : {j // ∀ s, f (i j s) = c}, ∀ x ∈ (Θ j).source, f (Θ j x) =
        c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j : {j // ∀ s, f (i j s) = c},
          (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn (P j)
            (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (pq : ℤ × ℤ),
          pq.2 = q → ∀ n : ℕ, pq.1 + pq.2 = -n →
            Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 2).X pq ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn
                    (P j) (g j).toRiemannianMetric ε)).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    h.nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn hc.1 hc.2 hcompact
      hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R pq hq n hpq ↦ ?_⟩
  subst hq
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-- *The homological first page of the critical-band spectral sequence of a Morse–Bott function.*
Let the family $`i j : S j \to M` exhibit {lean}`f` as a Morse–Bott function
({name}`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless manifold, not
necessarily compact, with pieces modelled on boundaryless models, and let $`g j` be a smooth fibre
metric on the normal bundle of $`i j`. Let $`a : \mathbb{Z} \to \mathbb{R}` be monotone, and let
$`a(p - 1) < c < a(p)` be such that the band $`f^{-1}[a (p - 1), a p]` is compact and every critical
point of {lean}`f` in it lies on the level {lean}`c`. Index the pieces on that level by
{lean}`{j // ∀ s, f (i j s) = c}`.

Then there are smooth partial diffeomorphisms $`\Theta j` from the total spaces of the normal
bundles of these pieces to {lean}`M`, each defined on a neighbourhood of the zero section and
sending it to $`i j`, which put {lean}`f` in the Morse–Bott normal form
$`f(\Theta j v) = c + \tfrac{1}{2} \operatorname{Hess}_s(v, v)`, and an $`\varepsilon_0 > 0` with
the following property. For every $`0 < \varepsilon < \varepsilon_0` each negative disc bundle
$`D j \varepsilon` relative to $`g j` lies in the source of $`\Theta j`, and in the homological
spectral sequence of the filtration $`p \mapsto \{f \le a(p)\}`
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), the object $`E^1_{p,q}` is the relative
singular homology
$`H_{p+q}(\{f \le c - \varepsilon\} \cup \bigcup_j \Theta j(D j \varepsilon), \{f \le c - \varepsilon\})`,
for every coefficient object. So the relative homology of the attachment across the level {lean}`c`
is $`E^1` at the position {lean}`p` of its band, and its degree is the total degree $`p + q`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {p : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a (p - 1)) (a p)) (hcompact : IsCompact (f ⁻¹' Icc (a (p - 1)) (a p)))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a (p - 1)) (a p) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j : {j // ∀ s, f (i j s) = c}, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j : {j // ∀ s, f (i j s) = c}, ∀ x ∈ (Θ j).source, f (Θ j x) =
        c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j : {j // ∀ s, f (i j s) = c},
          (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn (P j)
            (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (q : ℤ)
          (n : ℕ), p + q = n →
            Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 1).X (p, q) ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn
                    (P j) (g j).toRiemannianMetric ε)).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    h.nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn hc.1 hc.2 hcompact
      hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R q n hpq ↦ ?_⟩
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) p q (p - 1) p rfl rfl n hpq ≪≫ e⟩

end IsMorseBottFamily

end Attachment

section ThomPair

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- *The first page of the critical-band spectral sequence of a Morse–Bott function is the sum of
the homologies of the Thom pairs of the negative normal bundles.* Let the family $`i j : S j \to M`
exhibit {lean}`f` as a Morse–Bott function ({name}`TauCeti.IsMorseBottFamily`) on a Hausdorff
second-countable boundaryless manifold, not necessarily compact, with pieces modelled on
boundaryless models and Morse index $`r j` at every point of $`i j`, and let $`g j` be a smooth
fibre metric on the normal bundle of $`i j`. Give the total space of the negative normal spaces
relative to $`g j` the topology of a subspace of the normal bundle, so that they form a vector
bundle $`\nu^- j` of rank $`r j` over $`S j`. Let $`a : \mathbb{Z} \to \mathbb{R}` be monotone, and
let $`a(q) < c < a(q + 1)` be such that the band $`f^{-1}[a q, a (q + 1)]` is compact and every
critical point of {lean}`f` in it lies on the level {lean}`c`.

Then on the first page of the spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}`, the
object at $`(p, q)` with $`p + q = -n` is the coproduct, over the pieces on the level {lean}`c`, of
the relative homologies $`H_n(\nu^- j, (\nu^- j)_0)` of their Thom pairs, for every coefficient
object.
-/
theorem IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (pq : ℤ × ℤ)
    (hq : pq.2 = q) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    -- The pieces on the level `c` are finitely many, so the coproduct exists in `A`.
    haveI := h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) R
        ((sublevel_mono f).comp ha)).page 2).X pq ≅
      ∐ fun j : {j // ∀ s, f (i j s) = c} ↦ (thomPair (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s).singularHomology R n) := by
  subst hq
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair hn hc.1 hc.2 hcompact
    hcrit hdim g hr R n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

end ThomPair

section ThomClass

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- *The first page of the critical-band spectral sequence of a Morse–Bott function from Thom
classes of the negative normal bundles.* Let the family $`i j : S j \to M` exhibit {lean}`f` as a
Morse–Bott function ({name}`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless
manifold, not necessarily compact, with pieces modelled on boundaryless models, and let {lean}`K` be
a commutative ring. Suppose that for each piece $`S j` the negative normal bundle, relative to some
smooth fibre metric on the normal bundle, has rank $`r j` and a Thom class with coefficients in
{lean}`K`, as it does over every {lean}`K`, for instance $`\mathbb{Z}`, when it is oriented
({name}`TauCeti.VectorBundleOrientation.exists_isThomClass`). Let $`a : \mathbb{Z} \to \mathbb{R}`
be monotone, and let $`a(q) < c < a(q + 1)` be such that the band $`f^{-1}[a q, a (q + 1)]` is
compact and every critical point of {lean}`f` in it lies on the level {lean}`c`.

Then on the first page of the spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` with
coefficients in {lean}`K`, the object at $`(p, q)` with $`p + q = -n` is
$`\coprod H_{n - r j}(S j; K)`, the coproduct running over the pieces on the level {lean}`c` with
$`r j \le n`. -/
theorem
    IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    {r : ι → ℕ} {K : Type u} [CommRing K]
    (hK : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      letI := (i j).normalSpaceVectorBundle hn (hdim j)
      ∃ (g : ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
        (hV : HasLocalSubbundleFrames (P j) (Fin (r j))
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)),
        letI := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)
        letI := hV.fiberBundle
        ∃ u, IsThomClass (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (Fin (r j) → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            g.toRiemannianMetric s) u)
    (pq : ℤ × ℤ) (hq : pq.2 = q) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    -- The pieces on the level `c` are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) = c) ∧ r j ≤ n} :=
      h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ And.left
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 2).X pq ≅
      ∐ fun j : {j // (∀ s, f (i j s) = c) ∧ r j ≤ n} ↦
        ((singularHomologyFunctor (ModuleCat.{u} K) (n - r j)).obj (ModuleCat.of K K)).obj
          (TopCat.of (S j))) := by
  subst hq
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_of_isThomClass hn hdim hK
    hc.1 hc.2 hcompact hcrit n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

end ThomClass

section TwistedHomology

open LocalCoefficientSystem _root_.Module

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsMorseBottFamily

/-- *The first page of the critical-band spectral sequence of a Morse–Bott function, with
orientation-twisted coefficients.* Let the family $`i j : S j \to M` exhibit {lean}`f` as a
Morse–Bott function ({name}`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless
manifold, not necessarily compact, with pieces modelled on boundaryless models, and let $`g j` be a
smooth fibre metric on the normal bundle of $`i j`. Suppose that the negative normal spaces relative
to $`g j` have continuous local frames indexed by a finite type $`\kappa j`, so that they form the
negative normal bundle $`\nu^- j` of rank $`|\kappa j|`, the index of the piece. Let
$`a : \mathbb{Z} \to \mathbb{R}` be monotone, let $`a(q) < c < a(q + 1)` be such that the band
$`f^{-1}[a q, a (q + 1)]` is compact and every critical point of {lean}`f` in it lies on the level
{lean}`c`, and let {lean}`K` be a commutative ring, for instance $`\mathbb{Z}`. The manifolds, the
frame index types and the ring lie in one universe.

Then on the first page of the spectral sequence of the filtration $`q \mapsto \{f \le a(q)\}` with
coefficients in {lean}`K`, the object at $`(p, q)` with $`p + q = -n` is the coproduct, over the
pieces on the level {lean}`c` of index $`|\kappa j| \le n`, of the homologies
$`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K)` with coefficients in the orientation local systems
$`o(\nu^- j)`. No orientation of the bundles $`\nu^- j` is assumed. -/
theorem nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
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
    (K : Type u) [CommRing K] (pq : ℤ × ℤ) (hq : pq.2 = q) (n : ℕ)
    (hpq : pq.1 + pq.2 = -n) :
    -- The pieces on the level `c` are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ And.left
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 2).X pq ≅
      ∐ fun j : {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} ↦
        twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
          (n - Fintype.card (κ j))) := by
  subst hq
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology hn hc.1 hc.2
    hcompact hcrit hdim g hV K n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-! ### Convergence over any ring -/

section CriticalBandCut

variable [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
  (h : IsMorseBottFamily i f)
  (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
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
  (K : Type u) [CommRing K] {a : ℤ → ℝ}

/-- *The first page of a critical-band cut over any ring.* Let the family $`i j : S j \to M` exhibit
{lean}`f` as a Morse–Bott function on a Hausdorff second-countable boundaryless manifold, with
pieces modelled on boundaryless models, let $`g j` be smooth fibre metrics on the normal bundles of
the pieces, and let the negative normal spaces relative to $`g j` have continuous local frames
indexed by a finite type $`\kappa j`, so that they form the negative normal bundle $`\nu^- j` of
rank $`|\kappa j|`. Let {lean}`K` be a commutative ring and $`a : \mathbb{Z} \to \mathbb{R}` a
critical-band cut of {lean}`f`. Then on the first page of the spectral sequence of the filtration
$`q \mapsto \{f \le a(q)\}` with coefficients in {lean}`K`, the object at $`(p, q)` with
$`p + q = -n` is the coproduct of the twisted homologies
$`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K)` over the pieces with values in $`(a(q), a(q + 1)]`
of index at most {lean}`n`. -/
theorem
    nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut
    (ha : IsCriticalBandCut I f a) (pq : ℤ × ℤ) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
        Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc (ha.isCriticalBand pq.2).isCompact
        fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq ≅
      (∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
          Fintype.card (κ j) ≤ n} ↦
        twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
          (n - Fintype.card (κ j)))) := by
  obtain ⟨e⟩ :=
    nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand hn h hdim g
      hV K (ha.isCriticalBand pq.2) n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha.monotone) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-- *The homological first page of a critical band over any ring.* Let the family $`i j : S j \to M`
exhibit {lean}`f` as a Morse–Bott function on a Hausdorff second-countable boundaryless manifold,
with pieces modelled on boundaryless models, let $`g j` be smooth fibre metrics on the normal
bundles of the pieces, and let the negative normal spaces relative to $`g j` have continuous local
frames indexed by a finite type $`\kappa j`, so that they form the negative normal bundle $`\nu^- j`
of rank $`|\kappa j|`. Let {lean}`K` be a commutative ring, $`a : \mathbb{Z} \to \mathbb{R}`
monotone and $`f^{-1}[a (p - 1), a p]` a critical band of {lean}`f`. Then in the homological
spectral sequence of the filtration $`p \mapsto \{f \le a(p)\}` with coefficients in {lean}`K`
({name}`TauCeti.filteredSpaceHomologicalSpectralSequence`), the object $`E^1_{p,q}` is the coproduct
of the twisted homologies $`H_{p + q - |\kappa j|}(S j; o(\nu^- j) \otimes K)` over the pieces with
values in $`(a(p - 1), a(p)]` of index at most $`p + q`. So the first index {lean}`p` is the
position of the band in the filtration, not the index of the pieces. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_sigma_twistedHomology
    (ha : Monotone a) {p : ℤ} (hband : IsCriticalBand I f (a (p - 1)) (a p)) (q : ℤ) (n : ℕ)
    (hpq : p + q = n) :
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a (p - 1)) (a p)) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc hband.isCompact fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 1).X (p, q) ≅
      (∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a (p - 1)) (a p)) ∧ Fintype.card (κ j) ≤ n} ↦
        twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
          (n - Fintype.card (κ j)))) := by
  obtain ⟨e⟩ :=
    nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand hn h hdim g
      hV K hband n
  exact ⟨filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M)
    (ModuleCat.of K K) ((sublevel_mono f).comp ha) p q (p - 1) p rfl rfl n hpq ≪≫ e⟩

open Abelian in
/-- *The graded homology of a Morse–Bott function over any ring.* Let the family $`i j : S j \to M`
exhibit {lean}`f` as a Morse–Bott function on a Hausdorff second-countable boundaryless manifold,
with pieces modelled on boundaryless models, let $`g j` be smooth fibre metrics on the normal
bundles of the pieces, and let the negative normal spaces relative to $`g j` have continuous local
frames indexed by a finite type $`\kappa j`, so that they form the negative normal bundle $`\nu^- j`
of rank $`|\kappa j|`, the index of the piece. Let {lean}`K` be a commutative ring, for instance
$`\mathbb{Z}`, and let $`a : \mathbb{Z} \to \mathbb{R}` be a critical-band cut of {lean}`f`. Filter
$`H_n(M; K)` by the images $`F_q H_n` of the homology of the sublevels $`\{f \le a(q)\}`. Then each
graded piece $`F_{q+1} H_n / F_q H_n` is a subquotient of the coproduct of the twisted homologies
$`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K)` over the pieces with values in $`(a(q), a(q + 1)]`
of index at most {lean}`n`. No orientation of the bundles $`\nu^- j` is assumed. The graded piece is
written as the cokernel of the inclusion $`F_q H_n \longrightarrow F_{q+1} H_n` of the filtration of
the abutment of the spectral sequence, which is $`H_n(M)` in total degree $`p + q = -n`
({name}`TauCeti.chainFiltrationAbutmentIso`). When {lean}`a` starts below and ends above all values
of {lean}`f`, the filtration runs from $`0` to $`H_n(M; K)`
({name}`CochainComplex.isZero_filtrationAbutmentFiltration` and
{name}`CochainComplex.isIso_filtrationAbutmentFiltrationι`). -/
theorem nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap
    (ha : IsCriticalBandCut I f a) (pq : ℤ × ℤ) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
        Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc (ha.isCriticalBand pq.2).isCompact
        fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (SubquotientPresentation (C := ModuleCat.{u} K)
      (∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
          Fintype.card (κ j) ≤ n} ↦
        twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
          (n - Fintype.card (κ j)))
      (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)))) := by
  obtain ⟨e₂⟩ :=
    nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut
      hn h hdim g hV K ha pq n hpq
  -- The graded piece is a subquotient of the first page.
  obtain ⟨P⟩ :=
    SpectralObject.nonempty_subquotientPresentation_page_two_X_cokernel_abutmentFiltrationMap
      (filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)) pq
  exact ⟨((SubquotientPresentation.refl _).mapIso e₂.symm).trans P⟩

/-! #### Lacunary degeneration over any ring -/

section Lacunary

variable (hlac : ∀ n : ℕ,
  (∀ j, Fintype.card (κ j) ≤ n →
    IsZero (twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
      (n - Fintype.card (κ j)))) ∨
  ∀ j, Fintype.card (κ j) ≤ n + 1 →
    IsZero (twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
      (n + 1 - Fintype.card (κ j))))

include hV hlac

/-- If in each total degree $`n` either every piece of index at most $`n` or every piece of index at
most $`n + 1` has vanishing twisted homology in the complementary degree, then of two positions of
the first page whose total degrees differ by one, at least one carries the zero object. -/
private theorem isZero_or_isZero_page_two_X_twistedHomology (ha : IsCriticalBandCut I f a)
    {pq pq' : ℤ × ℤ} (hdeg : pq.1 + pq.2 + 1 = pq'.1 + pq'.2) :
    IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq) ∨
      IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq') := by
  rcases lt_or_ge 0 (pq'.1 + pq'.2) with hpos | hle
  · exact Or.inr (isZero_filteredSpaceSpectralSequence_page_two_X _ _ pq' hpos)
  obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hle
  obtain ⟨c, hc, hcrit⟩ := (ha.isCriticalBand pq.2).exists_mem_Ioo_forall_eq
  obtain ⟨c', hc', hcrit'⟩ := (ha.isCriticalBand pq'.2).exists_mem_Ioo_forall_eq
  -- The two positions have total degrees `-(m + 1)` and `-m`; each is the coproduct of the
  -- twisted homologies of the pieces on its critical level in the complementary degrees.
  obtain ⟨e⟩ := h.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology hn
    ha.monotone hc (ha.isCriticalBand pq.2).isCompact hcrit hdim g hV K pq rfl (m + 1)
    (by push_cast; lia)
  obtain ⟨e'⟩ := h.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology hn
    ha.monotone hc' (ha.isCriticalBand pq'.2).isCompact hcrit' hdim g hV K pq' rfl m hm
  have : Finite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ m + 1} :=
    h.finite_subtype_of_forall_apply_eq (ha.isCriticalBand pq.2).isCompact (Ioo_subset_Icc_self hc)
      fun _ ↦ And.left
  have : Finite {j // (∀ s, f (i j s) = c') ∧ Fintype.card (κ j) ≤ m} :=
    h.finite_subtype_of_forall_apply_eq (ha.isCriticalBand pq'.2).isCompact
      (Ioo_subset_Icc_self hc') fun _ ↦ And.left
  rcases hlac m with hz | hz
  · refine Or.inr (IsZero.of_iso ?_ e')
    exact (IsZero.iff_id_eq_zero _).2
      (Sigma.hom_ext _ _ fun j ↦ (hz j.val j.property.2).eq_of_src _ _)
  · refine Or.inl (IsZero.of_iso ?_ e)
    exact (IsZero.iff_id_eq_zero _).2
      (Sigma.hom_ext _ _ fun j ↦ (hz j.val j.property.2).eq_of_src _ _)

/-- *Lacunary degeneration over any ring.* Let the family $`i j : S j \to M` exhibit {lean}`f` as a
Morse–Bott function on a Hausdorff second-countable boundaryless manifold, with pieces modelled on
boundaryless models, let $`g j` be smooth fibre metrics on the normal bundles of the pieces, and let
the negative normal spaces relative to $`g j` have continuous local frames indexed by a finite type
$`\kappa j`, so that they form the negative normal bundle $`\nu^- j` of rank $`|\kappa j|`, the
index of the piece. Let {lean}`K` be a commutative ring, for instance $`\mathbb{Z}`, and let
$`a : \mathbb{Z} \to \mathbb{R}` be a critical-band cut of {lean}`f`. Suppose that for every $`n`,
either $`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K) = 0` for every piece of index at most $`n`,
or $`H_{n + 1 - |\kappa j|}(S j; o(\nu^- j) \otimes K) = 0` for every piece of index at most
$`n + 1`. Then every differential on every page of the spectral sequence of the filtration
$`q \mapsto \{f \le a(q)\}` with coefficients in {lean}`K` vanishes. -/
theorem filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero
    (ha : IsCriticalBandCut I f a) (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ) :
    ((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha.monotone)).page r).d pq pq' = 0 :=
  SpectralSequence.page_d_eq_zero_of_isZero_or_isZero _
    (fun _ _ ↦ h.isZero_or_isZero_page_two_X_twistedHomology hn hdim g hV K hlac ha) r hr pq pq'

/-- *The graded homology of a lacunary Morse–Bott function over any ring.* Let the family
$`i j : S j \to M` exhibit {lean}`f` as a Morse–Bott function on a Hausdorff second-countable
boundaryless manifold, with pieces modelled on boundaryless models, let $`g j` be smooth fibre
metrics on the normal bundles of the pieces, and let the negative normal spaces relative to $`g j`
have continuous local frames indexed by a finite type $`\kappa j`, so that they form the negative
normal bundle $`\nu^- j` of rank $`|\kappa j|`, the index of the piece. Let {lean}`K` be a
commutative ring, for instance $`\mathbb{Z}`, and let $`a : \mathbb{Z} \to \mathbb{R}` be a
critical-band cut of {lean}`f` starting below and ending above all values of {lean}`f`; then
{lean}`M` is compact. Filter $`H_n(M; K)` by the images $`F_q H_n` of the homology of the sublevels
$`\{f \le a(q)\}`. Suppose that for every {lean}`n`, either
$`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K) = 0` for every piece of index at most {lean}`n`, or
$`H_{n + 1 - |\kappa j|}(S j; o(\nu^- j) \otimes K) = 0` for every piece of index at most $`n + 1`.
Then the graded piece $`F_{q+1} H_n / F_q H_n` is the coproduct of the twisted homologies
$`H_{n - |\kappa j|}(S j; o(\nu^- j) \otimes K)` over the pieces with values in $`(a(q), a(q + 1)]`
of index at most {lean}`n`. No orientation of the bundles $`\nu^- j` is assumed. The graded piece is
written as the cokernel of the inclusion $`F_q H_n \longrightarrow F_{q+1} H_n` of the filtration of
the abutment of the spectral sequence, which is $`H_n(M)` in total degree $`p + q = -n`
({name}`TauCeti.chainFiltrationAbutmentIso`). -/
theorem nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero
    (ha : IsCriticalBandCut I f a) {q₀ q₁ : ℤ} (hq₀ : ∀ x, a q₀ < f x) (hq₁ : ∀ x, f x ≤ a q₁)
    (pq : ℤ × ℤ) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
        Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc (ha.isCriticalBand pq.2).isCompact
        fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) ≅
      ∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
          Fintype.card (κ j) ≤ n} ↦
        twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j)
          (n - Fintype.card (κ j))) := by
  obtain ⟨e₂⟩ :=
    nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut
      hn h hdim g hV K ha pq n hpq
  obtain ⟨e⟩ := nonempty_cokernel_abutmentFiltrationMap_iso_page_two_X_of_isZero_or_isZero
    (Y := TopCat.of M) (ModuleCat.of K K) ((sublevel_mono f).comp ha.monotone)
    (eq_empty_of_forall_notMem fun x hx ↦ (hq₀ x).not_ge hx) (eq_univ_of_forall hq₁)
    (fun _ hpq' ↦ hpq'.elim (h.isZero_or_isZero_page_two_X_twistedHomology hn hdim g hV K hlac ha)
      fun h' ↦ (h.isZero_or_isZero_page_two_X_twistedHomology hn hdim g hV K hlac ha h').symm)
  exact ⟨e ≪≫ e₂⟩

end Lacunary

end CriticalBandCut

end IsMorseBottFamily

end TwistedHomology

end TauCeti
