/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Morse.Cell.Adjunction
public import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.CWComplex.Classical.Skeleton.CellMap
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Topology.Homotopy.Extension.Pushout
import scripts.DocRoles

set_option doc.verso true

/-!
# The CW model of a manifold with a Morse function

Let $`f` be a Morse function on a compact boundaryless manifold $`M`. Then $`M` is homotopy
equivalent to a finite CW complex whose $`\lambda`-cells are labelled by the critical points of $`f`
of index $`\lambda` ({forward}`TauCeti.IsMorse.exists_finite_cwComplex_homotopyEquiv`). In
particular every compact smooth boundaryless manifold, which carries a Morse function by
{name}`TauCeti.exists_isMorse`, has finite CW type ({forward}`TauCeti.FiniteCWType.of_isManifold`),
so its integral homology is finitely generated
({forward}`TauCeti.finite_singularHomology_int_of_isManifold`).

The model is built one critical level at a time, along the sublevels $`M_a = \{f \le a\}`. Across a
compact band without critical points the sublevel keeps its homotopy type
({name}`TauCeti.exists_sublevelHomotopyEquiv`). Across a critical value $`c`, for small
$`\varepsilon > 0` the sublevel $`M_{c+\varepsilon}` is homotopy equivalent to $`M_{c-\varepsilon}`
with one $`\lambda`-disc attached at each critical point of index $`\lambda` on the level
({name}`TauCeti.IsMorse.exists_morseCellAttachment_deformation`). If $`W` is a CW complex homotopy
equivalent to $`M_{c-\varepsilon}`, the attaching maps can be moved into the skeleta of $`W` by
cellular approximation, and attaching the discs to $`W` along them gives a CW complex homotopy
equivalent to $`M_{c+\varepsilon}`, with the cells of $`W` and one new $`\lambda`-cell for each
critical point ({name}`ContinuousMap.HomotopyEquiv.exists_homotopyEquiv_sigmaDiskAdjunction`). This
equivalence is the given one on $`W`, and the equivalence of the attachment with
$`M_{c+\varepsilon}` is the inclusion on $`M_{c-\varepsilon}`, so the new model contains the old one
as a subcomplex and its homotopy equivalence extends the old one.

So when $`a \le b` are regular values with compact band $`f^{-1}[a, b]`, every CW model
$`h : W \simeq_{h} M_a` extends to a CW model $`h' : W' \simeq_{h} M_b`: there is a closed embedding
$`\iota : W \to W'` whose image has the homotopy extension property, carrying the cells of $`W` to
cells of $`W'` with their characteristic maps, $`h' \circ \iota` is $`h` followed by the inclusion
$`M_a \subseteq M_b`, and the other $`\lambda`-cells of $`W'` correspond to the critical points of
index $`\lambda` with value in $`(a, b]`
({forward}`TauCeti.IsMorse.exists_cwComplex_extension_homotopyEquiv_sublevel`). Iterated along an
increasing sequence of regular values, this gives CW models of the sublevels, each a subcomplex of
the next along a closed cofibration, whose homotopy equivalences to the sublevels commute with the
inclusions. The inclusions of sublevels at regular values are closed cofibrations too
({name (scope := "TauCeti.Geometry.Manifold.Morse.Deformation.Cofibration")}`TauCeti.hasHomotopyExtensionProperty_range_sublevelInclusion_of_isRegularValue`),
which is what a tower of models along an exhaustion of $`M` by sublevels requires. For compact $`M`,
starting below the minimum of $`f`, where the sublevel is empty, and ending above its maximum, where
the sublevel is $`M`, gives the CW model of $`M`.

The same construction works for relative CW complexes: a CW model $`h : W \simeq_{h} M_a` relative
to a base $`D \subseteq W` extends to a CW model of $`M_b` relative to the image of $`D`
({forward}`TauCeti.IsMorse.exists_relCWComplex_extension_homotopyEquiv_sublevel`), since cellular
approximation moves the attaching maps into the relative skeleta of $`W`. Starting from $`M_a`
itself, a CW complex relative to itself with no cells, this gives the relative CW model of a regular
band: $`M_b` is homotopy equivalent, by a homotopy equivalence which is the inclusion on $`M_a`, to
$`M_a` with one $`\lambda`-cell attached for each critical point of index $`\lambda` with value in
$`(a, b]`, arranged as a CW complex relative to $`M_a`
({forward}`TauCeti.IsMorse.exists_relCWComplex_homotopyEquiv_sublevel`). No CW structure on $`M_a`
and no compactness of $`M` is needed.

The cell labelled by a critical point $`p` is not only counted by $`p`: it is attached at $`p`. The
new disc of $`p` is attached to $`W` along a map $`b(p)` with $`h \circ b p` homotopic to the
attaching map $`w \mapsto \psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` of a normalized Morse chart
$`\psi` at $`p`, followed by a retraction of the critical-free band below it. Followed by the
inclusion of sublevels, that retraction is homotopic to the identity
({name}`TauCeti.homotopicRel_sublevel_retraction`). So in the models of the three theorems
{forward}`TauCeti.IsMorse.exists_relCWComplex_extension_homotopyEquiv_sublevel`,
{forward}`TauCeti.IsMorse.exists_cwComplex_extension_homotopyEquiv_sublevel` and
{forward}`TauCeti.IsMorse.exists_finite_cwComplex_extension_homotopyEquiv_sublevel`, of
{forward}`TauCeti.IsMorse.exists_relCWComplex_homotopyEquiv_sublevel` and of
{forward}`TauCeti.IsMorse.exists_finite_cwComplex_homotopyEquiv`, the homotopy equivalence carries
the boundary sphere of the cell of $`p` into $`\{f \le f(p) - \varepsilon\}` by a map homotopic
there to the attaching map of a Morse chart at $`p`: the cell is a Morse cell at $`p`
({forward}`TauCeti.IsMorseCell`), and its attaching map is the one of Milnor's handle theorem up to
homotopy.

## Main definitions

* {forward}`TauCeti.IsMorseCell`: a cell of a CW model is a Morse cell at a critical point $`p`,
  attached up to homotopy along the attaching map of a Morse chart at $`p`.

## Main results

* {forward}`TauCeti.IsMorse.exists_relCWComplex_extension_homotopyEquiv_sublevel`: a relative CW
  model of $`M_a` extends to a relative CW model of $`M_b` along a closed cofibration, with one new
  $`\lambda`-cell for each critical point of index $`\lambda` with value in $`(a, b]`, a Morse cell
  at that critical point.
* {forward}`TauCeti.IsMorse.exists_relCWComplex_homotopyEquiv_sublevel`: *the relative CW model of a
  regular band.* $`M_b` is homotopy equivalent to a CW complex relative to a copy of $`M_a`, with
  one $`\lambda`-cell for each critical point of index $`\lambda` with value in $`(a, b]`.
* {forward}`TauCeti.IsMorse.exists_cwComplex_extension_homotopyEquiv_sublevel`: a CW model of $`M_a`
  extends to a CW model of $`M_b` containing it as a subcomplex along a closed cofibration, with
  one new $`\lambda`-cell for each critical point of index $`\lambda` with value in $`(a, b]`.
* {forward}`TauCeti.IsMorse.exists_finite_cwComplex_extension_homotopyEquiv_sublevel`: the same,
  where a finite CW model of $`M_a` extends to a finite CW model of $`M_b`.
* {forward}`TauCeti.IsMorse.exists_cwComplex_homotopyEquiv_sublevel`: if $`M_a` has a finite CW
  model, then so does $`M_b`, with one more $`\lambda`-cell in the count for each critical point of
  index $`\lambda` with value in $`(a, b]`.
* {forward}`TauCeti.IsMorse.exists_finite_cwComplex_homotopyEquiv`: *the CW model of a compact
  manifold.* A compact boundaryless manifold with a Morse function $`f` is homotopy equivalent to a
  finite CW complex whose $`\lambda`-cells are in bijection with the critical points of $`f` of
  index $`\lambda`, the cell of each critical point being a Morse cell at it.
* {forward}`TauCeti.IsMorse.finiteCWType` and {forward}`TauCeti.FiniteCWType.of_isManifold`: compact
  boundaryless smooth manifolds have finite CW type.
* {forward}`TauCeti.finite_singularHomology_int_of_isManifold`,
  {forward}`TauCeti.addGroup_fg_singularHomology_of_isManifold`: the integral homology of a compact
  boundaryless manifold is finitely generated.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5 and its proof (Lemmas 3.6 and 3.7).
* R. L. Cohen, K. Iga and P. Norbury, _Topics in Morse Theory_, lecture notes, 2006,
  Theorem 5.7, for the relative CW model of a regular band.
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex CategoryTheory Limits
open scoped Manifold ContDiff ContinuousMap

universe u

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ}

variable (I f) in
/-- The cell {lean}`j` of a CW complex {lean}`W` relative to {lean}`D`, of dimension the Morse index
$`\lambda` of a point {lean}`p`, is carried by $`g : W \to M` to a *Morse cell* at {lean}`p`. That
is, for some $`\varepsilon > 0` there is a smooth chart $`\psi` centred at {lean}`p`, in which
$`f = f(p) - \sum_{i < \lambda} y_i^2 + \sum_{i \ge \lambda} y_i^2` and whose target contains the
closed ball of radius $`\sqrt{\varepsilon}`, such that {lean}`g` maps the boundary sphere of the
cell into the sublevel $`\{f \le f(p) - \varepsilon\}` by a map homotopic there to the attaching map
$`w \mapsto \psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` of the chart
({name}`OpenPartialHomeomorph.morseAttachingMap`). The map on the boundary sphere is {lean}`g`
composed with the attaching map of the cell ({name}`TauCeti.cellAttachingMap`).

Up to homotopy, attaching a cell along the attaching map of a chart at {lean}`p` is how the
sublevels of a Morse function change across the level of {lean}`p`
({name}`TauCeti.IsMorse.exists_homotopyEquiv_sigmaDiskAdjunctionSpace`), and the homotopy class of
the attaching map determines the attachment up to homotopy equivalence. -/
def IsMorseCell {W : Type u} [TopologicalSpace W] [T2Space W] {D : Set W}
    [RelCWComplex (univ : Set W) D]
    (g : W → M) (p : M) (j : cell (univ : Set W) (manifoldMorseIndex I f p)) : Prop :=
  ∃ ε, ∃ hε : 0 < ε,
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      p ∈ ψ.source ∧ ψ p = 0 ∧ ∃ (hball : Metric.closedBall 0 √ε ⊆ ψ.target)
        (hψ : ∀ y ∈ ψ.source,
          f y = f p + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ y i ^ 2),
        ∃ γ : C(TopCat.diskBoundary.{u} (manifoldMorseIndex I f p), {x | f x ≤ f p - ε}),
          γ.Homotopic (ψ.toOpenPartialHomeomorph.morseAttachingMap manifoldMorseIndex_le_finrank
            hε.le (inter_subset_left.trans hball) hψ).hom ∧
          ∀ s, (γ s : M) = g (cellAttachingMap j s)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Unfolding {name}`TauCeti.IsMorseCell`: the cell {lean}`j` is a Morse cell at {lean}`p` for
{lean}`g` if and only if, for some $`\varepsilon > 0` and some normalized Morse chart $`\psi`
centred at {lean}`p` whose target contains the closed ball of radius $`\sqrt{\varepsilon}`, the map
{lean}`g` carries the attaching map of {lean}`j` into $`\{f \le f(p) - \varepsilon\}` by a map
homotopic there to the attaching map of $`\psi`. -/
theorem isMorseCell_iff {W : Type u} [TopologicalSpace W] [T2Space W] {D : Set W}
    [RelCWComplex (univ : Set W) D] {g : W → M} {p : M}
    {j : cell (univ : Set W) (manifoldMorseIndex I f p)} :
    IsMorseCell I f g p j ↔ ∃ ε, ∃ hε : 0 < ε,
      ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        p ∈ ψ.source ∧ ψ p = 0 ∧ ∃ (hball : Metric.closedBall 0 √ε ⊆ ψ.target)
          (hψ : ∀ y ∈ ψ.source,
            f y = f p + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ y i ^ 2),
          ∃ γ : C(TopCat.diskBoundary.{u} (manifoldMorseIndex I f p), {x | f x ≤ f p - ε}),
            γ.Homotopic (ψ.toOpenPartialHomeomorph.morseAttachingMap manifoldMorseIndex_le_finrank
              hε.le (inter_subset_left.trans hball) hψ).hom ∧
            ∀ s, (γ s : M) = g (cellAttachingMap j s) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Being a Morse cell depends only on the composite of {lean}`g` with the characteristic map of the
cell: if {lean}`g'` carries the characteristic map of {lean}`j'` as {lean}`g` carries that of
{lean}`j`, and {lean}`j` is a Morse cell at {lean}`p` for {lean}`g`, then so is {lean}`j'` for
{lean}`g'`. -/
theorem IsMorseCell.of_map_eq {W W' : Type u} [TopologicalSpace W] [TopologicalSpace W']
    [T2Space W] [T2Space W']
    {D : Set W} {D' : Set W'} [RelCWComplex (univ : Set W) D] [RelCWComplex (univ : Set W') D']
    {g : W → M} {g' : W' → M} {p : M} {j : cell (univ : Set W) (manifoldMorseIndex I f p)}
    {j' : cell (univ : Set W') (manifoldMorseIndex I f p)} (hj : IsMorseCell I f g p j)
    (hmap : ∀ x, g' (map _ j' x) = g (map _ j x)) : IsMorseCell I f g' p j' := by
  obtain ⟨ε, hε, ψ, hpψ, hψp, hball, hψ, γ, hγ, hγs⟩ := hj
  refine ⟨ε, hε, ψ, hpψ, hψp, hball, hψ, γ, hγ, fun s ↦ (hγs s).trans ?_⟩
  rw [coe_cellAttachingMap_apply, coe_cellAttachingMap_apply, hmap]

/-- *Crossing a critical level by an adjunction space.* If the band
$`f^{-1}[c - \delta, c + \delta]` of a Morse function is compact, then for some
$`0 < \varepsilon \le \delta` the sublevel $`M_{c+\varepsilon}` is homotopy equivalent to the space
obtained from $`M_{c-\varepsilon}` by attaching one $`\lambda`-disc for each critical point of index
$`\lambda` on the level {lean}`c`, by a homotopy equivalence which is the inclusion on
$`M_{c-\varepsilon}`, and these are the only critical points with values in
$`[c - \varepsilon, c + \varepsilon]`. Each disc is attached along a map which, followed by an
inclusion $`M_{c-\varepsilon} \subseteq M_{c-\varepsilon'}`, is homotopic to the attaching map of a
Morse chart at its critical point. -/
private theorem IsMorse.exists_homotopyEquiv_sigmaDiskAdjunction (hf : IsMorse I f) {c δ : ℝ}
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} ∧
      ∃ a : ∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}),
          C(TopCat.diskBoundary.{u} (manifoldMorseIndex I f p), {x | f x ≤ c - ε}),
        (∀ p : ↥(criticalPoints I f ∩ f ⁻¹' {c}),
          ∃ ε', ∃ hε' : 0 < ε', ∃ hεε' : c - ε ≤ c - ε',
          ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
            ↑p ∈ ψ.source ∧ ψ p = 0 ∧ ∃ (hball : Metric.closedBall 0 √ε' ⊆ ψ.target)
              (hψ : ∀ y ∈ ψ.source,
                f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ y i ^ 2),
              ((sublevelInclusion f (c - ε) (c - ε') hεε').comp (a p)).Homotopic
                (ψ.toOpenPartialHomeomorph.morseAttachingMap manifoldMorseIndex_le_finrank hε'.le
                  (inter_subset_left.trans hball) hψ).hom) ∧
        letI := sigmaDiskRelCWComplex fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
          manifoldMorseIndex I f p
        ∃ e : relCWAdjunctionSpace (univ.sigma fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
            (univ : Set (TopCat.disk.{u} (manifoldMorseIndex I f p)))) (sigmaDiskAttachingMap a) ≃ₕ
              {x | f x ≤ c + ε},
          ∀ z, (e (pushout.inr (relCWBaseInclusion
            (univ.sigma fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
              (univ : Set (TopCat.disk.{u} (manifoldMorseIndex I f p)))))
              (TopCat.ofHom (sigmaDiskAttachingMap a)) z) : M) = z := by
  -- Shrink the band so that its only critical points lie on the level `c`, and cross it.
  obtain ⟨ε, hε, hεδ, hsub⟩ := hf.exists_criticalPoints_inter_preimage_Icc_subset hδ hcompact
  have hcompact' : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc (by linarith) (by linarith)))
  obtain ⟨ε', hε', hεε', -, ψ, -, hψp, hball, hψ, r, hr, h⟩ :=
    hf.exists_homotopyEquiv_sigmaDiskAdjunctionSpace (a := c - ε) (b := c + ε) (by linarith)
      (by linarith) hcompact' fun x hx hfx ↦ hsub ⟨hx, hfx⟩
  -- The band `f⁻¹[c - ε, c - ε']` has no critical points, so the retraction `r` of `M_{c-ε'}` onto
  -- `M_{c-ε}` is homotopic to the identity of `M_{c-ε'}`.
  have hreg (x : M) (h₁ : c - ε ≤ f x) (h₂ : f x ≤ c - ε') : mfderiv I 𝓘(ℝ) f x ≠ 0 := fun hx ↦ by
    have : f x = c := hsub ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hx, h₁, by linarith⟩
    linarith
  have hband : IsCompact (f ⁻¹' Icc (c - ε) (c - ε')) :=
    hcompact'.of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc le_rfl (by linarith)))
  obtain ⟨r₀, hr₀, ⟨H⟩⟩ := exists_sublevelDeformation hf.contMDiff hεε' hband hreg
  have hr₁ (x : {x | f x ≤ c - ε}) : r (sublevelInclusion f _ _ hεε' x) = x := by
    refine Subtype.ext ((hr _ ?_).trans (coe_sublevelInclusion_apply f hεε' x))
    rw [coe_sublevelInclusion_apply]
    exact x.property
  have hr' : ((sublevelInclusion f (c - ε) (c - ε') hεε').comp r).Homotopic (.id _) :=
    ((ContinuousMap.Homotopic.refl _).comp (homotopicRel_sublevel_retraction hf.contMDiff hεε'
      hband hreg hr₁ hr₀).homotopic).trans (ContinuousMap.HomotopicRel.homotopic ⟨H⟩)
  refine ⟨ε, hε, hεδ, hsub, _, fun p ↦ ⟨ε', hε', hεε', ψ p, (hψp p).1, (hψp p).2, hball p, hψ p,
    ?_⟩, h⟩
  rw [← ContinuousMap.comp_assoc]
  simpa using hr'.comp (ContinuousMap.Homotopic.refl _)

variable (I f) in
/-- Every relative CW model $`h : W \simeq_{h} M_s` of the sublevel $`M_s = \{f \le s\}`, a CW
complex $`W` relative to a base $`D`, extends to a relative CW model $`h' : W' \simeq_{h} M_t`
relative to the image of $`D`: $`W` is embedded in $`W'` along a closed embedding $`\iota` whose
image has the homotopy extension property, $`h'` restricts to $`h` on $`W`, and in each dimension
$`m` the cells of $`W'` are those of $`W` together with one cell for each critical point of index
$`m` with value in $`(s, t]`, a Morse cell at that critical point for $`h'`. -/
private def CWModelExtends (s t : ℝ) (_ : s ≤ t) : Prop :=
  ∀ (W : Type u) [TopologicalSpace W] [T2Space W] (D : Set W) [RelCWComplex (univ : Set W) D]
    (h : W ≃ₕ {x | f x ≤ s}),
      ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (ι : C(W, W')) (D' : Set W')
        (_ : RelCWComplex (univ : Set W') D') (h' : W' ≃ₕ {x | f x ≤ t}),
        D' = ι '' D ∧ IsClosedEmbedding ι ∧ HasHomotopyExtensionProperty (range ι) ∧
        (∀ w, (h' (ι w) : M) = h w) ∧
        ∃ e : ∀ m, cell (univ : Set W') m ≃ cell (univ : Set W) m ⊕
            ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc s t | manifoldMorseIndex I f x = m},
          (∀ m j x, map m ((e m).symm (.inl j)) x = ι (map m j x)) ∧
          ∀ p (hp : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc s t),
            IsMorseCell I f (fun w ↦ (h' w : M)) p ((e _).symm (.inr ⟨p, hp, rfl⟩))

/-- Across a compact band without critical points, the CW model is unchanged. -/
private theorem cwModelExtends_of_forall_notMem (hf : IsMorse I f) {s t : ℝ} (hst : s ≤ t)
    (hcompact : IsCompact (f ⁻¹' Icc s t)) (hcrit : ∀ x ∈ criticalPoints I f, f x ∉ Icc s t) :
    CWModelExtends I f s t hst := by
  intro W _ _ D _ h
  obtain ⟨e', he'⟩ := exists_sublevelHomotopyEquiv hf.contMDiff hst hcompact
    fun x hsx hxt hx ↦ hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) ⟨hsx, hxt⟩
  have (m : ℕ) : IsEmpty
      ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc s t | manifoldMorseIndex I f x = m} :=
    ⟨fun x ↦ hcrit x x.property.1.1 (Ioc_subset_Icc_self x.property.1.2)⟩
  refine ⟨W, _, ‹_›, .id W, D, ‹_›, h.trans e', (image_id D).symm, .id, ?_,
    fun w ↦ he' (h w), fun m ↦ (Equiv.sumEmpty _ _).symm, fun m j x ↦ rfl,
    fun p hp ↦ (hcrit p hp.1 (Ioc_subset_Icc_self hp.2)).elim⟩
  rw [ContinuousMap.coe_id, range_id]
  exact isClopen_univ.hasHomotopyExtensionProperty

/-- Across one critical level, the CW model gains one $`\lambda`-cell for each critical point of
index $`\lambda` on the level, a Morse cell at that critical point. -/
private theorem IsMorse.exists_cwModelExtends_level (hf : IsMorse I f) {c δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧ CWModelExtends I f (c - ε) (c + ε) (by linarith) := by
  obtain ⟨ε, hε, hεδ, hsub, a, ha, e, he⟩ := hf.exists_homotopyEquiv_sigmaDiskAdjunction hδ hcompact
  refine ⟨ε, hε, hεδ, fun W _ _ D _ h ↦ ?_⟩
  let := sigmaDiskRelCWComplex fun p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
    manifoldMorseIndex I f p
  -- Attach the discs to `W` along attaching maps moved into its skeleta.
  obtain ⟨b, hb, hba, Ψ, hΨ⟩ := h.exists_homotopyEquiv_sigmaDiskAdjunction a
  let := sigmaDiskAdjunctionRelCWComplex _ b hb
  -- The critical points with values in `(c - ε, c + ε]` lie on the level `c`.
  have hmem {x : M} (hx : x ∈ criticalPoints I f ∩ f ⁻¹' Ioc (c - ε) (c + ε)) :
      x ∈ criticalPoints I f ∩ f ⁻¹' {c} :=
    ⟨hx.1, hsub ⟨hx.1, hx.2.1.le, hx.2.2⟩⟩
  -- The new `m`-cells are the critical points of index `m` on the level `c`, which are those with
  -- values in `(c - ε, c + ε]`.
  let T (m : ℕ) : {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f p = m} ≃
      ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc (c - ε) (c + ε) | manifoldMorseIndex I f x = m} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ criticalPoints I f ∩ f ⁻¹' {c})
      (manifoldMorseIndex I f · = m)).trans <| Equiv.subtypeEquivRight fun x ↦ by
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioc, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hx, rfl⟩, hi⟩
          exact ⟨⟨hx, by linarith, by linarith⟩, hi⟩
        · rintro ⟨hx, hi⟩
          exact ⟨hmem hx, hi⟩
  refine ⟨_, _, inferInstance, (pushout.inr _ (TopCat.ofHom (sigmaDiskAttachingMap b))).hom, _,
    sigmaDiskAdjunctionRelCWComplex _ b hb, Ψ.trans e, rfl,
    isClosedEmbedding_pushout_inr_relCWBaseInclusion _,
    (IsPushout.of_hasPushout _ _).hasHomotopyExtensionProperty_range_inr
      (isEmbedding_relCWBaseInclusion _) (hasHomotopyExtensionProperty_range_relCWBaseInclusion _),
    fun w ↦ ?_,
    fun m ↦ (sigmaDiskAdjunctionRelCWComplexCellEquiv _ b hb m).trans
      (Equiv.sumCongr (.refl _) (T m)), fun m j x ↦ ?_, fun p hp ↦ ?_⟩
  · rw [ContinuousMap.HomotopyEquiv.trans_apply, hΨ, he]
  · simp
  -- The new cell of `p` is the cell of the disc of `q`, attached along `b q`, and `h ∘ b q` is
  -- homotopic to the attaching map of a Morse chart at `p`.
  set q : ↥(criticalPoints I f ∩ f ⁻¹' {c}) := ⟨p, hmem hp⟩
  have hT : (T (manifoldMorseIndex I f p)).symm ⟨p, hp, rfl⟩ = ⟨q, rfl⟩ :=
    (Equiv.symm_apply_eq _).2 (by ext; simp [T, q])
  obtain ⟨ε', hε', hεε', ψ, hpψ, hψp, hball, hψ, hα⟩ := ha q
  obtain rfl : f p = c := (hmem hp).2
  refine ⟨ε', hε', ψ, hpψ, hψp, hball, hψ,
    (sublevelInclusion f _ _ hεε').comp (h.toFun.comp (b q)),
    ((ContinuousMap.Homotopic.refl _).comp (hba q)).trans hα, fun s ↦ ?_⟩
  have hj : ((sigmaDiskAdjunctionRelCWComplexCellEquiv _ b hb _).trans
      (Equiv.sumCongr (.refl _) (T _))).symm (.inr ⟨p, hp, rfl⟩) =
      (sigmaDiskAdjunctionRelCWComplexCellEquiv _ b hb (manifoldMorseIndex I f p)).symm
        (.inr ⟨q, rfl⟩) := by simp [hT]
  rw [hj, coe_cellAttachingMap_apply,
    sigmaDiskAdjunctionRelCWComplex_map_inr_diskBoundaryInclusion _ b hb q s]
  simp [hΨ, he]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The CW models compose along $`s \le m \le t`. -/
private theorem CWModelExtends.trans {s m t : ℝ} {hsm : s ≤ m} {hmt : m ≤ t}
    (h₁ : CWModelExtends I f s m hsm) (h₂ : CWModelExtends I f m t hmt) :
    CWModelExtends I f s t (hsm.trans hmt) := by
  classical
  intro W _ _ D _ h
  obtain ⟨W₁, _, _, ι₁, D₁, _, h₁', rfl, hι₁, hA₁, hh₁, e₁, he₁, hc₁⟩ := h₁ W D h
  obtain ⟨W₂, _, _, ι₂, D₂, _, h₂', rfl, hι₂, hA₂, hh₂, e₂, he₂, hc₂⟩ := h₂ W₁ (ι₁ '' D) h₁'
  -- The critical points with values in `(s, t]` are those with values in `(s, m]` or `(m, t]`.
  let U (i : ℕ) :
      ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc s m | manifoldMorseIndex I f x = i} ⊕
        ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc m t | manifoldMorseIndex I f x = i} ≃
      ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc s t | manifoldMorseIndex I f x = i} :=
    (Equiv.Set.union (s := {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc s m | manifoldMorseIndex I f x = i})
      (t := {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc m t | manifoldMorseIndex I f x = i})
      (disjoint_left.2 fun x hx hx' ↦ (not_lt.2 hx.1.2.2) hx'.1.2.1)).symm.trans
      (Set.equivOfEq <| by
        ext x
        simp only [mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage,
          ← Ioc_union_Ioc_eq_Ioc hsm hmt]
        tauto)
  refine ⟨W₂, _, ‹_›, ι₂.comp ι₁, _, ‹_›, h₂', image_image ι₂ ι₁ D, hι₂.comp hι₁, ?_,
    fun w ↦ (hh₂ _).trans (hh₁ w),
    fun i ↦ (e₂ i).trans ((Equiv.sumCongr (e₁ i) (.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (.refl _) (U i)))), fun i j x ↦ ?_,
    fun p hp ↦ ?_⟩
  · rw [ContinuousMap.coe_comp, range_comp]
    exact hA₁.image_of_isEmbedding hι₂.isEmbedding hA₂
  · simp [he₁, he₂]
  -- A critical point with value in `(s, m]` labels a cell of `W₁`, carried along `ι₂`; one with
  -- value in `(m, t]` labels a new cell of `W₂`.
  rcases le_or_gt (f p) m with hpm | hpm
  · have hp₁ : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc s m := ⟨hp.1, hp.2.1, hpm⟩
    have hU : (U (manifoldMorseIndex I f p)).symm ⟨p, hp, rfl⟩ = .inl ⟨p, hp₁, rfl⟩ :=
      (Equiv.symm_apply_eq _).2 (by ext; simp [U])
    refine (hc₁ p hp₁).of_map_eq fun x ↦ ?_
    simp [hU, he₂, hh₂]
  · have hp₂ : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc m t := ⟨hp.1, hpm, hp.2.2⟩
    have hU : (U (manifoldMorseIndex I f p)).symm ⟨p, hp, rfl⟩ = .inr ⟨p, hp₂, rfl⟩ :=
      (Equiv.symm_apply_eq _).2 (by ext; simp [U])
    refine (hc₂ p hp₂).of_map_eq fun x ↦ ?_
    simp [hU]

/-- *Extending relative CW models of sublevels.* Let {lean}`f` be a Morse function and $`a \le b`
regular values of {lean}`f` with compact band $`f^{-1}[a, b]`, and let $`h : W \simeq_{h} M_a` be a
homotopy equivalence from a CW complex {lean}`W` relative to a base {lean}`D` to the sublevel
$`M_a = \{f \le a\}`. Then there are a space $`W'` which is a CW complex relative to the image $`D'`
of {lean}`D` under a closed embedding $`\iota : W \to W'` whose image has the homotopy extension
property, and a homotopy equivalence $`h' : W' \simeq_{h} M_b` extending {lean}`h`:
$`h' \circ \iota` is {lean}`h` followed by the inclusion $`M_a \subseteq M_b`. The cells of
{lean}`W` are cells of $`W'` along $`\iota`, with the same characteristic maps followed by $`\iota`,
and in each dimension $`m` the other $`m`-cells of $`W'` correspond to the critical points of index
$`m` with value in $`(a, b]`: the cell of such a critical point $`p` is a Morse cell at $`p` for
$`h'` ({name}`TauCeti.IsMorseCell`), attached up to homotopy along the attaching map of a Morse
chart at $`p`. -/
theorem IsMorse.exists_relCWComplex_extension_homotopyEquiv_sublevel (hf : IsMorse I f) {a b : ℝ}
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) (W : Type u) [TopologicalSpace W] [T2Space W] (D : Set W)
    [RelCWComplex (univ : Set W) D] (h : W ≃ₕ {x | f x ≤ a}) :
    ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (ι : C(W, W')) (D' : Set W')
      (_ : RelCWComplex (univ : Set W') D') (h' : W' ≃ₕ {x | f x ≤ b}),
      D' = ι '' D ∧ IsClosedEmbedding ι ∧ HasHomotopyExtensionProperty (range ι) ∧
      (∀ w, (h' (ι w) : M) = h w) ∧
      ∃ e : ∀ m, cell (univ : Set W') m ≃ cell (univ : Set W) m ⊕
          ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = m},
        (∀ m j x, map m ((e m).symm (.inl j)) x = ι (map m j x)) ∧
        ∀ p (hp : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b),
          IsMorseCell I f (fun w ↦ (h' w : M)) p ((e _).symm (.inr ⟨p, hp, rfl⟩)) :=
  hf.band_induction (P := CWModelExtends I f) hab hcompact ha hb
    (fun _ _ hst hcompact hcrit ↦ cwModelExtends_of_forall_notMem hf hst hcompact hcrit)
    (fun _ _ _ _ _ hδ hcompact ↦ hf.exists_cwModelExtends_level hδ hcompact)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) W D h

/-- *Extending CW models of sublevels.* Let {lean}`f` be a Morse function and $`a \le b` regular
values of {lean}`f` with compact band $`f^{-1}[a, b]`, and let $`h : W \simeq_{h} M_a` be a homotopy
equivalence from a CW complex {lean}`W` to the sublevel $`M_a = \{f \le a\}`. Then there are a CW
complex $`W'`, a closed embedding $`\iota : W \to W'` whose image has the homotopy extension
property, and a homotopy equivalence $`h' : W' \simeq_{h} M_b` extending {lean}`h`:
$`h' \circ \iota` is {lean}`h` followed by the inclusion $`M_a \subseteq M_b`. The cells of
{lean}`W` are cells of $`W'` along $`\iota`, with the same characteristic maps followed by $`\iota`,
and in each dimension $`m` the other $`m`-cells of $`W'` correspond to the critical points of index
$`m` with value in $`(a, b]`: the cell of such a critical point $`p` is a Morse cell at $`p` for
$`h'` ({name}`TauCeti.IsMorseCell`).
-/
theorem IsMorse.exists_cwComplex_extension_homotopyEquiv_sublevel (hf : IsMorse I f) {a b : ℝ}
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) (W : Type u) [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] (h : W ≃ₕ {x | f x ≤ a}) :
    ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (_ : CWComplex (univ : Set W'))
      (ι : C(W, W')) (h' : W' ≃ₕ {x | f x ≤ b}),
      IsClosedEmbedding ι ∧ HasHomotopyExtensionProperty (range ι) ∧
      (∀ w, (h' (ι w) : M) = h w) ∧
      ∃ e : ∀ m, cell (univ : Set W') m ≃ cell (univ : Set W) m ⊕
          ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = m},
        (∀ m j x, map m ((e m).symm (.inl j)) x = ι (map m j x)) ∧
        ∀ p (hp : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b),
          IsMorseCell I f (fun w ↦ (h' w : M)) p ((e _).symm (.inr ⟨p, hp, rfl⟩)) := by
  obtain ⟨W', _, _, ι, D', _, h', hD', hι, hA, hh, e, he, hc⟩ :=
    hf.exists_relCWComplex_extension_homotopyEquiv_sublevel hab hcompact ha hb W ∅ h
  -- The base of `W'` is the image of the empty base of `W`.
  rw [image_empty] at hD'
  subst hD'
  exact ⟨W', _, ‹_›, RelCWComplex.toCWComplex _, ι, h', hι, hA, hh, e, he, hc⟩

/-- *Extending finite CW models of sublevels.* Let {lean}`f` be a Morse function and $`a \le b`
regular values of {lean}`f` with compact band $`f^{-1}[a, b]`, and let $`h : W \simeq_{h} M_a` be a
homotopy equivalence from a finite CW complex {lean}`W` to the sublevel $`M_a = \{f \le a\}`. Then
the extension $`h' : W' \simeq_{h} M_b` of
{name}`TauCeti.IsMorse.exists_cwComplex_extension_homotopyEquiv_sublevel` can be taken with $`W'` a
finite CW complex: the compact band holds only finitely many critical points, so $`W'` has finitely
many new cells. -/
theorem IsMorse.exists_finite_cwComplex_extension_homotopyEquiv_sublevel (hf : IsMorse I f)
    {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) (W : Type u)
    [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)] [RelCWComplex.Finite (univ : Set W)]
    (h : W ≃ₕ {x | f x ≤ a}) :
    ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (_ : CWComplex (univ : Set W'))
      (ι : C(W, W')) (h' : W' ≃ₕ {x | f x ≤ b}),
      RelCWComplex.Finite (univ : Set W') ∧ IsClosedEmbedding ι ∧
      HasHomotopyExtensionProperty (range ι) ∧ (∀ w, (h' (ι w) : M) = h w) ∧
      ∃ e : ∀ m, cell (univ : Set W') m ≃ cell (univ : Set W) m ⊕
          ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = m},
        (∀ m j x, map m ((e m).symm (.inl j)) x = ι (map m j x)) ∧
        ∀ p (hp : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b),
          IsMorseCell I f (fun w ↦ (h' w : M)) p ((e _).symm (.inr ⟨p, hp, rfl⟩)) := by
  obtain ⟨W', _, _, _, ι, h', hι, hA, hh, e, he, hc⟩ :=
    hf.exists_cwComplex_extension_homotopyEquiv_sublevel hab hcompact ha hb W h
  -- Only finitely many critical points lie in the compact band.
  have hS : (criticalPoints I f ∩ f ⁻¹' Ioc a b).Finite :=
    (hf.finite_criticalPoints_inter hcompact).subset
      (inter_subset_inter_right _ (preimage_mono Ioc_subset_Icc_self))
  have := RelCWComplex.finite_cells_of_finite (C := (univ : Set W))
  have := finite_sigma_criticalPoints_inter hS
  exact ⟨W', _, ‹_›, ‹_›, ι, h', RelCWComplex.finite_of_finite_cells
    (.of_equiv _ ((Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight e).symm)),
    hι, hA, hh, e, he, hc⟩

/-- *The relative CW model of a regular band.* Let {lean}`f` be a Morse function and $`a \le b`
regular values of {lean}`f` with compact band $`f^{-1}[a, b]`. Then the sublevel
$`M_b = \{f \le b\}` is homotopy equivalent to a CW complex $`X` relative to a copy of
$`M_a = \{f \le a\}`, with one $`m`-cell for each critical point of index $`m` with value in
$`(a, b]`: there are a closed embedding $`j : M_a \to X`, a relative CW structure on $`X` with base
the image of $`j`, and a homotopy equivalence $`h : X \simeq_{h} M_b` such that $`h \circ j` is the
inclusion $`M_a \subseteq M_b`. The cell of a critical point $`p` is a Morse cell at $`p` for $`h`
({name}`TauCeti.IsMorseCell`), attached up to homotopy along the attaching map of a Morse chart at
$`p`. No CW structure on $`M_a` is needed. -/
theorem IsMorse.exists_relCWComplex_homotopyEquiv_sublevel (hf : IsMorse I f) {a b : ℝ}
    (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (j : C({x | f x ≤ a}, X))
      (_ : RelCWComplex (univ : Set X) (range j)) (h : X ≃ₕ {x | f x ≤ b}),
      IsClosedEmbedding j ∧ (∀ x, (h (j x) : M) = x) ∧
      ∃ e : ∀ m, cell (univ : Set X) m ≃
          ↥{x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = m},
        ∀ p (hp : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b),
          IsMorseCell I f (fun x ↦ (h x : M)) p ((e _).symm ⟨p, hp, rfl⟩) := by
  -- Start from `M_a`, a CW complex relative to itself with no cells.
  let := relCWComplexSelf (univ : Set {x | f x ≤ a}) isClosed_univ
  obtain ⟨X, _, _, j, D', _, h, hD', hj, -, hh, e, -, hc⟩ :=
    hf.exists_relCWComplex_extension_homotopyEquiv_sublevel hab hcompact ha hb {x | f x ≤ a}
      univ (.refl _)
  rw [image_univ] at hD'
  subst hD'
  exact ⟨X, _, ‹_›, j, ‹_›, h, hj, hh, fun m ↦ (e m).trans (Equiv.emptySum _ _), hc⟩

/-- *CW models of sublevels.* Let {lean}`f` be a Morse function and $`a \le b` regular values of
{lean}`f` with compact band $`f^{-1}[a, b]`. If {lean}`W` is a finite CW complex homotopy equivalent
to the sublevel $`M_a = \{f \le a\}`, then $`M_b` is homotopy equivalent to a finite CW complex
$`W'` whose number of $`m`-cells, in each dimension $`m`, is that of {lean}`W` plus the number of
critical points of index $`m` with value in $`(a, b]`. The model $`W'` can be chosen to contain
{lean}`W` as a subcomplex
({name}`TauCeti.IsMorse.exists_finite_cwComplex_extension_homotopyEquiv_sublevel`). -/
theorem IsMorse.exists_cwComplex_homotopyEquiv_sublevel (hf : IsMorse I f) {a b : ℝ} (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) (W : Type u) [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] [RelCWComplex.Finite (univ : Set W)] (e : W ≃ₕ {x | f x ≤ a}) :
    ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (_ : CWComplex (univ : Set W')),
      RelCWComplex.Finite (univ : Set W') ∧ Nonempty (W' ≃ₕ {x | f x ≤ b}) ∧
      ∀ m, ENat.card (cell (univ : Set W') m) = ENat.card (cell (univ : Set W) m) +
        {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = m}.encard := by
  obtain ⟨W', _, _, _, -, h', hfin, -, -, -, c, -⟩ :=
    hf.exists_finite_cwComplex_extension_homotopyEquiv_sublevel hab hcompact ha hb W e
  refine ⟨W', _, ‹_›, ‹_›, hfin, ⟨h'⟩, fun m ↦ ?_⟩
  rw [ENat.card_congr (c m), ENat.card_sum, ENat.card_coe_set_eq]

/-- *The CW model of a compact manifold.* A compact boundaryless manifold {lean}`M` carrying a Morse
function {lean}`f` is homotopy equivalent, by some $`h : W \simeq_{h} M`, to a finite CW complex
$`W` whose $`m`-cells are in bijection with the critical points of {lean}`f` of index $`m`. The cell
of a critical point $`p` is a Morse cell at $`p` for $`h` ({name}`TauCeti.IsMorseCell`): it is
attached, up to homotopy, along the attaching map of a Morse chart at $`p`. -/
theorem IsMorse.exists_finite_cwComplex_homotopyEquiv [CompactSpace M] (hf : IsMorse I f) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ ∃ h : W ≃ₕ M,
      ∃ e : ∀ m, cell (univ : Set W) m ≃ ↥{x ∈ criticalPoints I f | manifoldMorseIndex I f x = m},
        ∀ p (hp : p ∈ criticalPoints I f), IsMorseCell I f h p ((e _).symm ⟨p, hp, rfl⟩) := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hf'⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) hf.contMDiff.continuous
  -- Below the minimum of `f` the sublevel is empty, the empty CW complex.
  have : IsEmpty {x | f x ≤ a} := ⟨fun x ↦ (not_le.2 (hf' x).1) x.property⟩
  obtain ⟨W, _, _, _, -, e, -, -, -, c, -, hc⟩ :=
    hf.exists_cwComplex_extension_homotopyEquiv_sublevel hab hcompact ha hb PEmpty.{u + 1}
      Homeomorph.empty.toHomotopyEquiv
  -- The `m`-cells of `W` are the critical points of index `m`, since all values lie in `(a, b)`.
  have (m : ℕ) : IsEmpty (cell (univ : Set PEmpty.{u + 1}) m) := ⟨fun j ↦ (map m j 0).elim⟩
  have hS (m : ℕ) : {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = m} =
      {x ∈ criticalPoints I f | manifoldMorseIndex I f x = m} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    have := Ioo_subset_Ioc_self (hf' x)
    tauto
  let hcell (m : ℕ) : cell (univ : Set W) m ≃
      ↥{x ∈ criticalPoints I f | manifoldMorseIndex I f x = m} :=
    (c m).trans ((Equiv.emptySum _ _).trans (Set.equivOfEq (hS m)))
  -- Above the maximum of `f` the sublevel is all of `M`.
  have hM : {x | f x ≤ b} = univ := eq_univ_of_forall fun x ↦ (hf' x).2.le
  have := finite_sigma_criticalPoints (I := I) hf.finite_criticalPoints
  refine ⟨W, _, ‹_›, ‹_›, RelCWComplex.finite_of_finite_cells (.of_equiv _
      (Equiv.sigmaCongrRight fun m ↦ (hcell m).symm)),
    e.trans ((Homeomorph.setCongr hM).trans (Homeomorph.Set.univ M)).toHomotopyEquiv, hcell,
    fun p hp ↦ ?_⟩
  -- The cell of `p` is its cell in the model of `M_b`, whose points are those of `M`.
  have hpab : p ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b := ⟨hp, Ioo_subset_Ioc_self (hf' p)⟩
  have hcp : (hcell _).symm ⟨p, hp, rfl⟩ = (c _).symm (.inr ⟨p, hpab, rfl⟩) :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext (by simp [hcell]))
  rw [hcp]
  -- The identifications `{f ≤ b} = univ ≃ₜ M` do not move points.
  exact (hc p hpab).of_map_eq fun x ↦ rfl

/-- A compact boundaryless manifold carrying a Morse function has finite CW type. -/
theorem IsMorse.finiteCWType [CompactSpace M] (hf : IsMorse I f) : FiniteCWType M := by
  obtain ⟨W, _, _, _, _, e, -⟩ := hf.exists_finite_cwComplex_homotopyEquiv
  exact (e.symm.trans (Homeomorph.Set.univ W).symm.toHomotopyEquiv).finiteCWType

omit [FiniteDimensional ℝ E] in
variable (I M) in
include I in
/-- *Compact manifolds have finite CW type.* A compact boundaryless smooth manifold is homotopy
equivalent to a finite CW complex. -/
theorem FiniteCWType.of_isManifold [CompactSpace M] : FiniteCWType M := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact FiniteCWType.of_discreteTopology M
  · have := FiniteDimensional.of_locallyCompact_manifold M I
    exact (exists_isMorse (I := I) (M := M)).choose_spec.finiteCWType

omit [FiniteDimensional ℝ E] in
variable (I M) in
include I in
/-- *The integral homology of a compact manifold is finitely generated.* A compact boundaryless
smooth manifold {lean}`M` has finitely generated integral homology $`H_j(M; \mathbb{Z})` in every
degree. -/
theorem finite_singularHomology_int_of_isManifold [CompactSpace M] (j : ℕ) :
    Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) j).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  have := FiniteCWType.of_isManifold M I
  exact finite_singularHomology_int_of_finiteCWType M j

omit [FiniteDimensional ℝ E] in
variable (I) in
include I in
/-- *The integral homology of a compact manifold is a finitely generated group.* For a compact
boundaryless smooth manifold {lean}`X` in {lean}`Type`, the integral homology $`H_j(X; \mathbb{Z})`
with coefficients $`\mathbb{Z}` is a finitely generated abelian group in every degree. -/
theorem addGroup_fg_singularHomology_of_isManifold {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [CompactSpace X] (j : ℕ) :
    AddGroup.FG (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  have := FiniteCWType.of_isManifold X I
  have := finite_singularHomology_of_finiteCWType X (ModuleCat.of ℤ ℤ) j
  -- The `ℤ`-module structure of a `ModuleCat ℤ` object is not syntactically the canonical one of
  -- an additive group, so `convert` identifies the two, `ℤ`-module structures being unique.
  exact Module.Finite.iff_addGroup_fg.1 (by convert this; exact Subsingleton.elim _ _)

end TauCeti
