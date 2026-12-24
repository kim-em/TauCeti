/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Det
public import TauCeti.Geometry.Manifold.Morse.Cell.InnerDisc
public import TauCeti.Geometry.Manifold.Morse.Cell.NegativeDisc
public import TauCeti.Geometry.Manifold.Morse.Cell.Width
public import TauCeti.Topology.Category.TopCat.Limits.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing the characteristic maps of two Morse charts

Let $`\psi_0` and $`\psi_1` be two charts of a manifold $`M` with values in $`\mathbb{R}^n`, centred
at the same critical point of a smooth function $`f`, in which

$`f = c - \Sigma_{j < k} y_j^2 + \Sigma_{j \ge k} y_j^2`,

and whose targets contain the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}`. Each
carries a characteristic map
$`\chi_i : (D^k, \partial D^k) \to (M_{c+\varepsilon}, M_{c-\varepsilon})`,
$`w \mapsto \psi_i^{-1}(\sqrt{\varepsilon} \cdot (w, 0))`, where $`M_a = \{f \le a\}`
({name}`OpenPartialHomeomorph.morseCharacteristicMap`). Milnor's comparison of the cells attached by
two charts
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Reattachment")}`TauCeti.morseCellReattachment`)
takes as input a homotopy of maps of pairs $`K : \chi_1 \simeq \chi_0 \circ h`, that is, a homotopy
keeping the boundary sphere in $`M_{c-\varepsilon}`, for an orthogonal map $`h` of $`\mathbb{R}^k`.
This file constructs that homotopy
({forward}`TauCeti.exists_homotopy_morseCharacteristicMap_polarFactor`), when
$`f^{-1}[c - \varepsilon, c]` is compact and has no critical point below the level $`c`, and the
transition $`\psi_0 \circ \psi_1^{-1}` is differentiable at the origin. The orthogonal map is the
polar factor $`h = A_{uu} (A_{uu}^\top A_{uu})^{-1/2}` of the negative block
$`A_{uu} = \iota^\dagger A \iota` of the derivative $`A` of the transition at the origin, where
$`\iota : \mathbb{R}^k \to \mathbb{R}^n` extends by zero onto the first $`k` coordinates.

The homotopy follows Milnor's Remark 3.3. For a small radius $`0 < d \le 1`, the small negative
discs of radius $`\sqrt{\varepsilon} d` of the two charts are joined by
{name}`OpenPartialHomeomorph.exists_negativeDisc_homotopy_euclidean`, staying below $`c - \|v\|^2`.
Rescaled by $`\sqrt{\varepsilon}`, this is a homotopy from $`\chi_1` to $`\chi_0 \circ h` on the
disc $`\|w\| \le d` that keeps the sphere $`\|w\| = d` in $`M_{c-\varepsilon d^2}`. It extends to
the whole disc, keeping the boundary sphere in $`M_{c-\varepsilon}`, by
{name}`TauCeti.exists_homotopy_morseCharacteristicMap_of_innerDisc`, which uses that the band
$`f^{-1}[c - \varepsilon, c - \varepsilon d^2]` is compact and free of critical points.

The comparison also holds continuously over a compact parameter space $`P`, for charts
$`\psi_0 p i`, $`\psi_1 p i` indexed by $`p : P` and by $`i` in a type $`\iota`
({forward}`TauCeti.exists_homotopy_morseFamilyCharacteristicMap_polarFactor`). When the inverses of
the charts are jointly continuous in $`p` and their transitions have jointly continuous derivatives
near the origin, the polar factors $`g i p` depend continuously on $`p`, and for each $`i` a single
homotopy $`K i`, continuous in $`p`, deforms the characteristic maps of $`\psi_1`
({name}`TauCeti.morseFamilyCharacteristicMap`) to those of $`\psi_0` composed with the disc maps
{name}`TauCeti.diskMapFamily` of $`g i`, keeping the boundary spheres in $`M_{c-\varepsilon}`. The
small negative discs are joined by
{name}`TauCeti.exists_negativeDisc_homotopy_family_of_charts_euclidean`, with one radius $`d` for
every $`p`, and the homotopy is extended to the whole discs by
{name}`TauCeti.exists_homotopy_morseCharacteristicFamily_of_innerDisc`. Fed into
{name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic")}`TauCeti.fiberwiseCellReattachment`,
these data give Milnor's reattachment map

$`E : (P \times M_{c-\varepsilon}) \cup_{\alpha_1} \coprod_i (P \times D^{k i}) \to (P \times M_{c-\varepsilon}) \cup_{\alpha_0} \coprod_i (P \times D^{k i})`

over $`P`, and
{name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic")}`TauCeti.fiberwiseCellReattachmentHomotopy`
is then a homotopy from $`\Phi_0 \circ E` to $`\Phi_1` relative to $`P \times M_{c-\varepsilon}`
through maps over $`P`, for the comparison maps $`\Phi_0` and $`\Phi_1`.

When $`\det A_{uu} > 0` the polar factor lies in the special orthogonal group and can be removed, so
the attaching maps $`\partial D^k \to M_{c-\varepsilon}` of the two charts are homotopic
({forward}`TauCeti.homotopic_morseAttachingMap_of_det_pos`).

The two charts may also be used at different widths: $`\psi_0` at width $`\varepsilon_0` and
$`\psi_1` at width $`\varepsilon_1`, each chart containing only its own negative-coordinate disc.
One compares the charts at the smaller width, where both discs fit, and then widens the chart with
the larger disc through its negative-coordinate annulus
({name}`OpenPartialHomeomorph.homotopic_morseAttachingMap_comp_retraction`). For any retraction $`r`
of the larger lower sublevel onto the smaller one, for instance the retraction of a compact
critical-free band ({name}`TauCeti.exists_sublevelDeformation`), this gives
$`\alpha_1 \simeq r \circ \alpha_0 \circ h` when $`\varepsilon_0 \le \varepsilon_1`
({forward}`TauCeti.exists_homotopic_morseAttachingMap_retraction_comp_polarFactor`) and
$`r \circ \alpha_1 \simeq \alpha_0 \circ h` when $`\varepsilon_1 \le \varepsilon_0`
({forward}`TauCeti.exists_homotopic_retraction_comp_morseAttachingMap_polarFactor`), with the same
polar factor $`h`, which does not depend on the widths.

Several critical points on the level $`c` have their cells attached at once, along the map
$`\alpha : \coprod_i \partial D^{k i} \to M_{c-\varepsilon}` out of the coproduct of the boundary
spheres induced by the attaching maps of the charts, as in {name}`TauCeti.morseCellAttachment`. For
two families of charts $`\psi_0 i` and $`\psi_1 i`, at widths $`\varepsilon_0` and $`\varepsilon_1`,
the comparisons at unequal widths hold for these simultaneous attaching maps, with the coproduct
$`\coprod_i h_i` of the polar factors of the individual transitions:
$`\alpha_1 \simeq r \circ \alpha_0 \circ \coprod_i h_i` when $`\varepsilon_0 \le \varepsilon_1`
({forward}`TauCeti.exists_homotopic_sigmaDesc_morseAttachingMap_retraction_comp_polarFactor`) and
$`r \circ \alpha_1 \simeq \alpha_0 \circ \coprod_i h_i` when $`\varepsilon_1 \le \varepsilon_0`
({forward}`TauCeti.exists_homotopic_retraction_comp_sigmaDesc_morseAttachingMap_polarFactor`). Maps
out of a coproduct in {name}`TopCat` are homotopic as soon as their restrictions to the summands are
({name}`TauCeti.TopCat.homotopic_of_homotopic_ι_comp`), so these follow from the comparisons for one
critical point.

## Main results

* {forward}`TauCeti.exists_homotopy_morseCharacteristicMap_polarFactor`: the characteristic map of
  $`\psi_1` is homotopic as a map of pairs to that of $`\psi_0` composed with the polar factor of
  the negative block of the transition.
* {forward}`TauCeti.exists_homotopy_morseFamilyCharacteristicMap_polarFactor`: the same comparison
  for $`\iota`-indexed compact families of charts, continuously in the parameter, as the data of the
  fiberwise reattachment map over $`P`.
* {forward}`TauCeti.homotopic_morseAttachingMap_of_det_pos`: when that negative block preserves
  orientation, the two attaching maps are homotopic.
* {forward}`TauCeti.exists_homotopic_morseAttachingMap_retraction_comp_polarFactor`,
  {forward}`TauCeti.exists_homotopic_retraction_comp_morseAttachingMap_polarFactor`: the comparison
  of the attaching maps of the two charts at unequal widths, through a retraction of the band
  between the two lower sublevels.
* {forward}`TauCeti.homotopic_morseAttachingMap_retraction_comp_of_det_pos`,
  {forward}`TauCeti.homotopic_retraction_comp_morseAttachingMap_of_det_pos`: at unequal widths, when
  the negative block preserves orientation, the polar factor can be dropped.
* {forward}`TauCeti.exists_homotopic_sigmaDesc_morseAttachingMap_retraction_comp_polarFactor`,
  {forward}`TauCeti.exists_homotopic_retraction_comp_sigmaDesc_morseAttachingMap_polarFactor`,
  {forward}`TauCeti.homotopic_sigmaDesc_morseAttachingMap_retraction_comp_of_det_pos`,
  {forward}`TauCeti.homotopic_retraction_comp_sigmaDesc_morseAttachingMap_of_det_pos`: the same
  comparisons at unequal widths for the simultaneous attaching maps of several critical points on
  one level.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
-/

public section

noncomputable section

universe u

open Set Metric Topology unitInterval CategoryTheory Limits
open LinearIsometry (piLpExtendByZero)
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [T2Space M]
  {f : M → ℝ} {c ε : ℝ} {n k : ℕ}

/-- *The characteristic maps of two Morse charts are homotopic as maps of pairs, up to the polar
factor of their transition.* Let {lean}`ψ₀` and {lean}`ψ₁` be charts with a common centre in which
$`f = c - \Sigma_{j < k} y_j^2 + \Sigma_{j \ge k} y_j^2`, whose targets contain the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}` and whose transition
$`\psi_0 \circ \psi_1^{-1}` is differentiable at the origin, with derivative $`A`. Suppose that
$`f^{-1}[c - \varepsilon, c]` is compact and that {lean}`f` has no critical point with value in
$`[c - \varepsilon, c)`. Let $`g` be the polar factor of the negative block $`\iota^\dagger A \iota`
of $`A`, where $`\iota : \mathbb{R}^k \to \mathbb{R}^n` extends by zero onto the first {lean}`k`
coordinates. Then $`g` is a linear isometry, and the characteristic map
$`\chi_1 : D^k \to M_{c+\varepsilon}` of {lean}`ψ₁` is homotopic to $`\chi_0 \circ g` through maps
sending the boundary sphere into the lower sublevel $`M_{c-\varepsilon}`. -/
theorem exists_homotopy_morseCharacteristicMap_polarFactor (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n) (hε : 0 < ε)
    (hdisc₀ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target)
    (hdisc₁ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target)
    (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₀ y j ^ 2)
    (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₁ y j ^ 2)
    (hp : ψ₀.symm 0 = ψ₁.symm 0) (hT : DifferentiableAt ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) c))
    (hreg : ∀ x, c - ε ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0) :
    ∃ g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ⇑g = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap).polarFactor ∧
      ∃ K : (ψ₁.morseCharacteristicMap hk hε.le hdisc₁ hf₁).hom.Homotopy
          (g.diskMap ≫ ψ₀.morseCharacteristicMap hk hε.le hdisc₀ hf₀).hom,
        ∀ t (s : TopCat.diskBoundary.{u} k),
          f (K (t, TopCat.diskBoundaryInclusion k s)) ≤ c - ε := by
  have h0 (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target) :
      (0 : EuclideanSpace ℝ (Fin n)) ∈ ψ.target :=
    hdisc ⟨mem_closedBall_self (Real.sqrt_nonneg ε), fun _ _ ↦ rfl⟩
  obtain ⟨g, hg, δ₀, hδ₀, hG⟩ := OpenPartialHomeomorph.exists_negativeDisc_homotopy_euclidean
    ψ₀ ψ₁ hk hf₀ hf₁ (h0 ψ₀ hdisc₀) (h0 ψ₁ hdisc₁) hp hT
  -- Compare the negative discs of radius `√ε * d`, for some `0 < d ≤ 1`.
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  have hd : 0 < min 1 (δ₀ / √ε) := lt_min one_pos (div_pos hδ₀ hsε)
  set d : I := ⟨min 1 (δ₀ / √ε), hd.le, min_le_left _ _⟩
  obtain ⟨G, hG0, hG1, hGf⟩ := hG (√ε * d) ⟨mul_pos hsε hd,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hsε.le).trans_eq (mul_div_cancel₀ _ hsε.ne')⟩
  have hεd : 0 < ε * (d : ℝ) ^ 2 := by positivity
  -- Rescale `G` onto the disc of radius `d`, where it joins the two characteristic maps.
  have hmem (w : closedBall (0 : EuclideanSpace ℝ (Fin k)) d) :
      √ε • (w : EuclideanSpace ℝ (Fin k)) ∈ closedBall 0 (√ε * d) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsε.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 w.property) hsε.le
  let G' : C(I × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, M) :=
    G.comp ⟨fun x ↦ (x.1, ⟨_, hmem x.2⟩), by fun_prop⟩
  have hG' (t : I) (w : closedBall (0 : EuclideanSpace ℝ (Fin k)) d) :
      G' (t, w) = G (t, ⟨_, hmem w⟩) := rfl
  have hnorm (w : EuclideanSpace ℝ (Fin k)) : ‖√ε • w‖ ^ 2 = ε * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hsε.le, mul_pow, Real.sq_sqrt hε.le]
  refine ⟨g, hg, exists_homotopy_morseCharacteristicMap_of_innerDisc hf hk hε.le hdisc₀ hdisc₁
    hf₀ hf₁ g (d := d)
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc le_rfl (by linarith))))
    (fun x h₁ h₂ ↦ hreg x h₁ (by linarith)) G' (fun w ↦ ?_) (fun w ↦ ?_) (fun t w ↦ ?_)
    (fun t w hw ↦ ?_)⟩
  · rw [hG', hG0, OpenPartialHomeomorph.morseCellMap_def, map_smul]
  · rw [hG', hG1, OpenPartialHomeomorph.morseCellMap_def, map_smul, map_smul]
  · rw [hG']
    nlinarith [hGf t ⟨_, hmem w⟩, sq_nonneg ‖√ε • (w : EuclideanSpace ℝ (Fin k))‖]
  · rw [hG']
    refine (hGf t _).trans_eq ?_
    rw [hnorm, hw]

/-- *The characteristic maps of two compact families of Morse charts are homotopic as families of
maps of pairs over the parameter space, up to the polar factors of their transitions.* Let
$`\psi_0 p i` and $`\psi_1 p i`, for $`p` in a compact space {lean}`P` and $`i : \iota`, be charts
with common centres $`(\psi_0 p i)^{-1} 0 = (\psi_1 p i)^{-1} 0` in which
$`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`, whose targets contain the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}` and whose inverses are jointly continuous
in $`p` and the point of that disc. Suppose that on a ball of radius $`r i` about the origin,
contained in the targets of $`\psi_0 p i` and $`\psi_1 p i` and on which the inverses of
$`\psi_0 p i` are jointly continuous in $`p`, the transitions $`\psi_0 p i \circ (\psi_1 p i)^{-1}`
are defined and differentiable, with derivatives $`D i p y` jointly continuous in $`p` and $`y`,
that $`f^{-1}[c - \varepsilon, c]` is compact and that {lean}`f` has no critical point with value in
$`[c - \varepsilon, c)`. Let $`g i p` be the polar factor of the negative block
$`\iota^\dagger (D i p 0) \iota` of $`D i p 0`, where $`\iota : \mathbb{R}^{k i} \to \mathbb{R}^n`
extends by zero onto the first $`k i` coordinates. Then each $`g i p` is a linear isometry depending
continuously on $`p`, and there are homotopies $`K i` over {lean}`P` from the characteristic maps
$`\chi_1 i` of the charts $`\psi_1 p i` to $`(p, w) \mapsto \chi_0 i (p, g i p w)`, the composite of
$`\chi_0 i` with the disc maps {name}`TauCeti.diskMapFamily` of $`g i`, keeping the boundary spheres
in the lower sublevel $`M_{c-\varepsilon}`. These are the data of the fiberwise reattachment map
{name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic")}`TauCeti.fiberwiseCellReattachment`
between the families of cells of {lean}`ψ₁` and of {lean}`ψ₀`.
-/
theorem exists_homotopy_morseFamilyCharacteristicMap_polarFactor (hfs : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    {ι : Type*} {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (ψ₀ ψ₁ : P → ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 < ε)
    (hdisc₀ : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₀ p i).target)
    (hdisc₁ : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₁ p i).target)
    (hf₀ : ∀ p i, ∀ y ∈ (ψ₀ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ p i y j ^ 2)
    (hf₁ : ∀ p i, ∀ y ∈ (ψ₁ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ p i y j ^ 2)
    (hs₀ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₀ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))
    (hs₁ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₁ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))
    (hp : ∀ p i, (ψ₀ p i).symm 0 = (ψ₁ p i).symm 0) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hrt₀ : ∀ p i, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (ψ₀ p i).target)
    (hrt₁ : ∀ p i, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (ψ₁ p i).target)
    (hrs₀ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₀ q.1 i).symm q.2)
      (univ ×ˢ ball 0 (r i)))
    (htr : ∀ p i, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (ψ₁ p i).symm ⁻¹' (ψ₀ p i).source)
    {D : ι → P → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : ∀ p i, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r i),
      HasFDerivAt (fun z ↦ ψ₀ p i ((ψ₁ p i).symm z)) (D i p y) y)
    (hD : ∀ i, ContinuousOn (Function.uncurry (D i)) (univ ×ˢ ball 0 (r i)))
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) c))
    (hreg : ∀ x, c - ε ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0) :
    ∃ g : ∀ i, P → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)),
      (∀ i p, ⇑(g i p) = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L D i p 0 ∘L
            (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).polarFactor) ∧
      ∃ (hgc : ∀ i, Continuous fun p ↦ (g i p :
          EuclideanSpace ℝ (Fin (k i)) →L[ℝ] EuclideanSpace ℝ (Fin (k i))))
        (K : ∀ i, (morseFamilyCharacteristicMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁ i).Homotopy
          ((morseFamilyCharacteristicMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀ i).comp
            (ContinuousMap.fst.prodMk (diskMapFamily.{u} (g i) (hgc i))))),
        ∀ i t p (s : TopCat.diskBoundary.{u} (k i)),
          K i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈
            {y : {x | f x ≤ c + ε} | f y ≤ c - ε} := by
  suffices key : ∀ i, ∃ g : P → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)),
      (∀ p, ⇑(g p) = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L D i p 0 ∘L
            (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).polarFactor) ∧
      ∃ (hgc : Continuous fun p ↦ (g p :
          EuclideanSpace ℝ (Fin (k i)) →L[ℝ] EuclideanSpace ℝ (Fin (k i))))
        (K : (morseFamilyCharacteristicMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁ i).Homotopy
          ((morseFamilyCharacteristicMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀ i).comp
            (ContinuousMap.fst.prodMk (diskMapFamily.{u} g hgc)))),
        ∀ t p (s : TopCat.diskBoundary.{u} (k i)),
          K (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈
            {y : {x | f x ≤ c + ε} | f y ≤ c - ε} by
    choose g hg hgc K hK using key
    exact ⟨g, hg, hgc, K, hK⟩
  intro i
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  obtain ⟨hcont, δ₀, hδ₀, hG⟩ := exists_negativeDisc_homotopy_family_of_charts_euclidean
    (fun p ↦ ψ₀ p i) (fun p ↦ ψ₁ p i) (hk i) (fun p ↦ hf₀ p i) (fun p ↦ hf₁ p i)
    (fun p ↦ hp p i) (hr i) (fun p ↦ hrt₀ p i) (fun p _ hy ↦ ⟨hrt₁ p i hy, htr p i hy⟩)
    (hrs₀ i) (fun p y hy ↦ hT p i y hy) (hD i)
  -- Each polar factor is a linear isometry, by the comparison of the single pair at `p`.
  have hiso (p : P) : ∃ g : EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)),
      ⇑g = (ContinuousLinearMap.adjoint
        (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L D i p 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).polarFactor := by
    obtain ⟨g, hg, -⟩ := OpenPartialHomeomorph.exists_negativeDisc_homotopy_euclidean (ψ₀ p i)
      (ψ₁ p i) (hk i) (hf₀ p i) (hf₁ p i) (hrt₀ p i (mem_ball_self (hr i)))
      (hrt₁ p i (mem_ball_self (hr i))) (hp p i)
      (hT p i 0 (mem_ball_self (hr i))).differentiableAt
    exact ⟨g, by rw [hg, (hT p i 0 (mem_ball_self (hr i))).fderiv]⟩
  choose g hg using hiso
  have hgc : Continuous fun p ↦ (g p :
      EuclideanSpace ℝ (Fin (k i)) →L[ℝ] EuclideanSpace ℝ (Fin (k i))) :=
    hcont.congr fun p ↦ DFunLike.coe_injective (hg p).symm
  -- Compare the negative discs of radius `√ε * d`, for some `0 < d ≤ 1`.
  have hd : 0 < min 1 (δ₀ / √ε) := lt_min one_pos (div_pos hδ₀ hsε)
  set d : I := ⟨min 1 (δ₀ / √ε), hd.le, min_le_left _ _⟩
  obtain ⟨G, hG0, hG1, hGf⟩ := hG (√ε * d) ⟨mul_pos hsε hd,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hsε.le).trans_eq (mul_div_cancel₀ _ hsε.ne')⟩
  have hεd : 0 < ε * (d : ℝ) ^ 2 := by positivity
  -- The two families of characteristic maps, as maps on `P × D^{k i}` into `M`.
  let χ₀ : C(P × TopCat.disk.{u} (k i), M) := (ContinuousMap.subtypeVal _).comp
    ((morseFamilyCharacteristicMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀ i).comp
      (ContinuousMap.fst.prodMk (diskMapFamily.{u} g hgc)))
  let χ₁ : C(P × TopCat.disk.{u} (k i), M) := (ContinuousMap.subtypeVal _).comp
    (morseFamilyCharacteristicMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁ i)
  have hχ₀ (p : P) (w : TopCat.disk.{u} (k i)) :
      χ₀ (p, w) = (ψ₀ p i).morseCellMap (hk i) ε (g p w.down) := by
    simp only [χ₀, ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.fst_apply,
      diskMapFamily_apply, morseFamilyCharacteristicMap_apply, ContinuousMap.subtypeVal_apply]
    exact (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply (hdisc₀ p i) (hf₀ p i) (hk i)
      hε.le _).trans (congrArg _ ((g p).coe_diskMap_apply_down w))
  have hχ₁ (p : P) (w : TopCat.disk.{u} (k i)) :
      χ₁ (p, w) = (ψ₁ p i).morseCellMap (hk i) ε w.down := by
    simp only [χ₁, ContinuousMap.comp_apply, morseFamilyCharacteristicMap_apply,
      ContinuousMap.subtypeVal_apply]
    exact OpenPartialHomeomorph.coe_morseCharacteristicMap_apply (hdisc₁ p i) (hf₁ p i) (hk i)
      hε.le w
  have hχf (ψ : P → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (hdisc : ∀ p, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
        (ψ p).target)
      (hfψ : ∀ p, ∀ y ∈ (ψ p).source,
        f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ p y j ^ 2)
      (h : P → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i))) (p : P)
      (w : TopCat.disk.{u} (k i)) :
      f ((ψ p).morseCellMap (hk i) ε (h p w.down)) ≤ c - ε * ‖w.down.val‖ ^ 2 := by
    have hw : ‖h p w.down.val‖ ≤ 1 :=
      ((h p).norm_map _).trans_le (mem_closedBall_zero_iff.1 w.down.property)
    exact ((ψ p).apply_morseCellMap_eq_sub_mul_norm_sq (hdisc p) (hfψ p) (hk i) hε.le hw).trans_le
      (by rw [(h p).norm_map])
  -- Rescale `G` onto the discs of radius `d`, where it joins the two families.
  have hmem (w : closedBall (0 : EuclideanSpace ℝ (Fin (k i))) d) :
      √ε • (w : EuclideanSpace ℝ (Fin (k i))) ∈ closedBall 0 (√ε * d) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsε.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 w.property) hsε.le
  let G' : C(I × (P × closedBall (0 : EuclideanSpace ℝ (Fin (k i))) d), M) :=
    G.comp ⟨fun x ↦ (x.2.1, x.1, ⟨_, hmem x.2.2⟩), by fun_prop⟩
  have hG' (t : I) (p : P) (w : closedBall (0 : EuclideanSpace ℝ (Fin (k i))) d) :
      G' (t, p, w) = G (p, t, ⟨_, hmem w⟩) := rfl
  have hnorm (w : EuclideanSpace ℝ (Fin (k i))) : ‖√ε • w‖ ^ 2 = ε * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hsε.le, mul_pow, Real.sq_sqrt hε.le]
  have hG'₀ (p : P) (w : TopCat.disk.{u} (k i)) (hw : ‖w.down.val‖ ≤ d) :
      G' (0, p, ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) = χ₁ (p, w) := by
    rw [hG', hG0, map_smul, hχ₁, OpenPartialHomeomorph.morseCellMap_def]
  have hG'₁ (p : P) (w : TopCat.disk.{u} (k i)) (hw : ‖w.down.val‖ ≤ d) :
      G' (1, p, ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) = χ₀ (p, w) := by
    rw [hG', hG1, ← hg, map_smul, map_smul, hχ₀, OpenPartialHomeomorph.morseCellMap_def]
  have hG'f (q : I × (P × closedBall (0 : EuclideanSpace ℝ (Fin (k i))) d)) :
      f (G' q) ≤ c + ε := by
    obtain ⟨t, p, w⟩ := q
    rw [hG']
    nlinarith [hGf p t ⟨_, hmem w⟩, sq_nonneg ‖√ε • (w : EuclideanSpace ℝ (Fin (k i)))‖]
  have hG'd (t : I) (p : P) (w : closedBall (0 : EuclideanSpace ℝ (Fin (k i))) d)
      (hw : ‖(w : EuclideanSpace ℝ (Fin (k i)))‖ = d) :
      f (G' (t, p, w)) ≤ c - ε * (d : ℝ) ^ 2 := by
    rw [hG']
    refine (hGf p t _).trans_eq ?_
    rw [hnorm, hw]
  obtain ⟨K, hKf, hKb⟩ := exists_homotopy_morseCharacteristicFamily_of_innerDisc hfs hε.le
    (χ₀ := χ₀) (χ₁ := χ₁)
    (fun p w ↦ hχ₀ p w ▸ hχf (fun p ↦ ψ₀ p i) (fun p ↦ hdisc₀ p i) (fun p ↦ hf₀ p i) g p w)
    (fun p w ↦ hχ₁ p w ▸ hχf (fun p ↦ ψ₁ p i) (fun p ↦ hdisc₁ p i) (fun p ↦ hf₁ p i)
      (fun _ ↦ .refl ℝ _) p w)
    (d := d)
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
      (preimage_mono (Icc_subset_Icc le_rfl (by linarith))))
    (fun x h₁ h₂ ↦ hreg x h₁ (by linarith)) G' hG'₀ hG'₁ hG'f hG'd
  exact ⟨g, hg, hgc, ⟨⟨fun q ↦ ⟨K q, hKf q⟩, by fun_prop⟩, fun x ↦ Subtype.ext (K.apply_zero x),
    fun x ↦ Subtype.ext (K.apply_one x)⟩, hKb⟩

/-- *Two Morse charts whose negative blocks preserve orientation have homotopic attaching maps.*
Under the hypotheses of {name}`TauCeti.exists_homotopy_morseCharacteristicMap_polarFactor`, if the
negative block $`\iota^\dagger A \iota` of the derivative $`A` of the transition
$`\psi_0 \circ \psi_1^{-1}` at the origin has positive determinant, then the attaching maps
$`\partial D^k \to M_{c-\varepsilon}` of the two charts are homotopic. -/
theorem homotopic_morseAttachingMap_of_det_pos (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n) (hε : 0 < ε)
    (hdisc₀ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target)
    (hdisc₁ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target)
    (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₀ y j ^ 2)
    (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₁ y j ^ 2)
    (hp : ψ₀.symm 0 = ψ₁.symm 0) (hT : DifferentiableAt ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) c))
    (hreg : ∀ x, c - ε ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (hdet : 0 < (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap).det) :
    (ψ₁.morseAttachingMap hk hε.le hdisc₁ hf₁).hom.Homotopic
      (ψ₀.morseAttachingMap hk hε.le hdisc₀ hf₀).hom := by
  obtain ⟨g, hg, K, hK⟩ := exists_homotopy_morseCharacteristicMap_polarFactor hf ψ₀ ψ₁ hk hε
    hdisc₀ hdisc₁ hf₀ hf₁ hp hT hcompact hreg
  refine homotopic_morseAttachingMap_of_det_eq_one hk hε.le hdisc₀ hdisc₁ hf₀ hf₁ ?_ K hK
  have hg' : g.toLinearMap = ((ContinuousLinearMap.adjoint
      (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap).polarFactor :
            EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) :=
    LinearMap.ext (congrFun hg)
  rw [hg']
  exact ContinuousLinearMap.det_polarFactor_eq_one_iff.2 hdet

section UnequalLevels

variable {ε₀ ε₁ : ℝ}

/-- *Attaching maps of two Morse charts at unequal levels, lower level for the first chart.* Let
{lean}`ψ₀` and {lean}`ψ₁` be charts with a common centre in which
$`f = c - \Sigma_{j < k} y_j^2 + \Sigma_{j \ge k} y_j^2`, with
$`0 < \varepsilon_0 \le \varepsilon_1`, such that the target of {lean}`ψ₀` contains the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}_0` and that of {lean}`ψ₁` the one of radius
$`\sqrt{\varepsilon}_1`, and whose transition $`\psi_0 \circ \psi_1^{-1}` is differentiable at the
origin. Suppose that $`f^{-1}[c - \varepsilon_0, c]` is compact and that {lean}`f` has no critical
point with value in $`[c - \varepsilon_0, c)`. Let $`g` be the polar factor of the negative block of
the derivative of the transition, as in
{name}`TauCeti.exists_homotopy_morseCharacteristicMap_polarFactor`, and let {lean}`r` be any
retraction of $`M_{c-\varepsilon_0}` onto $`M_{c-\varepsilon_1}`. Then the attaching map
$`\alpha_1 : \partial D^k \to M_{c-\varepsilon_1}` of {lean}`ψ₁` at width {lean}`ε₁` is homotopic to
$`r \circ \alpha_0 \circ g`, where $`\alpha_0` is the attaching map of {lean}`ψ₀` at width
{lean}`ε₀`. The chart {lean}`ψ₀` need not contain the negative-coordinate disc of radius
$`\sqrt{\varepsilon}_1`. -/
theorem exists_homotopic_morseAttachingMap_retraction_comp_polarFactor
    (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n) (h₀ : 0 < ε₀)
    (hε : ε₀ ≤ ε₁)
    (hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target)
    (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target)
    (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₀ y j ^ 2)
    (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₁ y j ^ 2)
    (hp : ψ₀.symm 0 = ψ₁.symm 0) (hT : DifferentiableAt ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₀) c))
    (hreg : ∀ x, c - ε₀ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c) x) = x) :
    ∃ g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ⇑g = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap).polarFactor ∧
      (ψ₁.morseAttachingMap hk (h₀.le.trans hε) hdisc₁ hf₁).hom.Homotopic
        (r.comp (g.diskBoundaryMap ≫ ψ₀.morseAttachingMap hk h₀.le hdisc₀ hf₀).hom) := by
  have hdisc₁' : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target :=
    closedBall_sqrt_inter_subset_of_le hε hdisc₁
  -- Compare the two charts at the common width `ε₀`, then widen `ψ₁` to `ε₁`.
  obtain ⟨g, hg, K, hK⟩ := exists_homotopy_morseCharacteristicMap_polarFactor hf ψ₀ ψ₁ hk h₀
    hdisc₀ hdisc₁' hf₀ hf₁ hp hT hcompact hreg
  refine ⟨g, hg, ?_⟩
  exact (ψ₁.homotopic_morseAttachingMap_comp_retraction hk h₀.le hε hdisc₁ hf₁ r hr).symm.trans
    ((ContinuousMap.Homotopic.refl r).comp
      (homotopic_morseAttachingMap_diskBoundaryMap_comp hk h₀.le hdisc₀ hdisc₁' hf₀ hf₁ K hK))

/-- *Attaching maps of two Morse charts at unequal levels, lower level for the second chart.* This
is the counterpart of {name}`TauCeti.exists_homotopic_morseAttachingMap_retraction_comp_polarFactor`
for $`0 < \varepsilon_1 \le \varepsilon_0`, where now the target of {lean}`ψ₀` contains the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}_0` and that of {lean}`ψ₁` the one of radius
$`\sqrt{\varepsilon}_1`. Suppose that $`f^{-1}[c - \varepsilon_1, c]` is compact and that {lean}`f`
has no critical point with value in $`[c - \varepsilon_1, c)`, and let {lean}`r` be any retraction
of $`M_{c-\varepsilon_1}` onto $`M_{c-\varepsilon_0}`. Then $`r \circ \alpha_1` is homotopic to
$`\alpha_0 \circ g`, where $`\alpha_1` is the attaching map of {lean}`ψ₁` at width {lean}`ε₁`,
$`\alpha_0` that of {lean}`ψ₀` at width {lean}`ε₀`, and $`g` the polar factor of the negative block
of the derivative of the transition $`\psi_0 \circ \psi_1^{-1}` at the origin. The chart {lean}`ψ₁`
need not contain the negative-coordinate disc of radius $`\sqrt{\varepsilon}_0`. -/
theorem exists_homotopic_retraction_comp_morseAttachingMap_polarFactor
    (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n) (h₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₀)
    (hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target)
    (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target)
    (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₀ y j ^ 2)
    (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₁ y j ^ 2)
    (hp : ψ₀.symm 0 = ψ₁.symm 0) (hT : DifferentiableAt ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₁) c))
    (hreg : ∀ x, c - ε₁ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₁}, {x : M | f x ≤ c - ε₀}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₀) (c - ε₁) (sub_le_sub_left hε c) x) = x) :
    ∃ g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ⇑g = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap).polarFactor ∧
      (r.comp (ψ₁.morseAttachingMap hk h₁.le hdisc₁ hf₁).hom).Homotopic
        (g.diskBoundaryMap ≫ ψ₀.morseAttachingMap hk (h₁.le.trans hε) hdisc₀ hf₀).hom := by
  have hdisc₀' : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target :=
    closedBall_sqrt_inter_subset_of_le hε hdisc₀
  -- Compare the two charts at the common width `ε₁`, then widen `ψ₀` to `ε₀`.
  obtain ⟨g, hg, K, hK⟩ := exists_homotopy_morseCharacteristicMap_polarFactor hf ψ₀ ψ₁ hk h₁
    hdisc₀' hdisc₁ hf₀ hf₁ hp hT hcompact hreg
  refine ⟨g, hg, ?_⟩
  have hwiden := (ψ₀.homotopic_morseAttachingMap_comp_retraction hk h₁.le hε hdisc₀ hf₀ r hr).comp
    (ContinuousMap.Homotopic.refl g.diskBoundaryMap.hom)
  rw [ContinuousMap.comp_assoc, ← TopCat.hom_comp, ← TopCat.hom_comp] at hwiden
  exact ((ContinuousMap.Homotopic.refl r).comp
    (homotopic_morseAttachingMap_diskBoundaryMap_comp hk h₁.le hdisc₀' hdisc₁ hf₀ hf₁ K hK)).trans
    hwiden

/-- *Orientation-compatible Morse charts have homotopic attaching maps at unequal levels, lower
level for the first chart.* Under the hypotheses of
{name}`TauCeti.exists_homotopic_morseAttachingMap_retraction_comp_polarFactor`, if the negative
block of the derivative of the transition $`\psi_0 \circ \psi_1^{-1}` at the origin has positive
determinant, then the attaching map $`\alpha_1 : \partial D^k \to M_{c-\varepsilon_1}` of {lean}`ψ₁`
at width {lean}`ε₁` is homotopic to $`r \circ \alpha_0`, where $`\alpha_0` is the attaching map of
{lean}`ψ₀` at width $`\varepsilon_0 \le \varepsilon_1` and {lean}`r` is any retraction of
$`M_{c-\varepsilon_0}` onto $`M_{c-\varepsilon_1}`. -/
theorem homotopic_morseAttachingMap_retraction_comp_of_det_pos (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n) (h₀ : 0 < ε₀)
    (hε : ε₀ ≤ ε₁)
    (hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target)
    (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target)
    (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₀ y j ^ 2)
    (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₁ y j ^ 2)
    (hp : ψ₀.symm 0 = ψ₁.symm 0) (hT : DifferentiableAt ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₀) c))
    (hreg : ∀ x, c - ε₀ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c) x) = x)
    (hdet : 0 < (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap).det) :
    (ψ₁.morseAttachingMap hk (h₀.le.trans hε) hdisc₁ hf₁).hom.Homotopic
      (r.comp (ψ₀.morseAttachingMap hk h₀.le hdisc₀ hf₀).hom) := by
  have hdisc₁' : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target :=
    closedBall_sqrt_inter_subset_of_le hε hdisc₁
  exact (ψ₁.homotopic_morseAttachingMap_comp_retraction hk h₀.le hε hdisc₁ hf₁ r hr).symm.trans
    ((ContinuousMap.Homotopic.refl r).comp (homotopic_morseAttachingMap_of_det_pos hf ψ₀ ψ₁ hk h₀
      hdisc₀ hdisc₁' hf₀ hf₁ hp hT hcompact hreg hdet))

/-- *Orientation-compatible Morse charts have homotopic attaching maps at unequal levels, lower
level for the second chart.* Under the hypotheses of
{name}`TauCeti.exists_homotopic_retraction_comp_morseAttachingMap_polarFactor`, if the negative
block of the derivative of the transition $`\psi_0 \circ \psi_1^{-1}` at the origin has positive
determinant, then $`r \circ \alpha_1` is homotopic to $`\alpha_0`, where $`\alpha_1` is the
attaching map of {lean}`ψ₁` at width {lean}`ε₁`, $`\alpha_0` that of {lean}`ψ₀` at width
$`\varepsilon_0 \ge \varepsilon_1`, and {lean}`r` is any retraction of $`M_{c-\varepsilon_1}` onto
$`M_{c-\varepsilon_0}`. -/
theorem homotopic_retraction_comp_morseAttachingMap_of_det_pos (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n) (h₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₀)
    (hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target)
    (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target)
    (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₀ y j ^ 2)
    (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₁ y j ^ 2)
    (hp : ψ₀.symm 0 = ψ₁.symm 0) (hT : DifferentiableAt ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₁) c))
    (hreg : ∀ x, c - ε₁ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₁}, {x : M | f x ≤ c - ε₀}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₀) (c - ε₁) (sub_le_sub_left hε c) x) = x)
    (hdet : 0 < (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ (ψ₁.symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap).det) :
    (r.comp (ψ₁.morseAttachingMap hk h₁.le hdisc₁ hf₁).hom).Homotopic
      (ψ₀.morseAttachingMap hk (h₁.le.trans hε) hdisc₀ hf₀).hom := by
  have hdisc₀' : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target :=
    closedBall_sqrt_inter_subset_of_le hε hdisc₀
  exact ((ContinuousMap.Homotopic.refl r).comp (homotopic_morseAttachingMap_of_det_pos hf ψ₀ ψ₁ hk
    h₁ hdisc₀' hdisc₁ hf₀ hf₁ hp hT hcompact hreg hdet)).trans
    (ψ₀.homotopic_morseAttachingMap_comp_retraction hk h₁.le hε hdisc₀ hf₀ r hr)

/-! ### Several critical points at unequal levels

When several critical points lie on the level $`c`, each carries two charts $`\psi_0 i` and
$`\psi_1 i`, and their cells are attached at once along the map
$`\coprod_i \partial D^{k i} \to M_{c-\varepsilon}` out of the coproduct of the boundary spheres
induced by the attaching maps of the charts, as in {name}`TauCeti.morseCellAttachment`. The
comparisons above then hold for these simultaneous attaching maps, with the coproduct
$`\coprod_i g_i` of the polar factors of the individual transitions, labelled by the critical
points. -/

/-- *Simultaneous attaching maps of two families of Morse charts at unequal levels, lower level for
the first family.* For $`i` in an index type {lean}`ι`, let $`\psi_0 i` and $`\psi_1 i` be charts
with a common centre in which $`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`, with
$`0 < \varepsilon_0 \le \varepsilon_1`, such that the target of $`\psi_0 i` contains the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}_0` and that of $`\psi_1 i` the one of radius
$`\sqrt{\varepsilon}_1`, and whose transition $`\psi_0 i \circ (\psi_1 i)^{-1}` is differentiable at
the origin. Suppose that $`f^{-1}[c - \varepsilon_0, c]` is compact and that {lean}`f` has no
critical point with value in $`[c - \varepsilon_0, c)`, and let {lean}`r` be any retraction of
$`M_{c-\varepsilon_0}` onto $`M_{c-\varepsilon_1}`. Let $`g i` be the polar factor of the negative
block of the derivative of the transition $`\psi_0 i \circ (\psi_1 i)^{-1}` at the origin. Then the
attaching map $`\alpha_1 : \coprod_i \partial D^{k i} \to M_{c-\varepsilon_1}` of the charts
$`\psi_1 i` at width {lean}`ε₁` is homotopic to $`r \circ \alpha_0 \circ \coprod_i g i`, where
$`\alpha_0` is the attaching map of the charts $`\psi_0 i` at width {lean}`ε₀`. -/
theorem exists_homotopic_sigmaDesc_morseAttachingMap_retraction_comp_polarFactor
    (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f) {ι : Type u}
    (ψ₀ ψ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ n) (h₀ : 0 < ε₀) (hε : ε₀ ≤ ε₁)
    (hdisc₀ : ∀ i, closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₁ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (ψ₀ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (ψ₁ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ i y j ^ 2)
    (hp : ∀ i, (ψ₀ i).symm 0 = (ψ₁ i).symm 0)
    (hT : ∀ i, DifferentiableAt ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₀) c))
    (hreg : ∀ x, c - ε₀ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c) x) = x) :
    ∃ g : ∀ i, EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)),
      (∀ i, ⇑(g i) = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).polarFactor) ∧
      (Sigma.desc fun i ↦
          (ψ₁ i).morseAttachingMap (hk i) (h₀.le.trans hε) (hdisc₁ i) (hf₁ i)).hom.Homotopic
        (r.comp (Limits.Sigma.map (fun i ↦ (g i).diskBoundaryMap) ≫
          Sigma.desc fun i ↦ (ψ₀ i).morseAttachingMap (hk i) h₀.le (hdisc₀ i) (hf₀ i)).hom) := by
  choose g hg hα using fun i ↦ exists_homotopic_morseAttachingMap_retraction_comp_polarFactor hf
    (ψ₀ i) (ψ₁ i) (hk i) h₀ hε (hdisc₀ i) (hdisc₁ i) (hf₀ i) (hf₁ i) (hp i) (hT i) hcompact hreg
    r hr
  refine ⟨g, hg, ?_⟩
  rw [← TopCat.hom_ofHom r, ← TopCat.hom_comp]
  exact TopCat.homotopic_of_homotopic_ι_comp fun i ↦ by simpa using hα i

/-- *Simultaneous attaching maps of two families of Morse charts at unequal levels, lower level for
the second family.* This is the counterpart of
{name}`TauCeti.exists_homotopic_sigmaDesc_morseAttachingMap_retraction_comp_polarFactor` for
$`0 < \varepsilon_1 \le \varepsilon_0`, where now the target of each $`\psi_0 i` contains the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}_0` and that of each $`\psi_1 i` the one of
radius $`\sqrt{\varepsilon}_1`. Suppose that $`f^{-1}[c - \varepsilon_1, c]` is compact and that
{lean}`f` has no critical point with value in $`[c - \varepsilon_1, c)`, and let {lean}`r` be any
retraction of $`M_{c-\varepsilon_1}` onto $`M_{c-\varepsilon_0}`. Then $`r \circ \alpha_1` is
homotopic to $`\alpha_0 \circ \coprod_i g i`, where
$`\alpha_1 : \coprod_i \partial D^{k i} \to M_{c-\varepsilon_1}` is the attaching map of the charts
$`\psi_1 i` at width {lean}`ε₁`, $`\alpha_0` that of the charts $`\psi_0 i` at width {lean}`ε₀`, and
$`g i` the polar factor of the negative block of the derivative of the transition
$`\psi_0 i \circ (\psi_1 i)^{-1}` at the origin. -/
theorem exists_homotopic_retraction_comp_sigmaDesc_morseAttachingMap_polarFactor
    (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f) {ι : Type u}
    (ψ₀ ψ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ n) (h₁ : 0 < ε₁) (hε : ε₁ ≤ ε₀)
    (hdisc₀ : ∀ i, closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₁ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (ψ₀ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (ψ₁ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ i y j ^ 2)
    (hp : ∀ i, (ψ₀ i).symm 0 = (ψ₁ i).symm 0)
    (hT : ∀ i, DifferentiableAt ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₁) c))
    (hreg : ∀ x, c - ε₁ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₁}, {x : M | f x ≤ c - ε₀}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₀) (c - ε₁) (sub_le_sub_left hε c) x) = x) :
    ∃ g : ∀ i, EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)),
      (∀ i, ⇑(g i) = (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).polarFactor) ∧
      (r.comp (Sigma.desc fun i ↦
          (ψ₁ i).morseAttachingMap (hk i) h₁.le (hdisc₁ i) (hf₁ i)).hom).Homotopic
        (Limits.Sigma.map (fun i ↦ (g i).diskBoundaryMap) ≫ Sigma.desc fun i ↦
          (ψ₀ i).morseAttachingMap (hk i) (h₁.le.trans hε) (hdisc₀ i) (hf₀ i)).hom := by
  choose g hg hα using fun i ↦ exists_homotopic_retraction_comp_morseAttachingMap_polarFactor hf
    (ψ₀ i) (ψ₁ i) (hk i) h₁ hε (hdisc₀ i) (hdisc₁ i) (hf₀ i) (hf₁ i) (hp i) (hT i) hcompact hreg
    r hr
  refine ⟨g, hg, ?_⟩
  rw [← TopCat.hom_ofHom r, ← TopCat.hom_comp]
  exact TopCat.homotopic_of_homotopic_ι_comp fun i ↦ by simpa using hα i

/-- *Orientation-compatible families of Morse charts have homotopic simultaneous attaching maps at
unequal levels, lower level for the first family.* Under the hypotheses of
{name}`TauCeti.exists_homotopic_sigmaDesc_morseAttachingMap_retraction_comp_polarFactor`, if for
every $`i` the negative block of the derivative of the transition $`\psi_0 i \circ (\psi_1 i)^{-1}`
at the origin has positive determinant, then the attaching map
$`\alpha_1 : \coprod_i \partial D^{k i} \to M_{c-\varepsilon_1}` of the charts $`\psi_1 i` at width
{lean}`ε₁` is homotopic to $`r \circ \alpha_0`, where $`\alpha_0` is the attaching map of the charts
$`\psi_0 i` at width $`\varepsilon_0 \le \varepsilon_1` and {lean}`r` is any retraction of
$`M_{c-\varepsilon_0}` onto $`M_{c-\varepsilon_1}`. -/
theorem homotopic_sigmaDesc_morseAttachingMap_retraction_comp_of_det_pos
    (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f) {ι : Type u}
    (ψ₀ ψ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ n) (h₀ : 0 < ε₀) (hε : ε₀ ≤ ε₁)
    (hdisc₀ : ∀ i, closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₁ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (ψ₀ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (ψ₁ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ i y j ^ 2)
    (hp : ∀ i, (ψ₀ i).symm 0 = (ψ₁ i).symm 0)
    (hT : ∀ i, DifferentiableAt ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₀) c))
    (hreg : ∀ x, c - ε₀ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c) x) = x)
    (hdet : ∀ i, 0 < (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).det) :
    (Sigma.desc fun i ↦
        (ψ₁ i).morseAttachingMap (hk i) (h₀.le.trans hε) (hdisc₁ i) (hf₁ i)).hom.Homotopic
      (r.comp (Sigma.desc fun i ↦
        (ψ₀ i).morseAttachingMap (hk i) h₀.le (hdisc₀ i) (hf₀ i)).hom) := by
  rw [← TopCat.hom_ofHom r, ← TopCat.hom_comp]
  exact TopCat.homotopic_of_homotopic_ι_comp fun i ↦ by
    simpa using homotopic_morseAttachingMap_retraction_comp_of_det_pos hf (ψ₀ i) (ψ₁ i) (hk i) h₀
      hε (hdisc₀ i) (hdisc₁ i) (hf₀ i) (hf₁ i) (hp i) (hT i) hcompact hreg r hr (hdet i)

/-- *Orientation-compatible families of Morse charts have homotopic simultaneous attaching maps at
unequal levels, lower level for the second family.* Under the hypotheses of
{name}`TauCeti.exists_homotopic_retraction_comp_sigmaDesc_morseAttachingMap_polarFactor`, if for
every $`i` the negative block of the derivative of the transition $`\psi_0 i \circ (\psi_1 i)^{-1}`
at the origin has positive determinant, then $`r \circ \alpha_1` is homotopic to $`\alpha_0`, where
$`\alpha_1 : \coprod_i \partial D^{k i} \to M_{c-\varepsilon_1}` is the attaching map of the charts
$`\psi_1 i` at width {lean}`ε₁`, $`\alpha_0` that of the charts $`\psi_0 i` at width
$`\varepsilon_0 \ge \varepsilon_1`, and {lean}`r` is any retraction of $`M_{c-\varepsilon_1}` onto
$`M_{c-\varepsilon_0}`. -/
theorem homotopic_retraction_comp_sigmaDesc_morseAttachingMap_of_det_pos
    (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f) {ι : Type u}
    (ψ₀ ψ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ n) (h₁ : 0 < ε₁) (hε : ε₁ ≤ ε₀)
    (hdisc₀ : ∀ i, closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (ψ₁ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (ψ₀ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (ψ₁ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ i y j ^ 2)
    (hp : ∀ i, (ψ₀ i).symm 0 = (ψ₁ i).symm 0)
    (hT : ∀ i, DifferentiableAt ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₁) c))
    (hreg : ∀ x, c - ε₁ ≤ f x → f x < c → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0)
    (r : C({x : M | f x ≤ c - ε₁}, {x : M | f x ≤ c - ε₀}))
    (hr : ∀ x, r (sublevelInclusion f (c - ε₀) (c - ε₁) (sub_le_sub_left hε c) x) = x)
    (hdet : ∀ i, 0 < (ContinuousLinearMap.adjoint
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap ∘L
        fderiv ℝ (fun z ↦ ψ₀ i ((ψ₁ i).symm z)) 0 ∘L
          (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (hk i))).toContinuousLinearMap).det) :
    (r.comp (Sigma.desc fun i ↦
        (ψ₁ i).morseAttachingMap (hk i) h₁.le (hdisc₁ i) (hf₁ i)).hom).Homotopic
      (Sigma.desc fun i ↦
        (ψ₀ i).morseAttachingMap (hk i) (h₁.le.trans hε) (hdisc₀ i) (hf₀ i)).hom := by
  rw [← TopCat.hom_ofHom r, ← TopCat.hom_comp]
  exact TopCat.homotopic_of_homotopic_ι_comp fun i ↦ by
    simpa using homotopic_retraction_comp_morseAttachingMap_of_det_pos hf (ψ₀ i) (ψ₁ i) (hk i) h₁
      hε (hdisc₀ i) (hdisc₁ i) (hf₀ i) (hf₁ i) (hp i) (hT i) hcompact hreg r hr (hdet i)

end UnequalLevels

end TauCeti
