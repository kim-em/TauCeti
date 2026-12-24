/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.CharacteristicHomotopy
public import TauCeti.Geometry.Manifold.Morse.Cell.Comparison
public import TauCeti.Geometry.Manifold.Morse.Cell.Width
public import TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Inv
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing families of Morse cell attachments over a compact parameter space

Let $`\psi p i`, for $`p` in a parameter space $`P` and $`i` in an index type $`\iota`, be charts of
$`M` with values in $`\mathbb{R}^n` in which

$`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`,

whose targets contain the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}` and whose
inverses are jointly continuous in $`p` and the point of that disc. Their characteristic maps
$`\chi i : P \times (D^{k i}, \partial D^{k i}) \to (M_{c+\varepsilon}, M_{c-\varepsilon})`,
$`(p, w) \mapsto (\psi p i)^{-1}(\sqrt{\varepsilon} \cdot (w, 0))`, where $`M_a = \{f \le a\}`, and
their attaching maps $`\alpha i : P \times \partial D^{k i} \to M_{c-\varepsilon}` are continuous
families over $`P` ({name}`TauCeti.morseFamilyCharacteristicMap`,
{name}`TauCeti.morseFamilyAttachingMap`). Attaching their cells over each $`p` gives the fiberwise
adjunction space $`(P \times M_{c-\varepsilon}) \cup_\alpha \bigsqcup_i (P \times D^{k i})`
({name}`TauCeti.fiberwiseCellAttachment`), with its comparison map to $`P \times M_{c+\varepsilon}`.

For two such families $`\psi_0` and $`\psi_1` with common centres, whose transitions
$`\psi_0 p i \circ (\psi_1 p i)^{-1}` have derivatives jointly continuous in $`p` near the origin,
and a compact band $`f^{-1}[c - \varepsilon, c]` with no critical point below $`c`, Milnor's
comparison of the two attachments holds continuously over a compact $`P`
({forward}`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellAttachment_morseFamilyAttachingMap`).
There is a fibre homotopy equivalence over $`P` between the two fiberwise adjunction spaces which is
the identity on $`P \times M_{c-\varepsilon}`, which followed by the comparison map of $`\psi_0` is
homotopic to that of $`\psi_1`, and whose two composites are homotopic to the identities; all of
these homotopies are relative to $`P \times M_{c-\varepsilon}` and stay over $`P`.

The characteristic maps of the two families are homotopic as maps of pairs, continuously in $`p`, up
to the polar factors $`g i p` of the negative blocks of the derivatives of the transitions at the
origin ({name}`TauCeti.exists_homotopy_morseFamilyCharacteristicMap_polarFactor`). Since these are
linear isometries, the reattachment map along such a homotopy is a fibre homotopy equivalence
({name}`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellAttachment_of_homotopy`). As at a single
parameter
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Reattachment")}`TauCeti.exists_homotopicRel_morseCellReattachment_comp_of_linearIsometryEquiv`),
and unlike the comparison for arbitrary self-maps of the discs
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Reattachment")}`TauCeti.exists_homotopicRel_morseCellReattachment_comp`),
this needs no deformation of $`M_{c+\varepsilon}` onto the attached cells.

The comparison map
$`\Phi : (P \times M_{c-\varepsilon}) \cup_\alpha \bigsqcup_i (P \times D^{k i}) \to P \times M_{c+\varepsilon}`
of a family $`\psi` is itself a fibre homotopy equivalence over $`P`, relative to
$`P \times M_{c-\varepsilon}`, when $`P` is moreover locally compact and the transitions
$`\varphi i \circ (\psi p i)^{-1}` to a fixed family $`\varphi` of normal-form charts around the
critical points of the compact band $`f^{-1}[c - \varepsilon, c + \varepsilon]` have derivatives
jointly continuous in $`p` near the origin
({forward}`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellComparison_morseFamilyAttachingMap`). The
charts $`\varphi i` only need to contain the closed negative-coordinate disc of radius
$`\sqrt{\varepsilon}`, the admissible width of the single-parameter comparison. No deformation of
$`M_{c+\varepsilon}` depending on $`p` is constructed: the homotopy inverse of the comparison map of
$`\varphi` relative to $`M_{c-\varepsilon}`
({name}`TauCeti.exists_morseCellAttachment_homotopyEquiv`) is applied over every $`p`
({forward}`TauCeti.exists_homotopyEquiv_fiberwiseCellComparison_const`), and both of its homotopies
transfer along the comparison over $`P` above of the cells of $`\psi` with those of the constant
family $`\varphi` ({name}`TauCeti.exists_homotopyRel_comp_fiberwiseCellComparison_id`,
{name}`TauCeti.exists_homotopyRel_fiberwiseCellComparison_comp_id`).

Consequently, for three families $`\psi_0`, $`\psi_1`, $`\psi_2`, any fiberwise reattachment maps
$`E_{01}`, $`E_{12}`, $`E_{02}` between their cell attachments satisfy
$`E_{01} \circ E_{12} \simeq E_{02}` relative to $`P \times M_{c-\varepsilon}` over $`P`
({forward}`TauCeti.exists_homotopyRel_fiberwiseCellReattachment_comp_morseFamilyAttachingMap`), as
for a single parameter
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Reattachment")}`TauCeti.homotopicRel_morseCellReattachment_comp_morseCellReattachment`).
This is the composition law of Milnor's comparison maps for compact families of charts.

## Main results

* {forward}`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellAttachment_morseFamilyAttachingMap`:
  *Milnor's Lemma 3.6 over a compact parameter space.*
* {forward}`TauCeti.exists_homotopyEquiv_fiberwiseCellComparison_const`: the comparison map of a
  fixed admissible chart family, attached over a parameter space, is a homotopy equivalence over it.
* {forward}`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellComparison_morseFamilyAttachingMap`:
  *Milnor's cell attachment theorem over a compact parameter space*, in homotopy form.
* {forward}`TauCeti.exists_homotopyRel_fiberwiseCellReattachment_comp_morseFamilyAttachingMap`:
  Milnor's reattachment maps compose up to homotopy over a compact parameter space.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (Theorem 3.2, Remark 3.3, Theorem 3.5 and Lemma 3.6).
-/

public section

noncomputable section

open Function Set Metric CategoryTheory Limits
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [T2Space M]
  {f : M → ℝ} {c ε : ℝ} {n : ℕ} {P : Type u} [TopologicalSpace P] {ι : Type u}

/-- *Milnor's Lemma 3.6 over a compact parameter space.* Let {lean}`f` be smooth, let {lean}`P` be
compact, and let $`\psi_0 p i` and $`\psi_1 p i`, for $`p : P` and $`i : \iota`, be charts with
common centres in which $`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`, whose targets
contain the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}`, and whose inverses are
jointly continuous in $`p` and the point of that disc. Suppose that on a ball of radius $`r i` about
the origin, contained in the targets of $`\psi_0 p i` and $`\psi_1 p i` and on which the inverses of
$`\psi_0 p i` are jointly continuous in $`p`, the transitions $`\psi_0 p i \circ (\psi_1 p i)^{-1}`
are defined and differentiable, with derivatives $`D i p y` jointly continuous in $`p` and $`y`, and
that the band $`f^{-1}[c - \varepsilon, c]` is compact and contains no critical point below the
level {lean}`c`.

Let $`X_j = (P \times M_{c-\varepsilon}) \cup_{\alpha_j} \bigsqcup_i (P \times D^{k i})` be the
fiberwise adjunction spaces of the attaching families $`\alpha_j i` of the cells of $`\psi_j`, and
$`\Phi_j : X_j \to P \times M_{c+\varepsilon}` their comparison maps. Then there is a fibre homotopy
equivalence $`X_1 \to X_0` over {lean}`P` which is the identity on $`P \times M_{c-\varepsilon}` in
both directions, whose composite with $`\Phi_0` is homotopic to $`\Phi_1`, and whose two composites
are homotopic to the identities, all by homotopies relative to $`P \times M_{c-\varepsilon}` which
stay over {lean}`P`. -/
theorem exists_fiberHomotopyEquiv_fiberwiseCellAttachment_morseFamilyAttachingMap [CompactSpace P]
    (hfs : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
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
    ∃ Ψ : FiberHomotopyEquiv
        (fiberwiseCellAttachmentProj
          (morseFamilyAttachingMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁)).hom
        (fiberwiseCellAttachmentProj
          (morseFamilyAttachingMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀)).hom,
      (∀ x, Ψ.toFun (fiberwiseCellAttachmentIncl _ x) = fiberwiseCellAttachmentIncl _ x) ∧
      (∀ x, Ψ.invFun (fiberwiseCellAttachmentIncl _ x) = fiberwiseCellAttachmentIncl _ x) ∧
      (∃ G : ((fiberwiseCellComparison (morseFamilyAttachingMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀)
            (morseFamilyCharacteristicMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀)
            (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₀ k hk hε.le hdisc₀ hf₀
              hs₀)).hom.comp Ψ.toFun).HomotopyRel
          (fiberwiseCellComparison (morseFamilyAttachingMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁)
            (morseFamilyCharacteristicMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁)
            (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₁ k hk hε.le hdisc₁ hf₁
              hs₁)).hom
          (range (fiberwiseCellAttachmentIncl _)),
        ∀ t y, (G (t, y)).1 = fiberwiseCellAttachmentProj _ y) ∧
      (∃ G : (Ψ.invFun.comp Ψ.toFun).HomotopyRel (ContinuousMap.id _)
          (range (fiberwiseCellAttachmentIncl _)),
        ∀ t y, fiberwiseCellAttachmentProj _ (G (t, y)) = fiberwiseCellAttachmentProj _ y) ∧
      ∃ G : (Ψ.toFun.comp Ψ.invFun).HomotopyRel (ContinuousMap.id _)
          (range (fiberwiseCellAttachmentIncl _)),
        ∀ t y, fiberwiseCellAttachmentProj _ (G (t, y)) = fiberwiseCellAttachmentProj _ y := by
  -- For each `i`, the polar factors `g i p` and a homotopy `K i : χ₁ i ≃ χ₀ i ∘ g i` over `P`.
  obtain ⟨g, -, hg, K, hK⟩ := exists_homotopy_morseFamilyCharacteristicMap_polarFactor hfs ψ₀ ψ₁
    k hk hε hdisc₀ hdisc₁ hf₀ hf₁ hs₀ hs₁ hp hr hrt₀ hrt₁ hrs₀ htr hT hD hcompact hreg
  exact exists_fiberHomotopyEquiv_fiberwiseCellAttachment_of_homotopy _ _ _ _
    (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₀ k hk hε.le hdisc₀ hf₀ hs₀)
    (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₁ k hk hε.le hdisc₁ hf₁ hs₁) g hg K hK


section Reference

omit [T2Space M]

/-! ### Cells of a fixed chart family, attached over $`P`

The cells of a single chart family $`\varphi` attached over every $`p` give the fiberwise adjunction
space of the constant family {forward_lean}`fun _ ↦ φ`. Its attaching maps factor through those of
the cell attachment of $`\varphi`, and its characteristic maps through the comparison map of
$`\varphi`, so homotopy inverses relative to $`M_{c-\varepsilon}` of the comparison map of
$`\varphi` give homotopy inverses over $`P` of the comparison map of the constant family
({name}`TauCeti.exists_homotopyRel_fiberwiseCellAttachmentOfProd_comp_fiberwiseCellComparison`,
{name}`TauCeti.exists_homotopyRel_fiberwiseCellComparison_comp_fiberwiseCellAttachmentOfProd`). -/

variable (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)

/-- The attaching maps of the constant family {lean}`fun _ ↦ φ` are those of the cells of {lean}`φ`,
followed by the inclusion of $`M_{c-\varepsilon}` into $`M_{c+\varepsilon}`. -/
private theorem morseFamilyAttachingMap_const_eq_sigmaDesc (i : ι) (p : P)
    (s : TopCat.diskBoundary.{u} (k i)) :
    morseFamilyAttachingMap (fun _ : P ↦ φ) k hk hε (fun _ ↦ hdisc) (fun _ ↦ hf)
        (continuousOn_symm_const φ hdisc) i (p, s) =
      (sublevelInclusionHomeomorph f (c - ε) (c + ε) (by linarith)).toContinuousMap
        ((Sigma.desc fun i ↦ (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i))
          (Sigma.ι (fun i ↦ TopCat.diskBoundary.{u} (k i)) i s)) := by
  rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
  exact morseFamilyAttachingMap_const_apply φ k hk hε hdisc hf i p s

/-- The characteristic maps of the constant family {lean}`fun _ ↦ φ` are, over every {lean}`p`, the
comparison map of {lean}`φ` on its cells. -/
private theorem morseCellComparison_sigmaDesc_morseCellAttachmentCell (i : ι) (p : P)
    (w : TopCat.disk.{u} (k i)) :
    morseCellComparison φ k hk hε hdisc hf (Sigma.desc (morseCellAttachmentCell φ k hk hε hdisc hf)
        (Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i w)) =
      morseFamilyCharacteristicMap (fun _ : P ↦ φ) k hk hε (fun _ ↦ hdisc) (fun _ ↦ hf)
        (continuousOn_symm_const φ hdisc) i (p, w) := by
  have h := ConcreteCategory.congr_hom
    (Sigma.ι_comp_desc (morseCellAttachmentCell φ k hk hε hdisc hf) i) w
  rw [ConcreteCategory.comp_apply] at h
  rw [h, morseFamilyCharacteristicMap_apply]
  exact ConcreteCategory.congr_hom
    (morseCellAttachmentCell_comp_morseCellComparison φ k hk hdisc hf hε i) w

end Reference

section FiberHomotopyEquiv

open unitInterval

/-- *Milnor's cell attachment theorem for a fixed chart family, over a parameter space.* Let
{lean}`f` be smooth, and let $`\varphi i` be finitely many normal-form charts with disjoint sources
around the critical points of a compact band $`f^{-1}[c - \varepsilon, c + \varepsilon]`, in which
$`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2` and whose targets contain the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}`. Attach their cells over every point of a
locally compact space {lean}`P`, and let
$`\Phi : (P \times M_{c-\varepsilon}) \cup_\alpha \bigsqcup_i (P \times D^{k i}) \to P \times M_{c+\varepsilon}`
be the comparison map of this constant family.

Then $`\Phi` has a homotopy inverse $`g` over {lean}`P` which is the identity on
$`P \times M_{c-\varepsilon}`: $`g \circ \Phi` is homotopic to the identity relative to
$`P \times M_{c-\varepsilon}`, and $`\Phi \circ g` relative to the points over $`M_{c-\varepsilon}`,
by homotopies over {lean}`P`. It is $`(p, y) \mapsto (p, g_0 y)` for the homotopy inverse $`g_0` at
a single parameter ({name}`TauCeti.exists_morseCellAttachment_homotopyEquiv`). -/
theorem exists_homotopyEquiv_fiberwiseCellComparison_const [LocallyCompactSpace P] [Finite ι]
    (hfs : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (φ : ι → PartialDiffeomorph Iₘ 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (φ i).source) :
    ∃ g : C(P × {x | f x ≤ c + ε}, fiberwiseCellAttachment (morseFamilyAttachingMap
        (fun (_ : P) i ↦ (φ i).toOpenPartialHomeomorph) k hk hε.le (fun _ ↦ hdisc) (fun _ ↦ hf)
        (continuousOn_symm_const _ hdisc))),
      (∀ y, fiberwiseCellAttachmentProj _ (g y) = y.1) ∧
      (∀ p (y : {y : {x | f x ≤ c + ε} | f y ≤ c - ε}),
        g (p, y) = fiberwiseCellAttachmentIncl _ (p, y)) ∧
      (∃ G : (g.comp (fiberwiseCellComparison _
            (morseFamilyCharacteristicMap (fun (_ : P) i ↦ (φ i).toOpenPartialHomeomorph) k hk
              hε.le (fun _ ↦ hdisc) (fun _ ↦ hf) (continuousOn_symm_const _ hdisc))
            (morseFamilyCharacteristicMap_diskBoundaryInclusion _ _ _ _ _ _ _)).hom).HomotopyRel
          (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl _)),
        ∀ t y, fiberwiseCellAttachmentProj _ (G (t, y)) = fiberwiseCellAttachmentProj _ y) ∧
      ∃ G : ((fiberwiseCellComparison _
            (morseFamilyCharacteristicMap (fun (_ : P) i ↦ (φ i).toOpenPartialHomeomorph) k hk
              hε.le (fun _ ↦ hdisc) (fun _ ↦ hf) (continuousOn_symm_const _ hdisc))
            (morseFamilyCharacteristicMap_diskBoundaryInclusion _ _ _ _ _ _ _)).hom.comp
          g).HomotopyRel (ContinuousMap.id _) {y | f y.2 ≤ c - ε},
        ∀ t y, (G (t, y)).1 = y.1 := by
  set φ' := fun i ↦ (φ i).toOpenPartialHomeomorph
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    exists_morseCellAttachment_homotopyEquiv hfs φ hφ k hk hε hdisc hf hcompact hcrit
  -- The cells of the constant family factor through the cell attachment `X` of `φ`, whose
  -- comparison map has the homotopy inverse `g`; `(p, y) ↦ (p, g y)` is one over `P`.
  have hX := isPushout_morseCellAttachment φ' k hk hdisc hf hε.le
  have he := morseFamilyAttachingMap_const_eq_sigmaDesc (P := P) φ' k hk hε.le hdisc hf
  have hz (z : {x | f x ≤ c - ε}) :
      ((sublevelInclusionHomeomorph f (c - ε) (c + ε) (by linarith)).toContinuousMap z :
        {x | f x ≤ c + ε}) = sublevelInclusion f (c - ε) (c + ε) (by linarith) z := by
    rw [Homeomorph.coe_toContinuousMap, coe_sublevelInclusionHomeomorph_apply]
  have hΦZ (z : {x | f x ≤ c - ε}) :=
    (morseCellComparison_morseCellAttachmentIncl φ' k hk hdisc hf hε.le z).trans (hz z).symm
  have hΦχ := morseCellComparison_sigmaDesc_morseCellAttachmentCell (P := P) φ' k hk hε.le hdisc hf
  have hes := (sublevelInclusionHomeomorph f (c - ε) (c + ε) (by linarith)).surjective
  refine ⟨(fiberwiseCellAttachmentOfProd _ hX _ he).comp ((ContinuousMap.id P).prodMap g),
    fun y ↦ fiberwiseCellAttachmentProj_fiberwiseCellAttachmentOfProd _ hX _ he (y.1, g y.2),
    fun p y ↦ ?_,
    exists_homotopyRel_fiberwiseCellAttachmentOfProd_comp_fiberwiseCellComparison _ hX _ he _ _ _
      hΦZ hΦχ hes g H₁,
    exists_homotopyRel_fiberwiseCellComparison_comp_fiberwiseCellAttachmentOfProd _ hX _ he _ _ _
      hΦZ hΦχ g H₂⟩
  obtain ⟨z, rfl⟩ := hes y
  exact (congrArg (fun x ↦ fiberwiseCellAttachmentOfProd _ hX _ he (p, g x)) (hz z)).trans
    ((congrArg (fun x ↦ fiberwiseCellAttachmentOfProd _ hX _ he (p, x)) (hg z)).trans
      (fiberwiseCellAttachmentOfProd_apply_inl _ hX _ he p z))

/-- *Milnor's cell attachment theorem over a compact parameter space.* Let {lean}`f` be smooth, and
let $`\varphi i` be normal-form charts with disjoint sources around the critical points of a compact
band $`f^{-1}[c - \varepsilon, c + \varepsilon]`, in which
$`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2` and whose targets contain the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}`. Let $`\psi p i`, for $`p` in a compact,
locally compact space {lean}`P`, be normal-form charts with the same centres, whose targets contain
the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}` and whose inverses are jointly
continuous in $`p` and the point of that disc. Suppose that on a ball of radius $`r i` about the
origin, contained in the targets of the $`\psi p i`, the transitions
$`\varphi i \circ (\psi p i)^{-1}` are defined and differentiable, with derivatives $`D i p y`
jointly continuous in $`p` and $`y`.

Then the comparison map
$`\Phi : (P \times M_{c-\varepsilon}) \cup_\alpha \bigsqcup_i (P \times D^{k i}) \to P \times M_{c+\varepsilon}`
of the cells of the family {lean}`ψ` is a fibre homotopy equivalence over {lean}`P`. Its homotopy
inverse $`\theta` composed with $`\Phi` is homotopic to the identity relative to
$`P \times M_{c-\varepsilon}`, and $`\Phi \circ \theta` is homotopic to the identity relative to the
points of $`P \times M_{c+\varepsilon}` over $`M_{c-\varepsilon}`, by homotopies over {lean}`P`. -/
theorem exists_fiberHomotopyEquiv_fiberwiseCellComparison_morseFamilyAttachingMap [CompactSpace P]
    [LocallyCompactSpace P] [Finite ι] (hfs : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (φ : ι → PartialDiffeomorph Iₘ 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hdiscφ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hfφ : ∀ i, ∀ y ∈ (φ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (φ i).source)
    (ψ : P → ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hdisc : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ p i).target)
    (hf : ∀ p i, ∀ y ∈ (ψ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ p i y j ^ 2)
    (hs : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))
    (hp : ∀ p i, (φ i).toOpenPartialHomeomorph.symm 0 = (ψ p i).symm 0) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hrt : ∀ p i, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (ψ p i).target)
    (htr : ∀ p i, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (ψ p i).symm ⁻¹' (φ i).source)
    {D : ι → P → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : ∀ p i, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r i),
      HasFDerivAt (fun z ↦ φ i ((ψ p i).symm z)) (D i p y) y)
    (hD : ∀ i, ContinuousOn (Function.uncurry (D i)) (univ ×ˢ ball 0 (r i))) :
    ∃ Θ : FiberHomotopyEquiv
        (fiberwiseCellAttachmentProj (morseFamilyAttachingMap ψ k hk hε.le hdisc hf hs)).hom
        (ContinuousMap.fst : C(P × {x : M | f x ≤ c + ε}, P)),
      Θ.toFun = (fiberwiseCellComparison (morseFamilyAttachingMap ψ k hk hε.le hdisc hf hs)
          (morseFamilyCharacteristicMap ψ k hk hε.le hdisc hf hs)
          (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ k hk hε.le hdisc hf hs)).hom ∧
      (∃ G : (Θ.invFun.comp Θ.toFun).HomotopyRel (ContinuousMap.id _)
          (range (fiberwiseCellAttachmentIncl (morseFamilyAttachingMap ψ k hk hε.le hdisc hf hs))),
        ∀ t y, fiberwiseCellAttachmentProj _ (G (t, y)) = fiberwiseCellAttachmentProj _ y) ∧
      ∃ G : (Θ.toFun.comp Θ.invFun).HomotopyRel (ContinuousMap.id _) {y | f y.2 ≤ c - ε},
        ∀ t y, (G (t, y)).1 = y.1 := by
  -- Compare on balls which lie in the targets of the charts `φ i`.
  choose r' hr' hsub using fun i ↦ Metric.mem_nhds_iff.1 (Filter.inter_mem
    (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (hr i)) ((φ i).open_target.mem_nhds
      (hdiscφ i ⟨mem_closedBall_self (Real.sqrt_nonneg _), fun _ _ ↦ rfl⟩)))
  have hsubφ (i : ι) := (hsub i).trans inter_subset_right
  replace hsub (i : ι) := (hsub i).trans inter_subset_left
  -- The band `f⁻¹[c - ε, c)` has no critical points, since those of `f⁻¹[c - ε, c + ε]` lie in the
  -- charts `φ i`, where they lie on the level `c`.
  have hreg (x : M) (h₁ : c - ε ≤ f x) (h₂ : f x < c) : mfderiv Iₘ 𝓘(ℝ) f x ≠ 0 :=
    mfderiv_ne_zero_of_apply_ne hfφ hcrit h₁ (by linarith) h₂.ne
  -- Milnor's Lemma 3.6 over `P`: a fibre homotopy equivalence `Ψ` from the cell attachment of `ψ`
  -- to that of the constant family `φ`, compatible with the comparison maps.
  obtain ⟨Ψ, hΨ, hΨ', ⟨K, hK⟩, ⟨K', hK'⟩, ⟨K'', hK''⟩⟩ :=
    exists_fiberHomotopyEquiv_fiberwiseCellAttachment_morseFamilyAttachingMap hfs
      (fun _ i ↦ (φ i).toOpenPartialHomeomorph) ψ k hk hε (fun _ ↦ hdiscφ) hdisc (fun _ ↦ hfφ) hf
      (continuousOn_symm_const _ hdiscφ) hs hp hr' (fun _ ↦ hsubφ)
      (fun p i ↦ (hsub i).trans (hrt p i))
      (continuousOn_symm_const (fun i ↦ (φ i).toOpenPartialHomeomorph) hsubφ)
      (fun p i ↦ (hsub i).trans (htr p i)) (fun p i y hy ↦ hT p i y (hsub i hy))
      (fun i ↦ (hD i).mono (prod_mono subset_rfl (hsub i)))
      (hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
        (preimage_mono (Icc_subset_Icc_right (by linarith)))) hreg
  -- The homotopy inverse `g` over `P` of the comparison map of the constant family `φ`.
  obtain ⟨g, hgP, hgle, ⟨G₁, hG₁⟩, ⟨G₂, hG₂⟩⟩ :=
    exists_homotopyEquiv_fiberwiseCellComparison_const (P := P) hfs φ hφ k hk hε hdiscφ hfφ
      hcompact hcrit
  -- Both homotopies of `g` transfer along `Ψ`, so `Ψ⁻¹ ∘ g` is a homotopy inverse over `P`.
  have hΨP (y) := DFunLike.congr_fun Ψ.comp_toFun y
  have hΨ'P (y) := DFunLike.congr_fun Ψ.comp_invFun y
  obtain ⟨A, hA⟩ := exists_homotopyRel_comp_fiberwiseCellComparison_id _ _ _ _ _ _ Ψ.toFun
    Ψ.invFun hΨ hΨP hΨ'P K hK K' hK' g hgP G₁ hG₁
  obtain ⟨B, hB⟩ := exists_homotopyRel_fiberwiseCellComparison_comp_id _ _ _ _ _ _ Ψ.toFun
    Ψ.invFun hΨ'P K hK g hgP hΨ' K'' hK''
    (fun y hy ↦ ⟨(y.1, ⟨y.2, hy⟩), (hgle y.1 ⟨y.2, hy⟩).symm⟩) G₂ hG₂
  refine ⟨
    { toFun := _
      invFun := Ψ.invFun.comp g
      comp_toFun := ContinuousMap.ext fun y ↦ fst_fiberwiseCellComparison ..
      comp_invFun := ContinuousMap.ext fun y ↦ (hΨ'P (g y)).trans (hgP y)
      left_inv := ⟨{ toHomotopy := A.toHomotopy, prop' := fun t ↦ ContinuousMap.ext (hA t) }⟩
      right_inv := ⟨{ toHomotopy := B.toHomotopy, prop' := fun t ↦ ContinuousMap.ext (hB t) }⟩ },
    rfl, ⟨A, hA⟩, ⟨B, hB⟩⟩

/-- *Milnor's reattachment maps compose over a compact parameter space.* Let {lean}`ψ₀`, {lean}`ψ₁`,
{lean}`ψ₂` be three families over a compact, locally compact {lean}`P` of normal-form charts with
the same indices $`k i`, whose targets contain the closed negative-coordinate disc of radius
$`\sqrt{\varepsilon}` and whose inverses are jointly continuous in $`p` and the point of that disc,
with {lean}`ψ₀` compared with a fixed family {lean}`φ` of normal-form charts around the critical
points of the compact band $`f^{-1}[c - \varepsilon, c + \varepsilon]` as in
{name}`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellComparison_morseFamilyAttachingMap`. Let
$`E_{01} : X_1 \to X_0`, $`E_{12} : X_2 \to X_1` and $`E_{02} : X_2 \to X_0` be fiberwise
reattachment maps between the cell attachments
$`X_j = (P \times M_{c-\varepsilon}) \cup_{\alpha_j} \bigsqcup_i (P \times D^{k i})` of the three
families, built from any families $`h_{ij}` of self-maps of the discs over {lean}`P` and any
homotopies $`K_{ij} : \chi_j \simeq \chi_i \circ h_{ij}` over {lean}`P` of the characteristic maps
keeping the boundary spheres in $`M_{c-\varepsilon}`. Then $`E_{01} \circ E_{12}` is homotopic to
$`E_{02}` relative to $`P \times M_{c-\varepsilon}` through maps over {lean}`P`. Since
$`0 < \varepsilon`, the homotopies $`K_{ij}` force the maps $`h_{ij}` to preserve the boundary
spheres
({name}`TauCeti.mapsTo_range_diskBoundaryInclusion_of_homotopy_morseFamilyCharacteristicMap`).

No relation between the self-maps $`h_{01} \circ h_{12}` and {lean}`h₀₂` of the discs is assumed:
the comparison map of {lean}`ψ₀` has a homotopy inverse over {lean}`P`, so a reattachment map into
the attachment of {lean}`ψ₀` is determined up to homotopy by the cells it starts from. -/
theorem exists_homotopyRel_fiberwiseCellReattachment_comp_morseFamilyAttachingMap [CompactSpace P]
    [LocallyCompactSpace P] [Finite ι] (hfs : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (φ : ι → PartialDiffeomorph Iₘ 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hdiscφ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hfφ : ∀ i, ∀ y ∈ (φ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (φ i).source)
    (ψ₀ ψ₁ ψ₂ : P → ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (hdisc₀ : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₀ p i).target)
    (hdisc₁ : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₁ p i).target)
    (hdisc₂ : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ₂ p i).target)
    (hf₀ : ∀ p i, ∀ y ∈ (ψ₀ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₀ p i y j ^ 2)
    (hf₁ : ∀ p i, ∀ y ∈ (ψ₁ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₁ p i y j ^ 2)
    (hf₂ : ∀ p i, ∀ y ∈ (ψ₂ p i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ₂ p i y j ^ 2)
    (hs₀ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₀ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))
    (hs₁ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₁ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))
    (hs₂ : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ₂ q.1 i).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))
    (hp : ∀ p i, (φ i).toOpenPartialHomeomorph.symm 0 = (ψ₀ p i).symm 0) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i)
    (hrt₀ : ∀ p i, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (ψ₀ p i).target)
    (htr : ∀ p i, ball (0 : EuclideanSpace ℝ (Fin n)) (r i) ⊆ (ψ₀ p i).symm ⁻¹' (φ i).source)
    {D : ι → P → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : ∀ p i, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r i),
      HasFDerivAt (fun z ↦ φ i ((ψ₀ p i).symm z)) (D i p y) y)
    (hD : ∀ i, ContinuousOn (Function.uncurry (D i)) (univ ×ˢ ball 0 (r i)))
    (h₀₁ h₁₂ h₀₂ : ∀ i, C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
    (K₀₁ : ∀ i, (morseFamilyCharacteristicMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁ i).Homotopy
      ((morseFamilyCharacteristicMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀ i).comp
        (ContinuousMap.fst.prodMk (h₀₁ i))))
    (hK₀₁ : ∀ i t p s, f (K₀₁ i (t, (p, TopCat.diskBoundaryInclusion (k i) s))) ≤ c - ε)
    (K₁₂ : ∀ i, (morseFamilyCharacteristicMap ψ₂ k hk hε.le hdisc₂ hf₂ hs₂ i).Homotopy
      ((morseFamilyCharacteristicMap ψ₁ k hk hε.le hdisc₁ hf₁ hs₁ i).comp
        (ContinuousMap.fst.prodMk (h₁₂ i))))
    (hK₁₂ : ∀ i t p s, f (K₁₂ i (t, (p, TopCat.diskBoundaryInclusion (k i) s))) ≤ c - ε)
    (K₀₂ : ∀ i, (morseFamilyCharacteristicMap ψ₂ k hk hε.le hdisc₂ hf₂ hs₂ i).Homotopy
      ((morseFamilyCharacteristicMap ψ₀ k hk hε.le hdisc₀ hf₀ hs₀ i).comp
        (ContinuousMap.fst.prodMk (h₀₂ i))))
    (hK₀₂ : ∀ i t p s, f (K₀₂ i (t, (p, TopCat.diskBoundaryInclusion (k i) s))) ≤ c - ε) :
    ∃ G : (fiberwiseCellReattachment _ _ _ _
          (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₁ k hk hε.le hdisc₁ hf₁ hs₁)
          (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₂ k hk hε.le hdisc₂ hf₂ hs₂) h₁₂
          (fun i p ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseFamilyCharacteristicMap
            (hε := hε) (K := K₁₂ i) (p := p) (hK := fun t s ↦ hK₁₂ i t p s)) K₁₂ hK₁₂ ≫
        fiberwiseCellReattachment _ _ _ _
          (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₀ k hk hε.le hdisc₀ hf₀ hs₀)
          (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₁ k hk hε.le hdisc₁ hf₁ hs₁) h₀₁
          (fun i p ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseFamilyCharacteristicMap
            (hε := hε) (K := K₀₁ i) (p := p) (hK := fun t s ↦ hK₀₁ i t p s))
          K₀₁ hK₀₁).hom.HomotopyRel
        (fiberwiseCellReattachment _ _ _ _
          (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₀ k hk hε.le hdisc₀ hf₀ hs₀)
          (morseFamilyCharacteristicMap_diskBoundaryInclusion ψ₂ k hk hε.le hdisc₂ hf₂ hs₂) h₀₂
          (fun i p ↦ mapsTo_range_diskBoundaryInclusion_of_homotopy_morseFamilyCharacteristicMap
            (hε := hε) (K := K₀₂ i) (p := p) (hK := fun t s ↦ hK₀₂ i t p s)) K₀₂ hK₀₂).hom
        (range (fiberwiseCellAttachmentIncl
          (morseFamilyAttachingMap ψ₂ k hk hε.le hdisc₂ hf₂ hs₂))),
      ∀ t y, fiberwiseCellAttachmentProj _ (G (t, y)) = fiberwiseCellAttachmentProj _ y := by
  obtain ⟨Θ, hΘ, ⟨G, hG⟩, -⟩ :=
    exists_fiberHomotopyEquiv_fiberwiseCellComparison_morseFamilyAttachingMap hfs φ hφ k hk hε
      hdiscφ hfφ hcompact hcrit ψ₀ hdisc₀ hf₀ hs₀ hp hr hrt₀ htr hT hD
  exact exists_homotopyRel_fiberwiseCellReattachment_comp_fiberwiseCellReattachment _ _ _ _ _ _ _
    _ _ h₀₁ h₁₂ h₀₂ _ _ _ K₀₁ hK₀₁ K₁₂ hK₁₂ K₀₂ hK₀₂ Θ.invFun
    (ContinuousMap.congr_fun Θ.comp_invFun) (G.cast (by rw [hΘ]) rfl) hG

end FiberHomotopyEquiv

end TauCeti
