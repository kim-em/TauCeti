/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Attaching maps of Morse cells in homology under a change of chart

Let $`\psi_0` and $`\psi_1` be two normal-form charts of index $`m + 1` at a critical point of a
function $`f`, with characteristic maps
$`\chi_0, \chi_1 : (D^{m+1}, \partial D^{m+1}) \to (M_{c+\varepsilon}, M_{c-\varepsilon})` and
attaching maps $`\alpha_0, \alpha_1 : \partial D^{m+1} \to M_{c-\varepsilon}`, where
$`M_a = \{f \le a\}`. In Milnor's comparison of the two charts, the characteristic maps are related
by a homotopy of maps of pairs from $`\chi_1` to $`\chi_0 \circ g` for an orthogonal map $`g` of
$`\mathbb{R}^{m+1}`, the polar factor of the negative block of the derivative of the transition. On
the boundary sphere such a homotopy is a homotopy from $`\alpha_1` to $`\alpha_0 \circ g`
({name}`TauCeti.homotopic_morseAttachingMap_diskBoundaryMap_comp`).

The boundary map of $`g` has degree $`\operatorname{sign}(\det g) = \pm1`: it acts on the reduced
homology $`\tilde{H}_m(\partial D^{m+1})` by that sign
({name}`TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryMap`). So the maps induced by the two
attaching maps on reduced homology, with coefficients in any abelian category with coproducts,
differ by the sign of $`\det g`
({forward}`TauCeti.reducedSingularHomologyFunctor_map_morseAttachingMap_eq_sign_det_smul`). In
particular, an orientation-reversing change of chart, $`\det g = -1`, changes the sign of the
attaching map in homology
({forward}`TauCeti.reducedSingularHomologyFunctor_map_morseAttachingMap_of_det_eq_neg_one`), and an
orientation-preserving one does not. This holds in every index $`m + 1 \ge 1`. For index $`1` the
sphere $`\partial D^1` consists of two points, $`g = -1`, and the attaching maps are related by the
swap of the two points
({name}`TauCeti.homotopic_morseAttachingMap_diskBoundaryNeg_comp_of_det_eq_neg_one`); on
$`\tilde{H}_0(\partial D^1)` the swap acts by $`-1`.

## Main results

* {forward}`TauCeti.reducedSingularHomologyFunctor_map_morseAttachingMap_eq_sign_det_smul`: the
  attaching maps of two charts related by $`g` agree on reduced homology up to the sign of
  $`\det g`.
* {forward}`TauCeti.reducedSingularHomologyFunctor_map_morseAttachingMap_of_det_eq_neg_one`: if
  $`\det g = -1`, the attaching maps induce opposite maps on reduced homology.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 2.2, properties of
  the degree.
-/

public section

open CategoryTheory Limits Metric

universe u v w

namespace TauCeti

variable {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
  {M : Type u} [TopologicalSpace M] {n m : ℕ} {f : M → ℝ} {c ε : ℝ}
  {ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hk : m + 1 ≤ n)
  (hε : 0 ≤ ε)
  (hdisc₀ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, m + 1 ≤ j.val → y j = 0} ⊆ ψ₀.target)
  (hdisc₁ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, m + 1 ≤ j.val → y j = 0} ⊆ ψ₁.target)
  (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < m + 1 then -1 else 1) * ψ₀ y j ^ 2)
  (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < m + 1 then -1 else 1) * ψ₁ y j ^ 2)
  {g : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))}

/-- *A change of chart multiplies the attaching map in homology by the sign of its orientation.* Let
$`\chi_0` and $`\chi_1` be the characteristic maps of the cells of two normal-form charts of index
$`m + 1`, and suppose $`\chi_1` is homotopic, as a map of pairs into
$`(M_{c+\varepsilon}, M_{c-\varepsilon})`, to $`\chi_0 \circ g` for a linear isometry {lean}`g` of
$`\mathbb{R}^{m+1}`. Then the attaching maps
$`\alpha_0, \alpha_1 : \partial D^{m+1} \to M_{c-\varepsilon}` satisfy
$`\alpha_{1*} = \operatorname{sign}(\det g) \cdot \alpha_{0*}` on the reduced homology
$`\tilde{H}_m`. -/
theorem reducedSingularHomologyFunctor_map_morseAttachingMap_eq_sign_det_smul
    (K : (ψ₁.morseCharacteristicMap hk hε hdisc₁ hf₁).hom.Homotopy
      (g.diskMap ≫ ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀).hom)
    (hK : ∀ t (s : TopCat.diskBoundary.{u} (m + 1)),
      f (K (t, TopCat.diskBoundaryInclusion (m + 1) s)) ≤ c - ε) :
    (reducedSingularHomologyFunctor R m).map (ψ₁.morseAttachingMap hk hε hdisc₁ hf₁) =
      (SignType.sign (LinearMap.det g.toLinearMap) : ℤ) •
        (reducedSingularHomologyFunctor R m).map (ψ₀.morseAttachingMap hk hε hdisc₀ hf₀) := by
  rw [reducedSingularHomologyFunctor_map_eq_of_homotopy R
      (homotopic_morseAttachingMap_diskBoundaryMap_comp hk hε hdisc₀ hdisc₁ hf₀ hf₁ K hK).some m,
    Functor.map_comp, reducedSingularHomologyFunctor_map_diskBoundaryMap, Preadditive.zsmul_comp,
    Category.id_comp]

/-- *An orientation-reversing change of chart negates the attaching map in homology.* Let $`\chi_0`
and $`\chi_1` be the characteristic maps of the cells of two normal-form charts of index $`m + 1`,
and suppose $`\chi_1` is homotopic, as a map of pairs into
$`(M_{c+\varepsilon}, M_{c-\varepsilon})`, to $`\chi_0 \circ g` for a linear isometry {lean}`g` of
$`\mathbb{R}^{m+1}` with $`\det g = -1`. Then the attaching maps
$`\alpha_0, \alpha_1 : \partial D^{m+1} \to M_{c-\varepsilon}` induce opposite maps
$`\alpha_{1*} = -\alpha_{0*}` on the reduced homology $`\tilde{H}_m`: the boundary map of {lean}`g`
has degree $`-1`. -/
theorem reducedSingularHomologyFunctor_map_morseAttachingMap_of_det_eq_neg_one
    (hg : LinearMap.det g.toLinearMap = -1)
    (K : (ψ₁.morseCharacteristicMap hk hε hdisc₁ hf₁).hom.Homotopy
      (g.diskMap ≫ ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀).hom)
    (hK : ∀ t (s : TopCat.diskBoundary.{u} (m + 1)),
      f (K (t, TopCat.diskBoundaryInclusion (m + 1) s)) ≤ c - ε) :
    (reducedSingularHomologyFunctor R m).map (ψ₁.morseAttachingMap hk hε hdisc₁ hf₁) =
      -(reducedSingularHomologyFunctor R m).map (ψ₀.morseAttachingMap hk hε hdisc₀ hf₀) := by
  rw [reducedSingularHomologyFunctor_map_morseAttachingMap_eq_sign_det_smul R hk hε hdisc₀ hdisc₁
    hf₀ hf₁ K hK, hg]
  simp

end TauCeti
