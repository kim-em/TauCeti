/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.DegreeRaising
public import TauCeti.AlgebraicTopology.Sphere.Stiefel.DoubleLoop
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree-raising map on the double loops swept by orthonormal two-frames

Let $`p` be a point of the unit sphere $`S^n` of a real inner product space $`E`, and let
$`\Sigma_p = V_2(p^\perp)` be the Stiefel manifold of orthonormal two-frames of the tangent space
$`p^\perp`. Barraud–Damian–Humilière–Oancea (Example 6.16) attach to each frame $`x` a double loop
$`\sigma_x` at $`p` ({name}`TauCeti.stiefelDoubleLoop`), and their Proposition 6.17 asserts that the
class $`\sigma_{p^*}[\Sigma_p] \in H_{2n-3}(\Omega^2S^n)` is nonzero for even $`n`. Its proof
applies the degree-raising map $`\beta_* : H_*(\Omega^2S^n) \to H_{*+1}(\Omega S^n)`
({name}`TauCeti.degreeRaising`) and computes

$`\beta_* \sigma_{p^*}[\Sigma_p] = (\alpha \circ \tau)_*[\Sigma_p \times S^1]`,

where $`\tau : \Sigma_p \times S^1 \to S^{n-1} \times S^{n-1}` is the Stiefel rotation family
({name}`TauCeti.stiefelRotationFamily`) and $`\alpha (u, w) = \gamma_w \cdot \gamma_u^{-1}` is the
loop going to $`-p` along the meridian in the direction $`w` and back along the meridian in the
direction $`u` ({name}`TauCeti.meridianLoop`). This file proves this identity, for every class of
$`\Sigma_p` and every commutative coefficient ring.

The degree-raising map sends the image $`\mathcal{l}_* c` of a class under a family
$`\mathcal{l} : A \to \Omega^2X` of double loops to the image of $`[S^1] \times c` under the
evaluation $`S^1 \times A \to \Omega X`, $`(z, a) \mapsto \mathcal{l} a (z)`
({name}`TauCeti.map_comp_degreeRaising_eq_evalCircle`). For the family $`\sigma`, this evaluation is
the map $`A \times S^1 \to \Omega X` of the loops of loops $`\sigma_x` with the factors exchanged
({name}`TauCeti.BasedTopologicalSpace.evalCircle_comp_prodMap`), and that map is homotopic to
$`\alpha \circ \tau` ({name}`TauCeti.homotopic_loopFamilyCircleMap_stiefelDoubleLoop`), so the two
maps agree on homology. The cross product is taken with the fundamental class of the circle on the
left, as in the definition of $`\beta_*`, so $`\alpha \circ \tau` appears composed with the exchange
of factors $`S^1 \times \Sigma_p \to \Sigma_p \times S^1`.

## Main results

* {forward}`TauCeti.map_stiefelDoubleLoop_comp_degreeRaising`: $`\beta_*(\sigma_{p^*} c)` is the
  image of $`[S^1] \times c` under $`\alpha \circ \tau`, composed with the exchange of factors.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2, Example 6.16 and the proof of
  Proposition 6.17.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Metric

namespace TauCeti

variable (R : Type) [CommRing R] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (p : sphere (0 : E) 1) (q n : ℕ) (h : 1 + q = n)

/-- *The degree-raising map on the Stiefel double loops* (Barraud–Damian–Humilière–Oancea, proof of
Proposition 6.17). For the family $`\sigma_p : V_2(p^\perp) \to \Omega^2S^n` of double loops
({name}`TauCeti.stiefelDoubleLoop`) and a class $`c` of $`V_2(p^\perp)`, the degree-raising map
sends $`\sigma_{p^*} c` to the image of $`[S^1] \times c` under $`\alpha \circ \tau`
({name}`TauCeti.meridianLoopRotation`), composed with the exchange of factors
$`S^1 \times V_2(p^\perp) \to V_2(p^\perp) \times S^1`. -/
@[reassoc]
theorem map_stiefelDoubleLoop_comp_degreeRaising :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj (𝟙_ _)).map
        (TopCat.ofHom ⟨stiefelDoubleLoop p, continuous_stiefelDoubleLoop p⟩ :
          TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2) ⟶
            TopCat.of
              ((⟨sphere (0 : E) 1, p⟩ : BasedTopologicalSpace).iteratedLoopSpace 2).carrier) ≫
        degreeRaising (𝟙_ (ModuleCat.{0} R)) ⟨sphere (0 : E) 1, p⟩ q n h =
      (λ_ _).inv ≫ (circleFundamentalClass (𝟙_ (ModuleCat.{0} R)) ▷ _) ≫
        TopCat.singularHomologyCross (C := ModuleCat.{0} R) (TopCat.of Sphere1)
          (TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2)) (𝟙_ _) (𝟙_ _) 1 q n h ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).map
          (λ_ (𝟙_ _)).hom).app _ ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (𝟙_ _)).map
          (TopCat.ofHom ((meridianLoopRotation p).comp ContinuousMap.prodSwap)) := by
  -- The evaluation of the double loops on the circle is the map of the loops of loops `σ_x`,
  -- which is homotopic to `α ∘ τ`.
  rw [map_comp_degreeRaising_eq_evalCircle]
  refine congrArg (fun f ↦ _ ≫ _ ≫ _ ≫ _ ≫ f) ?_
  rw [TopCat.hom_ofHom, BasedTopologicalSpace.evalCircle_comp_prodMap
    (X := ⟨sphere (0 : E) 1, p⟩) (stiefelDoubleLoop p) (continuous_stiefelDoubleLoop p)]
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{0} R)
    ((homotopic_loopFamilyCircleMap_stiefelDoubleLoop p).comp
      (ContinuousMap.Homotopic.refl ContinuousMap.prodSwap)).some _ n

end TauCeti
