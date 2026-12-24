/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Endpoints
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Hom
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SignedEnds
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral digon homotopy

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them and orientation data $`\mathfrak{o}_0` and
$`\mathfrak{o}_1`, and let $`\Phi : \mathbb{R} \to M \to M` be a family of maps, such as the
transition maps of a family of continuations. The signed degree-one map $`K` of the rigid
parametrized intersections of $`\Phi`
({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairDegreeOneSign`) satisfies
$`\partial_1 \circ K + K \circ \partial_0 = E_0 - E_1`, where $`E_0` and $`E_1` are the signed edge
maps of the edges $`\lambda = 0` and $`\lambda = 1`
({name (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_parametrizedEdgeMap_sub)}`signedMorseBoundary_comp_signedDegreeOneMap_add_eq_parametrizedEdgeMap_sub`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`). This file
identifies these edge maps with the integral continuation maps along $`\Phi 0` and $`\Phi 1`, and so
makes $`K` a chain homotopy between the two integral continuation morphisms.

*The edge maps.* Let $`\Theta` be a diffeomorphism of $`M` with $`\Theta = \Phi l`, at which
$`(\lambda, y) \mapsto \Phi(\lambda, y)` is differentiable. Its derivative on a vector $`(0, w)`
with no parameter component is the derivative of $`\Phi l` on $`w`, so the comparison map of a point
$`(l, y)` restricted to the unstable directions is the map $`N_q \circ d\Theta_y \circ F_p` of the
unstable frame $`F_p` of $`p` and the normal coordinates $`N_q` of $`W^s_{X_1}(q)`
({name}`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison_apply_zero_mk`). These are the
maps whose signs the integral continuation coefficients along $`\Theta` count
({name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationCoeff_of_morseIndex_eq`), so the signed
edge map of the edge $`\lambda = l` is the integral continuation map along $`\Theta`
({forward}`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeMap_eq_signedContinuationMap`).

*The edges are Morse–Smale pairs.* When the family has transverse edges
({name}`TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges`), the image under $`d\Theta_y` of the
tangent space of $`W^u_{X_0}(p)` at a point $`y` over an edge spans the tangent space of $`M`
together with the tangent space of $`W^s_{X_1}(q)` at $`\Theta y`. Pulling back along $`\Theta`, the
pair $`(X_0, \Theta^* X_1)` is Morse–Smale
({name}`TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges.isMorseSmalePair_mpullback`), so the
integral continuation maps along $`\Phi 0` and $`\Phi 1` are chain maps
({forward (full := TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges.signedMorseBoundary_comp_signedContinuationMap)}`HasTransverseEdges.signedMorseBoundary_comp_signedContinuationMap`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).

*The digon homotopy.* For a smooth Morse–Smale family with transverse edges, a smooth inverse family
and Morse–Smale pseudo-gradients adapted to Morse functions, the boundary identity reads
$`\partial_1 \circ K + K \circ \partial_0 = \Theta_{0*} - \Theta_{1*}` for the integral continuation
maps along $`\Theta_0 = \Phi 0` and $`\Theta_1 = \Phi 1`
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_signedContinuationMap_sub)}`signedMorseBoundary_comp_signedDegreeOneMap_add_eq_signedContinuationMap_sub`).
The graded maps of $`K` therefore form a chain homotopy from the integral continuation morphism
along $`\Theta_0` to that along $`\Theta_1`
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.signedDigonHomotopy)}`signedDigonHomotopy`),
and the two induce the same map on Morse homology with coefficients in any ring
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.homologyMap_signedContinuationHom_eq)}`homologyMap_signedContinuationHom_eq`),
all three in the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`.
This is the integral counterpart of the mod-two digon homotopy {name}`TauCeti.morseDigonHomotopy`,
for which the edge maps are the mod-two continuation maps by definition.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.signedDigonHomotopy`: the
  chain homotopy between the integral continuation morphisms along the two edges.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeCoeff_eq_signedContinuationCoeff)}`parametrizedEdgeCoeff_eq_signedContinuationCoeff`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeMap_eq_signedContinuationMap)}`parametrizedEdgeMap_eq_signedContinuationMap`:
  the signed edge counts and maps are the integral continuation coefficients and maps.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges.signedMorseBoundary_comp_signedContinuationMap)}`HasTransverseEdges.signedMorseBoundary_comp_signedContinuationMap`:
  along the edges of a family with transverse edges, the integral continuation maps are chain maps.

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_signedContinuationMap_sub)}`signedMorseBoundary_comp_signedDegreeOneMap_add_eq_signedContinuationMap_sub`:
  the boundary identity of the integral digon homotopy, in terms of the integral continuation maps.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.homologyMap_signedContinuationHom_eq)}`homologyMap_signedContinuationHom_eq`:
  the continuation morphisms along the two edges induce the same map on Morse homology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations give chain homotopic continuation
  maps, by counting index $`-1` trajectories in a one-parameter family).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Φ : ℝ → M → M} {l : ℝ} {Θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

/-! ### The edge maps -/

/-- *The signed edge counts are the integral continuation coefficients.* Let {lean}`Θ` be a
diffeomorphism of {lean}`M` which is the map {lean}`Φ l` of the family over the edge $`\lambda = l`,
and suppose that $`(\lambda, y) \mapsto \Phi(\lambda, y)` is differentiable along this edge. Then
the signed count of the points of $`W^u_{X_0}(p) \cap (\Phi l)^{-1} (W^s_{X_1}(q))` is the
coefficient of {lean}`q` in the image of {lean}`p` under the integral continuation map along
{lean}`Θ`. -/
theorem parametrizedEdgeCoeff_eq_signedContinuationCoeff (hΘ : ⇑Θ = Φ l)
    (hd : ∀ y, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (l, y))
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q = hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Θ p q := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
  · rw [parametrizedEdgeCoeff_of_morseIndex_eq hpq,
      signedContinuationCoeff_of_morseIndex_eq hX₀ hX₁ 𝔬₀ 𝔬₁ Θ hpq, hΘ]
    refine finsum_mem_congr rfl fun y _ ↦ ?_
    rw [parametrizedEdgeSign_def]
    exact congrArg ((𝔬₀.orientation p).linearMapSign _) (LinearMap.ext fun v ↦
      parametrizedPairComparison_apply_zero_mk _ _ (𝔬₀.chart p) (𝔬₁.chart q) Φ (hd y) v)
  · rw [parametrizedEdgeCoeff_eq_zero_of_morseIndex_ne hpq,
      signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ hpq]

/-- *The signed edge maps are the integral continuation maps.* If the diffeomorphism {lean}`Θ` of
{lean}`M` is the map {lean}`Φ l` of the family over the edge $`\lambda = l`, and
$`(\lambda, y) \mapsto \Phi(\lambda, y)` is differentiable along this edge, then the signed edge map
of the edge $`\lambda = l` is the integral continuation map along {lean}`Θ`, with coefficients in
any ring {lean}`R`. -/
theorem parametrizedEdgeMap_eq_signedContinuationMap (hΘ : ⇑Θ = Φ l)
    (hd : ∀ y, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (l, y))
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (R : Type*) [Ring R] :
    hX₀.parametrizedEdgeMap hX₁ 𝔬₀ 𝔬₁ Φ l hf₁ R = hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Θ hf₁ R :=
  Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ by
    rw [parametrizedEdgeMap_single_apply, signedContinuationMap_single_apply,
      parametrizedEdgeCoeff_eq_signedContinuationCoeff hΘ hd]

/-! ### The edges of a family with transverse edges -/

/-- *Along the edges of a family with transverse edges, the integral continuation maps are chain
maps.* Let {lean}`X₀` and {lean}`X₁` be Morse–Smale pseudo-gradients adapted to Morse functions, and
{lean}`Θ` a diffeomorphism of {lean}`M` which is the map {lean}`Φ l` of a family with transverse
edges over the edge $`\lambda = l`, along which $`(\lambda, y) \mapsto \Phi(\lambda, y)` is
differentiable, for $`l = 0` or $`l = 1`. Then the integral continuation map along {lean}`Θ`, with
coefficients in any ring {lean}`R`, commutes with the integral Morse boundaries. -/
theorem HasTransverseEdges.signedMorseBoundary_comp_signedContinuationMap
    (hedge : HasTransverseEdges hX₀ hX₁ Φ) (hl : l = 0 ∨ l = 1) (hΘ : ⇑Θ = Φ l)
    (hd : ∀ y, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (l, y))
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (R : Type*) [Ring R] :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Θ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Θ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R :=
  (hedge.isMorseSmalePair_mpullback hl hΘ hd).signedMorseBoundary_comp_signedContinuationMap h₀ h₁
    hf₀ hf₁ 𝔬₀ 𝔬₁

/-! ### The integral digon homotopy -/

namespace IsParametrizedMorseSmalePair

variable {Ψ : ℝ → M → M} {Θ₀ Θ₁ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
  (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
  (hΦΨ : ∀ s w, Φ s (Ψ s w) = w) (hedge : HasTransverseEdges hX₀ hX₁ Φ)
  (hΘ₀ : ⇑Θ₀ = Φ 0) (hΘ₁ : ⇑Θ₁ = Φ 1)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) {R : Type*} [Ring R]

include h h₀ h₁ hΦ hΨ hΨΦ hΦΨ hedge hΘ₀ hΘ₁ in
/-- *The boundary identity of the integral digon homotopy, along the edges.* For a smooth
Morse–Smale family {lean}`Φ` with transverse edges and a smooth inverse family {lean}`Ψ`, between
Morse–Smale pseudo-gradients adapted to Morse functions, the signed degree-one map $`K` of the rigid
parametrized intersections, with coefficients in any ring {lean}`R`, satisfies
$`\partial_1 \circ K + K \circ \partial_0 = \Theta_{0*} - \Theta_{1*}`, where $`\Theta_{0*}` and
$`\Theta_{1*}` are the integral continuation maps along the diffeomorphisms {lean}`Θ₀ = Φ 0` and
{lean}`Θ₁ = Φ 1`. -/
theorem signedMorseBoundary_comp_signedDegreeOneMap_add_eq_signedContinuationMap_sub :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
        (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R +
        signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
          (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Θ₀ hf₁ R -
        hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Θ₁ hf₁ R := by
  have hd (l : ℝ) (y : M) :
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (l, y) :=
    hΦ.mdifferentiable (by simp) _
  rw [← parametrizedEdgeMap_eq_signedContinuationMap hΘ₀ (hd 0) 𝔬₀ 𝔬₁ hf₁ R,
    ← parametrizedEdgeMap_eq_signedContinuationMap hΘ₁ (hd 1) 𝔬₀ 𝔬₁ hf₁ R]
  exact h.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_parametrizedEdgeMap_sub h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge 𝔬₀ 𝔬₁ R

/-- *The integral digon homotopy.* For a smooth Morse–Smale family {lean}`Φ` with transverse edges
and a smooth inverse family, between Morse–Smale pseudo-gradients adapted to Morse functions, the
graded maps of the signed degree-one map of the rigid parametrized intersections, with coefficients
in any ring {lean}`R`, form a chain homotopy from the integral continuation morphism along
{lean}`Θ₀ = Φ 0` to that along {lean}`Θ₁ = Φ 1`. The integral continuation maps along the two edges
are chain maps by
{name}`TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges.signedMorseBoundary_comp_signedContinuationMap`.
-/
noncomputable def signedDigonHomotopy :
    Homotopy
      (signedContinuationHom h₀ h₁
        (hedge.signedMorseBoundary_comp_signedContinuationMap (.inl rfl) hΘ₀
          (fun _ ↦ hΦ.mdifferentiable (by simp) _) h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R))
      (signedContinuationHom h₀ h₁
        (hedge.signedMorseBoundary_comp_signedContinuationMap (.inr rfl) hΘ₁
          (fun _ ↦ hΦ.mdifferentiable (by simp) _) h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R)) :=
  signedContinuationHomotopy _ _ _ _
    (h.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_signedContinuationMap_sub h₀ h₁ hf₀ hf₁
      hΦ hΨ hΨΦ hΦΨ hedge hΘ₀ hΘ₁ 𝔬₀ 𝔬₁)

/-- The components of the integral digon homotopy are the graded maps of the signed degree-one map
of the rigid parametrized intersections. -/
@[simp]
theorem signedDigonHomotopy_hom (i j : ℕ) :
    (h.signedDigonHomotopy h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hΘ₀ hΘ₁ 𝔬₀ 𝔬₁ (R := R)).hom i j =
      ModuleCat.ofHom (signedDegreeOneMapAt (hX₀.parametrizedPairSlice hX₁ Φ)
        (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R i j) :=
  signedContinuationHomotopy_hom _ _ _ _ _ i j

include h hΨ hΨΦ hΦΨ in
/-- *Homotopic continuations induce the same map on integral Morse homology.* Under the hypotheses
of {name}`signedDigonHomotopy`, the integral continuation morphisms along {lean}`Θ₀ = Φ 0` and
{lean}`Θ₁ = Φ 1` induce the same map on Morse homology with coefficients in {lean}`R`, in every
degree. -/
theorem homologyMap_signedContinuationHom_eq (n : ℕ) :
    HomologicalComplex.homologyMap
        (signedContinuationHom h₀ h₁
          (hedge.signedMorseBoundary_comp_signedContinuationMap (.inl rfl) hΘ₀
            (fun _ ↦ hΦ.mdifferentiable (by simp) _) h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R)) n =
      HomologicalComplex.homologyMap
        (signedContinuationHom h₀ h₁
          (hedge.signedMorseBoundary_comp_signedContinuationMap (.inr rfl) hΘ₁
            (fun _ ↦ hΦ.mdifferentiable (by simp) _) h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ R)) n :=
  (h.signedDigonHomotopy h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hΘ₀ hΘ₁ 𝔬₀ 𝔬₁).homologyMap_eq n

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
