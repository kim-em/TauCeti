/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Constant.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential
public import TauCeti.Geometry.Manifold.Morse.DG.Classical
import scripts.DocRoles

set_option doc.verso true

/-!
# DG Morse homology with trivial coefficients

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, with an adapted
pseudo-gradient $`X` satisfying the Morse–Smale condition, and let $`S` be a twisting chain system
on the spaces of broken trajectories, graded by the Morse index, that gives each trajectory between
critical points of consecutive index its sign for orientations $`\mathfrak{o}` of the unstable
manifolds. Its Barraud–Cornea cocycle evaluates the chains of $`S` into the Moore loops of a space
$`Y` at $`y_0`, through a map $`\theta : M \to Y` sending every critical point to $`y_0`.

The trivial DG local system $`R` on $`(Y, y_0)` is the classical local system with constant fibre
$`R`, read as a DG local system concentrated in degree zero. With these coefficients the DG Morse
complex is the integral Morse complex of $`(f, X)` with coefficients in $`R`
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplex`), extended along
$`n \mapsto -n` ({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantIso`):
the DG Morse complex with coefficients in a classical local system $`L` is the Morse complex with
coefficients in $`\theta^* L`
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso`), the pullback of a
constant system is constant, and the Morse complex with constant coefficients is the extended
integral Morse complex
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexConstantIso`).

So DG Morse homology with trivial coefficients $`R` is integral Morse homology with coefficients in
$`R`, through the grading $`C^{-n} = C_n`: in degree $`-n` it is the integral Morse homology of
degree $`n`
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantHomologyIso)}`IsMorseSmale.dgMorseComplexConstantHomologyIso`).

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantIso)}`dgMorseComplexConstantIso`:
  the DG Morse complex with trivial coefficients $`R` is the integral Morse complex extended along
  $`n \mapsto -n`, with components described by
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantIso_hom_f)}`dgMorseComplexConstantIso_hom_f`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedCochainComplexXEquiv_dgMorseComplexConstantIso_inv_f)}`twistedCochainComplexXEquiv_dgMorseComplexConstantIso_inv_f`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexConstantHomologyIso)}`dgMorseComplexConstantHomologyIso`:
  its homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
-/

public section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ} (h : hX.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f)
  {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))

/-- *The DG Morse complex with trivial coefficients is the integral Morse complex.* Under the
Morse–Smale condition, let {lean}`S` be a twisting chain system graded by the Morse index that gives
each trajectory between critical points of consecutive index its sign for the orientations
{lean}`𝔬`. With coefficients in the trivial DG local system {lean}`R` on $`(Y, y_0)`, the classical
local system with constant fibre {lean}`R`, the DG Morse complex of {lean}`S` is isomorphic to the
integral Morse complex of $`(f, X)` with coefficients in {lean}`R`, extended along $`n \mapsto -n`.
-/
noncomputable def dgMorseComplexConstantIso :
    hX.dgMorseComplex hf hdense hθ hc S
        (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
          (ModuleCat.of R R))) ≅
      (h.signedMorseComplex 𝔬 hf R).extend ComplexShape.embeddingDownNat :=
  -- The pullback along `θ` of the constant system is the constant system on `M`
  -- (`TauCeti.LocalCoefficientSystem.pullbackConstantIso` is the identity).
  h.dgMorseComplexClassicalIso hf hdense hθ hc S 𝔬 hS _ ≪≫ h.twistedMorseComplexConstantIso hf 𝔬 R

/-- In degree $`-n`, the inverse of {name}`dgMorseComplexConstantIso` sends a function on the
critical points of index {lean}`n`, in the term of degree $`-n` of the extended integral Morse
complex, to the chain of the DG Morse complex given by its values, extended by zero to the other
critical points. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexConstantIso_inv_f (n : ℕ)
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber _) (-(n : ℤ))
        (((h.dgMorseComplexConstantIso hf hdense hθ hc S 𝔬 hS).inv.f (-(n : ℤ))).hom
          ((((h.signedMorseComplex 𝔬 hf R).extendXIso
              ComplexShape.embeddingDownNat (i := n) rfl).inv).hom
            g)) :
        criticalPoints 𝓘(ℝ, E) f →
          ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R)).obj
            (FundamentalGroupoid.mk y₀)) =
      fun p ↦ g.mapDomain Subtype.val p := by
  have key := h.twistedCochainComplexXEquiv_dgMorseComplexClassicalIso_inv_f hf hdense hθ hc S 𝔬
    hS ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R)) (-(n : ℤ))
    (h.twistedMorseComplexConstantXEquiv hf 𝔬 n g)
  rw [← twistedMorseComplexConstantIso_inv_f] at key
  refine key.trans (funext fun p ↦ ?_)
  rw [criticalPointsFiberTransportEquiv_symm_apply, twistedMorseComplexConstantIso_inv_f]
  simp only [LocalCoefficientSystem.transport_constantFunctor]
  -- The inverse of the transport `LinearEquiv.refl` in the constant system is the identity, and
  -- the pullback along `θ` of the constant system is the constant system on `M`, both by
  -- definition (`TauCeti.LocalCoefficientSystem.pullbackConstantIso` is the identity); the fibres
  -- are `R` only up to unfolding `constantFunctor`, so this is applied in term mode.
  exact (congrFun (h.twistedMorseComplexToChains_apply (-(n : ℤ)) _).symm p).trans
    (congrFun (twistedMorseComplexToChains_twistedMorseComplexConstantXEquiv h n g) p)

/-- In degree $`-n`, the isomorphism {name}`dgMorseComplexConstantIso` sends a chain of the DG Morse
complex with trivial coefficients {lean}`R` whose family of values
({name}`twistedCochainComplexXEquiv`) is a function {lean}`g` on the critical points of index
{lean}`n`, extended by zero to the other critical points, to {lean}`g`, in the term of degree $`-n`
of the extended integral Morse complex. -/
theorem dgMorseComplexConstantIso_hom_f (n : ℕ)
    (x : (hX.dgMorseComplex hf hdense hθ hc S
      (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
        (ModuleCat.of R R)))).X (-(n : ℤ)))
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R)
    (hx : (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting (isDGRightModule_fiber _) (-(n : ℤ))
        x :
        criticalPoints 𝓘(ℝ, E) f →
          ((LocalCoefficientSystem.constantFunctor Y).obj (ModuleCat.of R R)).obj
            (FundamentalGroupoid.mk y₀)) =
      fun p ↦ g.mapDomain Subtype.val p) :
    ((h.dgMorseComplexConstantIso hf hdense hθ hc S 𝔬 hS).hom.f (-(n : ℤ))).hom x =
      (((h.signedMorseComplex 𝔬 hf R).extendXIso
          ComplexShape.embeddingDownNat (i := n) rfl).inv).hom g := by
  -- The chain `x` is the image of `g` under the inverse isomorphism.
  obtain rfl := (twistedCochainComplexXEquiv _ _ _ _).injective (Subtype.ext (hx.trans
    (h.twistedCochainComplexXEquiv_dgMorseComplexConstantIso_inv_f hf hdense hθ hc S 𝔬 hS n
      g).symm))
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply]

/-- *DG Morse homology with trivial coefficients is integral Morse homology.* Under the hypotheses
of {name}`dgMorseComplexConstantIso`, the DG Morse homology of degree $`-n` with coefficients in the
trivial DG local system {lean}`R` is the integral Morse homology of degree {lean}`n` with
coefficients in {lean}`R`. -/
noncomputable def dgMorseComplexConstantHomologyIso (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (classicalDGLocalSystem y₀ ((LocalCoefficientSystem.constantFunctor Y).obj
          (ModuleCat.of R R)))).homology (-(n : ℤ)) ≅
      (h.signedMorseComplex 𝔬 hf R).homology n :=
  HomologicalComplex.homologyMapIso (h.dgMorseComplexConstantIso hf hdense hθ hc S 𝔬 hS)
      (-(n : ℤ)) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat rfl

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
