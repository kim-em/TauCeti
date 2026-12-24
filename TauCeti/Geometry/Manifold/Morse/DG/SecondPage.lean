/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.HomologyIsoOfScMap
public import TauCeti.AlgebraicTopology.DGLocalSystem.SecondPage
public import TauCeti.Geometry.Manifold.Morse.DG.LocalSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The second page of the index spectral sequence of the DG Morse complex

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, with an adapted
pseudo-gradient $`X` satisfying the Morse–Smale condition, and let $`S` be a twisting chain system
on the spaces of broken trajectories, graded by the Morse index, that gives each trajectory between
critical points of consecutive index its sign. Its Barraud–Cornea cocycle is evaluated into the
chains on the Moore loops of a space $`Y` at $`y_0` through a map $`\theta : M \to Y` sending every
critical point to $`y_0`. For a DG local system $`\mathcal{F}` on $`(Y, y_0)`, the index filtration
of the DG Morse complex $`\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle` has a spectral
sequence, whose second page is the homology of the complex
{name}`TauCeti.TwistingCocycle.indexCohomologyComplex` of families indexed by the critical points
with values in the homology $`H^k(\mathcal{F})`
({name}`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology`). This file
identifies that complex with the Morse complex with local coefficients, so that the second page is
Morse homology with coefficients in the homology of $`\mathcal{F}`:
$`E^2_{p,q} \cong H_p(M; \theta^* H_q(\mathcal{F}))` in the homological grading of the source.

The coefficients are a local system $`L` on $`Y` together with an identification $`e` of its fibre
at $`y_0`, with its monodromy representation, with $`H^k(\mathcal{F})`, with its representation of
the fundamental group ({name}`TauCeti.IsDGRightModule.cohomologyGradingRepresentation`).

* *The entries.* Under $`e`, the entry of {name}`TauCeti.TwistingCocycle.indexCohomologyComplex`
  between critical points of consecutive index is $`(-1)^k` times the action of the entry of the
  Barraud–Cornea cocycle on the fibre of $`L`
  ({name}`TauCeti.TwistingCocycle.symm_indexCohomologyD_apply`). These actions form the twisted
  differential of the cocycle on the fibre $`L(y_0)`, which the transport of the fibres along
  $`\theta x = y_0` carries to the Morse boundary with coefficients in $`\theta^* L`
  ({name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary)}`IsMorseSmale.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary`).
* *The terms.* In degree $`q`, the families indexed by the critical points of index $`q` with values
  in $`H^k(\mathcal{F})` are identified, through $`e`, extension by zero
  ({name}`TauCeti.indexExtendEquivTwistedTotalGrading`) and the transport along $`\theta x = y_0`,
  with the families supported on the critical points of index $`q` with values in the fibres of
  $`\theta^* L` ({forward}`TauCeti.indexCohomologyEquivTwistedMorseGrading`), and this
  identification carries the differential of {name}`TauCeti.TwistingCocycle.indexCohomologyComplex`
  to $`(-1)^k` times the Morse boundary
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD)}`IsMorseSmale.coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD`).
* *The homology.* Twisting these identifications by the signs $`(-1)^{k q}` makes them commute with
  the differentials, so the homology of {name}`TauCeti.TwistingCocycle.indexCohomologyComplex` in
  degree $`q` is the Morse homology with coefficients in $`\theta^* L` in degree $`q`, the
  cohomology of {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplex` in degree
  $`-q`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.indexCohomologyComplexHomologyIso)}`IsMorseSmale.indexCohomologyComplexHomologyIso`).
* *The second page.* The object at $`(a, b)` of the second page is therefore the Morse homology in
  degree $`b + 1` with coefficients in $`\theta^* L`, for $`L` with fibre
  $`H^{a + 2b + 1}(\mathcal{F})`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseSpectralSequenceSecondPageXIso)}`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIso`).
  On a path-connected $`Y` such a local system always exists, the local system of the representation
  $`H^k(\mathcal{F})`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfRepresentation)}`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfRepresentation`).
  When $`Y = M` and $`\theta` is homotopic to the identity, as for the collapse of a tree through
  the critical points followed by a homotopy inverse, the pullback is removed: the second page is
  the Morse homology of $`M` with coefficients in $`L` itself
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfHomotopy)}`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfHomotopy`).

## Main definitions

* {forward}`TauCeti.indexCohomologyEquivTwistedMorseGrading`: the identification of the terms of
  {name}`TauCeti.TwistingCocycle.indexCohomologyComplex` with the chains of the Morse complex with
  coefficients in $`\theta^* L`.

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.indexCohomologyComplexXIso)}`indexCohomologyComplexXIso`:
  the identification of the terms twisted by the signs $`(-1)^{k q}`, which commutes with the
  differentials
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.indexCohomologyComplexXIso_hom_comp_d)}`indexCohomologyComplexXIso_hom_comp_d`).
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.indexCohomologyComplexHomologyIso)}`indexCohomologyComplexHomologyIso`:
  the homology of {name}`TauCeti.TwistingCocycle.indexCohomologyComplex` is the Morse homology with
  coefficients in $`\theta^* L`; it is induced by
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.indexCohomologyComplexXIso)}`indexCohomologyComplexXIso`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyπ_indexCohomologyComplexHomologyIso_hom)}`homologyπ_indexCohomologyComplexHomologyIso_hom`).
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseSpectralSequenceSecondPageXIso)}`dgMorseSpectralSequenceSecondPageXIso`:
  the second page of the index spectral sequence of the DG Morse complex is Morse homology with
  coefficients in $`\theta^* L`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfRepresentation)}`dgMorseSpectralSequenceSecondPageXIsoOfRepresentation`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfHomotopy)}`dgMorseSpectralSequenceSecondPageXIsoOfHomotopy`:
  the same with the local system of the representation $`H^k(\mathcal{F})`, and with $`\theta`
  homotopic to the identity.

## Main results

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD)}`IsMorseSmale.coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD`:
  the identification carries the differential of
  {name}`TauCeti.TwistingCocycle.indexCohomologyComplex` to $`(-1)^k` times the Morse boundary.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.39.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
-/

public section

open CategoryTheory MulOpposite Set
open scoped ContDiff Manifold

universe u w

namespace TauCeti

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
  {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (𝓕 : DGLocalSystem.{w} Y y₀ R) {k : ℤ} (L : LocalCoefficientSystem.{u, u, w} R Y)
  (e : (L.monodromyRepresentation y₀).Equiv (𝓕.isDGRightModule.cohomologyGradingRepresentation k))

/-! ### The terms -/

/-- *The terms of the classical complex as chains of the Morse complex.* A family $`c` indexed by
the critical points of Morse index {lean}`q` with values in $`H^k(\mathcal{F})` goes, through the
identification {lean}`e` of $`H^k(\mathcal{F})` with the fibre at {lean}`y₀` of a local system
{lean}`L` and the transport along $`\theta x = y_0`
({name}`TauCeti.criticalPointsFiberTransportEquiv`), to the family supported on the critical points
of index {lean}`q` with values in the fibres of $`\theta^* L`: a chain of degree $`-q` of the Morse
complex with coefficients in $`\theta^* L`. -/
noncomputable def indexCohomologyEquivTwistedMorseGrading (q : ℤ) :
    ({x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
        𝓕.isDGRightModule.cohomologyGrading k) ≃ₗ[R]
      twistedMorseGrading (E := E) f
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) (-q) :=
  LinearEquiv.piCongrRight (fun _ ↦ e.toLinearEquiv.symm) ≪≫ₗ
    indexExtendEquivTwistedTotalGrading (fun _ ↦ by omega) ≪≫ₗ
      (criticalPointsFiberTransportEquiv hθ L).ofSubmodules _ _
        (map_twistedTotalGrading_criticalPointsFiberTransportEquiv_eq_twistedMorseGrading hθ L (-q))

/-- The identification of the terms of the classical complex with the chains of the Morse complex
extends a family by zero, reads it through {lean}`e` and transports it along $`\theta x = y_0`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_apply {q : ℤ}
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) =
      criticalPointsFiberTransportEquiv hθ L
        (indexExtend R _ (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          q fun x ↦ e.toLinearEquiv.symm (c x)) := by
  rw [indexCohomologyEquivTwistedMorseGrading, LinearEquiv.trans_apply,
    LinearEquiv.ofSubmodules_apply, LinearEquiv.trans_apply,
    coe_indexExtendEquivTwistedTotalGrading_apply]
  exact congrArg _ (congrArg _ (funext fun x ↦ LinearEquiv.piCongrRight_apply _ c x))

/-- The identification of the terms of the classical complex with the chains of the Morse complex,
at a critical point of index {lean}`q`: the transport along {lean}`θ x = y₀` of the value of the
family read through {lean}`e`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_apply_of_eq {q : ℤ}
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) {x : criticalPoints 𝓘(ℝ, E) f}
    (hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) x =
      LocalCoefficientSystem.transport L ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))
        (e.toLinearEquiv.symm (c ⟨x, hx⟩)) := by
  rw [coe_indexCohomologyEquivTwistedMorseGrading_apply, criticalPointsFiberTransportEquiv_apply,
    indexExtend_apply_of_eq (x := x) _ hx]

/-- The identification of the terms of the classical complex with the chains of the Morse complex
vanishes at the critical points whose index is not {lean}`q`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_apply_of_ne {q : ℤ}
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) {x : criticalPoints 𝓘(ℝ, E) f}
    (hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) ≠ q) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) x = 0 :=
  (mem_twistedMorseGrading_iff.mp (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c).property)
    x (by omega)

/-- The inverse of the identification of the terms of the classical complex with the chains of the
Morse complex reads a chain at a critical point of index {lean}`q`, transports it back along
{lean}`θ x = y₀` and applies {lean}`e`. -/
theorem indexCohomologyEquivTwistedMorseGrading_symm_apply {q : ℤ}
    (g : twistedMorseGrading (E := E) f
      ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) (-q))
    (x : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q}) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q).symm g x =
      e ((LocalCoefficientSystem.transport L
        ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm
          ((g : (p : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (p : M))) x)) := by
  -- Write `g` as the image of a family `c` and read off its value at `x`.
  obtain ⟨c, rfl⟩ := (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q).surjective g
  rw [LinearEquiv.symm_apply_apply,
    coe_indexCohomologyEquivTwistedMorseGrading_apply_of_eq hθ 𝓕 L e c x.property,
    LinearEquiv.symm_apply_apply, Representation.Equiv.coe_symm,
    Representation.Equiv.apply_symm_apply]

/-! ### The differential -/

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} {hX : IsAdaptedPseudoGradient f X}
  {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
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

include h hS in
/-- *The classical complex is the Morse complex with local coefficients, up to sign.* The
identification {name}`indexCohomologyEquivTwistedMorseGrading` of the families indexed by the
critical points with values in $`H^k(\mathcal{F})` with the chains of the Morse complex with
coefficients in $`\theta^* L` carries the differential
{name}`TauCeti.TwistingCocycle.indexCohomologyD` of the classical complex of the Barraud–Cornea
cocycle to $`(-1)^k` times the Morse boundary with coefficients in $`\theta^* L`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD (q : ℤ)
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q + 1} →
      𝓕.isDGRightModule.cohomologyGrading k) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyD 𝓕.isDGRightModule k q c) :
          (p : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (p : M))) =
      k.negOnePow • hX.twistedMorseBoundary 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
          (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e (q + 1) c) := by
  -- The family `c` read through `e` and extended by zero is a chain `g` of degree `-(q + 1)` of the
  -- twisted complex of the fibre `L(y₀)`, on which the Morse boundary is the twisted differential.
  have hg := (indexExtendEquivTwistedTotalGrading (R := R)
    (ind' := fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (n := -(q + 1)) (fun _ ↦ by omega) fun x ↦ e.toLinearEquiv.symm (c x)).property
  rw [coe_indexExtendEquivTwistedTotalGrading_apply] at hg
  rw [coe_indexCohomologyEquivTwistedMorseGrading_apply,
    coe_indexCohomologyEquivTwistedMorseGrading_apply,
    ← h.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary hf hdense hθ
      hc S 𝔬 hS L, ← map_zsmul_unit]
  refine congrArg _ (funext fun y ↦ ?_)
  by_cases hy : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) = q
  · -- Only the critical points of index `q + 1` contribute to the twisted differential of `g`.
    rw [indexExtend_apply_of_eq (x := y) _ hy, Representation.Equiv.coe_symm,
      TwistingCocycle.symm_indexCohomologyD_apply, Pi.smul_apply,
      twistedDifferential_trivialGrading_apply, LinearMap.zero_apply, zero_add,
      sum_indexExtend (fun p v ↦ _ • v) fun _ ↦ smul_zero _]
    simp only [op_smul_eq_classicalAction]
  · -- The twisted differential of `g` has degree `-q`, so it vanishes off the index `q`.
    rcases (mem_trivialGrading_iff R _).1 (mem_twistedTotalGrading_iff.1
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedDifferential_mem_twistedTotalGrading 0
        (isDGRightModule_fiber L).isHomogeneous hg) y) with hy' | hy'
    · omega
    · rw [indexExtend_apply_of_ne (x := y) _ hy, Pi.smul_apply, hy', smul_zero]

/-! ### The homology -/

include h in
/-- The identification {name}`indexCohomologyEquivTwistedMorseGrading` in degree {lean}`q`, twisted
by the sign $`(-1)^{k q}`, as an isomorphism of the terms of the classical complex and of the Morse
complex. -/
noncomputable def indexCohomologyComplexXIso (q : ℤ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex 𝓕.isDGRightModule k).X q ≅
      (h.twistedMorseComplex hf 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)).X (-q) :=
  (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q ≪≫ₗ
    (h.twistedMorseComplexXEquiv hf 𝔬 _ (-q)).symm ≪≫ₗ
      DistribMulAction.toLinearEquiv R _ (k * q).negOnePow).toModuleIso

/-- On families, the sign-twisted identification of the terms in degree {lean}`q` is $`(-1)^{k q}`
times {name}`indexCohomologyEquivTwistedMorseGrading`. -/
theorem coe_twistedMorseComplexXEquiv_indexCohomologyComplexXIso_hom (q : ℤ)
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) :
    (h.twistedMorseComplexXEquiv hf 𝔬 _ (-q)
        ((indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 q).hom c) :
          (p : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (p : M))) =
      (k * q).negOnePow • (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) := by
  -- The component of the isomorphism is, by definition, the sign times the inverse of
  -- `twistedMorseComplexXEquiv` applied to `indexCohomologyEquivTwistedMorseGrading`.
  have hiso : (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 q).hom c =
      (k * q).negOnePow • (h.twistedMorseComplexXEquiv hf 𝔬 _ (-q)).symm
        (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c) := by
    rw [indexCohomologyComplexXIso, LinearEquiv.toModuleIso_hom]
    -- The terms are `ModuleCat.of` of the modules only after unfolding, so `ModuleCat.ofHom_apply`
    -- is applied up to that unfolding rather than rewritten.
    refine (ModuleCat.ofHom_apply _ c).trans ?_
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      DistribMulAction.toLinearEquiv_apply]
  rw [hiso, map_zsmul_unit, LinearEquiv.apply_symm_apply, Submodule.coe_smul_of_tower]

include h hS in
/-- The sign-twisted identifications of the terms commute with the differentials. -/
theorem indexCohomologyComplexXIso_hom_comp_d (i j : ℤ) (hij : i = j + 1) :
    (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 i).hom ≫
        (h.twistedMorseComplex hf 𝔬
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)).d (-i) (-j) =
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
          𝓕.isDGRightModule k).d i j ≫
        (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 j).hom := by
  subst hij
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦
    (h.twistedMorseComplexXEquiv hf 𝔬 _ (-j)).injective (Subtype.ext ?_))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [(hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex_d_hom_apply
      𝓕.isDGRightModule k j c,
    h.twistedMorseComplexXEquiv_d_of_add_one_eq hf (by ring),
    coe_twistedMorseComplexXEquiv_indexCohomologyComplexXIso_hom hθ 𝓕 L e h hf hdense hc S 𝔬
      (j + 1) c,
    coe_twistedMorseComplexXEquiv_indexCohomologyComplexXIso_hom,
    coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD hθ 𝓕 L e h hf hdense hc S 𝔬 hS j
      c]
  -- The differential of the classical complex is `(-1)^k` times the Morse boundary, and
  -- `(-1)^{k (j + 1)} = (-1)^{k j} (-1)^k`, so the signs on both sides agree.
  rw [map_zsmul_unit, smul_smul, mul_add, mul_one, Int.negOnePow_add]

include h hS in
/-- *The homology of the classical complex is Morse homology with local coefficients.* The homology
in degree {lean}`q` of the classical complex {name}`TauCeti.TwistingCocycle.indexCohomologyComplex`
of the Barraud–Cornea cocycle on $`H^k(\mathcal{F})` is isomorphic to the Morse homology in degree
{lean}`q` with coefficients in $`\theta^* L`, the cohomology in degree $`-q` of the Morse complex
with coefficients in $`\theta^* L`, for a local system {lean}`L` whose fibre at {lean}`y₀` is
identified with $`H^k(\mathcal{F})` as a representation of the fundamental group. -/
noncomputable def indexCohomologyComplexHomologyIso (q : ℤ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
        𝓕.isDGRightModule k).homology q ≅
      (h.twistedMorseComplex hf 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)).homology (-q) :=
  HomologicalComplex.homologyIsoOfScMap _ _ (ChainComplex.prev ℤ q) (ChainComplex.next ℤ q)
    (by rw [CochainComplex.prev]; ring) (by rw [CochainComplex.next]; ring)
    (ShortComplex.isoMk
      (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 (q + 1))
      (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 q)
      (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 (q - 1))
      (indexCohomologyComplexXIso_hom_comp_d hθ 𝓕 L e h hf hdense hc S 𝔬 hS _ _ rfl)
      (indexCohomologyComplexXIso_hom_comp_d hθ 𝓕 L e h hf hdense hc S 𝔬 hS _ _ (by ring))).hom

include h hS in
/-- The isomorphism {name}`indexCohomologyComplexHomologyIso` is induced by the sign-twisted
identifications {name}`indexCohomologyComplexXIso` of the terms: it sends the class of a cycle of
the classical complex in degree {lean}`q` to the class of its image in the Morse complex. -/
theorem homologyπ_indexCohomologyComplexHomologyIso_hom (q : ℤ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
        𝓕.isDGRightModule k).homologyπ q ≫
        (indexCohomologyComplexHomologyIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS q).hom =
      (h.twistedMorseComplex hf 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)).liftCycles
        (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
          𝓕.isDGRightModule k).iCycles q ≫
            (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 q).hom)
        (-(q - 1)) (by rw [CochainComplex.next]; ring)
        (by rw [Category.assoc, indexCohomologyComplexXIso_hom_comp_d hθ 𝓕 L e h hf hdense hc S 𝔬 hS
          q (q - 1) (by ring), HomologicalComplex.iCycles_d_assoc, Limits.zero_comp]) ≫
      (h.twistedMorseComplex hf 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)).homologyπ (-q) :=
  HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom _ _ _ _ _ _ _

include h hS in
/-- *The second page of the index spectral sequence of the DG Morse complex is Morse homology with
local coefficients.* The object at $`(a, b)` of the second page (page $`3` in Mathlib's numbering)
of the index spectral sequence of the DG Morse complex with coefficients in a DG local system
{lean}`𝓕` is isomorphic to the Morse homology in degree $`b + 1` with coefficients in $`\theta^* L`,
for a local system {lean}`L` whose fibre at {lean}`y₀` is identified with
$`H^{a + 2b + 1}(\mathcal{F})` as a representation of the fundamental group. In the homological
grading of the source, with $`p = b + 1` and $`q = -(a + 2b + 1)`, this is
$`E^2_{p,q} \cong H_p(M; \theta^* H_q(\mathcal{F}))`. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIso [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {a b : ℤ} (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence 𝓕.differential
        𝓕.isDGRightModule).page 3).X (a, b) ≅
      (h.twistedMorseComplex hf 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L)).homology (-(b + 1)) :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequenceSecondPageXIsoCohomology
      𝓕.isDGRightModule a b ≪≫
    indexCohomologyComplexHomologyIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS (b + 1)

include h hS in
/-- The second-page isomorphism with coefficients in $`\theta^* L` is the second-page isomorphism
{name}`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology` with coefficients in
$`H(\mathcal{F})` followed by {name}`indexCohomologyComplexHomologyIso`. -/
theorem dgMorseSpectralSequenceSecondPageXIso_eq [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {a b : ℤ} (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 L h hf hdense hc S 𝔬 hS e =
      (hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequenceSecondPageXIsoCohomology
          𝓕.isDGRightModule a b ≪≫
        indexCohomologyComplexHomologyIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS (b + 1) :=
  (rfl)

include h hS in
/-- *The second page with coefficients in the local system of $`H^k(\mathcal{F})`.* On a
path-connected space {lean}`Y`, the representation of the fundamental group on
$`H^{a + 2b + 1}(\mathcal{F})` is the monodromy of its local system
({name}`TauCeti.DGRightModuleCat.cohomologyLocalSystem`), so the object at $`(a, b)` of the second
page of the index spectral sequence of the DG Morse complex is the Morse homology in degree $`b + 1`
with coefficients in the pullback along {lean}`θ` of that local system. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIsoOfRepresentation [PathConnectedSpace Y]
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (a b : ℤ) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence 𝓕.differential
        𝓕.isDGRightModule).page 3).X (a, b) ≅
      (h.twistedMorseComplex hf 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj
        (𝓕.cohomologyLocalSystem (a + 2 * b + 1)))).homology (-(b + 1)) :=
  dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 _ h hf hdense hc S 𝔬 hS
    (𝓕.cohomologyLocalSystemMonodromyEquiv (a + 2 * b + 1))

include h hS in
/-- The second-page isomorphism with coefficients in the local system of
$`H^{a + 2b + 1}(\mathcal{F})` is {name}`dgMorseSpectralSequenceSecondPageXIso` for any
identification of the fibre at {lean}`y₀` with $`H^{a + 2b + 1}(\mathcal{F})` that is the identity
of the underlying module. -/
theorem dgMorseSpectralSequenceSecondPageXIsoOfRepresentation_eq [PathConnectedSpace Y]
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (a b : ℤ)
    (e : ((𝓕.cohomologyLocalSystem (a + 2 * b + 1)).monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1)))
    (he : ∀ v, e v = v) :
    dgMorseSpectralSequenceSecondPageXIsoOfRepresentation hθ 𝓕 h hf hdense hc S 𝔬 hS a b =
      dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 _ h hf hdense hc S 𝔬 hS e := by
  rw [dgMorseSpectralSequenceSecondPageXIsoOfRepresentation]
  congr 1
  exact Representation.Equiv.ext (funext fun v ↦ Subtype.ext
    ((𝓕.coe_cohomologyLocalSystemMonodromyEquiv_apply _ v).trans
      (congrArg Subtype.val (he v)).symm))

end IsAdaptedPseudoGradient.IsMorseSmale

end Coefficients

/-! ### Evaluation through a map homotopic to the identity -/

namespace IsAdaptedPseudoGradient.IsMorseSmale

section Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {θ : C(M, TopCat.of M)} {y₀ : TopCat.of M} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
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
  (H : θ.Homotopy (ContinuousMap.id M)) (𝓕 : DGLocalSystem.{w} (TopCat.of M) y₀ R)
  (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of M))

include h hS in
/-- *The second page when {lean}`θ` is homotopic to the identity.* When the Barraud–Cornea cocycle
is evaluated into the Moore loops of {lean}`M` itself through a map $`\theta : M \to M` homotopic to
the identity, as the collapse of a tree through the critical points followed by a homotopy inverse
is, the object at $`(a, b)` of the second page of the index spectral sequence of the DG Morse
complex is the Morse homology of {lean}`M` in degree $`b + 1` with coefficients in a local system
{lean}`L` on {lean}`M` whose fibre at {lean}`y₀` is identified with $`H^{a + 2b + 1}(\mathcal{F})`
as a representation of the fundamental group: in the homological grading of the source,
$`E^2_{p,q} \cong H_p(M; H_q(\mathcal{F}))`. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIsoOfHomotopy {a b : ℤ}
    (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence 𝓕.differential
        𝓕.isDGRightModule).page 3).X (a, b) ≅
      (h.twistedMorseComplex hf 𝔬 L).homology (-(b + 1)) :=
  dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 L h hf hdense hc S 𝔬 hS e ≪≫
    HomologicalComplex.homologyMapIso (h.twistedMorseComplexIso hf 𝔬
      ((LocalCoefficientSystem.pullbackHomotopyIso H).app L ≪≫
        (LocalCoefficientSystem.pullbackIdIso _).app L)) _

include h hS in
/-- The second-page isomorphism when {lean}`θ` is homotopic to the identity is the second-page
isomorphism with coefficients in $`\theta^* L` followed by the homology isomorphism of the Morse
complexes induced by $`\theta^* L \cong L`. -/
theorem dgMorseSpectralSequenceSecondPageXIsoOfHomotopy_eq {a b : ℤ}
    (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    dgMorseSpectralSequenceSecondPageXIsoOfHomotopy h hf hdense hθ hc S 𝔬 hS H 𝓕 L e =
      dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 L h hf hdense hc S 𝔬 hS e ≪≫
        HomologicalComplex.homologyMapIso (h.twistedMorseComplexIso hf 𝔬
          ((LocalCoefficientSystem.pullbackHomotopyIso H).app L ≪≫
            (LocalCoefficientSystem.pullbackIdIso _).app L)) _ :=
  (rfl)

end Homotopy

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti
