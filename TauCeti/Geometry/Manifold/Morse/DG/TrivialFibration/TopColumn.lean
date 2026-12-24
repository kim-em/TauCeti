/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn
public import TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration
import scripts.DocRoles

set_option doc.verso true

/-!
# The component at the maximum of a cross product in DG Morse homology

Let $`f` be a Morse function on a compact boundaryless manifold $`M` of dimension $`n`, with an
adapted pseudo-gradient, $`S` a twisting chain system on its trajectory spaces and
$`\theta : M \to Y` a map sending every critical point to $`y_0`. Let $`\mathcal{F}` be a DG local
system on which the chains on the loops act through their augmentation $`\varepsilon`, such as the
chains $`C_*(F)` on the fibre of the trivial fibration $`Y \times F \to Y`
({name}`TauCeti.op_smul_liftingLocalSystem_fst`). Then the DG Morse complex
$`\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle` is the tensor product of $`\mathcal{F}`
with the free complex $`\mathcal{K} = R \otimes \langle \operatorname{Crit} f \rangle` of the
augmented Barraud–Cornea cocycle $`\varepsilon \circ m`
({name}`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`).

* *The cross product.* For a chain $`\alpha` of $`\mathcal{F}` and a chain $`g` of $`\mathcal{K}`,
  the chain $`\alpha \times g = \Sigma_x g(x) \alpha \otimes x` of the DG Morse complex is the cross
  product {name}`TauCeti.TwistingCocycle.crossChain` of the twisted complex of the Barraud–Cornea
  cocycle. For cycles $`\alpha` and $`g` its class is the Künneth cross product of their classes
  ({name}`TauCeti.TwistingCocycle.homologyπ_crossChain`).
* *Its component at the maximum.* Let $`x_{\max}` be a critical point of index $`n`. The component
  at the maximum
  ({name (full := TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent)}`dgMorseMaxComponent`) of the
  class of $`\alpha \times g` is the class of $`g(x_{\max}) \alpha`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ_crossChain)}`coe_dgMorseMaxComponent_homologyπ_crossChain`).
  When $`g(x_{\max})` is a unit, as for a chain representing the fundamental class of $`M` with
  coefficient $`1` at a unique maximum, it vanishes exactly when $`\alpha` is a boundary, and so
  does the image of the class of $`\alpha \times g` in the top column $`E^{\infty}_{n,\cdot}` of the
  index spectral sequence, whether or not $`x_{\max}` is the only critical point of index $`n`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_homologyπ_crossChain_eq_zero_iff)}`indexToTopColumnEInfty_homologyπ_crossChain_eq_zero_iff`).
* *Through a quasi-isomorphism.* The DG local system of the trivial fibration is not $`C_*(F)`
  itself but the chains $`C_*(F')` on the fibre of its Moore-path replacement, which transport to
  $`C_*(F)` by a quasi-isomorphism ({name}`TauCeti.isQuasiIso_transportLocalSystemHom`). Let
  $`\varphi : \mathcal{G} \to \mathcal{F}` be a morphism of DG local systems and $`u` a class of the
  DG Morse homology with coefficients in $`\mathcal{G}` with $`\varphi_* u = [\alpha \times g]`. The
  image under $`\varphi` of the component at the maximum of $`u` is the class of
  $`g(x_{\max}) \alpha`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain)}`cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain`).
  So when $`\varphi` is a quasi-isomorphism and $`g(x_{\max})` a unit, the component at the maximum
  of $`u` vanishes exactly when $`\alpha` is a boundary, and such a class $`u` exists
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero)}`exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero`).
* *A unique maximum is a cycle.* Let the pseudo-gradient be Morse–Smale and $`x_{\max}` the only
  critical point of index $`n`. Modulo two, for a chain system giving every trajectory out of
  $`x_{\max}` the coefficient $`1`, there are two trajectories from $`x_{\max}` to each critical
  point of index $`n - 1`, and $`x_{\max}` is a cycle of $`\mathcal{K}`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank)}`d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank`).
  The same holds over every commutative ring on an orientable manifold, for a chain system giving
  every trajectory out of $`x_{\max}` its sign
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank_of_trajectorySign)}`d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank_of_trajectorySign`).
  On the real projective plane the integral boundary of the maximum is twice the saddle, up to sign.
* *The trivial fibration.* If $`g` is a cycle of $`\mathcal{K}` whose coefficient $`g(x_{\max})` at
  a critical point of index $`n` is a unit, then for every cycle $`\alpha` of $`C_*(F)` that is not
  a boundary, the cross product $`\alpha \times g` lifts to a class of the DG Morse homology with
  coefficients in the DG local system $`C_*(F')` of the trivial fibration $`Y \times F \to Y` which
  is nonzero on the top column
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero)}`exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero`).
  Taking for $`g` the generator $`x_{\max}`, with the previous item this holds for a Morse–Smale
  pseudo-gradient on every compact boundaryless manifold with a unique critical point $`x_{\max}` of
  top index, for a chain system giving every trajectory out of $`x_{\max}` the coefficient $`1`
  (when $`2 = 0`) or, over every commutative ring on an orientable manifold, its sign.

Declarations cited by their short names are in the namespace
{name}`TauCeti.IsAdaptedPseudoGradient`.

These results concern the component at the maximum and the top column of the DG Morse homology, not
the predicate
{name (scope := "TauCeti.AlgebraicTopology.Singular.Twisted.LivesOver")}`TauCeti.LivesOverFundamentalClass`
itself. They are the DG Morse counterpart of the statement that for the trivial fibration
$`B \times F \to B` the class $`[B] \times \alpha` lives over the fundamental class for every
$`\alpha \ne 0`, with $`i_!([B] \times \alpha) = \alpha` for the shriek map $`i_!` of the inclusion
of a point (Barraud–Damian–Humilière–Oancea, Definition 2.3). The identification of the component at
the maximum with that shriek map is not made here. The predicate itself is read off the DG Morse
complex, through the Morse fibration comparison, by
{name (scope := "TauCeti.Geometry.Manifold.Morse.DG.LivesOver")}`TauCeti.IsAdaptedPseudoGradient.livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison`
in {module -checked}`TauCeti.Geometry.Manifold.Morse.DG.LivesOver`: under the hypotheses stated
there, among them a single critical point of top index and a base with a single top cell, a class
lives over the fundamental class exactly when the coefficient at the maximum of a representing cycle
is not a boundary. On the spheres of dimension at least two, where every critical point of the
height function is a cycle of $`\mathcal{K}` whatever the chain system, the trivial fibration is
treated in {module -checked}`TauCeti.Geometry.Manifold.Morse.DG.Sphere.TrivialFibration`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_homologyπ_crossChain)}`coe_dgMorseMaxComponent_homologyπ_crossChain`:
  the component at the maximum of the class of $`\alpha \times g` is the class of
  $`g(x_{\max}) \alpha`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_homologyπ_crossChain_eq_zero_iff)}`dgMorseMaxComponent_homologyπ_crossChain_eq_zero_iff`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.indexToTopColumnEInfty_homologyπ_crossChain_eq_zero_iff)}`indexToTopColumnEInfty_homologyπ_crossChain_eq_zero_iff`:
  when $`g(x_{\max})` is a unit, the class of $`\alpha \times g` has zero component at the maximum,
  respectively vanishes on the top column, exactly when $`\alpha` is a boundary.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain)}`cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain)}`dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero)}`exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero`:
  the same for the classes sent to $`[\alpha \times g]` by a quasi-isomorphism of coefficients.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank)}`d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank_of_trajectorySign)}`d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank_of_trajectorySign`:
  for a Morse–Smale pseudo-gradient, a unique critical point of top index is a cycle of
  $`\mathcal{K}`, modulo two for a chain system giving every trajectory out of it the coefficient
  $`1`, and over every commutative ring on an orientable manifold for a chain system giving every
  such trajectory its sign.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero)}`exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero`:
  for the trivial fibration $`Y \times F \to Y`, the class of $`\alpha \times g` lifts to a class
  detected on the top column when $`g(x_{\max})` is a unit, for instance when $`g` is a critical
  point of top index which is a cycle of $`\mathcal{K}`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025.
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set Module HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

section TrivialAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝓕 : DGLocalSystem.{u} Y y₀ R)
  (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)

/-- The free complex `R ⊗ ⟨Crit f⟩` of the augmented Barraud–Cornea cocycle. -/
local notation "𝒞" => TwistingCocycle.twistedCochainComplex
  (TwistingCocycle.map (loopChainAugmentation Y y₀ R)
    (IsAdaptedPseudoGradient.barraudCorneaCocycle hX hf hdense hθ hc S)) (0 : R →ₗ[R] R)
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

/-- Chains of the free complex of the augmented cocycle as functions on the critical points. -/
local notation "ℰ" => twistedCochainComplexXEquiv
  (TwistingCocycle.mem_graded (TwistingCocycle.map (loopChainAugmentation Y y₀ R)
    (IsAdaptedPseudoGradient.barraudCorneaCocycle hX hf hdense hθ hc S)))
  (TwistingCocycle.twisting (TwistingCocycle.map (loopChainAugmentation Y y₀ R)
    (IsAdaptedPseudoGradient.barraudCorneaCocycle hX hf hdense hθ hc S)))
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

variable {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- *The component at the maximum of a cross product*: for a critical point $`x_{\max}` of maximal
index, the component at the maximum of the class of $`\alpha \times g` is the class of
$`g(x_{\max}) \alpha`.
-/
theorem coe_dgMorseMaxComponent_homologyπ_crossChain {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0) :
    (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax n
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg))) :
        𝓕.isDGRightModule.Cohomology) =
      (Submodule.Quotient.mk ⟨(ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax •
          (gradedCochainComplexXEquiv p α : 𝓕),
        𝓕.isDGRightModule.smul_gradedCochainComplexXEquiv_mem_cycles hα _⟩ :
        𝓕.isDGRightModule.Cohomology) := by
  refine (hX.coe_dgMorseMaxComponent_homologyπ hf hdense hθ hc S 𝓕 hmax _ _).trans ?_
  congr 2
  simp [TwistingCocycle.twistedCochainComplexXEquiv_crossChain]

/-- When $`g(x_{\max})` is a unit, the class of the cross product $`\alpha \times g` has zero
component at the maximum exactly when {lean}`α` is a boundary of {lean}`𝓕`. -/
theorem dgMorseMaxComponent_homologyπ_crossChain_eq_zero_iff {p q n : ℤ}
    (hpq : p + q = n) {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax)) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax n
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg))) =
        0 ↔
      (gradedCochainComplexXEquiv p α : 𝓕) ∈ LinearMap.range 𝓕.differential := by
  refine (hX.dgMorseMaxComponent_homologyπ_eq_zero_iff hf hdense hθ hc S 𝓕 hmax _ _).trans ?_
  rw [TwistingCocycle.twistedCochainComplexXEquiv_crossChain]
  exact Submodule.smul_mem_iff_of_isUnit _ hu

include hmax in
/-- *The cross product is detected on the top column exactly when the coefficient class is nonzero.*
If $`g(x_{\max})` is a unit, the class of $`\alpha \times g` vanishes on the top column
$`E^{\infty}_{n,\cdot}` of the index spectral sequence exactly when {lean}`α` is a boundary of
{lean}`𝓕`. No uniqueness of the critical point of maximal index is needed. -/
theorem indexToTopColumnEInfty_homologyπ_crossChain_eq_zero_iff
    {p q n : ℤ} (hpq : p + q = n) {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax)) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexToTopColumnEInfty 𝓕.differential
        𝓕.isDGRightModule
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x) n).hom
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg))) =
        0 ↔
      (gradedCochainComplexXEquiv p α : 𝓕) ∈ LinearMap.range 𝓕.differential := by
  refine ⟨fun h ↦ (hX.dgMorseMaxComponent_homologyπ_crossChain_eq_zero_iff hf hdense hθ hc
    S 𝓕 h𝓕 hmax hpq hα hg hu).1
      (hX.dgMorseMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero hf hdense hθ hc S 𝓕 hmax h),
    fun ⟨v, hv⟩ ↦ ?_⟩
  -- a boundary `α` has zero class, so the cross product `[α] × [g]` vanishes
  obtain ⟨y, hy⟩ := mem_range_gradedCochainComplex_d_of_eq (p := p - 1) (by omega) α hv
  have hα₀ : (𝓕.toCochainComplex.homologyπ p).hom
      (𝓕.toCochainComplex.moduleCatCyclesMk α (p + 1) (by simp) hα) = 0 :=
    (𝓕.toCochainComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq (by simp) _).2
      ⟨y, by rw [iCycles_moduleCatCyclesMk]; exact hy⟩
  have h₀ := (hX.barraudCorneaCocycle hf hdense hθ hc S).homologyπ_crossChain 𝓕.isDGRightModule
    (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg
  rw [hα₀, TensorProduct.zero_tmul, map_zero, map_zero] at h₀
  -- `dgMorseComplex` is by definition the twisted complex of the Barraud–Cornea cocycle
  -- (`dgMorseComplex_def`); the statement itself uses this to place `crossChain` in it
  exact (congrArg _ h₀).trans (map_zero _)

section QuasiIso

variable {𝓖 : DGLocalSystem.{u} Y y₀ R} (φ : 𝓖 ⟶ 𝓕)

/-- *The component at the maximum through a morphism of coefficients.* Let
$`\varphi : \mathcal{G} \to \mathcal{F}` be a morphism of DG local systems and {lean}`u` a class of
the DG Morse homology with coefficients in {lean}`𝓖` sent by {lean}`φ` to the class of the cross
product $`\alpha \times g`. Then the image under {lean}`φ` of the component at the maximum of
{lean}`u` is the class of $`g(x_{\max}) \alpha`. -/
theorem cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain
    {p q n : ℤ} (hpq : p + q = n) {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (u : (hX.dgMorseComplex hf hdense hθ hc S 𝓖).homology n)
    (huα : (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
        𝓖.isDGRightModule 𝓕.isDGRightModule φ) n).hom u =
      ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain 𝓕.isDGRightModule
            (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero 𝓕.isDGRightModule
            (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg))) :
    DGRightModuleHom.cohomologyMap φ (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax n u) =
      (Submodule.Quotient.mk ⟨(ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax •
          (gradedCochainComplexXEquiv p α : 𝓕),
        𝓕.isDGRightModule.smul_gradedCochainComplexXEquiv_mem_cycles hα _⟩ :
        𝓕.isDGRightModule.Cohomology) := by
  rw [← coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap, huα]
  exact hX.coe_dgMorseMaxComponent_homologyπ_crossChain hf hdense hθ hc S 𝓕 h𝓕 hmax hpq hα
    hg

/-- Let $`\varphi : \mathcal{G} \to \mathcal{F}` be a morphism of DG local systems injective on
cohomology, such as a quasi-isomorphism, and {lean}`u` a class of the DG Morse homology with
coefficients in {lean}`𝓖` sent by {lean}`φ` to the class of the cross product $`\alpha \times g`.
When $`g(x_{\max})` is a unit, {lean}`u` has zero component at the maximum exactly when {lean}`α` is
a boundary of {lean}`𝓕`. -/
theorem dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain
    (hφ : Function.Injective (DGRightModuleHom.cohomologyMap φ)) {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax))
    (u : (hX.dgMorseComplex hf hdense hθ hc S 𝓖).homology n)
    (huα : (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
        𝓖.isDGRightModule 𝓕.isDGRightModule φ) n).hom u =
      ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain 𝓕.isDGRightModule
            (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero 𝓕.isDGRightModule
            (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg))) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax n u = 0 ↔
      (gradedCochainComplexXEquiv p α : 𝓕) ∈ LinearMap.range 𝓕.differential := by
  rw [← hX.dgMorseMaxComponent_homologyπ_crossChain_eq_zero_iff hf hdense hθ hc S 𝓕 h𝓕 hmax
    hpq hα hg hu, ← huα, ← Submodule.coe_eq_zero, ← Submodule.coe_eq_zero,
    coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hφ (h.trans (map_zero _).symm)⟩

/-- *Cross products with a nonzero coefficient class lift with nonzero component at the maximum.*
Let $`\varphi : \mathcal{G} \to \mathcal{F}` be a quasi-isomorphism of DG local systems. If
{lean}`α` is a cycle of {lean}`𝓕` that is not a boundary and $`g(x_{\max})` is a unit, the class of
$`\alpha \times g` is the image under {lean}`φ` of a class of the DG Morse homology with
coefficients in {lean}`𝓖` with nonzero component at the maximum. -/
theorem exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero
    (hφ : DGRightModuleCat.IsQuasiIso φ) {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax))
    (hαd : (gradedCochainComplexXEquiv p α : 𝓕) ∉ LinearMap.range 𝓕.differential) :
    ∃ u : (hX.dgMorseComplex hf hdense hθ hc S 𝓖).homology n,
      (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
          𝓖.isDGRightModule 𝓕.isDGRightModule φ) n).hom u =
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero 𝓕.isDGRightModule
              (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg)) ∧
      hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax n u ≠ 0 := by
  have hq := hX.quasiIso_dgMorseComplexFunctor_map hf hdense hθ hc S hφ
  have : IsIso (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
      𝓖.isDGRightModule 𝓕.isDGRightModule φ) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp (hq.quasiIsoAt n)
  obtain ⟨u, hu'⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
      𝓖.isDGRightModule 𝓕.isDGRightModule φ) n)).2
    (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
      ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain 𝓕.isDGRightModule
          (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero 𝓕.isDGRightModule
          (loopChainAugmentation Y y₀ R) h𝓕 hpq hα hg)))
  exact ⟨u, hu', fun h ↦ hαd
    ((hX.dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_crossChain hf hdense
      hθ hc S 𝓕 h𝓕 hmax φ ((DGRightModuleHom.isQuasiIso_iff φ).1 hφ).injective hpq hα hg hu u
      hu').1 h)⟩

end QuasiIso

section UniqueMaximum

variable {hX} (h : hX.IsMorseSmale)
  (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 →
    manifoldMorseIndex 𝓘(ℝ, E) f y = finrank ℝ E → y = xmax)

include h hmax huniq

/-- *A unique maximum is a cycle of the augmented complex modulo two.* Under the Morse–Smale
condition, let $`2 = 0` in {lean}`R` and let $`x_{\max}` be the only critical point of index
$`n = \dim M`. If the chain of {lean}`S` gives every trajectory from $`x_{\max}` to a critical point
of index $`n - 1` the coefficient $`1`, then $`x_{\max}` is a cycle of the free complex
$`R \otimes \langle \operatorname{Crit} f \rangle` of the augmented Barraud–Cornea cocycle: from
$`x_{\max}` there are exactly two trajectories to each critical point of index $`n - 1`. -/
theorem d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank (h2 : (2 : R) = 0)
    (hS : ∀ y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f xmax = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain xmax y 0) w = 1)
    {n : ℤ} (hn : -(manifoldMorseIndex 𝓘(ℝ, E) f xmax : ℤ) + 1 = n) :
    ((𝒞).d _ n).hom ((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
      (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplexGenerator xmax) = 0 :=
  (TwistingCocycle.d_twistedCochainComplexGenerator_eq_zero_iff _ xmax hn).2 fun y ↦ by
    rw [TwistingCocycle.map_m]
    exact h.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank hf hdense
      hθ hc (fun _ ↦ rfl) h2 S hmax huniq hS y

open IsMorseSmale in
/-- *A unique maximum of an orientable manifold is a cycle of the augmented complex.* Under the
Morse–Smale condition, let {lean}`M` be orientable and $`x_{\max}` the only critical point of index
$`n = \dim M`. If the chain of {lean}`S` gives every trajectory from $`x_{\max}` to a critical point
of index $`n - 1` its sign for the orientations {lean}`𝔬`, then $`x_{\max}` is a cycle of the free
complex $`R \otimes \langle \operatorname{Crit} f \rangle` of the augmented Barraud–Cornea cocycle,
with coefficients in any commutative ring.
-/
theorem d_twistedCochainComplexGenerator_eq_zero_of_unique_index_finrank_of_trajectorySign
    [Orientable 𝓘(ℝ, E) M] (𝔬 : MorseOrientation f X)
    (hS : ∀ (y : criticalPoints 𝓘(ℝ, E) f)
      (hy : manifoldMorseIndex 𝓘(ℝ, E) f xmax = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain xmax y 0) w =
        hX.trajectorySign (𝔬.chart xmax) (𝔬.chart y) (𝔬.orientation xmax) (𝔬.orientation y) hy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense xmax y) hy w))
    {n : ℤ} (hn : -(manifoldMorseIndex 𝓘(ℝ, E) f xmax : ℤ) + 1 = n) :
    ((𝒞).d _ n).hom ((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
      (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplexGenerator xmax) = 0 :=
  (TwistingCocycle.d_twistedCochainComplexGenerator_eq_zero_iff _ xmax hn).2 fun y ↦
    (TwistingCocycle.map_m _ _ xmax y).trans <|
    loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_finrank_of_trajectorySign
      hf hdense hθ hc h (fun _ ↦ rfl) S 𝔬 hmax huniq hS y

end UniqueMaximum

section TrivialFibration

variable (F : Type u) [TopologicalSpace F]

/-- The chains `C_*(F)` on the fibre of the trivial fibration `Y × F → Y`, on which the loops act
through their augmentation. -/
local notation "𝓛" =>
  liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀

include hmax in
/-- *The trivial fibration: cross products with a cycle of $`\mathcal{K}` with a unit coefficient at
the maximum are detected on the top column.* Let {lean}`α` be a cycle of the chains $`C_*(F)` on the
fibre of the trivial fibration $`Y \times F \to Y` that is not a boundary, and {lean}`g` a cycle of
the free complex $`\mathcal{K}` of the augmented cocycle whose coefficient $`g(x_{\max})` is a unit.
Then there is a class $`u` of the DG Morse homology with coefficients in the DG local system
$`C_*(F')` of the trivial fibration such that

* transport $`C_*(F') \to C_*(F)` sends $`u` to the class of the cross product $`\alpha \times g`;
* $`u` is nonzero on the top column $`E^{\infty}_{n,\cdot}` of the index spectral sequence. -/
theorem exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero
    {a q n : ℤ} (hpq : a + q = n) {α : (𝓛).toCochainComplex.X a} {g : (𝒞).X q}
    (hα : ((𝓛).toCochainComplex.d a (a + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax))
    (hαd : (gradedCochainComplexXEquiv a α).val ∉
      LinearMap.range (DGRightModuleCat.differential 𝓛)) :
    -- the right action of the loops on the fibre `{y₀} × F`, needed to elaborate the cross product
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
    ∃ u : (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n,
      (homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n).hom u =
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓛).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓛).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R) hpq α g) (n + 1) (by simp)
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R)
              (fun b β ↦ op_smul_liftingLocalSystem_fst y₀ b β) hpq hα hg)) ∧
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexToTopColumnEInfty
        (DGRightModuleCat.differential _) (DGRightModuleCat.isDGRightModule _)
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x) n).hom u ≠
        0 := by
  obtain ⟨u, hu', hne⟩ :=
    hX.exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero hf hdense hθ hc
      S 𝓛 (fun b β ↦ op_smul_liftingLocalSystem_fst y₀ b β) hmax
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
      (isQuasiIso_transportLocalSystemHom _ y₀) hpq hα hg hu hαd
  rw [dgMorseComplexFunctor_map]
  exact ⟨u, hu', fun h ↦ hne
    (hX.dgMorseMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero _ hdense hθ hc S _ hmax h)⟩

end TrivialFibration

end TrivialAction

end IsAdaptedPseudoGradient

end TauCeti
