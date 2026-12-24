/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Chain
public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.DG.MorseComplex
public import TauCeti.Geometry.Manifold.Morse.DG.SignedMorseComplex
public import TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration.TopColumn
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental chain in the DG Morse complex of a trivial fibration

Let $`f` be a Morse function on a compact boundaryless manifold $`M` of dimension $`n`, with an
adapted pseudo-gradient satisfying the Morse–Smale condition, $`S` a twisting chain system on its
trajectory spaces and $`\theta : M \to Y` a map sending every critical point to $`y_0`. With
coefficients on which the chains on the loops act through their augmentation $`\varepsilon`, such as
the chains $`C_*(F)` on the fibre of the trivial fibration $`Y \times F \to Y`, the DG Morse complex
is the tensor product of the coefficients with the free complex
$`\mathcal{K} = R \otimes \langle \operatorname{Crit} f \rangle` of the augmented Barraud–Cornea
cocycle $`\varepsilon \circ m` ({name}`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`). The
general theorem on the top column in
{module}`TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration.TopColumn`,
{name (full := TauCeti.IsAdaptedPseudoGradient.exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero)}`exists_homologyMap_eq_homologyπ_crossChain_and_dgMorseMaxComponent_ne_zero`
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`, takes a cycle $`g` of $`\mathcal{K}` whose
coefficient at a critical point of index $`n` is a unit. This file supplies that cycle on every
base: the Morse fundamental chain.

* *Modulo two.* If $`S` gives every trajectory between critical points of consecutive index the
  coefficient $`1`, the sum of the critical points of index $`n`
  ({name}`TauCeti.morseFundamentalChain`) is a cycle of $`\mathcal{K}` in degree $`-n`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.d_twistedCochainComplexChain_morseFundamentalChain_eq_zero)}`d_twistedCochainComplexChain_morseFundamentalChain_eq_zero`).
  The entries of $`\varepsilon \circ m` are then the mod-two Morse boundary coefficients, and the
  mod-two fundamental chain is a Morse cycle
  ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBoundary_morseFundamentalChain`). No
  orientation of $`M` is involved, so this holds on nonorientable bases such as $`\mathbb{R}P^2`.
* *Over any ring, on an oriented base.* If $`S` gives every such trajectory its sign for
  orientations $`\mathfrak{o}` of the unstable manifolds, the sum of the critical points of index
  $`n` weighted by their fundamental signs for an orientation $`oM` of $`M`
  ({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseFundamentalChain`) is a cycle of $`\mathcal{K}`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.d_twistedCochainComplexChain_signedMorseFundamentalChain_eq_zero)}`d_twistedCochainComplexChain_signedMorseFundamentalChain_eq_zero`),
  since its integral Morse boundary vanishes
  ({name (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_signedMorseFundamentalChain)}`signedMorseBoundary_signedMorseFundamentalChain`).
  Its coefficient at a critical point of index $`n` is $`\pm1`, a unit.

*The trivial fibration.* Take as coefficients the DG local system $`C_*(F')` of the trivial
fibration $`Y \times F \to Y`, the chains on the fibre of its Moore-path replacement, which
transport by a quasi-isomorphism to the chains $`C_*(F)` on the fibre $`\{y_0\} \times F`. For every
cycle $`\alpha` of $`C_*(F)` that is not a boundary there is a class $`u` of the DG Morse homology
of $`M` with coefficients in $`C_*(F')` that transports to the class of the cross product
$`\alpha \times [M]` with the fundamental chain and that is nonzero on the top column
$`E^{\infty}_{n,\cdot}` of the index spectral sequence. This is the statement for an arbitrary cycle
of $`\mathcal{K}` with a unit coefficient at the maximum,
{name (full := TauCeti.IsAdaptedPseudoGradient.exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero)}`exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero`
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`, applied to the fundamental chain: modulo
two on every closed base
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homologyMap_eq_crossChain_morseFundamentalChain_and_indexToTopColumnEInfty_ne_zero)}`exists_homologyMap_eq_crossChain_morseFundamentalChain_and_indexToTopColumnEInfty_ne_zero`),
and over any ring on every closed oriented base
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homologyMap_eq_crossChain_signedMorseFundamentalChain_and_indexToTopColumnEInfty_ne_zero)}`exists_homologyMap_eq_crossChain_signedMorseFundamentalChain_and_indexToTopColumnEInfty_ne_zero`).
Transport sends the component of $`u` at a critical point of index $`n` to the class of $`\alpha`
modulo two, and to the class of $`\pm\alpha`, with the fundamental sign of that point, over a ring
({name (full := TauCeti.IsAdaptedPseudoGradient.cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain)}`cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_crossChain`
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). This is the top-column form of the
statement that for the trivial fibration $`B \times F \to B` the class $`[B] \times \alpha` lives
over the fundamental class for every $`\alpha \ne 0`, which
{module -checked}`TauCeti.Geometry.Manifold.Morse.DG.Sphere.TrivialFibration` proves on the spheres
of dimension at least two, where every critical point of the height function is a cycle of
$`\mathcal{K}` for every chain system. The identification of the component at the maximum with the
shriek map $`i_!` of the inclusion of a point is not made here.

Declarations cited without a prefix are in the namespace
{name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.d_twistedCochainComplexChain_morseFundamentalChain_eq_zero)}`d_twistedCochainComplexChain_morseFundamentalChain_eq_zero`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.d_twistedCochainComplexChain_signedMorseFundamentalChain_eq_zero)}`d_twistedCochainComplexChain_signedMorseFundamentalChain_eq_zero`:
  the mod-two and the signed fundamental chains are cycles of the free complex of the augmented
  Barraud–Cornea cocycle.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homologyMap_eq_crossChain_morseFundamentalChain_and_indexToTopColumnEInfty_ne_zero)}`exists_homologyMap_eq_crossChain_morseFundamentalChain_and_indexToTopColumnEInfty_ne_zero`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homologyMap_eq_crossChain_signedMorseFundamentalChain_and_indexToTopColumnEInfty_ne_zero)}`exists_homologyMap_eq_crossChain_signedMorseFundamentalChain_and_indexToTopColumnEInfty_ne_zero`:
  for the trivial fibration, the cross products of the nonzero classes of the fibre with the
  fundamental chain lift to classes detected on the top column.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

open CategoryTheory MulOpposite Set Module HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

universe u

/-! ### Modulo two -/

section ModTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
  (hS : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1)

include h hS in
/-- *The mod-two fundamental chain is a cycle of the augmented complex.* If the chain system
{lean}`S` gives every trajectory between critical points of consecutive index the coefficient $`1`,
the sum of the critical points of top index {lean}`n` is a cycle of degree $`-n` of the free complex
$`\operatorname{ZMod}(2) \otimes \langle \operatorname{Crit} f \rangle` of the augmented
Barraud–Cornea cocycle. -/
theorem d_twistedCochainComplexChain_morseFundamentalChain_eq_zero {n : ℤ}
    (hn : -(finrank ℝ E : ℤ) + 1 = n) :
    (((TwistingCocycle.map (loopChainAugmentation Y y₀ (ZMod 2))
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplex
        (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2)
        (isDGAlgebra_trivialGrading (ZMod 2)).isDGRightModule).d _ n).hom
      ((TwistingCocycle.map (loopChainAugmentation Y y₀ (ZMod 2))
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplexChain (finrank ℝ E)
        (morseFundamentalChain hf) (morseFundamentalChain_eq_zero_of_natCast_ne hf)) = 0 := by
  rw [TwistingCocycle.twistedCochainComplex_d_twistedCochainComplexChain_eq_zero_iff _ hn]
  intro y
  have hm (x : criticalPoints 𝓘(ℝ, E) f) :
      (TwistingCocycle.map (loopChainAugmentation Y y₀ (ZMod 2))
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).m x y = h.morseBoundaryCoeff hf x y := by
    rw [TwistingCocycle.map_m, ← TwistingCocycle.augmentedMatrix_apply,
      h.augmentedMatrix_barraudCorneaCocycle hf hdense hθ hc S hS, Matrix.of_apply]
  simp_rw [hm]
  have h₀ := congrArg (· y) (h.morseBoundary_morseFundamentalChain hf)
  simp only [FunLike.coe_zero, Pi.zero_apply] at h₀
  rwa [morseBoundary_apply, Finsupp.sum_fintype _ _ (by simp)] at h₀

variable (F : Type) [TopologicalSpace F]

/-- The chains `C_*(F)` on the fibre of the trivial fibration `Y × F → Y`, on which the loops act
through their augmentation. -/
local notation "𝓛" =>
  liftingLocalSystem (R := ZMod 2) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀

include h hS in
/-- *The trivial fibration over a closed manifold, modulo two: cross products with the fundamental
chain are detected on the top column.* Let {lean}`p` be a critical point of top index $`n` and
{lean}`α` a cycle of the chains $`C_*(F)` with coefficients in {lean}`ZMod 2` on the fibre of the
trivial fibration $`Y \times F \to Y` that is not a boundary. If the chain system {lean}`S` gives
every trajectory between critical points of consecutive index the coefficient $`1`, there is a class
$`u` of the DG Morse homology of {lean}`M` with coefficients in the DG local system $`C_*(F')` of
the trivial fibration such that

* transport $`C_*(F') \to C_*(F)` sends $`u` to the class of the cross product $`\alpha \times [M]`
  of {lean}`α` with the mod-two fundamental chain, the sum of the critical points of index $`n`;
* $`u` is nonzero on the top column $`E^{\infty}_{n,\cdot}` of the index spectral sequence.

No orientation of {lean}`M` is needed. -/
theorem
    exists_homologyMap_eq_crossChain_morseFundamentalChain_and_indexToTopColumnEInfty_ne_zero
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    {a : ℤ} {α : (𝓛).toCochainComplex.X a} (hα : ((𝓛).toCochainComplex.d a (a + 1)).hom α = 0)
    (hαd : (gradedCochainComplexXEquiv a α).val ∉
      LinearMap.range (DGRightModuleCat.differential 𝓛)) :
    -- the right action of the loops on the fibre `{y₀} × F`, needed to elaborate the cross product
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
    ∃ u : (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem (ZMod 2) (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology
        (a + -(finrank ℝ E : ℤ)),
      (homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) _).hom u =
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓛).homologyπ _).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓛).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ (ZMod 2)) rfl α
              ((TwistingCocycle.map (loopChainAugmentation Y y₀ (ZMod 2))
                (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplexChain
                (finrank ℝ E) (morseFundamentalChain hf)
                (morseFundamentalChain_eq_zero_of_natCast_ne hf))) _ (by simp)
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ (ZMod 2))
              (fun b β ↦ op_smul_liftingLocalSystem_fst y₀ b β) rfl hα
              (h.d_twistedCochainComplexChain_morseFundamentalChain_eq_zero hf hdense hθ hc S hS
                rfl))) ∧
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexToTopColumnEInfty
        (DGRightModuleCat.differential _) (DGRightModuleCat.isDGRightModule _)
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x) _).hom u ≠
        0 := by
  exact hX.exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero hf
    hdense hθ hc S hp F rfl hα
    (h.d_twistedCochainComplexChain_morseFundamentalChain_eq_zero hf hdense hθ hc S hS rfl)
    (by
      simp [TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexChain,
        morseFundamentalChain_apply, hp]) hαd

end ModTwo

/-! ### Over any ring, on an oriented base -/

section Signed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))

include h hS in
/-- *The signed fundamental chain is a cycle of the augmented complex.* If the chain system
{lean}`S` gives every trajectory between critical points of consecutive index its sign for the
orientations {lean}`𝔬`, then for every orientation {lean}`oM` of {lean}`M` the sum of the critical
points of top index {lean}`n`, weighted by their fundamental signs, is a cycle of degree $`-n` of
the free complex $`R \otimes \langle \operatorname{Crit} f \rangle` of the augmented Barraud–Cornea
cocycle. -/
theorem d_twistedCochainComplexChain_signedMorseFundamentalChain_eq_zero {n : ℤ}
    (hn : -(finrank ℝ E : ℤ) + 1 = n) :
    (((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplex (0 : R →ₗ[R] R)
        (isDGAlgebra_trivialGrading R).isDGRightModule).d _ n).hom
      ((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplexChain (finrank ℝ E)
        (hX.signedMorseFundamentalChain 𝔬 oM hf R)
        (signedMorseFundamentalChain_eq_zero_of_natCast_ne hf)) = 0 := by
  rw [TwistingCocycle.twistedCochainComplex_d_twistedCochainComplexChain_eq_zero_iff _ hn]
  intro y
  have hm (x : criticalPoints 𝓘(ℝ, E) f) :
      (TwistingCocycle.map (loopChainAugmentation Y y₀ R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).m x y =
        (hX.signedMorseBoundaryCoeff 𝔬 x y : R) := by
    rw [TwistingCocycle.map_m]
    exact h.loopChainAugmentation_barraudCorneaCocycle_m_eq_signedMorseBoundaryCoeff hf hdense hθ
      hc S 𝔬 (hS x y)
  simp_rw [hm]
  have h₀ := congrArg (· y) (h.signedMorseBoundary_signedMorseFundamentalChain hf (R := R)
    (𝔬 := 𝔬) (oM := oM))
  simp only [FunLike.coe_zero, Pi.zero_apply] at h₀
  rwa [signedMorseBoundary_apply, Finsupp.sum_fintype _ _ (by simp)] at h₀

variable (F : Type u) [TopologicalSpace F]

/-- The chains `C_*(F)` on the fibre of the trivial fibration `Y × F → Y`, on which the loops act
through their augmentation. -/
local notation "𝓛" =>
  liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀

include h hS in
/-- *The trivial fibration over a closed oriented manifold: cross products with the fundamental
chain are detected on the top column.* Let {lean}`p` be a critical point of top index $`n`,
{lean}`oM` an orientation of {lean}`M`, and {lean}`α` a cycle of the chains $`C_*(F)` on the fibre
of the trivial fibration $`Y \times F \to Y` that is not a boundary. If the chain system {lean}`S`
gives every trajectory between critical points of consecutive index its sign for the orientations
{lean}`𝔬`, there is a class $`u` of the DG Morse homology of {lean}`M` with coefficients in the DG
local system $`C_*(F')` of the trivial fibration such that

* transport $`C_*(F') \to C_*(F)` sends $`u` to the class of the cross product $`\alpha \times [M]`
  of {lean}`α` with the fundamental chain for {lean}`oM`;
* $`u` is nonzero on the top column $`E^{\infty}_{n,\cdot}` of the index spectral sequence. -/
theorem
    exists_homologyMap_eq_crossChain_signedMorseFundamentalChain_and_indexToTopColumnEInfty_ne_zero
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    {a : ℤ} {α : (𝓛).toCochainComplex.X a} (hα : ((𝓛).toCochainComplex.d a (a + 1)).hom α = 0)
    (hαd : (gradedCochainComplexXEquiv a α).val ∉
      LinearMap.range (DGRightModuleCat.differential 𝓛)) :
    -- the right action of the loops on the fibre `{y₀} × F`, needed to elaborate the cross product
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).mulAction y₀
    letI := (MooreLiftingFunction.isTransitive_fst (F := F) (B := Y)).continuousSMul y₀
    ∃ u : (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology
        (a + -(finrank ℝ E : ℤ)),
      (homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) _).hom u =
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓛).homologyπ _).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓛).moduleCatCyclesMk
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).crossChain
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R) rfl α
              ((TwistingCocycle.map (loopChainAugmentation Y y₀ R)
                (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplexChain
                (finrank ℝ E) (hX.signedMorseFundamentalChain 𝔬 oM hf R)
                (signedMorseFundamentalChain_eq_zero_of_natCast_ne hf))) _ (by simp)
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).d_crossChain_eq_zero
              (𝓛).isDGRightModule (loopChainAugmentation Y y₀ R)
              (fun b β ↦ op_smul_liftingLocalSystem_fst y₀ b β) rfl hα
              (h.d_twistedCochainComplexChain_signedMorseFundamentalChain_eq_zero hf hdense hθ hc S
                𝔬 hS oM rfl))) ∧
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexToTopColumnEInfty
        (DGRightModuleCat.differential _) (DGRightModuleCat.isDGRightModule _)
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x) _).hom u ≠
        0 := by
  exact hX.exists_transportLocalSystemHom_fst_eq_crossChain_and_indexToTopColumnEInfty_ne_zero hf
    hdense hθ hc S hp F rfl hα
    (h.d_twistedCochainComplexChain_signedMorseFundamentalChain_eq_zero hf hdense hθ hc S 𝔬 hS
      oM rfl)
    (by
      rw [TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexChain,
        signedMorseFundamentalChain_apply]
      rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬) (oM := oM) hp with
        hs | hs <;> simp [hs]) hαd

end Signed

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
