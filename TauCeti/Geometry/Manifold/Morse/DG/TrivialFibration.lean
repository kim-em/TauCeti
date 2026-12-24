/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth.Tor
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.DegreeZero
import scripts.DocRoles

set_option doc.verso true

/-!
# The DG Morse complex of a trivial fibration

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, with an adapted
pseudo-gradient, $`S` a twisting chain system on its trajectory spaces, and $`\theta : M \to Y` a
map sending every critical point to $`y_0`. For the trivial fibration $`Y \times F \to Y`, the DG
Morse complex with coefficients in its DG local system only sees the classical counts of
trajectories.

* *The local system.* The lifting function of the projection pairs a path with a constant path, so
  the Moore loops act trivially on the fibre and their chains act on $`C_*(F)` through the
  augmentation $`\varepsilon` ({name}`TauCeti.op_smul_liftingLocalSystem_fst`). Transport from the
  fibre $`F'` of the Moore-path replacement is a quasi-isomorphism of DG local systems
  ({name}`TauCeti.isQuasiIso_transportLocalSystemHom`).
* *The twisted complex.* With coefficients $`\mathcal{F}` on which the chains on the loops act
  through $`\varepsilon`, the DG Morse complex is the twisted complex of the augmented
  Barraud–Cornea cocycle $`\varepsilon \circ m`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTrivialActionIso)}`dgMorseComplexTrivialActionIso`).
  So the DG Morse complex with coefficients in $`C_*(F')` is quasi-isomorphic to the twisted complex
  of $`\varepsilon \circ m` with coefficients in $`C_*(F)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom)}`quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom`).
* *The augmented cocycle.* Its entries vanish outside index difference one
  ({name}`TauCeti.TwistingCocycle.map_trivialAction_m_eq_zero`). Between critical points of
  consecutive index, for a chain system giving every trajectory the coefficient $`1`, the augmented
  entry is the number of trajectories
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.map_barraudCorneaCocycle_m)}`IsMorseSmale.map_barraudCorneaCocycle_m`),
  and with coefficients in {lean}`ZMod 2` it is the coefficient of the Morse boundary
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff)}`IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`).
  The free complex $`R \otimes \langle \operatorname{Crit} f \rangle` of the augmented cocycle is
  its twisted complex with coefficients in $`R`, whose differential has these entries. So for a
  Morse–Smale pseudo-gradient and such a chain system, the matrix entries of its differential
  between critical points of consecutive index are the counts of trajectories, and over
  {lean}`ZMod 2` the coefficients of the mod-two Morse boundary of $`f`. The comparison of this
  complex with
  {name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.ChainComplex")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseComplex`
  is in {module -checked}`TauCeti.Geometry.Manifold.Morse.DG.MorseComplex`.
* *The Künneth formula.* With coefficients acted on trivially the twisted complex is the tensor
  product of the coefficients with that free complex
  ({name}`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`). So over a field $`k` the
  cohomology of the DG Morse complex is
  $`\bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(k \otimes \langle \operatorname{Crit} f \rangle)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexHomologyTrivialActionIso)}`dgMorseComplexHomologyTrivialActionIso`),
  and for the trivial fibration, with coefficients in its DG local system,
  $`\bigoplus_{p + q = n} H^p(C_*(F)) \otimes H^q(k \otimes \langle \operatorname{Crit} f \rangle)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexHomologyFstIso)}`dgMorseComplexHomologyFstIso`).
* *The Künneth theorem over a semisimple ring.* The twisted complex of $`\varepsilon \circ m` is
  also the tensor product $`C_*(F) \otimes \mathcal{K}` of the coefficients with the complex
  $`\mathcal{K}` of free modules on $`\operatorname{Crit} f` whose differential has the augmented
  matrix $`\varepsilon(m x y)` ({name}`TauCeti.TwistingCocycle.mapTrivialActionTensorIso`). Over a
  semisimple ring, for instance a field, the homology of the DG Morse complex with coefficients
  acted on trivially is $`\bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(\mathcal{K})`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethIso)}`dgMorseHomologyTrivialActionKunnethIso`),
  and so is that of the DG Morse complex of the trivial fibration, with $`C_*(F)` for $`\mathcal{F}`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethIso)}`dgMorseHomologyFstKunnethIso`).
* *The Künneth theorem over a principal ideal domain.* Over a principal ideal domain $`R`, such as
  $`\mathbb{Z}`, torsion in $`H^p(\mathcal{F})` and $`H^q(\mathcal{K})` contributes to the homology
  of the DG Morse complex beyond the cross products. The Künneth sequence of the twisted complex of
  $`\varepsilon \circ m`
  ({name}`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact`) gives the exact
  sequence
  $`0 \longrightarrow \bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(\mathcal{K}) \longrightarrow H^n(\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle)`
  $`\longrightarrow \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(\mathcal{F}), H^q(\mathcal{K})) \longrightarrow 0`
  for coefficients acted on trivially
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethShortComplex_shortExact)}`dgMorseHomologyTrivialActionKunnethShortComplex_shortExact`),
  split when the cycles of $`\mathcal{F}` split off its terms
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethShortComplexSplitting)}`dgMorseHomologyTrivialActionKunnethShortComplexSplitting`),
  and the same sequence with $`C_*(F)` for $`\mathcal{F}` for the DG Morse complex of the trivial
  fibration, with coefficients in its DG local system
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethShortComplex_shortExact)}`dgMorseHomologyFstKunnethShortComplex_shortExact`),
  split when the cycles of $`C_*(F)` split off its terms
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethShortComplexSplitting)}`dgMorseHomologyFstKunnethShortComplexSplitting`).

The declarations cited by their short names are in the namespace
{name}`TauCeti.IsAdaptedPseudoGradient`. The twisting of the Barraud–Cornea cocycle is invisible for
the DG local system of a trivial fibration, unlike for the path-loop fibration, where the loops act
on their own chains: DG Morse homology then only sees the homology of the fibre and that of the free
complex $`k \otimes \langle \operatorname{Crit} f \rangle` of the augmented cocycle. For a
Morse–Smale pseudo-gradient over {lean}`ZMod 2` and a chain system giving every trajectory the
coefficient $`1`, the matrix entries of its differential between critical points of consecutive
index are the coefficients of the mod-two Morse boundary of $`f`
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff)}`IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`),
and the augmented complex is then the mod-two Morse complex
({name (scope := "TauCeti.Geometry.Manifold.Morse.DG.MorseComplex")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.augmentedCochainComplexIsoMorseComplex`,
in {module -checked}`TauCeti.Geometry.Manifold.Morse.DG.MorseComplex`). The identification of its
homology with the singular homology of $`M`, which would give $`H_*(M) \otimes H_*(F)`, is not made
here.

## Main definitions

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTrivialActionIso)}`dgMorseComplexTrivialActionIso`:
  with coefficients acted on trivially, the DG Morse complex is the twisted complex of the augmented
  Barraud–Cornea cocycle. Its $`\hom` and {name}`CategoryTheory.Iso.inv` are the identity of the
  functions on the critical points.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexHomologyTrivialActionIso)}`dgMorseComplexHomologyTrivialActionIso`:
  over a field, with coefficients acted on trivially, the Künneth isomorphism
  $`H^n(\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle) \cong \bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(k \otimes \langle \operatorname{Crit} f \rangle)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexHomologyFstIso)}`dgMorseComplexHomologyFstIso`:
  the same for the DG local system of the trivial fibration $`Y \times F \to Y`, with $`H^p(C_*(F))`
  as first factor.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethIso)}`dgMorseHomologyTrivialActionKunnethIso`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethIso)}`dgMorseHomologyFstKunnethIso`:
  the Künneth isomorphisms over a semisimple ring, with the augmented complex $`\mathcal{K}` as
  second factor, for coefficients acted on trivially and for the trivial fibration.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethShortComplex)}`dgMorseHomologyTrivialActionKunnethShortComplex`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethShortComplex)}`dgMorseHomologyFstKunnethShortComplex`:
  the Künneth short complexes over a principal ideal domain, with the $`\operatorname{Tor}_1` terms,
  for coefficients acted on trivially and for the trivial fibration, and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethShortComplexSplitting)}`dgMorseHomologyTrivialActionKunnethShortComplexSplitting`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethShortComplexSplitting)}`dgMorseHomologyFstKunnethShortComplexSplitting`
  their splittings.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom)}`quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom`:
  the DG Morse complex of the trivial fibration is quasi-isomorphic to the twisted complex of the
  augmented Barraud–Cornea cocycle with coefficients in the chains on the fibre.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.map_barraudCorneaCocycle_m)}`IsMorseSmale.map_barraudCorneaCocycle_m`:
  between consecutive indices the augmented entry counts trajectories, and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m)}`IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m`
  reads it in the loop chains.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff)}`IsMorseSmale.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m_eq_morseBoundaryCoeff)}`IsMorseSmale.map_trivialAction_barraudCorneaCocycle_m_eq_morseBoundaryCoeff`:
  modulo two it is the coefficient of the Morse boundary.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.ι_dgMorseComplexHomologyTrivialActionIso_inv)}`ι_dgMorseComplexHomologyTrivialActionIso_inv`:
  on each summand the inverse Künneth isomorphism is the homology cross product, and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexHomologyFstIso_hom)}`dgMorseComplexHomologyFstIso_hom`:
  for the trivial fibration it is preceded by transport to the fibre of the projection.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyTrivialActionKunnethShortComplex_shortExact)}`dgMorseHomologyTrivialActionKunnethShortComplex_shortExact`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseHomologyFstKunnethShortComplex_shortExact)}`dgMorseHomologyFstKunnethShortComplex_shortExact`:
  the Künneth sequences over a principal ideal domain are exact.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.1.
* C. Weibel, _An Introduction to Homological Algebra_, Theorem 3.6.3, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set
open scoped ContDiff Manifold

namespace TauCeti

universe u uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-! ### Coefficients acted on trivially -/

section TrivialAction

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type*} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- *The DG Morse complex with coefficients acted on trivially*: if the chains on the loops act on a
DG local system {lean}`𝓕` through their augmentation, the identity of the coefficients is an
isomorphism from the DG Morse complex $`\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle`
to the twisted complex of the augmented Barraud–Cornea cocycle $`\varepsilon \circ m`. -/
def dgMorseComplexTrivialActionIso (𝓕 : DGLocalSystem.{uM} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α) :
    hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
        (loopChainAugmentation Y y₀ R).trivialAction).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexTrivialActionIso
    𝓕.isDGRightModule _ h𝓕

/-- The isomorphism {name}`dgMorseComplexTrivialActionIso` is the identity of the underlying
functions on the critical points. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseComplexTrivialActionIso_hom_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (n : ℤ) (a : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).X n) :
    twistedCochainComplexXEquiv
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).mem_graded
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).twisting
        𝓕.isDGRightModule n (((hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕).hom.f
          n).hom a) =
      twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting 𝓕.isDGRightModule n a :=
  TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexTrivialActionIso_hom_f_apply
    _ _ _ h𝓕 n a

/-- The inverse of {name}`dgMorseComplexTrivialActionIso` is the identity of the underlying
functions on the critical points. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseComplexTrivialActionIso_inv_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (n : ℤ) (a : (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
      (loopChainAugmentation Y y₀ R).trivialAction).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule).X n) :
    twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting 𝓕.isDGRightModule n
        (((hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕).inv.f n).hom a) =
      twistedCochainComplexXEquiv
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).mem_graded
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ R).trivialAction).twisting 𝓕.isDGRightModule n a :=
  TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexTrivialActionIso_inv_f_apply
    _ _ _ h𝓕 n a

end TrivialAction

section TrivialFibration

variable {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- *The DG Morse complex of a trivial fibration only sees the augmented cocycle*: for the
projection $`Y \times F \to Y`, transport from the fibre of the Moore-path replacement, followed by
{name}`dgMorseComplexTrivialActionIso` for the chains on the fibre, on which the loops act
trivially, is a quasi-isomorphism from the DG Morse complex with coefficients in the DG local system
of the projection to the twisted complex of the augmented Barraud–Cornea cocycle with coefficients
in the chains on the fibre. -/
theorem quasiIso_map_transportLocalSystemHom_fst_comp_dgMorseComplexTrivialActionIso_hom
    (F : Type u) [TopologicalSpace F] :
    QuasiIso ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀) ≫
      (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S
        (liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
        fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α).hom) :=
  -- instance search does not identify the functor's `obj` with `dgMorseComplex`, so both
  -- quasi-isomorphisms are passed explicitly
  quasiIso_comp _ _ (hφ := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense
    hθ hc S (MooreLiftingFunction.isTransitive_fst (F := F)))
    (hφ' := quasiIso_of_isIso (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S
      (liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
      fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α).hom)

end TrivialFibration

/-! ### The augmented Barraud–Cornea cocycle -/

namespace IsMorseSmale

variable {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ} {hX}

/-- *Between consecutive indices the augmented Barraud–Cornea cocycle counts trajectories*: for a
chain system giving every trajectory from {lean}`x` to {lean}`y` the coefficient $`1`, the
augmentation of the entry at $`(x, y)` is the number of unparametrized trajectories from {lean}`x`
to {lean}`y`. This is the matrix of the differential of the free complex
$`R \otimes \langle \operatorname{Crit} f \rangle` of the augmented cocycle. -/
theorem map_barraudCorneaCocycle_m (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map (loopChainAugmentation Y y₀ R)).m x y =
      Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow x y)) := by
  rw [TwistingCocycle.map_m, ← augmentation_loopChainToGroupAlgebra,
    h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m hf hdense hθ hc S hind hS]

/-- *Between consecutive indices the augmented Barraud–Cornea cocycle counts trajectories*, read
in the loop chains through the trivial action: the image of the entry at $`(x, y)` is the number of
unparametrized trajectories from {lean}`x` to {lean}`y`. -/
theorem map_trivialAction_barraudCorneaCocycle_m (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
        (loopChainAugmentation Y y₀ R).trivialAction).m x y =
      algebraMap R (loopChainAlgebra Y y₀ R)
        (Nat.card (Quotient (Flow.connectingOrbitSetoid hX.flow x y))) := by
  rw [TwistingCocycle.map_m, DGAlgAugmentation.trivialAction_apply, ← TwistingCocycle.map_m,
    h.map_barraudCorneaCocycle_m hf hdense hθ hc S hind hS]

/-- *Modulo two the augmented Barraud–Cornea cocycle is the Morse boundary*: between consecutive
indices, for a chain system giving every trajectory the coefficient $`1`, the augmentation of the
entry at $`(x, y)` is the coefficient of {lean}`y` in the mod-two Morse boundary of {lean}`x`. So
between consecutive indices the matrix entries of the differential of the free complex
$`\mathbb{F}_2 \otimes \langle \operatorname{Crit} f \rangle` of the augmented cocycle are the
coefficients of the mod-two Morse boundary. -/
theorem map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff
    {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map (loopChainAugmentation Y y₀ (ZMod 2))).m x y =
      h.morseBoundaryCoeff hf x y := by
  rw [TwistingCocycle.map_m, ← augmentation_loopChainToGroupAlgebra,
    h.augmentation_loopChainToGroupAlgebra_barraudCorneaCocycle_m_eq_morseBoundaryCoeff hf hdense
      hc hθ S hind hS]

/-- *Modulo two the augmented Barraud–Cornea cocycle is the Morse boundary*, read in the loop chains
through the trivial action: between consecutive indices, for a chain system giving every trajectory
the coefficient $`1`, the image of the entry at $`(x, y)` is the coefficient of {lean}`y` in the
mod-two Morse boundary of {lean}`x`. -/
theorem map_trivialAction_barraudCorneaCocycle_m_eq_morseBoundaryCoeff
    {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (h : hX.IsMorseSmale)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2))
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w, NormalizedCubicalChain.zeroEquiv _ (ZMod 2) (S.chain x y 0) w = 1) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
        (loopChainAugmentation Y y₀ (ZMod 2)).trivialAction).m x y =
      algebraMap (ZMod 2) (loopChainAlgebra Y y₀ (ZMod 2)) (h.morseBoundaryCoeff hf x y) := by
  rw [TwistingCocycle.map_m, DGAlgAugmentation.trivialAction_apply, ← TwistingCocycle.map_m,
    h.map_barraudCorneaCocycle_m_eq_morseBoundaryCoeff hf hdense hc hθ S hind hS]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti

/-! ### The Künneth formula -/

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {k : Type u} [Field k]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k)

/-- *The Künneth formula for DG Morse homology with coefficients acted on trivially.* Over a field
{lean}`k`, if the chains on the loops act on a DG local system {lean}`𝓕` through their augmentation,
the cohomology of the DG Morse complex $`\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle`
is
$`\bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(k \otimes \langle \operatorname{Crit} f \rangle)`,
where $`k \otimes \langle \operatorname{Crit} f \rangle` is the free complex of the augmented
Barraud–Cornea cocycle, its twisted complex with coefficients in {lean}`k`. For a Morse–Smale
pseudo-gradient and a chain system giving every trajectory the coefficient $`1`, the differential of
$`k \otimes \langle \operatorname{Crit} f \rangle` counts the trajectories between critical points
of consecutive index ({name}`IsMorseSmale.map_barraudCorneaCocycle_m`). -/
def dgMorseComplexHomologyTrivialActionIso (𝓕 : DGLocalSystem.{u} Y y₀ k)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ k) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ k a • α)
    (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology n ≅
      GradedObject.Monoidal.tensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule).homology q) n :=
  ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexHomologyKunnethIso
    𝓕.isDGRightModule (loopChainAugmentation Y y₀ k) h𝓕 n).symm

/-- On the summand $`H^p(\mathcal{F}) \otimes H^q(k \otimes \langle \operatorname{Crit} f \rangle)`,
the inverse of {name}`dgMorseComplexHomologyTrivialActionIso` is the homology cross product followed
by the identification of the tensor product complex with the DG Morse complex. -/
@[reassoc (attr := simp)]
theorem ι_dgMorseComplexHomologyTrivialActionIso_inv (𝓕 : DGLocalSystem.{u} Y y₀ k)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ k) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ k a • α)
    (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule).homology q) p q n hpq ≫
      (hX.dgMorseComplexHomologyTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕 n).inv =
    HomologicalComplex.homologyCross 𝓕.toCochainComplex
        (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule) p q n hpq ≫
      HomologicalComplex.homologyMap
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexTensorIso
          𝓕.isDGRightModule (loopChainAugmentation Y y₀ k) h𝓕).hom n :=
  TwistingCocycle.ι_twistedCochainComplexHomologyKunnethIso_hom _ _ _ h𝓕 p q n hpq

/-- *The Künneth formula for the DG Morse homology of a trivial fibration.* Over a field {lean}`k`,
the cohomology of the DG Morse complex with coefficients in the DG local system of the projection
$`Y \times F \to Y`, the chains on the fibre of its Moore-path replacement, is
$`\bigoplus_{p + q = n} H^p(C_*(F)) \otimes H^q(k \otimes \langle \operatorname{Crit} f \rangle)`.
Here $`C_*(F)` is the complex of chains on the fibre $`\{y_0\} \times F` of the projection, and
$`k \otimes \langle \operatorname{Crit} f \rangle` is the free complex of the augmented
Barraud–Cornea cocycle, its twisted complex with coefficients in {lean}`k`. The isomorphism is
transport from the fibre of the Moore-path replacement to the fibre of the projection, followed by
{name}`dgMorseComplexHomologyTrivialActionIso`. -/
def dgMorseComplexHomologyFstIso (F : Type u) [TopologicalSpace F] (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem k (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ (liftingLocalSystem (R := k)
          (MooreLiftingFunction.isTransitive_fst (F := F)) y₀).toCochainComplex.homology p)
        (fun q ↦ (((hX.barraudCorneaCocycle hf hdense hθ hc S).map
          (loopChainAugmentation Y y₀ k)).twistedCochainComplex 0
          (isDGAlgebra_trivialGrading k).isDGRightModule).homology q) n :=
  -- instance search does not identify the functor's `obj` with `dgMorseComplex`, so the
  -- isomorphism on cohomology is extracted from the quasi-isomorphism explicitly
  @asIso _ _ _ _ (HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n)
    ((quasiIsoAt_iff_isIso_homologyMap _ n).mp
      ((hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
        (MooreLiftingFunction.isTransitive_fst (F := F))).quasiIsoAt n)) ≪≫
    hX.dgMorseComplexHomologyTrivialActionIso hf hdense hθ hc S
      (liftingLocalSystem (R := k) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n

/-- {name}`dgMorseComplexHomologyFstIso` is the map on cohomology of transport from the fibre of the
Moore-path replacement to the fibre of the projection, followed by
{name}`dgMorseComplexHomologyTrivialActionIso`, whose inverse is the homology cross product on each
summand ({name}`ι_dgMorseComplexHomologyTrivialActionIso_inv`). -/
theorem dgMorseComplexHomologyFstIso_hom (F : Type u) [TopologicalSpace F] (n : ℤ) :
    (hX.dgMorseComplexHomologyFstIso hf hdense hθ hc S F n).hom =
      HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n ≫
        (hX.dgMorseComplexHomologyTrivialActionIso hf hdense hθ hc S
          (liftingLocalSystem (R := k) (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)
          (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).hom :=
  (rfl)

end IsAdaptedPseudoGradient

end TauCeti

/-! ### The Künneth theorem for a trivial fibration -/

namespace TauCeti

namespace IsAdaptedPseudoGradient

open CategoryTheory

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Set.Ioo (f y) (f x) ⊆ closure (Set.range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (F : Type u) [TopologicalSpace F]

/-- *The Künneth theorem for the DG Morse complex with coefficients acted on trivially.* If the
chains on the loops act on a DG local system {lean}`𝓕` through their augmentation, then over a
semisimple ring {lean}`R`, for instance a field, the homology of the DG Morse complex of {lean}`f`
with coefficients in {lean}`𝓕` is

$`H^n \cong \bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(\mathcal{K})`,

where $`H^p(\mathcal{F})` is the homology of the underlying complex of {lean}`𝓕` and $`\mathcal{K}`
is the augmented complex of the Barraud–Cornea cocycle
({name}`TauCeti.TwistingCocycle.augmentedCochainComplex`), the complex of augmented counts of
trajectories between critical points. It is the map in homology of
{name}`dgMorseComplexTrivialActionIso`, followed by the inverse of the Künneth isomorphism
{name}`TauCeti.TwistingCocycle.mapTrivialActionHomologyKunnethIso`. -/
noncomputable def dgMorseHomologyTrivialActionKunnethIso [IsSemisimpleRing R]
    (𝓕 : DGLocalSystem.{u} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
          (loopChainAugmentation Y y₀ R)).homology q) n :=
  HomologicalComplex.homologyMapIso (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕) n ≪≫
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).mapTrivialActionHomologyKunnethIso
      (loopChainAugmentation Y y₀ R) 𝓕.isDGRightModule n).symm

/-- On the summand $`H^p(\mathcal{F}) \otimes H^q(\mathcal{K})`, the inverse of
{name}`dgMorseHomologyTrivialActionKunnethIso` is the cross product followed by the map in homology
of {name}`TauCeti.TwistingCocycle.mapTrivialActionTensorIso` and of the inverse of
{name}`dgMorseComplexTrivialActionIso`. -/
@[reassoc (attr := simp)]
theorem ι_dgMorseHomologyTrivialActionKunnethIso_inv [IsSemisimpleRing R]
    (𝓕 : DGLocalSystem.{u} Y y₀ R)
    (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)
    (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ 𝓕.toCochainComplex.homology p)
        (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
          (loopChainAugmentation Y y₀ R)).homology q) p q n hpq ≫
        (hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S 𝓕 h𝓕 n).inv =
      HomologicalComplex.homologyCross _ _ p q n hpq ≫
        HomologicalComplex.homologyMap
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).mapTrivialActionTensorIso
            (loopChainAugmentation Y y₀ R) 𝓕.isDGRightModule).hom n ≫
          HomologicalComplex.homologyMap
            (hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕).inv n := by
  simp [dgMorseHomologyTrivialActionKunnethIso]

/-- *The Künneth theorem for the DG Morse complex of a trivial fibration.* Over a semisimple ring
{lean}`R`, for instance a field, the homology of the DG Morse complex of {lean}`f` with coefficients
in the DG local system $`C_*(F')` of the projection $`Y \times F \to Y` is

$`H^n \cong \bigoplus_{p + q = n} H^p(C_*(F)) \otimes H^q(\mathcal{K})`,

where $`C_*(F)` is the underlying complex of the chains on the fibre of the projection over
{lean}`y₀`, on which the loops act trivially, and $`\mathcal{K}` is the augmented complex of the
Barraud–Cornea cocycle. It is the map in homology of the quasi-isomorphism given by transport
({name}`quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom`), followed by
{name}`dgMorseHomologyTrivialActionKunnethIso`. -/
noncomputable def dgMorseHomologyFstKunnethIso [IsSemisimpleRing R] (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ (liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F))
          y₀).toCochainComplex.homology p)
        (fun q ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).augmentedCochainComplex
          (loopChainAugmentation Y y₀ R)).homology q) n :=
  haveI := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (MooreLiftingFunction.isTransitive_fst (F := F))
  isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n ≪≫
    hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S _
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n

/-- The inverse of {name}`dgMorseHomologyFstKunnethIso`, followed by the map in homology of
transport, is the inverse of {name}`dgMorseHomologyTrivialActionKunnethIso` for the chains on the
fibre. On the summand $`H^p(C_*(F)) \otimes H^q(\mathcal{K})` this is, by
{name}`ι_dgMorseHomologyTrivialActionKunnethIso_inv`, the cross product followed by the map in
homology of {name}`TauCeti.TwistingCocycle.mapTrivialActionTensorIso` and of the inverse of
{name}`dgMorseComplexTrivialActionIso`. -/
@[reassoc]
theorem dgMorseHomologyFstKunnethIso_inv_comp_homologyMap [IsSemisimpleRing R] (n : ℤ) :
    (hX.dgMorseHomologyFstKunnethIso hf hdense hθ hc S F n).inv ≫
        HomologicalComplex.homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
          (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n =
      (hX.dgMorseHomologyTrivialActionKunnethIso hf hdense hθ hc S _
        (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).inv := by
  have := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (MooreLiftingFunction.isTransitive_fst (F := F))
  -- The source of `isoOfQuasiIsoAt` is an object of `dgMorseComplexFunctor`, which is
  -- `dgMorseComplex` only after unfolding the functor, so `Iso.trans_inv` and
  -- `isoOfQuasiIsoAt_inv_hom_id` are applied up to that unfolding rather than rewritten with.
  exact (Category.assoc _ _ _).trans <|
    (whisker_eq _ (isoOfQuasiIsoAt_inv_hom_id _ n)).trans (Category.comp_id _)


/-! ### The Künneth sequence over a principal ideal domain -/

section TorKunneth

variable [NoZeroDivisors R] [IsPrincipalIdealRing R] (𝓕 : DGLocalSystem.{u} Y y₀ R)
  (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)

/-- The Künneth short complex of the twisted complex of the augmented Barraud–Cornea cocycle, with
coefficients in `𝓕`. -/
local notation "𝒮" => TwistingCocycle.twistedHomologyKunnethShortComplex 𝓕.isDGRightModule
  (TwistingCocycle.map (DGAlgAugmentation.trivialAction (loopChainAugmentation Y y₀ R))
    (hX.barraudCorneaCocycle hf hdense hθ hc S))
  (TwistingCocycle.augmentedMatrix (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))
  (fun _ _ ↦ TwistingCocycle.augmentedMatrix_degree (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))
  (TwistingCocycle.augmentedMatrix_mul_self (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))
  (TwistingCocycle.op_smul_map_trivialAction_m (hX.barraudCorneaCocycle hf hdense hθ hc S)
    (loopChainAugmentation Y y₀ R))

/-- The identification of the DG Morse complex with coefficients acted on trivially with the
twisted complex of the augmented Barraud–Cornea cocycle. -/
local notation "𝒥" => hX.dgMorseComplexTrivialActionIso hf hdense hθ hc S 𝓕 h𝓕

/-- The Künneth short complex of the DG Morse complex with coefficients acted on trivially,

$`\bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(\mathcal{K}) \longrightarrow H^n(\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle) \longrightarrow \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(\mathcal{F}), H^q(\mathcal{K}))`,

where $`\mathcal{K}` is the augmented complex of the Barraud–Cornea cocycle. It is the Künneth short
complex of the twisted complex of the augmented cocycle
({name}`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex`), read on the DG Morse complex
through {name}`dgMorseComplexTrivialActionIso`: its middle term is replaced along the isomorphism
this induces in homology ({name}`CategoryTheory.ShortComplex.transportX₂`). -/
noncomputable abbrev dgMorseHomologyTrivialActionKunnethShortComplex (n : ℤ) :
    ShortComplex (ModuleCat.{u} R) :=
  (𝒮 n).transportX₂ (HomologicalComplex.homologyMapIso (𝒥) n).symm

/-- *The Künneth theorem for the DG Morse complex with coefficients acted on trivially, over a
principal ideal domain.* If the chains on the loops act on a DG local system {lean}`𝓕` through their
augmentation, then over a principal ideal domain {lean}`R`, such as $`\mathbb{Z}`, the sequence

$`0 \longrightarrow \bigoplus_{p + q = n} H^p(\mathcal{F}) \otimes H^q(\mathcal{K}) \longrightarrow H^n(\mathcal{F} \otimes \langle \operatorname{Crit} f \rangle) \longrightarrow \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(\mathcal{F}), H^q(\mathcal{K})) \longrightarrow 0`

is exact, where $`H^p(\mathcal{F})` is the homology of the underlying complex of {lean}`𝓕` and
$`\mathcal{K}` is the augmented complex of the Barraud–Cornea cocycle, the complex of augmented
counts of trajectories between critical points. No hypothesis is imposed on {lean}`𝓕`. In the
homological degrees $`H_k = H^{-k}` the last term is
$`\bigoplus_{a + b = k - 1} \operatorname{Tor}_1(H_a(\mathcal{F}), H_b(\mathcal{K}))`. -/
theorem dgMorseHomologyTrivialActionKunnethShortComplex_shortExact (n : ℤ) :
    (hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S 𝓕 h𝓕 n).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.transportX₂Iso _ _)
    (TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact _ _ _ _ _ _ n)

/-- *The Künneth sequence of the DG Morse complex with coefficients acted on trivially splits* when
the cycles of the underlying complex of {lean}`𝓕` split off its terms, for instance when its terms
are free over the principal ideal domain {lean}`R`. The splitting is transported from that of the
Künneth sequence of the twisted complex
({name}`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplexSplitting`), which is built from
chosen splittings of the cycles and is not natural. -/
noncomputable def dgMorseHomologyTrivialActionKunnethShortComplexSplitting
    [∀ p, IsSplitMono (𝓕.toCochainComplex.iCycles p)] (n : ℤ) :
    (hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S 𝓕 h𝓕 n).Splitting :=
  (TwistingCocycle.twistedHomologyKunnethShortComplexSplitting _ _ _ _ _ _ n).ofIso
    (ShortComplex.transportX₂Iso _ _)

/-- The Künneth short complex of the DG Morse complex of the trivial fibration $`Y \times F \to Y`,
with coefficients in its DG local system $`C_*(F')`,

$`\bigoplus_{p + q = n} H^p(C_*(F)) \otimes H^q(\mathcal{K}) \longrightarrow H^n(C_*(F') \otimes \langle \operatorname{Crit} f \rangle)`
$`\longrightarrow \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(C_*(F)), H^q(\mathcal{K}))`,

where $`C_*(F)` is the complex of chains on the fibre of the projection over {lean}`y₀` and
$`\mathcal{K}` is the augmented complex of the Barraud–Cornea cocycle. It is the Künneth short
complex of the DG Morse complex with coefficients in $`C_*(F)`, on which the loops act trivially,
with its middle term replaced along the isomorphism induced in homology by transport from the fibre
$`F'` of the Moore-path replacement
({name}`quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom`). -/
noncomputable abbrev dgMorseHomologyFstKunnethShortComplex (n : ℤ) :
    ShortComplex (ModuleCat.{u} R) :=
  haveI := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (MooreLiftingFunction.isTransitive_fst (F := F))
  (hX.dgMorseHomologyTrivialActionKunnethShortComplex hf hdense hθ hc S _
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).transportX₂
    (X := (hX.dgMorseComplex hf hdense hθ hc S
      (fibrationLocalSystem R (ContinuousMap.fst : C(Y × F, Y)) y₀)).homology n)
    (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
      (transportLocalSystemHom (MooreLiftingFunction.isTransitive_fst (F := F)) y₀)) n).symm

/-- *The Künneth theorem for the DG Morse complex of a trivial fibration, over a principal ideal
domain.* Over a principal ideal domain {lean}`R`, such as $`\mathbb{Z}`, the homology of the DG
Morse complex of {lean}`f` with coefficients in the DG local system $`C_*(F')` of the projection
$`Y \times F \to Y` sits in the exact sequence

$`0 \longrightarrow \bigoplus_{p + q = n} H^p(C_*(F)) \otimes H^q(\mathcal{K}) \longrightarrow H^n(C_*(F') \otimes \langle \operatorname{Crit} f \rangle)`
$`\longrightarrow \bigoplus_{p + q = n + 1} \operatorname{Tor}_1(H^p(C_*(F)), H^q(\mathcal{K})) \longrightarrow 0`,

where $`C_*(F)` is the complex of chains on the fibre of the projection over {lean}`y₀` and
$`\mathcal{K}` is the augmented complex of the Barraud–Cornea cocycle. -/
theorem dgMorseHomologyFstKunnethShortComplex_shortExact (n : ℤ) :
    (hX.dgMorseHomologyFstKunnethShortComplex hf hdense hθ hc S F n).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.transportX₂Iso _ _)
    (hX.dgMorseHomologyTrivialActionKunnethShortComplex_shortExact hf hdense hθ hc S _
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n)

/-- *The Künneth sequence of the DG Morse complex of a trivial fibration splits* when the cycles of
the chains $`C_*(F)` on the fibre split off their terms, for instance over a principal ideal domain
such as $`\mathbb{Z}`, where the chains are free. The splitting is transported from that of the
Künneth sequence with coefficients in $`C_*(F)`
({name}`dgMorseHomologyTrivialActionKunnethShortComplexSplitting`), which is built from chosen
splittings of the cycles and is not natural. -/
noncomputable def dgMorseHomologyFstKunnethShortComplexSplitting
    [∀ p, IsSplitMono ((liftingLocalSystem (R := R) (MooreLiftingFunction.isTransitive_fst (F := F))
      y₀).toCochainComplex.iCycles p)] (n : ℤ) :
    (hX.dgMorseHomologyFstKunnethShortComplex hf hdense hθ hc S F n).Splitting :=
  (hX.dgMorseHomologyTrivialActionKunnethShortComplexSplitting hf hdense hθ hc S _
      (fun a α ↦ op_smul_liftingLocalSystem_fst y₀ a α) n).ofIso
    (ShortComplex.transportX₂Iso _ _)

end TorKunneth

end IsAdaptedPseudoGradient

end TauCeti
