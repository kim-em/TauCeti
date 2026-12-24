/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.Continuation.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.RowFinite
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import scripts.DocRoles

set_option doc.verso true

/-!
# The DG Morse direct map is the map of total spaces

Let $`\varphi : M \to M'` be a continuous map between compact boundaryless manifolds carrying Morse
functions $`f_0`, $`f_1` with Morse–Smale adapted pseudo-gradients, whose trajectories are evaluated
into the Moore loops of $`(Y_0, x_0)` through $`\theta_0 : M \to Y_0` and of $`(Y, y_0)` through
$`\theta : M' \to Y`. Let $`g : (Y_0, x_0) \to (Y, y_0)` be a based map with a homotopy $`H` from
$`g \circ \theta_0` to $`\theta \circ \varphi`. The Morse–Smale condition on $`\varphi` is used only
for the corollaries in the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, over
rings whose only unit is $`1`. Under the identifications of the DG Morse complexes with row-finite
twisted complexes, the DG Morse direct map
({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`) is the direct map of the
row-finite continuation cocycle {name}`TauCeti.IsAdaptedPseudoGradient.rowFiniteMorseDirectCocycle`.
Read between the Morse Brown models of $`f_0` and $`f_1`
({name}`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), whose cocycles are these Barraud–Cornea
cocycles, it is {forward}`TauCeti.IsAdaptedPseudoGradient.morseBrownModelDirectCocycle`, with the
same entries.

Brown's theorem identifies the homology of the base with coefficients in the fibre chains
$`C_*(F'_p)` of a map $`p : Z \to Y_0` with the homology of $`Z`
({name}`TauCeti.BrownModel.fibrationHomologyIso`), and direct maps of Brown models correspond to
maps of total spaces as soon as the continuation cocycle preserves the augmentations of the
generators of index zero
({name (full := TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq)}`BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq`,
in the namespace TauCeti). This file reduces that degree-zero condition for the DG Morse direct map
to a condition on the chains at the minima, over any coefficient ring
({forward (full := TauCeti.IsAdaptedPseudoGradient.augmentation_morseBrownModel_comparison_eq_of_augment_eq)}`augmentation_morseBrownModel_comparison_eq_of_augment_eq`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). The evaluated Latour cell of a critical
point $`x` of index $`0` of $`f_0`, a point, has the augmentation $`\varepsilon(\Gamma_0(x))` of its
chain. The image of $`x` under the direct cocycle, followed by the evaluated Latour cells of $`f_1`,
has augmentation $`\sum_r \varepsilon(\nu(x, r)) \varepsilon(\Gamma_1(r))`; changing the collapse
map does not change the augmentations of the entries
({name}`TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_morseDirectCocycle_ν`), and the
augmentation of an entry of the continuation cocycle along $`\varphi` is that of the chain
$`T(x, r)` of the continuation chain system it evaluates. So the condition is

$`\varepsilon(\Gamma_0(x)) = \sum_r \varepsilon(T(x, r)) \varepsilon(\Gamma_1(r))` at every critical
point $`x` of index $`0` of $`f_0`.

When $`\varphi` is Morse–Smale, only the minimum $`r_0` of $`f_1` whose stable manifold contains
$`\varphi x` contributes, since every other continuation space from $`x` is empty; for chains of
integral fundamental classes the condition then says that the signs of the points which
$`\Gamma_0(x)`, $`T(x, r_0)` and $`\Gamma_1(r_0)` represent are compatible. Over a coefficient ring
whose only unit is $`1`, such as {lean}`ZMod 2`, it holds when $`\varphi` is Morse–Smale and the
cell chain systems on the Latour cells and the continuation chain system along $`\varphi` represent
fundamental classes, since then all three augmentations are $`1`
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting)}`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).

Hence, for a commutative square $`p' \circ k = g \circ p` whose fibration comparisons are
quasi-isomorphisms, for instance over CW bases, the direct map of the square on homology with
fibre-chain coefficients is the map $`k_* : H_n(Z) \to H_n(Z')` under Brown's isomorphisms for the
Morse Brown models, over any ring under the condition on the chains at the minima
({forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq)}`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`), and over a ring whose only unit is $`1`
for chains of fundamental classes
({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom)}`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). This is the part of
Theorem 7.2.1 of Barraud, Damian, Humilière and Oancea saying that direct maps correspond to maps of
total spaces, for the DG Morse complexes of given representing chain systems.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.morseBrownModelDirectCocycle`: the continuation cocycle
  of the DG Morse direct map, between the cocycles of the Morse Brown models.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`, over any coefficient ring:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.augmentation_morseBrownModel_comparison_eq_of_augment_eq)}`augmentation_morseBrownModel_comparison_eq_of_augment_eq`:
  under the condition on the chains at the minima, the continuation cocycle of the DG Morse direct
  map preserves the augmentations of the evaluated Latour cells of the critical points of index
  $`0`;
  {forward (full := TauCeti.IsAdaptedPseudoGradient.augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq)}`augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq`
  is the same statement for {forward}`TauCeti.IsAdaptedPseudoGradient.rowFiniteMorseDirectCocycle`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq)}`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq`:
  under the same condition, the direct map of a commutative square of fibrations is the map of total
  spaces under Brown's isomorphisms.

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, over a coefficient ring
whose only unit is $`1`, for chains of fundamental classes:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting)}`augment_chain_eq_sum_augment_mul_of_isRepresenting`:
  the chains at the minima satisfy the condition.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.augmentation_morseBrownModel_comparison_eq)}`augmentation_morseBrownModel_comparison_eq`:
  the direct cocycle preserves the augmentations at the minima.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom)}`homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom`:
  the direct map of a commutative square of fibrations is the map of total spaces.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7 (Theorem 7.2.1).
* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (K : Type*) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)

variable (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
        (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
          (pathFromChainAugmentationHom Y₀ x₀ K R ∘
            Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u =
        (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u' +
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

section DirectCocycle

variable (hX₀ φ hX₁)

/-- *The continuation cocycle of the DG Morse direct map between the Morse Brown models*: the
row-finite continuation cocycle {name}`rowFiniteMorseDirectCocycle`, read as a continuation cocycle
from the image under $`C_*(\Omega g)` of the cocycle of the Morse Brown model of {lean}`f₀` to the
cocycle of the Morse Brown model of {lean}`f₁`. These cocycles are the row-finite Barraud–Cornea
cocycles ({name}`morseBrownModel_cocycle`), and the entries are those of
{name}`rowFiniteMorseDirectCocycle` ({forward}`morseBrownModelDirectCocycle_ν`). This is the form in
which direct maps of Brown models, and Brown's theorem, apply to the DG Morse direct map. -/
def morseBrownModelDirectCocycle :
    RowFiniteContinuationCocycle
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).cocycle.map (loopChainMap R g hg))
      (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).cocycle :=
  RowFiniteContinuationCocycle.ofTotalGrading
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T).ν
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T).ν_mem_rowFiniteTotalGrading
    fun x ↦ by
      rw [morseBrownModel_cocycle, morseBrownModel_cocycle]
      exact ((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T).continuation x).symm

/-- The entries of the continuation cocycle of the DG Morse direct map between the Morse Brown
models are those of {name}`rowFiniteMorseDirectCocycle`. -/
@[simp]
theorem morseBrownModelDirectCocycle_ν :
    (hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T K Γ₀ Γ₁ hε₀ hε₁).ν =
      (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm T).ν :=
  RowFiniteContinuationCocycle.ofTotalGrading_ν _ _ _

end DirectCocycle

/-! ### The degree-zero condition over an arbitrary ring -/

section AugmentEq

variable (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
  NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
    ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
      NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))

include hnorm

/-- *The direct cocycle preserves the augmentations at the minima, over any ring.* Suppose that at
every critical point {lean}`x` of index $`0` of {lean}`f₀` the chain of the Latour cell of {lean}`x`
has the augmentation $`\sum_r \varepsilon(T(x, r)) \varepsilon(\Gamma_1(r))` of the chains of the
continuation spaces from {lean}`x` followed by the chains of the Latour cells of {lean}`f₁`. Then
the evaluated Latour cell of {lean}`x` in the Morse Brown model of {lean}`f₀` and the image of
{lean}`x` under the continuation cocycle of the DG Morse direct map, followed by the evaluated
Latour cells of {lean}`f₁`, have the same augmentation. This is the condition under which the direct
cocycle lifts the based map {lean}`g` between the Morse Brown models
({name}`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`). When {lean}`φ` is Morse–Smale and
the chains are of integral fundamental classes, the hypothesis is a sign condition on the points
that they represent; over a ring whose only unit is $`1` it holds when {lean}`φ` is Morse–Smale for
chains representing fundamental classes
({forward}`IsMorseSmaleMap.augment_chain_eq_sum_augment_mul_of_isRepresenting`). -/
theorem augmentation_morseBrownModel_comparison_eq_of_augment_eq
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).ν x)) := by
  rw [morseBrownModel_comparison, morseBrownModel_comparison, morseBrownModelDirectCocycle_ν,
    CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain, hnorm x (by exact_mod_cast hx),
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  -- Each term is the augmentation of an entry of the continuation cocycle along `φ`, which is that
  -- of the chain of `T` it evaluates, times the augmentation of an evaluated Latour cell.
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [cubicalChainModuleAugmentation_smul, ← loopChainAugmentation_def,
    rowFiniteMorseDirectCocycle_ν, loopChainAugmentation_morseDirectCocycle_ν,
    loopChainAugmentation_morseContinuationCocycle_ν,
    CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain]

/-- *The row-finite direct cocycle preserves the augmentations at the minima, over any ring.*
This is {name}`augmentation_morseBrownModel_comparison_eq_of_augment_eq` with the entries of
{name}`rowFiniteMorseDirectCocycle`, which are those of {name}`morseBrownModelDirectCocycle`
({name}`morseBrownModelDirectCocycle_ν`). -/
theorem augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle_of_augment_eq
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T).ν x)) := by
  rw [← morseBrownModelDirectCocycle_ν (K := K) (Γ₀ := Γ₀) (Γ₁ := Γ₁) (hε₀ := hε₀) (hε₁ := hε₁)]
  exact augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hnorm x hx

/-- *The DG Morse direct map is the map of total spaces, over any ring.* Suppose that at every
critical point $`x` of index $`0` of {lean}`f₀` the chain of the Latour cell of $`x` has the
augmentation $`\sum_r \varepsilon(T(x, r)) \varepsilon(\Gamma_1(r))`. For a commutative square
$`p' \circ k = g \circ p` of maps $`p : Z \to Y_0` and $`p' : Z' \to Y` whose fibration comparisons
into the chains on the total spaces are quasi-isomorphisms, for instance over CW bases
({name}`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`), the direct map of the
square along the continuation cocycle of the DG Morse direct map, from the homology of {lean}`M`
with coefficients in $`C_*(F'_p)` to the homology of {lean}`M'` with coefficients in
$`C_*(F'_{p'})`, is the map $`k_* : H_n(Z) \to H_n(Z')` under the isomorphisms of Brown's theorem
for the Morse Brown models. -/
@[reassoc]
theorem
  homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom_of_augment_eq
    {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)} {p' : C(Z', Y)}
    (k : C(Z, Z')) (hsq : p'.comp k = g.comp p)
    [QuasiIso
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).projFibrationComparisonCochainMap p)]
    [QuasiIso
      ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).projFibrationComparisonCochainMap p')]
    (n : ℕ) :
    HomologicalComplex.homologyMap
        ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).fibrationDirectMap k hsq) (-n) ≫
        ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).fibrationHomologyIso p' n).hom =
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).fibrationHomologyIso p n).hom ≫
        HomologicalComplex.homologyMap
          ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n :=
  BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq _ _ _
    (augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hnorm) k hsq n

end AugmentEq

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ)
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {μ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseLatourCell c₀ x))
      (hX₀.morseLatourCellBoundary c₀ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ).toNat}
  {μ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseLatourCell c₁ x))
      (hX₁.morseLatourCellBoundary c₁ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ).toNat}

include h

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
include h₀ h₁ hf₀ in
/-- *The chains at the minima of fundamental classes satisfy the degree-zero condition.* Over a
coefficient ring whose only unit is $`1`, such as {lean}`ZMod 2`, let the cell chain systems
{lean}`Γ₀` and {lean}`Γ₁` represent classes of the Latour cells of {lean}`f₀` and {lean}`f₁` that
are fundamental at the critical points of index $`0`, and the continuation chain system {lean}`T`
along the Morse–Smale map {lean}`φ` represent fundamental classes of the continuation spaces. Then
at every critical point {lean}`x` of index $`0` of {lean}`f₀` the chain of the Latour cell of
{lean}`x` has the augmentation $`\sum_r \varepsilon(T(x, r)) \varepsilon(\Gamma_1(r))`: both sides
are $`1`, the only nonzero term being that of the minimum $`r_0` of {lean}`f₁` whose stable manifold
contains {lean}`φ x`. -/
theorem augment_chain_eq_sum_augment_mul_of_isRepresenting [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hx : manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0) :
    NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
      ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
        NormalizedCubicalChain.augment _ R (Γ₁.chain r 0) := by
  obtain ⟨r₀, hr₀, -⟩ :=
    h.existsUnique_nonempty_morseContinuationSpace_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hx
  have hxr₀ := (h.nonempty_morseContinuationSpace_iff_of_manifoldMorseIndex_eq_zero h₀ h₁ hf₀
    hx).1 hr₀
  have hr := h.manifoldMorseIndex_le_of_nonempty_morseContinuationSpace h₀ h₁ hf₀ hr₀
  rw [h₀.augment_chain_eq_one_of_isRepresenting hf₀ hc₀ hμ₀ hΓ₀ hx,
    h.sum_augment_chain_mul_eq_of_mem_stableSet h₀ h₁ hf₀ hc₀ hc₁ T hx hxr₀,
    h₁.augment_chain_eq_one_of_isRepresenting hf₁ hc₁ hμ₁ hΓ₁ (by omega), mul_one]
  exact (isUnit_iff_eq_one.1 (h.isUnit_augment_chain_of_isRepresenting h₀ h₁ hf₀ hc₀ hc₁ T hT hx
    hxr₀ (hμT x r₀ (by exact_mod_cast hr)))).symm

/-- *The direct cocycle preserves the augmentations at the minima.* Over a coefficient ring whose
only unit is $`1`, such as {lean}`ZMod 2`, let the cell chain systems {lean}`Γ₀` and {lean}`Γ₁`
represent classes of the Latour cells of {lean}`f₀` and {lean}`f₁` that are fundamental at the
critical points of index $`0`, and the continuation chain system {lean}`T` along the Morse–Smale map
{lean}`φ` represent fundamental classes of the continuation spaces. Then, at every critical point
{lean}`x` of index $`0` of {lean}`f₀`, the evaluated Latour cell of {lean}`x` in the Morse Brown
model of {lean}`f₀` and the image of {lean}`x` under the continuation cocycle of the DG Morse direct
map, followed by the evaluated Latour cells of {lean}`f₁`, have the same augmentation. This is the
condition under which the direct cocycle lifts the based map {lean}`g` between the Morse Brown
models ({name}`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`). -/
theorem augmentation_morseBrownModel_comparison_eq [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) (hx : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R
        ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).comparison
          ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
            g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).ν x)) :=
  augmentation_morseBrownModel_comparison_eq_of_augment_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁
    (fun _ ↦ h.augment_chain_eq_sum_augment_mul_of_isRepresenting h₀ h₁ hf₀ hf₁ hc₀ hc₁ T Γ₀ Γ₁
      hT hμT hμ₀ hΓ₀ hμ₁ hΓ₁) x hx

/-- *The DG Morse direct map is the map of total spaces.* Over a coefficient ring whose only unit is
$`1`, such as {lean}`ZMod 2`, let the cell chain systems {lean}`Γ₀` and {lean}`Γ₁` represent classes
of the Latour cells of {lean}`f₀` and {lean}`f₁`, fundamental at the critical points of index $`0`,
and the continuation chain system {lean}`T` along the Morse–Smale map {lean}`φ` represent
fundamental classes of the continuation spaces. For a commutative square $`p' \circ k = g \circ p`
of maps $`p : Z \to Y_0` and $`p' : Z' \to Y` whose fibration comparisons into the chains on the
total spaces are quasi-isomorphisms, for instance over CW bases
({name}`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`), the direct map of the
square along the continuation cocycle of the DG Morse direct map, from the homology of {lean}`M`
with coefficients in $`C_*(F'_p)` to the homology of {lean}`M'` with coefficients in
$`C_*(F'_{p'})`, is the map $`k_* : H_n(Z) \to H_n(Z')` under the isomorphisms of Brown's theorem
for the Morse Brown models. -/
@[reassoc]
theorem homologyMap_fibrationDirectMap_morseBrownModelDirectCocycle_fibrationHomologyIso_hom
    [Subsingleton Rˣ]
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)} {p' : C(Z', Y)}
    (k : C(Z, Z')) (hsq : p'.comp k = g.comp p)
    [QuasiIso
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).projFibrationComparisonCochainMap p)]
    [QuasiIso
      ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).projFibrationComparisonCochainMap p')]
    (n : ℕ) :
    HomologicalComplex.homologyMap
        ((hX₀.morseBrownModelDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T K Γ₀ Γ₁ hε₀ hε₁).fibrationDirectMap k hsq) (-n) ≫
        ((hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁).fibrationHomologyIso p' n).hom =
      ((hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀).fibrationHomologyIso p n).hom ≫
        HomologicalComplex.homologyMap
          ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) n :=
  BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq _ _ _
    (h.augmentation_morseBrownModel_comparison_eq h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
      g hg H Tm T K Γ₀ Γ₁ hε₀ hε₁ hT hμT hμ₀ hΓ₀ hμ₁ hΓ₁) k hsq n

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
