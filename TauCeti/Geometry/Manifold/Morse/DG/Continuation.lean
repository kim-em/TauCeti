/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ContinuationChainSystem
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# The continuation cocycle along a map, and the continuation map of DG Morse complexes along it

Let $`f_0` and $`f_1` be Morse functions on compact boundaryless manifolds $`M` and $`M'`, with
Morse–Smale adapted pseudo-gradients $`X_0` and $`X_1`, let $`\varphi : M \to M'` be continuous, and
let $`\theta : M' \to Y` send every critical point of $`f_1`, and the image under $`\varphi` of
every critical point of $`f_0`, to one point $`y_0`. The Barraud–Cornea cocycles of twisting chain
systems $`S_0` and $`S_1` on the trajectory spaces of $`X_0` and of $`X_1` evaluate broken
trajectories into the Moore loops at $`y_0`
({name}`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`), through $`\theta \circ \varphi` for
$`X_0` and through $`\theta` for $`X_1`. This file evaluates the spaces of broken continuation
trajectories along $`\varphi` between them the same way, and so carries a continuation chain system
on these spaces to a continuation cocycle between the two Barraud–Cornea cocycles.

A point of the continuation space $`N(p, r)` along $`\varphi` from a critical point $`p` of $`f_0`
to a critical point $`r` of $`f_1` ({name}`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`)
runs along a Moore path in $`M'` from $`\varphi p` to $`r`
({name}`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath`): the image under $`\varphi` of the
Moore path of its broken half-trajectory of $`X_0`, followed by the reversed Moore path of its
broken half-trajectory of $`-X_1`. Mapped by $`\theta`, it is a Moore loop at $`y_0`
({forward}`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation`).

This evaluation is multiplicative along the composition maps of the continuation spaces, since the
Moore paths concatenate along them
({name}`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath_morseContinuationSpaceSourceComp`,
{name}`TauCeti.IsAdaptedPseudoGradient.morseContinuationPath_morseContinuationSpaceTargetComp`):

* breaking at the source, the loop of a broken trajectory of $`X_0` from $`x` to $`y`, evaluated
  through $`\theta \circ \varphi` (or any map $`\psi` equal to it), followed by a configuration from
  $`y` to $`r` is the product of their loops
  ({forward}`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation_morseContinuationSpaceSourceComp`);
* breaking at the target, the loop of a configuration from $`p` to $`y` followed by a broken
  trajectory of $`X_1` from $`y` to $`z` is the product of their loops
  ({forward}`TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation_morseContinuationSpaceTargetComp`).

Hence the push-forwards of the chains of a continuation chain system $`T` on the continuation spaces
form a continuation cocycle from the Barraud–Cornea cocycle of $`S_0` to that of $`S_1`
({forward}`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`). When the indices are the
Morse indices, its continuation map is a morphism of DG Morse complexes
$`\mathcal{F} \otimes \langle \operatorname{Crit} f_0 \rangle \longrightarrow \mathcal{F} \otimes \langle \operatorname{Crit} f_1 \rangle`
for every DG local system $`\mathcal{F}` on $`(Y, y_0)`
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`).

For any continuation chain system $`T`, this is the continuation map of the cocycle that $`T` gives
along $`\varphi`. When $`T` is given by fundamental chains of the continuation spaces (with
$`\varphi` smooth and transverse to the stable manifolds of $`X_1` for a general $`\varphi`), it
models the maps of Barraud, Damian, Humilière and Oancea:

* for $`M' = M` and $`\varphi` the identity, their continuation map comparing the DG Morse complexes
  of two choices of Morse data on $`M`;
* for a general $`\varphi`, their direct map $`\varphi_*` at the chain level, from the DG Morse
  complex of $`M` whose trajectories are evaluated into $`Y` through $`\theta \circ \varphi` to the
  DG Morse complex of $`M'` whose trajectories are evaluated through $`\theta`, with the same
  coefficients $`\mathcal{F}`.

The continuation chain system is an input here, as the twisting chain systems are for the
Barraud–Cornea cocycles: this file does not construct fundamental chains of the continuation
spaces. The morphism of DG Morse complexes compares two objects of one category of complexes, so
it is stated for $`M` and $`M'` in one universe; the cocycle is not.

## Main definitions

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation)}`morseContinuationEvaluation`:
  the evaluation of the continuation space along $`\varphi` from $`p` to $`r` into the Moore loops
  at $`y_0`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle)}`morseContinuationCocycle`:
  the continuation cocycle of push-forwards of a continuation chain system, between the
  Barraud–Cornea cocycles.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom)}`dgMorseComplexContinuationHom`:
  its continuation map of DG Morse complexes.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation_morseContinuationSpaceSourceComp)}`morseContinuationEvaluation_morseContinuationSpaceSourceComp`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.morseContinuationEvaluation_morseContinuationSpaceTargetComp)}`morseContinuationEvaluation_morseContinuationSpaceTargetComp`:
  the evaluation into Moore loops is multiplicative along the composition maps.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle_ν)}`morseContinuationCocycle_ν`:
  the entries of the continuation cocycle are the push-forwards of the chains of the continuation
  chain system.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom_naturality)}`dgMorseComplexContinuationHom_naturality`:
  the continuation map of DG Morse complexes along $`\varphi` is natural in the coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.10.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

/-! ### The evaluation into Moore loops -/

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

/-- *The evaluation of a continuation space into Moore loops.* The Moore path of a continuation
configuration along {lean}`φ` from {lean}`p` to {lean}`r`, a Moore path in {lean}`M'` from
{lean}`φ p` to {lean}`r`, mapped by {lean}`θ`, which sends every critical point of {lean}`f₁` and
the image under {lean}`φ` of every critical point of {lean}`f₀` to {lean}`y₀`, is a Moore loop at
{lean}`y₀`. -/
def morseContinuationEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    C(hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r, MooreLoopSpace Y y₀) where
  toFun u := ⟨(hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).map θ,
    by rw [MoorePath.source_map, source_morseContinuationPath, hθ₀],
    by rw [MoorePath.target_map, target_morseContinuationPath, hθ₁]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map θ).comp
      (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r).continuous

/-- The Moore loop of a continuation configuration is its Moore path mapped by {lean}`θ`. -/
@[simp]
theorem toMoorePath_morseContinuationEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ p r
        u).toMoorePath =
      (hX₀.morseContinuationPath φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ p r u).map θ :=
  (rfl)

/-- *The evaluation into Moore loops is multiplicative when breaking at the source*: the loop of a
broken trajectory of {lean}`X₀` from {lean}`x` to {lean}`y` followed by a configuration from
{lean}`y` to {lean}`r` is the product of their loops, the loop of the trajectory being evaluated
through a map {lean}`ψ` equal to $`\theta \circ \varphi`. This is the hypothesis hκ of
{name}`TauCeti.ContinuationChainSystem.continuationCocycle`. -/
theorem morseContinuationEvaluation_morseContinuationSpaceSourceComp (ψ : C(M, Y))
    (hφ : ∀ x, θ (φ x) = ψ x) (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x r
        (hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y r (a, u)) =
      (hX₀.morseLoopEvaluation (θ := ψ) hf₀ hdense₀ (fun x ↦ (hφ x).symm.trans (hθ₀ x)) x y).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) a *
        hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ y r
          u := by
  obtain rfl : θ.comp φ = ψ := ContinuousMap.ext hφ
  exact MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_morseContinuationEvaluation,
      ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation,
      morseContinuationPath_morseContinuationSpaceSourceComp, MoorePath.map_trans,
      MoorePath.map_map]

/-- *The evaluation into Moore loops is multiplicative when breaking at the target*: the loop of a
configuration from {lean}`p` to {lean}`y` followed by a broken trajectory of {lean}`X₁` from
{lean}`y` to {lean}`z` is the product of their loops. This is the hypothesis hκ' of
{name}`TauCeti.ContinuationChainSystem.continuationCocycle`. -/
theorem morseContinuationEvaluation_morseContinuationSpaceTargetComp
    (p : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁)
    (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ p z
        (hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ p y z (u, b)) =
      hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ p y u *
        (hX₁.morseLoopEvaluation hf₁ hdense₁ hθ₁ y z).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) b :=
  MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_morseContinuationEvaluation,
      ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation,
      morseContinuationPath_morseContinuationSpaceTargetComp, MoorePath.map_trans]

/-! ### The continuation cocycle -/

section Cocycle

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ}
  {ind₁ : criticalPoints 𝓘(ℝ, E') f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- *The continuation cocycle along {lean}`φ`.* For a continuation chain system {lean}`T` from
{lean}`S₀` to {lean}`S₁` on the continuation spaces along {lean}`φ`, with the composition maps
breaking at the source and at the target, the push-forwards of its chains along the evaluation into
the Moore loops at {lean}`y₀` form a continuation cocycle from the Barraud–Cornea cocycle of
{lean}`S₀`, evaluated through a map {lean}`ψ` equal to $`\theta \circ \varphi` (usually
$`\theta \circ \varphi` itself), to that of {lean}`S₁`, evaluated through {lean}`θ`. For {lean}`φ`
the identity of {lean}`M` this is the continuation cocycle of a change of Morse data. -/
def morseContinuationCocycle (ψ : C(M, Y)) (hφ : ∀ x, θ (φ x) = ψ x)
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁) :
    ContinuationCocycle
      (hX₀.barraudCorneaCocycle (θ := ψ) hf₀ hdense₀ (fun x ↦ (hφ x).symm.trans (hθ₀ x)) hc₀ S₀)
      (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁) :=
  let ν := T.continuationCocycle
    (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁)
    (hX₀.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp (θ := ψ) hf₀
      hdense₀ (fun x ↦ (hφ x).symm.trans (hθ₀ x)) hc₀)
    (hX₁.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hθ₁ hc₁)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceSourceComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ₁ ψ hφ)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ₁)
  { ν := ν.ν
    mem_graded := ν.mem_graded
    continuation := fun x y ↦ by
      simpa only [barraudCorneaCocycle_eq_twistingCocycle] using ν.continuation x y }

/-- The entries of the continuation cocycle along {lean}`φ` are the push-forwards of the chains of
the continuation chain system along the evaluation into Moore loops. -/
@[simp]
theorem morseContinuationCocycle_ν (ψ : C(M, Y)) (hφ : ∀ x, θ (φ x) = ψ x)
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ ψ hφ
        T).ν x y =
      cubicalChainSumMap R
        (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ x y)
        (T.chain x y) :=
  ContinuationChainSystem.continuationCocycle_ν ..

end Cocycle

end Evaluation

/-! ### The continuation map of DG Morse complexes -/

section Complex

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

/-- *The continuation map of DG Morse complexes along {lean}`φ`*, for a continuation chain system
{lean}`T` from {lean}`S₀` to {lean}`S₁` on the continuation spaces along {lean}`φ` and a DG local
system {lean}`𝓕` on $`(Y, y_0)`: the continuation map of {name}`morseContinuationCocycle` applied to
{lean}`T`, from the DG Morse complex $`\mathcal{F} \otimes \langle \operatorname{Crit} f_0 \rangle`
of {lean}`S₀`, whose trajectories are evaluated through $`\theta \circ \varphi`, to the DG Morse
complex $`\mathcal{F} \otimes \langle \operatorname{Crit} f_1 \rangle` of {lean}`S₁`, whose
trajectories are evaluated through {lean}`θ`. When {lean}`T` is given by fundamental chains of the
continuation spaces, it models for {lean}`φ` the identity of {lean}`M` the comparison of the DG
Morse complexes of two choices of Morse data on {lean}`M`, and for a general smooth {lean}`φ`
transverse to the stable manifolds of {lean}`X₁` the chain-level direct map $`\varphi_*` of Barraud,
Damian, Humilière and Oancea. For {lean}`φ` the identity, with coefficients in a ring whose only
unit is $`1`, representing {lean}`S₀` and {lean}`S₁`, and levels {lean}`c₀` dense below the critical
values of {lean}`f₀` and {lean}`c₁` dense above those of {lean}`f₁`, such systems exist by
{name (scope := "TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing")}`TauCeti.IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_isCollared`
when every continuation space has dimension at most two and those of dimension two have collared
boundaries, and with no collar hypothesis in dimension at most one by
{name (scope := "TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing")}`TauCeti.IsMorseSmalePair.exists_continuationChainSystem_isRepresenting_of_le_add_one`;
for a general {lean}`φ` they are not constructed. -/
def dgMorseComplexContinuationHom
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 ⟶
      hX₁.dgMorseComplex hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 :=
  (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ)
    (fun _ ↦ rfl) T).continuationHom 𝓕.isDGRightModule

/-- The continuation map of DG Morse complexes along {lean}`φ` is the continuation map of the
continuation cocycle along {lean}`φ`. -/
@[simp]
theorem dgMorseComplexContinuationHom_def
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 =
      (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ)
        (fun _ ↦ rfl) T).continuationHom 𝓕.isDGRightModule :=
  (rfl)

/-- *The continuation map of DG Morse complexes along {lean}`φ` is natural in the coefficients*: for
a morphism $`\psi : \mathcal{F} \longrightarrow \mathcal{G}` of DG local systems on $`(Y, y_0)`, it
commutes with the morphisms of DG Morse complexes induced by {lean}`ψ` for $`\theta \circ \varphi`
and for {lean}`θ`. -/
@[reassoc]
theorem dgMorseComplexContinuationHom_naturality
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
    {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₀.dgMorseComplexFunctor (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀).map ψ ≫
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓖 =
    hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 ≫
      (hX₁.dgMorseComplexFunctor hf₁ hdense₁ hθ₁ hc₁ S₁).map ψ := by
  rw [dgMorseComplexFunctor_map, dgMorseComplexFunctor_map, dgMorseComplexContinuationHom_def,
    dgMorseComplexContinuationHom_def]
  exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm

/-- *The continuation map along {lean}`φ`, read from a map {lean}`ψ` equal to
$`\theta \circ \varphi`*: the continuation map of DG Morse complexes along {lean}`φ`, preceded by
the equality of the DG Morse complexes of {lean}`S₀` for {lean}`ψ` and for $`\theta \circ \varphi`,
is the continuation map of the continuation cocycle along {lean}`φ` whose source Barraud–Cornea
cocycle is evaluated through {lean}`ψ`. -/
theorem eqToHom_comp_dgMorseComplexContinuationHom {ψ : C(M, Y)} (hφ : ∀ x, θ (φ x) = ψ x)
    (T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
    (𝓕 : DGLocalSystem Y y₀ R) :
    eqToHom (hX₀.dgMorseComplex_congr hf₀ hdense₀ (fun x ↦ (hφ x).symm.trans (hθ₀ x)) hc₀
        (θ' := θ.comp φ) (ContinuousMap.ext fun x ↦ by rw [ContinuousMap.comp_apply, hφ]) hθ₀ 𝓕) ≫
      hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 =
    (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ ψ hφ
      T).continuationHom 𝓕.isDGRightModule := by
  obtain rfl : θ.comp φ = ψ := ContinuousMap.ext hφ
  rw [eqToHom_refl, Category.id_comp, dgMorseComplexContinuationHom_def]

end Complex

end IsAdaptedPseudoGradient

end TauCeti
