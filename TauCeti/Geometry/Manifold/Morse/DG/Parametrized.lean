/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized
import scripts.DocRoles

set_option doc.verso true

/-!
# The parametrized cocycle along a homotopy over the coefficient space, and its chain homotopy

Let $`f_0` and $`f_1` be Morse functions on compact boundaryless manifolds $`M` and $`M'`, with
Morse–Smale adapted pseudo-gradients $`X_0` and $`X_1`, let $`\Phi : [0, 1] \times M \to M'` be a
homotopy, and let $`\theta : M' \to Y` send every critical point of $`f_1` to $`y_0`. The
continuation maps of DG Morse complexes along each map $`\Phi(\lambda)`
({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`) come from continuation chain
systems on the spaces of broken continuation trajectories along $`\Phi(\lambda)`. The spaces of
broken continuation trajectories along all the maps $`\Phi(\lambda)` at once
({name}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedSpace`) carry the parametrized chain
systems ({name}`TauCeti.ParametrizedChainSystem`) joining two such continuation chain systems at the
ends $`\lambda = 0` and $`\lambda = 1`. This file evaluates these spaces into the Moore loops at
$`y_0`, and so carries a parametrized chain system to a parametrized cocycle, a chain homotopy
between the two continuation maps.

The two continuation cocycles must start from the same Barraud–Cornea cocycle on $`M`, so the broken
trajectories of $`X_0` must be evaluated the same way along $`\Phi 0` and along $`\Phi 1`. This
holds when the homotopy lies over $`Y`: $`\theta(\Phi(\lambda, x)) = \psi(x)` for a map
$`\psi : M \to Y`, independent of $`\lambda`, which sends every critical point of $`f_0` to $`y_0`.
A constant homotopy is one, and so is every homotopy when $`Y` is a point.

A configuration $`(\lambda, a, b)` of the parametrized space from $`p` to $`r` is a broken
half-trajectory $`a` of $`X_0` leaving $`p` and a broken half-trajectory $`b` of $`-X_1` leaving
$`r` such that $`\Phi(\lambda)` sends the end of $`a` to the end of $`b`. Its Moore loop
({forward}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation`) is the Moore path of $`a`
mapped by $`\psi`, followed by the reversed Moore path of $`b` mapped by $`\theta`. At the parameter
$`\lambda` this is the Moore loop of the configuration $`(a, b)` of the continuation space along
$`\Phi(\lambda)`
({forward}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceIncl`),
and the evaluation is multiplicative along the composition maps
({forward}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceSourceComp`,
{forward}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceTargetComp`).

Hence the push-forwards of the chains of a parametrized chain system $`\eta` between continuation
chain systems $`T_0` along $`\Phi 0` and $`T_1` along $`\Phi 1` form a parametrized cocycle
({forward}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedCocycle`) between the continuation
cocycles of $`T_0` along $`\Phi 0` and of $`T_1` along $`\Phi 1`
({name}`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`), both with the trajectories of
$`X_0` evaluated through $`\psi`. Its homotopy ({name}`TauCeti.ParametrizedCocycle.homotopy`) is a
chain homotopy between the continuation maps of these two cocycles, for every DG local system on
$`(Y, y_0)`. These maps start from the DG Morse complex of $`M` evaluated through $`\psi`, while the
maps {name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom` along $`\Phi 0` and
$`\Phi 1` start from the complexes evaluated through $`\theta \circ \Phi 0` and
$`\theta \circ \Phi 1`, which are equal to $`\psi` but not definitionally. Read on the complex for
$`\psi` through these equalities, the continuation maps of DG Morse complexes along $`\Phi 0` and
along $`\Phi 1` are chain homotopic
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexParametrizedHomotopy`), and so agree on DG
Morse homology.

For the constant homotopy $`(\lambda, x) \mapsto \varphi(x)`, which lies over $`Y` with
$`\psi = \theta \circ \varphi`, this says that the continuation map along $`\varphi` does not depend
on the continuation chain system: two continuation chain systems $`T` and $`T'` along $`\varphi`,
joined by a parametrized chain system, have chain homotopic continuation maps
({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHomHomotopy`). The direct map
$`\varphi_*` ({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`), the comparison of
collapse maps followed by the continuation map along $`\varphi`, therefore does not depend on it
either ({forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHomHomotopy`): on DG Morse
homology, $`T` and $`T'` give the same map
({forward}`TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexDirectHom_eq`).

The parametrized chain system is an input here, as the continuation chain systems are for the
continuation maps: this file does not construct fundamental chains of the parametrized spaces.

## Main definitions

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation)}`morseParametrizedEvaluation`:
  the evaluation of the parametrized space along $`\Phi` from $`p` to $`r` into the Moore loops at
  $`y_0`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseParametrizedCocycle)}`morseParametrizedCocycle`:
  the parametrized cocycle of push-forwards of a parametrized chain system, between the continuation
  cocycles at the two ends.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexParametrizedHomotopy)}`dgMorseComplexParametrizedHomotopy`:
  the chain homotopy between the continuation maps of DG Morse complexes along $`\Phi 1` and along
  $`\Phi 0`, read on the complex for $`\psi`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHomHomotopy)}`dgMorseComplexContinuationHomHomotopy`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHomHomotopy)}`dgMorseComplexDirectHomHomotopy`:
  the chain homotopies between the continuation maps, and between the direct maps, along $`\varphi`
  of two continuation chain systems joined by a parametrized chain system on the constant homotopy
  at $`\varphi`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceIncl)}`morseParametrizedEvaluation_morseParametrizedSpaceIncl`:
  at the parameter $`\lambda`, the evaluation is that of the continuation space along
  $`\Phi(\lambda)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceSourceComp)}`morseParametrizedEvaluation_morseParametrizedSpaceSourceComp`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.morseParametrizedEvaluation_morseParametrizedSpaceTargetComp)}`morseParametrizedEvaluation_morseParametrizedSpaceTargetComp`:
  the evaluation into Moore loops is multiplicative along the composition maps.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_eqToHom_comp_dgMorseComplexContinuationHom_curry_eq)}`homologyMap_eqToHom_comp_dgMorseComplexContinuationHom_curry_eq`:
  the continuation maps along $`\Phi 1` and along $`\Phi 0` agree on DG Morse homology.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexContinuationHom_eq)}`homologyMap_dgMorseComplexContinuationHom_eq`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseComplexDirectHom_eq)}`homologyMap_dgMorseComplexDirectHom_eq`:
  on DG Morse homology, the continuation map and the direct map along $`\varphi` agree for any two
  continuation chain systems joined by a parametrized chain system on the constant homotopy at
  $`\varphi`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.11.
-/

public section

noncomputable section

open CategoryTheory Set unitInterval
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

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (Φ : C(I × M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {ψ : C(M, Y)} {y₀ : Y}
  (hΦ : ∀ t x, θ (Φ (t, x)) = ψ x) (hψ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

/-! ### The evaluation into Moore loops -/

/-- *The evaluation of a parametrized space into Moore loops.* A configuration $`(\lambda, a, b)` of
the parametrized space along {lean}`Φ` from {lean}`p` to {lean}`r` is a broken half-trajectory $`a`
of {lean}`X₀` leaving {lean}`p` and a broken half-trajectory $`b` of $`-X_1` leaving {lean}`r`, such
that $`\Phi(\lambda)` sends the end of $`a` to the end of $`b`. Its Moore loop is the Moore path of
$`a`, parametrized by the values of {lean}`f₀` and mapped by {lean}`ψ`, followed by the reversed
Moore path of $`b`, parametrized by the values of $`-f_1` and mapped by {lean}`θ`; these meet since
$`\theta \circ \Phi(\lambda) = \psi`. -/
def morseParametrizedEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) :
    C(hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r, MooreLoopSpace Y y₀) where
  toFun w :=
    ⟨((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) w.val.2.1).map ψ).trans
      (((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) w.val.2.2).symm.map θ)
      (by
        rw [MoorePath.target_map, target_morseLatourPath, MoorePath.source_map,
          MoorePath.source_symm, target_morseLatourPath, ← hΦ w.val.1]
        exact congrArg θ (mem_morseParametrizedSpace.1 w.property)),
      by rw [MoorePath.source_trans, MoorePath.source_map, source_morseLatourPath, hψ],
      by rw [MoorePath.target_trans, MoorePath.target_map, MoorePath.target_symm,
        source_morseLatourPath, hθ₁]⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <| by
    refine Continuous.moorePath_trans ?_ ?_ _
    · exact (MoorePath.continuous_map ψ).comp
        ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p)).continuous.comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)))
    · exact (MoorePath.continuous_map θ).comp
        (((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (Ioo_neg_apply_subset_closure_range_neg hdense₁ r)).continuous.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))).moorePath_symm

/-- The Moore loop of a configuration of a parametrized space is the Moore path of its
half-trajectory of {lean}`X₀` mapped by {lean}`ψ`, followed by the reversed Moore path of its
half-trajectory of $`-X_1` mapped by {lean}`θ`. -/
@[simp]
theorem toMoorePath_morseParametrizedEvaluation (p : criticalPoints 𝓘(ℝ, E) f₀)
    (r : criticalPoints 𝓘(ℝ, E') f₁) (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p r) :
    (hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p r
        w).toMoorePath =
      ((hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) w.val.2.1).map ψ).trans
        (((hX₁.neg hf₁).morseLatourPath (h₁.neg hf₁) hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (Ioo_neg_apply_subset_closure_range_neg hdense₁ r) w.val.2.2).symm.map θ)
        (by
          rw [MoorePath.target_map, target_morseLatourPath, MoorePath.source_map,
            MoorePath.source_symm, target_morseLatourPath, ← hΦ w.val.1]
          exact congrArg θ (mem_morseParametrizedSpace.1 w.property)) :=
  (rfl)

/-- *At the parameter $`\lambda`, the evaluation of the parametrized space is that of the
continuation space along $`\Phi(\lambda)`*: the Moore loop of a continuation configuration along
$`\Phi(\lambda)`, placed at $`\lambda`, is its Moore loop as a continuation configuration. -/
theorem morseParametrizedEvaluation_morseParametrizedSpaceIncl (t : I)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁)
    (u : hX₀.morseContinuationSpace (Φ.curry t) hX₁ hf₁ c₀ c₁ p r) :
    hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p r
        (hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ t p r u) =
      hX₀.morseContinuationEvaluation (Φ.curry t) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ p r u := by
  have hθΦ : θ.comp (Φ.curry t) = ψ := ContinuousMap.ext (hΦ t)
  refine MooreLoopSpace.ext ?_
  rw [toMoorePath_morseContinuationEvaluation]
  simp only [toMoorePath_morseParametrizedEvaluation, morseContinuationPath_apply,
    coe_morseParametrizedSpaceIncl_apply, MoorePath.map_trans, MoorePath.map_map, hθΦ]

/-- *The evaluation into Moore loops is multiplicative when breaking at the source*: the loop of a
broken trajectory of {lean}`X₀` from {lean}`x` to {lean}`y`, evaluated through {lean}`ψ`, followed
by a configuration from {lean}`y` to {lean}`r` is the product of their loops. This is the hypothesis
hκH of {name}`TauCeti.ParametrizedChainSystem.parametrizedCocycle`. -/
theorem morseParametrizedEvaluation_morseParametrizedSpaceSourceComp
    (x y : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E') f₁)
    (a : hX₀.morseBrokenTrajectorySpace c₀ x y)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ y r) :
    hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ x r
        (hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y r (a, w)) =
      (hX₀.morseLoopEvaluation hf₀ hdense₀ hψ x y).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) a *
        hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ y r
          w :=
  MooreLoopSpace.ext <| by
    simp only [MooreLoopSpace.toMoorePath_mul, toMoorePath_morseParametrizedEvaluation,
      ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation,
      coe_morseParametrizedSpaceSourceComp_apply,
      hX₀.morseLatourPath_morseLatourCellComp hf₀ hc₀ hdense₀ a w.val.2.1 h₀, MoorePath.map_trans]
    exact MoorePath.trans_assoc _ _ _ _ _

/-- *The evaluation into Moore loops is multiplicative when breaking at the target*: the loop of a
configuration from {lean}`p` to {lean}`y` followed by a broken trajectory of {lean}`X₁` from
{lean}`y` to {lean}`z` is the product of their loops. This is the hypothesis hκH' of
{name}`TauCeti.ParametrizedChainSystem.parametrizedCocycle`. -/
theorem morseParametrizedEvaluation_morseParametrizedSpaceTargetComp
    (p : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁)
    (w : hX₀.morseParametrizedSpace Φ hX₁ hf₁ c₀ c₁ p y)
    (b : hX₁.morseBrokenTrajectorySpace c₁ y z) :
    hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p z
        (hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ p y z (w, b)) =
      hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ p y
          w *
        (hX₁.morseLoopEvaluation hf₁ hdense₁ hθ₁ y z).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)) b := by
  -- Read both sides on the slice at the parameter of `w`, where the evaluation is that of the
  -- continuation space along `Φ λ`.
  let u : hX₀.morseContinuationSpace (Φ.curry w.val.1) hX₁ hf₁ c₀ c₁ p y :=
    ⟨w.val.2, mem_morseContinuationSpace.2
      ((Φ.curry_apply _ _).trans (mem_morseParametrizedSpace.1 w.property))⟩
  -- Placing `u` at the parameter of `w` gives back `w`: both are `(w.val.1, w.val.2)`.
  have hw : hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ w.val.1 p y u = w :=
    Subtype.ext (coe_morseParametrizedSpaceIncl_apply ..)
  have hcomp := hX₀.morseParametrizedSpaceIncl_morseContinuationSpaceTargetComp Φ hX₁ hf₁ hc₁
    w.val.1 p y z u b
  rw [hw] at hcomp
  rw [← hcomp, morseParametrizedEvaluation_morseParametrizedSpaceIncl,
    morseContinuationEvaluation_morseContinuationSpaceTargetComp,
    ← morseParametrizedEvaluation_morseParametrizedSpaceIncl, hw]

/-! ### The parametrized cocycle -/

section Cocycle

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] {ind₀ : criticalPoints 𝓘(ℝ, E) f₀ → ℤ}
  {ind₁ : criticalPoints 𝓘(ℝ, E') f₁ → ℤ}
  {S₀ : TwistingChainSystem ind₀ (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem ind₁ (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}

variable
  {T₀ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  {T₁ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x y) T₀ T₁)

/-- *The parametrized cocycle along the homotopy {lean}`Φ`.* For a parametrized chain system
{lean}`η` on the parametrized spaces along {lean}`Φ`, between continuation chain systems {lean}`T₀`
along $`\Phi 0` and {lean}`T₁` along $`\Phi 1`, the push-forwards of its chains along the evaluation
into Moore loops form a parametrized cocycle between the continuation cocycles of {lean}`T₀` along
$`\Phi 0` and of {lean}`T₁` along $`\Phi 1`
({name}`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`), both with the trajectories of
{lean}`X₀` evaluated through {lean}`ψ`. Its homotopy ({name}`TauCeti.ParametrizedCocycle.homotopy`)
is a chain homotopy between the continuation maps of these two cocycles, for every DG local system
on $`(Y, y_0)`. These continuation maps start from the DG Morse complex of {lean}`M` evaluated
through {lean}`ψ`; the maps {name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`
along $`\Phi 0` and $`\Phi 1` instead start from the complexes evaluated through
$`\theta \circ \Phi 0` and $`\theta \circ \Phi 1`, which are equal to {lean}`ψ` but not
definitionally. {forward}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexParametrizedHomotopy` reads
these maps on the complex for {lean}`ψ`. -/
def morseParametrizedCocycle :
    ParametrizedCocycle
      (hX₀.morseContinuationCocycle (Φ.curry 0) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ ψ (fun x ↦ by rw [Φ.curry_apply, hΦ])
        T₀)
      (hX₀.morseContinuationCocycle (Φ.curry 1) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
        (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ ψ (fun x ↦ by rw [Φ.curry_apply, hΦ])
        T₁) :=
  let η' := η.parametrizedCocycle
    (hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁)
    (hX₀.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hψ hc₀)
    (hX₁.morseLoopEvaluation_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hθ₁ hc₁)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ _ hθ₁ ψ (fun x ↦ by rw [Φ.curry_apply, hΦ]))
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ _ hθ₁)
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ _ hθ₁ ψ (fun x ↦ by rw [Φ.curry_apply, hΦ]))
    (hX₀.morseContinuationEvaluation_morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ _ hθ₁)
    (fun x y ↦ ContinuousMap.ext (morseParametrizedEvaluation_morseParametrizedSpaceIncl hX₀ Φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 0 x y))
    (fun x y ↦ ContinuousMap.ext (morseParametrizedEvaluation_morseParametrizedSpaceIncl hX₀ Φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ 1 x y))
    (hX₀.morseParametrizedEvaluation_morseParametrizedSpaceSourceComp Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hΦ hψ hθ₁)
    (hX₀.morseParametrizedEvaluation_morseParametrizedSpaceTargetComp Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hΦ hψ hθ₁)
  { h := η'.h
    mem_graded := η'.mem_graded
    parametrized := fun x y ↦ by
      simpa only [barraudCorneaCocycle_eq_twistingCocycle, morseContinuationCocycle_ν,
        ContinuationChainSystem.continuationCocycle_ν] using η'.parametrized x y }

/-- The entries of the parametrized cocycle along {lean}`Φ` are the push-forwards of the chains of
the parametrized chain system along the evaluation of the parametrized spaces into Moore loops. -/
@[simp]
theorem morseParametrizedCocycle_h
    (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) :
    (hX₀.morseParametrizedCocycle Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ η).h x y =
      cubicalChainSumMap R
        (hX₀.morseParametrizedEvaluation Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁ x y)
        (η.chain x y) :=
  ParametrizedChainSystem.parametrizedCocycle_h ..

end Cocycle

end Evaluation

/-! ### The homotopy between the continuation maps at the two ends -/

section Homotopy

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (Φ : C(I × M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {ψ : C(M, Y)} {y₀ : Y}
  (hΦ : ∀ t x, θ (Φ (t, x)) = ψ x) (hψ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, ψ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {T₀ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 0) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 0) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  {T₁ : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (Φ.curry 1) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (Φ.curry 1) hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp Φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp Φ hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl Φ hX₁ hf₁ c₀ c₁ 1 x y) T₀ T₁)
  (𝓕 : DGLocalSystem Y y₀ R)

/-- *The continuation maps of DG Morse complexes at the two ends of a homotopy over {lean}`Y` are
chain homotopic.* Let {lean}`Φ` be a homotopy with $`\theta \circ \Phi(\lambda) = \psi` for every
$`\lambda`, and {lean}`η` a parametrized chain system on the parametrized spaces along {lean}`Φ`,
between continuation chain systems {lean}`T₀` along $`\Phi 0` and {lean}`T₁` along $`\Phi 1`. Read
on the DG Morse complex of {lean}`S₀` for {lean}`ψ`, through the equalities of DG Morse complexes
$`\psi = \theta \circ \Phi(\lambda)`, the continuation maps of DG Morse complexes along $`\Phi 1`
and along $`\Phi 0` ({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`) are
chain homotopic, by the homotopy of the parametrized cocycle of {lean}`η`
({name}`TauCeti.IsAdaptedPseudoGradient.morseParametrizedCocycle`). -/
def dgMorseComplexParametrizedHomotopy :
    Homotopy
      (eqToHom (hX₀.dgMorseComplex_congr hf₀ hdense₀ hψ hc₀ (θ' := θ.comp (Φ.curry 1))
          (ContinuousMap.ext fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ])
          (fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ, hψ]) 𝓕) ≫
        hX₀.dgMorseComplexContinuationHom (Φ.curry 1) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ T₁ 𝓕)
      (eqToHom (hX₀.dgMorseComplex_congr hf₀ hdense₀ hψ hc₀ (θ' := θ.comp (Φ.curry 0))
          (ContinuousMap.ext fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ])
          (fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ, hψ]) 𝓕) ≫
        hX₀.dgMorseComplexContinuationHom (Φ.curry 0) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ T₀ 𝓕) :=
  (Homotopy.ofEq (hX₀.eqToHom_comp_dgMorseComplexContinuationHom (Φ.curry 1) hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ _ hθ₁ (fun x ↦ by rw [Φ.curry_apply, hΦ]) T₁ 𝓕)).trans <|
    ((hX₀.morseParametrizedCocycle Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁
      η).homotopy 𝓕.isDGRightModule).trans
    (Homotopy.ofEq (hX₀.eqToHom_comp_dgMorseComplexContinuationHom (Φ.curry 0) hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ _ hθ₁ (fun x ↦ by rw [Φ.curry_apply, hΦ]) T₀ 𝓕).symm)

/-- The components of the chain homotopy between the continuation maps along $`\Phi 1` and $`\Phi 0`
are those of the homotopy of the parametrized cocycle of {lean}`η`. -/
@[simp]
theorem dgMorseComplexParametrizedHomotopy_hom (i j : ℤ) :
    (hX₀.dgMorseComplexParametrizedHomotopy Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁
        η 𝓕).hom i j =
      ((hX₀.morseParametrizedCocycle Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁
        η).homotopy 𝓕.isDGRightModule).hom i j :=
  -- By `Homotopy.trans_hom` and `Homotopy.ofEq_hom` the components are `0 + (h + 0)`. These hold
  -- by definition, and `rw` cannot use them here: the DG Morse complexes in the types unfold to
  -- twisted complexes only at default transparency.
  (zero_add _).trans (add_zero _)

include η in
/-- *The continuation maps of DG Morse complexes at the two ends of a homotopy over {lean}`Y` agree
on DG Morse homology*, read on the DG Morse complex of {lean}`S₀` for {lean}`ψ` through the
equalities of DG Morse complexes $`\psi = \theta \circ \Phi(\lambda)`, as they are chain homotopic
({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexParametrizedHomotopy`). -/
theorem homologyMap_eqToHom_comp_dgMorseComplexContinuationHom_curry_eq (n : ℤ) :
    HomologicalComplex.homologyMap
      (eqToHom (hX₀.dgMorseComplex_congr hf₀ hdense₀ hψ hc₀ (θ' := θ.comp (Φ.curry 1))
          (ContinuousMap.ext fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ])
          (fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ, hψ]) 𝓕) ≫
        hX₀.dgMorseComplexContinuationHom (Φ.curry 1) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ T₁ 𝓕) n =
    HomologicalComplex.homologyMap
      (eqToHom (hX₀.dgMorseComplex_congr hf₀ hdense₀ hψ hc₀ (θ' := θ.comp (Φ.curry 0))
          (ContinuousMap.ext fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ])
          (fun x ↦ by rw [ContinuousMap.comp_apply, Φ.curry_apply, hΦ, hψ]) 𝓕) ≫
        hX₀.dgMorseComplexContinuationHom (Φ.curry 0) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          (fun x ↦ by rw [Φ.curry_apply, hΦ, hψ]) hθ₁ T₀ 𝓕) n :=
  (hX₀.dgMorseComplexParametrizedHomotopy Φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hΦ hψ hθ₁
    η 𝓕).homologyMap_eq n

end Homotopy

/-! ### Independence of the continuation chain system -/

section Independence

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
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {T T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 1 x y) T T')
  (𝓕 : DGLocalSystem Y y₀ R)

/-- *The continuation map of DG Morse complexes along {lean}`φ` does not depend on the continuation
chain system, up to chain homotopy.* Two continuation chain systems {lean}`T` and {lean}`T'` along
{lean}`φ`, joined by a parametrized chain system {lean}`η` on the parametrized spaces of the
constant homotopy $`(\lambda, x) \mapsto \varphi(x)`, have chain homotopic continuation maps of DG
Morse complexes ({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`). -/
def dgMorseComplexContinuationHomHomotopy :
    Homotopy
      (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T' 𝓕)
      (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T 𝓕) :=
  -- The ends `(φ.comp ContinuousMap.snd).curry λ` of the constant homotopy are `φ` by definition,
  -- the homotopy lying over `Y` with `ψ = θ ∘ φ`, so the `eqToHom` factors of
  -- `dgMorseComplexParametrizedHomotopy` compare a DG Morse complex with itself.
  (Homotopy.ofEq (Category.id_comp _).symm).trans <|
    (hX₀.dgMorseComplexParametrizedHomotopy (φ.comp ContinuousMap.snd) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ (ψ := θ.comp φ) (fun _ _ ↦ rfl) hθφ hθ η 𝓕).trans
    (Homotopy.ofEq (Category.id_comp _))

/-- The components of the chain homotopy between the continuation maps of {lean}`T'` and of
{lean}`T` along {lean}`φ` are those of the homotopy of the parametrized cocycle of {lean}`η` on the
constant homotopy at {lean}`φ`. -/
@[simp]
theorem dgMorseComplexContinuationHomHomotopy_hom (i j : ℤ) :
    (hX₀.dgMorseComplexContinuationHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ η
        𝓕).hom i j =
      ((hX₀.morseParametrizedCocycle (φ.comp ContinuousMap.snd) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ (ψ := θ.comp φ) (fun _ _ ↦ rfl) hθφ hθ η).homotopy 𝓕.isDGRightModule).hom i j :=
  -- By `Homotopy.trans_hom` and `Homotopy.ofEq_hom` the components are `0 + (h + 0)`, with `h`
  -- those of `dgMorseComplexParametrizedHomotopy`. These hold by definition, and `rw` cannot use
  -- them here: the DG Morse complexes in the types unfold to twisted complexes only at default
  -- transparency.
  ((zero_add _).trans (add_zero _)).trans
    (hX₀.dgMorseComplexParametrizedHomotopy_hom (φ.comp ContinuousMap.snd) hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ (ψ := θ.comp φ) (fun _ _ ↦ rfl) hθφ hθ η 𝓕 i j)

include η in
/-- *The continuation map of DG Morse complexes along {lean}`φ` on DG Morse homology does not depend
on the continuation chain system*: two continuation chain systems along {lean}`φ`, joined by a
parametrized chain system on the constant homotopy at {lean}`φ`, induce the same map in every
degree. -/
theorem homologyMap_dgMorseComplexContinuationHom_eq (n : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T'
          𝓕) n =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ T
          𝓕) n :=
  (hX₀.dgMorseComplexContinuationHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ η
    𝓕).homologyMap_eq n

end Independence

/-! ### Independence of the direct map of the continuation chain system -/

section DirectMap

universe u v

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

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {T T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 1 x y) T T')
  (𝓕 : DGLocalSystem Y y₀ R)

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]

/-- *The direct map of DG Morse complexes along {lean}`φ` does not depend on the continuation chain
system, up to chain homotopy.* Two continuation chain systems {lean}`T` and {lean}`T'` along
{lean}`φ`, joined by a parametrized chain system {lean}`η` on the constant homotopy at {lean}`φ`,
give chain homotopic direct maps ({name}`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`),
with the same comparison of collapse maps. -/
def dgMorseComplexDirectHomHomotopy :
    Homotopy
      (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T' 𝓕)
      (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓕) :=
  (Homotopy.ofEq (hX₀.dgMorseComplexDirectHom_eq_comp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm T' 𝓕)).trans <|
    ((hX₀.dgMorseComplexContinuationHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
      η 𝓕).compLeft (hX₀.dgMorseComplexPullbackCollapseHom hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm
        𝓕)).trans
    (Homotopy.ofEq (hX₀.dgMorseComplexDirectHom_eq_comp φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕).symm)

/-- The components of the chain homotopy between the direct maps of {lean}`T'` and of {lean}`T`
along {lean}`φ` are those of the chain homotopy between their continuation maps, preceded by the
comparison of collapse maps. -/
@[simp]
theorem dgMorseComplexDirectHomHomotopy_hom (i j : ℤ) :
    (hX₀.dgMorseComplexDirectHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
        H Tm η 𝓕).hom i j =
      (hX₀.dgMorseComplexPullbackCollapseHom hf₀ hdense₀ hc₀ hθ₀ g hg hθφ H Tm 𝓕).f i ≫
        (hX₀.dgMorseComplexContinuationHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
          hθ η 𝓕).hom i j :=
  -- By `Homotopy.trans_hom` and `Homotopy.ofEq_hom` the components are `0 + (h + 0)`. These hold
  -- by definition, and `rw` cannot use them here: the DG Morse complexes in the types unfold to
  -- twisted complexes only at default transparency.
  (zero_add _).trans (add_zero _)

include η in
/-- *The direct map of DG Morse complexes along {lean}`φ` on DG Morse homology does not depend on
the continuation chain system*: two continuation chain systems along {lean}`φ`, joined by a
parametrized chain system on the constant homotopy at {lean}`φ`, induce the same map in every
degree. -/
theorem homologyMap_dgMorseComplexDirectHom_eq (n : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T' 𝓕) n =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕) n :=
  (hX₀.dgMorseComplexDirectHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
    H Tm η 𝓕).homologyMap_eq n

end DirectMap

end IsAdaptedPseudoGradient

end TauCeti
