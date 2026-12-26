/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.EndLie.Conj
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.RepresentationTheory.GKModule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatible $`(\mathfrak{g}, K)`-modules

Let $`K` be a Lie group modelled on $`I` over $`\mathbb{R}`, let $`\mathfrak{g}` be a Lie algebra
over a normed field extension $`k` of $`\mathbb{R}` (in the analytic theory $`k = \mathbb{C}` and
$`\mathfrak{g}` is a complexified Lie algebra) and let
$`\iota : \operatorname{Lie} K \to \mathfrak{g}` be the differentiated inclusion: for a Lie group
$`G` containing $`K` through a monoid homomorphism $`j` from $`K` to $`G`, this is
$`c \circ \operatorname{groupLieAlgebraMap}(j, I, I')`, the differential
{name}`MonoidHom.groupLieAlgebraMap` of $`j` at $`1` followed by a linear map
$`c : \operatorname{Lie} G \to \mathfrak{g}` (in the analytic theory, the inclusion of
$`\operatorname{Lie} G` into its complexification). A $`(\mathfrak{g}, K)`-module $`M` in the sense
of harmonic analysis is a {name}`TauCeti.GKModule` whose $`K`-action is smooth on each
finite-dimensional $`K`-stable subspace, with differential the action of $`\operatorname{Lie} K`
through $`\iota`.

Every vector lies in the finite-dimensional $`K`-stable span of its orbit, and a map into a
finite-dimensional space is smooth exactly when its coordinates are, with derivative computed
coordinatewise. So the condition is stated on matrix coefficients: for every linear functional $`f`
and vector $`v`, the function $`g \mapsto f(\rho(g, v))` is smooth, and its differential at $`1`
sends $`X \in \operatorname{Lie} K` to $`f([\iota(X), v])`. No topology on $`V` is needed.

Admissibility and the Harish-Chandra condition of {name}`TauCeti.GKModule` are properties of the
underlying algebraic module and use no compatibility: a Harish-Chandra module in the sense of
harmonic analysis is a {name}`TauCeti.GKModule` $`M` with $`M` satisfying
{forward}`TauCeti.GKModule.IsCompatible` for $`\iota` and
{name}`TauCeti.GKModule.IsHarishChandraModule` for $`M`.

## Main definitions

* {forward}`TauCeti.GKModule.IsCompatible` for $`M` and $`\iota`: the $`K`-action of $`M` is smooth
  on finite-dimensional $`K`-stable subspaces, with differential the action of
  $`\operatorname{Lie} K` through $`\iota`.
* {forward}`TauCeti.GKModule.glStd` for $`V`: for a finite-dimensional real normed space $`V`, the
  defining representation of $`\operatorname{GL}(V)` on $`V` as a
  $`(\mathfrak{gl}(V), \operatorname{GL}(V))`-module, with $`\operatorname{GL}(V)` acting on
  $`\mathfrak{gl}(V)` by conjugation ({name}`TauCeti.EndLie.conj`).

## Main statements

* {forward}`TauCeti.GKModule.isCompatible_glStd`: {forward}`TauCeti.GKModule.glStd` (for $`V`) is
  compatible with the differentiated inclusion of $`\operatorname{GL}(V)` in itself.

## References

* J. Bernstein and B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, Israel J.
  Math. 199 (2014), 45–111, §4.1.
* N. R. Wallach, _Real Reductive Groups I_, Academic Press (1988), §3.3.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.GKModule

variable {k 𝔤 : Type*} [NontriviallyNormedField k] [NormedAlgebra ℝ k] [LieRing 𝔤]
  [LieAlgebra k 𝔤] [Module ℝ 𝔤] [IsScalarTower ℝ k 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  {Ad : Representation k K 𝔤} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- A $`(\mathfrak{g}, K)`-module {lean}`M` is *compatible* with a map
$`\iota : \operatorname{Lie} K \to \mathfrak{g}` when its {lean}`K`-action is smooth on every
finite-dimensional {lean}`K`-stable subspace with differential the action of $`\operatorname{Lie} K`
through {lean}`ι`. This is stated on matrix coefficients: each $`g \mapsto f(\rho(g, v))`, with
$`\rho` the action {lean}`M.ρ` is smooth, with differential at $`1` sending $`X` to
$`f([\iota(X), v])`. -/
structure IsCompatible (M : GKModule Ad V) (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤) : Prop where
  /-- Every matrix coefficient of the {lean}`K`-action is smooth. -/
  contMDiff (f : Module.Dual k V) (v : V) : ContMDiff I 𝓘(ℝ, k) ∞ fun g ↦ f (M.ρ g v)
  /-- The differential of the {lean}`K`-action at $`1` is the action of $`\operatorname{Lie} K`
  through {lean}`ι`. -/
  mfderiv_apply (f : Module.Dual k V) (v : V) (X : GroupLieAlgebra I K) :
    mfderiv I 𝓘(ℝ, k) (fun g ↦ f (M.ρ g v)) 1 X = f ⁅ι X, v⁆

section GeneralLinear

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V]

/-- The defining representation of $`\operatorname{GL}(V)` on {lean}`V`, as a
$`(\mathfrak{gl}(V), \operatorname{GL}(V))`-module, with $`\operatorname{GL}(V)` acting on
$`\mathfrak{gl}(V)` by conjugation through its image in the units of {lean}`Module.End ℝ V`. -/
noncomputable def glStd : GKModule ((EndLie.conj ℝ V).comp
    (Units.map (ContinuousLinearMap.toLinearMapRingHom :
      (V →L[ℝ] V) →+* Module.End ℝ V).toMonoidHom)) V where
  ρ := (ContinuousLinearMap.toLinearMapRingHom : (V →L[ℝ] V) →+* Module.End ℝ V).toMonoidHom.comp
    (Units.coeHom _)
  map_lie g X v := by
    have hv : (↑g⁻¹ : V →L[ℝ] V) ((g : V →L[ℝ] V) v) = v := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    simp [hv]
  isGFinite v := .of_finiteDimensional v

variable {V} in
/-- $`\operatorname{GL}(V)` acts on {lean}`V` by evaluation. -/
@[simp]
theorem glStd_ρ_apply (g : (V →L[ℝ] V)ˣ) (v : V) : (glStd V).ρ g v = (g : V →L[ℝ] V) v :=
  (rfl)

/-- The defining representation of $`\operatorname{GL}(V)` is compatible with the differentiated
inclusion of $`\operatorname{GL}(V)` in itself: its matrix coefficients $`g \mapsto f(g(v))` are
smooth, with differential $`X \mapsto f(X(v))` at $`1`. -/
theorem isCompatible_glStd : (glStd V).IsCompatible
    ((EndLie.ofContinuousLinearMap ℝ V).toLinearMap ∘ₗ
      ((MonoidHom.id (V →L[ℝ] V)ˣ).groupLieAlgebraMap
        𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, V →L[ℝ] V)).toLinearMap) := by
  have key (f : Module.Dual ℝ V) (v : V) : (fun g : (V →L[ℝ] V)ˣ ↦ f ((glStd V).ρ g v)) =
      (LinearMap.toContinuousLinearMap f ∘L ContinuousLinearMap.apply ℝ V v) ∘ Units.val := by
    funext g
    simp
  refine ⟨fun f v ↦ ?_, fun f v X ↦ ?_⟩
  · rw [key]
    exact (ContinuousLinearMap.contMDiff _).comp Units.contMDiff_val
  · rw [key, ((ContinuousLinearMap.hasMFDerivAt _).comp 1 (Units.hasMFDerivAt_val 1)).mfderiv,
      MonoidHom.groupLieAlgebraMap_id]
    have h (Y : V →L[ℝ] V) : ⁅EndLie.ofContinuousLinearMap ℝ V Y, v⁆ = Y v := by simp
    -- `GroupLieAlgebra 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ` is `V →L[ℝ] V` only by definition, so
    -- `simp` cannot apply `LinearMap.comp_id` across it; up to that unfolding, the goal is `h`.
    exact congrArg f (h X).symm

end GeneralLinear

end TauCeti.GKModule
