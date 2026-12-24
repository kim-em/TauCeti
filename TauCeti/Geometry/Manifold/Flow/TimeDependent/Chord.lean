/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Coincidence
import scripts.DocRoles

set_option doc.verso true

/-!
# Chords of a time-dependent vector field between two maps

Let $`X` be a jointly $`C^1` time-dependent vector field on a boundaryless manifold $`M`, with
time-dependent flow $`\varphi_{s,t}`, given by {name}`TauCeti.timeDependentFlowOf` applied to $`X`,
$`s` and $`t`. A *chord* of $`X` from a set $`A_0` to a set $`A_1` is a solution $`\gamma` of
$`\gamma'(t) = X(t, \gamma(t))`, defined for all time, which starts in $`A_0` at time $`0` and lies
in $`A_1` at time $`1` ({forward}`TauCeti.chords`). For a time-dependent Hamiltonian vector field
and two Lagrangian submanifolds $`L_0`, $`L_1`, their restrictions to $`[0, 1]` are the Hamiltonian
chords from $`L_0` to $`L_1`, the critical points of the action of paths from $`L_0` to $`L_1`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.StripAction.FirstVariation")}`TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianPathActionCritical_iff`)
and the generators of the Floer complex of the pair. For the zero field they are the constant paths
at the points of $`A_0 \cap A_1`.

A solution is determined by its value at time $`0`, so when the suspension of $`X` is complete, the
chords from $`A_0` to $`A_1` correspond to the points $`x \in A_0` with $`\varphi_{0,1} x \in A_1`
({forward}`TauCeti.chordsEquiv`), that is, to the points of $`\varphi_{0,1}(A_0) \cap A_1`.

Let $`A_0` and $`A_1` be the images of maps $`i_0 : N_0 \to M` and $`i_1 : N_1 \to M`, such as
Lagrangian immersions. A pair $`(y_0, y_1)` with $`\varphi_{0,1}(i_0 y_0) = i_1 y_1`, which gives
the chord through $`i_0 y_0`, is *nondegenerate* ({forward}`TauCeti.IsNondegenerateChord`) when the
differential of $`\varphi_{0,1}` carries the tangent space of $`i_0` at $`y_0` to a complement of
the tangent space of $`i_1` at $`y_1`, that is, when the ranges of the differentials of
$`\varphi_{0,1} \circ i_0` at $`y_0` and of $`i_1` at $`y_1` are complementary
({forward}`TauCeti.isNondegenerateChord_iff_isCompl_range_mfderiv_comp`). For immersions of
complementary dimensions, such as two Lagrangian immersions, this is the transversality of
$`\varphi_{0,1} \circ i_0` and $`i_1` at $`(y_0, y_1)`: the chords between two Lagrangians are
nondegenerate exactly when the image of $`L_0` under the time-one map meets $`L_1` transversally.
Along a chord $`\gamma` the differential of $`\varphi_{0,1}` is the linearized flow
{name}`TauCeti.linearizedFlowAlong` at time $`1`
({forward}`TauCeti.isNondegenerateChord_iff_linearizedFlowAlong`). As motivation only: in a
trivialization along $`\gamma`, this linearized flow plays the role of the propagator in
{name (scope := "TauCeti.Analysis.ODE.BoundaryValue.Sobolev")}`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_iff`,
whose action on the boundary conditions decides the invertibility of a boundary value operator; no
identification of the two is proved here.

For immersions modelled on finite-dimensional spaces, nondegenerate chords are isolated
({forward}`TauCeti.IsNondegenerateChord.eventually_timeDependentFlowOf_apply_ne_apply`), by the
isolation of coincidences with disjoint tangent ranges
({name}`TauCeti.eventually_apply_ne_apply_of_disjoint_range_mfderiv`). So if the suspension of $`X`
is complete, $`N_0` and $`N_1` are compact and all chords are nondegenerate, there are only finitely
many chords ({forward}`TauCeti.finite_chords_range_of_isNondegenerateChord`): two compact
Lagrangians whose chords are nondegenerate have finitely many Floer generators.

## Main definitions

* {forward}`TauCeti.chords`: the set of chords of $`X` from $`A_0` to $`A_1`.
* {forward}`TauCeti.IsNondegenerateChord`: for maps $`i_0` and $`i_1` from manifolds with models
  $`I_0` and $`I_1`, $`(y_0, y_1)` gives a nondegenerate chord of $`X` from $`i_0` to $`i_1`.

## Main results

* {forward}`TauCeti.chordsEquiv`: for a complete suspension, chords are determined by their starting
  points, the points of $`A_0` carried into $`A_1` by the time-one map.
* {forward}`TauCeti.isNondegenerateChord_iff_isCompl_range_mfderiv_comp`: nondegeneracy is
  complementarity of the tangent ranges of $`\varphi_{0,1} \circ i_0` and $`i_1`.
* {forward}`TauCeti.isNondegenerateChord_iff_linearizedFlowAlong`: nondegeneracy in terms of the
  linearized flow along the chord.
* {forward}`TauCeti.IsNondegenerateChord.eventually_timeDependentFlowOf_apply_ne_apply`:
  nondegenerate chords between immersions are isolated.
* {forward}`TauCeti.finite_setOf_timeDependentFlowOf_apply_eq_apply` and
  {forward}`TauCeti.finite_chords_range_of_isNondegenerateChord`: between compact immersed manifolds
  whose chords are all nondegenerate there are finitely many chords.

## References

* A. Floer, _Morse theory for Lagrangian intersections_, J. Differential Geom. *28* (1988),
  513–547 (the chords between two Lagrangians, their nondegeneracy and their finiteness).
* D. Auroux, _A beginner's introduction to Fukaya categories_, arXiv:1301.7056, §1.2 (the Floer
  complex of two exact Lagrangians, generated by the Hamiltonian chords from $`L_0` to $`L_1`, which
  correspond to the points of $`\varphi_H^1(L_0) \cap L_1`).
-/

public section

noncomputable section

open Function Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {X : ℝ → (x : M) → TangentSpace I x}

/-! ### Chords -/

/-- The *chords* of a time-dependent vector field {lean}`X` from {lean}`A₀` to {lean}`A₁`: the
curves $`\gamma` defined for all time, with $`\gamma'(t) = X(t, \gamma(t))`, $`\gamma 0 \in A_0` and
$`\gamma 1 \in A_1`. -/
def chords (X : ℝ → (x : M) → TangentSpace I x) (A₀ A₁ : Set M) : Set (ℝ → M) :=
  {γ | (∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) ∧
    γ 0 ∈ A₀ ∧ γ 1 ∈ A₁}

/-- The defining characterization of a chord. -/
@[simp]
theorem mem_chords {A₀ A₁ : Set M} {γ : ℝ → M} :
    γ ∈ chords X A₀ A₁ ↔
      (∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) ∧
        γ 0 ∈ A₀ ∧ γ 1 ∈ A₁ :=
  Iff.rfl

section Complete

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))

/-- *Chords are their starting points.* For a jointly $`C^1` time-dependent field {lean}`X` with
complete suspension, evaluation at time $`0` identifies the chords of {lean}`X` from {lean}`A₀` to
{lean}`A₁` with the points of {lean}`A₀` which the time-one map $`\varphi_{0,1}` carries into
{lean}`A₁`. The inverse sends such a point to its trajectory under the flow from time $`0`. -/
def chordsEquiv (A₀ A₁ : Set M) :
    chords X A₀ A₁ ≃ {x | x ∈ A₀ ∧ timeDependentFlowOf X 0 1 x ∈ A₁} where
  toFun γ := ⟨γ.val 0, γ.property.2.1,
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX γ.property.1 0 1).symm ▸ γ.property.2.2⟩
  invFun x := ⟨fun t ↦ timeDependentFlowOf X 0 t x, fun t ↦ hasMFDerivAt_timeDependentFlowOf hX
      (mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _)),
    by simpa only [timeDependentFlowOf_self] using x.property.1, x.property.2⟩
  left_inv γ := Subtype.ext <| funext <| timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX
    γ.property.1 0
  right_inv x := Subtype.ext (timeDependentFlowOf_self X 0 x)

/-- The correspondence between chords and their starting points evaluates at time $`0`. -/
@[simp]
theorem chordsEquiv_apply (A₀ A₁ : Set M) (γ : chords X A₀ A₁) :
    (chordsEquiv hX hcomplete A₀ A₁ γ : M) = γ.val 0 :=
  (rfl)

/-- The chord starting at a point is its trajectory under the flow from time $`0`. -/
@[simp]
theorem chordsEquiv_symm_apply (A₀ A₁ : Set M)
    (x : {x | x ∈ A₀ ∧ timeDependentFlowOf X 0 1 x ∈ A₁}) (t : ℝ) :
    ((chordsEquiv hX hcomplete A₀ A₁).symm x : ℝ → M) t = timeDependentFlowOf X 0 t x :=
  (rfl)

end Complete

/-! ### Nondegenerate chords -/

/-- The pair $`(y_0, y_1)` gives a *nondegenerate chord* of the time-dependent field {lean}`X` from
$`i_0 : N_0 \to M` to $`i_1 : N_1 \to M`: the time-dependent flow $`\varphi_{0,1}` of {lean}`X` from
time $`0` to time $`1` is defined at {lean}`i₀ y₀` and carries it to {lean}`i₁ y₁`, and the
differential of $`\varphi_{0,1}` at {lean}`i₀ y₀` carries the range of the differential of
{lean}`i₀` at {lean}`y₀` to a complement of the range of the differential of {lean}`i₁` at
{lean}`y₁`. -/
def IsNondegenerateChord (I₀ : ModelWithCorners ℝ E₀ H₀) (I₁ : ModelWithCorners ℝ E₁ H₁)
    (X : ℝ → (x : M) → TangentSpace I x) (i₀ : N₀ → M) (i₁ : N₁ → M)
    (y₀ : N₀) (y₁ : N₁) : Prop :=
  ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X ∧ timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ ∧
    IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
        (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap)

variable {i₀ : N₀ → M} {i₁ : N₁ → M} {y₀ : N₀} {y₁ : N₁}

/-- The defining characterization of a nondegenerate chord. -/
theorem isNondegenerateChord_iff :
    IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁ ↔
      ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X ∧ timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ ∧
        IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
            (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap)
          (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) :=
  Iff.rfl

namespace IsNondegenerateChord

variable (h : IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁)
include h

/-- The flow from time $`0` to time $`1` is defined at the start of a nondegenerate chord. -/
theorem mem_timeDependentFlowDomain : ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X :=
  h.1

/-- A nondegenerate chord ends where it should: the time-one map carries {lean}`i₀ y₀` to
{lean}`i₁ y₁`. -/
theorem timeDependentFlowOf_eq : timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ :=
  h.2.1

/-- At a nondegenerate chord, the differential of the time-one map carries the range of the
differential of {lean}`i₀` to a complement of the range of the differential of {lean}`i₁`. -/
theorem isCompl :
    IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
        (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) :=
  h.2.2

end IsNondegenerateChord

section Flow

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

/-- *Nondegenerate chords are coincidences with complementary tangent ranges.* If the flow of
{lean}`X` from time $`0` to time $`1` is defined at {lean}`i₀ y₀` and carries it to {lean}`i₁ y₁`,
and {lean}`i₀` is differentiable at {lean}`y₀`, then $`(y_0, y_1)` gives a nondegenerate chord from
{lean}`i₀` to {lean}`i₁` exactly when the ranges of the differentials of $`\varphi_{0,1} \circ i_0`
at {lean}`y₀` and of {lean}`i₁` at {lean}`y₁` are complementary. For immersions of complementary
dimensions, such as Lagrangian immersions, this says that $`\varphi_{0,1} \circ i_0` and {lean}`i₁`
meet transversally at $`(y_0, y_1)`. -/
theorem isNondegenerateChord_iff_isCompl_range_mfderiv_comp
    (hdom : ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X)
    (hy : timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁) (hi₀ : MDifferentiableAt I₀ I i₀ y₀) :
    IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁ ↔
      IsCompl (LinearMap.range (mfderiv I₀ I (timeDependentFlowOf X 0 1 ∘ i₀) y₀).toLinearMap)
        (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) := by
  rw [range_mfderiv_comp (mdifferentiableAt_timeDependentFlowOf hX hdom) hi₀]
  exact ⟨IsNondegenerateChord.isCompl, fun h ↦ ⟨hdom, hy, h⟩⟩

/-- *Nondegeneracy along the linearized flow.* Let {lean}`γ` be a solution of $`\gamma' = X(\gamma)`
defined for all time, starting at {lean}`γ 0 = i₀ y₀` and with {lean}`γ 1 = i₁ y₁`, a chord from the
image of {lean}`i₀` to that of {lean}`i₁`. Then $`(y_0, y_1)` gives a nondegenerate chord exactly
when the linearized flow along {lean}`γ` at time $`1`, {name}`TauCeti.linearizedFlowAlong`, carries
the range of the differential of {lean}`i₀` at {lean}`y₀` to a complement of the range of the
differential of {lean}`i₁` at {lean}`y₁`. -/
theorem isNondegenerateChord_iff_linearizedFlowAlong {γ : ℝ → M}
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (h₀ : γ 0 = i₀ y₀) (h₁ : γ 1 = i₁ y₁) :
    IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁ ↔
      IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
          ((linearizedFlowAlong hX hγ 1 : TangentSpace I (γ 0) →L[ℝ] TangentSpace I (γ 1)) :
            TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 1)))
        (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) := by
  have hdom : ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X :=
    h₀ ▸ mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 1
  have hy : timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ :=
    h₀ ▸ (timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ 0 1).trans h₁
  -- The linearized flow along `γ` at time `1` is the differential of the time-one map at
  -- `γ 0 = i₀ y₀`. The tangent spaces at `γ 0`, `i₀ y₀`, `γ 1` and `φ_{0,1}(i₀ y₀)` are all `E`
  -- by definition, so this statement, the `rw [h₀]` below and `hlin` typecheck although their
  -- maps are stated between tangent spaces at different base points.
  have hΦ : ∀ v : TangentSpace I (γ 0), linearizedFlowAlong hX hγ 1 v =
      mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀) v := by
    intro v
    rw [linearizedFlowAlong_apply, h₀]
  have hlin : ((linearizedFlowAlong hX hγ 1 : TangentSpace I (γ 0) →L[ℝ] TangentSpace I (γ 1)) :
      TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 1)) =
        (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap :=
    LinearMap.ext hΦ
  rw [hlin]
  exact ⟨IsNondegenerateChord.isCompl, fun h ↦ ⟨hdom, hy, h⟩⟩

namespace IsNondegenerateChord

variable (h : IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁)
include h

/-- At a nondegenerate chord, if {lean}`i₀` has an injective differential at {lean}`y₀`, so has the
moved map $`\varphi_{0,1} \circ i_0`, since the differential of the time-one map is invertible. -/
theorem injective_mfderiv_comp (hi₀ : Injective (mfderiv I₀ I i₀ y₀)) :
    Injective (mfderiv I₀ I (timeDependentFlowOf X 0 1 ∘ i₀) y₀) :=
  TauCeti.injective_mfderiv_comp (injective_mfderiv_timeDependentFlowOf hX
    h.mem_timeDependentFlowDomain) hi₀

/-- At a nondegenerate chord, the ranges of the differentials of $`\varphi_{0,1} \circ i_0` at
{lean}`y₀` and of {lean}`i₁` at {lean}`y₁` meet only in $`0`. -/
theorem disjoint_range_mfderiv_comp (hi₀ : MDifferentiableAt I₀ I i₀ y₀) :
    Disjoint (LinearMap.range (mfderiv I₀ I (timeDependentFlowOf X 0 1 ∘ i₀) y₀).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) :=
  ((isNondegenerateChord_iff_isCompl_range_mfderiv_comp hX h.mem_timeDependentFlowDomain
    h.timeDependentFlowOf_eq hi₀).1 h).disjoint

variable [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]

/-- *Nondegenerate chords are isolated.* Let $`i_0 : N_0 \to M` and $`i_1 : N_1 \to M` be maps from
manifolds modelled on finite-dimensional spaces, with injective differentials at {lean}`y₀` and
{lean}`y₁`. If $`(y_0, y_1)` gives a nondegenerate chord of {lean}`X` from {lean}`i₀` to {lean}`i₁`,
then no pair $`(y_0', y_1')` other than $`(y_0, y_1)` and close to it has
$`\varphi_{0,1}(i_0 y_0') = i_1 y_1'`. -/
theorem eventually_timeDependentFlowOf_apply_ne_apply (hi₀ : Injective (mfderiv I₀ I i₀ y₀))
    (hi₁ : Injective (mfderiv I₁ I i₁ y₁)) :
    ∀ᶠ p in 𝓝[≠] (y₀, y₁), timeDependentFlowOf X 0 1 (i₀ p.1) ≠ i₁ p.2 :=
  eventually_apply_ne_apply_of_disjoint_range_mfderiv (f := timeDependentFlowOf X 0 1 ∘ i₀)
    h.timeDependentFlowOf_eq (h.injective_mfderiv_comp hX hi₀) hi₁
    (h.disjoint_range_mfderiv_comp hX (mdifferentiableAt_of_mfderiv_injective hi₀))

end IsNondegenerateChord

variable [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]

/-- *Finiteness of nondegenerate chords.* Let {lean}`X` be a jointly $`C^1` time-dependent field
with complete suspension, and let $`i_0 : N_0 \to M` and $`i_1 : N_1 \to M` be maps from compact
manifolds, modelled on finite-dimensional spaces, with injective differentials everywhere, such as
two compact Lagrangian immersions. If every pair $`(y_0, y_1)` with
$`\varphi_{0,1}(i_0 y_0) = i_1 y_1` gives a nondegenerate chord, there are only finitely many such
pairs. -/
theorem finite_setOf_timeDependentFlowOf_apply_eq_apply [CompactSpace N₀] [CompactSpace N₁]
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    (hi₀ : ∀ y, Injective (mfderiv I₀ I i₀ y)) (hi₁ : ∀ y, Injective (mfderiv I₁ I i₁ y))
    (h : ∀ y₀ y₁, timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ →
      IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁) :
    {p : N₀ × N₁ | timeDependentFlowOf X 0 1 (i₀ p.1) = i₁ p.2}.Finite :=
  finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv (f := timeDependentFlowOf X 0 1 ∘ i₀)
    ((continuous_timeDependentFlowOf hcomplete le_rfl hX 0 1).comp
      (MDifferentiable.continuous fun y ↦ mdifferentiableAt_of_mfderiv_injective (hi₀ y)))
    (MDifferentiable.continuous fun y ↦ mdifferentiableAt_of_mfderiv_injective (hi₁ y))
    (fun y₀ y₁ hy ↦ (h y₀ y₁ hy).injective_mfderiv_comp hX (hi₀ y₀))
    (fun _ y₁ _ ↦ hi₁ y₁)
    (fun y₀ y₁ hy ↦ (h y₀ y₁ hy).disjoint_range_mfderiv_comp hX
      (mdifferentiableAt_of_mfderiv_injective (hi₀ y₀)))

/-- *Finiteness of chords.* Let {lean}`X` be a jointly $`C^1` time-dependent field with complete
suspension, and let $`i_0 : N_0 \to M` and $`i_1 : N_1 \to M` be maps from compact manifolds,
modelled on finite-dimensional spaces, with injective differentials everywhere, such as two compact
Lagrangian immersions. If all chords from {lean}`i₀` to {lean}`i₁` are nondegenerate, then {lean}`X`
has only finitely many chords from the image of {lean}`i₀` to the image of {lean}`i₁`. -/
theorem finite_chords_range_of_isNondegenerateChord [CompactSpace N₀] [CompactSpace N₁]
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    (hi₀ : ∀ y, Injective (mfderiv I₀ I i₀ y)) (hi₁ : ∀ y, Injective (mfderiv I₁ I i₁ y))
    (h : ∀ y₀ y₁, timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ →
      IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁) :
    (chords X (range i₀) (range i₁)).Finite := by
  -- The starting points of the chords are the images under `i₀` of the first components of the
  -- finitely many pairs, and a chord is determined by its starting point.
  have hS : {x | x ∈ range i₀ ∧ timeDependentFlowOf X 0 1 x ∈ range i₁}.Finite :=
    ((finite_setOf_timeDependentFlowOf_apply_eq_apply hX hcomplete hi₀ hi₁ h).image
      fun p ↦ i₀ p.1).subset <| by
        rintro _ ⟨⟨y₀, rfl⟩, y₁, hy₁⟩
        exact ⟨(y₀, y₁), hy₁.symm, rfl⟩
  have := hS.to_subtype
  exact finite_coe_iff.1 (Finite.of_equiv _ (chordsEquiv hX hcomplete _ _).symm)

end Flow

end TauCeti
