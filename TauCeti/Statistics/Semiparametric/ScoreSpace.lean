/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Gram.Projection
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.MeasureTheory.Function.L2Space.MeasurePreserving
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert geometry of score spaces

This file develops the Hilbert-space geometry of score functions in
{forward_lean (ns := MeasureTheory.Measure)}`Lp ℝ 2 P` underlying semiparametric efficiency theory.
The generic $`L^2` background lives in its measure-theoretic homes:
{module}`TauCeti.MeasureTheory.Function.L2Space.MeanZero` for the mean-zero subspace $`L^2_0(P)`
({name}`MeasureTheory.Measure.meanZeroL2`) and its projection/density properties (together with
{module -checked}`TauCeti.MeasureTheory.Function.L2Space.MeanZero.Density` for bounded continuous
density), and {module -checked}`TauCeti.MeasureTheory.Function.ConditionalExpectation.Pullback` for
the $`L^2` pullback isometry
({name (scope := "TauCeti.MeasureTheory.Function.ConditionalExpectation.Pullback")}`MeasureTheory.Measure.pullbackL2`)
and its conditional-expectation adjoint
({name (scope := "TauCeti.MeasureTheory.Function.ConditionalExpectation.Pullback")}`MeasureTheory.Measure.condExpOperator`).

* *Tangent spaces:* {forward}`MeasureTheory.Measure.tangentSpace` applied to $`P` and $`T` is the
  closed linear span of a tangent set $`T \subseteq \operatorname{Lp}(\mathbb{R}, 2, P)` as a
  {name}`ClosedSubmodule`. It satisfies the universal property of the smallest closed submodule
  containing $`T`, sends unions to joins in {name}`ClosedSubmodule`, and reduces to an algebraic
  orthogonal sum with additive orthogonal projections when the two tangent spaces are orthogonal.
* *Efficient scores and information matrices:* {forward}`MeasureTheory.Measure.efficientScore`
  applied to $`P` and $`N` is the orthogonal projection ({name}`Submodule.starProjection`) onto the
  orthogonal complement $`\operatorname{tangentSpace}(P, N)^\perp` of the nuisance tangent space
  $`\operatorname{tangentSpace}(P, N)`, so
  $`\operatorname{efficientScore}(P, N, \ell)` is the residual of a score $`\mathcal{l}` after
  projecting onto $`\operatorname{tangentSpace}(P, N)`.
  {forward}`MeasureTheory.Measure.efficientInformationMatrix` applied to $`P`, $`N` and $`\ell` is
  the Gram matrix ({name}`Matrix.gram` over $`\mathbb{R}`) of the efficient scores
  $`i \mapsto \operatorname{efficientScore}(P, N, \ell_i)`. Enlarging the nuisance set decreases the
  efficient information matrix in the Loewner order, yielding the information-loss inequality
  $`\operatorname{informationMatrix}(P, \ell) - \operatorname{efficientInformationMatrix}(P, N, \ell) \ge 0`
  and the adaptation criterion: the efficient and ordinary information matrices agree iff every
  score is orthogonal to $`N`. The efficient information matrix is positive definite iff the
  efficient scores are linearly independent
  ({forward}`MeasureTheory.Measure.posDef_efficientInformationMatrix_iff`).
* *Score operators:* For a continuous linear score operator $`A`, a continuous $`\mathbb{R}`-linear
  map from $`H` to {forward_lean (ns := MeasureTheory.Measure)}`Lp ℝ 2 P` with closed range, the
  tangent space of {forward_lean}`Set.range A` equals {name}`LinearMap.range` of $`A`; when the Gram
  operator $`A^\dagger A` is invertible, the orthogonal projection onto it is
  $`A (A^\dagger A)^{-1} A^\dagger`.

## Main definitions

* {forward}`MeasureTheory.Measure.tangentSpace`: the closed linear span of a set of scores in
  {forward_lean (ns := MeasureTheory.Measure)}`Lp ℝ 2 P`.
* {forward}`MeasureTheory.Measure.efficientScore`: the orthogonal projection onto
  the orthogonal complement of {forward_lean (ns := MeasureTheory.Measure)}`tangentSpace P N`.
* {forward}`MeasureTheory.Measure.informationMatrix` and
  {forward}`MeasureTheory.Measure.efficientInformationMatrix`: the Gram matrices of the ordinary and
  efficient scores, respectively.

## Main results

* {forward}`MeasureTheory.Measure.tangentSpace_union`,
  {forward}`MeasureTheory.Measure.toSubmodule_tangentSpace_union_of_isOrtho`,
  {forward}`MeasureTheory.Measure.starProjection_tangentSpace_union_of_isOrtho`: tangent space of a
  union, orthogonal sum decomposition, and additivity of projections.
* {forward}`MeasureTheory.Measure.efficientScore_efficientScore`: idempotence of
  {forward (full := MeasureTheory.Measure.efficientScore)}`efficientScore`.
* {forward}`MeasureTheory.Measure.efficientScore_eq_self_of_measurePreserving`: a score that a
  measure-preserving map sends to its negative is its own efficient score relative to nuisance
  scores that are invariant under the map.
* {forward}`MeasureTheory.Measure.posSemidef_informationMatrix` and
  {forward}`MeasureTheory.Measure.posSemidef_efficientInformationMatrix`: positive semidefiniteness.
* {forward}`MeasureTheory.Measure.posDef_informationMatrix_iff` and
  {forward}`MeasureTheory.Measure.posDef_efficientInformationMatrix_iff`: positive definiteness is
  equivalent to linear independence by {name}`Matrix.posDef_gram_iff_linearIndependent`.
* {forward}`MeasureTheory.Measure.posSemidef_efficientInformationMatrix_sub_of_subset`,
  {forward}`MeasureTheory.Measure.informationMatrix_sub_efficientInformationMatrix_eq_gram`,
  {forward}`MeasureTheory.Measure.posSemidef_informationMatrix_sub_efficientInformationMatrix`,
  {forward}`MeasureTheory.Measure.efficientInformationMatrix_eq_informationMatrix_iff`: information
  loss and adaptation criterion.
* {forward}`MeasureTheory.Measure.tangentSpace_range_eq_range`,
  {forward}`MeasureTheory.Measure.starProjection_tangentSpace_range_eq`: closed range and projection
  formula $`A (A^\dagger A)^{-1} A^\dagger` for a score operator with invertible $`A^\dagger A`,
  specializing {name}`ContinuousLinearMap.starProjection_range_eq`.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, §25.2, §25.4,
  §25.5.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace MeasureTheory.Measure

/-! ### Tangent spaces -/

section TangentSpace

variable {X : Type*} [MeasurableSpace X]

/-- The tangent space of a tangent set $`T \subseteq \operatorname{Lp}(\mathbb{R}, 2, P)`: the
closed linear span of {lean}`T`. -/
def tangentSpace (P : Measure X) (T : Set (Lp ℝ 2 P)) : ClosedSubmodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ T).closure

theorem tangentSpace_def {P : Measure X} (T : Set (Lp ℝ 2 P)) :
    tangentSpace P T = (Submodule.span ℝ T).closure :=
  (rfl)

theorem toSubmodule_tangentSpace {P : Measure X} (T : Set (Lp ℝ 2 P)) :
    (tangentSpace P T).toSubmodule = (Submodule.span ℝ T).topologicalClosure :=
  (rfl)

/-- Universal property of {name}`tangentSpace`: {lean}`tangentSpace P T` is the smallest closed
submodule containing {lean}`T`. -/
theorem tangentSpace_le_iff {P : Measure X} {T : Set (Lp ℝ 2 P)}
    {K : ClosedSubmodule ℝ (Lp ℝ 2 P)} :
    tangentSpace P T ≤ K ↔ T ⊆ K := by
  rw [tangentSpace_def, Submodule.closure_le, Submodule.span_le, ClosedSubmodule.coe_toSubmodule]

/-- {lean}`tangentSpace P` forms a Galois connection with coercion of closed submodules to sets. -/
theorem tangentSpace_gc (P : Measure X) :
    GaloisConnection (tangentSpace P)
      (fun K : ClosedSubmodule ℝ (Lp ℝ 2 P) ↦ (K : Set (Lp ℝ 2 P))) :=
  fun _ _ ↦ tangentSpace_le_iff

/-- Every tangent set is contained in its tangent space. -/
theorem subset_tangentSpace {P : Measure X} (T : Set (Lp ℝ 2 P)) :
    T ⊆ (tangentSpace P T : Set (Lp ℝ 2 P)) :=
  tangentSpace_le_iff.mp le_rfl

/-- Every element of a tangent set belongs to its tangent space. -/
theorem mem_tangentSpace_of_mem {P : Measure X} {T : Set (Lp ℝ 2 P)} {g : Lp ℝ 2 P} (hg : g ∈ T) :
    g ∈ tangentSpace P T :=
  subset_tangentSpace T hg

/-- A vector lies in the tangent space of {lean}`T` if and only if it lies in the closure of the
linear span of {lean}`T`. -/
theorem mem_tangentSpace_iff {P : Measure X} {T : Set (Lp ℝ 2 P)} {g : Lp ℝ 2 P} :
    g ∈ tangentSpace P T ↔ g ∈ closure (Submodule.span ℝ T : Set (Lp ℝ 2 P)) := by
  rw [tangentSpace_def, Submodule.mem_closure_iff, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe]

/-- The tangent space is monotone in the generating set. -/
theorem tangentSpace_mono {P : Measure X} {T T' : Set (Lp ℝ 2 P)} (h : T ⊆ T') :
    tangentSpace P T ≤ tangentSpace P T' :=
  tangentSpace_le_iff.mpr (h.trans (subset_tangentSpace T'))

/-- The tangent space of the empty set is the zero subspace. -/
@[simp]
theorem tangentSpace_empty (P : Measure X) : tangentSpace P ∅ = ⊥ :=
  le_bot_iff.mp (tangentSpace_le_iff.mpr (Set.empty_subset _))

/-- The tangent space of a closed submodule is itself. -/
@[simp]
theorem tangentSpace_coe {P : Measure X} (K : ClosedSubmodule ℝ (Lp ℝ 2 P)) :
    tangentSpace P (K : Set (Lp ℝ 2 P)) = K := by
  rw [tangentSpace_def, ← ClosedSubmodule.coe_toSubmodule, Submodule.span_eq,
    ClosedSubmodule.closure_toSubmodule_eq]

/-- The underlying submodule of the tangent space of a closed submodule is that submodule. -/
theorem toSubmodule_tangentSpace_coe {P : Measure X} {K : Submodule ℝ (Lp ℝ 2 P)}
    (hK : IsClosed (K : Set (Lp ℝ 2 P))) :
    (tangentSpace P (K : Set (Lp ℝ 2 P))).toSubmodule = K :=
  congrArg ClosedSubmodule.toSubmodule (tangentSpace_coe ⟨K, hK⟩)

/-- The tangent space of a singleton is its linear span. -/
theorem toSubmodule_tangentSpace_singleton {P : Measure X} (g : Lp ℝ 2 P) :
    (tangentSpace P {g}).toSubmodule = Submodule.span ℝ {g} := by
  rw [tangentSpace_def,
    Submodule.closure_eq' (Submodule.span ℝ {g}).isClosed_of_finiteDimensional]

/-- If every score in {lean}`T` has mean zero, then {lean}`tangentSpace P T` is contained in
$`L^2_0(P)`. -/
theorem tangentSpace_le_meanZeroL2 {P : Measure X} [IsFiniteMeasure P] {T : Set (Lp ℝ 2 P)}
    (hT : T ⊆ meanZeroL2 P ℝ (E := ℝ)) : (tangentSpace P T).toSubmodule ≤ meanZeroL2 P ℝ :=
  ClosedSubmodule.toSubmodule_le_toSubmodule.mp
    ((tangentSpace_le_iff (K := ⟨meanZeroL2 P ℝ, isClosed_meanZeroL2 P ℝ⟩)).mpr hT)

/-- A vector is orthogonal to {lean}`tangentSpace P T` if and only if it is orthogonal to every
element of {lean}`T`. -/
theorem mem_orthogonal_tangentSpace_iff {P : Measure X} {T : Set (Lp ℝ 2 P)} {f : Lp ℝ 2 P} :
    f ∈ (tangentSpace P T).toSubmoduleᗮ ↔ ∀ g ∈ T, ⟪g, f⟫_ℝ = 0 := by
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le,
    toSubmodule_tangentSpace, Submodule.isOrtho_topologicalClosure_right,
    Submodule.isOrtho_comm, Submodule.isOrtho_span]
  simp

/-- Two tangent spaces are orthogonal if and only if every element of the first tangent set is
orthogonal to every element of the second. -/
theorem isOrtho_tangentSpace_iff {P : Measure X} {T T' : Set (Lp ℝ 2 P)} :
    (tangentSpace P T).toSubmodule.IsOrtho (tangentSpace P T').toSubmodule ↔
      ∀ g ∈ T, ∀ g' ∈ T', ⟪g, g'⟫_ℝ = 0 := by
  rw [toSubmodule_tangentSpace, toSubmodule_tangentSpace,
    Submodule.isOrtho_topologicalClosure_left, Submodule.isOrtho_topologicalClosure_right,
    Submodule.isOrtho_span]

/-- The tangent space of a union is the join of the two tangent spaces in {name}`ClosedSubmodule`
(the closure of their sum). -/
@[simp]
theorem tangentSpace_union {P : Measure X} (T T' : Set (Lp ℝ 2 P)) :
    tangentSpace P (T ∪ T') = tangentSpace P T ⊔ tangentSpace P T' :=
  (tangentSpace_gc P).l_sup

/-- When two tangent spaces are orthogonal, the tangent space of their union is their algebraic
sum. -/
theorem toSubmodule_tangentSpace_union_of_isOrtho {P : Measure X} {T T' : Set (Lp ℝ 2 P)}
    (h : (tangentSpace P T).toSubmodule.IsOrtho (tangentSpace P T').toSubmodule) :
    (tangentSpace P (T ∪ T')).toSubmodule =
      (tangentSpace P T).toSubmodule ⊔ (tangentSpace P T').toSubmodule := by
  rw [tangentSpace_union, ClosedSubmodule.toSubmodule_sup]
  exact h.isClosed_sup.submodule_topologicalClosure_eq

/-- When two tangent spaces are orthogonal, the orthogonal projection onto the tangent space of
their union is the sum of their orthogonal projections. -/
theorem starProjection_tangentSpace_union_of_isOrtho {P : Measure X} {T T' : Set (Lp ℝ 2 P)}
    (h : (tangentSpace P T).toSubmodule.IsOrtho (tangentSpace P T').toSubmodule) :
    (tangentSpace P (T ∪ T')).toSubmodule.starProjection =
      (tangentSpace P T).toSubmodule.starProjection +
        (tangentSpace P T').toSubmodule.starProjection := by
  let := h.hasOrthogonalProjection_sup
  rw [← h.starProjection_sup]
  -- `Submodule.HasOrthogonalProjection` is a `Prop`, so `simp_rw` unifies the projection instances.
  simp_rw [toSubmodule_tangentSpace_union_of_isOrtho h]

end TangentSpace

/-! ### Efficient scores and information matrices -/

section EfficientScore

variable {X : Type*} [MeasurableSpace X]

/-- The efficient score operator: orthogonal projection onto the orthogonal complement of the
nuisance tangent space generated by {lean}`N`. -/
def efficientScore (P : Measure X) (N : Set (Lp ℝ 2 P)) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (tangentSpace P N).toSubmoduleᗮ.starProjection

theorem efficientScore_def {P : Measure X} (N : Set (Lp ℝ 2 P)) :
    efficientScore P N = (tangentSpace P N).toSubmoduleᗮ.starProjection :=
  (rfl)

/-- The efficient score is the residual of {lean}`ℓ` after orthogonal projection onto the nuisance
tangent space. -/
theorem efficientScore_eq_sub_starProjection {P : Measure X} (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) :
    efficientScore P N ℓ = ℓ - (tangentSpace P N).toSubmodule.starProjection ℓ :=
  Submodule.starProjection_orthogonal_val ℓ

/-- The score $`\mathcal{l} + g` is the efficient score of {lean}`ℓ` if and only if {lean}`g` is
minus the orthogonal projection of {lean}`ℓ` onto the nuisance tangent space (the least favourable
direction). -/
theorem add_eq_efficientScore_iff {P : Measure X} (N : Set (Lp ℝ 2 P))
    (ℓ g : Lp ℝ 2 P) :
    ℓ + g = efficientScore P N ℓ ↔ g = -(tangentSpace P N).toSubmodule.starProjection ℓ := by
  rw [efficientScore_eq_sub_starProjection, sub_eq_add_neg, _root_.add_right_inj]

/-- The efficient score is orthogonal to the nuisance tangent space. -/
theorem efficientScore_mem_orthogonal {P : Measure X} (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) :
    efficientScore P N ℓ ∈ (tangentSpace P N).toSubmoduleᗮ :=
  Submodule.starProjection_apply_mem _ ℓ

/-- Applying the efficient score projection twice leaves it unchanged. -/
@[simp]
theorem efficientScore_efficientScore {P : Measure X} (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) :
    efficientScore P N (efficientScore P N ℓ) = efficientScore P N ℓ :=
  Submodule.starProjection_eq_self_iff.mpr (efficientScore_mem_orthogonal N ℓ)

/-- The efficient score is orthogonal to every element of the nuisance tangent space. -/
theorem inner_efficientScore_eq_zero_of_mem_tangentSpace {P : Measure X} (N : Set (Lp ℝ 2 P))
    (ℓ : Lp ℝ 2 P) {g : Lp ℝ 2 P} (hg : g ∈ tangentSpace P N) :
    ⟪g, efficientScore P N ℓ⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal hg (efficientScore_mem_orthogonal N ℓ)

/-- The efficient score is orthogonal to every nuisance score in {lean}`N`. -/
theorem inner_efficientScore_eq_zero_of_mem {P : Measure X} (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P)
    {g : Lp ℝ 2 P} (hg : g ∈ N) : ⟪g, efficientScore P N ℓ⟫_ℝ = 0 :=
  inner_efficientScore_eq_zero_of_mem_tangentSpace N ℓ (mem_tangentSpace_of_mem hg)

/-- The efficient score equals {lean}`ℓ` if and only if {lean}`ℓ` is orthogonal to every nuisance
score. -/
theorem efficientScore_eq_self_iff {P : Measure X} (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) :
    efficientScore P N ℓ = ℓ ↔ ∀ g ∈ N, ⟪g, ℓ⟫_ℝ = 0 := by
  rw [efficientScore_def, Submodule.starProjection_eq_self_iff, mem_orthogonal_tangentSpace_iff]

/-- If {lean}`T` preserves {lean}`P`, the score {lean}`ℓ` changes sign under {lean}`T`, and every
nuisance score in {lean}`N` is invariant under {lean}`T`, then {lean}`ℓ` is orthogonal to {lean}`N`,
so it is its own efficient score.

This generalizes the symmetry argument in B. Braams, lean-CKSD,
file CKSD/Asymptotics/Semiparametric.lean (the source's lemma on the efficient location score). -/
theorem efficientScore_eq_self_of_measurePreserving
    {P : Measure X} {T : X → X} (hT : MeasurePreserving T P P)
    {N : Set (Lp ℝ 2 P)} {ℓ : Lp ℝ 2 P} (hN : ∀ u ∈ N, u ∘ T =ᵐ[P] u) (hℓ : ℓ ∘ T =ᵐ[P] -ℓ) :
    efficientScore P N ℓ = ℓ :=
  (efficientScore_eq_self_iff N ℓ).2 fun u hu ↦
    L2.inner_eq_zero_of_measurePreserving hT (hN u hu) hℓ

/-- The efficient score vanishes if and only if {lean}`ℓ` lies in the nuisance tangent space. -/
theorem efficientScore_eq_zero_iff {P : Measure X} (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) :
    efficientScore P N ℓ = 0 ↔ ℓ ∈ tangentSpace P N := by
  rw [efficientScore_eq_sub_starProjection, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff, ClosedSubmodule.mem_toSubmodule_iff]

/-- Adding an element of the nuisance tangent space to a score does not change its efficient
score. -/
@[simp]
theorem efficientScore_add_of_mem_tangentSpace {P : Measure X}
    (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) {g : Lp ℝ 2 P} (hg : g ∈ tangentSpace P N) :
    efficientScore P N (ℓ + g) = efficientScore P N ℓ := by
  rw [map_add, (efficientScore_eq_zero_iff N g).mpr hg, add_zero]

/-- With no nuisance scores, the efficient score is the score itself. -/
@[simp]
theorem efficientScore_empty {P : Measure X} (ℓ : Lp ℝ 2 P) : efficientScore P ∅ ℓ = ℓ :=
  (efficientScore_eq_self_iff ∅ ℓ).mpr fun _ h ↦ h.elim

/-- For a single nuisance score {lean}`n`, the efficient score is
$`\ell - (\langle n, \ell \rangle / \|n\|^2)\, n`. -/
theorem efficientScore_singleton {P : Measure X} (n ℓ : Lp ℝ 2 P) :
    efficientScore P {n} ℓ = ℓ - (⟪n, ℓ⟫_ℝ / ‖n‖ ^ 2) • n := by
  rw [efficientScore_eq_sub_starProjection]
  simp_rw [toSubmodule_tangentSpace_singleton n]
  simp [Submodule.starProjection_singleton ℝ ℓ]

/-- A closed subspace that contains {lean}`ℓ` and every nuisance score in {lean}`N` contains the
efficient score of {lean}`ℓ`. -/
theorem efficientScore_mem {P : Measure X} {N : Set (Lp ℝ 2 P)} {ℓ : Lp ℝ 2 P}
    {K : ClosedSubmodule ℝ (Lp ℝ 2 P)} (hN : N ⊆ K) (hℓ : ℓ ∈ K) : efficientScore P N ℓ ∈ K := by
  rw [efficientScore_eq_sub_starProjection]
  exact K.toSubmodule.sub_mem hℓ
    (tangentSpace_le_iff.mpr hN (Submodule.starProjection_apply_mem _ ℓ))

/-- If {lean}`ℓ` and every nuisance score in {lean}`N` have mean zero, then so does the efficient
score. -/
theorem efficientScore_mem_meanZeroL2 {P : Measure X} [IsFiniteMeasure P] {N : Set (Lp ℝ 2 P)}
    {ℓ : Lp ℝ 2 P} (hN : N ⊆ meanZeroL2 P ℝ (E := ℝ)) (hℓ : ℓ ∈ meanZeroL2 P ℝ) :
    efficientScore P N ℓ ∈ meanZeroL2 P ℝ :=
  efficientScore_mem (K := ⟨meanZeroL2 P ℝ, isClosed_meanZeroL2 P ℝ⟩) hN hℓ

/-- The ordinary information matrix of the score family {lean}`ℓ`: its Gram matrix in $`L^2(P)`. -/
def informationMatrix (P : Measure X) {ι : Type*} (ℓ : ι → Lp ℝ 2 P) : Matrix ι ι ℝ :=
  Matrix.gram ℝ ℓ

/-- The information matrix is the Gram matrix of {lean}`ℓ`. -/
theorem informationMatrix_def {P : Measure X} {ι : Type*} (ℓ : ι → Lp ℝ 2 P) :
    informationMatrix P ℓ = Matrix.gram ℝ ℓ :=
  (rfl)

/-- Each entry of the information matrix is the inner product of two score coordinates. -/
@[simp]
theorem informationMatrix_apply {P : Measure X} {ι : Type*} (ℓ : ι → Lp ℝ 2 P) (i j : ι) :
    informationMatrix P ℓ i j = ⟪ℓ i, ℓ j⟫_ℝ := by
  rw [informationMatrix_def, Matrix.gram_apply]

/-- The information matrix of any score family is positive semidefinite. -/
theorem posSemidef_informationMatrix {P : Measure X} {ι : Type*} (ℓ : ι → Lp ℝ 2 P) :
    (informationMatrix P ℓ).PosSemidef := by
  rw [informationMatrix_def]
  exact Matrix.posSemidef_gram ℝ ℓ

/-- The information matrix is positive definite exactly when {lean}`ℓ` is linearly independent. -/
@[simp]
theorem posDef_informationMatrix_iff {P : Measure X} {ι : Type*} (ℓ : ι → Lp ℝ 2 P) :
    (informationMatrix P ℓ).PosDef ↔ LinearIndependent ℝ ℓ := by
  rw [informationMatrix_def, Matrix.posDef_gram_iff_linearIndependent]

/-- The efficient information matrix of a family of scores relative to a nuisance set {lean}`N`: the
Gram matrix of the efficient scores $`\operatorname{efficientScore}(P, N, \ell(i))`. -/
def efficientInformationMatrix (P : Measure X) {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) : Matrix ι ι ℝ :=
  Matrix.gram ℝ (fun i ↦ efficientScore P N (ℓ i))

theorem efficientInformationMatrix_def {P : Measure X} {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) :
    efficientInformationMatrix P N ℓ = Matrix.gram ℝ (fun i ↦ efficientScore P N (ℓ i)) :=
  (rfl)

/-- The entries of the efficient information matrix. -/
@[simp]
theorem efficientInformationMatrix_apply {P : Measure X} {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) (i j : ι) :
    efficientInformationMatrix P N ℓ i j = ⟪efficientScore P N (ℓ i), efficientScore P N (ℓ j)⟫_ℝ :=
  (rfl)

/-- Adding elements of the nuisance tangent space to a family of scores does not change its
efficient information matrix. -/
@[simp]
theorem efficientInformationMatrix_add_of_mem_tangentSpace {P : Measure X} {ι : Type*}
    (N : Set (Lp ℝ 2 P)) (ℓ : ι → Lp ℝ 2 P) {g : ι → Lp ℝ 2 P} (hg : ∀ i, g i ∈ tangentSpace P N) :
    efficientInformationMatrix P N (fun i ↦ ℓ i + g i) = efficientInformationMatrix P N ℓ := by
  simp only [efficientInformationMatrix_def, efficientScore_add_of_mem_tangentSpace N _ (hg _)]

/-- The efficient score of {lean}`ℓ j` pairs with a score {lean}`∑ i, a i • ℓ i + g`, where
{lean}`g` lies in the nuisance tangent space, as the {lean}`j`-th entry of the efficient information
matrix applied to {lean}`a`. -/
theorem inner_efficientScore_sum_smul_add {P : Measure X} {ι : Type*} [Fintype ι]
    (N : Set (Lp ℝ 2 P)) (ℓ : ι → Lp ℝ 2 P) (a : ι → ℝ) {g : Lp ℝ 2 P}
    (hg : g ∈ tangentSpace P N) (j : ι) :
    ⟪efficientScore P N (ℓ j), ∑ i, a i • ℓ i + g⟫_ℝ =
      (efficientInformationMatrix P N ℓ).mulVec a j := by
  rw [← efficientScore_efficientScore N (ℓ j), efficientScore_def,
    Submodule.inner_starProjection_left_eq_right, ← efficientScore_def,
    efficientScore_add_of_mem_tangentSpace N _ hg]
  simp [Matrix.mulVec_apply_eq_sum, inner_sum, real_inner_smul_right, mul_comm]

/-- With no nuisance scores, the efficient information matrix equals {lean}`informationMatrix P ℓ`.
-/
@[simp]
theorem efficientInformationMatrix_empty {P : Measure X} {ι : Type*} (ℓ : ι → Lp ℝ 2 P) :
    efficientInformationMatrix P ∅ ℓ = informationMatrix P ℓ := by
  simp only [efficientInformationMatrix_def, efficientScore_empty, informationMatrix_def]

/-- The efficient information matrix is positive semidefinite. -/
theorem posSemidef_efficientInformationMatrix {P : Measure X} {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) : (efficientInformationMatrix P N ℓ).PosSemidef :=
  Matrix.posSemidef_gram ℝ _

/-- The efficient information matrix is positive definite if and only if the efficient scores are
linearly independent. -/
theorem posDef_efficientInformationMatrix_iff {P : Measure X} {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) :
    (efficientInformationMatrix P N ℓ).PosDef ↔
      LinearIndependent ℝ (fun i ↦ efficientScore P N (ℓ i)) :=
  Matrix.posDef_gram_iff_linearIndependent

/-- Enlarging the nuisance set from {lean}`N` to {lean}`N'` lowers the efficient information matrix
by the Gram matrix of the projection difference $`(\Pi_{N'} - \Pi_N) \mathcal{l}`. -/
theorem efficientInformationMatrix_sub_eq_gram_of_subset {P : Measure X} {ι : Type*}
    {N N' : Set (Lp ℝ 2 P)} (h : N ⊆ N') (ℓ : ι → Lp ℝ 2 P) :
    efficientInformationMatrix P N ℓ - efficientInformationMatrix P N' ℓ =
      Matrix.gram ℝ (fun i ↦ (tangentSpace P N').toSubmodule.starProjection (ℓ i) -
        (tangentSpace P N).toSubmodule.starProjection (ℓ i)) := by
  have hle : (tangentSpace P N).toSubmodule ≤ (tangentSpace P N').toSubmodule :=
    ClosedSubmodule.toSubmodule_le_toSubmodule.mp (tangentSpace_mono h)
  simpa only [efficientInformationMatrix_def, efficientScore_def] using
    Matrix.gram_starProjection_orthogonal_sub_of_le hle ℓ

/-- Enlarging the nuisance scores can only lower the efficient information matrix in the Loewner
order. -/
theorem posSemidef_efficientInformationMatrix_sub_of_subset {P : Measure X} {ι : Type*}
    {N N' : Set (Lp ℝ 2 P)} (h : N ⊆ N') (ℓ : ι → Lp ℝ 2 P) :
    (efficientInformationMatrix P N ℓ - efficientInformationMatrix P N' ℓ).PosSemidef := by
  rw [efficientInformationMatrix_sub_eq_gram_of_subset h]
  exact Matrix.posSemidef_gram ℝ _

/-- The ordinary information matrix minus the efficient information matrix is the Gram matrix
of the projections of the scores onto the nuisance tangent space. -/
theorem informationMatrix_sub_efficientInformationMatrix_eq_gram {ι : Type*}
    (P : Measure X) (N : Set (Lp ℝ 2 P)) (ℓ : ι → Lp ℝ 2 P) :
    informationMatrix P ℓ - efficientInformationMatrix P N ℓ =
      Matrix.gram ℝ (fun i ↦ (tangentSpace P N).toSubmodule.starProjection (ℓ i)) := by
  have h := efficientInformationMatrix_sub_eq_gram_of_subset (Set.empty_subset N) ℓ
  simpa only [efficientInformationMatrix_empty, tangentSpace_empty,
    ClosedSubmodule.toSubmodule_bot, Submodule.starProjection_bot, zero_apply, sub_zero] using h

/-- The ordinary information matrix minus the efficient information matrix is positive
semidefinite. -/
theorem posSemidef_informationMatrix_sub_efficientInformationMatrix {ι : Type*}
    (P : Measure X) (N : Set (Lp ℝ 2 P)) (ℓ : ι → Lp ℝ 2 P) :
    (informationMatrix P ℓ - efficientInformationMatrix P N ℓ).PosSemidef := by
  rw [informationMatrix_sub_efficientInformationMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

-- Not `@[simp]`: rewriting a matrix equality to nested orthogonality is opt-in.
/-- Adaptation criterion: the efficient information matrix equals the ordinary information matrix
if and only if every score coordinate is orthogonal to the nuisance set {lean}`N`. -/
theorem efficientInformationMatrix_eq_informationMatrix_iff {ι : Type*}
    (P : Measure X) (N : Set (Lp ℝ 2 P)) (ℓ : ι → Lp ℝ 2 P) :
    efficientInformationMatrix P N ℓ = informationMatrix P ℓ ↔
      ∀ i, ∀ g ∈ N, ⟪g, ℓ i⟫_ℝ = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hzero :
        Matrix.gram ℝ (fun i ↦ (tangentSpace P N).toSubmodule.starProjection (ℓ i)) i i = 0 := by
      rw [← informationMatrix_sub_efficientInformationMatrix_eq_gram, h, sub_self,
        Matrix.zero_apply]
    rw [← efficientScore_eq_self_iff, efficientScore_eq_sub_starProjection, sub_eq_self]
    simpa [Matrix.gram_apply] using hzero
  · ext i j
    simp only [efficientInformationMatrix_apply, informationMatrix_apply,
      (efficientScore_eq_self_iff N (ℓ i)).mpr (h i),
      (efficientScore_eq_self_iff N (ℓ j)).mpr (h j)]

end EfficientScore

/-! ### Score operators -/

section ScoreOperators

variable {X : Type*} [MeasurableSpace X]

/-- The tangent space of the range of a score operator {lean}`A` with closed range equals
{lean}`A.range`. -/
theorem tangentSpace_range_eq_range {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    {P : Measure X} (A : H →L[ℝ] Lp ℝ 2 P) (hA : IsClosed (A.range : Set (Lp ℝ 2 P))) :
    (tangentSpace P (Set.range A)).toSubmodule = A.range := by
  simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
    toSubmodule_tangentSpace_coe hA

/-- The orthogonal projection onto the tangent space of the range of a score operator {lean}`A` with
continuously invertible information operator $`A^\dagger A` is $`A (A^\dagger A)^{-1} A^\dagger`,
specializing {name}`ContinuousLinearMap.starProjection_range_eq`. -/
theorem starProjection_tangentSpace_range_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure X} (A : H →L[ℝ] Lp ℝ 2 P)
    (hA : IsUnit (ContinuousLinearMap.adjoint A ∘L A)) :
    (tangentSpace P (Set.range A)).toSubmodule.starProjection =
      A ∘L Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L ContinuousLinearMap.adjoint A := by
  have hclosed : IsClosed (A.range : Set (Lp ℝ 2 P)) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      ContinuousLinearMap.isClosed_range_of_isUnit_adjoint_comp hA
  let := ContinuousLinearMap.hasOrthogonalProjection_range_of_isUnit_adjoint_comp hA
  rw [← ContinuousLinearMap.gramLeftInverse_def A,
    ← ContinuousLinearMap.starProjection_range_eq hA]
  -- `Submodule.HasOrthogonalProjection` is a `Prop`, so `simp_rw` unifies the projection instances.
  simp_rw [tangentSpace_range_eq_range A hclosed]

end ScoreOperators

end MeasureTheory.Measure
