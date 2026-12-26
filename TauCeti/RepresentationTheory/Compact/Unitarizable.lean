/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Averaging
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.InvariantForm
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.RepresentationTheory.Compact.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Weyl's unitarian trick

Averaging the inner product of a Hilbert space over a compact group turns it into a $`G`-invariant
inner product. This file carries out that averaging for a continuous representation $`\pi` of a
compact group. Rather than producing a second {name}`InnerProductSpace` structure on $`V` — which
would not make the given $`\pi` unitary for the fixed instance Lean already has — the averaged form
is represented by its Gram operator

$`\operatorname{gramOperator}(\pi, h\pi) = \int (\pi(g))^\dagger \circ \pi(g) \, \partial(\operatorname{haarProb}(G))`,

a positive-definite self-adjoint operator satisfying
$`\langle v, S w\rangle = \int \langle \pi(g) v, \pi(g) w\rangle \, dg`. Invariance of the averaged
form is then the operator identity $`(\pi(g))^\dagger \circ S \circ \pi(g) = S`.

## Main definitions

* {forward}`ContRepresentation.gramOperator`: the Gram operator of the Haar-averaged inner product.

## Main statements

* {forward}`ContRepresentation.inner_gramOperator`: the defining property
  $`\langle v, S w\rangle = \int \langle \pi(g) v, \pi(g) w\rangle \, dg`.
* {forward}`ContRepresentation.isSelfAdjoint_gramOperator` and
  {forward}`ContRepresentation.isPositive_gramOperator`: the Gram operator is self-adjoint and
  positive.
* {forward}`ContRepresentation.re_inner_gramOperator_self_pos`: it is positive _definite_; the
  stronger quantitative bound is
  {forward}`ContRepresentation.exists_pos_mul_norm_sq_le_re_inner_gramOperator`,
  which bounds the averaged form below by a positive multiple of the original norm square.
* {forward}`ContRepresentation.inner_gramOperator_map_map`: the averaged form is $`G`-invariant,
  and {forward}`ContRepresentation.adjoint_comp_gramOperator_comp` is its operator form.
* {forward}`ContRepresentation.isUnitarizable`: the existence of an invariant positive-definite
  self-adjoint operator.
* {forward}`ContRepresentation.gramOperator_eq_one`: for an already unitary representation the
  averaging changes nothing.
* {forward}`ContRepresentation.exists_isSymm_bilinForm_invariant`: a finite-dimensional real
  representation on a normed space, with no inner product given, preserves a symmetric
  positive-definite bilinear form.

This is the compact-group replacement for the invertibility of $`|G|` in Maschke's theorem. The
invariant-complement and complete-reducibility results of
{module -checked}`TauCeti.RepresentationTheory.Continuous.InvariantComplement` take
{name (full := ContRepresentation.IsUnitary)}`IsUnitary` as a hypothesis; this file does not
discharge that hypothesis, but the invariant form built here is the input a unitarization
construction needs. {module -checked}`TauCeti.RepresentationTheory.Compact.UnitaryModel` carries
that construction out in finite dimensions, conjugating $`\pi` into a representation that is unitary
for the inner product $`V` was given.

The mathematical development follows Daniel Bump, _Lie Groups_, second edition, Chapter 2.
-/

public section

open MeasureTheory RCLike TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

section NormedField

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Group G] [TopologicalSpace G]
  [CompactSpace G] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The action operators of a continuous representation of a compact group are uniformly
bounded below: there is a $`c > 0` with $`c \|v\| \le \|\pi(g) v\|` for every $`g` and $`v`.

The bound comes from applying the inverse operator $`\pi g^{-1}`, whose norm is bounded uniformly in
$`g` because {lean}`G` is compact and {lean}`π` is continuous. Only the seminormed-space structure
is involved, so this is stated before the inner product enters. -/
theorem exists_pos_mul_norm_le_norm_map (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (v : V), c * ‖v‖ ≤ ‖π g v‖ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun g : G ↦ π g)
    hπ.continuousOn
  set M' := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M'⁻¹, inv_pos.mpr hM'pos, fun g v ↦ ?_⟩
  have hcancel : π g⁻¹ (π g v) = v := Representation.inv_self_apply π.toRepresentation g v
  have hstep : ‖v‖ ≤ M' * ‖π g v‖ :=
    calc ‖v‖ = ‖π g⁻¹ (π g v)‖ := by rw [hcancel]
      _ ≤ ‖π g⁻¹‖ * ‖π g v‖ := (π g⁻¹).le_opNorm _
      _ ≤ M' * ‖π g v‖ :=
        mul_le_mul_of_nonneg_right ((hM g⁻¹ (Set.mem_univ _)).trans (le_max_left _ _))
          (norm_nonneg _)
  rw [inv_mul_le_iff₀ hM'pos]
  exact hstep

end NormedField

section Gram

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

include hπ

/-- The family $`g \mapsto (\pi(g))^\dagger \circ \pi(g)` of positive operators, as a continuous map
on the group.

This is the integrand of the unitarian trick: its value at $`g` is the Gram operator of the
pulled-back form $`(v, w) \mapsto \langle \pi(g) v, \pi(g) w\rangle`. -/
private noncomputable def gramFamily : C(G, V →L[𝕜] V) where
  toFun g := (ContinuousLinearMap.adjoint (π g)).comp (π g)
  continuous_toFun :=
    (ContinuousLinearMap.compL 𝕜 V V V).continuous₂.comp
      (hπ.clm_adjoint.prodMk hπ)

/-- The Gram operator of the Haar-averaged inner product
$`\langle v, w\rangle_G = \int \langle \pi(g) v, \pi(g) w\rangle \, \partial(\operatorname{haarProb}(G))`
of a continuous representation of a compact group.

The averaged form is recorded through this operator rather than as a second
{name}`InnerProductSpace` structure: Lean fixes one inner product on {lean}`V`, and it is the
operator identity
$`(\pi(g))^\dagger \circ \operatorname{gramOperator}(\pi, h\pi) \circ \pi(g) = \operatorname{gramOperator}(\pi, h\pi)`
that expresses {lean}`G`-invariance of the averaged form. The real scalar action needed for
integration is the canonical restriction of the {lean}`𝕜`-action, so no additional scalar structure
on {lean}`V` is required. -/
noncomputable def gramOperator : V →L[𝕜] V :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 V
  letI := IsScalarTower.restrictScalars ℝ 𝕜 V
  haarAverage G (𝕜 := 𝕜) (gramFamily π hπ)

/-- The defining property of the Gram operator: it represents the Haar-averaged inner product. -/
theorem inner_gramOperator (v w : V) :
    ⟪v, gramOperator π hπ w⟫_𝕜 = ∫ g, ⟪π g v, π g w⟫_𝕜 ∂haarProb G := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let := IsScalarTower.restrictScalars ℝ 𝕜 V
  have h := ((innerSL 𝕜 v).comp (ContinuousLinearMap.apply 𝕜 V w)).haarAverage_comp_comm
    (G := G) (gramFamily π hπ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
  rw [gramOperator, ← innerSL_apply_apply, ← h, haarAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [ContinuousMap.comp_apply]
  dsimp [gramFamily]
  exact ContinuousLinearMap.adjoint_inner_right (π g) v (π g w)

/-- The Gram operator represents the Haar-averaged inner product, written on the left. -/
theorem inner_gramOperator_left (v w : V) :
    ⟪gramOperator π hπ v, w⟫_𝕜 = ∫ g, ⟪π g v, π g w⟫_𝕜 ∂haarProb G := by
  rw [← inner_conj_symm, inner_gramOperator, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ inner_conj_symm _ _)

/-- The averaged form is Hermitian: the Gram operator is symmetric. -/
theorem isSymmetric_gramOperator : (gramOperator π hπ : V →ₗ[𝕜] V).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_gramOperator_left, inner_gramOperator]

/-- The Gram operator of the averaged form is self-adjoint. -/
theorem isSelfAdjoint_gramOperator : IsSelfAdjoint (gramOperator π hπ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_gramOperator π hπ)

/-! ### Positive definiteness

Nondegeneracy of the averaged form is where compactness of $`G` enters a second time: the operator
norms $`\|\pi g\|` are uniformly bounded, so $`\|\pi g v\|` is bounded _below_ by a positive
multiple of $`\|v\|`, and the average of $`\|\pi g v\|^2` cannot collapse to zero. -/

/-- The averaged form evaluated on the diagonal is the average of $`\|\pi g v\|^2`. -/
theorem inner_gramOperator_self (v : V) :
    ⟪gramOperator π hπ v, v⟫_𝕜 = ((∫ g, ‖π g v‖ ^ 2 ∂haarProb G : ℝ) : 𝕜) := by
  rw [inner_gramOperator_left, ← integral_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp [inner_self_eq_norm_sq_to_K]

/-- The Gram operator of the averaged form is a positive operator. -/
theorem isPositive_gramOperator : (gramOperator π hπ).IsPositive := by
  refine ⟨isSymmetric_gramOperator π hπ, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_gramOperator_self, ofReal_re]
  exact integral_nonneg fun g ↦ by positivity

/-- The Haar-averaged form bounds the original norm square below by a fixed positive
multiple. In particular, its positivity is uniform over all vectors, even in infinite dimensions. -/
theorem exists_pos_mul_norm_sq_le_re_inner_gramOperator :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ re ⟪gramOperator π hπ v, v⟫_𝕜 := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_le_norm_map π hπ
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun v ↦ ?_⟩
  rw [inner_gramOperator_self, ofReal_re, ← mul_pow]
  have h := integral_mono (μ := haarProb G) (integrable_const ((c * ‖v‖) ^ 2))
    (((continuous_norm.comp (hπ.clm_apply continuous_const)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun g ↦ pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hbound g v) 2
  simpa using h

/-- *Positive definiteness of the averaged form.* For a nonzero vector the averaged norm square is
strictly positive; this is what makes
$`\langle v, w\rangle_G = \langle \operatorname{gramOperator}(\pi, h\pi)(v), w\rangle` an inner
product rather than merely a positive semidefinite form. -/
theorem re_inner_gramOperator_self_pos {v : V} (hv : v ≠ 0) :
    0 < re ⟪gramOperator π hπ v, v⟫_𝕜 := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_re_inner_gramOperator π hπ
  exact (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le (hbound v)

/-- The averaged form is nondegenerate, so the Gram operator is injective. -/
theorem gramOperator_injective : Function.Injective (gramOperator π hπ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have := re_inner_gramOperator_self_pos π hπ hne
  rw [hv, inner_zero_left, map_zero] at this
  exact lt_irrefl 0 this

/-! ### Invariance -/

/-- *The averaged form is {lean}`G`-invariant.* The original action preserves the averaged inner
product $`\langle v, w\rangle_G = \langle v, \operatorname{gramOperator}(\pi, h\pi)(w)\rangle`, even
when it does not preserve the given one. -/
@[simp]
theorem inner_gramOperator_map_map (g : G) (v w : V) :
    ⟪π g v, gramOperator π hπ (π g w)⟫_𝕜 = ⟪v, gramOperator π hπ w⟫_𝕜 := by
  rw [inner_gramOperator, inner_gramOperator]
  simpa only [map_mul, mul_apply_eq_comp] using
    integral_mul_right_eq_self (μ := haarProb G) (fun h ↦ ⟪π h v, π h w⟫_𝕜) g

/-- *The operator form of {lean}`G`-invariance of the averaged form:*
$`(\pi(g))^\dagger \circ S \circ \pi(g) = S`. -/
@[simp]
theorem adjoint_comp_gramOperator_comp (g : G) :
    (ContinuousLinearMap.adjoint (π g)).comp ((gramOperator π hπ).comp (π g)) =
      gramOperator π hπ := by
  ext w
  apply ext_inner_left 𝕜
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_gramOperator_map_map]

omit [MeasurableSpace G] [BorelSpace G] in
/-- *Weyl's unitarian trick.* Every continuous representation of a compact group on a Hilbert space
carries a {lean}`G`-invariant positive-definite Hermitian form, represented by a positive-definite
self-adjoint operator $`S` with $`(\pi(g))^\dagger \circ S \circ \pi(g) = S`.

This operator is the input to unitarization: retopologizing {lean}`V` by
$`\langle S \cdot, \cdot\rangle`, or conjugating {lean}`π` by $`S^{1 / 2}`, makes every $`\pi g`
unitary. Neither construction is carried out here, so this file does not itself produce an
{name}`IsUnitary` representation;
{name (scope := "TauCeti.RepresentationTheory.Compact.UnitaryModel")}`ContRepresentation.exists_isUnitary_congr`
does, for a finite-dimensional carrier. -/
theorem isUnitarizable :
    ∃ S : V →L[𝕜] V, IsSelfAdjoint S ∧ (∀ v : V, v ≠ 0 → 0 < re ⟪S v, v⟫_𝕜) ∧
      ∀ g : G, (ContinuousLinearMap.adjoint (π g)).comp (S.comp (π g)) = S := by
  borelize G
  exact ⟨gramOperator π hπ, isSelfAdjoint_gramOperator π hπ,
    fun _ hv ↦ re_inner_gramOperator_self_pos π hπ hv, adjoint_comp_gramOperator_comp π hπ⟩

/-- Averaging a form that is already invariant changes nothing: the Gram operator of a unitary
representation is the identity. -/
@[simp]
theorem gramOperator_eq_one (hunitary : ContRepresentation.IsUnitary π) :
    gramOperator π hπ = 1 := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let := IsScalarTower.restrictScalars ℝ 𝕜 V
  have hconst : gramFamily π hπ = ContinuousMap.const G 1 :=
    ContinuousMap.ext fun g ↦ hunitary.adjoint_comp_self g
  rw [gramOperator, hconst, haarAverage_const]

end Gram

/-- *An invariant inner product on a real representation.* A continuous representation of a
compact group on a finite-dimensional real normed space, which need not carry an inner product,
preserves a symmetric positive-definite bilinear form. -/
theorem exists_isSymm_bilinForm_invariant {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ B : LinearMap.BilinForm ℝ V, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      Representation.IsInvariantForm π.toRepresentation B := by
  borelize G
  let e := toEuclidean (E := V)
  let B₀ : V →L[ℝ] V →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap
  have hsymm : B₀.toBilinForm.IsSymm := by
    constructor
    intro v w
    simp only [B₀, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
    exact real_inner_comm _ _
  have hpos : B₀.toBilinForm.toQuadraticMap.PosDef := by
    intro v hv
    simp only [LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply, B₀, ContinuousLinearMap.bilinearComp_apply,
      innerSL_apply_apply]
    exact real_inner_self_pos.mpr (e.map_ne_zero_iff.mpr hv)
  refine ⟨(π.averageBilinearForm hπ B₀).toBilinForm,
    π.isSymm_averageBilinearForm hπ B₀ hsymm, ?_,
    π.isInvariantForm_averageBilinearForm hπ B₀⟩
  intro v hv
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using
    π.posDef_averageBilinearForm hπ B₀ hpos v hv

end ContRepresentation
