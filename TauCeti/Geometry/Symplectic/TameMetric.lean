/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Geometry.Symplectic.AlmostComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# The metric of a tame pair

A symplectic form $`\omega` taming an almost complex structure $`J` need not be $`J`-invariant, so
the bilinear form $`\omega(v, J w)` from {module}`TauCeti.Geometry.Symplectic.AlmostComplex` is in
general not symmetric. Its symmetric part, however, always is a metric:
$`g_s(v, w) = \omega(v, J w) + \omega(w, J v)` is symmetric, automatically $`J`-invariant, and --
under taming alone -- positive definite. This is the standard "every tame $`J` carries a
$`J`-invariant metric" construction (McDuff--Salamon, *J-holomorphic Curves and Symplectic
Topology*, Section 2.5), the first step of the proof that the space of tame almost complex
structures is contractible, recorded here at the pointwise linear-algebra level.

Tame and compatible are kept as separate named hypotheses, so this file builds the metric from the
strictly weaker {name (full := TauCeti.SymplecticForm.Tames)}`SymplecticForm.Tames` predicate,
paralleling the compatible construction
{name (scope := "TauCeti.Geometry.Symplectic.CompatibleMetric")}`TauCeti.SymplecticForm.Compatible.innerProductCore`
rather than reusing it. When $`\omega` is in fact compatible, the symmetric part is just twice the
asymmetric metric $`\omega(\cdot, J \cdot)`, which is recorded as the bridge
{forward (full := TauCeti.SymplecticForm.Compatible.symmetrizedBilinForm_apply)}`SymplecticForm.Compatible.symmetrizedBilinForm_apply`.

On a finite-dimensional space the normalized metric $`g = g_s / 2` represents $`\omega` by a linear
operator, the *gradient operator* $`A` with $`g(A u, v) = \omega(u, v)`. It turns the weak
differential $`\int \omega(\gamma' - X_H, \xi) \, dt` of the action functional into the $`L^2`
pairing of $`\xi` with the gradient $`A (\gamma' - X_H)`. For a compatible pair $`A = J`, and
conversely $`A = J` forces compatibility; the defect $`A - J` is measured by the failure
$`\omega(u, v) - \omega(J u, J v)` of $`J`-invariance. Tame pairs need not be compatible
({name}`TauCeti.SymplecticForm.exists_tames_not_compatible`), so in general $`A \ne J`.

## Main declarations

* {forward}`TauCeti.SymplecticForm.symmetrizedBilinForm`: the symmetric part
  $`g_s(v, w) = \omega(v, J w) + \omega(w, J v)` of the metric of $`(\omega, J)`.
* {forward}`TauCeti.SymplecticForm.symmetrizedBilinForm_isSymm`: $`g_s` is symmetric, for any $`J`.
* {forward}`TauCeti.SymplecticForm.symmetrizedBilinForm_invariant`: $`g_s(J v, J w) = g_s(v, w)`,
  for any taming-or-not $`\omega`; the symmetric part is always $`J`-invariant.
* {forward}`TauCeti.SymplecticForm.Tames.symmetrizedBilinForm_posDef`: under taming, $`g_s` is
  positive definite.
* {forward}`TauCeti.SymplecticForm.Tames.innerProductCore`: the symmetric part of the metric of a
  tame pair as an {name}`InnerProductSpace.Core` over $`\mathbb{R}` on $`V`.
* {forward}`TauCeti.SymplecticForm.Tames.innerProductCore_inner_invariant`: the packaged inner
  product is $`J`-invariant, $`\langle J v, J w \rangle = \langle v, w \rangle`.
* {forward}`TauCeti.SymplecticForm.Tames.gradientOperator`: the operator $`A` with
  $`g_s(A u, v) = 2 \omega(u, v)`, characterized by
  {forward}`TauCeti.SymplecticForm.Tames.eq_gradientOperator_iff`.
* {forward}`TauCeti.SymplecticForm.Tames.gradientOperator_eq_iff`: $`A = J` exactly for compatible
  pairs, with the defect
  {forward}`TauCeti.SymplecticForm.Tames.symmetrizedBilinForm_gradientOperator_sub`.

The conventions follow McDuff--Salamon, _J-holomorphic Curves and Symplectic Topology_,
Sections 2.1 and 2.5.
-/

public section

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (ω : SymplecticForm V) (J : AlmostComplexStructure V)

/-- The symmetric part of the metric of $`(\omega, J)`:
$`g_s(v, w) = \omega(v, J w) + \omega(w, J v)`.

Unlike {name}`SymplecticForm.associatedBilinForm`, this is symmetric for every {lean}`J`, and
{lean}`J`-invariant; taming makes it positive definite, hence an inner product. -/
def symmetrizedBilinForm : LinearMap.BilinForm ℝ V :=
  ω.associatedBilinForm J + (ω.associatedBilinForm J).flip

@[simp]
lemma symmetrizedBilinForm_apply (v w : V) :
    ω.symmetrizedBilinForm J v w = ω v (J w) + ω w (J v) := by
  simp [symmetrizedBilinForm]

variable {ω J}

/-- The symmetric part of the metric is symmetric, for any almost complex structure. -/
lemma symmetrizedBilinForm_isSymm : (ω.symmetrizedBilinForm J).IsSymm :=
  ⟨fun v w => by simp only [symmetrizedBilinForm_apply]; ring⟩

/-- The symmetric part of the metric is {lean}`J`-invariant, for any symplectic form:
$`g_s(J v, J w) = g_s(v, w)`. This uses only $`J^2 = -1` and skew-symmetry of {lean}`ω`, not taming.
-/
lemma symmetrizedBilinForm_invariant (v w : V) :
    ω.symmetrizedBilinForm J (J v) (J w) = ω.symmetrizedBilinForm J v w := by
  have e₁ : ω (J v) (-w) = ω w (J v) := by rw [ω.apply_neg, ω.neg_eq]
  have e₂ : ω (J w) (-v) = ω v (J w) := by rw [ω.apply_neg, ω.neg_eq]
  rw [symmetrizedBilinForm_apply, symmetrizedBilinForm_apply,
    AlmostComplexStructure.apply_apply, AlmostComplexStructure.apply_apply, e₁, e₂, add_comm]

/-- The diagonal of the symmetric part is twice the symplectic diagonal:
$`g_s(v, v) = 2 \omega(v, Jv)`. -/
lemma symmetrizedBilinForm_apply_self (v : V) :
    ω.symmetrizedBilinForm J v v = 2 * ω v (J v) := by
  rw [symmetrizedBilinForm_apply, two_mul]

namespace Tames

/-- The symplectic diagonal $`\omega(v, J v)` is nonnegative under taming. -/
lemma symplecticForm_apply_apply_self_nonneg (h : ω.Tames J) (v : V) : 0 ≤ ω v (J v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (h v hv).le

/-- The diagonal of the symmetric part is positive on nonzero vectors. -/
lemma symmetrizedBilinForm_self_pos (h : ω.Tames J) {v : V} (hv : v ≠ 0) :
    0 < ω.symmetrizedBilinForm J v v := by
  rw [symmetrizedBilinForm_apply_self]
  have := h v hv
  linarith

/-- The diagonal of the symmetric part is nonnegative. -/
lemma symmetrizedBilinForm_self_nonneg (h : ω.Tames J) (v : V) :
    0 ≤ ω.symmetrizedBilinForm J v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (h.symmetrizedBilinForm_self_pos hv).le

/-- Under taming, the symmetric part of the metric is positive definite. -/
lemma symmetrizedBilinForm_posDef (h : ω.Tames J) :
    (ω.symmetrizedBilinForm J).toQuadraticMap.PosDef := fun v hv => by
  simpa [LinearMap.BilinMap.toQuadraticMap_apply] using h.symmetrizedBilinForm_self_pos hv

/-- The diagonal of the symmetric part detects zero vectors. -/
lemma symmetrizedBilinForm_self_eq_zero (h : ω.Tames J) {v : V} :
    ω.symmetrizedBilinForm J v v = 0 ↔ v = 0 := by
  refine ⟨fun hv => ?_, ?_⟩
  · by_contra hne
    exact (h.symmetrizedBilinForm_self_pos hne).ne' hv
  · rintro rfl
    simp

/-- The symmetric part of the metric of a tame pair is nondegenerate. -/
lemma symmetrizedBilinForm_nondegenerate (h : ω.Tames J) :
    (ω.symmetrizedBilinForm J).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    symmetrizedBilinForm_isSymm.isRefl).mpr ?_
  rw [LinearMap.separatingLeft_iff_linear_nontrivial]
  intro v hv
  refine h.symmetrizedBilinForm_self_eq_zero.mp ?_
  simpa using LinearMap.congr_fun hv v

/-- The symmetric part of the metric of a tame pair, packaged as an
{lean}`InnerProductSpace.Core ℝ V`.

The inner product is $`\langle v, w \rangle = \omega(v, J w) + \omega(w, J v)`, the symmetric part
of $`\omega(\cdot, J \cdot)`. -/
@[expose, implicit_reducible]
noncomputable def innerProductCore (h : ω.Tames J) : InnerProductSpace.Core ℝ V where
  inner v w := ω.symmetrizedBilinForm J v w
  conj_inner_symm v w := by
    simpa only [RCLike.conj_to_real] using symmetrizedBilinForm_isSymm.eq w v
  re_inner_nonneg v := by
    simpa using h.symmetrizedBilinForm_self_nonneg v
  add_left v w x := by
    simp only [map_add, LinearMap.add_apply]
  smul_left v w r := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RCLike.conj_to_real]
  definite v hv := h.symmetrizedBilinForm_self_eq_zero.mp hv

/-- The inner product from {name}`innerProductCore` is the symmetric part
$`\omega(v, J w) + \omega(w, J v)`. -/
@[simp]
lemma innerProductCore_inner (h : ω.Tames J) (v w : V) :
    @inner ℝ V h.innerProductCore.toInner v w = ω v (J w) + ω w (J v) :=
  -- `inner` for `innerProductCore` is the field `ω.symmetrizedBilinForm J v w` by construction.
  symmetrizedBilinForm_apply ω J v w

/-- The inner product from {name}`innerProductCore` is {lean}`J`-invariant:
$`\langle J v, J w \rangle = \langle v, w \rangle`.
-/
lemma innerProductCore_inner_invariant (h : ω.Tames J) (v w : V) :
    @inner ℝ V h.innerProductCore.toInner (J v) (J w)
      = @inner ℝ V h.innerProductCore.toInner v w :=
  -- `inner` for `innerProductCore` is the field `ω.symmetrizedBilinForm J · ·` by construction.
  symmetrizedBilinForm_invariant v w

end Tames

namespace Compatible

/-- When {lean}`ω` is compatible with {lean}`J`, its asymmetric metric $`\omega(\cdot, J \cdot)` is
already symmetric, so the symmetric part is just twice it: $`g_s(v, w) = 2 \omega(v, J w)`. -/
lemma symmetrizedBilinForm_apply (h : ω.Compatible J) (v w : V) :
    ω.symmetrizedBilinForm J v w = 2 * ω v (J w) := by
  rw [SymplecticForm.symmetrizedBilinForm_apply, ← h.associatedBilinForm_apply_swap v w, two_mul]

end Compatible

/-! ### The operator representing $`\omega` through the symmetric metric -/

section GradientOperator

variable [FiniteDimensional ℝ V]

namespace Tames

/-- The *gradient operator* of a tame pair $`(\omega, J)` on a finite-dimensional space: the linear
map $`A` with $`g(A u, v) = \omega(u, v)` for the normalized symmetric metric $`g = g_s / 2`, that
is $`g_s(A u, v) = 2 \omega(u, v)`
({forward}`TauCeti.SymplecticForm.Tames.symmetrizedBilinForm_gradientOperator`). It exists and is
unique because taming makes $`g_s` nondegenerate. This is the analogue, for the metric built from
$`(\omega, J)`, of the operator
{name (scope := "TauCeti.Geometry.Symplectic.PolarCompatible")}`TauCeti.SymplecticForm.innerOperator`
representing {lean}`ω` through an ambient inner product.

It is the operator through which $`g` turns the weak differential of the action functional into a
gradient: a first variation $`\int \omega(\gamma' - X_H, \xi) \, dt` is
$`\int g(\xi, A (\gamma' - X_H)) \, dt`. When {lean}`ω` is compatible with {lean}`J`, $`A = J`
({forward}`TauCeti.SymplecticForm.Compatible.gradientOperator_eq`), but for a merely tame {lean}`J`
it differs from {lean}`J` ({forward}`TauCeti.SymplecticForm.Tames.gradientOperator_eq_iff`). -/
noncomputable def gradientOperator (h : ω.Tames J) : V →ₗ[ℝ] V :=
  ((2 : ℝ) • ω.toBilinForm).symmCompOfNondegenerate (ω.symmetrizedBilinForm J)
    h.symmetrizedBilinForm_nondegenerate

/-- *The defining property of the gradient operator*: $`g_s(A u, v) = 2 \omega(u, v)`, so
$`g(A u, v) = \omega(u, v)` for $`g = g_s / 2`. -/
@[simp high]
theorem symmetrizedBilinForm_gradientOperator (h : ω.Tames J) (u v : V) :
    ω.symmetrizedBilinForm J (h.gradientOperator u) v = 2 * ω u v := by
  simp [gradientOperator]

/-- The gradient operator in the second slot of the symmetric metric:
$`g_s(u, A v) = 2 \omega(v, u)`. -/
@[simp high]
theorem symmetrizedBilinForm_gradientOperator_right (h : ω.Tames J) (u v : V) :
    ω.symmetrizedBilinForm J u (h.gradientOperator v) = 2 * ω v u := by
  rw [← h.symmetrizedBilinForm_gradientOperator, symmetrizedBilinForm_apply,
    symmetrizedBilinForm_apply, add_comm]

/-- The gradient operator is skew-adjoint for the symmetric metric: $`g_s(A u, u) = 0`. -/
theorem symmetrizedBilinForm_gradientOperator_self (h : ω.Tames J) (u : V) :
    ω.symmetrizedBilinForm J (h.gradientOperator u) u = 0 := by
  simp

/-- *Uniqueness of the gradient operator.* A linear map {lean}`A` with
$`g_s(A u, v) = 2 \omega(u, v)` for all $`u` and $`v` is the gradient operator. -/
theorem eq_gradientOperator_iff (h : ω.Tames J) {A : V →ₗ[ℝ] V} :
    A = h.gradientOperator ↔ ∀ u v, ω.symmetrizedBilinForm J (A u) v = 2 * ω u v := by
  refine ⟨fun hA u v ↦ hA ▸ h.symmetrizedBilinForm_gradientOperator u v, fun hA ↦ ?_⟩
  refine LinearMap.ext fun u ↦ sub_eq_zero.1 <|
    h.symmetrizedBilinForm_nondegenerate.1 _ fun v ↦ ?_
  rw [map_sub, LinearMap.sub_apply, hA, h.symmetrizedBilinForm_gradientOperator, sub_self]

/-- The gradient operator is injective, since {lean}`ω` is nondegenerate. -/
theorem gradientOperator_injective (h : ω.Tames J) : Function.Injective h.gradientOperator := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ω.separatingLeft u fun v ↦ ?_
  have hv := h.symmetrizedBilinForm_gradientOperator u v
  rw [hu, map_zero, LinearMap.zero_apply] at hv
  linarith

/-- *The defect of the gradient operator from {lean}`J`.* It measures the failure of
{lean}`J`-invariance: $`g_s((A - J) u, v) = \omega(u, v) - \omega(J u, J v)`. -/
theorem symmetrizedBilinForm_gradientOperator_sub (h : ω.Tames J) (u v : V) :
    ω.symmetrizedBilinForm J (h.gradientOperator u - J u) v = ω u v - ω (J u) (J v) := by
  -- `ω(v, J (J u)) = ω(v, -u) = ω(u, v)`, by skew-symmetry.
  rw [map_sub, LinearMap.sub_apply, h.symmetrizedBilinForm_gradientOperator,
    symmetrizedBilinForm_apply, AlmostComplexStructure.apply_apply, ω.apply_neg, ω.neg_eq]
  ring

/-- *The gradient operator is {lean}`J` exactly for compatible pairs.* For a tame pair, $`A = J` if
and only if {lean}`ω` is compatible with {lean}`J`. So for a tame {lean}`J` that is not compatible,
the gradient of the action is not $`J (\gamma' - X_H)`. -/
theorem gradientOperator_eq_iff (h : ω.Tames J) :
    h.gradientOperator = J.toLinearMap ↔ ω.Compatible J := by
  refine ⟨fun hA ↦ Compatible.of_tames ((ω.invariant_iff J).2 fun u v ↦ ?_) h, fun hc ↦ ?_⟩
  · have := h.symmetrizedBilinForm_gradientOperator_sub u v
    rw [hA] at this
    simp only [sub_self, map_zero, LinearMap.zero_apply] at this
    linarith
  · refine LinearMap.ext fun u ↦ (sub_eq_zero.1 <|
      h.symmetrizedBilinForm_nondegenerate.1 _ fun v ↦ ?_)
    rw [h.symmetrizedBilinForm_gradientOperator_sub, hc.invariant_apply, sub_self]

end Tames

/-- For a compatible pair, the gradient operator is {lean}`J`: the metric is
$`g = \omega(\cdot, J \cdot)`, and $`g(J u, v) = \omega(J u, J v) = \omega(u, v)`. -/
@[simp]
theorem Compatible.gradientOperator_eq (h : ω.Compatible J) :
    h.tames.gradientOperator = J.toLinearMap :=
  h.tames.gradientOperator_eq_iff.2 h

end GradientOperator

end SymplecticForm

end TauCeti
