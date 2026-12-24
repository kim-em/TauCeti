/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
import scripts.DocRoles

set_option doc.verso true

/-!
# Minkowski spacetime

For a finite-dimensional real inner product space $`E`, Minkowski spacetime is
$`\mathbb{R} \times E`, viewed as a manifold modelled on itself, with the constant Lorentzian metric
$`-dt^2 + \langle dx, dx \rangle` given at every point by the Minkowski form
{name}`TauCeti.minkowskiForm` of $`E`. It is the flat model spacetime $`\mathbb{R}^{1,n}`,
$`n = \dim E`, of signature $`(n, 1)`, and it is time oriented by the constant timelike field
$`\partial_t = (1, 0)`.

For this time orientation a tangent vector $`(t, x)` is future-directed timelike exactly when
$`\|x\| < t`, and future-directed causal exactly when it is nonzero with $`\|x\| \le t`; the
past-directed vectors are those of the opposite orientation $`[-\partial_t]`. Minkowski space is
connected, so a timelike vector field defines the orientation $`[\partial_t]` as soon as its time
component is positive at one point, and every time orientation is $`[\partial_t]` or
$`[-\partial_t]`.

## Main definitions

* {forward}`TauCeti.Manifold.minkowskiMetric` for $`E` and $`k`: the Minkowski metric on
  $`\mathbb{R} \times E`, a Lorentzian metric of every class $`C^k`.
* {forward}`TauCeti.Manifold.minkowskiTimeOrientation` for $`E` and $`k`: its time orientation
  $`[\partial_t]`.

## Main results

* {forward}`TauCeti.Manifold.toBilinForm_minkowskiMetric`: at every point the metric is the
  Minkowski form, and {forward}`TauCeti.Manifold.signature_minkowskiMetric`: its signature is
  $`(\dim E, 1)`.
* {forward}`TauCeti.Manifold.isFutureTimelike_minkowskiTimeOrientation_iff` and
  {forward}`TauCeti.Manifold.isFutureCausal_minkowskiTimeOrientation_iff`: the future-directed
  timelike and causal vectors, with the past-directed versions
  {forward}`TauCeti.Manifold.isFutureTimelike_neg_minkowskiTimeOrientation_iff` and
  {forward}`TauCeti.Manifold.isFutureCausal_neg_minkowskiTimeOrientation_iff`.
* {forward}`TauCeti.Manifold.mk_eq_minkowskiTimeOrientation_iff`: a timelike vector field defines
  $`[\partial_t]` iff its time component is positive at one point, and
  {forward}`TauCeti.Manifold.mk_eq_neg_minkowskiTimeOrientation_iff`: it defines $`[-\partial_t]`
  iff its time component is negative there.

Minkowski space is time-orientable, so by
{name (full := TauCeti.Manifold.LorentzianMetric.TimeOrientation.eq_or_eq_neg)}`TimeOrientation.eq_or_eq_neg`
and
{name (full := TauCeti.Manifold.LorentzianMetric.TimeOrientation.card_eq_two)}`TimeOrientation.card_eq_two`
its time orientations are exactly $`[\partial_t]` and $`[-\partial_t]`; this and the causal
characters of $`(1, 1)` and $`(-1, 0)` in $`\mathbb{R}^{1+1}` are checked at the end of the file.

## References

* B. O'Neill, _Semi-Riemannian Geometry_, Academic Press, 1983, Chapter 5, the section on
  timecones.
* E. Minguzzi, _Lorentzian causality theory_, Living Rev. Relativ. *22* (2019), §1.3 and §1.7.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric LorentzianMetric.TimeOrientation

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The *Minkowski metric* on $`\mathbb{R} \times E`, for a finite-dimensional real inner product
space {lean}`E`: the constant Lorentzian metric $`-dt^2 + \langle dx, dx \rangle` whose value at
every point is the Lorentz form {name}`TauCeti.lorentzForm`, that is, the Minkowski form
{lean}`TauCeti.minkowskiForm E`. It has every regularity class $`C^k`; omitting {lean}`k` gives the
smooth metric. -/
def minkowskiMetric (k : ℕ∞ω := ∞) : LorentzianMetric 𝓘(ℝ, ℝ × E) (ℝ × E) k :=
  ⟨.const lorentzForm (toBilinForm_lorentzForm (E := E) ▸ isSymm_minkowskiForm)
      (toBilinForm_lorentzForm (E := E) ▸ nondegenerate_minkowskiForm),
    (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).2 fun x ↦ by
      rw [ContMDiffNondegenerateMetric.signature_const, toBilinForm_lorentzForm,
        sigNeg_minkowskiForm]⟩

variable {E} {k : ℕ∞ω}

/-- The Minkowski metric pairs tangent vectors $`(t, x)` and $`(s, y)` to
$`-ts + \langle x, y \rangle`. -/
@[simp]
theorem minkowskiMetric_apply (p : ℝ × E) (v w : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowskiMetric E k p v w = minkowskiForm E v w := by
  rw [← val_apply, minkowskiMetric, ContMDiffNondegenerateMetric.const_apply,
    ← toBilinForm_lorentzForm]
  -- The two sides are `lorentzForm v w`, read at `v w : TangentSpace 𝓘(ℝ, ℝ × E) p = ℝ × E`.
  exact (ContinuousLinearMap.toBilinForm_apply lorentzForm v w).symm

/-- At every point, the bilinear form of the Minkowski metric is the Minkowski form. -/
@[simp]
theorem toBilinForm_minkowskiMetric (p : ℝ × E) :
    (minkowskiMetric E k p).toBilinForm = minkowskiForm E :=
  LinearMap.ext₂ fun v w ↦
    (ContinuousLinearMap.toBilinForm_apply _ v w).trans (minkowskiMetric_apply p v w)

/-- The Minkowski metric on $`\mathbb{R} \times E` has signature $`(\dim E, 1)` at every point. -/
@[simp]
theorem signature_minkowskiMetric (p : ℝ × E) :
    (minkowskiMetric E k).val.signature p = (Module.finrank ℝ E, 1) := by
  rw [minkowskiMetric, ContMDiffNondegenerateMetric.signature_const, toBilinForm_lorentzForm,
    sigPos_minkowskiForm, sigNeg_minkowskiForm]

/-- A tangent vector $`(t, x)` of Minkowski space is timelike exactly when $`\|x\|^2 < t^2`. -/
theorem isTimelike_minkowskiMetric_iff {p : ℝ × E} (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiMetric E k p).toBilinForm.IsTimelike v ↔ ‖v.2‖ ^ 2 < v.1 ^ 2 :=
  (congrArg (·.IsTimelike v) (toBilinForm_minkowskiMetric p)).to_iff.trans
    (Prod.isTimelike_minkowskiForm_iff v)

/-- A tangent vector $`(t, x)` of Minkowski space is causal exactly when it is nonzero and
$`\|x\| \le |t|`. -/
theorem isCausal_minkowskiMetric_iff {p : ℝ × E} (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiMetric E k p).toBilinForm.IsCausal v ↔ ‖v.2‖ ≤ |v.1| ∧ v ≠ 0 :=
  (congrArg (·.IsCausal v) (toBilinForm_minkowskiMetric p)).to_iff.trans
    (Prod.isCausal_minkowskiForm_iff v)

/-- The time direction $`\partial_t = (1, 0)` is timelike for the Minkowski metric at every point.
-/
theorem isTimelike_minkowskiMetric_one_zero (p : ℝ × E) :
    (minkowskiMetric E k p).toBilinForm.IsTimelike ((1, 0) : ℝ × E) :=
  (isTimelike_minkowskiMetric_iff (p := p) (1, 0)).2 (by norm_num)

variable (E k) in
/-- The time orientation $`[\partial_t]` of Minkowski space: the class of the constant timelike
vector field $`\partial_t = (1, 0)`. -/
def minkowskiTimeOrientation : (minkowskiMetric E k).TimeOrientation :=
  mk (.const _ (1, 0) isTimelike_minkowskiMetric_one_zero)

instance : Nonempty (minkowskiMetric E k).TimeOrientation :=
  ⟨minkowskiTimeOrientation E k⟩

/-- The pairing of a tangent vector with $`\partial_t` is minus its time component. -/
private theorem minkowskiMetric_apply_one_zero (p : ℝ × E) (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowskiMetric E k p v ((1, 0) : ℝ × E) = -v.1 :=
  -- `simp` does not see through `v : TangentSpace 𝓘(ℝ, ℝ × E) p` to the pair `ℝ × E`, so the
  -- computation is done for a pair `u` and then read at `v`.
  have key (u : ℝ × E) : minkowskiForm E u (1, 0) = -u.1 := by simp
  (minkowskiMetric_apply p v _).trans (key v)

/-- A tangent vector pairs negatively with $`\partial_t` exactly when its time component is
positive. -/
private theorem minkowskiMetric_apply_one_zero_neg_iff (p : ℝ × E)
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowskiMetric E k p v ((1, 0) : ℝ × E) < 0 ↔ 0 < v.1 := by
  rw [minkowskiMetric_apply_one_zero, neg_lt_zero]

/-- A timelike vector field on Minkowski space defines the time orientation $`[\partial_t]` iff its
time component is positive at some (equivalently, every) point. -/
theorem mk_eq_minkowskiTimeOrientation_iff (T : (minkowskiMetric E k).TimelikeVectorField)
    (p : ℝ × E) : mk T = minkowskiTimeOrientation E k ↔ 0 < (T p).1 := by
  rw [minkowskiTimeOrientation, mk_eq_mk_iff_apply_neg p, TimelikeVectorField.const_apply,
    minkowskiMetric_apply_one_zero_neg_iff]

/-- A timelike vector field on Minkowski space defines the time orientation $`[-\partial_t]` iff its
time component is negative at some (equivalently, every) point. -/
theorem mk_eq_neg_minkowskiTimeOrientation_iff (T : (minkowskiMetric E k).TimelikeVectorField)
    (p : ℝ × E) : mk T = -minkowskiTimeOrientation E k ↔ (T p).1 < 0 := by
  rw [← neg_eq_iff_eq_neg, neg_mk, mk_eq_minkowskiTimeOrientation_iff _ p,
    TimelikeVectorField.neg_apply]
  exact neg_pos

/-- *Future-directed timelike vectors of Minkowski space.* A tangent vector $`(t, x)` is
future-directed timelike for $`[\partial_t]` exactly when $`\|x\| < t`. -/
theorem isFutureTimelike_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiTimeOrientation E k).IsFutureTimelike v ↔ ‖v.2‖ < v.1 := by
  rw [minkowskiTimeOrientation, isFutureTimelike_mk_iff, TimelikeVectorField.const_apply,
    minkowskiMetric_apply_one_zero_neg_iff, toBilinForm_minkowskiMetric]
  exact Prod.isTimelike_minkowskiForm_and_fst_pos_iff v

/-- *Future-directed causal vectors of Minkowski space.* A tangent vector $`(t, x)` is
future-directed causal for $`[\partial_t]` exactly when it is nonzero and $`\|x\| \le t`. -/
theorem isFutureCausal_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiTimeOrientation E k).IsFutureCausal v ↔ ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := by
  rw [minkowskiTimeOrientation, isFutureCausal_mk_iff, TimelikeVectorField.const_apply,
    minkowskiMetric_apply_one_zero_neg_iff, toBilinForm_minkowskiMetric]
  exact Prod.isCausal_minkowskiForm_and_fst_pos_iff v

/-- *Past-directed timelike vectors of Minkowski space.* A tangent vector $`(t, x)` is
future-directed timelike for $`[-\partial_t]` exactly when $`\|x\| < -t`. -/
theorem isFutureTimelike_neg_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (-minkowskiTimeOrientation E k).IsFutureTimelike v ↔ ‖v.2‖ < -v.1 := by
  -- As in `minkowskiMetric_apply_one_zero`, `simp` runs on a pair `u : ℝ × E`, read at `v`.
  have key (u : ℝ × E) : ‖(-u).2‖ < (-u).1 ↔ ‖u.2‖ < -u.1 := by simp
  exact (isFutureTimelike_neg_iff.trans (isFutureTimelike_minkowskiTimeOrientation_iff _)).trans
    (key v)

/-- *Past-directed causal vectors of Minkowski space.* A tangent vector $`(t, x)` is
future-directed causal for $`[-\partial_t]` exactly when it is nonzero and $`\|x\| \le -t`. -/
theorem isFutureCausal_neg_minkowskiTimeOrientation_iff {p : ℝ × E}
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (-minkowskiTimeOrientation E k).IsFutureCausal v ↔ ‖v.2‖ ≤ -v.1 ∧ v ≠ 0 := by
  -- As in `minkowskiMetric_apply_one_zero`, `simp` runs on a pair `u : ℝ × E`, read at `v`.
  have key (u : ℝ × E) : ‖(-u).2‖ ≤ (-u).1 ∧ -u ≠ 0 ↔ ‖u.2‖ ≤ -u.1 ∧ u ≠ 0 := by simp
  exact (isFutureCausal_neg_iff.trans (isFutureCausal_minkowskiTimeOrientation_iff _)).trans
    (key v)

/-! ### Checks in $`\mathbb{R}^{1+1}` -/

/-- In `ℝ^{1+1}`, the vector `(1, 1)` is future-directed causal for `[∂_t]`, and it is null. -/
example (p : ℝ × ℝ) : (minkowskiTimeOrientation ℝ k).IsFutureCausal (x := p) (1, 1) ∧
    (minkowskiForm ℝ).IsNull ((1, 1) : ℝ × ℝ) :=
  have h : ((1, 1) : ℝ × ℝ) ≠ 0 := fun h ↦ one_ne_zero congr(Prod.fst $h)
  ⟨(isFutureCausal_minkowskiTimeOrientation_iff (p := p) (1, 1)).2 ⟨by norm_num, h⟩,
    (Prod.isNull_minkowskiForm_iff _).2 ⟨by norm_num, h⟩⟩

/-- In `ℝ^{1+1}`, the vector `(−1, 0)` is past-directed timelike: it is future-directed timelike
for `[−∂_t]`. -/
example (p : ℝ × ℝ) :
    (-minkowskiTimeOrientation ℝ k).IsFutureTimelike (x := p) (-1, 0) :=
  (isFutureTimelike_neg_minkowskiTimeOrientation_iff (p := p) (-1, 0)).2 (by norm_num)

/-- Every time orientation of Minkowski space `ℝ^{1+1}` is `[∂_t]` or `[−∂_t]`. -/
example (τ : (minkowskiMetric ℝ k).TimeOrientation) :
    τ = minkowskiTimeOrientation ℝ k ∨ τ = -minkowskiTimeOrientation ℝ k :=
  eq_or_eq_neg _ τ

/-- Minkowski space `ℝ^{1+1}` has exactly two time orientations. -/
example : Nat.card (minkowskiMetric ℝ k).TimeOrientation = 2 :=
  card_eq_two

end TauCeti.Manifold
