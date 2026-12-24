/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar and conjugation bounds for the continuous-functional-calculus square root

In a unital algebra with a continuous functional calculus for self-adjoint elements, the order
between a self-adjoint element $`a` and a scalar $`\operatorname{algebraMap}(\mathbb{R}, A, r)` is
read off the spectrum of $`a`. Since the real square root is monotone, the square root
{name}`CFC.sqrt` of $`a` then satisfies the same bound with $`\sqrt{r}` in place of $`r`:

* $`a \le r` gives $`\sqrt{a} \le \sqrt{r}`,
* $`r \le a` gives $`\sqrt{r} \le \sqrt{a}`.

These are the two scalar cases of the operator monotonicity of the square root
({name (scope := "Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order")}`CFC.monotone_sqrt`),
which Mathlib proves only in C⋆-algebras. The scalar cases need no C⋆-structure, so they apply, for
instance, to real matrices with the Loewner order, which are not a complex C⋆-algebra. They are the
estimates that keep a map built from square roots of congruences inside an order interval
$`[\alpha, \beta]` of scalars.

The square root is positively homogeneous, $`\sqrt{c \cdot a} = \sqrt{c} \cdot \sqrt{a}` for real
$`c \ge 0` ({forward}`CFC.sqrt_smul`); here nonnegative elements are closed under nonnegative real
scalars because $`c \cdot a` is computed by the functional calculus of $`a`
({forward}`CFC.smul_nonneg`), with no {name}`StarModule` hypothesis.

In a non-unital algebra with a continuous functional calculus, the square root also commutes with
passing to the opposite algebra $`A^{mop}`, which has the same order and the same squares, and
{name}`CFC.sqrt` of $`x` commutes with every element commuting with $`x`
({forward}`Commute.cfcSqrt`). In a unital algebra the same holds for $`\sqrt{1 - x}` and
$`\sqrt{1 - x^2}`.

For a strictly positive element $`c`, conjugation by the square root {name}`CFC.conjSqrt` of $`c` is
an order isomorphism with inverse $`\operatorname{conjSqrt}(c^{-1})`, where $`c^{-1}` is the
{name}`Ring.inverse` of $`c` ({forward}`CFC.conjSqrt_le_conjSqrt_iff`).
Consequently, conjugation by $`\sqrt{c}` or $`\sqrt{c^{-1}}` moves across $`\le` to its inverse on
the opposite side, and scalar bounds on $`\operatorname{conjSqrt}(c^{-1}, a)` are equivalent to
$`a \le r \cdot c` and $`r \cdot c \le a`.

## Main statements

* {forward}`CFC.sqrt_le_algebraMap`: if $`a \le \operatorname{algebraMap}(\mathbb{R}, A, r)`, then
  $`\operatorname{sqrt}(a) \le \operatorname{algebraMap}(\mathbb{R}, A, \sqrt{r})`.
* {forward}`CFC.algebraMap_le_sqrt`: if $`\operatorname{algebraMap}(\mathbb{R}, A, r) \le a`, then
  $`\operatorname{algebraMap}(\mathbb{R}, A, \sqrt{r}) \le \operatorname{sqrt}(a)`.
* {forward}`CFC.smul_nonneg`: $`0 \le c \cdot a` for real $`c \ge 0` and $`0 \le a`.
* {forward}`CFC.sqrt_smul`: $`\sqrt{c \cdot a} = \sqrt{c} \cdot \sqrt{a}` for real $`c \ge 0`.
* {forward}`CFC.unop_sqrt`, {forward}`CFC.op_sqrt`: the square root may be computed in $`A` or in
  $`A^{mop}`.
* {forward}`Commute.cfcSqrt`: {name}`CFC.sqrt` of $`x` commutes with every element commuting with
  $`x`.
* {forward}`CFC.isSelfAdjoint_conjSqrt`: conjugation by a square root preserves self-adjointness.
* {forward}`CFC.conjSqrt_algebraMap`:
  $`\operatorname{conjSqrt}(c, \operatorname{algebraMap}(\mathbb{R}, A, r)) = r \cdot c` for
  $`0 \le c`.
* {forward}`CFC.conjSqrt_le_conjSqrt_iff`: for strictly positive $`c`, {name}`CFC.conjSqrt` of $`c`
  reflects order.
* {forward}`CFC.conjSqrt_le_iff`, {forward}`CFC.le_conjSqrt_iff`,
  {forward}`CFC.conjSqrt_ringInverse_le_iff`, {forward}`CFC.le_conjSqrt_ringInverse_iff`: moving
  {name}`CFC.conjSqrt` of $`c` or $`\operatorname{conjSqrt}(c^{-1})` across $`\le`.
* {forward}`CFC.conjSqrt_ringInverse_le_algebraMap_iff`,
  {forward}`CFC.algebraMap_le_conjSqrt_ringInverse_iff`: scalar bounds on
  $`\operatorname{conjSqrt}(c^{-1}, a)` are equivalent to $`a \le r \cdot c` and $`r \cdot c \le a`.
* {forward}`CFC.isStrictlyPositive_conjSqrt_ringInverse`,
  {forward}`CFC.spectrum_conjSqrt_ringInverse_subset_Ioi`:
  $`\sqrt{a}^{-1} \cdot b \cdot \sqrt{a}^{-1}` is strictly positive, with spectrum in
  $`(0, \infty)`, for strictly positive $`a` and $`b`;
  {forward}`CFC.ringInverse_conjSqrt_ringInverse`: its inverse is
  $`\sqrt{a} \cdot b^{-1} \cdot \sqrt{a}`;
  {forward}`CFC.eq_of_spectrum_conjSqrt_ringInverse_subset_one`: if its spectrum is contained in
  $`\{1\}`, then $`a = b`.
-/

public section

open MulOpposite

section Commute

/-- The square root {lean}`CFC.sqrt x` commutes with every element that commutes with {lean}`x`. -/
protected theorem Commute.cfcSqrt {A : Type*} [PartialOrder A] [NonUnitalRing A]
    [TopologicalSpace A] [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
    [StarOrderedRing A] [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    [IsTopologicalRing A] [T2Space A] {x b : A} (h : Commute x b) :
    Commute (CFC.sqrt x) b :=
  h.cfcₙ_nnreal NNReal.sqrt

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [IsTopologicalRing A] [T2Space A]

/-- The square root $`\sqrt{1 - x}` commutes with every element that commutes with {lean}`x`. -/
theorem Commute.cfcSqrt_one_sub {x b : A} (h : Commute x b) : Commute (CFC.sqrt (1 - x)) b :=
  ((Commute.one_left b).sub_left h).cfcSqrt

/-- The square root $`\sqrt{1 - x^2}` commutes with every element that commutes with {lean}`x`. -/
theorem Commute.cfcSqrt_one_sub_mul_self {x b : A} (h : Commute x b) :
    Commute (CFC.sqrt (1 - x * x)) b :=
  (h.mul_left h).cfcSqrt_one_sub

end Commute

namespace CFC

section MulOpposite

variable {A : Type*} [PartialOrder A] [NonUnitalRing A] [TopologicalSpace A] [StarRing A]
  [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [StarOrderedRing A]
  [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonUnitalContinuousFunctionalCalculus ℝ Aᵐᵒᵖ IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A] [NonnegSpectrumClass ℝ Aᵐᵒᵖ] [IsSemitopologicalRing A] [T2Space A]

omit [NonnegSpectrumClass ℝ A] [NonnegSpectrumClass ℝ Aᵐᵒᵖ] in
/-- The square root in the opposite algebra $`A^{mop}` is the square root in {lean}`A`. -/
@[simp]
theorem unop_sqrt (a : Aᵐᵒᵖ) : unop (sqrt a) = sqrt (unop a) := by
  by_cases ha : 0 ≤ a
  · refine (sqrt_unique ?_ (unop_nonneg.mpr (sqrt_nonneg a))).symm
    rw [← unop_mul, sqrt_mul_sqrt_self a ha]
  · rw [sqrt_of_not_nonneg ha, sqrt_of_not_nonneg (unop_nonneg.not.mpr ha), unop_zero]

omit [NonnegSpectrumClass ℝ A] [NonnegSpectrumClass ℝ Aᵐᵒᵖ] in
/-- The square root in {lean}`A` is the square root in the opposite algebra $`A^{mop}`. -/
@[simp]
theorem op_sqrt (a : A) : op (sqrt a) = sqrt (op a) := by
  rw [← unop_inj, unop_sqrt, unop_op, unop_op]

end MulOpposite

section Smul

variable {A : Type*} [PartialOrder A] [NonUnitalRing A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
  [NonUnitalContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]

/-- Nonnegative elements are closed under multiplication by nonnegative real scalars. Unlike
{name}`smul_nonneg`, this needs no {lean}`StarModule ℝ A`, since $`c \cdot a` is computed by the
continuous functional calculus of {lean}`a`. -/
protected theorem smul_nonneg {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : 0 ≤ a) : 0 ≤ c • a := by
  rw [← cfcₙ_const_mul_id c a ha.isSelfAdjoint]
  exact cfcₙ_nonneg fun x hx ↦ mul_nonneg hc (quasispectrum_nonneg_of_nonneg a ha x hx)

/-- The square root is positively homogeneous: $`\sqrt{c \cdot a} = \sqrt{c} \cdot \sqrt{a}` for
every real $`c \ge 0`. No nonnegativity hypothesis on {lean}`a` is needed: for $`c > 0`, the element
$`c \cdot a` is nonnegative exactly when {lean}`a` is, and otherwise both sides are $`0`. -/
theorem sqrt_smul [IsSemitopologicalRing A] [T2Space A] {c : ℝ} (hc : 0 ≤ c) (a : A) :
    sqrt (c • a) = √c • sqrt a := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  by_cases ha : 0 ≤ a
  · refine sqrt_unique ?_ (CFC.smul_nonneg (Real.sqrt_nonneg c) (sqrt_nonneg a))
    rw [smul_mul_smul_comm, Real.mul_self_sqrt hc.le, sqrt_mul_sqrt_self a ha]
  · have hca : ¬0 ≤ c • a := fun h ↦ ha <| by
      simpa [smul_smul, hc.ne'] using CFC.smul_nonneg (_root_.inv_nonneg.2 hc.le) h
    rw [sqrt_of_not_nonneg ha, sqrt_of_not_nonneg hca, smul_zero]

end Smul

section Scalar

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [StarModule ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]
  [IsSemitopologicalRing A] [T2Space A]

/-- An element bounded above by the scalar {lean}`r` has square root bounded above by the scalar
$`\sqrt{r}`. No nonnegativity hypothesis is needed: the square root of an element that is not
nonnegative is $`0`. -/
theorem sqrt_le_algebraMap {a : A} {r : ℝ} (h : a ≤ algebraMap ℝ A r) :
    sqrt a ≤ algebraMap ℝ A √r := by
  by_cases ha : 0 ≤ a
  · rw [sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]
    exact cfc_le_algebraMap _ _ a fun x hx ↦
      Real.sqrt_le_sqrt ((le_algebraMap_iff_spectrum_le (ha := ha.isSelfAdjoint)).1 h x hx)
  · rw [sqrt_eq_cfc, cfc_apply_of_not_predicate a ha]
    exact algebraMap_nonneg A (Real.sqrt_nonneg r)

/-- An element bounded below by the scalar {lean}`r` has square root bounded below by the scalar
$`\sqrt{r}`. No nonnegativity hypothesis is needed: $`\sqrt{r} = 0` for $`r \le 0`. -/
theorem algebraMap_le_sqrt {a : A} {r : ℝ} (h : algebraMap ℝ A r ≤ a) :
    algebraMap ℝ A √r ≤ sqrt a := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Real.sqrt_eq_zero'.2 hr]
  have ha : 0 ≤ a := (algebraMap_nonneg A hr.le).trans h
  rw [sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]
  exact algebraMap_le_cfc _ _ a fun x hx ↦
    Real.sqrt_le_sqrt ((algebraMap_le_iff_le_spectrum (ha := ha.isSelfAdjoint)).1 h x hx)

end Scalar

section ConjSqrt

open scoped Ring

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Conjugation by a square root preserves self-adjointness. -/
theorem isSelfAdjoint_conjSqrt [SeparatelyContinuousMul A] {b : A} (c : A)
    (hb : IsSelfAdjoint b := by cfc_tac) : IsSelfAdjoint (conjSqrt c b) := by
  rw [conjSqrt_apply]
  exact hb.conjugate_self (sqrt_nonneg c).isSelfAdjoint

variable [NonnegSpectrumClass ℝ A] [IsSemitopologicalRing A] [T2Space A]

omit [NonnegSpectrumClass ℝ A] in
/-- For nonnegative {lean}`c`, conjugating a real scalar {lean}`algebraMap ℝ A r` by $`\sqrt{c}`
yields $`r \cdot c`. -/
theorem conjSqrt_algebraMap {c : A} {r : ℝ} (hc : 0 ≤ c := by cfc_tac) :
    conjSqrt c (algebraMap ℝ A r) = r • c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, conjSqrt_one c hc]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`c`, conjugation by $`\sqrt{c}` is order-reflecting as well as
monotone: $`\sqrt{c} \cdot a \cdot \sqrt{c} \le \sqrt{c} \cdot b \cdot \sqrt{c}` holds iff
$`a \le b`. -/
theorem conjSqrt_le_conjSqrt_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c a ≤ conjSqrt c b ↔ a ≤ b :=
  ⟨fun h ↦ by
    simpa only [conjSqrt_ringInverse_conjSqrt c _ hc] using conjSqrt_le_conjSqrt (c := c⁻¹ʳ) h,
   conjSqrt_le_conjSqrt⟩

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`c`, moving conjugation by $`\sqrt{c}` to the right turns it into
conjugation by $`\sqrt{c^{-1}}`: $`\sqrt{c} \cdot a \cdot \sqrt{c} \le b` iff
$`a \le \sqrt{c^{-1}} \cdot b \cdot \sqrt{c^{-1}}`. -/
theorem conjSqrt_le_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c a ≤ b ↔ a ≤ conjSqrt c⁻¹ʳ b := by
  rw [← conjSqrt_le_conjSqrt_iff hc.ringInverse, conjSqrt_ringInverse_conjSqrt c a hc]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`c`, moving conjugation by $`\sqrt{c^{-1}}` to the right turns it
into conjugation by $`\sqrt{c}`: $`\sqrt{c^{-1}} \cdot a \cdot \sqrt{c^{-1}} \le b` iff
$`a \le \sqrt{c} \cdot b \cdot \sqrt{c}`. -/
theorem conjSqrt_ringInverse_le_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c⁻¹ʳ a ≤ b ↔ a ≤ conjSqrt c b := by
  rw [← conjSqrt_le_conjSqrt_iff hc, conjSqrt_conjSqrt_ringInverse c a hc]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`c`, moving conjugation by $`\sqrt{c}` to the left turns it into
conjugation by $`\sqrt{c^{-1}}`: $`a \le \sqrt{c} \cdot b \cdot \sqrt{c}` iff
$`\sqrt{c^{-1}} \cdot a \cdot \sqrt{c^{-1}} \le b`. -/
theorem le_conjSqrt_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    a ≤ conjSqrt c b ↔ conjSqrt c⁻¹ʳ a ≤ b :=
  (conjSqrt_ringInverse_le_iff hc).symm

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`c`, moving conjugation by $`\sqrt{c^{-1}}` to the left turns it
into conjugation by $`\sqrt{c}`: $`a \le \sqrt{c^{-1}} \cdot b \cdot \sqrt{c^{-1}}` iff
$`\sqrt{c} \cdot a \cdot \sqrt{c} \le b`. -/
theorem le_conjSqrt_ringInverse_iff {c a b : A} (hc : IsStrictlyPositive c := by cfc_tac) :
    a ≤ conjSqrt c⁻¹ʳ b ↔ conjSqrt c a ≤ b :=
  (conjSqrt_le_iff hc).symm

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`c`, conjugating {lean}`a` by $`\sqrt{c^{-1}}` is bounded above by
the real scalar {lean}`r` iff $`a \le r \cdot c`. -/
theorem conjSqrt_ringInverse_le_algebraMap_iff {c a : A} {r : ℝ}
    (hc : IsStrictlyPositive c := by cfc_tac) :
    conjSqrt c⁻¹ʳ a ≤ algebraMap ℝ A r ↔ a ≤ r • c := by
  rw [conjSqrt_ringInverse_le_iff hc, conjSqrt_algebraMap hc.nonneg]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`c`, conjugating {lean}`a` by $`\sqrt{c^{-1}}` is bounded below by
the real scalar {lean}`r` iff $`r \cdot c \le a`. -/
theorem algebraMap_le_conjSqrt_ringInverse_iff {c a : A} {r : ℝ}
    (hc : IsStrictlyPositive c := by cfc_tac) :
    algebraMap ℝ A r ≤ conjSqrt c⁻¹ʳ a ↔ r • c ≤ a := by
  rw [le_conjSqrt_ringInverse_iff hc, conjSqrt_algebraMap hc.nonneg]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`a` and {lean}`b`, the congruence
$`\sqrt{a}^{-1} \cdot b \cdot \sqrt{a}^{-1}` is strictly positive. -/
theorem isStrictlyPositive_conjSqrt_ringInverse {a b : A}
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    IsStrictlyPositive (conjSqrt a⁻¹ʳ b) :=
  (isStrictlyPositive_conjSqrt_iff _ _ ha.ringInverse).2 hb

/-- The spectrum of $`\sqrt{a}^{-1} \cdot b \cdot \sqrt{a}^{-1}` lies in $`(0, \infty)` for strictly
positive {lean}`a` and {lean}`b`. -/
theorem spectrum_conjSqrt_ringInverse_subset_Ioi {a b : A} (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ Set.Ioi 0 :=
  fun _ ↦ (isStrictlyPositive_conjSqrt_ringInverse ha hb).spectrum_pos

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`a`, the inverse of $`\sqrt{a}^{-1} \cdot b \cdot \sqrt{a}^{-1}` is
$`\sqrt{a} \cdot b^{-1} \cdot \sqrt{a}`. -/
theorem ringInverse_conjSqrt_ringInverse {a : A} (b : A)
    (ha : IsStrictlyPositive a := by cfc_tac) : (conjSqrt a⁻¹ʳ b)⁻¹ʳ = conjSqrt a b⁻¹ʳ := by
  rw [ringInverse_conjSqrt _ _ ha.ringInverse, Ring.inverse_inverse ha.isUnit]

omit [NonnegSpectrumClass ℝ A] in
/-- For strictly positive {lean}`a` and self-adjoint {lean}`b`, if the spectrum of
$`\sqrt{a}^{-1} \cdot b \cdot \sqrt{a}^{-1}` is contained in $`\{1\}`, then $`a = b`. -/
theorem eq_of_spectrum_conjSqrt_ringInverse_subset_one {a b : A}
    (h : spectrum ℝ (conjSqrt a⁻¹ʳ b) ⊆ {1}) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsSelfAdjoint b := by cfc_tac) : a = b := by
  rw [← conjSqrt_conjSqrt_ringInverse a b ha,
    eq_one_of_spectrum_subset_one _ h (isSelfAdjoint_conjSqrt a⁻¹ʳ hb),
    conjSqrt_one a ha.nonneg]

end ConjSqrt

end CFC
