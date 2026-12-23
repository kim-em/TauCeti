/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import scripts.DocRoles

set_option doc.verso true

/-!
# Complements on Weierstrass curves

Facts about the invariants of an elliptic curve, complementing
{module}`Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass`:

* {forward}`WeierstrassCurve.a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero`: where $`2 = 0`,
  a curve with $`\Delta \ne 0` has $`a_1 \ne 0` or $`a_3 \ne 0`;
* {forward}`WeierstrassCurve.twoTorsionPolynomial_a`,
  {forward}`WeierstrassCurve.twoTorsionPolynomial_b`,
  {forward}`WeierstrassCurve.twoTorsionPolynomial_c` and
  {forward}`WeierstrassCurve.twoTorsionPolynomial_d`: the coefficients of the two-division cubic
  $`4x^3 + b_2x^2 + 2b_4x + b_6`, and
  {forward}`WeierstrassCurve.twoTorsionPolynomial_a_ne_zero`: its leading coefficient is nonzero
  away from characteristic $`2`;
* {forward}`WeierstrassCurve.twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero`: a curve with
  $`\Delta \ne 0` has a nonzero two-division cubic, in every characteristic, so that
  {forward}`WeierstrassCurve.mem_roots_twoTorsionPolynomial_iff` identifies its roots with its
  zeros;
* {forward}`WeierstrassCurve.Δ_eq_of_c₄_eq_of_c₆_eq`: two equations with the same $`c`-invariants
  have the same discriminant, wherever $`1728` is a regular element, by
  {name}`WeierstrassCurve.c_relation`;
* {forward}`WeierstrassCurve.Δ_eq_invOf_mul` and {forward}`WeierstrassCurve.adjoin_c₄_c₆_Δ_eq`: when
  $`1728` is invertible in the scalar ring, the discriminant is a polynomial in the two
  $`c`-invariants, so adjoining it does not enlarge their algebra;
* {forward}`WeierstrassCurve.Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero`: an equation with $`a_3 = a_4 = 0`
  has $`\Delta = -a_6 (b_2^3 + 432 a_6)`, the form in which a node at the origin is studied;
* {forward}`WeierstrassCurve.j_eq_1728_iff`: $`j = 1728 \leftrightarrow c_6 = 0`, the analogue for
  $`j = 1728` of Mathlib's {name}`WeierstrassCurve.j_eq_zero_iff`
  ($`j = 0 \leftrightarrow c_4 = 0`), together with its unreduced companion
  {forward}`WeierstrassCurve.j_eq_1728_iff'` mirroring {name}`WeierstrassCurve.j_eq_zero_iff'`;
* {forward}`WeierstrassCurve.baseChange_c₄_ne_zero` and
  {forward}`WeierstrassCurve.baseChange_c₆_ne_zero`: the two corollaries of those criteria that say
  $`j \ne 0` and $`j \ne 1728` survive base change along an injection, in the $`c_4`/$`c_6` form the
  automorphism criterion consumes.
* {forward}`WeierstrassCurve.baseChange_baseChange`: base change along a scalar tower
  $`R \to A \to B` is transitive.
* {forward}`WeierstrassCurve.algebraMap_Δ_of_baseChange_eq`,
  {forward}`WeierstrassCurve.algebraMap_c₄_of_baseChange_eq` and
  {forward}`WeierstrassCurve.algebraMap_c₆_of_baseChange_eq`: the invariants of an equation known to
  be a base change are the images of the original invariants.
* {forward}`WeierstrassCurve.cusp`: the cusp curve $`Y^2 = X^3`, its coefficient projections, and
  the point $`(1, 1)` on it ({forward}`WeierstrassCurve.equation_cusp_one_one`). It depends on
  nothing beyond a Weierstrass equation, and is the specialization target used to retract the
  universal ring onto $`\mathbb{Z}`.

The results on invariants are stated over a commutative ring, matching the generality of the
Mathlib results they complement; the cusp curve itself needs only a $`0` in its coefficient type.

Adapted from the FLT project
([ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT),
[FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean](https://github.com/ImperialCollegeLondon/FLT/blob/bc2fe8ff7396/FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean)
at commit bc2fe8ff7396 (FLT PR
#1088), Apache 2.0, by Kevin Buzzard and Claude). Every result here except the cusp curve,
{forward}`WeierstrassCurve.baseChange_baseChange`, {forward}`WeierstrassCurve.Δ_eq_invOf_mul`,
{forward}`WeierstrassCurve.adjoin_c₄_c₆_Δ_eq` and
{forward}`WeierstrassCurve.Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero` is adapted from that file. All adapted
results are generalised from FLT's field-level statements to a commutative ring: the two
$`j`-criteria, and the base-change pair
{forward (full := WeierstrassCurve.baseChange_c₄_ne_zero)}`baseChange_c₄_ne_zero` /
{forward (full := WeierstrassCurve.baseChange_c₆_ne_zero)}`baseChange_c₆_ne_zero`, which FLT states
only for a field extension.
-/

public section

namespace WeierstrassCurve

section Invariants

variable {R : Type*} [CommRing R]

/-- The discriminant is determined by the $`c`-invariants, wherever $`1728` can be cancelled:
{name}`WeierstrassCurve.c_relation` pins $`1728 \cdot \Delta` down to $`c_4^3 - c_6^2`. -/
theorem Δ_eq_of_c₄_eq_of_c₆_eq (h1728 : IsRegular (1728 : R)) {W W' : WeierstrassCurve R}
    (h₄ : W.c₄ = W'.c₄) (h₆ : W.c₆ = W'.c₆) : W.Δ = W'.Δ := by
  have h : (1728 : R) * W.Δ = 1728 * W'.Δ := by rw [c_relation, c_relation, h₄, h₆]
  exact h1728.left h

/-- If $`1728` is invertible in the scalar ring, the discriminant is the polynomial
$`(c_4^3 - c_6^2)/1728` in the two $`c`-invariants, including for singular equations. -/
theorem Δ_eq_invOf_mul {A : Type*} [CommRing A] [Algebra R A] [Invertible (1728 : R)]
    (W : WeierstrassCurve A) :
    W.Δ = algebraMap R A (⅟(1728 : R)) * (W.c₄ ^ 3 - W.c₆ ^ 2) := by
  have h := congrArg (algebraMap R A) (invOf_mul_self (1728 : R))
  simp only [map_mul, map_ofNat, map_one] at h
  linear_combination algebraMap R A (⅟(1728 : R)) * W.c_relation - W.Δ * h

/-- If $`1728` is invertible in the scalar ring, adjoining the discriminant adds nothing to
the algebra generated by the two $`c`-invariants. This holds for singular equations as well. -/
theorem adjoin_c₄_c₆_Δ_eq {A : Type*} [CommRing A] [Algebra R A]
    (W : WeierstrassCurve A) (h : IsUnit (1728 : R)) :
    Algebra.adjoin R {W.c₄, W.c₆, W.Δ} = Algebra.adjoin R {W.c₄, W.c₆} := by
  let := h.invertible
  have h₄ : W.c₄ ∈ Algebra.adjoin R {W.c₄, W.c₆} := Algebra.subset_adjoin (by simp)
  have h₆ : W.c₆ ∈ Algebra.adjoin R {W.c₄, W.c₆} := Algebra.subset_adjoin (by simp)
  have hΔ : W.Δ ∈ Algebra.adjoin R {W.c₄, W.c₆} := by
    rw [W.Δ_eq_invOf_mul (R := R)]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (pow_mem h₄ _) (pow_mem h₆ _))
  exact le_antisymm (Algebra.adjoin_le (by simp [Set.insert_subset_iff, h₄, h₆, hΔ]))
    (Algebra.adjoin_mono (by simp [Set.insert_subset_iff]))

/-- *The discriminant of an equation with $`a_3 = a_4 = 0`* is $`-a_6 (b_2^3 + 432 a_6)`: here
$`b_4 = 0`, $`b_6 = 4 a_6` and $`b_8 = b_2 a_6`. When the reduction is singular at the origin and
{name}`b₂` is a unit, the second factor is a unit, so {name}`a₆` and {name}`Δ` have the same
valuation. -/
theorem Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero {W : WeierstrassCurve R} (h₃ : W.a₃ = 0)
    (h₄ : W.a₄ = 0) : W.Δ = -W.a₆ * (W.b₂ ^ 3 + 432 * W.a₆) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₃, h₄]
  ring

variable (E : WeierstrassCurve R)

/-- Where $`2 = 0`, a curve with nonzero discriminant has $`a_1 \ne 0` or $`a_3 \ne 0`: otherwise
$`a_1 = a_3 = 0` makes the partial derivative $`\partial/\partial y = 2y + a_1x + a_3` vanish
identically, so $`\Delta = 0`. -/
theorem a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero (hΔ : E.Δ ≠ 0) (h2 : (2 : R) = 0) :
    E.a₁ ≠ 0 ∨ E.a₃ ≠ 0 := by
  by_contra! h
  exact hΔ (by simp only [Δ, b₂, b₄, b₆, b₈, h]; grobner)

/-- The leading coefficient of the two-division cubic $`4x^3 + b_2x^2 + 2b_4x + b_6` is $`4`. -/
@[simp]
theorem twoTorsionPolynomial_a : E.twoTorsionPolynomial.a = 4 :=
  rfl

/-- The $`x^2`-coefficient of the two-division cubic $`4x^3 + b_2x^2 + 2b_4x + b_6` is {name}`b₂`.
-/
@[simp]
theorem twoTorsionPolynomial_b : E.twoTorsionPolynomial.b = E.b₂ :=
  rfl

/-- The $`x`-coefficient of the two-division cubic $`4x^3 + b_2x^2 + 2b_4x + b_6` is $`2b_4`. -/
@[simp]
theorem twoTorsionPolynomial_c : E.twoTorsionPolynomial.c = 2 * E.b₄ :=
  rfl

/-- The constant coefficient of the two-division cubic $`4x^3 + b_2x^2 + 2b_4x + b_6` is {name}`b₆`.
-/
@[simp]
theorem twoTorsionPolynomial_d : E.twoTorsionPolynomial.d = E.b₆ :=
  rfl

/-- Away from characteristic $`2`, over a ring without zero divisors, the leading coefficient $`4`
of the two-division cubic is nonzero. -/
theorem twoTorsionPolynomial_a_ne_zero [NoZeroDivisors R] [NeZero (2 : R)] :
    E.twoTorsionPolynomial.a ≠ 0 := by
  rw [twoTorsionPolynomial_a, show (4 : R) = 2 * 2 by norm_num]
  exact mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)

/-- A curve with nonzero discriminant has a nonzero two-division cubic
$`4x^3 + b_2x^2 + 2b_4x + b_6`, in every characteristic: if $`4`, {name}`b₂`, $`2b_4` and {name}`b₆`
all vanished, the discriminant $`-b_2^2b_8 - 8b_4^3 - 27b_6^2 + 9b_2b_4b_6` would vanish too. -/
theorem twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero (hΔ : E.Δ ≠ 0) :
    E.twoTorsionPolynomial.toPoly ≠ 0 := by
  intro h
  -- Read off the coefficients of `x²`, `x` and `1` from the vanishing polynomial.
  have hb₂ : E.b₂ = 0 := by simpa using congrArg (fun p ↦ p.coeff 2) h
  have hb₄ : 2 * E.b₄ = 0 := by simpa using congrArg (fun p ↦ p.coeff 1) h
  have hb₆ : E.b₆ = 0 := by simpa using congrArg (fun p ↦ p.coeff 0) h
  refine hΔ ?_
  rw [Δ]
  linear_combination (-E.b₂ * E.b₈) * hb₂ + (-4 * E.b₄ ^ 2) * hb₄ +
    (-27 * E.b₆ + 9 * E.b₂ * E.b₄) * hb₆

/-- *The roots of the two-division cubic are its zeros*, for a curve with nonzero discriminant
over a domain: the cubic is then a nonzero polynomial, so its multiset of roots contains exactly
the {lean}`x` with $`4x^3 + b_2x^2 + 2b_4x + b_6 = 0`. -/
theorem mem_roots_twoTorsionPolynomial_iff [IsDomain R] (hΔ : E.Δ ≠ 0) {x : R} :
    x ∈ E.twoTorsionPolynomial.roots ↔ E.twoTorsionPolynomial.toPoly.IsRoot x := by
  rw [Cubic.roots, Polynomial.mem_roots (E.twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero hΔ)]

section

variable [E.IsElliptic]

/-- $`j(E) = 1728` if and only if $`c_6(E)^2 = 0`, by the relation
$`1728\cdot\Delta = c_4^3 - c_6^2`. This is the analogue for $`j = 1728` of
{name}`WeierstrassCurve.j_eq_zero_iff'` ($`j = 0 \leftrightarrow c_4^3 = 0`). -/
theorem j_eq_1728_iff' : E.j = 1728 ↔ E.c₆ ^ 2 = 0 := by
  have h : E.c₄ ^ 3 - E.Δ * 1728 = E.c₆ ^ 2 := by linear_combination -E.c_relation
  rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', ← sub_eq_zero, h]

/-- $`j(E) = 1728` if and only if $`c_6(E) = 0`, by the relation $`1728\cdot\Delta = c_4^3 - c_6^2`.
This is the analogue for $`j = 1728` of {name}`WeierstrassCurve.j_eq_zero_iff`
($`j = 0 \leftrightarrow c_4 = 0`). -/
theorem j_eq_1728_iff [IsReduced R] : E.j = 1728 ↔ E.c₆ = 0 := by
  rw [j_eq_1728_iff', pow_eq_zero_iff two_ne_zero]

end

section BaseChange

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Base change preserves ellipticity. Mathlib's instance is stated for
{name}`WeierstrassCurve.map`, which instance search does not see through the plain definition
{name}`WeierstrassCurve.baseChange`. -/
instance isElliptic_baseChange [E.IsElliptic] : (E.baseChange A).IsElliptic :=
  inferInstanceAs (E.map _).IsElliptic

/-- $`c_4 \ne 0` survives base change along an injection, since {name}`c₄` of the base change is the
image of {name}`c₄`. Stated on {name}`c₄` rather than on {name}`j`: nothing here needs
{lean}`[IsReduced R]` or the {name}`j`-criterion — nor even that {lean}`E` be elliptic — and a
caller with $`j \ne 0` gets the hypothesis from {name}`j_eq_zero_iff`. -/
theorem baseChange_c₄_ne_zero (hRA : Function.Injective (algebraMap R A)) (hc₄ : E.c₄ ≠ 0) :
    (E.baseChange A).c₄ ≠ 0 := by
  rwa [baseChange, map_c₄, map_ne_zero_iff _ hRA]

/-- $`c_6 \ne 0` survives base change along an injection. The companion of
{name}`baseChange_c₄_ne_zero`; a caller with $`j \ne 1728` gets the hypothesis from
{name}`j_eq_1728_iff`. -/
theorem baseChange_c₆_ne_zero (hRA : Function.Injective (algebraMap R A)) (hc₆ : E.c₆ ≠ 0) :
    (E.baseChange A).c₆ ≠ 0 := by
  rwa [baseChange, map_c₆, map_ne_zero_iff _ hRA]

/-- *Base change is transitive*: base changing along $`R \to A` and then along $`A \to B` is base
changing along $`R \to B`, for a scalar tower $`R \to A \to B`. Stated in the {name}`baseChange`
spelling, so it rewrites directly in goals phrased that way. -/
@[simp]
theorem baseChange_baseChange (B : Type*) [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] : (E.baseChange A).baseChange B = E.baseChange B :=
  E.map_baseChange (Algebra.ofId A B)

/-- The discriminant of a base change is the image of the discriminant, stated against an
equation {lean}`W` known to be the base change of {lean}`W₀`. -/
theorem algebraMap_Δ_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.Δ = W.Δ := by
  rw [← h, baseChange, map_Δ]

/-- The invariant {name}`c₄` of a base change is the image of {name}`c₄`, stated against an equation
{lean}`W` known to be the base change of {lean}`W₀`. -/
theorem algebraMap_c₄_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.c₄ = W.c₄ := by
  rw [← h, baseChange, map_c₄]

/-- The invariant {name}`c₆` of a base change is the image of {name}`c₆`, stated against an equation
{lean}`W` known to be the base change of {lean}`W₀`. -/
theorem algebraMap_c₆_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.c₆ = W.c₆ := by
  rw [← h, baseChange, map_c₆]

end BaseChange

end Invariants

/-! ## The cusp curve -/

variable (R : Type*)

section Zero

variable [Zero R]

/-- The cusp curve $`Y^2 = X^3`, all of whose coefficients are $`0`; it needs only a $`0` in
{lean}`R`. -/
def cusp : Affine R := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

/-- Every coefficient of the cusp curve vanishes, and likewise for {forward}`cusp_a₂` through
{forward}`cusp_a₆`. The definition body is unexposed, so these are how a consumer projects out of
{name}`cusp` — for instance when specialising the universal curve along it. -/
@[simp] theorem cusp_a₁ : (cusp R).a₁ = 0 := by rfl
/-- The {name}`a₂` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₂ : (cusp R).a₂ = 0 := by rfl
/-- The {name}`a₃` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₃ : (cusp R).a₃ = 0 := by rfl
/-- The {name}`a₄` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₄ : (cusp R).a₄ = 0 := by rfl
/-- The {name}`a₆` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₆ : (cusp R).a₆ = 0 := by rfl

end Zero

/-- $`(1, 1)` lies on the cusp curve $`Y^2 = X^3`, over any commutative ring.

The case $`R = \mathbb{Z}` is the one the universal curve uses: specializing along that point is the
cheap route to nonvanishing statements, since $`\psi_n(1,1) = n`, so a universal quantity that
vanished would have to vanish in $`\mathbb{Z}`. -/
theorem equation_cusp_one_one [CommRing R] : (cusp R).Equation 1 1 := by
  simp [Affine.equation_iff]

end WeierstrassCurve

end
