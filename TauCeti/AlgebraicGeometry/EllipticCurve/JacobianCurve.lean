/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Ring.TwoPowMulThreePow
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobian curve $`E\langle c_4, c_6\rangle : Y^2 = X^3 - 27c_4X - 54c_6`

For elements $`c_4`, $`c_6` of a commutative ring, $`E\langle c_4, c_6\rangle` is the short
Weierstrass curve $`Y^2 = X^3 - 27c_4X - 54c_6`. It is the curve in which the invariant theory of
genus-one models expresses Jacobians: a genus-one model $`\Phi` of degree $`n \le 5` has invariants
$`c_4(\Phi)`, $`c_6(\Phi)`, and over a field of characteristic other than $`2` and $`3` the Jacobian
of the curve $`C_{\Phi}` is $`E\langle c_4(\Phi), c_6(\Phi)\rangle` (Weil for binary quartics;
Fisher in general).

The coefficients $`-27` and $`-54` keep the curve integral. Its own invariants are $`6^4c_4` and
$`6^6c_6`, and its discriminant is $`2^63^9(c_4^3 - c_6^2)`, which is $`6^{12}\Delta` when
$`c_4^3 - c_6^2 = 1728\Delta`. Over a field in which $`6` is invertible it is the scaling, by
$`u = 1/6`, of the canonical equation $`\operatorname{ofCInvariants}(c_4, c_6)` whose invariants are
exactly $`c_4` and $`c_6`. In particular every Weierstrass equation $`W` over such a field is
isomorphic to $`E\langle c_4(W), c_6(W)\rangle` by a change of variables with scaling factor
$`u = 1/6`: on Weierstrass equations, this is the degree-one case of the Jacobian theorem.

## Main definitions

* {forward_lean}`WeierstrassCurve.jacobianCurve c₄ c₆`: the curve $`Y^2 = X^3 - 27c_4X - 54c_6`,
  over any commutative ring.

## Main results

* {forward}`WeierstrassCurve.jacobianCurve_c₄`, {forward}`WeierstrassCurve.jacobianCurve_c₆` and
  {forward}`WeierstrassCurve.jacobianCurve_Δ`: its invariants $`6^4c_4`, $`6^6c_6` and
  $`2^63^9(c_4^3 - c_6^2)`, over every commutative ring;
  {forward}`WeierstrassCurve.jacobianCurve_Δ_of_c_relation` gives $`6^{12}\Delta`.
* {forward}`WeierstrassCurve.isElliptic_jacobianCurve_iff_isUnit` and
  {forward}`WeierstrassCurve.isElliptic_jacobianCurve_iff`: where $`2` and $`3` are units it is
  elliptic exactly when $`c_4^3 - c_6^2` is a unit; over a field, exactly when $`c_4^3 \ne c_6^2`.
  The instance {forward}`WeierstrassCurve.isElliptic_jacobianCurve` supplies ellipticity from
  $`\operatorname{NeZero}(c_4^3 - c_6^2)`.
* {forward}`WeierstrassCurve.jacobianCurve_j` and
  {forward}`WeierstrassCurve.jacobianCurve_j_of_c_relation`: its $`j`-invariant is
  $`1728c_4^3/(c_4^3 - c_6^2)`, that is $`c_4^3/\Delta` when $`c_4^3 - c_6^2 = 1728\Delta`.
* {forward}`WeierstrassCurve.smul_jacobianCurve`: the scaling $`\langle u, 0, 0, 0\rangle` carries
  $`E\langle c_4, c_6\rangle` to $`E\langle u^{-4}c_4, u^{-6}c_6\rangle`.
* {forward}`WeierstrassCurve.map_jacobianCurve` and
  {forward}`WeierstrassCurve.baseChange_jacobianCurve`: base change.
* {forward}`WeierstrassCurve.smul_ofCInvariants_eq_jacobianCurve`: $`E\langle c_4, c_6\rangle` is
  the image of $`\operatorname{ofCInvariants}(c_4, c_6)` under the scaling by $`u = 1/6`.
* {forward}`WeierstrassCurve.exists_smul_eq_jacobianCurve`: every Weierstrass equation over a field
  in which $`6 \ne 0` is carried onto $`E\langle c_4, c_6\rangle` of its own invariants by a change
  of variables with $`u = 1/6`.

## Implementation notes

Like {name}`WeierstrassCurve.ofCInvariants`,
{forward (full := WeierstrassCurve.jacobianCurve)}`jacobianCurve` is a {lit}`def` with no
{name}`WeierstrassCurve.IsShortNF` instance: such an instance would let Mathlib's {attr}`@[simp]`
lemma {name}`WeierstrassCurve.c₄_of_isCharNeTwoNF` compete with
{forward (full := WeierstrassCurve.jacobianCurve_c₄)}`jacobianCurve_c₄` and expand $`c_4` back into
coefficients. Rewrite with
{forward (full := WeierstrassCurve.jacobianCurve_eq_shortCurve)}`jacobianCurve_eq_shortCurve` to
reach the {name (full := WeierstrassCurve.shortCurve)}`shortCurve` API and its instance.

## References

* T. A. Fisher, _The invariants of a genus one curve_, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, arXiv:math/0610318: the invariants $`c_4`, $`c_6` of a genus-one model and its Jacobian
  $`E\langle c_4, c_6\rangle`.
* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings of
  elliptic curves*, Algebra Number Theory 4 (2010), 763–820, §2.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., GTM 106, Springer, 2009, §III.1.
-/

public section

namespace WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S] (c₄ c₆ : R)

/-- *The Jacobian curve* $`E\langle c_4, c_6\rangle : Y^2 = X^3 - 27c_4X - 54c_6`. Its invariants
are $`6^4c_4` and $`6^6c_6` ({forward}`jacobianCurve_c₄`, {forward}`jacobianCurve_c₆`), so over a
field in which $`6 \ne 0` it is the curve whose invariant differential, scaled by $`6`, has
geometric invariants {name}`c₄` and {name}`c₆`. It is defined over every commutative ring, with
integral coefficients. -/
def jacobianCurve : WeierstrassCurve R :=
  shortCurve (-27 * c₄) (-54 * c₆)

/-- $`E\langle c_4, c_6\rangle` unfolded to its {name}`shortCurve` spelling, which carries the
{name}`IsShortNF` instance. -/
lemma jacobianCurve_eq_shortCurve : jacobianCurve c₄ c₆ = shortCurve (-27 * c₄) (-54 * c₆) :=
  (rfl)

@[simp] lemma jacobianCurve_a₁ : (jacobianCurve c₄ c₆).a₁ = 0 :=
  shortCurve_a₁ _ _

@[simp] lemma jacobianCurve_a₂ : (jacobianCurve c₄ c₆).a₂ = 0 :=
  shortCurve_a₂ _ _

@[simp] lemma jacobianCurve_a₃ : (jacobianCurve c₄ c₆).a₃ = 0 :=
  shortCurve_a₃ _ _

@[simp] lemma jacobianCurve_a₄ : (jacobianCurve c₄ c₆).a₄ = -27 * c₄ :=
  shortCurve_a₄ _ _

@[simp] lemma jacobianCurve_a₆ : (jacobianCurve c₄ c₆).a₆ = -54 * c₆ :=
  shortCurve_a₆ _ _

/-- A point lies on $`E\langle c_4, c_6\rangle` exactly when $`Y^2 = X^3 - 27c_4X - 54c_6`. -/
@[simp] lemma jacobianCurve_equation_iff (x y : R) :
    (jacobianCurve c₄ c₆).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 27 * c₄ * x - 54 * c₆ := by
  rw [jacobianCurve_eq_shortCurve, shortCurve_equation_iff]
  ring_nf

/-- A ring hom carries $`E\langle c_4, c_6\rangle` to $`E\langle f c_4, f c_6\rangle`. -/
@[simp] lemma map_jacobianCurve (f : R →+* S) :
    (jacobianCurve c₄ c₆).map f = jacobianCurve (f c₄) (f c₆) := by
  simp [jacobianCurve_eq_shortCurve, map_ofNat]

/-- The same statement for a base change; {tactic}`simp` does not unfold {name}`baseChange`, so
{name}`map_jacobianCurve` never fires on this spelling by itself. -/
@[simp] lemma baseChange_jacobianCurve [Algebra R S] :
    (jacobianCurve c₄ c₆).baseChange S = jacobianCurve (algebraMap R S c₄) (algebraMap R S c₆) :=
  map_jacobianCurve c₄ c₆ _

/-- The invariant {name}`c₄` of $`E\langle c_4, c_6\rangle` is $`6^4c_4`. -/
@[simp] lemma jacobianCurve_c₄ : (jacobianCurve c₄ c₆).c₄ = 6 ^ 4 * c₄ := by
  rw [jacobianCurve_eq_shortCurve, c₄_of_isShortNF, shortCurve_a₄]
  ring

/-- The invariant {name}`c₆` of $`E\langle c_4, c_6\rangle` is $`6^6c_6`. -/
@[simp] lemma jacobianCurve_c₆ : (jacobianCurve c₄ c₆).c₆ = 6 ^ 6 * c₆ := by
  rw [jacobianCurve_eq_shortCurve, c₆_of_isShortNF, shortCurve_a₆]
  ring

/-- The discriminant of $`E\langle c_4, c_6\rangle` is $`2^63^9(c_4^3 - c_6^2)`. -/
@[simp] lemma jacobianCurve_Δ : (jacobianCurve c₄ c₆).Δ = 2 ^ 6 * 3 ^ 9 * (c₄ ^ 3 - c₆ ^ 2) := by
  rw [jacobianCurve_eq_shortCurve, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  ring

/-- When $`c_4^3 - c_6^2 = 1728\Delta`, as for the invariants of a genus-one model, the discriminant
of $`E\langle c_4, c_6\rangle` is $`6^{12}\Delta`. -/
lemma jacobianCurve_Δ_of_c_relation {Δ : R} (h : c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ) :
    (jacobianCurve c₄ c₆).Δ = 6 ^ 12 * Δ := by
  rw [jacobianCurve_Δ, h]
  ring

/-- *Scaling.* The change of variables $`\langle u, 0, 0, 0\rangle`, that is
$`(X, Y) \mapsto (u^2X, u^3Y)`, carries $`E\langle c_4, c_6\rangle` to
$`E\langle u^{-4}c_4, u^{-6}c_6\rangle`. Read backwards, $`\langle u, 0, 0, 0\rangle` carries
$`E\langle u^4c_4, u^6c_6\rangle` to $`E\langle c_4, c_6\rangle`, and scales the invariant
differential by {lean}`u`. -/
@[simp] lemma smul_jacobianCurve (u : Rˣ) :
    (⟨u, 0, 0, 0⟩ : VariableChange R) • jacobianCurve c₄ c₆ =
      jacobianCurve (u⁻¹ ^ 4 * c₄) (u⁻¹ ^ 6 * c₆) := by
  simp only [jacobianCurve_eq_shortCurve, smul_shortCurve]
  congr 1 <;> ring

/-- *Ellipticity.* Where $`2` and $`3` are units, $`E\langle c_4, c_6\rangle` is elliptic exactly
when $`c_4^3 - c_6^2` is a unit. -/
theorem isElliptic_jacobianCurve_iff_isUnit (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (jacobianCurve c₄ c₆).IsElliptic ↔ IsUnit (c₄ ^ 3 - c₆ ^ 2) := by
  rw [isElliptic_iff, jacobianCurve_Δ, IsUnit.mul_iff]
  exact and_iff_right ((h2.pow 6).mul (h3.pow 9))

/-- *Ellipticity over a field.* Over a field of characteristic other than $`2` and $`3`,
$`E\langle c_4, c_6\rangle` is elliptic exactly when $`c_4^3 \ne c_6^2`. -/
theorem isElliptic_jacobianCurve_iff {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    (c₄ c₆ : K) : (jacobianCurve c₄ c₆).IsElliptic ↔ c₄ ^ 3 ≠ c₆ ^ 2 := by
  rw [isElliptic_jacobianCurve_iff_isUnit c₄ c₆ (isUnit_iff_ne_zero.2 two_ne_zero)
    (isUnit_iff_ne_zero.2 three_ne_zero), isUnit_iff_ne_zero, sub_ne_zero]

/-- Over a field of characteristic other than $`2` and $`3`, $`E\langle c_4, c_6\rangle` is elliptic
as soon as $`c_4^3 - c_6^2 \ne 0`. -/
instance isElliptic_jacobianCurve {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    (c₄ c₆ : K) [NeZero (c₄ ^ 3 - c₆ ^ 2)] : (jacobianCurve c₄ c₆).IsElliptic :=
  (isElliptic_jacobianCurve_iff c₄ c₆).2 (sub_ne_zero.1 (NeZero.ne _))

section Field

variable {K : Type*} [Field K] (c₄ c₆ : K)

/-- *The {name}`j`-invariant of $`E\langle c_4, c_6\rangle`* is $`1728c_4^3/(c_4^3 - c_6^2)`. No
hypothesis on the characteristic is needed: an elliptic $`E\langle c_4, c_6\rangle` has
$`2^63^9(c_4^3 - c_6^2) \ne 0`. -/
theorem jacobianCurve_j [(jacobianCurve c₄ c₆).IsElliptic] :
    (jacobianCurve c₄ c₆).j = 1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2) := by
  have hΔ := (isUnit_Δ (jacobianCurve c₄ c₆)).ne_zero
  rw [jacobianCurve_Δ] at hΔ
  rw [j_eq, jacobianCurve_Δ, jacobianCurve_c₄, inv_mul_eq_div,
    div_eq_div_iff hΔ (right_ne_zero_of_mul hΔ)]
  ring

/-- When $`c_4^3 - c_6^2 = 1728\Delta`, as for the invariants of a genus-one model, the
{name}`j`-invariant of $`E\langle c_4, c_6\rangle` is $`c_4^3/\Delta`. -/
theorem jacobianCurve_j_of_c_relation [(jacobianCurve c₄ c₆).IsElliptic] {Δ : K}
    (h : c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ) : (jacobianCurve c₄ c₆).j = c₄ ^ 3 / Δ := by
  have hΔ := (isUnit_Δ (jacobianCurve c₄ c₆)).ne_zero
  rw [jacobianCurve_Δ, h] at hΔ
  rw [jacobianCurve_j, h, mul_div_mul_left _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul hΔ))]

/-- *Comparison with the canonical equation of $`(c_4, c_6)`.* Over a field in which $`6 \ne 0`,
$`E\langle c_4, c_6\rangle` is the image of {lean}`WeierstrassCurve.ofCInvariants c₄ c₆` under the
scaling $`\langle1/6, 0, 0, 0\rangle`, that is $`(X, Y) \mapsto (X/36, Y/216)`. -/
theorem smul_ofCInvariants_eq_jacobianCurve (h6 : (6 : K) ≠ 0) :
    (⟨(Units.mk0 6 h6)⁻¹, 0, 0, 0⟩ : VariableChange K) • ofCInvariants c₄ c₆ =
      jacobianCurve c₄ c₆ := by
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (show (2 : K) * 3 ≠ 0 by norm_num [h6])
  let : Invertible (2 : K) := invertibleOfNonzero h2
  let : Invertible (3 : K) := invertibleOfNonzero h3
  have h48 : (48 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 4) (n := 1) (by norm_num)
  have h864 : (864 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 5) (n := 3) (by norm_num)
  rw [ofCInvariants_eq_shortCurve, smul_shortCurve, inv_inv, Units.val_mk0,
    jacobianCurve_eq_shortCurve]
  congr 1 <;> field_simp <;> ring

/-- *The Jacobian theorem in degree one.* Over a field in which $`6 \ne 0`, every Weierstrass
equation {lean}`W` is carried onto $`E\langle c_4(W), c_6(W)\rangle` by a change of variables with
scaling factor $`u = 1/6`. -/
theorem exists_smul_eq_jacobianCurve (h6 : (6 : K) ≠ 0) (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, C.u = (Units.mk0 6 h6)⁻¹ ∧ C • W = jacobianCurve W.c₄ W.c₆ := by
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (show (2 : K) * 3 ≠ 0 by norm_num [h6])
  let : Invertible (2 : K) := invertibleOfNonzero h2
  let : Invertible (3 : K) := invertibleOfNonzero h3
  refine ⟨⟨(Units.mk0 6 h6)⁻¹, 0, 0, 0⟩ * (⟨1, W.b₂ / 12, W.a₁ / 2, W.a₃ / 2⟩)⁻¹, ?_, ?_⟩
  · simp [VariableChange.mul_def, VariableChange.inv_def]
  · rw [mul_smul, inv_smul_eq_iff.2 (smul_ofCInvariants W).symm,
      smul_ofCInvariants_eq_jacobianCurve]

end Field

end WeierstrassCurve
