/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.JacobianCurve
public import TauCeti.NumberTheory.BinaryQuartic.Basic

import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The curve $`E_{I,J} : Y^2 = X^3 - 27IX - 27J` of a binary quartic

A binary quartic $`g` with invariants $`I = I(g)` and $`J = J(g)` defines the genus-one curve
$`C_g : z^2 = g(x, y)`, and its Jacobian is $`E_{I,J} : Y^2 = X^3 - 27IX - 27J` (Weil). This file
defines $`E_{I,J}` for elements $`I`, $`J` of any commutative ring and computes its invariants.

The curve has $`c_4 = 2^43^4I`, $`c_6 = 2^53^6J` and discriminant $`2^43^9(4I^3 - J^2)`; at the
invariants of a binary quartic $`g`, where $`27\Delta(g) = 4I^3 - J^2`, the discriminant is
$`2^43^{12}\Delta(g)` and the $`j`-invariant is $`256I^3/\Delta(g)`, with
$`j - 1728 = 64J^2/\Delta(g)`. In the normalization of genus-one models, the model $`(0, g)` has
invariants $`c_4 = 2^4I` and $`c_6 = 2^5J`, and its Jacobian curve
$`E\langle2^4I, 2^5J\rangle = E_{2^4I, 2^6J}` is an instance of
{forward}`TauCeti.BinaryQuartic.jacobianCurve_eq_curveIJ`.

$`E_{I,J}` is not Bhargava–Shankar's $`y^2 = x^3 - (I/3)x - J/27`, which is isomorphic to it by
$`(x, y) \mapsto (x/9, y/27)` where $`3` is invertible; the coefficients $`-27` keep $`E_{I,J}`
integral.

## Main definitions

* {forward}`TauCeti.BinaryQuartic.curveIJ` applied to $`I` and $`J`: the curve
  $`Y^2 = X^3 - 27IX - 27J`.

## Main results

* {forward}`TauCeti.BinaryQuartic.curveIJ_c₄`, {forward}`TauCeti.BinaryQuartic.curveIJ_c₆` and
  {forward}`TauCeti.BinaryQuartic.curveIJ_Δ`: its invariants, over every commutative ring.
* {forward}`TauCeti.BinaryQuartic.curveIJ_invI_invJ_Δ`:
  $`\Delta(E_{I(g),J(g)}) = 2^43^{12}\Delta(g)`.
* {forward}`TauCeti.BinaryQuartic.jacobianCurve_eq_curveIJ`:
  $`E\langle c_4, c_6\rangle = E_{c_4, 2c_6}`.
* {forward}`TauCeti.BinaryQuartic.curveIJ_isCharNeTwoNF` and
  {forward}`TauCeti.BinaryQuartic.curveIJ_isElliptic`: the instances used by the $`2`-descent API.
* {forward}`TauCeti.BinaryQuartic.isElliptic_curveIJ_iff` and
  {forward}`TauCeti.BinaryQuartic.isElliptic_curveIJ_invI_invJ_iff`: in characteristic other than
  $`2` and $`3`, $`E_{I,J}` is elliptic exactly when $`4I^3 \ne J^2`, and $`E_{I(g),J(g)}` exactly
  when $`\Delta(g) \ne 0`.
* {forward}`TauCeti.BinaryQuartic.curveIJ_j`, {forward}`TauCeti.BinaryQuartic.curveIJ_invI_invJ_j`
  and {forward}`TauCeti.BinaryQuartic.curveIJ_invI_invJ_j_sub_1728`:
  $`j = 6912I^3/(4I^3 - J^2) = 256I^3/\Delta(g)` and $`j - 1728 = 64J^2/\Delta(g)`.
* {forward}`TauCeti.BinaryQuartic.smul_curveIJ`: the scaling $`\langle u, 0, 0, 0\rangle` carries
  $`E_{I,J}` to $`E_{u^{-4}I, u^{-6}J}`.

## Implementation notes

{forward (full := TauCeti.BinaryQuartic.curveIJ)}`curveIJ` is a definition;
{forward (full := TauCeti.BinaryQuartic.curveIJ_eq_shortCurve)}`curveIJ_eq_shortCurve` hands over
the {name (full := WeierstrassCurve.shortCurve)}`shortCurve` API and its
{name (full := WeierstrassCurve.IsShortNF)}`IsShortNF` instance. It carries the
{name (full := WeierstrassCurve.IsCharNeTwoNF)}`IsCharNeTwoNF` instance
{forward}`TauCeti.BinaryQuartic.curveIJ_isCharNeTwoNF` that the $`2`-descent API needs, and
{forward (full := TauCeti.BinaryQuartic.curveIJ_isElliptic)}`curveIJ_isElliptic` makes it elliptic
from an instance $`\operatorname{NeZero}(4I^3 - J^2)`. The instance also enables Mathlib's
{attr}`@[simp]` lemma {name}`WeierstrassCurve.c₄_of_isCharNeTwoNF` and its $`c_6`, $`\Delta`
analogues, so {forward (full := TauCeti.BinaryQuartic.curveIJ_c₄)}`curveIJ_c₄`,
{forward (full := TauCeti.BinaryQuartic.curveIJ_c₆)}`curveIJ_c₆` and
{forward (full := TauCeti.BinaryQuartic.curveIJ_Δ)}`curveIJ_Δ` have high {tactic}`simp` priority, to
keep the closed forms in terms of $`I` and $`J`, while
{forward (full := TauCeti.BinaryQuartic.curveIJ_a₁)}`curveIJ_a₁` and
{forward (full := TauCeti.BinaryQuartic.curveIJ_a₃)}`curveIJ_a₃` are left to
{name}`WeierstrassCurve.a₁_of_isCharNeTwoNF` and {name}`WeierstrassCurve.a₃_of_isCharNeTwoNF`.

## References

* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings of
  elliptic curves*, Algebra Number Theory 4 (2010), 763–820, §§2–3.
* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the boundedness of
  the average rank of elliptic curves*, Ann. of Math. 181 (2015), 191–242, Theorem 3.2.
* A. Weil, _Remarques sur un mémoire d'Hermite_, Arch. Math. 5 (1954), 197–202.
-/

public section

open WeierstrassCurve

namespace TauCeti.BinaryQuartic

variable {R S : Type*} [CommRing R] [CommRing S] (I J : R)

/-- *The curve $`E_{I,J} : Y^2 = X^3 - 27IX - 27J`.* At the invariants $`I(g)`, $`J(g)` of a binary
quartic $`g` it is the Jacobian of the genus-one curve $`z^2 = g(x, y)`. -/
def curveIJ : WeierstrassCurve R :=
  shortCurve (-27 * I) (-27 * J)

/-- $`E_{I,J}` unfolded to its {name}`shortCurve` spelling, which carries the {name}`IsShortNF`
instance. -/
lemma curveIJ_eq_shortCurve : curveIJ I J = shortCurve (-27 * I) (-27 * J) :=
  (rfl)

lemma curveIJ_a₁ : (curveIJ I J).a₁ = 0 :=
  shortCurve_a₁ _ _

@[simp] lemma curveIJ_a₂ : (curveIJ I J).a₂ = 0 :=
  shortCurve_a₂ _ _

lemma curveIJ_a₃ : (curveIJ I J).a₃ = 0 :=
  shortCurve_a₃ _ _

@[simp] lemma curveIJ_a₄ : (curveIJ I J).a₄ = -27 * I :=
  shortCurve_a₄ _ _

@[simp] lemma curveIJ_a₆ : (curveIJ I J).a₆ = -27 * J :=
  shortCurve_a₆ _ _

/-- $`E_{I,J}` is in the normal form $`Y^2 = X^3 + a_2X^2 + a_4X + a_6` for characteristic other
than $`2`, which the $`2`-descent API of {name}`WeierstrassCurve.Affine` takes as an instance
argument. -/
instance curveIJ_isCharNeTwoNF : (curveIJ I J).IsCharNeTwoNF :=
  ⟨curveIJ_a₁ I J, curveIJ_a₃ I J⟩

/-- A point lies on $`E_{I,J}` exactly when $`Y^2 = X^3 - 27IX - 27J`. -/
@[simp] lemma curveIJ_equation_iff (x y : R) :
    (curveIJ I J).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 27 * I * x - 27 * J := by
  rw [curveIJ_eq_shortCurve, shortCurve_equation_iff]
  ring_nf

/-- A ring hom carries $`E_{I,J}` to $`E_{f I, f J}`. -/
@[simp] lemma map_curveIJ (f : R →+* S) : (curveIJ I J).map f = curveIJ (f I) (f J) := by
  simp [curveIJ_eq_shortCurve, map_ofNat]

/-- The same statement for a base change; {tactic}`simp` does not unfold {name}`baseChange`, so
{name}`map_curveIJ` never fires on this spelling by itself. -/
@[simp] lemma baseChange_curveIJ [Algebra R S] :
    (curveIJ I J).baseChange S = curveIJ (algebraMap R S I) (algebraMap R S J) :=
  map_curveIJ I J _

/-- The Jacobian curve $`E\langle c_4, c_6\rangle : Y^2 = X^3 - 27c_4X - 54c_6` is $`E_{c_4, 2c_6}`.
For the model $`(0, g)` of a binary quartic, with $`c_4 = 2^4I(g)` and $`c_6 = 2^5J(g)`, this is
$`E\langle2^4I, 2^5J\rangle = E_{2^4I, 2^6J}`. -/
lemma jacobianCurve_eq_curveIJ (c₄ c₆ : R) : jacobianCurve c₄ c₆ = curveIJ c₄ (2 * c₆) := by
  rw [jacobianCurve_eq_shortCurve, curveIJ_eq_shortCurve, ← mul_assoc]
  norm_num

/-- The invariant {name}`c₄` of $`E_{I,J}` is $`2^43^4I`. -/
@[simp high] lemma curveIJ_c₄ : (curveIJ I J).c₄ = 2 ^ 4 * 3 ^ 4 * I := by
  rw [curveIJ_eq_shortCurve, c₄_of_isShortNF, shortCurve_a₄]
  ring

/-- The invariant {name}`c₆` of $`E_{I,J}` is $`2^53^6J`. -/
@[simp high] lemma curveIJ_c₆ : (curveIJ I J).c₆ = 2 ^ 5 * 3 ^ 6 * J := by
  rw [curveIJ_eq_shortCurve, c₆_of_isShortNF, shortCurve_a₆]
  ring

/-- The discriminant of $`E_{I,J}` is $`2^43^9(4I^3 - J^2)`. -/
@[simp high] lemma curveIJ_Δ : (curveIJ I J).Δ = 2 ^ 4 * 3 ^ 9 * (4 * I ^ 3 - J ^ 2) := by
  rw [curveIJ_eq_shortCurve, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  ring

/-- *The discriminant of the Jacobian of a binary quartic.* At the invariants of a binary quartic
{lean}`g`, the discriminant of $`E_{I(g),J(g)}` is $`2^43^{12}\Delta(g)`, over every commutative
ring. -/
theorem curveIJ_invI_invJ_Δ (g : BinaryQuartic R) :
    (curveIJ (invI g) (invJ g)).Δ = 2 ^ 4 * 3 ^ 12 * disc g := by
  rw [curveIJ_Δ, ← disc_relation]
  ring

/-- *Scaling.* The change of variables $`\langle u, 0, 0, 0\rangle`, that is
$`(X, Y) \mapsto (u^2X, u^3Y)`, carries $`E_{I,J}` to $`E_{u^{-4}I, u^{-6}J}`. Read backwards,
$`\langle u, 0, 0, 0\rangle` carries $`E_{u^4I,u^6J}` to $`E_{I,J}`. -/
@[simp] lemma smul_curveIJ (u : Rˣ) :
    (⟨u, 0, 0, 0⟩ : VariableChange R) • curveIJ I J = curveIJ (u⁻¹ ^ 4 * I) (u⁻¹ ^ 6 * J) := by
  simp only [curveIJ_eq_shortCurve, smul_shortCurve]
  congr 1 <;> ring

/-- *Ellipticity.* Where $`2` and $`3` are units, $`E_{I,J}` is elliptic exactly when $`4I^3 - J^2`
is a unit. -/
theorem isElliptic_curveIJ_iff_isUnit (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (curveIJ I J).IsElliptic ↔ IsUnit (4 * I ^ 3 - J ^ 2) := by
  rw [isElliptic_iff, curveIJ_Δ, IsUnit.mul_iff]
  exact and_iff_right ((h2.pow 4).mul (h3.pow 9))

section Field

variable {K : Type*} [Field K]

/-- *Ellipticity over a field.* Over a field of characteristic other than $`2` and $`3`, $`E_{I,J}`
is elliptic exactly when $`4I^3 \ne J^2`. -/
theorem isElliptic_curveIJ_iff [NeZero (2 : K)] [NeZero (3 : K)] (I J : K) :
    (curveIJ I J).IsElliptic ↔ 4 * I ^ 3 ≠ J ^ 2 := by
  rw [isElliptic_curveIJ_iff_isUnit I J (isUnit_iff_ne_zero.2 two_ne_zero)
    (isUnit_iff_ne_zero.2 three_ne_zero), isUnit_iff_ne_zero, sub_ne_zero]

/-- Over a field of characteristic other than $`2` and $`3`, $`E_{I,J}` is elliptic as soon as
$`4I^3 - J^2 \ne 0`. -/
instance curveIJ_isElliptic [NeZero (2 : K)] [NeZero (3 : K)] (I J : K)
    [NeZero (4 * I ^ 3 - J ^ 2)] : (curveIJ I J).IsElliptic :=
  (isElliptic_curveIJ_iff I J).2 (sub_ne_zero.1 (NeZero.ne _))

/-- *Ellipticity of the Jacobian of a binary quartic.* Over a field of characteristic other than
$`2` and $`3`, $`E_{I(g),J(g)}` is elliptic exactly when $`\Delta(g) \ne 0`. -/
theorem isElliptic_curveIJ_invI_invJ_iff [NeZero (2 : K)] [NeZero (3 : K)]
    (g : BinaryQuartic K) : (curveIJ (invI g) (invJ g)).IsElliptic ↔ disc g ≠ 0 := by
  rw [isElliptic_iff, curveIJ_invI_invJ_Δ, isUnit_iff_ne_zero]
  simp [two_ne_zero, three_ne_zero]

/-- *The {name}`j`-invariant of $`E_{I,J}`* is $`6912I^3/(4I^3 - J^2)`. No hypothesis on the
characteristic is needed: an elliptic $`E_{I,J}` has $`2^43^9(4I^3 - J^2) \ne 0`. -/
theorem curveIJ_j (I J : K) [(curveIJ I J).IsElliptic] :
    (curveIJ I J).j = 6912 * I ^ 3 / (4 * I ^ 3 - J ^ 2) := by
  have hΔ := (isUnit_Δ (curveIJ I J)).ne_zero
  rw [curveIJ_Δ] at hΔ
  rw [j_eq, curveIJ_Δ, curveIJ_c₄, inv_mul_eq_div, div_eq_div_iff hΔ (right_ne_zero_of_mul hΔ)]
  ring

/-- *The {name}`j`-invariant of the Jacobian of a binary quartic* is $`256I^3/\Delta(g)`. -/
theorem curveIJ_invI_invJ_j (g : BinaryQuartic K) [(curveIJ (invI g) (invJ g)).IsElliptic] :
    (curveIJ (invI g) (invJ g)).j = 256 * invI g ^ 3 / disc g := by
  have hΔ := (isUnit_Δ (curveIJ (invI g) (invJ g))).ne_zero
  rw [curveIJ_invI_invJ_Δ] at hΔ
  have h3 : (3 : K) ≠ 0 := fun h3 ↦ hΔ (by simp [h3])
  have h27 : 4 * invI g ^ 3 - invJ g ^ 2 ≠ 0 := by
    rw [← disc_relation, show (27 : K) = 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h3) (right_ne_zero_of_mul hΔ)
  rw [curveIJ_j, div_eq_div_iff h27 (right_ne_zero_of_mul hΔ), ← disc_relation]
  ring

/-- $`j - 1728` for the Jacobian of a binary quartic is $`64J^2/\Delta(g)`. -/
theorem curveIJ_invI_invJ_j_sub_1728 (g : BinaryQuartic K)
    [(curveIJ (invI g) (invJ g)).IsElliptic] :
    (curveIJ (invI g) (invJ g)).j - 1728 = 64 * invJ g ^ 2 / disc g := by
  have hΔ := (isUnit_Δ (curveIJ (invI g) (invJ g))).ne_zero
  rw [curveIJ_invI_invJ_Δ] at hΔ
  rw [curveIJ_invI_invJ_j, eq_div_iff (right_ne_zero_of_mul hΔ), sub_mul,
    div_mul_cancel₀ _ (right_ne_zero_of_mul hΔ)]
  linear_combination (-64) * disc_relation g

end Field

end TauCeti.BinaryQuartic
