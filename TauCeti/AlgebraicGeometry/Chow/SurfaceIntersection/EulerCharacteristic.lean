/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Mathlib.Order.Filter.AtTopBot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of line bundles on a surface is a numerical polynomial

Let $`X` be an integral projective scheme of dimension at most two over a field $`k`, with factorial
local rings, and write $`\chi(a) = \Sigma_{i<3} (-1)^i \dim_k H^i(X, a)` for a line-bundle class
$`a`. The surface intersection number is defined as the second mixed difference
$`a \cdot b = \chi(1) - \chi(a^{-1}) - \chi(b^{-1}) + \chi(a^{-1}b^{-1})`; since it is bilinear,
$`\chi` is a quadratic function on the Picard group whose quadratic part is half the intersection
form:

* $`\chi(ab) = \chi(a) + \chi(b) - \chi(1) + a \cdot b`, so that $`a \cdot b` is also the second
  mixed difference of $`\chi` taken in the positive direction;
* the linear part $`\lambda(a) = \chi(a) - \chi(a^{-1})` is additive, and
  $`2\chi(a) = 2\chi(1) + a \cdot a + \lambda(a)`;
* consequently
  $`2\chi(a^mb^n) = 2\chi(1) + m^2(a \cdot a) + 2mn(a \cdot b) + n^2(b \cdot b) + m\lambda(a) + n\lambda(b)`,
  the numerical polynomial of total degree at most two of Stacks, Lemma 33.45.1 (0BEM), whose
  coefficient of $`mn` is the intersection number.

On a smooth projective surface, surface Riemann–Roch identifies the linear part with
$`\lambda(a) = -(a \cdot K)` for the canonical class $`K` (Hartshorne, _Algebraic Geometry_, V.1.6);
the statements here are the part of Riemann–Roch that does not involve $`K`, and they hold without
smoothness. In particular, if $`a \cdot a > 0` then $`\chi(a^n)` grows quadratically, so
$`\dim H^0(X, a^n) + \dim H^2(X, a^n) \to \infty`; with Serre duality
$`H^2(X, a^n) \cong H^0(X, K a^{-n})^\vee` this is the first step of the proof of the Hodge index
theorem (Hartshorne, _Algebraic Geometry_, V.1.8).

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.Chow.eulerCharBelow_mul)}`Chow.eulerCharBelow_mul`:
  $`\chi(ab) = \chi(a) + \chi(b) - \chi(1) + a \cdot b`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.eulerCharLinearForm)}`Chow.eulerCharLinearForm`:
  the additive map $`a \mapsto \chi(a) - \chi(a^{-1})` on the Picard group.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.two_mul_eulerCharBelow)}`Chow.two_mul_eulerCharBelow`:
  $`2\chi(a) = 2\chi(1) + a \cdot a + \lambda(a)`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.two_mul_eulerCharBelow_zpow_mul_zpow)}`Chow.two_mul_eulerCharBelow_zpow_mul_zpow`
  and
  {forward (full := TauCeti.AlgebraicGeometry.Chow.two_mul_eulerCharBelow_zpow)}`Chow.two_mul_eulerCharBelow_zpow`:
  the numerical polynomials $`(m, n) \mapsto \chi(a^mb^n)` and $`n \mapsto \chi(a^n)`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.tendsto_eulerCharBelow_pow_atTop)}`Chow.tendsto_eulerCharBelow_pow_atTop`
  and
  {forward (full := TauCeti.AlgebraicGeometry.Chow.tendsto_finrank_cohomology_zero_add_finrank_cohomology_two)}`Chow.tendsto_finrank_cohomology_zero_add_finrank_cohomology_two`:
  if $`a \cdot a > 0` then $`\chi(a^n)` and $`\dim H^0(X, L^n) + \dim H^2(X, L^n)` tend to infinity.

## References

* [The Stacks Project, Lemma 33.45.1, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM) and
  [Definition 33.45.3, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP).
* R. Hartshorne, _Algebraic Geometry_, Chapter V, Theorem 1.6 and Corollary 1.8.
-/

public section

open AlgebraicGeometry CategoryTheory Filter
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- *The intersection number is the second mixed difference of the Euler characteristic.*
$`\chi(ab) = \chi(a) + \chi(b) - \chi(1) + a \cdot b` for line-bundle classes {lean}`a`, {lean}`b`
on a surface. -/
theorem eulerCharBelow_mul (hdim : topologicalKrullDim X ≤ 2) (a b : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k (a * b) 3 =
      LineBundleClass.eulerCharBelow k a 3 + LineBundleClass.eulerCharBelow k b 3 -
        LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        classIntersectionNumber k X a b := by
  have h := classIntersectionNumber_eq (k := k) a⁻¹ b⁻¹
  rw [classIntersectionNumber_inv_inv k hdim, inv_inv, inv_inv] at h
  linarith

/-- The Euler characteristics of a class and of its inverse add up to twice the Euler
characteristic of the structure sheaf plus the self-intersection:
$`\chi(a) + \chi(a^{-1}) = 2\chi(1) + a \cdot a`. -/
theorem eulerCharBelow_add_eulerCharBelow_inv (hdim : topologicalKrullDim X ≤ 2)
    (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a 3 + LineBundleClass.eulerCharBelow k a⁻¹ 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        classIntersectionNumber k X a a := by
  have h := eulerCharBelow_mul k hdim a a⁻¹
  rw [mul_inv_cancel, classIntersectionNumber_inv_right k hdim] at h
  linarith

/-- *The linear part of the Euler characteristic* on a surface: the additive map
$`\lambda(a) = \chi(a) - \chi(a^{-1})` on the Picard group, for which
$`2\chi(a) = 2\chi(1) + a \cdot a + \lambda(a)` ({forward}`Chow.two_mul_eulerCharBelow`). On a
smooth projective surface, Riemann–Roch identifies it with $`-(a \cdot K)` for the canonical class
$`K`. -/
noncomputable def eulerCharLinearForm (hdim : topologicalKrullDim X ≤ 2) :
    Additive (LineBundleClass X) →+ ℤ where
  toFun a :=
    LineBundleClass.eulerCharBelow k a.toMul 3 - LineBundleClass.eulerCharBelow k a.toMul⁻¹ 3
  map_zero' := by simp
  map_add' a b := by
    simp only [toMul_add, mul_inv]
    rw [eulerCharBelow_mul k hdim, eulerCharBelow_mul k hdim,
      classIntersectionNumber_inv_inv k hdim]
    ring

/-- The linear part of the Euler characteristic of a class {lean}`a` is $`\chi(a) - \chi(a^{-1})`.
-/
@[simp]
theorem eulerCharLinearForm_apply (hdim : topologicalKrullDim X ≤ 2)
    (a : Additive (LineBundleClass X)) :
    eulerCharLinearForm k hdim a =
      LineBundleClass.eulerCharBelow k a.toMul 3 - LineBundleClass.eulerCharBelow k a.toMul⁻¹ 3 :=
  (rfl)

/-- *Riemann–Roch without the canonical class.* On a surface, twice the Euler characteristic of a
line-bundle class is $`2\chi(a) = 2\chi(1) + a \cdot a + \lambda(a)`, with $`\lambda` the additive
linear part {name}`Chow.eulerCharLinearForm`. -/
theorem two_mul_eulerCharBelow (hdim : topologicalKrullDim X ≤ 2) (a : LineBundleClass X) :
    2 * LineBundleClass.eulerCharBelow k a 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        classIntersectionNumber k X a a + eulerCharLinearForm k hdim (Additive.ofMul a) := by
  rw [eulerCharLinearForm_apply, toMul_ofMul]
  linarith [eulerCharBelow_add_eulerCharBelow_inv k hdim a]

/-- *The Euler characteristic is a numerical polynomial of degree at most two* (Stacks, Lemma
33.45.1 (0BEM)). For line-bundle classes {lean}`a`, {lean}`b` on a surface and integers {lean}`m`,
{lean}`n`,
$`2\chi(a^mb^n) = 2\chi(1) + m^2(a \cdot a) + 2mn(a \cdot b) + n^2(b \cdot b) + m\lambda(a) + n\lambda(b)`,
with $`\lambda` the linear part {name}`Chow.eulerCharLinearForm`. In particular the coefficient of
$`mn` in $`\chi(a^mb^n)` is $`a \cdot b`. -/
theorem two_mul_eulerCharBelow_zpow_mul_zpow (hdim : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) (m n : ℤ) :
    2 * LineBundleClass.eulerCharBelow k (a ^ m * b ^ n) 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        m ^ 2 * classIntersectionNumber k X a a + 2 * m * n * classIntersectionNumber k X a b +
        n ^ 2 * classIntersectionNumber k X b b +
        m * eulerCharLinearForm k hdim (Additive.ofMul a) +
        n * eulerCharLinearForm k hdim (Additive.ofMul b) := by
  rw [two_mul_eulerCharBelow k hdim]
  simp only [ofMul_mul, ofMul_zpow, map_add, map_zsmul, smul_eq_mul,
    classIntersectionNumber_mul_left k hdim, classIntersectionNumber_mul_right k hdim,
    classIntersectionNumber_zpow_left k hdim, classIntersectionNumber_zpow_right k hdim,
    classIntersectionNumber_comm b a]
  ring

/-- *The Euler characteristic of powers of a line bundle on a surface.* For a line-bundle class
{lean}`a` and an integer {lean}`n`, $`2\chi(a^n) = 2\chi(1) + n^2(a \cdot a) + n\lambda(a)`, with
$`\lambda` the linear part {name}`Chow.eulerCharLinearForm`. -/
theorem two_mul_eulerCharBelow_zpow (hdim : topologicalKrullDim X ≤ 2) (a : LineBundleClass X)
    (n : ℤ) :
    2 * LineBundleClass.eulerCharBelow k (a ^ n) 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        n ^ 2 * classIntersectionNumber k X a a +
        n * eulerCharLinearForm k hdim (Additive.ofMul a) := by
  simpa using two_mul_eulerCharBelow_zpow_mul_zpow k hdim a 1 n 0

/-- If a line-bundle class on a surface has positive self-intersection, the Euler characteristic
of its powers tends to infinity: $`\chi(a^n)` grows like $`n^2 (a \cdot a) / 2`. -/
theorem tendsto_eulerCharBelow_pow_atTop (hdim : topologicalKrullDim X ≤ 2)
    {a : LineBundleClass X} (ha : 0 < classIntersectionNumber k X a a) :
    Tendsto (fun n : ℕ ↦ LineBundleClass.eulerCharBelow k (a ^ n) 3) atTop atTop := by
  let c := LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3
  let l := eulerCharLinearForm k hdim (Additive.ofMul a)
  have hNat : Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLinear : Tendsto (fun n : ℕ ↦ (n : ℤ) * classIntersectionNumber k X a a + l)
      atTop atTop := tendsto_atTop_add_const_right _ l (hNat.atTop_mul_const' ha)
  refine Tendsto.atTop_of_const_mul₀ (c := (2 : ℤ)) two_pos ?_
  refine (tendsto_atTop_add_const_left _ (2 * c) (hNat.atTop_mul_atTop₀ hLinear)).congr ?_
  intro n
  rw [← zpow_natCast, two_mul_eulerCharBelow_zpow k hdim]
  dsimp only [c, l]
  ring

/-- If a line bundle {lean}`L` on a surface has positive self-intersection, then
$`\dim H^0(X, L^{\otimes n}) + \dim H^2(X, L^{\otimes n})` tends to infinity: it is at least the
Euler characteristic $`\chi(L^{\otimes n})`, which grows like $`n^2 (L \cdot L) / 2`. With Serre
duality $`H^2(X, L^{\otimes n}) \cong H^0(X, K \otimes L^{\otimes -n})^\vee` this is the first step
of the proof of the Hodge index theorem (Hartshorne, _Algebraic Geometry_, V.1.8). -/
theorem tendsto_finrank_cohomology_zero_add_finrank_cohomology_two
    (hdim : topologicalKrullDim X ≤ 2) {L : InvertibleSheaf X}
    (hL : 0 < classIntersectionNumber k X (LineBundleClass.mk L) (LineBundleClass.mk L)) :
    Tendsto (fun n : ℕ ↦ finrank k (Cohomology (TauCeti.tensorPow L n).obj 0) +
      finrank k (Cohomology (TauCeti.tensorPow L n).obj 2)) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℤ)]
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_eulerCharBelow_pow_atTop k hdim hL)
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.eulerCharBelow_mk,
    Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_two]
  push_cast
  linarith

end TauCeti.AlgebraicGeometry.Chow
