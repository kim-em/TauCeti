/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
import scripts.DocRoles

set_option doc.verso true

/-!
# Line bundle classes with the parallelogram law

Let $`G` be a group object of {name (full := CategoryTheory.Over)}`Over` $`S`, for instance a group
scheme over $`S`, and let $`c` be a class of line bundles on $`G` satisfying the parallelogram law
$`(x + y)^*c + (x - y)^*c + 2 \cdot 0^*c = 2(x^*c + y^*c)` (written multiplicatively in the code,
like the Picard group). This file derives the identities that the parallelogram law imposes on
pullbacks along multiples of a point and, when $`G` is commutative, on the pairing
$`\langle x, y\rangle_c = (x + y)^*c - x^*c - y^*c + 0^*c`.

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_inv_point)}`LineBundleClass.ParallelogramLaw.pullback_inv_point`:
  $`(-x)^*c = x^*c`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_zpow_point)}`LineBundleClass.ParallelogramLaw.pullback_zpow_point`:
  $`(n x)^*c = n^2 \cdot x^*c + (1 - n^2) \cdot 0^*c` for $`n \in \mathbb{Z}`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pairing_mul_mul_pairing_div)}`LineBundleClass.ParallelogramLaw.pairing_mul_mul_pairing_div`:
  $`\langle x + y, z\rangle_c + \langle x - y, z\rangle_c = 2\langle x, z\rangle_c`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pairing_pow_left)}`LineBundleClass.ParallelogramLaw.pairing_pow_left`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pairing_zpow_left)}`LineBundleClass.ParallelogramLaw.pairing_zpow_left`:
  $`\langle n x, y\rangle_c = n\langle x, y\rangle_c` for $`n \in \mathbb{N}` and
  $`n \in \mathbb{Z}`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_zpow_point_of_unit_eq_one)}`LineBundleClass.ParallelogramLaw.pullback_zpow_point_of_unit_eq_one`,
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_pow_point_of_unit_eq_one)}`LineBundleClass.ParallelogramLaw.pullback_pow_point_of_unit_eq_one`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_pow_id_of_unit_eq_one)}`LineBundleClass.ParallelogramLaw.pullback_pow_id_of_unit_eq_one`:
  when $`c` is trivial along the unit section, so that $`0^*c` is trivial,
  $`(n x)^*c = n^2 \cdot x^*c`, and in particular $`[m]^*c = m^2 c` for the multiplication $`[m]` by
  $`m \in \mathbb{N}` on $`G`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.pullback_pow_id_of_subsingleton)}`LineBundleClass.ParallelogramLaw.pullback_pow_id_of_subsingleton`:
  $`[m]^*c = m^2 c` over a base $`S` with trivial Picard group. This covers the spectrum of a local
  ring through the instance
  {name (scope := "TauCeti.AlgebraicGeometry.LineBundle.LocalRing")}`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isLocalRing`.

The parallelogram law for $`c` says that the normalised pullback $`x \mapsto x^*c - 0^*c`, a
function from the $`T`-points of $`G` to $`\operatorname{Pic}(T)`, satisfies the parallelogram law;
its polarisation is the pairing. The identities above are then the general facts on such functions
in {module}`TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram`, none of which needs $`2` to be
invertible or $`\operatorname{Pic}(T)` to be free of $`2`-torsion.

The parallelogram law holds for symmetric classes on abelian schemes by the theorem of the cube;
assuming it instead, the identities above hold for every group object, commutative for those
about the pairing.

## References

* D. Mumford, _Abelian varieties_, Section 6, where the same identities are derived from the
  theorem of the cube to compute $`[n]^*L` for a line bundle $`L` on an abelian variety.
* The statements follow the folder
  [grh-compact](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
  of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  ([Lib/Shimura/ThetaGroup/SectionLifts.lean][SectionLifts]: the source's lemma that the pairing of
  a sum plus the pairing of a difference is twice the pairing, the source's lemma on the pairing of
  a natural multiple, the source's lemma on pullback along a natural multiple).

[SectionLifts]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Shimura/ThetaGroup/SectionLifts.lean
-/

public section

open CategoryTheory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

namespace LineBundleClass

namespace ParallelogramLaw

universe u

section Group

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S} [GrpObj G] {c : LineBundleClass G.left}

/-- The normalised pullback $`x \mapsto x^*c - 1^*c` on the {lean}`T`-points of {lean}`G`, as a
function between the additive groups of {lean}`T`-points and of classes on {lean}`T`; the
parallelogram law for {lean}`c` is the parallelogram law for this function. -/
private noncomputable def normPullback (c : LineBundleClass G.left) (T : Over S) :
    Additive (T ⟶ G) → Additive (LineBundleClass T.left) :=
  fun x ↦ Additive.ofMul (pullback (Additive.toMul x).left c / pullback (1 : T ⟶ G).left c)

private lemma normPullback_ofMul (c : LineBundleClass G.left) {T : Over S} (x : T ⟶ G) :
    normPullback c T (Additive.ofMul x) =
      Additive.ofMul (pullback x.left c / pullback (1 : T ⟶ G).left c) :=
  (rfl)

private lemma normPullback_zero (c : LineBundleClass G.left) (T : Over S) :
    normPullback c T 0 = 0 := by
  rw [← ofMul_one, normPullback_ofMul, div_self', ofMul_one]

private lemma normPullback_parallelogram (hc : ParallelogramLaw c) (T : Over S)
    (x y : Additive (T ⟶ G)) :
    normPullback c T (x + y) + normPullback c T (x - y) =
      2 • normPullback c T x + 2 • normPullback c T y := by
  induction x using Additive.rec with | _ x
  induction y using Additive.rec with | _ y
  have h := congrArg Additive.ofMul ((parallelogramLaw_iff c).1 hc T x y)
  rw [← ofMul_mul, ← ofMul_div, normPullback_ofMul, normPullback_ofMul, normPullback_ofMul,
    normPullback_ofMul]
  simp only [ofMul_mul, ofMul_div, ofMul_pow] at h ⊢
  linear_combination (norm := module) h

-- The `@[simp]` lemmas of this section fire under `simp [hc]`, which discharges their side
-- condition `ParallelogramLaw c`.
/-- A class satisfying the parallelogram law is symmetric: $`(x^{-1})^*c = x^*c`, additively
$`(-x)^*c = x^*c`. -/
@[simp]
lemma pullback_inv_point (hc : ParallelogramLaw c) {T : Over S} (x : T ⟶ G) :
    pullback (x⁻¹).left c = pullback x.left c := by
  have h := QuadraticMap.map_neg_of_parallelogram (normPullback_parallelogram hc T)
    (Additive.ofMul x)
  rw [← ofMul_inv, normPullback_ofMul, normPullback_ofMul] at h
  exact div_left_injective (Additive.ofMul.injective h)

/-- Pullback along an integer power of a point: $`(x^n)^*c = (x^*c)^{n^2} \cdot (1^*c)^{1 - n^2}`,
additively $`(n x)^*c = n^2 \cdot x^*c + (1 - n^2) \cdot 0^*c`. -/
lemma pullback_zpow_point (hc : ParallelogramLaw c) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    pullback (x ^ n).left c =
      pullback x.left c ^ (n ^ 2) * pullback (1 : T ⟶ G).left c ^ (1 - n ^ 2) := by
  have h := QuadraticMap.map_zsmul_of_parallelogram (normPullback_zero c T)
    (normPullback_parallelogram hc T) n (Additive.ofMul x)
  rw [← ofMul_zpow, normPullback_ofMul, normPullback_ofMul] at h
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_zpow] at h ⊢
  linear_combination (norm := module) h

variable [IsCommMonObj G]

/-- The polarisation of the normalised pullback is the pairing. -/
private lemma polar_normPullback (c : LineBundleClass G.left) {T : Over S} (x y : T ⟶ G) :
    _root_.QuadraticMap.polar (normPullback c T) (Additive.ofMul x) (Additive.ofMul y) =
      Additive.ofMul (pairing c x y) := by
  rw [_root_.QuadraticMap.polar, ← ofMul_mul, normPullback_ofMul, normPullback_ofMul,
    normPullback_ofMul, pairing_def]
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

/-- The parallelogram law for the pairing in its first argument:
$`\langle x y, z\rangle_c \cdot \langle x / y, z\rangle_c = \langle x, z\rangle_c^2`, additively
$`\langle x + y, z\rangle_c + \langle x - y, z\rangle_c = 2\langle x, z\rangle_c`. -/
lemma pairing_mul_mul_pairing_div (hc : ParallelogramLaw c) {T : Over S} (x y z : T ⟶ G) :
    pairing c (x * y) z * pairing c (x / y) z = pairing c x z ^ 2 := by
  have h := QuadraticMap.polar_add_add_polar_sub_of_parallelogram
    (normPullback_parallelogram hc T) (Additive.ofMul x) (Additive.ofMul y) (Additive.ofMul z)
  rw [← ofMul_mul, ← ofMul_div, polar_normPullback, polar_normPullback, polar_normPullback,
    ← ofMul_mul, ← ofMul_pow] at h
  exact Additive.ofMul.injective h

/-- The pairing is a power map in its first argument:
$`\langle x^n, y\rangle_c = \langle x, y\rangle_c^n`, additively
$`\langle n x, y\rangle_c = n\langle x, y\rangle_c`. -/
@[simp]
lemma pairing_pow_left (hc : ParallelogramLaw c) {T : Over S} (x y : T ⟶ G) (n : ℕ) :
    pairing c (x ^ n) y = pairing c x y ^ n := by
  have h := QuadraticMap.polar_nsmul_left_of_parallelogram (normPullback_parallelogram hc T)
    (normPullback_zero c T) n (Additive.ofMul x) (Additive.ofMul y)
  rw [← ofMul_pow, polar_normPullback, polar_normPullback, ← ofMul_pow] at h
  exact Additive.ofMul.injective h

/-- The pairing is an integer power map in its first argument:
$`\langle x^n, y\rangle_c = \langle x, y\rangle_c^n`, additively
$`\langle n x, y\rangle_c = n\langle x, y\rangle_c` for $`n \in \mathbb{Z}`. -/
@[simp]
lemma pairing_zpow_left (hc : ParallelogramLaw c) {T : Over S} (x y : T ⟶ G) (n : ℤ) :
    pairing c (x ^ n) y = pairing c x y ^ n := by
  have h := QuadraticMap.polar_zsmul_left_of_parallelogram (normPullback_parallelogram hc T)
    (normPullback_zero c T) n (Additive.ofMul x) (Additive.ofMul y)
  rw [← ofMul_zpow, polar_normPullback, polar_normPullback, ← ofMul_zpow] at h
  exact Additive.ofMul.injective h

end Group

section UnitTrivial

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S} [GrpObj G] {c : LineBundleClass G.left}

/-- For a class trivial along the unit section, pullback along an integer power of a point is the
power with the squared exponent: $`(x^n)^*c = (x^*c)^{n^2}`, additively
$`(n x)^*c = n^2 \cdot x^*c`. -/
lemma pullback_zpow_point_of_unit_eq_one (hc : ParallelogramLaw c)
    (hunit : pullback η[G].left c = 1) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    pullback (x ^ n).left c = pullback x.left c ^ (n ^ 2) := by
  rw [hc.pullback_zpow_point, pullback_one_point hunit, one_zpow, _root_.mul_one]

/-- For a class trivial along the unit section, pullback along a natural power of a point is the
power with the squared exponent: $`(x^n)^*c = (x^*c)^{n^2}`, additively
$`(n x)^*c = n^2 \cdot x^*c`. -/
lemma pullback_pow_point_of_unit_eq_one (hc : ParallelogramLaw c)
    (hunit : pullback η[G].left c = 1) {T : Over S} (x : T ⟶ G) (n : ℕ) :
    pullback (x ^ n).left c = pullback x.left c ^ (n ^ 2) := by
  have h := hc.pullback_zpow_point_of_unit_eq_one hunit x n
  rwa [zpow_natCast, ← Nat.cast_pow, zpow_natCast] at h

/-- For a class trivial along the unit section, pullback along the multiplication $`[m]` by
$`m \in \mathbb{N}` is the $`m^2`-th power: $`[m]^*c = c^{m^2}`, additively $`[m]^*c = m^2 c`. Here
$`[m]` is the {lean}`m`-th power of the tautological point {lean}`𝟙 G`, the identity morphism of
{lean}`G` viewed as a {lean}`G`-point of {lean}`G`. -/
lemma pullback_pow_id_of_unit_eq_one (hc : ParallelogramLaw c)
    (hunit : pullback η[G].left c = 1) (m : ℕ) :
    pullback (𝟙 G ^ m).left c = c ^ (m ^ 2) := by
  rw [hc.pullback_pow_point_of_unit_eq_one hunit, Over.id_left, pullback_id]

/-- Over a base with trivial Picard group, such as the spectrum of a local ring, pullback along the
multiplication $`[m]` by $`m \in \mathbb{N}` is the $`m^2`-th power: $`[m]^*c = c^{m^2}`, additively
$`[m]^*c = m^2 c`. -/
lemma pullback_pow_id_of_subsingleton [Subsingleton (LineBundleClass S)]
    (hc : ParallelogramLaw c) (m : ℕ) : pullback (𝟙 G ^ m).left c = c ^ (m ^ 2) :=
  -- The class pulled back along the unit section lives on the base, whose Picard group is trivial.
  hc.pullback_pow_id_of_unit_eq_one (Subsingleton.elim (α := LineBundleClass S) _ _) m

end UnitTrivial

end ParallelogramLaw

end LineBundleClass

end AlgebraicGeometry

end TauCeti
