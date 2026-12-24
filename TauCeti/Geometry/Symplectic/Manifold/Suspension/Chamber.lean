/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.HyperbolicPair
import TauCeti.LinearAlgebra.QuadraticForm.LightCone
import scripts.DocRoles

set_option doc.verso true

/-!
# Line labels and chambers of a symplectic suspension with $`b_1 = 1`

Let $`\varphi` be an area-preserving diffeomorphism of a closed connected oriented surface $`F` of
genus $`g`, let $`Y_{\varphi}` be its mapping torus, with $`b_1(Y_{\varphi}) = 1`, and let
$`X = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry the symplectic form
$`\Omega = ds \land dt + \omega_v`. Choose a lift $`v \in H^2(Y_{\varphi}; \mathbb{Z})` with
$`\langle v, [F]\rangle = 1`, pulled back to $`X`, and put $`t = [ds \land dt]`. Their intersection
numbers are those of a hyperbolic pair:

$`v \cdot v = 0`, $`t \cdot t = 0`, $`v \cdot t = t \cdot v = 1`.

Modulo torsion the canonical class is $`\kappa = (2g - 2) v` and the cohomology class of the
symplectic form is $`[\Omega] = t + L v` with $`L > 0`. A Seiberg–Witten line label
$`e \in H^2(X; \mathbb{Z})` is written $`e = a v + c t` modulo torsion, and $`q = a + 1 - g`. The
determinant line of the twisted $`\operatorname{Spin}^c` structure has class $`l = 2e - \kappa`, and
the real dimension of its moduli space is $`d(e) = e \cdot e - \kappa \cdot e`. This file proves the
numerical identities

$`l = 2q v + 2c t` (modulo torsion), $`d(e) = 2cq`, $`l \cdot t = 2q`,
$`l \cdot [\Omega] = 2(q + L c)`,

and that $`l \cdot [\Omega]` has the sign of $`c` when $`c \ne 0` and $`d(e) \ge 0`. A pullback
label $`p^* e_Y` has $`c = 0` and so $`d(e) = 0`.

The Seiberg–Witten wall coordinate of the unperturbed equations for a metric $`g` is
$`w(g, 0) = -2\pi l \cdot [\omega_g]`, where $`\omega_g` is a self-dual harmonic form, normalized so
that $`[\omega_g]` pairs positively with $`[\Omega]`. When $`g` is compatible with $`\Omega`,
$`\omega_g` is a positive multiple of $`\Omega`. For an arbitrary metric, such as a product metric
$`ds^2 + g_Y` with any metric $`g_Y` on $`Y_{\varphi}`, $`\omega_g` need not be a multiple of
$`\Omega`, but $`[\omega_g]` still has positive square and lies in the same half of the positive
cone as $`[\Omega]`. Since the intersection form has $`b_2^+ = 1`
({name}`LinearMap.BilinForm.sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span`) and
$`l \cdot l = 4 d(e) \ge 0`, the light-cone lemma {name}`QuadraticForm.sign_polar_eq_sign_polar`
shows that $`l \cdot [\omega_g]` has the sign of $`c` as well. So, for every metric, the unperturbed
equations of a nonpullback label ($`c \ne 0`) of nonnegative dimension lie in the chamber where $`w`
has the sign of $`-c`.

The half of the positive cone used here does not depend on $`L`. Modulo torsion a real class of
positive square is $`y = \alpha t + \beta v` with $`\alpha\beta > 0`, and it pairs positively with
$`t + L v`, $`L > 0`, exactly when $`\alpha, \beta > 0`, that is, when $`y \cdot t > 0`
({name}`LinearMap.BilinForm.baseChange_apply_tmul_add_smul_tmul_pos_iff`). So the chamber statement
holds for every class of positive square pairing positively with $`t`
({forward}`TauCeti.SmoothMappingTorus.sign_baseChange_tmul_two_smul_sub_apply_of_pos`), with no
choice of the coefficient $`L` of $`[\Omega]`.

Every class $`x = a v + c t` (modulo torsion) also has even square $`x \cdot x = 2ac`
({name}`LinearMap.BilinForm.apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub`). When $`v` and $`t`
span $`H^2(X; \mathbb{Z})` modulo torsion, the intersection form of $`X` is therefore even
({name}`LinearMap.BilinForm.even_apply_self_of_isOfFinAddOrder_span`); in particular no class has
square $`-1`. On an even form the determinant class $`l = 2e - \kappa` is characteristic, for every
label $`e`: $`l \cdot x \equiv 0 \equiv x \cdot x` modulo $`2`, since
$`\kappa \cdot x = (2g - 2) v \cdot x`
({forward}`TauCeti.SmoothMappingTorus.isCharacteristic_two_smul_sub`). This is the condition under
which $`\langle l \smile a \smile b, [X]\rangle / 2` defines the Seiberg–Witten wall class.

The statements are about an arbitrary $`\mathbb{Z}`-valued bilinear form $`B` on an abelian group
$`H`, playing the role of the intersection form on $`H^2(X; \mathbb{Z})`. The statements take any
{name}`Module` (over ℤ, on $`H`) instance, such as the one on a cohomology group, which agrees with
the default {name}`AddCommGroup.toIntModule` only propositionally. Torsion is retained: the classes
$`e` and $`\kappa` are only assumed to agree with their coordinate expressions up to elements of
finite order, which every $`\mathbb{Z}`-valued bilinear form annihilates.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.isOfFinAddOrder_two_smul_sub_sub`: $`l = 2q v + 2c t` modulo
  torsion.
* {forward}`TauCeti.SmoothMappingTorus.apply_self_sub_apply_canonical_eq`: $`d(e) = 2cq`.
* {forward}`TauCeti.SmoothMappingTorus.apply_two_smul_sub_right_eq`: $`l \cdot t = 2q`.
* {forward}`TauCeti.SmoothMappingTorus.isCharacteristic_two_smul_sub`: on an even form, $`l` is
  characteristic.
* {forward}`TauCeti.SmoothMappingTorus.apply_two_smul_sub_add_mul_apply_eq`:
  $`l \cdot [\Omega] = 2(q + L c)`.
* {forward}`TauCeti.SmoothMappingTorus.sign_apply_two_smul_sub_add_mul_apply`: for $`c \ne 0`,
  $`d(e) \ge 0` and $`L > 0`, the sign of $`l \cdot [\Omega]` is the sign of $`c`.
* {forward}`TauCeti.SmoothMappingTorus.sign_baseChange_tmul_two_smul_sub_apply`: under the same
  hypotheses, for a hyperbolic pair spanning $`H` modulo torsion, the sign of $`l \cdot y` is the
  sign of $`c` for every real class $`y` with $`y \cdot y > 0` and $`y \cdot [\Omega] > 0`.
* {forward}`TauCeti.SmoothMappingTorus.sign_baseChange_tmul_two_smul_sub_apply_of_pos`: the sign of
  $`l \cdot y` is the sign of $`c` for every real class $`y` with $`y \cdot y > 0` and
  $`y \cdot t > 0`.

## References

* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158.
-/

public section

open LinearMap (BilinForm)
open scoped TensorProduct

namespace TauCeti

namespace SmoothMappingTorus

variable {H : Type*} [AddCommGroup H] [Module ℤ H] {B : BilinForm ℤ H} {v t e κ : H} {a c g : ℤ}

omit [Module ℤ H] in
/-- The determinant class $`l = 2e - \kappa` of the label $`e = a v + c t` is $`2q v + 2c t` modulo
torsion, where $`\kappa = (2g - 2) v` and $`q = a + 1 - g`. -/
theorem isOfFinAddOrder_two_smul_sub_sub (he : IsOfFinAddOrder (e - (a • v + c • t)))
    (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v)) :
    IsOfFinAddOrder ((2 : ℤ) • e - κ - ((2 * (a + 1 - g)) • v + (2 * c) • t)) := by
  have h := (he.zsmul (i := 2)).add hκ.neg
  convert h using 1
  simp only [smul_sub, smul_add, smul_smul, neg_sub, add_smul, sub_smul, mul_add, mul_sub,
    mul_one]
  abel

/-- The dimension $`d(e) = e \cdot e - \kappa \cdot e` of the label $`e = a v + c t` is $`2cq`,
where $`\kappa = (2g - 2) v` and $`q = a + 1 - g`. -/
theorem apply_self_sub_apply_canonical_eq (hv : B v v = 0) (ht : B t t = 0) (hvt : B v t = 1)
    (htv : B t v = 1) (he : IsOfFinAddOrder (e - (a • v + c • t)))
    (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v)) :
    B e e - B κ e = 2 * c * (a + 1 - g) := by
  rw [B.apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub hv ht hvt htv he,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_left hκ,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_right he]
  simp only [map_add, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hv, hvt]
  ring

/-- The pairing of the determinant class $`l = 2e - \kappa` with {lean}`t` is $`l \cdot t = 2q`,
where $`e = a v + c t`, $`\kappa = (2g - 2) v` and $`q = a + 1 - g`. Only $`t \cdot t = 0` and
$`v \cdot t = 1` are needed. -/
theorem apply_two_smul_sub_right_eq (ht : B t t = 0) (hvt : B v t = 1)
    (he : IsOfFinAddOrder (e - (a • v + c • t))) (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v)) :
    B ((2 : ℤ) • e - κ) t = 2 * (a + 1 - g) := by
  rw [B.apply_eq_apply_of_isOfFinAddOrder_sub_left (isOfFinAddOrder_two_smul_sub_sub he hκ)]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ht, hvt]
  ring

/-- *The determinant class is characteristic on an even form.* If every square $`x \cdot x` is even
and $`\kappa = (2g - 2) v` modulo torsion, then $`l = 2e - \kappa` is characteristic:
$`l \cdot x \equiv x \cdot x` modulo $`2` for every {lean}`x`, whatever the label {lean}`e`. -/
theorem isCharacteristic_two_smul_sub (heven : ∀ x, Even (B x x))
    (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v)) : B.IsCharacteristic ((2 : ℤ) • e - κ) :=
  BilinForm.isCharacteristic_of_isOfFinAddOrder_sub_two_smul (fun x ↦ (heven x).two_dvd)
    (y := e - (g - 1) • v) (by
      convert hκ.neg using 1
      rw [two_smul, show 2 * g - 2 = (g - 1) + (g - 1) by ring, add_zsmul]
      abel)

/-- The pairing of the determinant class $`l = 2e - \kappa` with $`[\Omega] = t + L v` is
$`2(q + L c)`, where $`e = a v + c t`, $`\kappa = (2g - 2) v` and $`q = a + 1 - g`. The coefficient
{lean}`L` lies in any commutative ring, typically $`\mathbb{R}`. -/
theorem apply_two_smul_sub_add_mul_apply_eq {R : Type*} [CommRing R] (hv : B v v = 0)
    (ht : B t t = 0) (hvt : B v t = 1) (htv : B t v = 1)
    (he : IsOfFinAddOrder (e - (a • v + c • t))) (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v))
    (L : R) :
    (B ((2 : ℤ) • e - κ) t : R) + L * B ((2 : ℤ) • e - κ) v = 2 * ((a + 1 - g : ℤ) + L * c) := by
  rw [apply_two_smul_sub_right_eq ht hvt he hκ,
    B.apply_eq_apply_of_isOfFinAddOrder_sub_left (isOfFinAddOrder_two_smul_sub_sub he hκ)]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv, htv]
  push_cast
  ring

/-- For a nonpullback label $`e = a v + c t` ($`c \ne 0`) of nonnegative dimension, the pairing of
$`l = 2e - \kappa` with $`[\Omega] = t + L v`, $`L > 0`, has the sign of {lean}`c`. -/
theorem sign_apply_two_smul_sub_add_mul_apply {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (hv : B v v = 0) (ht : B t t = 0) (hvt : B v t = 1) (htv : B t v = 1)
    (he : IsOfFinAddOrder (e - (a • v + c • t))) (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v))
    (hc : c ≠ 0) (hd : 0 ≤ B e e - B κ e) {L : R} (hL : 0 < L) :
    SignType.sign ((B ((2 : ℤ) • e - κ) t : R) + L * B ((2 : ℤ) • e - κ) v) = SignType.sign c := by
  rw [apply_two_smul_sub_add_mul_apply_eq hv ht hvt htv he hκ]
  rw [apply_self_sub_apply_canonical_eq hv ht hvt htv he hκ] at hd
  rcases hc.lt_or_gt with hc | hc
  · have hq : a + 1 - g ≤ 0 := by nlinarith
    have hq' : ((a + 1 - g : ℤ) : R) ≤ 0 := by exact_mod_cast hq
    have hc' : (c : R) < 0 := by exact_mod_cast hc
    rw [sign_neg hc, sign_neg (by nlinarith)]
  · have hq : 0 ≤ a + 1 - g := by nlinarith
    have hq' : 0 ≤ ((a + 1 - g : ℤ) : R) := by exact_mod_cast hq
    have hc' : 0 < (c : R) := by exact_mod_cast hc
    rw [sign_pos hc, sign_pos (by nlinarith)]

/-- *The chamber of a nonpullback label is the same for every metric.* Let $`v, t` be a hyperbolic
pair spanning {lean}`H` modulo torsion, and let $`e = a v + c t` be a label with $`c \ne 0` and
$`d(e) \ge 0`. Let {lean}`y` be a class of $`\mathbb{k} \otimes_{\mathbb{Z}} H` with
$`y \cdot y > 0` which pairs positively with $`[\Omega] = t + L v`, $`L > 0`; for
$`\mathbb{k} = \mathbb{R}` this is the class $`[\omega_g]` of a self-dual harmonic form of any
metric {lean}`g`, normalized to pair positively with $`[\Omega]`. Then $`l \cdot y`, with
$`l = 2e - \kappa`, has the sign of {lean}`c`.

In the wall coordinate $`w(g, 0) = -2\pi l \cdot [\omega_g]` of the unperturbed equations, this says
that $`w(g, 0)` has the sign of $`-c` for every metric {lean}`g`. -/
theorem sign_baseChange_tmul_two_smul_sub_apply {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (hv : B v v = 0) (ht : B t t = 0) (hvt : B v t = 1)
    (htv : B t v = 1) (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t)))
    (he : IsOfFinAddOrder (e - (a • v + c • t))) (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v))
    (hc : c ≠ 0) (hd : 0 ≤ B e e - B κ e) {L : 𝕜} (hL : 0 < L) {y : 𝕜 ⊗[ℤ] H}
    (hy : 0 < B.baseChange 𝕜 y y)
    (hyΩ : 0 < B.baseChange 𝕜 y ((1 : 𝕜) ⊗ₜ t + L • (1 : 𝕜) ⊗ₜ v)) :
    SignType.sign (B.baseChange 𝕜 ((1 : 𝕜) ⊗ₜ ((2 : ℤ) • e - κ)) y) = SignType.sign c := by
  set Bk := B.baseChange 𝕜
  set Q := Bk.toQuadraticMap
  set Ω := (1 : 𝕜) ⊗ₜ[ℤ] t + L • (1 : 𝕜) ⊗ₜ[ℤ] v
  have := BilinForm.finiteDimensional_tensorProduct_of_isOfFinAddOrder_span (𝕜 := 𝕜) ht hvt htv
    hspan
  have hsymm : Bk.IsSymm :=
    BilinForm.isSymm_baseChange_of_isOfFinAddOrder_span (hvt.trans htv.symm) hspan
  have hpolar := hsymm.polar_toQuadraticMap
  have hone (x z : H) : Bk ((1 : 𝕜) ⊗ₜ x) ((1 : 𝕜) ⊗ₜ z) = B x z := by
    simp [Bk]
  have hl := isOfFinAddOrder_two_smul_sub_sub he hκ
  -- `l · l = 4 d(e) ≥ 0` and `l · v = 2c ≠ 0`.
  have hx : 0 ≤ Q ((1 : 𝕜) ⊗ₜ ((2 : ℤ) • e - κ)) := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hone,
      B.apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub hv ht hvt htv hl]
    rw [apply_self_sub_apply_canonical_eq hv ht hvt htv he hκ] at hd
    exact_mod_cast (by nlinarith : (0 : ℤ) ≤ 2 * (2 * (a + 1 - g)) * (2 * c))
  have hx0 : (1 : 𝕜) ⊗ₜ[ℤ] ((2 : ℤ) • e - κ) ≠ 0 := by
    intro h0
    have h := hone ((2 : ℤ) • e - κ) v
    rw [h0, map_zero, LinearMap.zero_apply, B.apply_eq_apply_of_isOfFinAddOrder_sub_left hl] at h
    have h2 : 2 * c = 0 := by simpa [hv, htv] using h.symm
    omega
  have hΩ : 0 < Q Ω := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply,
      BilinForm.baseChange_apply_tmul_add_smul_tmul_self hv ht hvt htv]
    positivity
  have hxΩ : Bk ((1 : 𝕜) ⊗ₜ ((2 : ℤ) • e - κ)) Ω =
      (B ((2 : ℤ) • e - κ) t : 𝕜) + L * B ((2 : ℤ) • e - κ) v := by
    simp only [Bk, Ω, map_add, map_smul, BilinForm.baseChange_tmul, smul_eq_mul, mul_one,
      zsmul_eq_mul]
  -- Light-cone lemma for `B_𝕜`, of positive index one: since `l · l ≥ 0` and `l ≠ 0`, `l · y`
  -- has the same sign as `l · [Ω]`, which is the sign of `c`.
  have key := QuadraticForm.sign_polar_eq_sign_polar (Q := Q)
    (BilinForm.nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_span ht hvt htv hspan)
    (BilinForm.sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span hv ht hvt htv
      hspan).le hx hx0 hΩ (z := y) (by rwa [LinearMap.BilinMap.toQuadraticMap_apply])
    (by rw [hpolar, hsymm.eq]; positivity)
  rw [hpolar, hpolar, sign_mul, sign_mul, hxΩ,
    sign_apply_two_smul_sub_add_mul_apply hv ht hvt htv he hκ hc hd hL] at key
  simpa using key.symm

/-- *The chamber of a nonpullback label, in the half of the positive cone containing {lean}`t`.* Let
$`v, t` be a hyperbolic pair spanning {lean}`H` modulo torsion, and let $`e = a v + c t` be a label
with $`c \ne 0` and $`d(e) \ge 0`. For every class {lean}`y` of $`\mathbb{k} \otimes_{\mathbb{Z}} H`
with $`y \cdot y > 0` and $`y \cdot t > 0`, the pairing $`l \cdot y`, with $`l = 2e - \kappa`, has
the sign of {lean}`c`. These are the classes {lean}`y` of positive square pairing positively with
$`t + L v` for one, or every, $`L > 0`
({name}`LinearMap.BilinForm.baseChange_apply_tmul_add_smul_tmul_pos_iff`), so this is
{name}`TauCeti.SmoothMappingTorus.sign_baseChange_tmul_two_smul_sub_apply` without a choice of $`L`.

In the wall coordinate $`w(g, 0) = -2\pi l \cdot [\omega_g]` of the unperturbed equations, this says
that $`w(g, 0)` has the sign of $`-c` for every metric {lean}`g` whose class $`[\omega_g]` is
normalized to pair positively with {lean}`t`. -/
theorem sign_baseChange_tmul_two_smul_sub_apply_of_pos {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (hv : B v v = 0) (ht : B t t = 0) (hvt : B v t = 1)
    (htv : B t v = 1) (hspan : ∀ x : H, ∃ a c : ℤ, IsOfFinAddOrder (x - (a • v + c • t)))
    (he : IsOfFinAddOrder (e - (a • v + c • t))) (hκ : IsOfFinAddOrder (κ - (2 * g - 2) • v))
    (hc : c ≠ 0) (hd : 0 ≤ B e e - B κ e) {y : 𝕜 ⊗[ℤ] H} (hy : 0 < B.baseChange 𝕜 y y)
    (hyt : 0 < B.baseChange 𝕜 y ((1 : 𝕜) ⊗ₜ t)) :
    SignType.sign (B.baseChange 𝕜 ((1 : 𝕜) ⊗ₜ ((2 : ℤ) • e - κ)) y) = SignType.sign c :=
  sign_baseChange_tmul_two_smul_sub_apply hv ht hvt htv hspan he hκ hc hd one_pos hy
    ((BilinForm.baseChange_apply_tmul_add_smul_tmul_pos_iff hv ht hvt htv hspan one_pos hy).2 hyt)

end SmoothMappingTorus

end TauCeti
