/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.Topology.Algebra.Affine
public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic
public import TauCeti.Analysis.Normed.Module.Basic
public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol
public import TauCeti.Analysis.Pseudodifferential.PolarDecomposition
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The external product of two homogeneous symbols

Let $`\sigma_P(x, \xi) : V_0 \to V_1` and $`\sigma_Q(y, \eta) : W_0 \to W_1` be principal symbols of
two elliptic operators of order $`1` on two bases, normalized so that
$`\sigma_P^* \sigma_P = \sigma_P \sigma_P^* = \|\xi\|^2` and
$`\sigma_Q^* \sigma_Q = \sigma_Q \sigma_Q^* = \|\eta\|^2`. Their external product is the symbol on
the product base

$`A = [[\sigma_P \otimes 1, -(1 \otimes \sigma_Q^*)], [1 \otimes \sigma_Q, \sigma_P^* \otimes 1]] : (V_0 \otimes W_0) \oplus (V_1 \otimes W_1) \to (V_1 \otimes W_0) \oplus (V_0 \otimes W_1)`

({name}`ContinuousLinearMap.externalProductBlock`), which satisfies
$`A^* A = A A^* = \|\xi\|^2 + \|\eta\|^2`. It is positively homogeneous of degree $`1` in
$`(\xi, \eta)`, but it need not be smooth away from $`(\xi, \eta) = 0`: a homogeneous symbol is only
assumed smooth off its zero covector, so the entries of $`A` need not be smooth along the axes
$`\xi = 0` and $`\eta = 0`.

The remedy is a _conic cutoff_ $`\chi : \mathbb{R} \to \mathbb{R}` ({forward}`TauCeti.ConicCutoff`),
smooth with values in $`[0, 1]`, vanishing on $`t \le 1/4` and equal to $`1` on $`t \ge 1/2`.
Writing $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`, replace $`\sigma_P` by
$`\chi(\|\xi\|^2 / \rho^2) \sigma_P` and $`\sigma_Q` by $`\chi(\|\eta\|^2 / \rho^2) \sigma_Q`
({forward (full := TauCeti.HomogeneousSymbol.conicCutoffFst)}`HomogeneousSymbol.conicCutoffFst` and
{forward (full := TauCeti.HomogeneousSymbol.conicCutoffSnd)}`HomogeneousSymbol.conicCutoffSnd`).
Each factor now vanishes near the axis on which it may be singular, so it is smooth on all of
$`(\xi, \eta) \ne 0`, and the cut-off external product $`A_{\chi}`
({forward (full := TauCeti.HomogeneousSymbol.externalProduct)}`HomogeneousSymbol.externalProduct`)
is a homogeneous symbol on the product base. The cutoffs keep it elliptic: since
$`\|\xi\|^2 / \rho^2 + \|\eta\|^2 / \rho^2 = 1`, at least one of the two cutoffs equals $`1`, and

$`A_{\chi}^* A_{\chi} = A_{\chi} A_{\chi}^* = \chi(\|\xi\|^2 / \rho^2)^2 \|\xi\|^2 + \chi(\|\eta\|^2 / \rho^2)^2 \|\eta\|^2`,

a scalar between $`\rho^2 / 2` and $`\rho^2`. So $`A_{\chi}` is an elliptic homogeneous symbol of
degree $`1` on the product. The first cut-off factor agrees with $`\sigma_P` on the cone
$`\|\xi\| \ge \|\eta\|`, and the second with $`\sigma_Q` on the cone $`\|\eta\| \ge \|\xi\|`.

Interpolating each cutoff coefficient from $`1` to its $`\chi` value, $`c = (1 - t) + t \chi`, joins
the uncut product $`A` at $`t = 0` to $`A_{\chi}` at $`t = 1`
({forward (full := TauCeti.HomogeneousSymbol.externalProductHomotopy)}`HomogeneousSymbol.externalProductHomotopy`).
For factors of positive degree, which are continuous across their own zero covector
({name (full := TauCeti.HomogeneousSymbol.continuous_coefficient)}`HomogeneousSymbol.continuous_coefficient`),
this homotopy is jointly continuous in the time and the covector $`(\xi, \eta) \ne 0`, and it is
homogeneous of the same degree at each time. Since $`c \ge \chi` for $`t \le 1`, the lower bound
above persists: for normalized factors, every $`H_t` with $`t \in [0, 1]` satisfies the same
ellipticity bounds $`\rho^2 \|w\|^2 \le 2 \|H_t w\|^2` and $`\rho^2 \|w\|^2 \le 2 \|H_t^* w\|^2` as
$`A_{\chi}`.

The normalization is not needed for ellipticity. For elliptic factors $`a` and $`b` between
finite-dimensional fibres, $`A_{\chi}` is elliptic
({forward (full := TauCeti.HomogeneousSymbol.IsElliptic.externalProduct)}`HomogeneousSymbol.IsElliptic.externalProduct`)
and so is every $`H_t`
({forward (full := TauCeti.HomogeneousSymbol.IsElliptic.isInvertible_externalProductHomotopy)}`HomogeneousSymbol.IsElliptic.isInvertible_externalProductHomotopy`):
at a covector $`(\xi, \eta) \ne 0` one of the cutoffs is $`1`, say the first, so $`\xi \ne 0`, the
first factor of the block is the invertible value $`a (x, \xi)`, and a block with an invertible
factor is invertible ({name}`ContinuousLinearMap.isInvertible_externalProductBlock_of_left`). This
makes $`A_{\chi}` independent of the two choices made in its construction, up to homotopy through
elliptic symbols:

* *the cutoff*: the convex combinations $`\chi_s = (1 - s) \chi_0 + s \chi_1`, $`s \in [0, 1]`, of
  two conic cutoffs are conic cutoffs
  ({forward (full := TauCeti.ConicCutoff.lineMap)}`ConicCutoff.lineMap`), so
  $`s \mapsto a \boxtimes_{\chi_s} b` joins the two cut-off external products through elliptic
  symbols, continuously in $`s`
  ({forward (full := TauCeti.HomogeneousSymbol.continuousOn_coefficient_externalProduct_conicCutoffLineMap)}`HomogeneousSymbol.continuousOn_coefficient_externalProduct_conicCutoffLineMap`);
* *the normalization*: the straight lines from elliptic factors to their normalizations
  $`\|\xi\|^m U_a` and $`\|\eta\|^m U_b`
  ({name (full := TauCeti.HomogeneousSymbol.normalize)}`HomogeneousSymbol.normalize`) consist of
  elliptic symbols, so their cut-off external products join $`a \boxtimes_{\chi} b` to the cut-off
  external product of the normalized factors through elliptic symbols
  ({forward (full := TauCeti.HomogeneousSymbol.IsElliptic.externalProduct_lineMap_normalize)}`HomogeneousSymbol.IsElliptic.externalProduct_lineMap_normalize`),
  continuously in the time
  ({forward (full := TauCeti.HomogeneousSymbol.continuousOn_coefficient_externalProduct_lineMap)}`HomogeneousSymbol.continuousOn_coefficient_externalProduct_lineMap`).

## Cutting off in small cones

To approximate the product of two operators by classical operators on the product, the cutoffs are
made to act only in thin cones around the two axes. For a real $`\varepsilon`, the *small-cone
cut-off external product* $`A_{\varepsilon}`
({forward (full := TauCeti.HomogeneousSymbol.smallConeExternalProduct)}`HomogeneousSymbol.smallConeExternalProduct`)
is the external product block of the factors $`\chi(\|\xi\|^2 / (\rho^2 \varepsilon^2)) a(x, \xi)`
and $`\chi(\|\eta\|^2 / (\rho^2 \varepsilon^2)) b(y, \eta)`, that is, of
$`\theta_{\varepsilon}(\|\xi\|^2 / \rho^2) a` and $`\theta_{\varepsilon}(\|\eta\|^2 / \rho^2) b` for
the rescaled cutoff $`\theta_{\varepsilon}(t) = \chi(t / \varepsilon^2)`. At $`\varepsilon = 1` it
is $`A_{\chi}`. For $`\varepsilon \ne 0` the first factor is $`a (x, \xi)` on the cone
$`\|\xi\|^2 \ge \varepsilon^2 \rho^2 / 2` and vanishes on the cone
$`\|\xi\|^2 \le \varepsilon^2 \rho^2 / 4`, and likewise for the second, so $`A_{\varepsilon}` agrees
with the uncut block $`A` off two cones of angular size $`\varepsilon`
({forward (full := TauCeti.HomogeneousSymbol.coefficient_smallConeExternalProduct_of_le)}`HomogeneousSymbol.coefficient_smallConeExternalProduct_of_le`).
The cut-off factors are the analogues on $`E \times F`, with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`, of
the lifts
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Classical.ConicLift")}`TauCeti.HomogeneousSymbol.conicLift`
along the two projections, which need an inner product space of frequencies. Where a cutoff is not
$`1`, $`\|\xi\| \le |\varepsilon| \rho`, which gives
$`\|A_{\varepsilon} - A\| \le C |\varepsilon|^m \rho^m` over compact sets of positions, for degree
$`m \ge 0` and uniformly in the cutoff and in $`\varepsilon \ne 0`
({forward (full := TauCeti.HomogeneousSymbol.exists_norm_coefficient_smallConeExternalProduct_sub_le)}`HomogeneousSymbol.exists_norm_coefficient_smallConeExternalProduct_sub_le`).
For degree $`1` this is the bound $`O(\varepsilon)` on the product cosphere.

For $`0 < |\varepsilon| \le 1` the cutoffs of $`A_{\varepsilon}` equal $`1` wherever those of
$`A_{\chi}` are forced to, because dividing a ratio $`t \ge 1/2` by $`\varepsilon^2 \le 1` keeps it
at least $`1/2`. So for elliptic factors with finite-dimensional fibres $`A_{\varepsilon}` is
elliptic
({forward (full := TauCeti.HomogeneousSymbol.IsElliptic.smallConeExternalProduct)}`HomogeneousSymbol.IsElliptic.smallConeExternalProduct`),
and the coefficient homotopy interpolating its cutoffs to those of $`A_{\chi}`
({forward (full := TauCeti.HomogeneousSymbol.smallConeExternalProductHomotopy)}`HomogeneousSymbol.smallConeExternalProductHomotopy`)
is jointly continuous and invertible at every nonzero covector
({forward (full := TauCeti.HomogeneousSymbol.continuousOn_smallConeExternalProductHomotopy)}`HomogeneousSymbol.continuousOn_smallConeExternalProductHomotopy`,
{forward (full := TauCeti.HomogeneousSymbol.IsElliptic.isInvertible_smallConeExternalProductHomotopy)}`HomogeneousSymbol.IsElliptic.isInvertible_smallConeExternalProductHomotopy`).
Every stage of this homotopy is smooth at nonzero covectors, unlike
{forward (full := TauCeti.HomogeneousSymbol.externalProductHomotopy)}`HomogeneousSymbol.externalProductHomotopy`,
which passes through the uncut $`A`, and the homotopy is jointly smooth in the time and the point
({forward (full := TauCeti.HomogeneousSymbol.contDiffOn_smallConeExternalProductHomotopy)}`HomogeneousSymbol.contDiffOn_smallConeExternalProductHomotopy`).

## Positivity relative to the uncut block

The cut-off blocks are not only invertible but _positive relative to_ the uncut block $`A`: for
elliptic factors, $`0 < |\varepsilon| \le 1`, every nonzero covector and every $`w \ne 0`,
$`0 < \operatorname{re} \langle A w, A_{\varepsilon} w \rangle`
({forward (full := TauCeti.HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProduct_pos)}`HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProduct_pos`),
with no normalization of the factors and no smallness of $`\varepsilon`. Every cut-off block in
sight is the external product block of $`c_1 a (x, \xi)` and $`c_2 b (y, \eta)` for real scalars
$`c_1, c_2 \ge 0`, and the real part of its pairing with $`A` is
$`c_1 (\|(a \otimes 1) w_0\|^2 + \|(a^\dagger \otimes 1) w_1\|^2) + c_2 (\|(1 \otimes b) w_0\|^2 + \|(1 \otimes b^\dagger) w_1\|^2)`,
the cross terms being purely imaginary
({name}`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply`). At a nonzero covector
one scalar is $`1` on a factor that is invertible there, so this is positive. The same holds for
every stage $`t \le 1` of the homotopy from $`A` to $`A_{\chi}`
({forward (full := TauCeti.HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_externalProductHomotopy_pos)}`HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_externalProductHomotopy_pos`)
and for every stage $`t \in [0, 1]` of the homotopy from $`A_{\varepsilon}` to $`A_{\chi}`
({forward (full := TauCeti.HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProductHomotopy_pos)}`HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProductHomotopy_pos`).
In finite dimensions, positivity relative to the invertible $`A` implies invertibility
({name (scope := "TauCeti.Analysis.InnerProductSpace.Positive.Relative")}`TauCeti.bijective_of_re_inner_pos`).

## Main declarations

* {forward}`TauCeti.ConicCutoff`: smooth cutoffs $`\mathbb{R} \to [0, 1]` vanishing on $`t \le 1/4`
  and equal to $`1` on $`t \ge 1/2`; {forward}`TauCeti.ConicCutoff.ofSmoothTransition` shows they
  exist.
* {forward}`TauCeti.ConicCutoff.apply_div_add_eq_one_or`: one of $`\chi(a / (a + b))` and
  $`\chi(b / (a + b))` is $`1`.
* {forward}`TauCeti.ConicCutoff.add_le_two_mul` and
  {forward}`TauCeti.ConicCutoff.sq_mul_add_sq_mul_le`: the scalar
  $`\chi(a / (a + b))^2 a + \chi(b / (a + b))^2 b` lies between $`(a + b) / 2` and $`a + b`.
* {forward}`TauCeti.ConicCutoff.le_abs_mul_sqrt_of_apply_ne_one` and
  {forward}`TauCeti.ConicCutoff.norm_apply_sub_one_smul_le`: where a small-cone cutoff
  $`\chi(u^2 / (d \varepsilon^2))` is not $`1`, $`u \le |\varepsilon| \sqrt{d}`, so cutting off
  changes $`A` with $`\|A\| \le C u^m` by at most $`C (|\varepsilon| \sqrt{d})^m`.
* {forward}`TauCeti.HomogeneousSymbol.conicCutoffFst`,
  {forward}`TauCeti.HomogeneousSymbol.conicCutoffSnd`: a homogeneous symbol on one factor, cut off
  near the axis where it may be singular, as a homogeneous symbol on the product.
* {forward}`TauCeti.HomogeneousSymbol.externalProduct`: the cut-off external product $`A_{\chi}`.
* {forward}`TauCeti.HomogeneousSymbol.externalProductBlock_coefficient_smul`: the external product
  block of the coefficients of two homogeneous symbols of degree $`m` is homogeneous of degree $`m`.
* {forward}`TauCeti.HomogeneousSymbol.adjoint_comp_coefficient_externalProduct`,
  {forward}`TauCeti.HomogeneousSymbol.coefficient_externalProduct_comp_adjoint`:
  $`A_{\chi}^* A_{\chi}` and $`A_{\chi} A_{\chi}^*` are the scalar above, for normalized factors.
* {forward}`TauCeti.HomogeneousSymbol.le_two_mul_norm_coefficient_externalProduct_apply_sq`,
  {forward}`TauCeti.HomogeneousSymbol.le_two_mul_norm_adjoint_coefficient_externalProduct_apply_sq`:
  the ellipticity bounds $`\rho^2 \|w\|^2 \le 2 \|A_{\chi} w\|^2` and
  $`\rho^2 \|w\|^2 \le 2 \|A_{\chi}^* w\|^2`.
* {forward}`TauCeti.HomogeneousSymbol.externalProductHomotopy`: the coefficient homotopy $`H_t` from
  $`A`
  ({forward (full := TauCeti.HomogeneousSymbol.externalProductHomotopy_zero)}`HomogeneousSymbol.externalProductHomotopy_zero`)
  to $`A_{\chi}`
  ({forward (full := TauCeti.HomogeneousSymbol.externalProductHomotopy_one)}`HomogeneousSymbol.externalProductHomotopy_one`).
* {forward}`TauCeti.HomogeneousSymbol.externalProductHomotopy_smul` and
  {forward}`TauCeti.HomogeneousSymbol.continuousOn_externalProductHomotopy`: each $`H_t` is
  homogeneous, and the homotopy is jointly continuous at nonzero covectors.
* {forward}`TauCeti.HomogeneousSymbol.le_two_mul_norm_externalProductHomotopy_apply_sq`,
  {forward}`TauCeti.HomogeneousSymbol.le_two_mul_norm_adjoint_externalProductHomotopy_apply_sq`: the
  ellipticity bounds $`\rho^2 \|w\|^2 \le 2 \|H_t w\|^2` and $`\rho^2 \|w\|^2 \le 2 \|H_t^* w\|^2`
  for $`t \le 1`.
* {forward}`TauCeti.HomogeneousSymbol.IsElliptic.externalProduct` and
  {forward}`TauCeti.HomogeneousSymbol.IsElliptic.isInvertible_externalProductHomotopy`: for elliptic
  factors between finite-dimensional fibres, $`A_{\chi}` is elliptic and every $`H_t` is invertible
  at nonzero covectors.
* {forward}`TauCeti.ConicCutoff.lineMap`: convex combinations of conic cutoffs, with
  {forward}`TauCeti.HomogeneousSymbol.continuousOn_coefficient_externalProduct_conicCutoffLineMap`.
* {forward}`TauCeti.HomogeneousSymbol.IsElliptic.externalProduct_lineMap_normalize`, with
  {forward}`TauCeti.HomogeneousSymbol.continuousOn_coefficient_externalProduct_lineMap`: the
  homotopy to the cut-off external product of the normalized factors.
* {forward}`TauCeti.HomogeneousSymbol.smallConeCutoffFst`,
  {forward}`TauCeti.HomogeneousSymbol.smallConeCutoffSnd` and
  {forward}`TauCeti.HomogeneousSymbol.smallConeExternalProduct`: the factors cut off in cones of
  angular size $`\varepsilon`, and their external product block $`A_{\varepsilon}`; at
  $`\varepsilon = 1` they are the cut-off factors and $`A_{\chi}`
  ({forward}`TauCeti.HomogeneousSymbol.smallConeExternalProduct_one`).
* {forward}`TauCeti.HomogeneousSymbol.exists_norm_coefficient_smallConeExternalProduct_sub_le`:
  $`\|A_{\varepsilon} - A\| \le C |\varepsilon|^m \rho^m` over compact sets of positions.
* {forward}`TauCeti.HomogeneousSymbol.IsElliptic.smallConeExternalProduct`: $`A_{\varepsilon}` is
  elliptic for $`0 < |\varepsilon| \le 1`.
* {forward}`TauCeti.HomogeneousSymbol.smallConeExternalProductHomotopy`, with
  {forward}`TauCeti.HomogeneousSymbol.smallConeExternalProductHomotopy_smul`,
  {forward}`TauCeti.HomogeneousSymbol.continuousOn_smallConeExternalProductHomotopy`,
  {forward}`TauCeti.HomogeneousSymbol.contDiffOn_smallConeExternalProductHomotopy` and
  {forward}`TauCeti.HomogeneousSymbol.IsElliptic.isInvertible_smallConeExternalProductHomotopy`: a
  jointly smooth homotopy from $`A_{\varepsilon}` to $`A_{\chi}` through invertible symbols.
* {forward (full := TauCeti.HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProduct_pos)}`HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProduct_pos`,
  {forward (full := TauCeti.HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_externalProductHomotopy_pos)}`HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_externalProductHomotopy_pos`
  and
  {forward (full := TauCeti.HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProductHomotopy_pos)}`HomogeneousSymbol.IsElliptic.re_inner_externalProductBlock_smallConeExternalProductHomotopy_pos`:
  for elliptic factors, $`A_{\varepsilon}` and every stage of the two homotopies are positive
  relative to the uncut block $`A`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9 (the product of two elliptic
  operators).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology TensorProduct InnerProductSpace

namespace TauCeti

/-! ### Conic cutoffs -/

/-- A conic cutoff: a smooth function $`\mathbb{R} \to \mathbb{R}` with values in $`[0, 1]` that
vanishes on $`t \le 1/4` and equals $`1` on $`t \ge 1/2`. Evaluated at
$`\|\xi\|^2 / (\|\xi\|^2 + \|\eta\|^2)`, it cuts a function of $`(\xi, \eta)` off near the axis
$`\xi = 0` while keeping it unchanged on the cone $`\|\xi\| \ge \|\eta\|`. -/
structure ConicCutoff where
  /-- The underlying function. Use the coercion to a function instead. -/
  toFun : ℝ → ℝ
  contDiff' : ContDiff ℝ ∞ toFun
  eq_zero_of_le_one_div_four' : ∀ t, t ≤ 1 / 4 → toFun t = 0
  eq_one_of_one_div_two_le' : ∀ t, 1 / 2 ≤ t → toFun t = 1
  nonneg' : ∀ t, 0 ≤ toFun t
  le_one' : ∀ t, toFun t ≤ 1

namespace ConicCutoff

instance : FunLike ConicCutoff ℝ ℝ where
  coe := toFun
  coe_injective χ₁ χ₂ h := by cases χ₁; cases χ₂; congr

@[simp]
theorem toFun_eq_coe (χ : ConicCutoff) : χ.toFun = χ :=
  rfl

@[ext]
theorem ext {χ₁ χ₂ : ConicCutoff} (h : ∀ t, χ₁ t = χ₂ t) : χ₁ = χ₂ :=
  DFunLike.ext _ _ h

variable (χ : ConicCutoff)

theorem contDiff {n : ℕ∞} : ContDiff ℝ n χ :=
  χ.contDiff'.of_le (mod_cast le_top)

theorem continuous : Continuous χ :=
  (χ.contDiff (n := 0)).continuous

theorem apply_eq_zero_of_le_one_div_four {t : ℝ} (ht : t ≤ 1 / 4) : χ t = 0 :=
  χ.eq_zero_of_le_one_div_four' t ht

theorem apply_eq_one_of_one_div_two_le {t : ℝ} (ht : 1 / 2 ≤ t) : χ t = 1 :=
  χ.eq_one_of_one_div_two_le' t ht

@[simp]
theorem apply_zero : χ 0 = 0 :=
  χ.apply_eq_zero_of_le_one_div_four (by norm_num)

theorem nonneg (t : ℝ) : 0 ≤ χ t :=
  χ.nonneg' t

theorem le_one (t : ℝ) : χ t ≤ 1 :=
  χ.le_one' t

/-- *Off a small cone the numerator is small.* Where the small-cone cutoff
$`\chi(u^2 / (d \varepsilon^2))` is not $`1`, the ratio $`u^2 / (d \varepsilon^2)` is below
$`1 / 2`, so $`u \le |\varepsilon| \sqrt{d}`. The hypothesis $`d = 0 \to u = 0` covers the
degenerate ratio $`u^2 / 0 = 0`. -/
theorem le_abs_mul_sqrt_of_apply_ne_one {u d ε : ℝ} (hε : ε ≠ 0) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hud : d = 0 → u = 0) (h : χ (u ^ 2 / (d * ε ^ 2)) ≠ 1) : u ≤ |ε| * √d := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [hud rfl]
    positivity
  have hpos : 0 < d * ε ^ 2 := by positivity
  have hlt : u ^ 2 / (d * ε ^ 2) < 1 / 2 :=
    not_le.1 fun h' ↦ h (χ.apply_eq_one_of_one_div_two_le h')
  rw [div_lt_iff₀ hpos] at hlt
  calc u = √(u ^ 2) := (Real.sqrt_sq hu).symm
    _ ≤ √(ε ^ 2 * d) := Real.sqrt_le_sqrt (by nlinarith)
    _ = |ε| * √d := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- *Cutting off near a small cone changes little.* If $`\|A\| \le C u^m` with $`m \ge 0`, then
multiplying {lean}`A` by the small-cone cutoff $`c = \chi(u^2 / (d \varepsilon^2))` changes it by at
most $`C (|\varepsilon| \sqrt{d})^m`: the change $`(c - 1) \cdot A` vanishes where $`c = 1`, and
elsewhere $`|c - 1| \le 1` and $`u \le |\varepsilon| \sqrt{d}`
({name}`TauCeti.ConicCutoff.le_abs_mul_sqrt_of_apply_ne_one`). -/
theorem norm_apply_sub_one_smul_le {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {u d ε C m : ℝ} (hε : ε ≠ 0) (hm : 0 ≤ m) (hu : 0 ≤ u) (hd : 0 ≤ d) (hud : d = 0 → u = 0)
    (hC : 0 ≤ C) {A : G} (hA : ‖A‖ ≤ C * u ^ m) :
    ‖(χ (u ^ 2 / (d * ε ^ 2)) - 1) • A‖ ≤ C * (|ε| * √d) ^ m := by
  set c := χ (u ^ 2 / (d * ε ^ 2))
  by_cases h1 : c = 1
  · rw [h1, sub_self, zero_smul, norm_zero]
    positivity
  have hc : ‖c - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [χ.nonneg (u ^ 2 / (d * ε ^ 2)), χ.le_one (u ^ 2 / (d * ε ^ 2))]
  calc ‖(c - 1) • A‖ = ‖c - 1‖ * ‖A‖ := norm_smul _ _
    _ ≤ 1 * (C * u ^ m) := mul_le_mul hc hA (norm_nonneg _) zero_le_one
    _ ≤ C * (|ε| * √d) ^ m := by
        rw [one_mul]
        gcongr
        exact χ.le_abs_mul_sqrt_of_apply_ne_one hε hu hd hud h1

/-- {lean}`fun t : ℝ ↦ Real.smoothTransition (4 * t - 1)` is a conic cutoff. -/
def ofSmoothTransition : ConicCutoff where
  toFun t := Real.smoothTransition (4 * t - 1)
  contDiff' :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  eq_zero_of_le_one_div_four' t ht := Real.smoothTransition.zero_of_nonpos (by linarith)
  eq_one_of_one_div_two_le' t ht := Real.smoothTransition.one_of_one_le (by linarith)
  nonneg' _ := Real.smoothTransition.nonneg _
  le_one' _ := Real.smoothTransition.le_one _

@[simp]
theorem ofSmoothTransition_apply (t : ℝ) :
    ofSmoothTransition t = Real.smoothTransition (4 * t - 1) :=
  (rfl)

instance : Inhabited ConicCutoff :=
  ⟨ofSmoothTransition⟩

/-- Since $`a / (a + b) + b / (a + b) = 1`, one of the two cutoffs $`\chi(a / (a + b))` and
$`\chi(b / (a + b))` is $`1`. -/
theorem apply_div_add_eq_one_or {a b : ℝ} (hab : a + b ≠ 0) :
    χ (a / (a + b)) = 1 ∨ χ (b / (a + b)) = 1 := by
  have h : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab]
  rcases le_total (1 / 2) (a / (a + b)) with h' | h'
  · exact .inl (χ.apply_eq_one_of_one_div_two_le h')
  · exact .inr (χ.apply_eq_one_of_one_div_two_le (by linarith))

/-- Since $`a / (a + b) + b / (a + b) = 1`, one of the two cutoffs is $`1`, so the weighted sum
$`\chi(a / (a + b))^2 a + \chi(b / (a + b))^2 b` is at least $`(a + b) / 2`. -/
theorem add_le_two_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b ≤ 2 * (χ (a / (a + b)) ^ 2 * a + χ (b / (a + b)) ^ 2 * b) := by
  rcases (add_nonneg ha hb).eq_or_lt with hab | hab
  · rw [← hab]
    positivity
  rcases le_total b a with hle | hle
  · rw [χ.apply_eq_one_of_one_div_two_le (by rw [le_div_iff₀ hab]; linarith)]
    nlinarith
  · rw [χ.apply_eq_one_of_one_div_two_le (t := b / (a + b)) (by rw [le_div_iff₀ hab]; linarith)]
    nlinarith

/-- Since the cutoff takes values in $`[0, 1]`, the weighted sum
$`\chi(a / (a + b))^2 a + \chi(b / (a + b))^2 b` is at most $`a + b`. -/
theorem sq_mul_add_sq_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    χ (a / (a + b)) ^ 2 * a + χ (b / (a + b)) ^ 2 * b ≤ a + b := by
  have h₁ : χ (a / (a + b)) ^ 2 ≤ 1 := pow_le_one₀ (χ.nonneg _) (χ.le_one _)
  have h₂ : χ (b / (a + b)) ^ 2 ≤ 1 := pow_le_one₀ (χ.nonneg _) (χ.le_one _)
  nlinarith

/-- The interpolation {lean}`AffineMap.lineMap (1 : ℝ) (χ s) t = (1 - t) + t * χ s` from $`1` to the
cutoff stays above the cutoff for $`t \le 1`. -/
theorem le_lineMap {t : ℝ} (ht : t ≤ 1) (s : ℝ) : χ s ≤ AffineMap.lineMap 1 (χ s) t := by
  simpa using lineMap_mono_left (b := χ s) (χ.le_one s) ht

/-- The lower bound {name}`ConicCutoff.add_le_two_mul` persists along the interpolation from $`1` to
the cutoff: for $`t \le 1`, with $`c(s) = \operatorname{lineMap}(1, \chi(s), t)`, the weighted sum
$`c(a / (a + b))^2 a + c(b / (a + b))^2 b` is at least $`(a + b) / 2`. -/
theorem add_le_two_mul_lineMap {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ≤ 1) :
    a + b ≤ 2 * (AffineMap.lineMap 1 (χ (a / (a + b))) t ^ 2 * a +
      AffineMap.lineMap 1 (χ (b / (a + b))) t ^ 2 * b) := by
  refine (χ.add_le_two_mul ha hb).trans ?_
  have h₁ := χ.le_lineMap ht (a / (a + b))
  have h₂ := χ.le_lineMap ht (b / (a + b))
  have h₁' := χ.nonneg (a / (a + b))
  have h₂' := χ.nonneg (b / (a + b))
  gcongr

/-- The convex combination $`(1 - s) \chi_0 + s \chi_1` of two conic cutoffs, for $`s \in [0, 1]`,
is again a conic cutoff. These join {lean}`χ₀` ({forward}`ConicCutoff.lineMap_zero`) to {lean}`χ₁`
({forward}`ConicCutoff.lineMap_one`). For elliptic factors with finite-dimensional fibres they also
join the cut-off external products for {lean}`χ₀` and {lean}`χ₁` through elliptic symbols
({forward}`HomogeneousSymbol.IsElliptic.externalProduct`), continuously in {lean}`s`
({forward}`HomogeneousSymbol.continuousOn_coefficient_externalProduct_conicCutoffLineMap`). -/
def lineMap (χ₀ χ₁ : ConicCutoff) (s : unitInterval) : ConicCutoff where
  toFun t := AffineMap.lineMap (χ₀ t) (χ₁ t) (s : ℝ)
  contDiff' := ContDiff.lineMap χ₀.contDiff χ₁.contDiff contDiff_const
  eq_zero_of_le_one_div_four' t ht := by
    simp [χ₀.apply_eq_zero_of_le_one_div_four ht, χ₁.apply_eq_zero_of_le_one_div_four ht]
  eq_one_of_one_div_two_le' t ht := by
    simp [χ₀.apply_eq_one_of_one_div_two_le ht, χ₁.apply_eq_one_of_one_div_two_le ht]
  nonneg' t :=
    ((convex_Icc (0 : ℝ) 1).lineMap_mem ⟨χ₀.nonneg t, χ₀.le_one t⟩ ⟨χ₁.nonneg t, χ₁.le_one t⟩
      s.property).1
  le_one' t :=
    ((convex_Icc (0 : ℝ) 1).lineMap_mem ⟨χ₀.nonneg t, χ₀.le_one t⟩ ⟨χ₁.nonneg t, χ₁.le_one t⟩
      s.property).2

@[simp]
theorem lineMap_apply (χ₀ χ₁ : ConicCutoff) (s : unitInterval) (t : ℝ) :
    χ₀.lineMap χ₁ s t = AffineMap.lineMap (χ₀ t) (χ₁ t) (s : ℝ) :=
  (rfl)

@[simp]
theorem lineMap_zero (χ₀ χ₁ : ConicCutoff) : χ₀.lineMap χ₁ 0 = χ₀ := by
  ext t
  simp

@[simp]
theorem lineMap_one (χ₀ χ₁ : ConicCutoff) : χ₀.lineMap χ₁ 1 = χ₁ := by
  ext t
  simp

/-- For smooth maps {lean}`σ`, {lean}`π` and {lean}`d` out of {lean}`Q`, and {lean}`g` smooth away
from the zero frequency, the function
$`q \mapsto \chi(\|\pi(q)\|^2 / d(q)) \cdot g(\sigma(q), \pi(q))` is smooth wherever $`d q \ne 0`:
where $`\pi q \ne 0` all its factors are smooth, and near a point with $`\pi q = 0` the ratio is
below $`1 / 4`, so the cutoff vanishes. With $`d(q) = \|\pi(q)\|^2 + \|\pi'(q)\|^2` this cuts off a
symbol near the axis $`\pi q = 0` of a product. -/
theorem contDiffOn_smul {Q P G V W : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {σ : Q → P} {π : Q → G} {d : Q → ℝ} (hσ : ContDiff ℝ ∞ σ) (hπ : ContDiff ℝ ∞ π)
    (hd : ContDiff ℝ ∞ d) {g : P × G → V →L[ℂ] W} (hg : ContDiffOn ℝ ∞ g {p | p.2 ≠ 0}) :
    ContDiffOn ℝ ∞ (fun q ↦ χ (‖π q‖ ^ 2 / d q) • g (σ q, π q)) {q | d q ≠ 0} := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hq : d q ≠ 0 := hq
  have hnum : ContDiff ℝ ∞ fun q ↦ ‖π q‖ ^ 2 := (contDiff_norm_sq ℝ).comp hπ
  by_cases hq0 : π q = 0
  · -- Near `q` the ratio is below `1 / 4`, so the cutoff and the whole function vanish.
    have hratio : ContinuousAt (fun q ↦ ‖π q‖ ^ 2 / d q) q :=
      hnum.continuous.continuousAt.div hd.continuous.continuousAt hq
    have hlt : ∀ᶠ q' in 𝓝 q, ‖π q'‖ ^ 2 / d q' < 1 / 4 :=
      hratio.eventually (gt_mem_nhds (by simp [hq0]))
    refine contDiffAt_const (c := (0 : V →L[ℂ] W)).congr_of_eventuallyEq ?_
    filter_upwards [hlt] with q' hq'
    rw [χ.apply_eq_zero_of_le_one_div_four hq'.le, zero_smul]
  · have hgq : ContDiffAt ℝ ∞ g (σ q, π q) :=
      hg.contDiffAt ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds hq0)
    exact (χ.contDiff.contDiffAt.comp q (hnum.contDiffAt.div hd.contDiffAt hq)).smul
      (hgq.comp q (hσ.prodMk hπ).contDiffAt)

/-- $`\chi(a / (a + b)) \cdot c` is smooth at {lean}`w` when {lean}`a` and {lean}`b` are nonnegative
and continuous at {lean}`w` with {lean}`a w + b w > 0`, provided {lean}`c` is smooth at {lean}`w`
where {lean}`a w > 0`, and {lean}`a` and {lean}`b` are smooth at {lean}`w` where both are positive.
If {lean}`a w = 0` the cutoff vanishes near {lean}`w`, and if {lean}`b w = 0` it is $`1` near
{lean}`w`. -/
theorem contDiffAt_smul_div_add {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : X → ℝ} {c : X → F} {w : X}
    (ha : ContinuousAt a w) (hb : ContinuousAt b w) (ha0 : 0 ≤ a w) (hb0 : 0 ≤ b w)
    (hab : 0 < a w + b w) (hc : 0 < a w → ContDiffAt ℝ ∞ c w)
    (hsm : 0 < a w → 0 < b w → ContDiffAt ℝ ∞ a w ∧ ContDiffAt ℝ ∞ b w) :
    ContDiffAt ℝ ∞ (fun x ↦ χ (a x / (a x + b x)) • c x) w := by
  have hlim : Tendsto (fun x ↦ a x / (a x + b x)) (𝓝 w) (𝓝 (a w / (a w + b w))) :=
    (ha.div (ha.add hb) hab.ne').tendsto
  rcases ha0.eq_or_lt with ha' | ha'
  · -- The ratio tends to `0`, so the cutoff vanishes near `w`.
    rw [← ha', zero_div] at hlim
    refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx
    simp [χ.apply_eq_zero_of_le_one_div_four hx.le]
  rcases hb0.eq_or_lt with hb' | hb'
  · -- The ratio tends to `1`, so the cutoff is `1` near `w`.
    rw [← hb', add_zero, div_self ha'.ne'] at hlim
    refine (hc ha').congr_of_eventuallyEq ?_
    filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx
    simp [χ.apply_eq_one_of_one_div_two_le hx.le]
  obtain ⟨ha2, hb2⟩ := hsm ha' hb'
  exact ((χ.contDiff (n := ⊤)).contDiffAt.comp w (ha2.div (ha2.add hb2) hab.ne')).smul (hc ha')

end ConicCutoff

/-! ### Cutting off a homogeneous symbol near an axis -/

namespace HomogeneousSymbol

variable {X Y E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- If $`\varepsilon^2 d / 2 \le r` and $`d \varepsilon^2 > 0`, the small-cone cutoff
$`\chi(r / (d \varepsilon^2))` is $`1`. -/
private theorem smallConeCutoff_eq_one_of_le (χ : ConicCutoff) {r d ε : ℝ}
    (hpos : 0 < d * ε ^ 2) (h : ε ^ 2 * d / 2 ≤ r) : χ (r / (d * ε ^ 2)) = 1 :=
  χ.apply_eq_one_of_one_div_two_le (by rw [le_div_iff₀ hpos]; linarith)

/-- For $`0 < |\varepsilon| \le 1`, a ratio $`r / d \ge 1 / 2` stays at least $`1 / 2` after
division by $`\varepsilon^2`, so the small-cone cutoff $`\chi(r / (d \varepsilon^2))` is $`1`
wherever $`\chi(r / d)` is forced to be. -/
private theorem smallConeCutoff_eq_one (χ : ConicCutoff) {r d ε : ℝ} (hε : ε ≠ 0)
    (hε1 : |ε| ≤ 1) (h : 1 / 2 ≤ r / d) : χ (r / (d * ε ^ 2)) = 1 := by
  have hε2 : ε ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hε1
  rw [← div_div]
  exact χ.apply_eq_one_of_one_div_two_le
    (h.trans (le_div_self (by linarith) (by positivity) hε2))

/-- A homogeneous symbol {lean}`a` on the first factor, as a homogeneous symbol on the product cut
off near the axis $`\xi = 0` in a cone of angular size {lean}`ε`: its coefficient at
$`((x, y), (\xi, \eta))` is $`\chi(\|\xi\|^2 / (\rho^2 \varepsilon^2)) \cdot a(x, \xi)`, where
$`\rho^2 = \|\xi\|^2 + \|\eta\|^2`. With $`\theta_{\varepsilon}(t) = \chi(t / \varepsilon^2)` the
cutoff is $`\theta_{\varepsilon}(\|\xi\|^2 / \rho^2)`. For $`\varepsilon \ne 0` it vanishes on the
cone $`\|\xi\|^2 \le \varepsilon^2 \rho^2 / 4` and equals $`1` on the cone
$`\|\xi\|^2 \ge \varepsilon^2 \rho^2 / 2`; at $`\varepsilon = 1` it is
{forward}`HomogeneousSymbol.conicCutoffFst`, and at $`\varepsilon = 0` it is zero
({forward}`HomogeneousSymbol.smallConeCutoffFst_zero`). -/
def smallConeCutoffFst (χ : ConicCutoff) (ε : ℝ) (a : HomogeneousSymbol X E V W m) :
    HomogeneousSymbol (X × Y) (E × F) V W m where
  coefficient p :=
    χ (‖p.2.1‖ ^ 2 / ((‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ε ^ 2)) • a.coefficient (p.1.1, p.2.1)
  zero_covector _ := by simp
  contDiffOn_coefficient := by
    rcases eq_or_ne ε 0 with rfl | hε
    · -- For `ε = 0` the ratio is `x / 0 = 0`, and the coefficient vanishes identically.
      exact (contDiffOn_const (c := (0 : V →L[ℂ] W))).congr fun p _ ↦ by simp
    exact (χ.contDiffOn_smul contDiff_fst.fst contDiff_snd.fst
      ((((contDiff_norm_sq ℝ).comp contDiff_snd.fst).add
        ((contDiff_norm_sq ℝ).comp contDiff_snd.snd)).mul contDiff_const)
      a.contDiffOn_coefficient).mono fun _ hp ↦
        mul_ne_zero (norm_sq_add_norm_sq_ne_zero hp) (pow_ne_zero 2 hε)
  homogeneous x ξ t ht := by
    simp only [Prod.smul_fst, Prod.smul_snd]
    rw [← div_div, norm_smul_sq_div_add_norm_smul_sq _ _ ht.ne', div_div,
      a.homogeneous _ _ t ht]
    exact smul_comm _ _ _

@[simp]
theorem coefficient_smallConeCutoffFst (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V W m) (x : X) (y : Y) (ξ : E) (η : F) :
    (a.smallConeCutoffFst χ ε).coefficient ((x, y), (ξ, η)) =
      χ (‖ξ‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2)) • a.coefficient (x, ξ) :=
  (rfl)

/-- At $`\varepsilon = 0` the ratio is divided by $`0`, so the cutoff is {lean}`χ 0 = 0`. -/
@[simp]
theorem smallConeCutoffFst_zero (χ : ConicCutoff) (a : HomogeneousSymbol X E V W m) :
    a.smallConeCutoffFst (Y := Y) (F := F) χ 0 = 0 := by
  ext ⟨⟨x, y⟩, ξ, η⟩ : 2
  simp

/-- On the cone $`\|\xi\|^2 \ge \varepsilon^2 \rho^2 / 2`, with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`
and $`\varepsilon \ne 0`, the small-cone cutoff equals $`1`, so the cut-off symbol agrees with
{lean}`a`. -/
theorem coefficient_smallConeCutoffFst_of_le (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0)
    (a : HomogeneousSymbol X E V W m) (x : X) (y : Y) {ξ : E} {η : F}
    (h : ε ^ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) / 2 ≤ ‖ξ‖ ^ 2) :
    (a.smallConeCutoffFst χ ε).coefficient ((x, y), (ξ, η)) = a.coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hpos : 0 < (‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2 := by positivity
  rw [coefficient_smallConeCutoffFst, smallConeCutoff_eq_one_of_le χ hpos h, one_smul]

/-- A homogeneous symbol {lean}`a` on the first factor, as a homogeneous symbol on the product cut
off near the axis $`\xi = 0`: its coefficient at $`((x, y), (\xi, \eta))` is
$`\chi(\|\xi\|^2 / (\|\xi\|^2 + \|\eta\|^2)) \cdot a(x, \xi)`. The cutoff vanishes near every point
with $`\xi = 0` and $`\eta \ne 0`, where {lean}`a` need not be smooth, so this is smooth on all of
$`(\xi, \eta) \ne 0`; it equals {lean}`a` on the cone $`\|\xi\| \ge \|\eta\|`. It is the small-cone
cutoff {name}`HomogeneousSymbol.smallConeCutoffFst` at $`\varepsilon = 1`. -/
def conicCutoffFst (χ : ConicCutoff) (a : HomogeneousSymbol X E V W m) :
    HomogeneousSymbol (X × Y) (E × F) V W m :=
  a.smallConeCutoffFst χ 1

/-- The small-cone cutoff at $`\varepsilon = 1` is the cutoff
{name}`HomogeneousSymbol.conicCutoffFst`. -/
@[simp]
theorem smallConeCutoffFst_one (χ : ConicCutoff) (a : HomogeneousSymbol X E V W m) :
    a.smallConeCutoffFst (Y := Y) (F := F) χ 1 = a.conicCutoffFst χ :=
  (rfl)

@[simp]
theorem coefficient_conicCutoffFst (χ : ConicCutoff) (a : HomogeneousSymbol X E V W m) (x : X)
    (y : Y) (ξ : E) (η : F) :
    (a.conicCutoffFst χ).coefficient ((x, y), (ξ, η)) =
      χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) • a.coefficient (x, ξ) := by
  rw [← smallConeCutoffFst_one, coefficient_smallConeCutoffFst, one_pow, mul_one]

/-- On the cone $`\|\eta\| \le \|\xi\|` the cutoff equals $`1`, so the cut-off symbol agrees with
{lean}`a`. -/
theorem coefficient_conicCutoffFst_of_norm_le (χ : ConicCutoff) (a : HomogeneousSymbol X E V W m)
    (x : X) (y : Y) {ξ : E} {η : F} (h : ‖η‖ ≤ ‖ξ‖) :
    (a.conicCutoffFst χ).coefficient ((x, y), (ξ, η)) = a.coefficient (x, ξ) := by
  rw [← smallConeCutoffFst_one]
  have hle : ‖η‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by gcongr
  exact coefficient_smallConeCutoffFst_of_le χ one_ne_zero a x y (by linarith)

/-- A homogeneous symbol {lean}`b` on the second factor, as a homogeneous symbol on the product cut
off near the axis $`\eta = 0` in a cone of angular size {lean}`ε`: its coefficient at
$`((x, y), (\xi, \eta))` is $`\chi(\|\eta\|^2 / (\rho^2 \varepsilon^2)) \cdot b(y, \eta)`, where
$`\rho^2 = \|\xi\|^2 + \|\eta\|^2`. At $`\varepsilon = 1` it is
{forward}`HomogeneousSymbol.conicCutoffSnd`, and at $`\varepsilon = 0` it is zero
({forward}`HomogeneousSymbol.smallConeCutoffSnd_zero`). -/
def smallConeCutoffSnd (χ : ConicCutoff) (ε : ℝ) (b : HomogeneousSymbol Y F V W m) :
    HomogeneousSymbol (X × Y) (E × F) V W m where
  coefficient p :=
    χ (‖p.2.2‖ ^ 2 / ((‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) * ε ^ 2)) • b.coefficient (p.1.2, p.2.2)
  zero_covector _ := by simp
  contDiffOn_coefficient := by
    rcases eq_or_ne ε 0 with rfl | hε
    · exact (contDiffOn_const (c := (0 : V →L[ℂ] W))).congr fun p _ ↦ by simp
    exact (χ.contDiffOn_smul contDiff_fst.snd contDiff_snd.snd
      ((((contDiff_norm_sq ℝ).comp contDiff_snd.fst).add
        ((contDiff_norm_sq ℝ).comp contDiff_snd.snd)).mul contDiff_const)
      b.contDiffOn_coefficient).mono fun _ hp ↦
        mul_ne_zero (norm_sq_add_norm_sq_ne_zero hp) (pow_ne_zero 2 hε)
  homogeneous x ξ t ht := by
    simp only [Prod.smul_fst, Prod.smul_snd]
    rw [← div_div, add_comm (‖t • ξ.1‖ ^ 2), norm_smul_sq_div_add_norm_smul_sq _ _ ht.ne',
      add_comm (‖ξ.2‖ ^ 2), div_div, b.homogeneous _ _ t ht]
    exact smul_comm _ _ _

@[simp]
theorem coefficient_smallConeCutoffSnd (χ : ConicCutoff) (ε : ℝ)
    (b : HomogeneousSymbol Y F V W m) (x : X) (y : Y) (ξ : E) (η : F) :
    (b.smallConeCutoffSnd χ ε).coefficient ((x, y), (ξ, η)) =
      χ (‖η‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2)) • b.coefficient (y, η) :=
  (rfl)

/-- At $`\varepsilon = 0` the ratio is divided by $`0`, so the cutoff is {lean}`χ 0 = 0`. -/
@[simp]
theorem smallConeCutoffSnd_zero (χ : ConicCutoff) (b : HomogeneousSymbol Y F V W m) :
    b.smallConeCutoffSnd (X := X) (E := E) χ 0 = 0 := by
  ext ⟨⟨x, y⟩, ξ, η⟩ : 2
  simp

/-- On the cone $`\|\eta\|^2 \ge \varepsilon^2 \rho^2 / 2`, with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`
and $`\varepsilon \ne 0`, the small-cone cutoff equals $`1`, so the cut-off symbol agrees with
{lean}`b`. -/
theorem coefficient_smallConeCutoffSnd_of_le (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0)
    (b : HomogeneousSymbol Y F V W m) (x : X) (y : Y) {ξ : E} {η : F}
    (h : ε ^ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) / 2 ≤ ‖η‖ ^ 2) :
    (b.smallConeCutoffSnd χ ε).coefficient ((x, y), (ξ, η)) = b.coefficient (y, η) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  have hpos : 0 < (‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2 := by positivity
  rw [coefficient_smallConeCutoffSnd, smallConeCutoff_eq_one_of_le χ hpos h, one_smul]

/-- A homogeneous symbol {lean}`b` on the second factor, as a homogeneous symbol on the product cut
off near the axis $`\eta = 0`: its coefficient at $`((x, y), (\xi, \eta))` is
$`\chi(\|\eta\|^2 / (\|\xi\|^2 + \|\eta\|^2)) \cdot b(y, \eta)`. It is the small-cone cutoff
{name}`HomogeneousSymbol.smallConeCutoffSnd` at $`\varepsilon = 1`. -/
def conicCutoffSnd (χ : ConicCutoff) (b : HomogeneousSymbol Y F V W m) :
    HomogeneousSymbol (X × Y) (E × F) V W m :=
  b.smallConeCutoffSnd χ 1

/-- The small-cone cutoff at $`\varepsilon = 1` is the cutoff
{name}`HomogeneousSymbol.conicCutoffSnd`. -/
@[simp]
theorem smallConeCutoffSnd_one (χ : ConicCutoff) (b : HomogeneousSymbol Y F V W m) :
    b.smallConeCutoffSnd (X := X) (E := E) χ 1 = b.conicCutoffSnd χ :=
  (rfl)

@[simp]
theorem coefficient_conicCutoffSnd (χ : ConicCutoff) (b : HomogeneousSymbol Y F V W m) (x : X)
    (y : Y) (ξ : E) (η : F) :
    (b.conicCutoffSnd χ).coefficient ((x, y), (ξ, η)) =
      χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) • b.coefficient (y, η) := by
  rw [← smallConeCutoffSnd_one, coefficient_smallConeCutoffSnd, one_pow, mul_one]

/-- On the cone $`\|\xi\| \le \|\eta\|` the cutoff equals $`1`, so the cut-off symbol agrees with
{lean}`b`. -/
theorem coefficient_conicCutoffSnd_of_norm_le (χ : ConicCutoff) (b : HomogeneousSymbol Y F V W m)
    (x : X) (y : Y) {ξ : E} {η : F} (h : ‖ξ‖ ≤ ‖η‖) :
    (b.conicCutoffSnd χ).coefficient ((x, y), (ξ, η)) = b.coefficient (y, η) := by
  rw [← smallConeCutoffSnd_one]
  have hle : ‖ξ‖ ^ 2 ≤ ‖η‖ ^ 2 := by gcongr
  exact coefficient_smallConeCutoffSnd_of_le χ one_ne_zero b x y (by linarith)

/-- Cutting off near the axis $`\xi = 0` commutes with straight lines of symbols. -/
theorem conicCutoffFst_lineMap (χ : ConicCutoff) (a a' : HomogeneousSymbol X E V W m) (s : ℝ) :
    (AffineMap.lineMap a a' s).conicCutoffFst (Y := Y) (F := F) χ =
      AffineMap.lineMap (a.conicCutoffFst χ) (a'.conicCutoffFst χ) s := by
  ext ⟨⟨x, y⟩, ξ, η⟩ : 2
  simp [AffineMap.lineMap_apply_module, smul_add, smul_comm (χ _)]

/-- Cutting off near the axis $`\eta = 0` commutes with straight lines of symbols. -/
theorem conicCutoffSnd_lineMap (χ : ConicCutoff) (b b' : HomogeneousSymbol Y F V W m) (s : ℝ) :
    (AffineMap.lineMap b b' s).conicCutoffSnd (X := X) (E := E) χ =
      AffineMap.lineMap (b.conicCutoffSnd χ) (b'.conicCutoffSnd χ) s := by
  ext ⟨⟨x, y⟩, ξ, η⟩ : 2
  simp [AffineMap.lineMap_apply_module, smul_add, smul_comm (χ _)]

/-- Cutting off near the axis $`\xi = 0` with the convex combination {name}`ConicCutoff.lineMap` of
two cutoffs gives the same convex combination of the two cut-off symbols. -/
theorem conicCutoffFst_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff) (a : HomogeneousSymbol X E V W m)
    (s : unitInterval) : a.conicCutoffFst (Y := Y) (F := F) (χ₀.lineMap χ₁ s) =
      AffineMap.lineMap (a.conicCutoffFst χ₀) (a.conicCutoffFst χ₁) (s : ℝ) := by
  ext ⟨⟨x, y⟩, ξ, η⟩ : 2
  simp [AffineMap.lineMap_apply_module, add_smul, smul_smul]

/-- Cutting off near the axis $`\eta = 0` with the convex combination {name}`ConicCutoff.lineMap` of
two cutoffs gives the same convex combination of the two cut-off symbols. -/
theorem conicCutoffSnd_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff) (b : HomogeneousSymbol Y F V W m)
    (s : unitInterval) : b.conicCutoffSnd (X := X) (E := E) (χ₀.lineMap χ₁ s) =
      AffineMap.lineMap (b.conicCutoffSnd χ₀) (b.conicCutoffSnd χ₁) (s : ℝ) := by
  ext ⟨⟨x, y⟩, ξ, η⟩ : 2
  simp [AffineMap.lineMap_apply_module, add_smul, smul_smul]

/-! ### The cut-off external product -/

section ExternalProduct

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup W₀]
  [InnerProductSpace ℂ W₀] [CompleteSpace W₀] [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
  [CompleteSpace W₁]

open ContinuousLinearMap

/-- The external product block of the coefficients of two homogeneous symbols of the same degree
{lean}`m` on a common base is positively homogeneous of degree {lean}`m` in the covector. The real
scalar $`r^m` acts on block operators through $`\mathbb{C}`. -/
theorem externalProductBlock_coefficient_smul {Z G : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G] (a : HomogeneousSymbol Z G V₀ V₁ m)
    (b : HomogeneousSymbol Z G W₀ W₁ m) (z : Z) (ξ : G) {r : ℝ} (hr : 0 < r) :
    externalProductBlock (a.coefficient (z, r • ξ)) (b.coefficient (z, r • ξ)) =
      ((r ^ m : ℝ) : ℂ) • externalProductBlock (a.coefficient (z, ξ)) (b.coefficient (z, ξ)) := by
  rw [homogeneous _ _ _ _ hr, homogeneous _ _ _ _ hr, ← Complex.coe_smul, ← Complex.coe_smul,
    ← RCLike.ofReal_eq_complex_ofReal]
  exact externalProductBlock_ofReal_smul _ _ _

/-- The small-cone cut-off external product $`A_{\varepsilon}` of homogeneous symbols {lean}`a` on
{lean}`X` and {lean}`b` on {lean}`Y` of the same degree, for a conic cutoff {lean}`χ` and a real
{lean}`ε`: the homogeneous symbol on $`X \times Y` whose coefficient at $`((x, y), (\xi, \eta))` is
the external product block of the factors $`\chi(\|\xi\|^2 / (\rho^2 \varepsilon^2)) a(x, \xi)` and
$`\chi(\|\eta\|^2 / (\rho^2 \varepsilon^2)) b(y, \eta)` cut off in cones of angular size {lean}`ε`
around the two axes ({name}`HomogeneousSymbol.smallConeCutoffFst`,
{name}`HomogeneousSymbol.smallConeCutoffSnd`), where $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`.

For small {lean}`ε` it only removes thin cones around the axes from the uncut block of $`a (x, \xi)`
and $`b (y, \eta)` ({forward}`HomogeneousSymbol.coefficient_smallConeExternalProduct_of_le`), and is
close to it ({forward}`HomogeneousSymbol.exists_norm_coefficient_smallConeExternalProduct_sub_le`).
At $`\varepsilon = 1` it is the cut-off external product
{forward}`HomogeneousSymbol.externalProduct`. -/
def smallConeExternalProduct (χ : ConicCutoff) (ε : ℝ) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) :
    HomogeneousSymbol (X × Y) (E × F) (WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)))
      (WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁))) m where
  coefficient p := externalProductBlock ((a.smallConeCutoffFst χ ε).coefficient p)
    ((b.smallConeCutoffSnd χ ε).coefficient p)
  zero_covector _ := by simp
  contDiffOn_coefficient := contDiff_externalProductBlock.comp_contDiffOn
    ((a.smallConeCutoffFst χ ε).contDiffOn_coefficient.prodMk
      (b.smallConeCutoffSnd χ ε).contDiffOn_coefficient)
  -- The real action on block operators on the right side `t ^ m • _` is the restriction of the
  -- complex one, reached through a different, definitionally equal instance path, so it is
  -- `((t ^ m : ℝ) : ℂ) • _` by definition and `Complex.coe_smul` is not needed to match it.
  homogeneous x ξ t ht := externalProductBlock_coefficient_smul _ _ x ξ ht

@[simp]
theorem coefficient_smallConeExternalProduct (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) (x : X) (y : Y)
    (ξ : E) (η : F) :
    (a.smallConeExternalProduct χ ε b).coefficient ((x, y), (ξ, η)) =
      externalProductBlock (χ (‖ξ‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2)) • a.coefficient (x, ξ))
        (χ (‖η‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2)) • b.coefficient (y, η)) :=
  (rfl)

/-- The cut-off external product of homogeneous symbols {lean}`a` on {lean}`X` and {lean}`b` on
{lean}`Y` of the same degree: the homogeneous symbol on $`X \times Y` whose coefficient at
$`((x, y), (\xi, \eta))` is the external product block

$`[[a' \otimes 1, -(1 \otimes b'^*)], [1 \otimes b', a'^* \otimes 1]] : (V_0 \otimes W_0) \oplus (V_1 \otimes W_1) \to (V_1 \otimes W_0) \oplus (V_0 \otimes W_1)`

of the cut-off factors $`a' = \chi(\|\xi\|^2 / \rho^2) a(x, \xi)` and
$`b' = \chi(\|\eta\|^2 / \rho^2) b(y, \eta)`, where $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`. It is the
small-cone cut-off external product {name}`HomogeneousSymbol.smallConeExternalProduct` at
$`\varepsilon = 1`. -/
def externalProduct (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) :
    HomogeneousSymbol (X × Y) (E × F) (WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)))
      (WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁))) m :=
  a.smallConeExternalProduct χ 1 b

/-- The small-cone cut-off external product at $`\varepsilon = 1` is the cut-off external product
{name}`HomogeneousSymbol.externalProduct`. -/
@[simp]
theorem smallConeExternalProduct_one (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) :
    a.smallConeExternalProduct χ 1 b = a.externalProduct χ b :=
  (rfl)

@[simp]
theorem coefficient_externalProduct (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) (x : X) (y : Y) (ξ : E) (η : F) :
    (a.externalProduct χ b).coefficient ((x, y), (ξ, η)) =
      externalProductBlock (χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) • a.coefficient (x, ξ))
        (χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) • b.coefficient (y, η)) := by
  rw [← smallConeExternalProduct_one, coefficient_smallConeExternalProduct, one_pow, mul_one]

/-! ### The coefficient homotopy from the uncut to the cut-off external product -/

/-- The coefficient homotopy from the uncut external product of {lean}`a` and {lean}`b` to the
cut-off one {name}`HomogeneousSymbol.externalProduct`. At time {lean}`t` and
$`((x, y), (\xi, \eta))` it is the external product block of $`c_1 \cdot a (x, \xi)` and
$`c_2 \cdot b (y, \eta)`, whose coefficients $`c_1 = (1 - t) + t \chi(\|\xi\|^2 / \rho^2)` and
$`c_2 = (1 - t) + t \chi(\|\eta\|^2 / \rho^2)`, with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`, interpolate
from $`1` to the two cutoffs. At $`t = 0` it is the uncut block of $`a (x, \xi)` and $`b (y, \eta)`,
which need not be smooth along the axes $`\xi = 0` and $`\eta = 0`
({forward}`HomogeneousSymbol.externalProductHomotopy_zero`); at $`t = 1` it is the cut-off external
product ({forward}`HomogeneousSymbol.externalProductHomotopy_one`). -/
def externalProductHomotopy (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) (t : ℝ) (p : (X × Y) × (E × F)) :
    WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)) →L[ℂ] WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁)) :=
  externalProductBlock
    (AffineMap.lineMap 1 (χ (‖p.2.1‖ ^ 2 / (‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2))) t •
      a.coefficient (p.1.1, p.2.1))
    (AffineMap.lineMap 1 (χ (‖p.2.2‖ ^ 2 / (‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2))) t •
      b.coefficient (p.1.2, p.2.2))

@[simp]
theorem externalProductHomotopy_apply (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) (t : ℝ) (x : X) (y : Y) (ξ : E) (η : F) :
    a.externalProductHomotopy χ b t ((x, y), (ξ, η)) =
      externalProductBlock
        (AffineMap.lineMap 1 (χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t • a.coefficient (x, ξ))
        (AffineMap.lineMap 1 (χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t • b.coefficient (y, η)) :=
  (rfl)

/-- At time $`0` the homotopy is the uncut external product block of $`a (x, \xi)` and
$`b (y, \eta)`. -/
@[simp]
theorem externalProductHomotopy_zero (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) (p : (X × Y) × (E × F)) :
    a.externalProductHomotopy χ b 0 p =
      externalProductBlock (a.coefficient (p.1.1, p.2.1)) (b.coefficient (p.1.2, p.2.2)) := by
  simp [externalProductHomotopy]

/-- At time $`1` the homotopy is the cut-off external product. -/
@[simp]
theorem externalProductHomotopy_one (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) :
    a.externalProductHomotopy χ b 1 = (a.externalProduct χ b).coefficient := by
  funext ⟨⟨x, y⟩, ξ, η⟩
  simp

/-- At every time the homotopy is positively homogeneous of degree {lean}`m` in the covector
$`(\xi, \eta)`. The real scalar $`r^m` acts on block operators through $`\mathbb{C}`. -/
theorem externalProductHomotopy_smul (χ : ConicCutoff) (a : HomogeneousSymbol X E V₀ V₁ m)
    (b : HomogeneousSymbol Y F W₀ W₁ m) (t : ℝ) (x : X) (y : Y) (ξ : E) (η : F) {r : ℝ}
    (hr : 0 < r) :
    a.externalProductHomotopy χ b t ((x, y), r • (ξ, η)) =
      ((r ^ m : ℝ) : ℂ) • a.externalProductHomotopy χ b t ((x, y), (ξ, η)) := by
  have h₁ : AffineMap.lineMap 1 (χ (‖r • ξ‖ ^ 2 / (‖r • ξ‖ ^ 2 + ‖r • η‖ ^ 2))) t •
      a.coefficient (x, r • ξ) = ((r ^ m : ℝ) : ℂ) •
        (AffineMap.lineMap 1 (χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t • a.coefficient (x, ξ)) := by
    rw [norm_smul_sq_div_add_norm_smul_sq _ _ hr.ne', a.homogeneous _ _ _ hr, Complex.coe_smul,
      smul_comm]
  have h₂ : AffineMap.lineMap 1 (χ (‖r • η‖ ^ 2 / (‖r • ξ‖ ^ 2 + ‖r • η‖ ^ 2))) t •
      b.coefficient (y, r • η) = ((r ^ m : ℝ) : ℂ) •
        (AffineMap.lineMap 1 (χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t • b.coefficient (y, η)) := by
    rw [add_comm (‖r • ξ‖ ^ 2), norm_smul_sq_div_add_norm_smul_sq _ _ hr.ne', add_comm (‖η‖ ^ 2),
      b.homogeneous _ _ _ hr, Complex.coe_smul, smul_comm]
  rw [Prod.smul_mk, externalProductHomotopy_apply, externalProductHomotopy_apply, h₁, h₂,
    ← RCLike.ofReal_eq_complex_ofReal]
  exact externalProductBlock_ofReal_smul _ _ _

/-- For positive degree, proper frequency spaces and weakly locally compact (for instance
finite-dimensional) spaces of positions, the homotopy is jointly continuous in the time and the
point at every nonzero covector $`(\xi, \eta) \ne 0`, including along the axes $`\xi = 0` and
$`\eta = 0`. -/
theorem continuousOn_externalProductHomotopy [ProperSpace E] [ProperSpace F]
    [WeaklyLocallyCompactSpace X] [WeaklyLocallyCompactSpace Y] (χ : ConicCutoff)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) (hm : 0 < m) :
    ContinuousOn (fun q : ℝ × (X × Y) × (E × F) ↦ a.externalProductHomotopy χ b q.1 q.2)
      {q | q.2.2 ≠ 0} := by
  refine continuousOn_of_forall_continuousAt fun q hq ↦ ?_
  have hρ : ‖q.2.2.1‖ ^ 2 + ‖q.2.2.2‖ ^ 2 ≠ 0 := by
    have h : q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0 := by
      by_contra! h
      exact hq (Prod.ext h.1 h.2)
    rcases h with h | h <;> positivity
  -- The interpolated cutoff `lineMap 1 (χ (‖ζ‖² / ρ²)) t` is continuous wherever `ρ ≠ 0`.
  have hc : ∀ ζ : (X × Y) × (E × F) → ℝ, Continuous ζ → ContinuousAt
      (fun q : ℝ × (X × Y) × (E × F) ↦
        AffineMap.lineMap (1 : ℝ) (χ (ζ q.2 ^ 2 / (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2‖ ^ 2))) q.1) q :=
    fun ζ hζ ↦ continuousAt_const.lineMap (χ.continuous.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) hρ)) continuousAt_fst
  have h₁ : ContinuousAt (fun q : ℝ × (X × Y) × (E × F) ↦
      AffineMap.lineMap (1 : ℝ) (χ (‖q.2.2.1‖ ^ 2 / (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2‖ ^ 2))) q.1 •
        a.coefficient (q.2.1.1, q.2.2.1)) q :=
    (hc (fun p ↦ ‖p.2.1‖) (by fun_prop)).smul
      ((a.continuous_coefficient hm).comp (by fun_prop)).continuousAt
  have h₂ : ContinuousAt (fun q : ℝ × (X × Y) × (E × F) ↦
      AffineMap.lineMap (1 : ℝ) (χ (‖q.2.2.2‖ ^ 2 / (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2‖ ^ 2))) q.1 •
        b.coefficient (q.2.1.2, q.2.2.2)) q :=
    (hc (fun p ↦ ‖p.2.2‖) (by fun_prop)).smul
      ((b.continuous_coefficient hm).comp (by fun_prop)).continuousAt
  exact continuous_externalProductBlock.continuousAt.comp (h₁.prodMk h₂)

variable [CompleteSpace (V₀ ⊗[ℂ] W₀)] [CompleteSpace (V₁ ⊗[ℂ] W₁)] [CompleteSpace (V₁ ⊗[ℂ] W₀)]
  [CompleteSpace (V₀ ⊗[ℂ] W₁)] {a : HomogeneousSymbol X E V₀ V₁ m}
  {b : HomogeneousSymbol Y F W₀ W₁ m}

/-- For factors normalized by $`a^* a = a a^* = \|\xi\|^2` and $`b^* b = b b^* = \|\eta\|^2`, the
homotopy at time {lean}`t` satisfies $`H_t^* H_t = c_1^2 \|\xi\|^2 + c_2^2 \|\eta\|^2`, where
$`c_1 = \operatorname{lineMap}(1, \chi(\|\xi\|^2 / \rho^2), t)` and
$`c_2 = \operatorname{lineMap}(1, \chi(\|\eta\|^2 / \rho^2), t)` are its two interpolated cutoffs
and $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`. -/
theorem adjoint_comp_externalProductHomotopy (χ : ConicCutoff) (t : ℝ)
    (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1) :
    (a.externalProductHomotopy χ b t ((x, y), (ξ, η))).adjoint ∘L
        a.externalProductHomotopy χ b t ((x, y), (ξ, η)) =
      ((AffineMap.lineMap 1 (χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t ^ 2 * ‖ξ‖ ^ 2 +
        AffineMap.lineMap 1 (χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [← RCLike.ofReal_eq_complex_ofReal] at ha ha' hb hb'
  simp only [externalProductHomotopy_apply, ← Complex.coe_smul, ← RCLike.ofReal_eq_complex_ofReal]
  rw [adjoint_externalProductBlock_comp_self_of_eq_smul (adjoint_ofReal_smul_comp_ofReal_smul ha _)
    (ofReal_smul_comp_adjoint_ofReal_smul ha' _) (adjoint_ofReal_smul_comp_ofReal_smul hb _)
    (ofReal_smul_comp_adjoint_ofReal_smul hb' _), RCLike.ofReal_add]

/-- For factors normalized by $`a^* a = a a^* = \|\xi\|^2` and $`b^* b = b b^* = \|\eta\|^2`, the
homotopy at time {lean}`t` satisfies $`H_t H_t^* = c_1^2 \|\xi\|^2 + c_2^2 \|\eta\|^2`, with the
interpolated cutoffs $`c_1` and $`c_2` of
{name}`HomogeneousSymbol.adjoint_comp_externalProductHomotopy`. -/
theorem externalProductHomotopy_comp_adjoint (χ : ConicCutoff) (t : ℝ)
    (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1) :
    a.externalProductHomotopy χ b t ((x, y), (ξ, η)) ∘L
        (a.externalProductHomotopy χ b t ((x, y), (ξ, η))).adjoint =
      ((AffineMap.lineMap 1 (χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t ^ 2 * ‖ξ‖ ^ 2 +
        AffineMap.lineMap 1 (χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [← RCLike.ofReal_eq_complex_ofReal] at ha ha' hb hb'
  simp only [externalProductHomotopy_apply, ← Complex.coe_smul, ← RCLike.ofReal_eq_complex_ofReal]
  rw [externalProductBlock_comp_adjoint_of_eq_smul (adjoint_ofReal_smul_comp_ofReal_smul ha _)
    (ofReal_smul_comp_adjoint_ofReal_smul ha' _) (adjoint_ofReal_smul_comp_ofReal_smul hb _)
    (ofReal_smul_comp_adjoint_ofReal_smul hb' _), RCLike.ofReal_add]

/-- *The homotopy stays elliptic.* For normalized factors and every time $`t \le 1`, in particular
along $`[0, 1]`, $`(\|\xi\|^2 + \|\eta\|^2) \|w\|^2 \le 2 \|H_t w\|^2`. -/
theorem le_two_mul_norm_externalProductHomotopy_apply_sq (χ : ConicCutoff) {t : ℝ} (ht : t ≤ 1)
    (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (w : WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))) :
    (‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ‖w‖ ^ 2 ≤
      2 * ‖a.externalProductHomotopy χ b t ((x, y), (ξ, η)) w‖ ^ 2 := by
  rw [norm_apply_sq_of_adjoint_comp_eq_smul
    (adjoint_comp_externalProductHomotopy χ t x y ξ η ha ha' hb hb') w, ← mul_assoc]
  gcongr
  exact χ.add_le_two_mul_lineMap (by positivity) (by positivity) ht

/-- *The adjoint of the homotopy stays elliptic.* For normalized factors and every time $`t \le 1`,
$`(\|\xi\|^2 + \|\eta\|^2) \|w\|^2 \le 2 \|H_t^* w\|^2`. -/
theorem le_two_mul_norm_adjoint_externalProductHomotopy_apply_sq (χ : ConicCutoff) {t : ℝ}
    (ht : t ≤ 1) (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (w : WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁))) :
    (‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ‖w‖ ^ 2 ≤
      2 * ‖(a.externalProductHomotopy χ b t ((x, y), (ξ, η))).adjoint w‖ ^ 2 := by
  rw [norm_apply_sq_of_adjoint_comp_eq_smul (by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact externalProductHomotopy_comp_adjoint χ t x y ξ η ha ha' hb hb') w, ← mul_assoc]
  gcongr
  exact χ.add_le_two_mul_lineMap (by positivity) (by positivity) ht

/-- For factors normalized by $`a^* a = a a^* = \|\xi\|^2` and $`b^* b = b b^* = \|\eta\|^2`, the
cut-off external product satisfies
$`A_{\chi}^* A_{\chi} = \chi(\|\xi\|^2 / \rho^2)^2 \|\xi\|^2 + \chi(\|\eta\|^2 / \rho^2)^2 \|\eta\|^2`,
with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`. -/
theorem adjoint_comp_coefficient_externalProduct (χ : ConicCutoff)
    (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1) :
    ((a.externalProduct χ b).coefficient ((x, y), (ξ, η))).adjoint ∘L
        (a.externalProduct χ b).coefficient ((x, y), (ξ, η)) =
      ((χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) ^ 2 * ‖ξ‖ ^ 2 +
        χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) • 1 := by
  simpa using adjoint_comp_externalProductHomotopy χ 1 x y ξ η ha ha' hb hb'

/-- For factors normalized by $`a^* a = a a^* = \|\xi\|^2` and $`b^* b = b b^* = \|\eta\|^2`, the
cut-off external product satisfies
$`A_{\chi} A_{\chi}^* = \chi(\|\xi\|^2 / \rho^2)^2 \|\xi\|^2 + \chi(\|\eta\|^2 / \rho^2)^2 \|\eta\|^2`,
with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`. -/
theorem coefficient_externalProduct_comp_adjoint (χ : ConicCutoff)
    (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1) :
    (a.externalProduct χ b).coefficient ((x, y), (ξ, η)) ∘L
        ((a.externalProduct χ b).coefficient ((x, y), (ξ, η))).adjoint =
      ((χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) ^ 2 * ‖ξ‖ ^ 2 +
        χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) • 1 := by
  simpa using externalProductHomotopy_comp_adjoint χ 1 x y ξ η ha ha' hb hb'

/-- Ellipticity of the cut-off external product of normalized factors:
$`(\|\xi\|^2 + \|\eta\|^2) \|w\|^2 \le 2 \|A_{\chi} w\|^2`. -/
theorem le_two_mul_norm_coefficient_externalProduct_apply_sq (χ : ConicCutoff)
    (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (w : WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))) :
    (‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ‖w‖ ^ 2 ≤
      2 * ‖(a.externalProduct χ b).coefficient ((x, y), (ξ, η)) w‖ ^ 2 := by
  simpa using le_two_mul_norm_externalProductHomotopy_apply_sq χ le_rfl x y ξ η ha ha' hb hb' w

/-- Ellipticity of the adjoint of the cut-off external product of normalized factors:
$`(\|\xi\|^2 + \|\eta\|^2) \|w\|^2 \le 2 \|A_{\chi}^* w\|^2`. -/
theorem le_two_mul_norm_adjoint_coefficient_externalProduct_apply_sq (χ : ConicCutoff)
    (x : X) (y : Y) (ξ : E) (η : F)
    (ha : (a.coefficient (x, ξ)).adjoint ∘L a.coefficient (x, ξ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (ha' : a.coefficient (x, ξ) ∘L (a.coefficient (x, ξ)).adjoint = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb : (b.coefficient (y, η)).adjoint ∘L b.coefficient (y, η) = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (hb' : b.coefficient (y, η) ∘L (b.coefficient (y, η)).adjoint = ((‖η‖ ^ 2 : ℝ) : ℂ) • 1)
    (w : WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁))) :
    (‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ‖w‖ ^ 2 ≤
      2 * ‖((a.externalProduct χ b).coefficient ((x, y), (ξ, η))).adjoint w‖ ^ 2 := by
  simpa using
    le_two_mul_norm_adjoint_externalProductHomotopy_apply_sq χ le_rfl x y ξ η ha ha' hb hb' w

end ExternalProduct

/-! ### Elliptic factors and independence of the choices -/

section Elliptic

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup W₀]
  [InnerProductSpace ℂ W₀] [CompleteSpace W₀] [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
  [CompleteSpace W₁]

open ContinuousLinearMap

/-- The straight lines $`s \mapsto ((1 - s) a + s a') \boxtimes_{\chi} ((1 - s) b + s b')` of
cut-off external products, for instance the line from elliptic factors to their normalizations, are
jointly continuous in the time and the point at every nonzero covector $`(\xi, \eta) \ne 0`. -/
theorem continuousOn_coefficient_externalProduct_lineMap (χ : ConicCutoff)
    (a a' : HomogeneousSymbol X E V₀ V₁ m) (b b' : HomogeneousSymbol Y F W₀ W₁ m) :
    ContinuousOn (fun q : ℝ × (X × Y) × (E × F) ↦
      ((AffineMap.lineMap a a' q.1).externalProduct χ (AffineMap.lineMap b b' q.1)).coefficient
        q.2) {q | q.2.2 ≠ 0} := by
  have h₁ := continuousOn_coefficient_lineMap (a.conicCutoffFst (Y := Y) (F := F) χ)
    (a'.conicCutoffFst χ)
  have h₂ := continuousOn_coefficient_lineMap (b.conicCutoffSnd (X := X) (E := E) χ)
    (b'.conicCutoffSnd χ)
  refine (continuous_externalProductBlock.comp_continuousOn (h₁.prodMk h₂)).congr
    fun ⟨t, ⟨x, y⟩, ξ, η⟩ _ ↦ ?_
  simp only [Function.comp_apply, ← conicCutoffFst_lineMap, ← conicCutoffSnd_lineMap,
    coefficient_externalProduct, coefficient_conicCutoffFst, coefficient_conicCutoffSnd]

/-- The cut-off external products $`a \boxtimes_{\chi_s} b` for the convex combinations
$`\chi_s = (1 - s) \chi_0 + s \chi_1` of two conic cutoffs ({name}`ConicCutoff.lineMap`) are jointly
continuous in $`s \in [0, 1]` and the point at every nonzero covector $`(\xi, \eta) \ne 0`. -/
theorem continuousOn_coefficient_externalProduct_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) :
    ContinuousOn (fun q : unitInterval × (X × Y) × (E × F) ↦
      (a.externalProduct (χ₀.lineMap χ₁ q.1) b).coefficient q.2) {q | q.2.2 ≠ 0} := by
  have hc : Continuous fun q : unitInterval × (X × Y) × (E × F) ↦ ((q.1 : ℝ), q.2) := by
    fun_prop
  have h₁ := (continuousOn_coefficient_lineMap (a.conicCutoffFst (Y := Y) (F := F) χ₀)
    (a.conicCutoffFst χ₁)).comp (s := {q | q.2.2 ≠ 0}) hc.continuousOn fun _ hq ↦ hq
  have h₂ := (continuousOn_coefficient_lineMap (b.conicCutoffSnd (X := X) (E := E) χ₀)
    (b.conicCutoffSnd χ₁)).comp (s := {q | q.2.2 ≠ 0}) hc.continuousOn fun _ hq ↦ hq
  refine (continuous_externalProductBlock.comp_continuousOn (h₁.prodMk h₂)).congr
    fun ⟨t, ⟨x, y⟩, ξ, η⟩ _ ↦ ?_
  simp only [Function.comp_apply, ← conicCutoffFst_conicCutoffLineMap,
    ← conicCutoffSnd_conicCutoffLineMap, coefficient_externalProduct, coefficient_conicCutoffFst,
    coefficient_conicCutoffSnd]

/-! ### Positivity relative to the uncut external product -/

section Positivity

variable {a : HomogeneousSymbol X E V₀ V₁ m} {b : HomogeneousSymbol Y F W₀ W₁ m}

/-- At a nonzero covector $`(\xi, \eta)` one of $`\|\xi\|^2 / \rho^2` and $`\|\eta\|^2 / \rho^2`,
with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`, is at least $`1 / 2`. If the scalars $`c_1, c_2 \ge 0`
multiplying $`a (x, \xi)` and $`b (y, \eta)` are $`1` in the first and in the second case
respectively, then the external product block of $`c_1 a (x, \xi)` and $`c_2 b (y, \eta)` is
positive relative to the uncut block of $`a (x, \xi)` and $`b (y, \eta)`. -/
private theorem re_inner_externalProductBlock_smul_pos (ha : a.IsElliptic) (hb : b.IsElliptic)
    {x : X} {y : Y} {ξ : E} {η : F} (hξη : (ξ, η) ≠ 0) {c₁ c₂ : ℝ} (hc₁0 : 0 ≤ c₁)
    (hc₂0 : 0 ≤ c₂) (hc₁ : 1 / 2 ≤ ‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2) → c₁ = 1)
    (hc₂ : 1 / 2 ≤ ‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2) → c₂ = 1)
    {w : WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))} (hw : w ≠ 0) :
    0 < RCLike.re ⟪externalProductBlock (a.coefficient (x, ξ)) (b.coefficient (y, η)) w,
      externalProductBlock (c₁ • a.coefficient (x, ξ)) (c₂ • b.coefficient (y, η)) w⟫_ℂ := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← RCLike.ofReal_eq_complex_ofReal]
  rcases ne_zero_and_one_half_le_norm_fst_sq_div_or hξη with ⟨hξ, h⟩ | ⟨hη, h⟩
  · have hA := isElliptic_iff.1 ha x ξ hξ
    exact re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left hA.injective
      hA.adjoint.injective _ (by rw [hc₁ h]; exact one_pos) hc₂0 hw
  · have hB := isElliptic_iff.1 hb y η hη
    exact re_inner_externalProductBlock_ofReal_smul_apply_pos_of_right hB.injective
      hB.adjoint.injective _ hc₁0 (by rw [hc₂ h]; exact one_pos) hw

/-- *The small-cone cut-off external product is positive relative to the uncut one.* Let {lean}`a`
and {lean}`b` be elliptic, with no normalization, and let $`0 < |\varepsilon| \le 1`. At every
nonzero covector $`(\xi, \eta)` and for every $`w \ne 0`,

$`0 < \operatorname{re} \langle A w, A_{\varepsilon}((x, y), (\xi, \eta)) w \rangle`,

where $`A` is the uncut external product block of $`a (x, \xi)` and $`b (y, \eta)`. The two blocks
only differ by the cutoffs, which are nonnegative, and one of them is $`1` on a factor that is
invertible there; so the real part is a nonnegative combination of squared norms with a positive
term ({name}`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply`). Unlike the
closeness {forward}`HomogeneousSymbol.exists_norm_coefficient_smallConeExternalProduct_sub_le`, this
needs no smallness of {lean}`ε`. At $`\varepsilon = 1` it is the statement for the cut-off external
product $`A_{\chi}`. -/
theorem IsElliptic.re_inner_externalProductBlock_smallConeExternalProduct_pos (ha : a.IsElliptic)
    (hb : b.IsElliptic) (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) (x : X) (y : Y)
    {ξ : E} {η : F} (hξη : (ξ, η) ≠ 0) {w : WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))}
    (hw : w ≠ 0) :
    0 < RCLike.re ⟪externalProductBlock (a.coefficient (x, ξ)) (b.coefficient (y, η)) w,
      (a.smallConeExternalProduct χ ε b).coefficient ((x, y), (ξ, η)) w⟫_ℂ := by
  rw [coefficient_smallConeExternalProduct]
  exact re_inner_externalProductBlock_smul_pos ha hb hξη (χ.nonneg _) (χ.nonneg _)
    (smallConeCutoff_eq_one χ hε hε1) (smallConeCutoff_eq_one χ hε hε1) hw

/-- *The coefficient homotopy from the uncut to the cut-off external product is positive relative to
its start*, the uncut block $`A`, at every time $`t \le 1` and every nonzero covector, for elliptic
factors with no normalization: for $`t \le 1` the interpolated cutoffs $`(1 - t) + t \chi` are
nonnegative, and they are $`1` where {lean}`χ` is. -/
theorem IsElliptic.re_inner_externalProductBlock_externalProductHomotopy_pos (ha : a.IsElliptic)
    (hb : b.IsElliptic) (χ : ConicCutoff) {t : ℝ} (ht : t ≤ 1) (x : X) (y : Y) {ξ : E} {η : F}
    (hξη : (ξ, η) ≠ 0) {w : WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))} (hw : w ≠ 0) :
    0 < RCLike.re ⟪externalProductBlock (a.coefficient (x, ξ)) (b.coefficient (y, η)) w,
      a.externalProductHomotopy χ b t ((x, y), (ξ, η)) w⟫_ℂ := by
  rw [externalProductHomotopy_apply]
  exact re_inner_externalProductBlock_smul_pos ha hb hξη
    ((χ.nonneg _).trans (χ.le_lineMap ht _)) ((χ.nonneg _).trans (χ.le_lineMap ht _))
    (fun h ↦ by rw [χ.apply_eq_one_of_one_div_two_le h, AffineMap.lineMap_same_apply])
    (fun h ↦ by rw [χ.apply_eq_one_of_one_div_two_le h, AffineMap.lineMap_same_apply]) hw

end Positivity

variable [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ W₀]
  [FiniteDimensional ℂ W₁] {a : HomogeneousSymbol X E V₀ V₁ m}
  {b : HomogeneousSymbol Y F W₀ W₁ m}

/-- At a nonzero covector $`(\xi, \eta)` one of $`\|\xi\|^2 / \rho^2` and $`\|\eta\|^2 / \rho^2`,
with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`, is at least $`1 / 2`. If the scalar {lean}`c₁` multiplying
$`a (x, \xi)` is $`1` in the first case and the scalar {lean}`c₂` multiplying $`b (y, \eta)` is $`1`
in the second, then the external product block of $`c_1 a (x, \xi)` and $`c_2 b (y, \eta)` has an
invertible factor, hence is invertible. -/
private theorem isInvertible_externalProductBlock_smul (ha : a.IsElliptic) (hb : b.IsElliptic)
    {x : X} {y : Y} {ξ : E} {η : F} (hξη : (ξ, η) ≠ 0) {c₁ c₂ : ℝ}
    (hc₁ : 1 / 2 ≤ ‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2) → c₁ = 1)
    (hc₂ : 1 / 2 ≤ ‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2) → c₂ = 1) :
    (externalProductBlock (c₁ • a.coefficient (x, ξ))
      (c₂ • b.coefficient (y, η))).IsInvertible := by
  rcases ne_zero_and_one_half_le_norm_fst_sq_div_or hξη with ⟨hξ, h⟩ | ⟨hη, h⟩
  · rw [hc₁ h, one_smul]
    exact isInvertible_externalProductBlock_of_left (isElliptic_iff.1 ha x ξ hξ) _
  · rw [hc₂ h, one_smul]
    exact isInvertible_externalProductBlock_of_right (isElliptic_iff.1 hb y η hη) _

/-- *The small-cone cut-off external product of elliptic symbols is elliptic* for
$`0 < |\varepsilon| \le 1`, with finite-dimensional fibres and no normalization of the factors. At a
nonzero covector $`(\xi, \eta)` one of $`\|\xi\|^2 / \rho^2` and $`\|\eta\|^2 / \rho^2` is at least
$`1 / 2`, and dividing it by $`\varepsilon^2 \le 1` keeps it there, so the corresponding cutoff is
$`1` and that factor of the block is invertible. -/
theorem IsElliptic.smallConeExternalProduct (ha : a.IsElliptic) (hb : b.IsElliptic)
    (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) :
    (a.smallConeExternalProduct χ ε b).IsElliptic := by
  refine isElliptic_iff.2 fun ⟨x, y⟩ ⟨ξ, η⟩ hξη ↦ ?_
  rw [coefficient_smallConeExternalProduct]
  exact isInvertible_externalProductBlock_smul ha hb hξη (smallConeCutoff_eq_one χ hε hε1)
    (smallConeCutoff_eq_one χ hε hε1)

/-- *The cut-off external product of elliptic symbols is elliptic*, for finite-dimensional
fibres and with no normalization of the factors. This is the case $`\varepsilon = 1` of
{name}`HomogeneousSymbol.IsElliptic.smallConeExternalProduct`. -/
theorem IsElliptic.externalProduct (ha : a.IsElliptic) (hb : b.IsElliptic) (χ : ConicCutoff) :
    (a.externalProduct χ b).IsElliptic := by
  rw [← smallConeExternalProduct_one]
  exact ha.smallConeExternalProduct hb χ one_ne_zero (by simp)

/-- *The coefficient homotopy from the uncut to the cut-off external product is invertible* at every
time {lean}`t` and every nonzero covector, for elliptic factors with finite-dimensional fibres and
with no normalization: where a cutoff is $`1`, so is its interpolation $`(1 - t) + t \chi`. -/
theorem IsElliptic.isInvertible_externalProductHomotopy (ha : a.IsElliptic) (hb : b.IsElliptic)
    (χ : ConicCutoff) (t : ℝ) (x : X) (y : Y) {ξ : E} {η : F} (hξη : (ξ, η) ≠ 0) :
    (a.externalProductHomotopy χ b t ((x, y), (ξ, η))).IsInvertible := by
  rw [externalProductHomotopy_apply]
  exact isInvertible_externalProductBlock_smul ha hb hξη
    (fun h ↦ by rw [χ.apply_eq_one_of_one_div_two_le h, AffineMap.lineMap_same_apply])
    (fun h ↦ by rw [χ.apply_eq_one_of_one_div_two_le h, AffineMap.lineMap_same_apply])

/-- *Normalization independence.* For elliptic factors with finite-dimensional fibres, the cut-off
external products of the straight lines $`(1 - s) a + s \|\xi\|^m U_a` and
$`(1 - s) b + s \|\eta\|^m U_b` from the factors to their normalizations
({name}`HomogeneousSymbol.normalize`) are elliptic for every $`s \in [0, 1]`. So
$`a \boxtimes_{\chi} b` is joined to the cut-off external product of the normalized factors by
elliptic symbols, continuously in {lean}`s`
({name}`HomogeneousSymbol.continuousOn_coefficient_externalProduct_lineMap`). -/
theorem IsElliptic.externalProduct_lineMap_normalize (ha : a.IsElliptic) (hb : b.IsElliptic)
    (χ : ConicCutoff) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((AffineMap.lineMap a (a.normalize ha) s).externalProduct χ
      (AffineMap.lineMap b (b.normalize hb) s)).IsElliptic :=
  (a.isElliptic_lineMap_normalize ha hs).externalProduct (b.isElliptic_lineMap_normalize hb hs) χ

end Elliptic

/-! ### The small-cone cut-off external product -/

section SmallCone

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup W₀]
  [InnerProductSpace ℂ W₀] [CompleteSpace W₀] [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
  [CompleteSpace W₁]

open ContinuousLinearMap

/-- On the cone where $`\|\xi\|^2 \ge \varepsilon^2 \rho^2 / 2` and
$`\|\eta\|^2 \ge \varepsilon^2 \rho^2 / 2`, with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2`, both small-cone
cutoffs are $`1`, and the small-cone cut-off external product is the uncut external product block of
$`a (x, \xi)` and $`b (y, \eta)`. -/
theorem coefficient_smallConeExternalProduct_of_le (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) (x : X) (y : Y)
    {ξ : E} {η : F} (hξ : ε ^ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) / 2 ≤ ‖ξ‖ ^ 2)
    (hη : ε ^ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) / 2 ≤ ‖η‖ ^ 2) :
    (a.smallConeExternalProduct χ ε b).coefficient ((x, y), (ξ, η)) =
      externalProductBlock (a.coefficient (x, ξ)) (b.coefficient (y, η)) :=
  congr_arg₂ externalProductBlock (coefficient_smallConeCutoffFst_of_le χ hε a x y hξ)
    (coefficient_smallConeCutoffSnd_of_le χ hε b x y hη)

/-- *The small-cone cut-off external product is close to the uncut one.* For degree $`m \ge 0`,
proper frequency spaces and compact sets {lean}`K` and {lean}`L` of positions there is a constant
$`C` such that, with $`\rho^2 = \|\xi\|^2 + \|\eta\|^2` and $`A` the uncut external product block
$`[[a (x, \xi) \otimes 1, -(1 \otimes b (y, \eta)^*)], [1 \otimes b (y, \eta), a (x, \xi)^* \otimes 1]]`,

$`\|A_{\varepsilon} ((x, y), (\xi, \eta)) - A\| \le C |\varepsilon|^m \rho^m`

for every conic cutoff $`\chi`, every $`\varepsilon \ne 0`, every $`x \in K`, $`y \in L` and every
covector $`(\xi, \eta)`. A factor only changes where its cutoff is not $`1`; there
$`\|\xi\| \le |\varepsilon| \rho` (respectively $`\|\eta\| \le |\varepsilon| \rho`), so
$`\|a (x, \xi)\| \le C \|\xi\|^m \le C |\varepsilon|^m \rho^m`. For degree $`1` and on the product
cosphere $`\rho = 1`, the small-cone cut-off external products are uniformly $`O(\varepsilon)` close
to the uncut external product. -/
theorem exists_norm_coefficient_smallConeExternalProduct_sub_le [ProperSpace E] [ProperSpace F]
    (hm : 0 ≤ m) (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m)
    {K : Set X} {L : Set Y} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) {ε : ℝ}, ε ≠ 0 → ∀ x ∈ K, ∀ y ∈ L, ∀ (ξ : E) (η : F),
      ‖(a.smallConeExternalProduct χ ε b).coefficient ((x, y), (ξ, η)) -
          externalProductBlock (a.coefficient (x, ξ)) (b.coefficient (y, η))‖ ≤
        C * |ε| ^ m * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ^ (m / 2) := by
  obtain ⟨Ca, hCa0, hCa⟩ := a.exists_norm_coefficient_le hK
  obtain ⟨Cb, hCb0, hCb⟩ := b.exists_norm_coefficient_le hL
  refine ⟨2 * (Ca + Cb), by positivity, fun χ ε hε x hx y hy ξ η ↦ ?_⟩
  set c₁ := χ (‖ξ‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2))
  set c₂ := χ (‖η‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2))
  -- The difference is the external product block of the two changes `(c - 1) • _`.
  have hsplit : externalProductBlock (c₁ • a.coefficient (x, ξ)) (c₂ • b.coefficient (y, η)) -
      externalProductBlock (a.coefficient (x, ξ)) (b.coefficient (y, η)) =
      externalProductBlock ((c₁ - 1) • a.coefficient (x, ξ))
        ((c₂ - 1) • b.coefficient (y, η)) := by
    simp only [← externalProductBlock_sub, sub_smul, one_smul]
  have hρ : 0 ≤ ‖ξ‖ ^ 2 + ‖η‖ ^ 2 := by positivity
  have h₁ := χ.norm_apply_sub_one_smul_le hε hm (norm_nonneg ξ) hρ
    (fun h ↦ pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h).1) hCa0 (hCa x hx ξ)
  have h₂ := χ.norm_apply_sub_one_smul_le hε hm (norm_nonneg η) hρ
    (fun h ↦ pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h).2) hCb0 (hCb y hy η)
  rw [Real.mul_rpow (abs_nonneg _) (Real.sqrt_nonneg _), ← Real.rpow_div_two_eq_sqrt _ hρ,
    ← mul_assoc] at h₁ h₂
  rw [coefficient_smallConeExternalProduct, hsplit]
  refine (norm_externalProductBlock_le _ _).trans ?_
  linarith

/-- The coefficient homotopy from the small-cone cut-off external product $`A_{\varepsilon}` to the
cut-off external product $`A_{\chi}`. At time {lean}`t` and $`((x, y), (\xi, \eta))` it is the
external product block of $`c_1 \cdot a (x, \xi)` and $`c_2 \cdot b (y, \eta)`, whose coefficients
$`c_1 = (1 - t) \chi(\|\xi\|^2 / (\rho^2 \varepsilon^2)) + t \chi(\|\xi\|^2 / \rho^2)` and
$`c_2 = (1 - t) \chi(\|\eta\|^2 / (\rho^2 \varepsilon^2)) + t \chi(\|\eta\|^2 / \rho^2)`, with
$`\rho^2 = \|\xi\|^2 + \|\eta\|^2`, interpolate between the two cutoffs. At $`t = 0` it is
$`A_{\varepsilon}` ({forward}`HomogeneousSymbol.smallConeExternalProductHomotopy_zero`); at $`t = 1`
it is $`A_{\chi}` ({forward}`HomogeneousSymbol.smallConeExternalProductHomotopy_one`). At each time
it is the external product block of the coefficients of two homogeneous symbols, the straight lines
from {name}`HomogeneousSymbol.smallConeCutoffFst` to {name}`HomogeneousSymbol.conicCutoffFst` and
from {name}`HomogeneousSymbol.smallConeCutoffSnd` to {name}`HomogeneousSymbol.conicCutoffSnd`; so
unlike {name}`HomogeneousSymbol.externalProductHomotopy`, every stage is smooth at nonzero
covectors. -/
def smallConeExternalProductHomotopy (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) (t : ℝ)
    (p : (X × Y) × (E × F)) :
    WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁)) →L[ℂ] WithLp 2 ((V₁ ⊗[ℂ] W₀) × (V₀ ⊗[ℂ] W₁)) :=
  externalProductBlock
    ((AffineMap.lineMap (a.smallConeCutoffFst χ ε) (a.conicCutoffFst χ) t).coefficient p)
    ((AffineMap.lineMap (b.smallConeCutoffSnd χ ε) (b.conicCutoffSnd χ) t).coefficient p)

@[simp]
theorem smallConeExternalProductHomotopy_apply (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) (t : ℝ) (x : X)
    (y : Y) (ξ : E) (η : F) :
    a.smallConeExternalProductHomotopy χ ε b t ((x, y), (ξ, η)) =
      externalProductBlock
        (AffineMap.lineMap (χ (‖ξ‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2)))
          (χ (‖ξ‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t • a.coefficient (x, ξ))
        (AffineMap.lineMap (χ (‖η‖ ^ 2 / ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) * ε ^ 2)))
          (χ (‖η‖ ^ 2 / (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) t • b.coefficient (y, η)) := by
  simp [smallConeExternalProductHomotopy, AffineMap.lineMap_apply_module, add_smul, smul_smul]

/-- At time $`0` the homotopy is the small-cone cut-off external product. -/
@[simp]
theorem smallConeExternalProductHomotopy_zero (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) :
    a.smallConeExternalProductHomotopy χ ε b 0 =
      (a.smallConeExternalProduct χ ε b).coefficient := by
  funext p
  simp [smallConeExternalProductHomotopy, smallConeExternalProduct]

/-- At time $`1` the homotopy is the cut-off external product. -/
@[simp]
theorem smallConeExternalProductHomotopy_one (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) :
    a.smallConeExternalProductHomotopy χ ε b 1 = (a.externalProduct χ b).coefficient := by
  funext ⟨⟨x, y⟩, ξ, η⟩
  simp

/-- At every time the homotopy is positively homogeneous of degree {lean}`m` in the covector
$`(\xi, \eta)`. The real scalar $`r^m` acts on block operators through $`\mathbb{C}`. -/
theorem smallConeExternalProductHomotopy_smul (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) (t : ℝ) (x : X)
    (y : Y) (ξ : E) (η : F) {r : ℝ} (hr : 0 < r) :
    a.smallConeExternalProductHomotopy χ ε b t ((x, y), r • (ξ, η)) =
      ((r ^ m : ℝ) : ℂ) • a.smallConeExternalProductHomotopy χ ε b t ((x, y), (ξ, η)) :=
  externalProductBlock_coefficient_smul _ _ (x, y) (ξ, η) hr

/-- The homotopy from the small-cone cut-off external product to the cut-off external product is
jointly continuous in the time and the point at every nonzero covector $`(\xi, \eta) \ne 0`. -/
theorem continuousOn_smallConeExternalProductHomotopy (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) :
    ContinuousOn
      (fun q : ℝ × (X × Y) × (E × F) ↦ a.smallConeExternalProductHomotopy χ ε b q.1 q.2)
      {q | q.2.2 ≠ 0} :=
  continuous_externalProductBlock.comp_continuousOn
    ((continuousOn_coefficient_lineMap _ _).prodMk (continuousOn_coefficient_lineMap _ _))

/-- The homotopy from the small-cone cut-off external product to the cut-off external product is
jointly smooth in the time and the point at every nonzero covector $`(\xi, \eta) \ne 0`. -/
theorem contDiffOn_smallConeExternalProductHomotopy (χ : ConicCutoff) (ε : ℝ)
    (a : HomogeneousSymbol X E V₀ V₁ m) (b : HomogeneousSymbol Y F W₀ W₁ m) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (X × Y) × (E × F) ↦ a.smallConeExternalProductHomotopy χ ε b q.1 q.2)
      {q | q.2.2 ≠ 0} :=
  contDiff_externalProductBlock.comp_contDiffOn
    ((contDiffOn_coefficient_lineMap _ _).prodMk (contDiffOn_coefficient_lineMap _ _))

section Positivity

variable {a : HomogeneousSymbol X E V₀ V₁ m} {b : HomogeneousSymbol Y F W₀ W₁ m}

/-- *The homotopy from the small-cone to the cut-off external product is positive relative to the
uncut block* $`A` at every time $`t \in [0, 1]` and every nonzero covector, for elliptic factors,
$`0 < |\varepsilon| \le 1` and no normalization: its cutoffs are convex combinations of nonnegative
cutoffs, and they are $`1` where the cutoff of $`A_{\chi}` is. -/
theorem IsElliptic.re_inner_externalProductBlock_smallConeExternalProductHomotopy_pos
    (ha : a.IsElliptic) (hb : b.IsElliptic) (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0)
    (hε1 : |ε| ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : X) (y : Y) {ξ : E} {η : F}
    (hξη : (ξ, η) ≠ 0) {w : WithLp 2 ((V₀ ⊗[ℂ] W₀) × (V₁ ⊗[ℂ] W₁))} (hw : w ≠ 0) :
    0 < RCLike.re ⟪externalProductBlock (a.coefficient (x, ξ)) (b.coefficient (y, η)) w,
      a.smallConeExternalProductHomotopy χ ε b t ((x, y), (ξ, η)) w⟫_ℂ := by
  rw [smallConeExternalProductHomotopy_apply]
  exact re_inner_externalProductBlock_smul_pos ha hb hξη
    ((convex_Ici (0 : ℝ)).lineMap_mem (χ.nonneg _) (χ.nonneg _) ht)
    ((convex_Ici (0 : ℝ)).lineMap_mem (χ.nonneg _) (χ.nonneg _) ht)
    (fun h ↦ by rw [smallConeCutoff_eq_one χ hε hε1 h, χ.apply_eq_one_of_one_div_two_le h,
      AffineMap.lineMap_same_apply])
    (fun h ↦ by rw [smallConeCutoff_eq_one χ hε hε1 h, χ.apply_eq_one_of_one_div_two_le h,
      AffineMap.lineMap_same_apply]) hw

end Positivity

variable [FiniteDimensional ℂ V₀] [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ W₀]
  [FiniteDimensional ℂ W₁] {a : HomogeneousSymbol X E V₀ V₁ m}
  {b : HomogeneousSymbol Y F W₀ W₁ m}

/-- *The homotopy from the small-cone to the cut-off external product is invertible* at every time
{lean}`t` and every nonzero covector, for elliptic factors with finite-dimensional fibres,
$`0 < |\varepsilon| \le 1` and no normalization: where the cutoff of $`A_{\chi}` is forced to be
$`1`, so is that of $`A_{\varepsilon}`, hence so is every combination of the two. Together with
{name}`HomogeneousSymbol.continuousOn_smallConeExternalProductHomotopy` this joins
$`A_{\varepsilon}` to $`A_{\chi}` through elliptic symbols. -/
theorem IsElliptic.isInvertible_smallConeExternalProductHomotopy (ha : a.IsElliptic)
    (hb : b.IsElliptic) (χ : ConicCutoff) {ε : ℝ} (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) (t : ℝ) (x : X)
    (y : Y) {ξ : E} {η : F} (hξη : (ξ, η) ≠ 0) :
    (a.smallConeExternalProductHomotopy χ ε b t ((x, y), (ξ, η))).IsInvertible := by
  rw [smallConeExternalProductHomotopy_apply]
  exact isInvertible_externalProductBlock_smul ha hb hξη
    (fun h ↦ by rw [smallConeCutoff_eq_one χ hε hε1 h, χ.apply_eq_one_of_one_div_two_le h,
      AffineMap.lineMap_same_apply])
    (fun h ↦ by rw [smallConeCutoff_eq_one χ hε hε1 h, χ.apply_eq_one_of_one_div_two_le h,
      AffineMap.lineMap_same_apply])

end SmallCone

end HomogeneousSymbol

end TauCeti
