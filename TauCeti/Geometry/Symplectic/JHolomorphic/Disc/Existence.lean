/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normalized
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Pompeiu.Holder.Operator
import TauCeti.Analysis.Complex.Pompeiu.Rotation
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.Postcomposition
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Topology.MetricSpace.BallCutoff
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudoholomorphic discs with a prescribed centre and first jet

Let $`F` be a finite-dimensional complex normed space and $`J` (a map from $`F` to the continuous
real-linear maps from $`F` to $`F`) a field of real endomorphisms with $`J(0)(v) = i v`, such as an
almost complex structure written in coordinates centred at a point where it is standard. This file
solves the nonlinear Cauchy–Riemann equation

$`\partial_s u + J(u) \partial_t u = 0`

for maps $`u` from a disc in $`\mathbb{C} = \{s + i t\}` to $`F`, with $`u(0) = 0` and a prescribed
first jet $`\partial_s u(0) = \xi`, when the derivative of $`J` and its Lipschitz constant are small
on a fixed ball of $`F`. Structures of class $`C^2` are reduced to this case by rescaling in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling`. When every $`J(x)` is an
almost complex structure, $`J(x)^2 = -1`, a solution is $`J`-holomorphic for the standard structure
of $`\mathbb{C}` in the sense of
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Varying")}`TauCeti.IsJHolomorphicAt`
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Varying")}`TauCeti.isJHolomorphicAt_iff_fderiv_one_add_apply_fderiv_I_eq_zero`).

The proof is a contraction for the Cauchy transform
$`T h(w) = \pi^{-1} \int (w - z)^{-1} h(z) \, dz` ({name}`TauCeti.cauchyTransform`), which satisfies
$`\bar\partial T h = h`. The equation is written as $`\bar\partial u = K(u) \ell(Du)` for a
coefficient $`K` (a map from $`F` to the continuous real-linear maps from $`F` to $`F`) with
$`K(0) = 0` and a real-linear $`\mathcal{l}` of norm at most $`1` applied to the derivative $`Du`.
Its solutions with the prescribed centre and first jet are sought as

$`u(w) = w \xi + T h(w) - T h(0) - w \cdot \partial_s(T h)(0)`
({name}`TauCeti.NormalizedDisc.discMap`),

whose centre and first jet do not depend on the source $`h`, because the subtracted terms are
holomorphic; the linear theory of these discs is
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normalized`. The source solves the
fixed-point equation $`h = \chi \cdot K(u) \ell(Du)` with the radial cutoff
$`\chi(z) = \min 1 (\max 0 (2 - 2|z|))`, equal to $`1` on $`|z| \le 1/2` and vanishing off the unit
disc. On the Banach space of $`1/2`-Hölder sources supported in the unit disc the right side is a
contraction with constant $`1/2` on a fixed ball of sources as soon as the first derivative of $`K`
and the Lipschitz constant of that derivative are small on a fixed ball of $`F`: the Cauchy
transform gains a derivative in Hölder norm ({name}`TauCeti.cauchyDerivativeCLM`), so $`Du` is
Hölder, and the Lipschitz bounds on $`K` and its derivative make $`h \mapsto K(u)` Lipschitz in the
Hölder norm. So the source is unique in that ball. On $`|w| < 1/2`, where $`\chi = 1`, the fixed
point solves the equation.

Two forms of the equation are used.

* With $`J(x) = i + K(x)`, the equation $`\partial_s u + J(u) \partial_t u = 0` reads
  $`\bar\partial u = K(u) (-\partial_t u / 2)`
  ({forward}`TauCeti.exists_pos_forall_exists_fderiv_one_add_apply_fderiv_I_eq_zero`).
* The *Beltrami form* $`\bar\partial u = Q(u) \partial u`, with
  $`\partial u = (\partial_s u - i \partial_t u) / 2`
  ({forward}`TauCeti.exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le`).
  For $`J(x)^2 = -1` with $`i + J(x)` invertible it is equivalent to
  $`\partial_s u + J(u) \partial_t u = 0` when $`Q = (J + i)^{-1} (i - J)` is the Beltrami
  coefficient of $`J`, minus its Cayley coordinate
  {name (scope := "TauCeti.Algebra.Ring.CayleyChart")}`TauCeti.cayleyCoord` applied to $`i` and $`J`
  relative to $`i`, which is conjugate linear
  ({name (scope := "TauCeti.Algebra.Ring.CayleyChart")}`TauCeti.cayleyCoord_mul_eq_neg_mul`). Both
  forms have the same solutions, and these are preserved by rotations $`w \mapsto c w` of the domain
  with $`|c| = 1`. What the Beltrami form adds is that, for conjugate-linear $`Q`, its right side
  $`Q(u) \partial u` is compatible with the source rotation $`h \mapsto c^{-1} h(c \cdot)`, unlike
  $`K(u) (-\partial_t u / 2)`, so the fixed-point map commutes with it. The cutoff $`\chi` and the
  Cauchy transform ({name}`TauCeti.cauchyTransform_comp_mul_left`) are rotation invariant too, so
  $`z \mapsto c^{-1} h(c z)` is the source of the disc with first jet $`c \xi`, and by uniqueness of
  the source the discs satisfy $`u_{c \xi}(w) = u_{\xi}(c w)`.

*Dependence on the coefficient and the first jet.* The source of the disc is the unique fixed point
of a contraction with constant $`1/2`, so it depends Lipschitz continuously on the data of the
fixed-point map. If $`Q - Q'` and $`DQ - DQ'` are bounded by $`\varepsilon` on the ball of radius
$`4`, the right sides $`Q(u) \partial u` and $`Q'(u') \partial u'` of a common source with first
jets $`\xi` and $`\xi'` differ by $`O(\|\xi - \xi'\| + \varepsilon)` in Hölder norm, and the fixed
points $`h`, $`h'` satisfy
$`\|h - h'\| \le \|\Phi h - \Phi h'\| + \|\Phi h' - \Phi' h'\| \le \|h - h'\| / 2 + O(\|\xi - \xi'\| + \varepsilon)`.
The Cauchy transform gains a derivative, so on the unit disc the discs $`u_{Q, \xi}` and
$`u_{Q', \xi'}` and their derivatives differ by at most $`C (\|\xi - \xi'\| + \varepsilon)`, with
$`C` depending only on $`F`. In the normal disc families of the large-parameter analysis, $`Q` is
the Beltrami coefficient of the almost complex structure in coordinates centred at a point of the
curve and $`\xi` a unit normal vector there, so this is the estimate behind the Lipschitz dependence
of the family on the base point, which is transferred through the rescaling in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling`.

*Smooth dependence on parameters.* Let the coefficient $`Q(p)` depend on a parameter $`p` in a
finite-dimensional real normed space, jointly of class $`C^{n+2}` in $`(p, x)` for $`\|x\| \le 4`,
with $`n \ge 1`. Multiplying by a cutoff gives a compactly supported coefficient $`G` of class
$`C^{n+2}` that equals $`Q` where the discs take their values, and evaluating $`G` along the disc is
a $`C^n` map of Hölder functions ({name}`TauCeti.HolderSpace.contDiff_compLeft`). Since the disc and
its derivative are continuous linear in the first jet and the source
({name}`TauCeti.NormalizedDisc.discValueL`, {name}`TauCeti.NormalizedDisc.derivOp`), the fixed-point
map is a $`C^n` function of $`(p, \xi, h)`. It contracts in $`h` with constant $`1/2` near the
source, so its partial derivative in $`h` has norm at most $`1/2`, and the implicit function theorem
continues the source to a $`C^n` function of $`(p, \xi)`
({name}`ContDiffAt.exists_contDiffAt_and_eventually_apply_eq_iff_of_norm_lt_one`). By uniqueness of
the source among the small sources the continuation is the source itself. So on the unit disc the
disc $`u_{Q p, \xi}` and its derivative are $`C^n` functions of $`(p, \xi)` in the $`1/2`-Hölder
norms, where $`\|\xi\| < 1`. When $`(p, x) \mapsto Q p x` is itself Lipschitz and $`C^{n+2}` with
bounded derivatives of orders $`2, \ldots, n + 2`, it can serve as $`G`, and the parameter may range
over any Banach space ({module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Smooth`).

The contraction adapts the small-coefficient Beltrami fixed point
{name (scope := "TauCeti.Analysis.Complex.Beltrami.Holder")}`TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv`
({module -checked}`TauCeti.Analysis.Complex.Beltrami.Holder`) to a nonlinear coefficient, and shares
its Cauchy transform regularity lemmas
{name}`TauCeti.contDiff_cauchyTransform_of_mem_supportedHolderSubmodule` and
{name}`TauCeti.conjWirtingerDeriv_cauchyTransform_of_mem_supportedHolderSubmodule`. The Lipschitz
bound for $`h \mapsto K(u)` is the second-difference estimate
{name}`Convex.norm_image_sub_sub_sub_le_of_norm_fderiv_le`.

## Main definitions

* {forward}`TauCeti.beltramiDisc`: the disc $`u_{Q, \xi}` with coefficient $`Q` and first jet
  $`\xi`, built from the fixed source of the contraction.

## Main results

* {forward}`TauCeti.exists_pos_forall_exists_fderiv_one_add_apply_fderiv_I_eq_zero`: for structures
  whose derivative and its Lipschitz constant are small on the ball of radius $`4`, a solution on
  $`|w| < 1/2` with $`u(0) = 0`, $`\partial_s u(0) = \xi` for each $`\|\xi\| \le 1`, which is $`C^1`
  on $`|w| < 2` and has values of norm at most $`2` on the unit disc.
* {forward}`TauCeti.exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le`: the
  same for the Beltrami equation $`\bar\partial u = Q(u) \partial u` when $`Q(0) = 0` and $`DQ` and
  its Lipschitz constant are small on the closed ball of radius $`4`, for the family $`u_{Q, \xi}`,
  that is {forward}`TauCeti.beltramiDisc` applied to $`Q` and $`\xi`; if $`Q` is also
  conjugate-linear on the closed ball of radius $`2`, the family satisfies
  $`u_{Q, c \xi}(w) = u_{Q, \xi}(c w)` for $`|c| = 1`; for $`Q = 0` the discs are the complex lines
  $`w \mapsto w \xi`; on the unit disc $`u_{Q, \xi}` and its derivative depend Lipschitz
  continuously on $`\xi` and on $`Q` in the $`C^1` norm on the ball of radius $`4`, and for a fixed
  $`Q` the derivative of $`u_{Q, \xi} - u_{Q, \xi'}` is within $`\|\xi - \xi'\| / 8` of that of
  $`w \mapsto w (\xi - \xi')`; and for coefficients $`Q(p)` depending $`C^{n+2}` on a parameter
  $`p`, with $`n \ge 1`, the disc and its derivative depend $`C^n` on $`(p, \xi)` at each
  $`(p_0, \xi_0)` with $`\|\xi_0\| < 1`, in the $`1/2`-Hölder norms on the unit disc.

## References

* A. Nijenhuis and W. B. Woolf, *Some integration problems in almost-complex and complex
  manifolds*, Ann. of Math. (2) 77 (1963), 424–489.
* J.-C. Sikorav, _Some properties of holomorphic curves in almost complex manifolds_, in
  _Holomorphic curves in symplectic geometry_, Progr. Math. 117, Birkhäuser, 1994, 165–189.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

universe u

open Complex Metric Set Function
open scoped NNReal BoundedContinuousFunction ContDiff Topology

namespace TauCeti

open NormalizedDisc

/-! ### The radial cutoff and Hölder helpers -/

section Cutoff

/-- The radial cutoff $`z \mapsto \min 1 (\max 0 (2 - 2 \|z\|))`, the cutoff of the closed ball of
radius $`1 / 2`. -/
private def discCutoff (z : ℂ) : ℝ :=
  ballCutoff 0 2⁻¹ z

private theorem discCutoff_eq_one {z : ℂ} (hz : ‖z‖ ≤ 2⁻¹) : discCutoff z = 1 :=
  ballCutoff_eq_one_of_mem_closedBall (by norm_num) (mem_closedBall_zero_iff.2 hz)

private theorem discCutoff_eq_zero {z : ℂ} (hz : 1 ≤ ‖z‖) : discCutoff z = 0 :=
  ballCutoff_eq_zero_of_two_mul_le_dist (by norm_num) (by norm_num [hz])

/-- The cutoff is invariant under rotations $`z \mapsto c z`, $`|c| = 1`. -/
private theorem discCutoff_mul_left {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    discCutoff (c * z) = discCutoff z := by
  simp [discCutoff, ballCutoff_apply, hc]

/-- The radial cutoff as a bounded continuous function. -/
private def cutoffBCF : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup discCutoff
    (lipschitzWith_ballCutoff 0 2⁻¹).continuous 1 (norm_ballCutoff_le 0 2⁻¹)

private theorem coe_cutoffBCF : ⇑cutoffBCF = discCutoff :=
  BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _

/-- The radial cutoff as a $`1/2`-Hölder function supported in the unit disc. -/
private def cutoffHolder : supportedHolderSubmodule (Y := ℝ) (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) :=
  ⟨HolderSpace.ofBoundedContinuousFunction cutoffBCF (by
      rw [coe_cutoffBCF]
      exact ⟨_, holderWith_ballCutoff 0 2⁻¹ two_inv_lt_one.le⟩),
    mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
      simp only [mem_closedBall, dist_zero_right, not_le] at hz
      rw [HolderSpace.ofBoundedContinuousFunction_apply, coe_cutoffBCF]
      exact discCutoff_eq_zero hz.le⟩

private theorem cutoffHolder_apply (z : ℂ) :
    (cutoffHolder : HolderSpace (2⁻¹ : ℝ≥0) ℂ ℝ) z = discCutoff z := by
  rw [cutoffHolder, HolderSpace.ofBoundedContinuousFunction_apply, coe_cutoffBCF]

private theorem mem_closedBall_four {E : Type*} [NormedAddCommGroup E] {x : E} (hx : ‖x‖ ≤ 2) :
    x ∈ closedBall (0 : E) 4 := by
  rw [mem_closedBall, dist_zero_right]
  linarith

private theorem add_mem_closedBall_four {E : Type*} [NormedAddCommGroup E] {x y : E}
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) : x + y ∈ closedBall (0 : E) 4 := by
  rw [mem_closedBall, dist_zero_right]
  linarith [norm_add_le x y]

end Cutoff

/-! ### The normalized disc of a source -/

section DiscMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The coefficient $`z \mapsto K(u(z))` along the disc $`u` of a source, on the unit disc. -/
private def kFun (K : F → F →L[ℝ] F) (ξ : F) (f : Source F) (z : closedBall (0 : ℂ) 1) :
    F →L[ℝ] F :=
  K (discMap ξ ⇑f.val z)

open Classical in
/-- The coefficient {name}`kFun` as a $`1/2`-Hölder field when it is one, and $`0` otherwise. -/
private def kField (K : F → F →L[ℝ] F) (ξ : F) (f : Source F) :
    HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (F →L[ℝ] F) :=
  if h : ∃ p : ℝ≥0 × ℝ, HolderWith p.1 (2⁻¹ : ℝ≥0) (kFun K ξ f) ∧ ∀ z, ‖kFun K ξ f z‖ ≤ p.2 then
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (kFun K ξ f)
        ((Classical.choose_spec h).1.continuous (inv_pos.2 two_pos)) _ (Classical.choose_spec h).2)
      (by
        rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact ⟨_, (Classical.choose_spec h).1⟩)
  else 0

private theorem kField_apply {K : F → F →L[ℝ] F} {ξ : F} {f : Source F} {C : ℝ≥0} {M : ℝ}
    (hH : HolderWith C (2⁻¹ : ℝ≥0) (kFun K ξ f)) (hM : ∀ z, ‖kFun K ξ f z‖ ≤ M)
    (z : closedBall (0 : ℂ) 1) : kField K ξ f z = kFun K ξ f z := by
  rw [kField, dite_eq_left_of_eq_true (eq_true ⟨(C, M), hH, hM⟩),
    HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

variable (F) in
/-- The bilinear map $`(v, t) \mapsto t v`. -/
private def smulPair : F →L[ℝ] ℝ →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

private theorem norm_smulPair_le : ‖smulPair F‖ ≤ 1 := by
  rw [smulPair, ContinuousLinearMap.opNorm_flip]
  exact ContinuousLinearMap.opNorm_lsmul_le

/-- Multiplication by the cutoff, as an operator from fields on the unit disc to sources, has norm
at most $`\|\chi\|`. -/
private theorem norm_cutoffMul_le :
    ‖(smulPair F).compHolder₂ExtendByZero cutoffHolder‖ ≤ ‖cutoffHolder‖ :=
  (ContinuousLinearMap.norm_compHolder₂ExtendByZero_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) norm_smulPair_le)

private theorem nonneg_of_norm_fderiv_le {K : F → F →L[ℝ] F} {η : ℝ}
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η) : 0 ≤ η :=
  (norm_nonneg (fderiv ℝ K 0)).trans (h1 0 (mem_closedBall_self (by norm_num)))

/-- A structure whose derivative is bounded by {lean}`η` on the ball of radius $`4` is
{lean}`η`-Lipschitz there. -/
private theorem norm_sub_le_of_norm_fderiv_le {K : F → F →L[ℝ] F} {η : ℝ}
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η) {x y : F}
    (hx : x ∈ closedBall (0 : F) 4) (hy : y ∈ closedBall (0 : F) 4) :
    ‖K x - K y‖ ≤ η * ‖x - y‖ :=
  (convex_closedBall 0 4).norm_image_sub_le_of_norm_fderiv_le hd h1 hy hx

end DiscMap

/-! ### The fixed-point map and estimates on the ball of small sources -/

section FixedPoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The field $`z \mapsto \ell(Du(z))` of the disc $`u` of a source, on the unit disc. -/
private def wField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : (ℂ →L[ℝ] F) →L[ℝ] E) (ξ : F) (f : Source F) :
    HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) E :=
  HolderSpace.const (ℓ ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ)) +
    HolderSpace.compLeftL ℓ (derivOp F f) -
    HolderSpace.const (ℓ ((ContinuousLinearMap.id ℝ ℂ).smulRight (derivOp F f center 1)))

private theorem wField_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : (ℂ →L[ℝ] F) →L[ℝ] E) (ξ : F) (f : Source F) (z : closedBall (0 : ℂ) 1) :
    wField ℓ ξ f z = ℓ (fderiv ℝ (discMap ξ ⇑f.val) z) := by
  rw [fderiv_discMap ξ f z.property]
  simp [wField, HolderSpace.compLeftL_apply, HolderSpace.const_apply]

/-- The part $`z \mapsto \ell(D(T f)(z)) - \ell(\partial_s(T f)(0))` of $`\ell(Du)` that depends on
the source is bounded by $`2 \|D\| \|f\|` when $`\|\mathcal{l}\| \le 1`. -/
private theorem norm_compLeftL_sub_const_le {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} (hℓ : ‖ℓ‖ ≤ 1)
    (f : Source F) :
    ‖HolderSpace.compLeftL ℓ (derivOp F f) -
      HolderSpace.const (ℓ ((ContinuousLinearMap.id ℝ ℂ).smulRight (derivOp F f center 1)))‖ ≤
        2 * ‖derivOp F‖ * ‖f‖ := by
  have h1 : ‖HolderSpace.compLeftL ℓ (derivOp F f)‖ ≤ ‖derivOp F‖ * ‖f‖ :=
    ((HolderSpace.compLeftL ℓ).le_opNorm _).trans <| by
      calc _ ≤ 1 * (‖derivOp F‖ * ‖f‖) :=
            mul_le_mul ((HolderSpace.norm_compLeftL_le ℓ).trans hℓ)
              ((derivOp F).le_opNorm f) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have h2 : ‖(HolderSpace.const (ℓ ((ContinuousLinearMap.id ℝ ℂ).smulRight
      (derivOp F f center 1))) : HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F)‖ ≤
        ‖derivOp F‖ * ‖f‖ :=
    (HolderSpace.norm_const_le _).trans <| (ℓ.le_opNorm _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hℓ).trans <|
        (ContinuousLinearMap.norm_id_smulRight_le _).trans (norm_derivOp_apply_one_le f center)
  exact (norm_sub_le _ _).trans (by linarith)

private theorem norm_wField_le {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {ξ : F} (hℓ : ‖ℓ‖ ≤ 1) (f : Source F) :
    ‖wField ℓ ξ f‖ ≤ ‖ξ‖ + 2 * ‖derivOp F‖ * ‖f‖ := by
  have h1 : ‖(HolderSpace.const (ℓ ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ)) :
      HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F)‖ ≤ ‖ξ‖ :=
    (HolderSpace.norm_const_le _).trans <| (ℓ.le_opNorm _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hℓ).trans (ContinuousLinearMap.norm_id_smulRight_le ξ)
  rw [wField, add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_compLeftL_sub_const_le hℓ f))

private theorem norm_wField_sub_le {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} (ξ : F) (hℓ : ‖ℓ‖ ≤ 1)
    (f g : Source F) :
    ‖wField ℓ ξ f - wField ℓ ξ g‖ ≤ 2 * ‖derivOp F‖ * ‖f - g‖ := by
  have heq : wField ℓ ξ f - wField ℓ ξ g =
      HolderSpace.compLeftL ℓ (derivOp F (f - g)) -
        HolderSpace.const (ℓ ((ContinuousLinearMap.id ℝ ℂ).smulRight
          (derivOp F (f - g) center 1))) :=
    HolderSpace.ext fun z ↦ by
      simp only [wField, map_sub, HolderSpace.sub_apply, HolderSpace.add_apply,
        HolderSpace.compLeftL_apply, HolderSpace.const_apply, sub_apply,
        ← ContinuousLinearMap.coe_smulRightₗ (T := ℝ)]
      abel
  rw [heq]
  exact norm_compLeftL_sub_const_le hℓ (f - g)

/-- The right side $`z \mapsto K(u(z)) \ell(Du(z))` of the equation
$`\bar\partial u = K(u) \ell(Du)`. -/
private def gField (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) (K : F → F →L[ℝ] F) (ξ : F) (f : Source F) :
    HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂ (kField K ξ f) (wField ℓ ξ f)

/-- The fixed-point map $`f \mapsto \chi \cdot K(u) \ell(Du)` on sources, with the radial cutoff
$`\chi`. -/
private def fixedPointMap (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) (K : F → F →L[ℝ] F) (ξ : F) (f : Source F) :
    Source F :=
  (smulPair F).compHolder₂ExtendByZero cutoffHolder (gField ℓ K ξ f)

private theorem fixedPointMap_apply {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {K : F → F →L[ℝ] F} {ξ : F}
    (f : Source F) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (fixedPointMap ℓ K ξ f).val z = discCutoff z • gField ℓ K ξ f ⟨z, hz⟩ := by
  rw [fixedPointMap, ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_mem _ _ _ hz,
    cutoffHolder_apply, smulPair, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply]

private theorem norm_fixedPointMap_sub_le {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {K : F → F →L[ℝ] F} {ξ : F}
    (f g : Source F) :
    ‖fixedPointMap ℓ K ξ f - fixedPointMap ℓ K ξ g‖ ≤
      ‖cutoffHolder‖ * ‖gField ℓ K ξ f - gField ℓ K ξ g‖ := by
  rw [fixedPointMap, fixedPointMap, ← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_cutoffMul_le)

private theorem norm_fixedPointMap_le {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {K : F → F →L[ℝ] F} {ξ : F}
    (f : Source F) :
    ‖fixedPointMap ℓ K ξ f‖ ≤ ‖cutoffHolder‖ * ‖gField ℓ K ξ f‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_cutoffMul_le)

section Estimates

variable {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {K : F → F →L[ℝ] F} {ξ : F} {η : ℝ}

/-- For a small source the coefficient $`K(u)` is bounded by $`2 \eta` and $`2 \eta`-Lipschitz on
the unit disc. -/
private theorem kFun_bounds (hξ : ‖ξ‖ ≤ 1) (hK0 : K 0 = 0)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η) {f : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) :
    (∀ z, ‖kFun K ξ f z‖ ≤ 2 * η) ∧
      ∀ z w, ‖kFun K ξ f z - kFun K ξ f w‖ ≤ 2 * η * ‖(z : ℂ) - w‖ := by
  have hη : 0 ≤ η := nonneg_of_norm_fderiv_le h1
  have hu : ∀ z : closedBall (0 : ℂ) 1, discMap ξ ⇑f.val z ∈ closedBall (0 : F) 4 := fun z ↦
    mem_closedBall_four (norm_discMap_le hξ hf z.property)
  refine ⟨fun z ↦ ?_, fun z w ↦ ?_⟩
  · have h := norm_sub_le_of_norm_fderiv_le hd h1 (hu z) (mem_closedBall_self (by norm_num))
    rw [sub_zero, hK0, sub_zero] at h
    exact h.trans (by nlinarith [norm_discMap_le hξ hf z.property])
  · refine (norm_sub_le_of_norm_fderiv_le hd h1 (hu z) (hu w)).trans ?_
    have h := norm_discMap_sub_le ξ f z.property w.property
    have hL : ‖ξ‖ + 2 * ‖derivOp F‖ * ‖f‖ ≤ 2 := by linarith
    calc _ ≤ η * ((‖ξ‖ + 2 * ‖derivOp F‖ * ‖f‖) * ‖(z : ℂ) - w‖) := by gcongr
      _ ≤ η * (2 * ‖(z : ℂ) - w‖) := by gcongr
      _ = _ := by ring

private theorem kField_eq (hξ : ‖ξ‖ ≤ 1) (hK0 : K 0 = 0)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η) {f : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) (z : closedBall (0 : ℂ) 1) :
    kField K ξ f z = kFun K ξ f z := by
  obtain ⟨hM, hL⟩ := kFun_bounds hξ hK0 hd h1 hf
  exact kField_apply (holderWith_of_norm_le_of_norm_sub_le two_inv_lt_one.le hM hL) hM z

private theorem norm_kField_le (hξ : ‖ξ‖ ≤ 1) (hK0 : K 0 = 0)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η) {f : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) : ‖kField K ξ f‖ ≤ 8 * η := by
  have hη : 0 ≤ η := nonneg_of_norm_fderiv_le h1
  obtain ⟨hM, hL⟩ := kFun_bounds hξ hK0 hd h1 hf
  have hval := kField_eq hξ hK0 hd h1 hf
  refine (HolderSpace.norm_le_of_norm_le_of_lipschitz _ two_inv_lt_one.le
    (L := 2 * η) (M := 2 * η) (by positivity) (by positivity)
    (fun z ↦ by simpa [hval] using hM z)
    (fun z w ↦ by simpa [hval] using hL z w)).trans (le_of_eq (by ring))

/-- *Comparison of two coefficient fields.* Let $`u = u_{\xi, f}` and $`u' = u_{\xi', g}` be the
discs of two small sources, whose difference is bounded by $`\delta \le 2` and {lean}`δ`-Lipschitz
on the unit disc, and let {lean}`K'` be a second coefficient such that $`K - K'` and its derivative
are bounded by {lean}`ε` on the ball of radius $`4`. Then the fields $`K(u)` and $`K'(u')` differ by
at most $`6 \eta \delta + 5 \varepsilon` in Hölder norm. -/
private theorem norm_kField_sub_kField_le {K' : F → F →L[ℝ] F} {ξ' : F} {δ ε : ℝ}
    (hξ : ‖ξ‖ ≤ 1) (hξ' : ‖ξ'‖ ≤ 1) (hK0 : K 0 = 0) (hK0' : K' 0 = 0)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (hd' : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K' x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η)
    (h1' : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K' x‖ ≤ η)
    (h2 : ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
      ‖fderiv ℝ K x - fderiv ℝ K y‖ ≤ η * ‖x - y‖)
    (hε0 : ∀ x ∈ closedBall (0 : F) 4, ‖K x - K' x‖ ≤ ε)
    (hε1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x - fderiv ℝ K' x‖ ≤ ε) {f g : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) (hg : 2 * ‖derivOp F‖ * ‖g‖ ≤ 1) (hδ2 : δ ≤ 2)
    (hdiff : ∀ z : closedBall (0 : ℂ) 1, ‖discMap ξ ⇑f.val z - discMap ξ' ⇑g.val z‖ ≤ δ)
    (hdiffL : ∀ z w : closedBall (0 : ℂ) 1,
      ‖(discMap ξ ⇑f.val z - discMap ξ' ⇑g.val z) - (discMap ξ ⇑f.val w - discMap ξ' ⇑g.val w)‖ ≤
        δ * ‖(z : ℂ) - w‖) :
    ‖kField K ξ f - kField K' ξ' g‖ ≤ 6 * η * δ + 5 * ε := by
  have hη : 0 ≤ η := nonneg_of_norm_fderiv_le h1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hdiff center)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hε0 0 (mem_closedBall_self (by norm_num)))
  -- `K - K'` is `ε`-Lipschitz on the ball of radius `4`.
  have hE : ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
      ‖(K x - K' x) - (K y - K' y)‖ ≤ ε * ‖x - y‖ := fun x hx y hy ↦
    norm_sub_le_of_norm_fderiv_le (K := fun x ↦ K x - K' x)
      (fun x hx ↦ (hd x hx).sub (hd' x hx))
      (fun x hx ↦ by rw [fderiv_fun_sub (hd x hx) (hd' x hx)]; exact hε1 x hx) hx hy
  have hval : ∀ z, (kField K ξ f - kField K' ξ' g) z =
      (K (discMap ξ ⇑f.val z) - K (discMap ξ' ⇑g.val z)) +
        (K (discMap ξ' ⇑g.val z) - K' (discMap ξ' ⇑g.val z)) := fun z ↦ by
    rw [HolderSpace.sub_apply, kField_eq hξ hK0 hd h1 hf, kField_eq hξ' hK0' hd' h1' hg, kFun,
      kFun, sub_add_sub_cancel]
  refine (HolderSpace.norm_le_of_norm_le_of_lipschitz _ two_inv_lt_one.le
    (L := 3 * η * δ + 2 * ε) (M := η * δ + ε) (by positivity)
    (by positivity) (fun z ↦ ?_) (fun z w ↦ ?_)).trans (le_of_eq (by ring))
  · rw [hval]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (hε0 _ (mem_closedBall_four (norm_discMap_le hξ' hg z.property))))
    refine (norm_sub_le_of_norm_fderiv_le hd h1
      (mem_closedBall_four (norm_discMap_le hξ hf z.property))
      (mem_closedBall_four (norm_discMap_le hξ' hg z.property))).trans ?_
    exact mul_le_mul_of_nonneg_left (hdiff z) hη
  · rw [hval, hval, add_sub_add_comm]
    have hgz := norm_discMap_le hξ' hg z.property
    have hgw := norm_discMap_le hξ' hg w.property
    have ha := norm_discMap_sub_le ξ' g z.property w.property
    have hLg : ‖ξ'‖ + 2 * ‖derivOp F‖ * ‖g‖ ≤ 2 := by linarith
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (le_of_eq (add_mul _ _ _).symm))
    · -- The second difference of `K` at `a = u'`, `b = u - u'`.
      have h := (convex_closedBall (0 : F) 4).norm_image_sub_sub_sub_le_of_norm_fderiv_le hd h1 h2
        (mem_closedBall_four hgz) (mem_closedBall_four hgw)
        (add_mem_closedBall_four hgz ((hdiff z).trans hδ2))
        (add_mem_closedBall_four hgz ((hdiff w).trans hδ2))
        (add_mem_closedBall_four hgw ((hdiff w).trans hδ2))
      rw [add_sub_cancel, add_sub_cancel] at h
      refine h.trans ?_
      calc η * ‖_‖ + η * ‖_‖ * ‖_‖
          ≤ η * (δ * ‖(z : ℂ) - w‖) +
            η * δ * ((‖ξ'‖ + 2 * ‖derivOp F‖ * ‖g‖) * ‖(z : ℂ) - w‖) := by
            gcongr
            · exact hdiffL z w
            · exact hdiff w
        _ ≤ η * (δ * ‖(z : ℂ) - w‖) + η * δ * (2 * ‖(z : ℂ) - w‖) := by gcongr
        _ = 3 * η * δ * ‖(z : ℂ) - w‖ := by ring
    · refine (hE _ (mem_closedBall_four hgz) _ (mem_closedBall_four hgw)).trans ?_
      calc ε * ‖_‖ ≤ ε * ((‖ξ'‖ + 2 * ‖derivOp F‖ * ‖g‖) * ‖(z : ℂ) - w‖) := by gcongr
        _ ≤ ε * (2 * ‖(z : ℂ) - w‖) := by gcongr
        _ = 2 * ε * ‖(z : ℂ) - w‖ := by ring

/-- For two small sources the coefficients differ by at most $`12 \eta \|D\| \|f - g\|` in Hölder
norm. -/
private theorem norm_kField_sub_le (hξ : ‖ξ‖ ≤ 1) (hK0 : K 0 = 0)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η)
    (h2 : ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
      ‖fderiv ℝ K x - fderiv ℝ K y‖ ≤ η * ‖x - y‖) {f g : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) (hg : 2 * ‖derivOp F‖ * ‖g‖ ≤ 1) :
    ‖kField K ξ f - kField K ξ g‖ ≤ 12 * η * ‖derivOp F‖ * ‖f - g‖ := by
  have hDd : 2 * ‖derivOp F‖ * ‖f - g‖ ≤ 2 := by
    have := mul_le_mul_of_nonneg_left (norm_sub_le f g) (norm_nonneg (derivOp F))
    nlinarith
  have hε : ∀ x ∈ closedBall (0 : F) 4, ‖K x - K x‖ ≤ 0 := fun x _ ↦ by
    rw [sub_self, norm_zero]
  have hε' : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x - fderiv ℝ K x‖ ≤ 0 := fun x _ ↦ by
    rw [sub_self]
    exact (norm_zero (E := F →L[ℝ] F →L[ℝ] F)).le
  refine (norm_kField_sub_kField_le hξ hξ hK0 hK0 hd hd h1 h1 h2 hε hε' hf hg hDd
    (fun z ↦ norm_discMap_sub_discMap_le ξ f g z.property)
    (fun z w ↦ norm_discMap_sub_discMap_sub_le ξ f g z.property w.property)).trans
    (le_of_eq (by ring))

private theorem norm_gField_le (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK0 : K 0 = 0)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η) {f : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) : ‖gField ℓ K ξ f‖ ≤ 16 * η := by
  have hη : 0 ≤ η := nonneg_of_norm_fderiv_le h1
  have hk := norm_kField_le hξ hK0 hd h1 hf
  have hw : ‖wField ℓ ξ f‖ ≤ 2 := (norm_wField_le hℓ f).trans (by linarith)
  calc ‖gField ℓ K ξ f‖ ≤ ‖kField K ξ f‖ * ‖wField ℓ ξ f‖ :=
        ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _
    _ ≤ 8 * η * 2 := by gcongr
    _ = 16 * η := by ring

private theorem norm_gField_sub_le (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK0 : K 0 = 0)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ η)
    (h2 : ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
      ‖fderiv ℝ K x - fderiv ℝ K y‖ ≤ η * ‖x - y‖) {f g : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) (hg : 2 * ‖derivOp F‖ * ‖g‖ ≤ 1) :
    ‖gField ℓ K ξ f - gField ℓ K ξ g‖ ≤ 40 * η * ‖derivOp F‖ * ‖f - g‖ := by
  have hη : 0 ≤ η := nonneg_of_norm_fderiv_le h1
  set C := (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂
    (X := closedBall (0 : ℂ) 1) (α := 2⁻¹) (F := F)
  have heq : gField ℓ K ξ f - gField ℓ K ξ g =
      C (kField K ξ f) (wField ℓ ξ f - wField ℓ ξ g) +
        C (kField K ξ f - kField K ξ g) (wField ℓ ξ g) := by
    rw [gField, gField, map_sub, map_sub, sub_apply]
    abel
  have hk := norm_kField_le hξ hK0 hd h1 hf
  have hkd := norm_kField_sub_le hξ hK0 hd h1 h2 hf hg
  have hwd := norm_wField_sub_le ξ hℓ f g
  have hw : ‖wField ℓ ξ g‖ ≤ 2 := (norm_wField_le hℓ g).trans (by linarith)
  rw [heq]
  calc ‖_‖ ≤ ‖kField K ξ f‖ * ‖wField ℓ ξ f - wField ℓ ξ g‖ +
        ‖kField K ξ f - kField K ξ g‖ * ‖wField ℓ ξ g‖ :=
        (norm_add_le _ _).trans (add_le_add
          (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _)
          (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _))
    _ ≤ 8 * η * (2 * ‖derivOp F‖ * ‖f - g‖) +
        12 * η * ‖derivOp F‖ * ‖f - g‖ * 2 := by gcongr
    _ = 40 * η * ‖derivOp F‖ * ‖f - g‖ := by ring

end Estimates

end FixedPoint

/-! ### The contraction and its unique fixed point -/

section Contraction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (F) in
/-- The smallness of the coefficient under which the fixed-point map contracts. -/
private def smallness : ℝ :=
  (640 * (‖cutoffHolder‖ + 1) * (‖derivOp F‖ + 1))⁻¹

variable (F) in
/-- The radius of the ball of sources on which the fixed-point map contracts. -/
private def radius : ℝ := (4 * (‖derivOp F‖ + 1))⁻¹

private theorem smallness_pos : 0 < smallness F := by
  unfold smallness
  positivity

private theorem radius_pos : 0 < radius F := by
  unfold radius
  positivity

variable (F) in
/-- A coefficient {lean}`K` vanishing at $`0` whose derivative is bounded by {lean}`smallness F` and
is {lean}`smallness F`-Lipschitz on the ball of radius $`4`. -/
private structure SmallCoeff (K : F → F →L[ℝ] F) : Prop where
  map_zero : K 0 = 0
  differentiableAt : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ K x
  norm_fderiv_le : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x‖ ≤ smallness F
  lipschitz_fderiv : ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
    ‖fderiv ℝ K x - fderiv ℝ K y‖ ≤ smallness F * ‖x - y‖

private theorem small_of_mem_closedBall {f : Source F}
    (hf : f ∈ closedBall (0 : Source F) (radius F)) : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1 := by
  have hD : 0 ≤ ‖derivOp F‖ := (derivOp F).opNorm_nonneg
  rw [mem_closedBall, dist_zero_right] at hf
  calc 2 * ‖derivOp F‖ * ‖f‖ ≤ 2 * ‖derivOp F‖ * radius F := by gcongr
    _ ≤ 1 := by
      rw [show 2 * ‖derivOp F‖ * radius F = ‖derivOp F‖ / (2 * (‖derivOp F‖ + 1)) by
          rw [radius]; field_simp; ring,
        div_le_one (by positivity)]
      linarith

variable {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {K : F → F →L[ℝ] F} {ξ : F}

/-- On the unit disc, the fixed-point map of a small source is $`\chi \cdot K(u) \ell(Du)`. -/
private theorem fixedPointMap_apply_of_small (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K) {f : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (fixedPointMap ℓ K ξ f).val z =
      discCutoff z • K (discMap ξ ⇑f.val z) (ℓ (fderiv ℝ (discMap ξ ⇑f.val) z)) := by
  rw [fixedPointMap_apply f hz, gField, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.id_apply,
    kField_eq hξ hK.map_zero hK.differentiableAt hK.norm_fderiv_le hf, wField_apply, kFun]

/-- The fixed-point map sends the ball of radius {lean}`radius F` into itself, since
$`\|\chi\| \cdot 16 \eta \le` {lean}`radius F`. -/
private theorem mapsTo_fixedPointMap (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K) :
    MapsTo (fixedPointMap ℓ K ξ) (closedBall 0 (radius F)) (closedBall 0 (radius F)) := by
  set X := ‖cutoffHolder‖
  set D := ‖derivOp F‖
  have hX : 0 ≤ X := norm_nonneg _
  have hD : 0 ≤ D := (derivOp F).opNorm_nonneg
  intro f hf
  rw [mem_closedBall, dist_zero_right]
  calc ‖fixedPointMap ℓ K ξ f‖ ≤ X * ‖gField ℓ K ξ f‖ := norm_fixedPointMap_le f
    _ ≤ X * (16 * smallness F) := by
      gcongr
      exact norm_gField_le hℓ hξ hK.map_zero hK.differentiableAt hK.norm_fderiv_le
        (small_of_mem_closedBall hf)
    _ ≤ radius F := by
      rw [show X * (16 * smallness F) = X / (40 * (X + 1) * (D + 1)) by
          rw [smallness]; field_simp; ring,
        div_le_iff₀ (by positivity),
        show radius F * (40 * (X + 1) * (D + 1)) = 10 * (X + 1) by rw [radius]; field_simp; ring]
      linarith

/-- On the small sources, with $`2 \|D\| \|f\| \le 1`, among them the ball of radius
{lean}`radius F`, the fixed-point map is a contraction with constant $`1 / 2`, since
$`\|\chi\| \cdot 40 \eta \|D\| \le 1 / 2`. -/
private theorem norm_fixedPointMap_sub_le_half (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hK : SmallCoeff F K) {f g : Source F} (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1)
    (hg : 2 * ‖derivOp F‖ * ‖g‖ ≤ 1) :
    ‖fixedPointMap ℓ K ξ f - fixedPointMap ℓ K ξ g‖ ≤ 2⁻¹ * ‖f - g‖ := by
  set X := ‖cutoffHolder‖
  set D := ‖derivOp F‖
  have hX : 0 ≤ X := norm_nonneg _
  have hD : 0 ≤ D := (derivOp F).opNorm_nonneg
  calc ‖fixedPointMap ℓ K ξ f - fixedPointMap ℓ K ξ g‖
      ≤ X * ‖gField ℓ K ξ f - gField ℓ K ξ g‖ := norm_fixedPointMap_sub_le f g
    _ ≤ X * (40 * smallness F * D * ‖f - g‖) := by
      gcongr
      exact norm_gField_sub_le hℓ hξ hK.map_zero hK.differentiableAt hK.norm_fderiv_le
        hK.lipschitz_fderiv hf hg
    _ ≤ 2⁻¹ * ‖f - g‖ := by
      rw [show X * (40 * smallness F * D * ‖f - g‖) =
        (X * D / (16 * (X + 1) * (D + 1))) * ‖f - g‖ by rw [smallness]; field_simp; ring]
      gcongr
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hX hD]

/-- The fixed-point map, restricted to the ball of radius {lean}`radius F`, is a contraction with
constant $`1 / 2`. -/
private theorem contractingWith_restrict_fixedPointMap (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hK : SmallCoeff F K) :
    ContractingWith 2⁻¹ ((mapsTo_fixedPointMap hℓ hξ hK).restrict _ _ _) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  rw [Subtype.dist_eq (MapsTo.restrict _ _ _ _ f) (MapsTo.restrict _ _ _ _ g), Subtype.dist_eq f g,
    MapsTo.val_restrict_apply, MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
  simpa using norm_fixedPointMap_sub_le_half hℓ hξ hK (small_of_mem_closedBall f.property)
    (small_of_mem_closedBall g.property)

/-- The fixed-point map has a fixed point in the ball of radius {lean}`radius F`. -/
private theorem exists_fixedPointMap_eq (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K) :
    ∃ f ∈ closedBall (0 : Source F) (radius F), fixedPointMap ℓ K ξ f = f := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨f, hf, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    (mapsTo_fixedPointMap hℓ hξ hK) (contractingWith_restrict_fixedPointMap hℓ hξ hK)
    (mem_closedBall_self radius_pos.le) (edist_ne_top _ _)
  exact ⟨f, hf, hfix⟩

/-- *Uniqueness of the source.* The fixed-point map has at most one fixed point among the small
sources, with $`2 \|D\| \|f\| \le 1`, in particular in the ball of radius {lean}`radius F`. -/
private theorem eq_of_fixedPointMap_eq (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K)
    {f g : Source F} (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) (hg : 2 * ‖derivOp F‖ * ‖g‖ ≤ 1)
    (hff : fixedPointMap ℓ K ξ f = f) (hgg : fixedPointMap ℓ K ξ g = g) : f = g := by
  have h := norm_fixedPointMap_sub_le_half hℓ hξ hK hf hg
  rw [hff, hgg] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (f - g)]))

open Classical in
/-- The source of the disc: the fixed point of {name}`fixedPointMap` in the ball of radius
{lean}`radius F`, unique when the coefficient is small, and $`0` if there is none. -/
private def discSource (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) (K : F → F →L[ℝ] F) (ξ : F) : Source F :=
  if h : ∃ f ∈ closedBall (0 : Source F) (radius F), fixedPointMap ℓ K ξ f = f then h.choose
  else 0

private theorem discSource_spec (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K) :
    discSource ℓ K ξ ∈ closedBall (0 : Source F) (radius F) ∧
      fixedPointMap ℓ K ξ (discSource ℓ K ξ) = discSource ℓ K ξ := by
  unfold discSource
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (exists_fixedPointMap_eq hℓ hξ hK) h

private theorem discSource_eq (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K)
    {f : Source F} (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) (hff : fixedPointMap ℓ K ξ f = f) :
    discSource ℓ K ξ = f :=
  eq_of_fixedPointMap_eq hℓ hξ hK (small_of_mem_closedBall (discSource_spec hℓ hξ hK).1) hf
    (discSource_spec hℓ hξ hK).2 hff

/-- The disc of the fixed source: it is $`C^1` on the disc of radius $`2`, has centre $`0`, first
jet {lean}`ξ` and values of norm at most $`2` on the unit disc, and on the disc of radius $`1/2` it
solves $`\bar\partial u = K(u) \ell(Du)`, where $`\bar\partial u = \bar\partial (T f)` because the
other terms of $`u` are holomorphic. -/
private theorem discSource_props (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K) :
    ContDiffOn ℝ 1 (discMap ξ ⇑(discSource ℓ K ξ).val) (ball 0 2) ∧
      discMap ξ ⇑(discSource ℓ K ξ).val 0 = 0 ∧
      fderiv ℝ (discMap ξ ⇑(discSource ℓ K ξ).val) 0 1 = ξ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖discMap ξ ⇑(discSource ℓ K ξ).val z‖ ≤ 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2⁻¹, conjWirtingerDeriv (cauchyTransform ⇑(discSource ℓ K ξ).val) z 1 =
        K (discMap ξ ⇑(discSource ℓ K ξ).val z)
          (ℓ (fderiv ℝ (discMap ξ ⇑(discSource ℓ K ξ).val) z)) := by
  obtain ⟨hmem, hfix⟩ := discSource_spec hℓ hξ hK
  set f := discSource ℓ K ξ
  have hf := small_of_mem_closedBall hmem
  refine ⟨(contDiff_discMap ξ f).contDiffOn, discMap_zero ξ _, ?_,
    fun z hz ↦ norm_discMap_le hξ hf hz, fun z hz ↦ ?_⟩
  · rw [← coe_center, fderiv_discMap ξ f center.property, Subtype.coe_eta]
    simp
  · have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (by norm_num)
      (ball_subset_closedBall hz)
    have hzn : ‖z‖ ≤ 2⁻¹ := by
      rw [mem_ball, dist_zero_right] at hz
      exact hz.le
    -- At the fixed point, `\bar∂ T f = f = χ · K(u) ℓ(Du)`, and `χ(z) = 1`.
    rw [conjWirtingerDeriv_cauchyTransform_of_mem_supportedHolderSubmodule (inv_pos.2 two_pos)
        two_inv_lt_one zero_le_one f.property]
    conv_lhs => rw [← hfix]
    rw [fixedPointMap_apply_of_small hξ hK hf hz1, discCutoff_eq_one hzn, one_smul]

/-- The fixed source vanishes at the centre, since $`K(u(0)) = K(0) = 0`. -/
private theorem discSource_apply_zero (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hK : SmallCoeff F K) :
    (discSource ℓ K ξ).val 0 = 0 := by
  obtain ⟨hmem, hfix⟩ := discSource_spec hℓ hξ hK
  rw [← hfix, fixedPointMap_apply_of_small hξ hK (small_of_mem_closedBall hmem)
    (mem_closedBall_self zero_le_one)]
  simp [hK.map_zero]

/-- For the zero coefficient the fixed source is $`0`, so the disc is the complex line
$`w \mapsto w \xi`. -/
private theorem discMap_discSource_zero (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (w : ℂ) :
    discMap ξ ⇑(discSource ℓ (0 : F → F →L[ℝ] F) ξ).val w = w • ξ := by
  have hs := (smallness_pos (F := F)).le
  have hK : SmallCoeff F (0 : F → F →L[ℝ] F) :=
    ⟨rfl, fun _ _ ↦ differentiableAt_const _,
      fun _ _ ↦ by simpa [ContinuousLinearMap.opNorm_zero] using hs,
      fun _ _ _ _ ↦ by simpa [ContinuousLinearMap.opNorm_zero] using mul_nonneg hs (norm_nonneg _)⟩
  have h0 : discSource ℓ (0 : F → F →L[ℝ] F) ξ = 0 := by
    refine discSource_eq hℓ hξ hK (by simp)
      (Subtype.ext (HolderSpace.ext fun z ↦ ?_))
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · rw [fixedPointMap_apply_of_small hξ hK (by simp) hz]
      simp
    · rw [mem_supportedHolderSubmodule_iff.mp (fixedPointMap _ _ _ _).property z hz]
      simp
  have hc : ⇑(discSource ℓ (0 : F → F →L[ℝ] F) ξ).val = (0 : ℂ → F) :=
    funext fun z ↦ by simp [h0]
  simp [hc, discMap_apply, cauchyTransform_zero]

end Contraction

/-! ### Dependence on the first jet and the coefficient -/

section Dependence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {K K' : F → F →L[ℝ] F} {ξ ξ' : F} {ε : ℝ}

/-- Changing the first jet adds the constant $`\mathcal{l}(w \mapsto w (\xi - \xi'))` to the field
$`\ell(Du)`. -/
private theorem norm_wField_sub_wField_le (hℓ : ‖ℓ‖ ≤ 1) (ξ ξ' : F) (f : Source F) :
    ‖wField ℓ ξ f - wField ℓ ξ' f‖ ≤ ‖ξ - ξ'‖ := by
  have heq : wField ℓ ξ f - wField ℓ ξ' f =
      HolderSpace.const (ℓ ((ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ'))) :=
    HolderSpace.ext fun z ↦ by
      simp only [wField, map_sub, HolderSpace.sub_apply, HolderSpace.add_apply,
        HolderSpace.compLeftL_apply, HolderSpace.const_apply,
        ← ContinuousLinearMap.coe_smulRightₗ (T := ℝ)]
      abel
  rw [heq]
  exact (HolderSpace.norm_const_le _).trans <| (ℓ.le_opNorm _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) hℓ).trans (ContinuousLinearMap.norm_id_smulRight_le _)

/-- At a common small source, the right sides $`K(u) \ell(Du)` for two small coefficients {lean}`K`,
{lean}`K'` and two first jets {lean}`ξ`, {lean}`ξ'` differ by at most
$`20 \eta \|\xi - \xi'\| + 10 \varepsilon` in Hölder norm, where $`K - K'` and its derivative are
bounded by {lean}`ε` on the ball of radius $`4`. -/
private theorem norm_gField_sub_gField_le (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hξ' : ‖ξ'‖ ≤ 1)
    (hK : SmallCoeff F K) (hK' : SmallCoeff F K')
    (hε0 : ∀ x ∈ closedBall (0 : F) 4, ‖K x - K' x‖ ≤ ε)
    (hε1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x - fderiv ℝ K' x‖ ≤ ε) {f : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) :
    ‖gField ℓ K ξ f - gField ℓ K' ξ' f‖ ≤ 20 * smallness F * ‖ξ - ξ'‖ + 10 * ε := by
  set C := (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂
    (X := closedBall (0 : ℂ) 1) (α := 2⁻¹) (F := F)
  have heq : gField ℓ K ξ f - gField ℓ K' ξ' f =
      C (kField K ξ f) (wField ℓ ξ f - wField ℓ ξ' f) +
        C (kField K ξ f - kField K' ξ' f) (wField ℓ ξ' f) := by
    rw [gField, gField, map_sub, map_sub, sub_apply]
    abel
  have hξξ : ‖ξ - ξ'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hk := norm_kField_le hξ hK.map_zero hK.differentiableAt hK.norm_fderiv_le hf
  -- The two discs differ by `z (ξ - ξ')`.
  have hkd := norm_kField_sub_kField_le hξ hξ' hK.map_zero hK'.map_zero hK.differentiableAt
    hK'.differentiableAt hK.norm_fderiv_le hK'.norm_fderiv_le hK.lipschitz_fderiv hε0 hε1 hf hf
    hξξ (fun z ↦ by
      rw [discMap_sub_discMap, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 z.property))
    (fun z w ↦ by
      rw [discMap_sub_discMap, discMap_sub_discMap, ← sub_smul, norm_smul]
      exact (mul_comm _ _).le)
  have hwd := norm_wField_sub_wField_le hℓ ξ ξ' f
  have hw : ‖wField ℓ ξ' f‖ ≤ 2 := (norm_wField_le hℓ f).trans (by linarith)
  rw [heq]
  calc ‖_‖ ≤ ‖kField K ξ f‖ * ‖wField ℓ ξ f - wField ℓ ξ' f‖ +
        ‖kField K ξ f - kField K' ξ' f‖ * ‖wField ℓ ξ' f‖ :=
        (norm_add_le _ _).trans (add_le_add
          (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _)
          (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _))
    _ ≤ 8 * smallness F * ‖ξ - ξ'‖ + (6 * smallness F * ‖ξ - ξ'‖ + 5 * ε) * 2 :=
        add_le_add (mul_le_mul hk hwd (norm_nonneg _) (by linarith [norm_nonneg (kField K ξ f)]))
          (mul_le_mul hkd hw (norm_nonneg _) ((norm_nonneg _).trans hkd))
    _ = 20 * smallness F * ‖ξ - ξ'‖ + 10 * ε := by ring

/-- *Lipschitz dependence of the source.* The sources of the discs for two small coefficients
{lean}`K`, {lean}`K'` and two first jets {lean}`ξ`, {lean}`ξ'` differ by at most
$`2 \|\chi\| (20 \eta \|\xi - \xi'\| + 10 \varepsilon)`, where $`K - K'` and its derivative are
bounded by {lean}`ε` on the ball of radius $`4`. The fixed-point map $`\Phi` of $`(K, \xi)`
contracts with constant $`1/2`, so the fixed point $`h'` of the fixed-point map $`\Phi'` of
$`(K', \xi')` lies within $`2 \|h' - \Phi h'\| = 2 \|\Phi' h' - \Phi h'\|` of the fixed point of
$`\Phi`. -/
private theorem norm_discSource_sub_discSource_le (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hξ' : ‖ξ'‖ ≤ 1) (hK : SmallCoeff F K) (hK' : SmallCoeff F K')
    (hε0 : ∀ x ∈ closedBall (0 : F) 4, ‖K x - K' x‖ ≤ ε)
    (hε1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ K x - fderiv ℝ K' x‖ ≤ ε) :
    ‖discSource ℓ K ξ - discSource ℓ K' ξ'‖ ≤
      2 * ‖cutoffHolder‖ * (20 * smallness F * ‖ξ - ξ'‖ + 10 * ε) := by
  obtain ⟨hmem, hfix⟩ := discSource_spec hℓ hξ hK
  obtain ⟨hmem', hfix'⟩ := discSource_spec hℓ hξ' hK'
  set f := discSource ℓ K ξ
  set g := discSource ℓ K' ξ'
  have h := (contractingWith_restrict_fixedPointMap hℓ hξ hK).dist_le_of_fixedPoint ⟨g, hmem'⟩
    (y := ⟨f, hmem⟩) (Subtype.ext hfix)
  have e1 : dist (⟨g, hmem'⟩ : closedBall (0 : Source F) (radius F)) ⟨f, hmem⟩ = ‖f - g‖ := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  have e2 : dist (⟨g, hmem'⟩ : closedBall (0 : Source F) (radius F))
      ((mapsTo_fixedPointMap hℓ hξ hK).restrict _ _ _ ⟨g, hmem'⟩) =
        ‖fixedPointMap ℓ K' ξ' g - fixedPointMap ℓ K ξ g‖ := by
    rw [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    exact congrArg (‖· - fixedPointMap ℓ K ξ g‖) hfix'.symm
  have hK2 : (1 : ℝ) - ((2⁻¹ : ℝ≥0) : ℝ) = 2⁻¹ := by norm_num
  rw [e1, e2, hK2, div_inv_eq_mul] at h
  have h2 : ‖fixedPointMap ℓ K' ξ' g - fixedPointMap ℓ K ξ g‖ ≤
      ‖cutoffHolder‖ * (20 * smallness F * ‖ξ - ξ'‖ + 10 * ε) := by
    rw [norm_sub_rev, fixedPointMap, fixedPointMap, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul norm_cutoffMul_le
      (norm_gField_sub_gField_le hℓ hξ hξ' hK hK' hε0 hε1 (small_of_mem_closedBall hmem'))
      (norm_nonneg _) (norm_nonneg _))
  linarith

/-- On the unit disc, the discs $`u = u_{\xi, f}` and $`u' = u_{\xi', g}` of two sources, and their
derivatives, differ by at most $`\|\xi - \xi'\| + 2 \|D\| \|f - g\|`. -/
private theorem norm_discMap_sub_discMap_le_and_norm_fderiv_sub_le (ξ ξ' : F) (f g : Source F)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖discMap ξ ⇑f.val z - discMap ξ' ⇑g.val z‖ ≤ ‖ξ - ξ'‖ + 2 * ‖derivOp F‖ * ‖f - g‖ ∧
      ‖fderiv ℝ (discMap ξ ⇑f.val) z - fderiv ℝ (discMap ξ' ⇑g.val) z‖ ≤
        ‖ξ - ξ'‖ + 2 * ‖derivOp F‖ * ‖f - g‖ := by
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hD := fderiv_discMap_sub_fderiv_discMap ξ ξ' g hz
  constructor
  · rw [← sub_add_sub_cancel _ (discMap ξ ⇑g.val z), discMap_sub_discMap, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_discMap_sub_discMap_le ξ f g hz))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz1
  · rw [← sub_add_sub_cancel _ (fderiv ℝ (discMap ξ ⇑g.val) z), hD, add_comm]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_smulRight_le _)
      (norm_fderiv_discMap_sub_le ξ f g hz))

/-- *The first-jet dependence of the disc is close to that of the complex line.* For a single small
coefficient {lean}`K`, the discs $`u_{\xi}` and $`u_{\xi'}` of two first jets have derivatives on
the unit disc that differ from $`w \mapsto w (\xi - \xi')` by at most $`\|\xi - \xi'\| / 8`. -/
private theorem norm_fderiv_discMap_discSource_sub_sub_le (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hξ' : ‖ξ'‖ ≤ 1) (hK : SmallCoeff F K) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖fderiv ℝ (discMap ξ ⇑(discSource ℓ K ξ).val) z -
        fderiv ℝ (discMap ξ' ⇑(discSource ℓ K ξ').val) z -
          (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ := by
  -- The sources differ by at most `40 ‖χ‖ η ‖ξ - ξ'‖`, and the smallness `η` of the coefficient
  -- makes `2 ‖D‖` times this at most `‖ξ - ξ'‖ / 8`.
  set f := discSource ℓ K ξ
  set g := discSource ℓ K ξ'
  have hs := norm_discSource_sub_discSource_le hℓ hξ hξ' hK hK (ε := 0)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [ContinuousLinearMap.opNorm_zero])
  have heq : fderiv ℝ (discMap ξ ⇑f.val) z - fderiv ℝ (discMap ξ' ⇑g.val) z -
      (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ') =
        fderiv ℝ (discMap ξ ⇑f.val) z - fderiv ℝ (discMap ξ ⇑g.val) z := by
    rw [← fderiv_discMap_sub_fderiv_discMap ξ ξ' g hz]
    abel
  rw [heq]
  refine (norm_fderiv_discMap_sub_le ξ f g hz).trans ?_
  set D := ‖derivOp F‖
  set X := ‖cutoffHolder‖
  have hD : 0 ≤ D := (derivOp F).opNorm_nonneg
  have hX : 0 ≤ X := norm_nonneg _
  have hsm : smallness F * (640 * (X + 1) * (D + 1)) = 1 := by
    unfold smallness
    exact inv_mul_cancel₀ (by positivity)
  have hη := (smallness_pos (F := F)).le
  have hs' : 2 * D * ‖f - g‖ ≤ 2 * D * (2 * X * (20 * smallness F * ‖ξ - ξ'‖)) := by
    simpa using mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * D)
  refine hs'.trans ?_
  have hn := norm_nonneg (ξ - ξ')
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hD hX) hη) hn,
    mul_nonneg (mul_nonneg hD hη) hn, mul_nonneg (mul_nonneg hX hη) hn, mul_nonneg hη hn]

end Dependence

/-! ### Smooth dependence on a parameter of the coefficient and on the first jet -/

section Smooth

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The field $`\ell(Du)` is a continuous linear function of the first jet and the source, so it is
smooth in them. -/
private theorem contDiff_wField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : (ℂ →L[ℝ] F) →L[ℝ] E) {n : ℕ∞ω} : ContDiff ℝ n fun q : F × Source F ↦ wField ℓ q.1 q.2 := by
  -- `ξ ↦ (w ↦ w ξ)` is the continuous linear map `(lsmul ℝ ℂ).flip`.
  set S : F →L[ℝ] ℂ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℂ).flip
  have hS (ξ : F) : (ContinuousLinearMap.id ℝ ℂ).smulRight ξ = S ξ := by
    ext; simp [S]
  have h : (fun q : F × Source F ↦ wField ℓ q.1 q.2) = fun q ↦
      HolderSpace.constL (ℓ (S q.1)) + HolderSpace.compLeftL ℓ (derivOp F q.2) -
        HolderSpace.constL
          (ℓ (S (HolderSpace.evalCLM NormalizedDisc.center (derivOp F q.2) 1))) := by
    funext q
    simp only [wField, hS, HolderSpace.constL_apply, HolderSpace.evalCLM_apply]
  rw [h]
  fun_prop

/-- For a coefficient $`G (p, \cdot)` depending on a parameter $`p`, the fixed-point map
$`((p, \xi), f) \mapsto \chi \cdot G(p, u) \ell(Du)` of the disc $`u = u_{\xi, f}`, with {lean}`G`
evaluated along $`u` by postcomposition. -/
private def paramFixedPointMap {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) {G : P × F → F →L[ℝ] F} {L : ℝ≥0} (hG : LipschitzWith L G)
    (v : (P × F) × Source F) : Source F :=
  (smulPair F).compHolder₂ExtendByZero cutoffHolder
    ((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂
      (HolderSpace.compLeft G hG
        (HolderSpace.prodMkL (HolderSpace.constL v.1.1, discValueL F (v.1.2, v.2))))
      (wField ℓ v.1.2 v.2))

/-- The parametrized fixed-point map is $`C^n` when {lean}`G` is $`C^{n+2}` with bounded
derivatives, by the smoothness of postcomposition. -/
private theorem contDiff_paramFixedPointMap {P : Type u} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) {G : P × F → F →L[ℝ] F} {L : ℝ≥0}
    (hG : LipschitzWith L G) {n : ℕ} (hGn : ContDiff ℝ (n + 2 : ℕ) G)
    (hbdd : ∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C) :
    ContDiff ℝ n (paramFixedPointMap ℓ hG) := by
  have hin : ContDiff ℝ n fun v : (P × F) × Source F ↦
      HolderSpace.prodMkL (α := (2⁻¹ : ℝ≥0)) (X := closedBall (0 : ℂ) 1)
        (HolderSpace.constL v.1.1, discValueL F (v.1.2, v.2)) := by
    fun_prop
  have hk := (HolderSpace.contDiff_compLeft hG hGn hbdd).comp hin
  have hw := (contDiff_wField (F := F) ℓ (n := n)).comp
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd :
      ContDiff ℝ n fun v : (P × F) × Source F ↦ (v.1.2, v.2))
  exact ((smulPair F).compHolder₂ExtendByZero cutoffHolder).contDiff.comp
    ((((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂).contDiff.comp hk).clm_apply hw)

/-- Where $`G (p, \cdot)` agrees with {lean}`Q` on the ball of radius $`2`, the parametrized
fixed-point map is the fixed-point map of {lean}`Q` on the small sources. -/
private theorem paramFixedPointMap_eq {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {G : P × F → F →L[ℝ] F} {L : ℝ≥0} (hG : LipschitzWith L G)
    {Q : F → F →L[ℝ] F} {p : P} {ξ : F} (hGQ : ∀ x ∈ closedBall (0 : F) 2, G (p, x) = Q x)
    (hξ : ‖ξ‖ ≤ 1) (hQ : SmallCoeff F Q) {f : Source F} (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) :
    paramFixedPointMap ℓ hG ((p, ξ), f) = fixedPointMap ℓ Q ξ f := by
  have hk : HolderSpace.compLeft G hG
      (HolderSpace.prodMkL (HolderSpace.constL p, discValueL F (ξ, f))) = kField Q ξ f :=
    HolderSpace.ext fun z ↦ by
      rw [kField_eq hξ hQ.map_zero hQ.differentiableAt hQ.norm_fderiv_le hf, kFun]
      simp only [HolderSpace.compLeft_apply, HolderSpace.prodMkL_apply, HolderSpace.constL_apply,
        HolderSpace.const_apply, discValueL_apply]
      exact hGQ _ (mem_closedBall_zero_iff.2 (norm_discMap_le hξ hf z.property))
  rw [paramFixedPointMap, hk, fixedPointMap, gField]

/-- The sources within {lean}`radius F` of a source in the ball of radius {lean}`radius F` are
small. -/
private theorem small_of_mem_ball {f g : Source F} (hf : f ∈ closedBall (0 : Source F) (radius F))
    (hg : g ∈ ball f (radius F)) : 2 * ‖derivOp F‖ * ‖g‖ ≤ 1 := by
  have hD : 0 ≤ ‖derivOp F‖ := (derivOp F).opNorm_nonneg
  rw [mem_closedBall, dist_zero_right] at hf
  rw [mem_ball, dist_eq_norm] at hg
  have h2 : ‖g‖ ≤ 2 * radius F := by linarith [norm_le_insert' g f]
  calc 2 * ‖derivOp F‖ * ‖g‖ ≤ 2 * ‖derivOp F‖ * (2 * radius F) := by gcongr
    _ = ‖derivOp F‖ / (‖derivOp F‖ + 1) := by rw [radius]; field_simp; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)

/-- *Smooth dependence of the source on a parameter, for a global coefficient.* Let $`Q(p)`, for
$`p` near {lean}`p₀` in a Banach space, be small coefficients that agree, for $`p` within $`r > 0`
of {lean}`p₀` and on the ball of radius $`2`, with a Lipschitz family $`G (p, \cdot)` of class
$`C^{n+2}` with bounded derivatives of orders $`2, \ldots, n + 2`, $`n \ge 1`. Then the source of
the disc of $`Q(p)` with first jet $`\xi` is a $`C^n` function of $`(p, \xi)` at every
$`(p_0, \xi_0)` with $`\|\xi_0\| < 1`, in the Hölder norm. The fixed-point map, written with
{lean}`G` and postcomposition, is $`C^n` in $`((p, \xi), f)` and contracts in $`f` with constant
$`1/2` near the source, so its fixed point continues smoothly
({name}`ContDiffAt.exists_contDiffAt_and_eventually_apply_eq_iff_of_norm_lt_one`); by uniqueness of
the source among small sources, the continuation is the source. -/
private theorem contDiffAt_discSource_of_eq {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} (hℓ : ‖ℓ‖ ≤ 1) {Q : P → F → F →L[ℝ] F}
    {p₀ : P} {ξ₀ : F} {n : ℕ} (hn : n ≠ 0) (hξ₀ : ‖ξ₀‖ < 1) {G : P × F → F →L[ℝ] F} {L : ℝ≥0}
    (hGL : LipschitzWith L G) (hG : ContDiff ℝ (n + 2 : ℕ) G)
    (hbdd : ∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i G y‖ ≤ C) {r : ℝ}
    (hr : 0 < r) (hGQ : ∀ p ∈ closedBall p₀ r, ∀ x ∈ closedBall (0 : F) 2, G (p, x) = Q p x)
    (hQ : ∀ᶠ p in 𝓝 p₀, SmallCoeff F (Q p)) :
    ContDiffAt ℝ n (fun q : P × F ↦ discSource ℓ (Q q.1) q.2) (p₀, ξ₀) := by
  have := FiniteDimensional.completeSpace ℂ F
  have hagree {p : P} (hp : p ∈ closedBall p₀ r) (hQp : SmallCoeff F (Q p)) {ξ : F}
      (hξ : ‖ξ‖ ≤ 1) {f : Source F} (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) :
      paramFixedPointMap ℓ hGL ((p, ξ), f) = fixedPointMap ℓ (Q p) ξ f :=
    paramFixedPointMap_eq hGL (hGQ p hp) hξ hQp hf
  obtain ⟨hmem, hfix⟩ := discSource_spec hℓ hξ₀.le hQ.self_of_nhds
  set f₀ := discSource ℓ (Q p₀) ξ₀
  have hp₀ : p₀ ∈ closedBall p₀ r := mem_closedBall_self hr.le
  have hu : paramFixedPointMap ℓ hGL ((p₀, ξ₀), f₀) = f₀ :=
    (hagree hp₀ hQ.self_of_nhds hξ₀.le (small_of_mem_closedBall hmem)).trans hfix
  -- Near the source the map contracts with constant `1/2`, so its partial derivative has norm
  -- at most `1/2`.
  have hΦ := contDiff_paramFixedPointMap ℓ hGL hG hbdd
  have hlip : LipschitzOnWith 2⁻¹ (fun f ↦ paramFixedPointMap ℓ hGL ((p₀, ξ₀), f))
      (ball f₀ (radius F)) := LipschitzOnWith.of_dist_le_mul fun f hf g hg ↦ by
    have hf' := small_of_mem_ball hmem hf
    have hg' := small_of_mem_ball hmem hg
    rw [hagree hp₀ hQ.self_of_nhds hξ₀.le hf', hagree hp₀ hQ.self_of_nhds hξ₀.le hg',
      dist_eq_norm, dist_eq_norm]
    exact_mod_cast norm_fixedPointMap_sub_le_half hℓ hξ₀.le hQ.self_of_nhds hf' hg'
  have hd := ((hΦ.differentiable (by exact_mod_cast hn) ((p₀, ξ₀), f₀)).hasFDerivAt.comp f₀
    (hasFDerivAt_prodMk_right (p₀, ξ₀) f₀))
  have hnorm := hd.le_of_lipschitzOn (isOpen_ball.mem_nhds (mem_ball_self radius_pos)) hlip
  obtain ⟨ψ, hψ₀, hψ, hψeq⟩ :=
    ContDiffAt.exists_contDiffAt_and_eventually_apply_eq_iff_of_norm_lt_one
      (hΦ.contDiffAt (x := ((p₀, ξ₀), f₀))) (by exact_mod_cast hn) hu
      (hnorm.trans_lt (by norm_num))
  -- The continuation `ψ` is the source near `(p₀, ξ₀)`, by uniqueness among small sources.
  refine hψ.congr_of_eventuallyEq ?_
  have hψt : Filter.Tendsto (fun q ↦ (q, ψ q)) (𝓝 (p₀, ξ₀)) (𝓝 ((p₀, ξ₀), f₀)) := by
    simpa [hψ₀] using (continuousAt_id.prodMk hψ.continuousAt).tendsto
  have hξt : ∀ᶠ q : P × F in 𝓝 (p₀, ξ₀), ‖q.2‖ ≤ 1 :=
    (continuous_snd.norm.continuousAt.eventually (eventually_lt_nhds hξ₀)).mono fun _ h ↦ h.le
  filter_upwards [hψt.eventually hψeq, hψt.eventually (prod_mem_nhds Filter.univ_mem
    (isOpen_ball.mem_nhds (mem_ball_self (radius_pos (F := F))))), hξt,
    continuous_fst.continuousAt.eventually hQ,
    continuous_fst.continuousAt.eventually (closedBall_mem_nhds p₀ hr)]
    with q hq hqb hqξ hqQ hqp
  have hs := small_of_mem_ball hmem hqb.2
  exact discSource_eq hℓ hqξ hqQ hs (((hagree hqp hqQ hqξ hs).symm.trans (hq.2 rfl)))

/-- *Smooth dependence of the source.* Let $`Q(p)`, for $`p` near {lean}`p₀` in a finite-dimensional
space, be small coefficients depending $`C^{n+2}` on $`(p, x)` for $`\|x\| \le 4`, $`n \ge 1`. Then
the source of the disc of $`Q(p)` with first jet $`\xi` is a $`C^n` function of $`(p, \xi)` at every
$`(p_0, \xi_0)` with $`\|\xi_0\| < 1`, in the Hölder norm: a compactly supported extension $`G` of
{lean}`Q` satisfies the hypotheses of {name}`contDiffAt_discSource_of_eq`. -/
private theorem contDiffAt_discSource {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} (hℓ : ‖ℓ‖ ≤ 1) {Q : P → F → F →L[ℝ] F}
    {p₀ : P} {ξ₀ : F} {n : ℕ} (hn : n ≠ 0) (hξ₀ : ‖ξ₀‖ < 1)
    (hQs : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ closedBall (0 : F) 4, ContDiffAt ℝ (n + 2) (uncurry Q) (p, x))
    (hQ : ∀ᶠ p in 𝓝 p₀, SmallCoeff F (Q p)) :
    ContDiffAt ℝ n (fun q : P × F ↦ discSource ℓ (Q q.1) q.2) (p₀, ξ₀) := by
  have := FiniteDimensional.completeSpace ℝ P
  obtain ⟨r, hr, G, L, hG, -, hGL, hbdd, hGQ⟩ :=
    exists_lipschitzWith_contDiff_eq_prod (f := Q) (x₀ := (0 : F)) (n := n + 2) (by omega)
      (by norm_num : (2 : ℝ) < 4) (hQs.mono fun p hp x hx ↦ by exact_mod_cast hp x hx)
  exact contDiffAt_discSource_of_eq hℓ hn hξ₀ hGL hG (fun i _ hi ↦ hbdd i hi) hr hGQ hQ

/-- *Smooth dependence of the disc.* If the source of the disc of $`Q(p)` with first jet $`\xi` is a
$`C^n` function of $`(p, \xi)` at $`(p_0, \xi_0)` ({name}`contDiffAt_discSource`), then so are the
disc $`u_{Q p, \xi}` and its derivative on the unit disc, in the $`1/2`-Hölder norms. -/
private theorem exists_contDiffAt_discMap_discSource {P : Type u} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {Q : P → F → F →L[ℝ] F} {p₀ : P} {ξ₀ : F}
    {n : ℕ} (hS : ContDiffAt ℝ n (fun q : P × F ↦ discSource ℓ (Q q.1) q.2) (p₀, ξ₀)) :
    ∃ Ψ : P × F → HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F ×
        HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (ℂ →L[ℝ] F),
      ContDiffAt ℝ n Ψ (p₀, ξ₀) ∧ ∀ q : P × F, ∀ z : closedBall (0 : ℂ) 1,
        (Ψ q).1 z = discMap q.2 ⇑(discSource ℓ (Q q.1) q.2).val z ∧
          (Ψ q).2 z = fderiv ℝ (discMap q.2 ⇑(discSource ℓ (Q q.1) q.2).val) z := by
  set s : P × F → F × Source F := fun q ↦ (q.2, discSource ℓ (Q q.1) q.2)
  have hs : ContDiffAt ℝ n s (p₀, ξ₀) := contDiffAt_snd.prodMk hS
  have h1 : ContDiffAt ℝ n (fun q ↦ discValueL F (s q)) (p₀, ξ₀) :=
    (discValueL F).contDiff.contDiffAt.comp (p₀, ξ₀) hs
  have h2 : ContDiffAt ℝ n
      (fun q ↦ wField (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] F)) (s q).1 (s q).2) (p₀, ξ₀) :=
    (contDiff_wField (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] F))).contDiffAt.comp (p₀, ξ₀) hs
  refine ⟨fun q ↦ (discValueL F (s q), wField (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] F)) (s q).1
    (s q).2), h1.prodMk h2, fun q z ↦ ⟨discValueL_apply (s q) z, ?_⟩⟩
  rw [wField_apply, ContinuousLinearMap.id_apply]

end Smooth

/-! ### Discs solving $`\partial_s u + J(u) \partial_t u = 0` -/

section AlmostComplexDisc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The operator $`L \mapsto -L(i) / 2`, minus half the derivative $`\partial_t`, has norm at most
$`1`. -/
private theorem norm_neg_half_smul_apply_I_le :
    ‖(-(2 : ℝ)⁻¹) • ContinuousLinearMap.apply ℝ F I‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [smul_apply, ContinuousLinearMap.apply_apply, norm_smul, one_mul]
    have h := L.le_opNorm I
    rw [norm_I, mul_one] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans h

/-- If $`\bar\partial u(z) = -(A(\partial_t u(z)) - i \partial_t u(z)) / 2`, then
$`\partial_s u(z) + A(\partial_t u(z)) = 0`. -/
private theorem fderiv_one_add_apply_fderiv_I_eq_zero_of_conjWirtingerDeriv_eq
    {u : ℂ → F} {A : F → F} {z : ℂ}
    (hbar : conjWirtingerDeriv u z 1 = (-(2 : ℝ)⁻¹) • (A (fderiv ℝ u z I) - I • fderiv ℝ u z I)) :
    fderiv ℝ u z 1 + A (fderiv ℝ u z I) = 0 := by
  have h := fderiv_apply_one_add_I_smul_fderiv_apply_I u z
  rw [hbar, ← Complex.coe_smul, smul_smul] at h
  norm_num at h
  linear_combination (norm := module) h

/-- *Discs solving $`\partial_s u + J(u) \partial_t u = 0` for a nearly constant structure.* There
is $`\eta > 0`, depending only on {lean}`F`, with the following property. Let $`J` (a map from $`F`
to the continuous real-linear maps from $`F` to $`F`) satisfy $`J(0)(v) = i v`, and on the closed
ball of radius $`4` let $`J` be differentiable with $`\|DJ\| \le \eta` and with $`DJ`
$`\eta`-Lipschitz. Then for every $`\xi` with $`\|\xi\| \le 1` there is a map
$`u : \mathbb{C} \to F`, $`C^1` on the disc of radius $`2`, with $`u(0) = 0`,
$`\partial_s u(0) = \xi` and values of norm at most $`2` on the unit disc, which solves
$`\partial_s u + J(u) \partial_t u = 0` on the disc of radius $`1/2`. -/
theorem exists_pos_forall_exists_fderiv_one_add_apply_fderiv_I_eq_zero [FiniteDimensional ℂ F] :
    ∃ η > 0, ∀ (J : F → F →L[ℝ] F) (ξ : F), ‖ξ‖ ≤ 1 → (∀ v, J 0 v = I • v) →
      (∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ J x) →
      (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ J x‖ ≤ η) →
      (∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
        ‖fderiv ℝ J x - fderiv ℝ J y‖ ≤ η * ‖x - y‖) →
      ∃ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 2) ∧ u 0 = 0 ∧ fderiv ℝ u 0 1 = ξ ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ 2) ∧
        ∀ z ∈ ball (0 : ℂ) 2⁻¹, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0 := by
  refine ⟨smallness F, smallness_pos, fun J ξ hξ hJ0 hd h1 h2 ↦ ?_⟩
  -- The equation reads `\bar∂u = K(u) ℓ(Du)` with `K = J - J(0)` and `ℓ(L) = -L(i) / 2`.
  have hfd : ∀ x ∈ closedBall (0 : F) 4, fderiv ℝ (fun x ↦ J x - J 0) x = fderiv ℝ J x :=
    fun x _ ↦ fderiv_sub_const _
  have hK : SmallCoeff F fun x ↦ J x - J 0 :=
    ⟨sub_self _, fun x hx ↦ (hd x hx).sub_const _, fun x hx ↦ (hfd x hx).symm ▸ h1 x hx,
      fun x hx y hy ↦ (hfd x hx).symm ▸ (hfd y hy).symm ▸ h2 x hx y hy⟩
  obtain ⟨hC, h0, h1', hb, heq⟩ := discSource_props norm_neg_half_smul_apply_I_le hξ hK
  refine ⟨_, hC, h0, h1', hb, fun z hz ↦
    fderiv_one_add_apply_fderiv_I_eq_zero_of_conjWirtingerDeriv_eq ?_⟩
  rw [conjWirtingerDeriv_discMap ξ (differentiableAt_cauchyTransform _ z), heq z hz,
    smul_apply, ContinuousLinearMap.apply_apply, map_smul, sub_apply, hJ0]

end AlmostComplexDisc

/-! ### Discs solving the Beltrami equation $`\bar\partial u = Q(u) \partial u` -/

section BeltramiDisc

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The Wirtinger derivative $`\partial = (\partial_s - i \partial_t) / 2` at $`1`, as an operator
on real-linear maps $`\mathbb{C} \to F`. -/
private def wirtingerAtOne : (ℂ →L[ℝ] F) →L[ℝ] F :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.apply ℝ F (1 : ℂ) - I • ContinuousLinearMap.apply ℝ F I)

private theorem wirtingerAtOne_apply (L : ℂ →L[ℝ] F) :
    wirtingerAtOne F L = L.complexLinearPart 1 := by
  simp [wirtingerAtOne]

private theorem norm_wirtingerAtOne_le : ‖wirtingerAtOne F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    rw [one_mul, wirtingerAtOne_apply, ContinuousLinearMap.complexLinearPart_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num), smul_eq_mul, mul_one]
    have h := norm_sub_le (L 1) (I • L I)
    rw [norm_smul, norm_I, one_mul] at h
    have h1 := L.le_opNorm 1
    have hI := L.le_opNorm I
    rw [norm_one, mul_one] at h1
    rw [norm_I, mul_one] at hI
    linarith

/-- On the unit circle $`|c| = 1`, rotate a source: $`z \mapsto c^{-1} h(c z)`. -/
private def rotSource {c : ℂ} (hc : ‖c‖ = 1) (f : Source F) : Source F :=
  ⟨HolderSpace.compLeftL (ContinuousLinearMap.lsmul ℝ ℂ c⁻¹)
      (HolderSpace.compLipschitzL (fun z : ℂ ↦ c * z)
        (LipschitzWith.of_dist_le_mul fun z w ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hc, NNReal.coe_one])
        f.val),
    mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
      have hcz : c * z ∉ closedBall (0 : ℂ) 1 := by
        simpa [mem_closedBall, norm_mul, hc] using hz
      simp [HolderSpace.compLeftL_apply, mem_supportedHolderSubmodule_iff.mp f.property _ hcz]⟩

private theorem rotSource_apply {c : ℂ} (hc : ‖c‖ = 1) (f : Source F) (z : ℂ) :
    (rotSource hc f).val z = c⁻¹ • f.val (c * z) := by
  simp [rotSource, HolderSpace.compLeftL_apply]

private theorem norm_rotSource_le {c : ℂ} (hc : ‖c‖ = 1) (f : Source F) :
    ‖rotSource hc f‖ ≤ ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe f]
  refine ((HolderSpace.compLeftL _).le_opNorm _).trans ?_
  refine (mul_le_mul ((HolderSpace.norm_compLeftL_le _).trans
    (ContinuousLinearMap.opNorm_lsmul_apply_le _)) (HolderSpace.norm_compLipschitzL_apply_le _ _)
    (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [norm_inv, hc, inv_one, one_mul]

private theorem cauchyTransform_rotSource {c : ℂ} (hc : ‖c‖ = 1) (f : Source F) (w : ℂ) :
    cauchyTransform ⇑(rotSource hc f).val w = cauchyTransform ⇑f.val (c * w) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h : (⇑(rotSource hc f).val : ℂ → F) = c⁻¹ • fun z ↦ f.val (c * z) :=
    funext fun z ↦ rotSource_apply hc f z
  rw [h, cauchyTransform_smul, Pi.smul_apply, cauchyTransform_comp_mul_left hc, smul_smul,
    inv_mul_cancel₀ hc0, one_smul]

section FiniteDim

variable [FiniteDimensional ℂ F]

/-- Rotating the source of a disc whose source vanishes at the centre rotates the disc:
$`u_{c \xi}(w) = u_{\xi}(c w)` for the rotated source. -/
private theorem discMap_rotSource {c : ℂ} (hc : ‖c‖ = 1) (ξ : F) {f : Source F}
    (hf0 : f.val 0 = 0) (w : ℂ) :
    discMap (c • ξ) ⇑(rotSource hc f).val w = discMap ξ ⇑f.val (c * w) := by
  have hT : cauchyTransform ⇑(rotSource hc f).val = fun w ↦ cauchyTransform ⇑f.val (c * w) :=
    funext (cauchyTransform_rotSource hc f)
  -- `\bar∂ (T f)(0) = f(0) = 0`, so `D(T f)(0)` is complex linear.
  have hlin :
      fderiv ℝ (cauchyTransform ⇑f.val) 0 c = c • fderiv ℝ (cauchyTransform ⇑f.val) 0 1 := by
    have h := conjWirtingerDeriv_cauchyTransform_of_mem_supportedHolderSubmodule (inv_pos.2 two_pos)
      two_inv_lt_one zero_le_one f.property 0
    rw [hf0] at h
    rw [fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
      fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
    simp only [h, smul_zero, add_zero, one_smul]
  have hd := fderiv_comp_smul_apply (𝕜 := ℝ) (cauchyTransform ⇑f.val) c 0 1
  simp only [smul_eq_mul] at hd
  rw [discMap_apply, discMap_apply, hT, hd]
  simp only [mul_zero, mul_one, hlin, smul_smul, mul_comm w c]

/-- *Rotation equivariance of the source.* For a conjugate-linear coefficient {lean}`Q`, rotating
the source of the disc with first jet {lean}`ξ` gives the source of the disc with first jet
$`c \xi`. -/
private theorem discSource_smul {Q : F → F →L[ℝ] F} {ξ : F} (hξ : ‖ξ‖ ≤ 1) (hQ : SmallCoeff F Q)
    (hQI : ∀ x ∈ closedBall (0 : F) 2, ∀ v, Q x (I • v) = -(I • Q x v)) {c : ℂ} (hc : ‖c‖ = 1) :
    discSource (wirtingerAtOne F) Q (c • ξ) = rotSource hc (discSource (wirtingerAtOne F) Q ξ) := by
  have hcξ : ‖c • ξ‖ ≤ 1 := by rwa [norm_smul, hc, one_mul]
  obtain ⟨hmem, hfix⟩ := discSource_spec norm_wirtingerAtOne_le hξ hQ
  set f := discSource (wirtingerAtOne F) Q ξ
  set g := rotSource hc f
  have hgmem : g ∈ closedBall (0 : Source F) (radius F) := by
    rw [mem_closedBall, dist_zero_right] at hmem ⊢
    exact (norm_rotSource_le hc f).trans hmem
  have hf := small_of_mem_closedBall hmem
  have hg := small_of_mem_closedBall hgmem
  have hrot : ∀ w, discMap (c • ξ) ⇑g.val w = discMap ξ ⇑f.val (c * w) :=
    discMap_rotSource hc ξ (discSource_apply_zero norm_wirtingerAtOne_le hξ hQ)
  refine discSource_eq norm_wirtingerAtOne_le hcξ hQ hg
    (Subtype.ext (HolderSpace.ext fun z ↦ ?_))
  by_cases hz : z ∈ closedBall (0 : ℂ) 1
  · have hcz : c * z ∈ closedBall (0 : ℂ) 1 := by
      simpa [mem_closedBall, norm_mul, hc] using hz
    rw [fixedPointMap_apply_of_small hcξ hQ hg hz, rotSource_apply, ← hfix,
      fixedPointMap_apply_of_small hξ hQ hf hcz]
    have hconj := (Q (discMap ξ (⇑f.val) (c * z)) : F →ₗ[ℝ] F).map_smul_eq_conj_smul_of_map_I_smul
      (hQI _ (mem_closedBall_zero_iff.mpr (norm_discMap_le hξ hf hcz)))
    simp only [ContinuousLinearMap.coe_coe] at hconj
    -- The rotated disc is the disc precomposed with `w ↦ c w`, so its `∂` is multiplied by `c`.
    rw [hrot, show discMap (c • ξ) ⇑g.val = fun w ↦ discMap ξ ⇑f.val (c * w) from funext hrot,
      wirtingerAtOne_apply, wirtingerAtOne_apply, ← wirtingerDeriv_eq_complexLinearPart,
      ← wirtingerDeriv_eq_complexLinearPart, wirtingerDeriv_comp_mul_left,
      ← discCutoff_mul_left hc z, hconj, ← Complex.inv_eq_conj hc, smul_comm]
  · rw [mem_supportedHolderSubmodule_iff.mp (fixedPointMap _ _ _ g).property z hz,
      mem_supportedHolderSubmodule_iff.mp g.property z hz]

/-- The *Beltrami disc* $`u_{Q, \xi}` with coefficient {lean}`Q` and first jet {lean}`ξ`: the map
$`w \mapsto w \xi + T h(w) - T h(0) - w \partial_s(T h)(0)` whose source $`h` is the fixed point of
$`h \mapsto \chi \cdot Q(u) \partial u` in a fixed ball of $`1/2`-Hölder sources supported in the
unit disc, with $`h = 0` if there is none. When {lean}`Q` is small and $`\|\xi\| \le 1` it solves
$`\bar\partial u = Q(u) \partial u` near $`0` with $`u(0) = 0` and $`\partial_s u(0) = \xi`
({forward}`TauCeti.exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le`). -/
def beltramiDisc (Q : F → F →L[ℝ] F) (ξ : F) : ℂ → F :=
  discMap ξ ⇑(discSource (wirtingerAtOne F) Q ξ).val

/-- Every Beltrami disc is centred at the origin: $`u_{Q, \xi}(0) = 0`, for any coefficient
{lean}`Q` and first jet {lean}`ξ`. -/
@[simp]
theorem beltramiDisc_apply_zero (Q : F → F →L[ℝ] F) (ξ : F) : beltramiDisc Q ξ 0 = 0 :=
  discMap_zero ξ _

/-- For the zero coefficient the Beltrami disc with first jet $`\|\xi\| \le 1` is the complex line
$`u_{0, \xi}(w) = w \xi`. -/
@[simp]
theorem beltramiDisc_zero_apply {ξ : F} (hξ : ‖ξ‖ ≤ 1) (w : ℂ) : beltramiDisc 0 ξ w = w • ξ :=
  discMap_discSource_zero norm_wirtingerAtOne_le hξ w

/-- *Rotation-equivariant discs solving $`\bar\partial u = Q(u) \partial u`, depending Lipschitz
continuously on the coefficient and the first jet.* There are $`\eta > 0` and $`C \ge 0`, depending
only on {lean}`F`, such that the Beltrami discs $`u_{Q, \xi}`, that is
{forward}`TauCeti.beltramiDisc` applied to $`Q` and $`\xi` have the following properties, for all
$`Q` (maps from $`F` to the continuous real-linear maps from $`F` to $`F`) vanishing at $`0` which,
on the closed ball of radius $`4`, are differentiable with $`\|DQ\| \le \eta` and $`\eta`-Lipschitz
derivative, and all $`\xi` with $`\|\xi\| \le 1`.

* Each $`u_{Q, \xi}` is $`C^1` on the disc of radius $`2` with $`u_{Q, \xi}(0) = 0`,
  $`\partial_s u_{Q, \xi}(0) = \xi` and values of norm at most $`2` on the unit disc, and solves the
  Beltrami equation $`\bar\partial u = Q(u) \partial u` on the disc of radius $`1/2`.
* If $`Q` takes conjugate-linear values on the closed ball of radius $`2`, $`Q(x)(i v) = -i Q(x) v`,
  as the Beltrami coefficient of a complex structure near $`i` does, then the family is equivariant
  under rotations: $`u_{Q, c \xi}(w) = u_{Q, \xi}(c w)` for $`|c| = 1`.
* For the zero coefficient the discs are the complex lines $`u_{0, \xi}(w) = w \xi`.
* For a second such coefficient $`Q'`, if $`Q - Q'` and $`DQ - DQ'` are bounded by $`\varepsilon` on
  the closed ball of radius $`4`, then on the unit disc the discs $`u_{Q, \xi}` and $`u_{Q', \xi'}`
  and their derivatives differ by at most $`C (\|\xi - \xi'\| + \varepsilon)`. With $`Q' = 0` this
  says that the disc of a coefficient bounded by $`\varepsilon` is within $`C \varepsilon` of the
  complex line $`w \mapsto w \xi` in the $`C^1` norm.
* For a single such coefficient, the first-jet dependence is close to that of the complex lines: on
  the unit disc, $`Du_{Q, \xi} - Du_{Q, \xi'}` is within $`\|\xi - \xi'\| / 8` of the derivative
  $`w \mapsto w (\xi - \xi')` of $`w \mapsto w \xi - w \xi'`. The constant $`1 / 8` does not depend
  on {lean}`F`.
* The discs depend smoothly on a parameter of the coefficient and on the first jet. Let $`Q(p)`, for
  $`p` near $`p_0` in a finite-dimensional real normed space, be coefficients as above that depend
  $`C^{n+2}` on $`(p, x)` for $`\|x\| \le 4`, with $`n \ge 1`, and let $`\|\xi_0\| < 1`. Then on the
  unit disc the disc $`u_{Q p, \xi}` and its derivative, in the $`1/2`-Hölder norms, are $`C^n`
  functions of $`(p, \xi)` at $`(p_0, \xi_0)`. -/
theorem exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le :
    ∃ η > 0, ∃ C ≥ 0,
      (∀ Q : F → F →L[ℝ] F, Q 0 = 0 →
        (∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ Q x) →
        (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ Q x‖ ≤ η) →
        (∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
          ‖fderiv ℝ Q x - fderiv ℝ Q y‖ ≤ η * ‖x - y‖) →
        (∀ ξ : F, ‖ξ‖ ≤ 1 →
          ContDiffOn ℝ 1 (beltramiDisc Q ξ) (ball 0 2) ∧ beltramiDisc Q ξ 0 = 0 ∧
          fderiv ℝ (beltramiDisc Q ξ) 0 1 = ξ ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖beltramiDisc Q ξ z‖ ≤ 2) ∧
          ∀ z ∈ ball (0 : ℂ) 2⁻¹, conjWirtingerDeriv (beltramiDisc Q ξ) z 1 =
            Q (beltramiDisc Q ξ z) (wirtingerDeriv (beltramiDisc Q ξ) z 1)) ∧
          ((∀ x ∈ closedBall (0 : F) 2, ∀ v, Q x (I • v) = -(I • Q x v)) →
            ∀ ξ : F, ‖ξ‖ ≤ 1 → ∀ c : ℂ, ‖c‖ = 1 → ∀ w,
              beltramiDisc Q (c • ξ) w = beltramiDisc Q ξ (c * w))) ∧
      (∀ ξ : F, ‖ξ‖ ≤ 1 → ∀ w, beltramiDisc 0 ξ w = w • ξ) ∧
      (∀ Q Q' : F → F →L[ℝ] F, Q 0 = 0 → Q' 0 = 0 →
        (∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ Q x) →
        (∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ Q' x) →
        (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ Q x‖ ≤ η) →
        (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ Q' x‖ ≤ η) →
        (∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
          ‖fderiv ℝ Q x - fderiv ℝ Q y‖ ≤ η * ‖x - y‖) →
        (∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
          ‖fderiv ℝ Q' x - fderiv ℝ Q' y‖ ≤ η * ‖x - y‖) →
        ∀ (ξ ξ' : F) (ε : ℝ), ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 →
          (∀ x ∈ closedBall (0 : F) 4, ‖Q x - Q' x‖ ≤ ε) →
          (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ Q x - fderiv ℝ Q' x‖ ≤ ε) →
          ∀ z ∈ closedBall (0 : ℂ) 1,
            ‖beltramiDisc Q ξ z - beltramiDisc Q' ξ' z‖ ≤ C * (‖ξ - ξ'‖ + ε) ∧
              ‖fderiv ℝ (beltramiDisc Q ξ) z - fderiv ℝ (beltramiDisc Q' ξ') z‖ ≤
                C * (‖ξ - ξ'‖ + ε)) ∧
      (∀ Q : F → F →L[ℝ] F, Q 0 = 0 →
        (∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ Q x) →
        (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ Q x‖ ≤ η) →
        (∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
          ‖fderiv ℝ Q x - fderiv ℝ Q y‖ ≤ η * ‖x - y‖) →
        ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ closedBall (0 : ℂ) 1,
          ‖fderiv ℝ (beltramiDisc Q ξ) z - fderiv ℝ (beltramiDisc Q ξ') z -
            (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖) ∧
      ∀ {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        (Q : P → F → F →L[ℝ] F) (p₀ : P) (ξ₀ : F) (n : ℕ), n ≠ 0 → ‖ξ₀‖ < 1 →
        (∀ᶠ p in 𝓝 p₀, ∀ x ∈ closedBall (0 : F) 4, ContDiffAt ℝ (n + 2) (uncurry Q) (p, x)) →
        (∀ᶠ p in 𝓝 p₀, Q p 0 = 0 ∧ (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ (Q p) x‖ ≤ η) ∧
          ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
            ‖fderiv ℝ (Q p) x - fderiv ℝ (Q p) y‖ ≤ η * ‖x - y‖) →
        ∃ Ψ : P × F → HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F ×
            HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (ℂ →L[ℝ] F),
          ContDiffAt ℝ n Ψ (p₀, ξ₀) ∧ ∀ q : P × F, ∀ z : closedBall (0 : ℂ) 1,
            (Ψ q).1 z = beltramiDisc (Q q.1) q.2 z ∧
              (Ψ q).2 z = fderiv ℝ (beltramiDisc (Q q.1) q.2) z := by
  unfold beltramiDisc
  set D := ‖derivOp F‖
  set X := ‖cutoffHolder‖
  have hD : 0 ≤ D := (derivOp F).opNorm_nonneg
  have hX : 0 ≤ X := norm_nonneg _
  have hη := (smallness_pos (F := F)).le
  refine ⟨smallness F, smallness_pos, 1 + 40 * D * X * (2 * smallness F + 1), by positivity,
    fun Q hQ0 hd h1 h2 ↦ ?_,
    fun ξ hξ w ↦ discMap_discSource_zero norm_wirtingerAtOne_le hξ w,
    fun Q Q' hQ0 hQ0' hd hd' h1 h1' h2 h2' ξ ξ' ε hξ hξ' hε0 hε1 z hz ↦ ?_,
    fun Q hQ0 hd h1 h2 ξ ξ' hξ hξ' z hz ↦
      norm_fderiv_discMap_discSource_sub_sub_le norm_wirtingerAtOne_le hξ hξ' ⟨hQ0, hd, h1, h2⟩ hz,
    fun {P} _ _ _ Q p₀ ξ₀ n hn hξ₀ hQs hQ ↦ ?_⟩
  · have hQ : SmallCoeff F Q := ⟨hQ0, hd, h1, h2⟩
    refine ⟨fun ξ hξ ↦ ?_, fun hQI ξ hξ c hc w ↦ ?_⟩
    · obtain ⟨hC, h0, h1', hb, heq⟩ := discSource_props norm_wirtingerAtOne_le hξ hQ
      refine ⟨hC, h0, h1', hb, fun z hz ↦ ?_⟩
      rw [conjWirtingerDeriv_discMap ξ (differentiableAt_cauchyTransform _ z), heq z hz,
        wirtingerAtOne_apply, wirtingerDeriv_eq_complexLinearPart]
    · rw [discSource_smul hξ hQ hQI hc]
      exact discMap_rotSource hc ξ (discSource_apply_zero norm_wirtingerAtOne_le hξ hQ) w
  · have hQ : SmallCoeff F Q := ⟨hQ0, hd, h1, h2⟩
    have hQ' : SmallCoeff F Q' := ⟨hQ0', hd', h1', h2'⟩
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hε0 0 (mem_closedBall_self (by norm_num)))
    have hs := norm_discSource_sub_discSource_le norm_wirtingerAtOne_le hξ hξ' hQ hQ' hε0 hε1
    obtain ⟨hv, hdv⟩ := norm_discMap_sub_discMap_le_and_norm_fderiv_sub_le ξ ξ'
      (discSource (wirtingerAtOne F) Q ξ) (discSource (wirtingerAtOne F) Q' ξ') hz
    -- `‖ξ - ξ'‖ + 2 D ‖h - h'‖ ≤ ‖ξ - ξ'‖ + 4 D X (20 η ‖ξ - ξ'‖ + 10 ε) ≤ C (‖ξ - ξ'‖ + ε)`.
    have hb : ‖ξ - ξ'‖ + 2 * D * ‖discSource (wirtingerAtOne F) Q ξ -
        discSource (wirtingerAtOne F) Q' ξ'‖ ≤
          (1 + 40 * D * X * (2 * smallness F + 1)) * (‖ξ - ξ'‖ + ε) := by
      have hDX : 0 ≤ D * X := mul_nonneg hD hX
      have hs' := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * D)
      nlinarith [norm_nonneg (ξ - ξ'), mul_nonneg hDX hε, mul_nonneg hDX (norm_nonneg (ξ - ξ')),
        mul_nonneg (mul_nonneg hDX hη) hε]
    exact ⟨hv.trans hb, hdv.trans hb⟩
  · refine exists_contDiffAt_discMap_discSource
      (contDiffAt_discSource norm_wirtingerAtOne_le hn hξ₀ hQs ?_)
    filter_upwards [hQs, hQ] with p hps hp
    have hcomp : (uncurry Q ∘ fun x ↦ (p, x)) = Q p := rfl
    exact ⟨hp.1, fun x hx ↦ hcomp ▸ ((hps x hx).differentiableAt (by simp)).comp x
      ((differentiableAt_const p).prodMk differentiableAt_id), hp.2.1, hp.2.2⟩

end FiniteDim

end BeltramiDisc

end TauCeti
