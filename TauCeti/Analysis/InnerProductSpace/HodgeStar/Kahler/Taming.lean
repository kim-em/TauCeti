/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.ComplexLineCone
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Topology.MetricSpace.HausdorffDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# Mass control of approximately positive fields by a taming form

Let $`\xi` be a field of two-vectors on a measure space $`X`, for instance the density of a current
of degree two on a four-manifold, and let $`J(x)` be an almost complex structure at each point, not
necessarily orthogonal, with $`\|J x v\| \le K \|v\|`. If a two-form $`\Omega` tames every $`J(x)`,
$`\Omega(v, J(v)) \ge c_0 \|v\|^2`, and is bounded by $`B`, then the pointwise estimate
{name}`TauCeti.AlmostComplexStructure.mul_norm_le_mul_inner_add_mul_infDist_complexLineCone`
integrates to

$`c_0 \int \|\xi\| \le K \int \langle \Omega, \xi \rangle + (K B + c_0) \int \operatorname{dist}(\xi, \operatorname{cone}(J))`

({forward}`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`):
the total norm is controlled by the pairing with $`\Omega` and the integrated distance to the cone
of complex lines of $`J`, its cone of positive $`(1,1)` two-vectors. For an orthogonal $`J`, this is
the cone of positive $`(1,1)`-forms and $`K = 1`.

*The Kähler form.* For a fixed orthogonal $`J` on a four-dimensional space, the Kähler two-vector
$`\omega` tames $`J` with $`c_0 = 1` and has norm $`\sqrt{2}`, so

$`\int \|\xi\| \le \int \langle \omega, \xi \rangle + (\sqrt{2} + 1) \int \operatorname{dist}(\xi, \operatorname{positiveCone})`

({forward (full := TauCeti.AlmostComplexStructure.integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist)}`integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist`,
in the namespace {name}`TauCeti.AlmostComplexStructure`), and, since the distance to the cone is at
most the norm, the pairing with $`\omega` is almost nonnegative,
$`-\left(\sqrt{2} \int \operatorname{dist}(\xi, \operatorname{positiveCone})\right) \le \int \langle \omega, \xi \rangle`
({forward}`TauCeti.AlmostComplexStructure.neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm`).
Hence if that pairing is at most $`-a < 0` while the integrated distance is at most $`K / \sqrt{r}`,
then $`r \le 2 K^2 / a^2`
({forward}`TauCeti.AlmostComplexStructure.le_two_mul_sq_div_sq_of_integral_infDist_le`). The
integrability of the distance to the cone used here holds along any integrable field and for any set
containing $`0` ({name}`MeasureTheory.Integrable.infDist_of_zero_mem`).

In Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic curve, the dilated
curvature currents are approximately positive for the normal linearization $`J_N` of the almost
complex structure along the curve, which is in general not orthogonal for the fixed rescaled metric,
and their pairing with a taming form $`\Omega = k \pi^* \omega_C + d\lambda` of $`J_N`
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Taming")}`TauCeti.exists_forall_div_two_mul_norm_sq_le_normalLinearization`)
is a topological quantity, $`k m \operatorname{area}(C)` for a current of transverse flux $`m`. Its
product-chart form is
{name (scope := "TauCeti.Analysis.Calculus.DifferentialForm.SliceMoment")}`TauCeti.integral_wedge_smul_compContinuousLinearMap_fst_add_extDeriv`,
and its global form over a σ-compact preconnected surface with trivial normal line is
{name (scope := "TauCeti.Geometry.Manifold.DeRham.Integration.FiberFlux")}`TauCeti.integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ`.
The cone defect is bounded by a small error plus a small multiple of the mass itself. A second
theorem absorbs that multiple: if
$`\int \operatorname{dist}(\xi, \operatorname{cone}(J)) \le \varepsilon + \delta \int \|\xi\|` with
$`(K B + c_0) \delta < c_0` and $`K B + c_0 \ge 0`, then

$`\int \|\xi\| \le (K \int \langle \Omega, \xi \rangle + (K B + c_0) \varepsilon) / (c_0 - (K B + c_0) \delta)`

({forward}`TauCeti.AlmostComplexStructure.integral_norm_le_div_of_integral_infDist_le`).

*Changing the almost complex structure.* The taming form is a form for the limit structure $`J'`,
such as $`J_N`, while the cone defect is estimated for nearby structures $`J`, such as the normal
dilations $`J_a`. If $`\Omega` tames $`J'` with constant $`c_0`, $`\|\Omega\| \le B` and
$`\|J v - J' v\| \le \varepsilon \|v\|` with $`\varepsilon B \le c_0`, then $`\Omega` tames $`J`
with constant $`c_0 - \varepsilon B`, and

$`(c_0 - \varepsilon B) \int \operatorname{dist}(\xi, \operatorname{cone}(J')) \le c_0 \int \operatorname{dist}(\xi, \operatorname{cone}(J)) + \varepsilon B \int \|\xi\|`

({forward}`TauCeti.AlmostComplexStructure.sub_mul_mul_integral_infDist_complexLineCone_le`). When
$`\varepsilon` is small compared with $`c_0 / B` and $`c_0^2 / ((K B + c_0) B)`, this gives

$`\int \operatorname{dist}(\xi, \operatorname{cone}(J')) \le (1 + (2 B / c_0) \varepsilon) \int \operatorname{dist}(\xi, \operatorname{cone}(J)) + (2 B / c_0) \varepsilon \int \|\xi\|`,
$`(c_0 / 2) \int \|\xi\| \le K \int \langle \Omega, \xi \rangle + 2 (K B + c_0) \int \operatorname{dist}(\xi, \operatorname{cone}(J))`

({forward}`TauCeti.AlmostComplexStructure.integral_infDist_complexLineCone_le_add_mul_integral_norm`,
{name}`TauCeti.AlmostComplexStructure`.
{forward (full := TauCeti.AlmostComplexStructure.div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist)}`div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`),
the second by absorbing a small multiple of the mass. The constants depend only on $`c_0`, $`K` and
$`B`, so they are uniform along a family of structures $`J_i i` converging to $`J'` at a rate
$`\varepsilon i \to 0` along a filter: both estimates then hold eventually, for every $`\xi`
({name}`TauCeti.AlmostComplexStructure`.
{forward (full := TauCeti.AlmostComplexStructure.eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm)}`eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm`,
{name}`TauCeti.AlmostComplexStructure`.
{forward (full := TauCeti.AlmostComplexStructure.eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist)}`eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`).
For the normal dilations of an almost complex structure along a curve, with $`\varepsilon = O(a)`,
see {module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ConeDefect`.

*Currents given by two-forms.* A current of degree two with a density is a field $`T` of two-forms,
and its pairing with $`\Omega` is the integral of the top form $`T \land \Omega`, not of an inner
product. On an oriented four-dimensional space let $`\xi_T` be the two-vector representing $`T`,
$`T(u, w) = \langle \xi_T, u \wedge w \rangle`. On a positively oriented orthonormal basis $`b`,
$`(T \wedge \Omega)(b) = \langle \xi_\Omega, \star\xi_T \rangle`
({name}`Orientation.wedge_apply_orthonormalBasis_eq_inner`), so $`\star\xi_T` is the two-vector
density of the current $`\varphi \mapsto \int T \wedge \varphi`. The Hodge star is an isometry, so
the two estimates above, applied to $`\star\xi_T`, hold with the wedge pairing:

$`c_0 \int \|\xi_T\| \le K \int (T \wedge \Omega)(b) + (K B + c_0) \int \operatorname{dist}(\star\xi_T, \operatorname{cone}(J))`

({forward (full := TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar)}`mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar`,
in the namespace {name}`TauCeti.AlmostComplexStructure` like the other results here), and the
absorbed form
{forward (full := TauCeti.AlmostComplexStructure.integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le)}`integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le`.
These are the forms in which the integral of $`T \land \Omega` can be replaced by its topological
value $`k m \operatorname{area}(C)`. For a family $`T_i` whose pairing is at most $`P` and whose
cone defect is at most $`\varepsilon_i + \delta_i \int \|\xi_{T_i}\|` with
$`\varepsilon_i, \delta_i \to 0`, the absorbed form gives eventually
$`\int \|\xi_{T_i}\| \le 2 (K P + (K B + c_0)) / c_0`, a bound depending on the family only through
$`P`
({forward (full := TauCeti.AlmostComplexStructure.eventually_integral_norm_le_of_integral_infDist_hodgeStar_le)}`eventually_integral_norm_le_of_integral_infDist_hodgeStar_le`).
When $`J` has a positively oriented unitary frame, the Hodge star moreover preserves the cone of
positive $`(1,1)`-forms ({name}`TauCeti.AlmostComplexStructure.infDist_hodgeStar_positiveCone`), and
the cone defect may be read on $`\xi_T` itself, the representation in which the cone defect of the
cutoff current is estimated:

$`c_0 \int \|\xi_T\| \le \int (T \wedge \Omega)(b) + (B + c_0) \int \operatorname{dist}(\xi_T, \operatorname{positiveCone})`

({forward}`TauCeti.AlmostComplexStructure.mul_integral_norm_le_integral_wedge_add_mul_integral_infDist`),
with the absorbed form
{forward}`TauCeti.AlmostComplexStructure.integral_norm_le_integral_wedge_add_mul_div_of_integral_infDist_le`.

The norm here is the inner product norm of two-vectors, which bounds the mass norm of the
corresponding current up to a constant depending only on the dimension. The pointwise mass of a
current is the mass norm of its two-vector density (here $`\star\xi_T`, which has the same inner
product norm as $`\xi_T`), the norm dual to the comass of forms. On an $`n`-dimensional space the
comass is at most the inner product norm
({name (scope := "TauCeti.Analysis.InnerProductSpace.Comass")}`ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self`)
and at least $`1 / \sqrt{\binom{n}{2}}` times it
({name (scope := "TauCeti.Analysis.InnerProductSpace.Comass")}`ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le`),
so dually the mass norm lies between the inner product norm and $`\sqrt{\binom{n}{2}}` times it.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory Metric Module exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : X → AlmostComplexStructure V} {c₀ K B : ℝ}

section TwoVector

variable {Ω ξ : X → ⋀[ℝ]^2 V}

/-- *Mass control by a taming form and the cone defect.* If, almost everywhere, $`\Omega x` tames
the almost complex structure $`J(x)` with constant $`c_0 \ge 0`, $`\|J x v\| \le K \|v\|` and
$`\|\Omega x\| \le B`, then a field {lean}`ξ` of two-vectors satisfies

$`c_0 \int \|\xi\| \le K \int \langle \Omega, \xi \rangle + (K B + c_0) \int \operatorname{dist}(\xi, \operatorname{cone}(J))`,

where $`\operatorname{cone}(J(x))` is the cone of complex lines of $`J(x)`. No orthogonality of
$`J(x)` is needed. -/
theorem mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist (hc₀ : 0 ≤ c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J x v]⟫)
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖) (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) (hP : Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ * ∫ x, ‖ξ x‖ ∂μ ≤ K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ +
      (K * B + c₀) * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hP.const_mul _) (hD.const_mul _)]
  refine integral_mono_ae (hξ.const_mul _) ((hP.const_mul _).add (hD.const_mul _)) ?_
  filter_upwards [hΩ, hK, hB] with x hΩx hKx hBx
  exact mul_norm_le_mul_inner_add_mul_infDist_complexLineCone hc₀ hΩx hKx hBx (ξ x)

/-- *Absorption of a small multiple of the mass.* Under the hypotheses of
{name}`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`,
with $`K B + c_0 \ge 0`, suppose the cone defect is at most {lean}`ε` plus a small multiple
{lean}`δ` of the total norm,
$`\int \operatorname{dist}(\xi, \operatorname{cone}(J)) \le \varepsilon + \delta \int \|\xi\|`,
where $`(K B + c_0) \delta < c_0`. Then

$`\int \|\xi\| \le (K \int \langle \Omega, \xi \rangle + (K B + c_0) \varepsilon) / (c_0 - (K B + c_0) \delta)`.
-/
theorem integral_norm_le_div_of_integral_infDist_le (hc₀ : 0 ≤ c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J x v]⟫)
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖) (hA : 0 ≤ K * B + c₀) (hB : ∀ᵐ x ∂μ, ‖Ω x‖ ≤ B)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) (hP : Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    {ε δ : ℝ}
    (hDle : ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε + δ * ∫ x, ‖ξ x‖ ∂μ)
    (hδ : (K * B + c₀) * δ < c₀) :
    ∫ x, ‖ξ x‖ ∂μ ≤ (K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ + (K * B + c₀) * ε) / (c₀ - (K * B + c₀) * δ) := by
  have h := mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist hc₀ hΩ hK hB hξ hP hD
  have h' := mul_le_mul_of_nonneg_left hDle hA
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-! ### Changing the almost complex structure -/

section Change

variable {J' : X → AlmostComplexStructure V} {ε : ℝ}

/-- *The cone defect for a tamed almost complex structure through that of a nearby one.* Let
$`\Omega x` tame $`J'(x)` with constant {lean}`c₀`, $`\Omega(x)(v, J'(x, v)) \ge c_0 \|v\|^2`, with
$`\|\Omega x\| \le B`, and let $`J(x)` be almost complex structures with
$`\|J x v - J' x v\| \le \varepsilon \|v\|`, $`\varepsilon \ge 0` and $`\varepsilon B \le c_0`. Then

$`(c_0 - \varepsilon B) \int \operatorname{dist}(\xi, \operatorname{cone}(J')) \le c_0 \int \operatorname{dist}(\xi, \operatorname{cone}(J)) + \varepsilon B \int \|\xi\|`.

Here {lean}`Ω` tames the structures $`J(x)` with constant $`c_0 - \varepsilon B`
({name}`TauCeti.AlmostComplexStructure.sub_mul_mul_norm_sq_le_inner_ιMulti`), and the cone defect
moves by {name}`TauCeti.AlmostComplexStructure.mul_integral_infDist_complexLineCone_le`. -/
theorem sub_mul_mul_integral_infDist_complexLineCone_le
    (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫) (hB : ∀ x, ‖Ω x‖ ≤ B)
    (hε₀ : 0 ≤ ε) (hε : ∀ x v, ‖J x v - J' x v‖ ≤ ε * ‖v‖) (hc : ε * B ≤ c₀)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) :
    (c₀ - ε * B) * ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      c₀ * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
        ε * B * ∫ x, ‖ξ x‖ ∂μ := by
  have h := mul_integral_infDist_complexLineCone_le (J := J) (J' := J') (sub_nonneg.2 hc)
    (fun x ↦ sub_mul_mul_norm_sq_le_inner_ιMulti (hΩ x) (hB x) (hε x)) hB hε₀
    (fun x v ↦ norm_sub_rev (J' x v) (J x v) ▸ hε x v) hD hξ
  rwa [sub_add_cancel] at h

/-- *The cone defect for a tamed almost complex structure, up to $`1 + O(\varepsilon)` and
$`O(\varepsilon)` times the mass.* Let $`\Omega x` tame $`J'(x)` with constant $`c_0 > 0`, with
$`\|\Omega x\| \le B` and $`B \ge 0`, and let $`J(x)` be almost complex structures with
$`\|J x v - J' x v\| \le \varepsilon \|v\|`, $`\varepsilon \ge 0` and $`\varepsilon B \le c_0 / 2`.
Then

$`\int \operatorname{dist}(\xi, \operatorname{cone}(J')) \le (1 + (2 B / c_0) \varepsilon) \int \operatorname{dist}(\xi, \operatorname{cone}(J)) + (2 B / c_0) \varepsilon \int \|\xi\|`.
-/
theorem integral_infDist_complexLineCone_le_add_mul_integral_norm (hc₀ : 0 < c₀) (hB₀ : 0 ≤ B)
    (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫) (hB : ∀ x, ‖Ω x‖ ≤ B)
    (hε₀ : 0 ≤ ε) (hε : ∀ x v, ‖J x v - J' x v‖ ≤ ε * ‖v‖) (hc : ε * B ≤ c₀ / 2)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) :
    ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      (1 + 2 * B / c₀ * ε) * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
        2 * B / c₀ * ε * ∫ x, ‖ξ x‖ ∂μ := by
  have h := sub_mul_mul_integral_infDist_complexLineCone_le hΩ hB hε₀ hε (by linarith) hD hξ
  set D := ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ
  set D' := ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ
  set M := ∫ x, ‖ξ x‖ ∂μ
  have hD'₀ : 0 ≤ D' := integral_nonneg fun _ ↦ infDist_nonneg
  have hM₀ : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hεB : 0 ≤ ε * B := mul_nonneg hε₀ hB₀
  -- From `(c₀ - ε B) D' ≤ c₀ D + ε B M`: `c₀ D' ≤ c₀ D + ε B (D' + M)` and `D' ≤ 2 D + M`,
  -- so `c₀ D' ≤ c₀ D + 2 ε B (D + M)`.
  have hD'le : D' ≤ 2 * D + M := by
    nlinarith [mul_le_mul_of_nonneg_right (show c₀ / 2 ≤ c₀ - ε * B by linarith) hD'₀]
  rw [show (1 + 2 * B / c₀ * ε) * D + 2 * B / c₀ * ε * M =
      (c₀ * D + 2 * (ε * B) * (D + M)) / c₀ by field_simp; ring, le_div_iff₀ hc₀]
  nlinarith [mul_le_mul_of_nonneg_left hD'le hεB]

/-- *Mass control through the cone defect of a nearby almost complex structure.* Let $`\Omega x`
tame $`J'(x)` with constant $`c_0 > 0`, with $`\|J' x v\| \le K \|v\|`, $`\|\Omega x\| \le B` and
$`K B + c_0 \ge 0`, and let $`J(x)` be almost complex structures with
$`\|J x v - J' x v\| \le \varepsilon \|v\|`, where $`\varepsilon \ge 0` is small:
$`\varepsilon B \le c_0 / 2` and $`4 (K B + c_0) \varepsilon B \le c_0^2`. Then a field {lean}`ξ` of
two-vectors satisfies

$`(c_0 / 2) \int \|\xi\| \le K \int \langle \Omega, \xi \rangle + 2 (K B + c_0) \int \operatorname{dist}(\xi, \operatorname{cone}(J))`.

The taming form is one for {lean}`J'`, while the cone defect is that for {lean}`J`. The proof
inserts {name}`TauCeti.AlmostComplexStructure.sub_mul_mul_integral_infDist_complexLineCone_le` into
the absorbed mass control for {lean}`J'`,
{name}`TauCeti.AlmostComplexStructure.integral_norm_le_div_of_integral_infDist_le`.
-/
theorem div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist (hc₀ : 0 < c₀)
    (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hK : ∀ x v, ‖J' x v‖ ≤ K * ‖v‖) (hA : 0 ≤ K * B + c₀) (hB : ∀ x, ‖Ω x‖ ≤ B)
    (hε₀ : 0 ≤ ε) (hε : ∀ x v, ‖J x v - J' x v‖ ≤ ε * ‖v‖) (hc : ε * B ≤ c₀ / 2)
    (hc' : 4 * (K * B + c₀) * (ε * B) ≤ c₀ ^ 2)
    (hξ : Integrable (fun x ↦ ‖ξ x‖) μ) (hP : Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ)
    (hD : Integrable (fun x ↦ infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    (hD' : Integrable (fun x ↦ infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ / 2 * ∫ x, ‖ξ x‖ ∂μ ≤ K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ +
      2 * (K * B + c₀) * ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  have hcone := sub_mul_mul_integral_infDist_complexLineCone_le hΩ hB hε₀ hε (by linarith) hD hξ
  set D := ∫ x, infDist (ξ x) ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ
  set D' := ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ
  set M := ∫ x, ‖ξ x‖ ∂μ
  have hD'₀ : 0 ≤ D' := integral_nonneg fun _ ↦ infDist_nonneg
  have hM₀ : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  -- From `(c₀ - ε B) D' ≤ c₀ D + ε B M` and `c₀ - ε B ≥ c₀ / 2`: `D' ≤ 2 D + (2 ε B / c₀) M`.
  have hD'le : D' ≤ 2 * D + 2 * (ε * B) / c₀ * M := by
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hc₀]
    nlinarith [mul_le_mul_of_nonneg_right (show c₀ / 2 ≤ c₀ - ε * B by linarith) hD'₀]
  -- The absorbed multiple of the mass is small: `(K B + c₀) (2 ε B / c₀) ≤ c₀ / 2`.
  have hδ : (K * B + c₀) * (2 * (ε * B) / c₀) ≤ c₀ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hc₀]
    nlinarith
  have h := integral_norm_le_div_of_integral_infDist_le hc₀.le (ae_of_all _ hΩ) (ae_of_all _ hK)
    hA (ae_of_all _ hB) hξ hP hD' hD'le (by linarith)
  -- Clear the denominator, which is at least `c₀ / 2`.
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith [mul_le_mul_of_nonneg_right (show c₀ / 2 ≤ c₀ - (K * B + c₀) * (2 * (ε * B) / c₀) by
    linarith) hM₀]

section Eventually

open Filter Topology

variable {ι : Type*} {l : Filter ι} {Jᵢ : ι → X → AlmostComplexStructure V} {ε : ι → ℝ}

/-- *The cone defect for a tamed almost complex structure along converging structures.* Let
$`\Omega x` tame $`J'(x)` with constant $`c_0 > 0`, with $`\|\Omega x\| \le B` and $`B \ge 0`, and
let $`J_i i x` be almost complex structures, indexed along a filter {lean}`l`, with eventually
$`0 \le \varepsilon i` and $`\|J_i i x v - J' x v\| \le \varepsilon i \|v\|`, where
$`\varepsilon i \to 0`. Then eventually, for every field $`\xi`,

$`\int \operatorname{dist}(\xi, \operatorname{cone}(J')) \le (1 + (2 B / c_0) \varepsilon(i)) \int \operatorname{dist}(\xi, \operatorname{cone}(J_i(i))) + (2 B / c_0) \varepsilon(i) \int \|\xi\|`.

Applied to $`\varepsilon a = C |a|` along $`\mathcal{N}[\ne] 0`, this is a $`1 + O(a)`, $`O(a)`
estimate. -/
theorem eventually_integral_infDist_complexLineCone_le_add_mul_integral_norm (hc₀ : 0 < c₀)
    (hB₀ : 0 ≤ B) (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hB : ∀ x, ‖Ω x‖ ≤ B) (hε : Tendsto ε l (𝓝 0)) (hε₀ : ∀ᶠ i in l, 0 ≤ ε i)
    (hJ : ∀ᶠ i in l, ∀ x v, ‖Jᵢ i x v - J' x v‖ ≤ ε i * ‖v‖) :
    ∀ᶠ i in l, ∀ ξ : X → ⋀[ℝ]^2 V,
      Integrable (fun x ↦ infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ ‖ξ x‖) μ →
      ∫ x, infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
        (1 + 2 * B / c₀ * ε i) *
            ∫ x, infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ +
          2 * B / c₀ * ε i * ∫ x, ‖ξ x‖ ∂μ := by
  have hεB : Tendsto (fun i ↦ ε i * B) l (𝓝 0) := by simpa using hε.mul_const B
  filter_upwards [hε₀, hJ, hεB.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2))]
    with i hε₀i hJi hεi ξ hD hξ
  exact integral_infDist_complexLineCone_le_add_mul_integral_norm hc₀ hB₀ hΩ hB hε₀i hJi hεi hD hξ

/-- *Mass control through the cone defect of converging almost complex structures.* Let $`\Omega x`
tame $`J'(x)` with constant $`c_0 > 0`, with $`\|J' x v\| \le K \|v\|`, $`\|\Omega x\| \le B` and
$`K B + c_0 \ge 0`, and let $`J_i i x` be almost complex structures, indexed along a filter
{lean}`l`, with eventually $`0 \le \varepsilon i` and
$`\|J_i i x v - J' x v\| \le \varepsilon i \|v\|`, where $`\varepsilon i \to 0`. Then eventually,
for every field $`\xi`,

$`(c_0 / 2) \int \|\xi\| \le K \int \langle \Omega, \xi \rangle + 2 (K B + c_0) \int \operatorname{dist}(\xi, \operatorname{cone}(J_i(i)))`.
-/
theorem eventually_div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (hc₀ : 0 < c₀) (hΩ : ∀ x v, c₀ * ‖v‖ ^ 2 ≤ ⟪Ω x, ιMulti ℝ 2 ![v, J' x v]⟫)
    (hK : ∀ x v, ‖J' x v‖ ≤ K * ‖v‖) (hA : 0 ≤ K * B + c₀) (hB : ∀ x, ‖Ω x‖ ≤ B)
    (hε : Tendsto ε l (𝓝 0)) (hε₀ : ∀ᶠ i in l, 0 ≤ ε i)
    (hJ : ∀ᶠ i in l, ∀ x v, ‖Jᵢ i x v - J' x v‖ ≤ ε i * ‖v‖) :
    ∀ᶠ i in l, ∀ ξ : X → ⋀[ℝ]^2 V, Integrable (fun x ↦ ‖ξ x‖) μ →
      Integrable (fun x ↦ ⟪Ω x, ξ x⟫) μ →
      Integrable (fun x ↦ infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      Integrable (fun x ↦ infDist (ξ x) ((J' x).complexLineCone : Set (⋀[ℝ]^2 V))) μ →
      c₀ / 2 * ∫ x, ‖ξ x‖ ∂μ ≤ K * ∫ x, ⟪Ω x, ξ x⟫ ∂μ +
        2 * (K * B + c₀) * ∫ x, infDist (ξ x) ((Jᵢ i x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  have hεB : Tendsto (fun i ↦ ε i * B) l (𝓝 0) := by simpa using hε.mul_const B
  have hεB' : Tendsto (fun i ↦ 4 * (K * B + c₀) * (ε i * B)) l (𝓝 0) := by
    simpa using hεB.const_mul (4 * (K * B + c₀))
  filter_upwards [hε₀, hJ, hεB.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 2)),
    hεB'.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ ^ 2))]
    with i hε₀i hJi hεi hε'i ξ hξ hP hD hD'
  exact div_two_mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist hc₀ hΩ hK hA hB
    hε₀i hJi hεi hε'i hξ hP hD hD'

end Eventually

end Change

end TwoVector

/-! ### The Kähler form as taming form -/

section KahlerForm

variable {ξ : X → ⋀[ℝ]^2 V} [Fact (finrank ℝ V = 4)]

/-- *Mass control by the Kähler form.* For an orthogonal almost complex structure {lean}`J₀` on a
four-dimensional space, the Kähler two-vector $`\omega` tames {lean}`J₀` with constant one,
$`\omega(v, J_0(v)) = \|v\|^2`, and has norm $`\sqrt{2}`, so an integrable field {lean}`ξ` of
two-vectors satisfies

$`\int \|\xi\| \le \int \langle \omega, \xi \rangle + (\sqrt{2} + 1) \int \operatorname{dist}(\xi, \operatorname{positiveCone})`.

This is the taming estimate
{name}`TauCeti.AlmostComplexStructure.mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist`
for $`\Omega = \omega`, with the cone of complex lines of {lean}`J₀` identified with its positive
cone. -/
theorem integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist
    {J₀ : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) (hξ : Integrable ξ μ) :
    ∫ x, ‖ξ x‖ ∂μ ≤ ∫ x, ⟪J₀.kahlerForm, ξ x⟫ ∂μ +
      (√2 + 1) * ∫ x, infDist (ξ x) (J₀.positiveCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  have hω : ‖J₀.kahlerForm‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_kahlerForm_sq_eq_two hJ]
  have h := mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (J := fun _ ↦ J₀) (Ω := fun _ ↦ J₀.kahlerForm) (c₀ := 1) (K := 1) (B := √2) zero_le_one
    (ae_of_all _ fun _ v ↦ by
      rw [one_mul, inner_kahlerForm_ιMulti hJ, hJ, real_inner_self_eq_norm_sq])
    (ae_of_all _ fun _ v ↦ by simp [norm_apply hJ]) (ae_of_all _ fun _ ↦ hω.le) hξ.norm
    (by simpa using (innerSL ℝ J₀.kahlerForm).integrable_comp hξ)
    (by simpa only [complexLineCone_eq_positiveCone hJ] using
      hξ.infDist_of_zero_mem (zero_mem J₀.positiveCone))
  simpa only [one_mul, complexLineCone_eq_positiveCone hJ] using h

/-- *The pairing with the Kähler form is almost nonnegative.* For an orthogonal almost complex
structure {lean}`J₀` on a four-dimensional space and an integrable field {lean}`ξ` of two-vectors,
the pairing with the Kähler two-vector $`\omega` is bounded below by the integrated distance to the
positive cone:

$`-\left(\sqrt{2} \int \operatorname{dist}(\xi, \operatorname{positiveCone})\right) \le \int \langle \omega, \xi \rangle`.
-/
theorem neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm
    {J₀ : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) (hξ : Integrable ξ μ) :
    -(√2 * ∫ x, infDist (ξ x) (J₀.positiveCone : Set (⋀[ℝ]^2 V)) ∂μ) ≤
      ∫ x, ⟪J₀.kahlerForm, ξ x⟫ ∂μ := by
  -- The distance to the cone is at most the norm, so it absorbs the `+ 1` of the mass bound.
  have hD := integral_mono (hξ.infDist_of_zero_mem (zero_mem J₀.positiveCone)) hξ.norm
    fun x ↦ infDist_le_norm_of_zero_mem (zero_mem J₀.positiveCone) (ξ x)
  linarith [integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist hJ hξ]

/-- *No large parameters for negative pairing.* Let {lean}`J₀` be orthogonal and let {lean}`ξ` be an
integrable field of two-vectors whose integrated distance to the positive cone is at most
$`K / \sqrt{r}`. If the pairing of {lean}`ξ` with the Kähler two-vector is at most $`-a` with
$`a > 0`, then $`r \le 2 K^2 / a^2`. -/
theorem le_two_mul_sq_div_sq_of_integral_infDist_le {J₀ : AlmostComplexStructure V} {r a : ℝ}
    (hJ : ∀ v w, ⟪J₀ v, J₀ w⟫ = ⟪v, w⟫) (hξ : Integrable ξ μ) (hr : 0 < r) (ha : 0 < a)
    (hD : ∫ x, infDist (ξ x) (J₀.positiveCone : Set (⋀[ℝ]^2 V)) ∂μ ≤ K / √r)
    (harea : ∫ x, ⟪J₀.kahlerForm, ξ x⟫ ∂μ ≤ -a) :
    r ≤ 2 * K ^ 2 / a ^ 2 := by
  have h := neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm hJ hξ
  have hq : 0 < √r := Real.sqrt_pos.2 hr
  -- From `-(√2 K) / √r ≤ -a`: `a √r ≤ √2 K`, and squaring gives `a² r ≤ 2 K²`.
  have hle : a * √r ≤ √2 * K :=
    (le_div_iff₀ hq).1 (by rw [mul_div_assoc]; nlinarith [Real.sqrt_nonneg 2])
  have hsq : (a * √r) ^ 2 ≤ (√2 * K) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le hq.le) hle 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt zero_le_two] at hsq
  rw [le_div_iff₀ (by positivity)]
  linarith

end KahlerForm

/-! ### Currents given by fields of two-forms -/

section Form

variable [Fact (finrank ℝ V = 4)] {o : Orientation ℝ V (Fin 4)} (hkl : 2 + 2 = finrank ℝ V)
  {b : OrthonormalBasis (Fin 4) ℝ V} (hb : b.toBasis.orientation = o)
  {T Ω : X → V [⋀^Fin 2]→L[ℝ] ℝ}

include hkl hb in
/-- The two-vector of $`\Omega` pairs with $`\star\xi_T` to $`(T \land \Omega)(b)`. -/
private theorem inner_hodgeStar_eq_wedge (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ⟪(alternatingFormEquiv V 2).symm β, o.hodgeStar hkl ((alternatingFormEquiv V 2).symm α)⟫ =
      α.wedge β b :=
  (o.wedge_apply_orthonormalBasis_eq_inner even_two hkl b hb α β).symm

omit [Fact (finrank ℝ V = 4)] in
/-- A field of two-forms that tames {lean}`J` almost everywhere, read on two-vectors. -/
private theorem ae_le_inner_ιMulti (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v]) :
    ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪(alternatingFormEquiv V 2).symm (Ω x), ιMulti ℝ 2 ![v, J x v]⟫ :=
  hΩ.mono fun _ hx v ↦ by rw [inner_alternatingFormEquiv_symm_ιMulti]; exact hx v

include hkl hb in
/-- *Mass control of a field of two-forms by its wedge pairing with a taming form.* Let {lean}`T`
and {lean}`Ω` be fields of two-forms on an oriented four-dimensional real inner product space, and
write $`\xi_T` for the two-vector representing {lean}`T`,
$`T(u, w) = \langle \xi_T, u \wedge w \rangle`, so that $`\star\xi_T` is the two-vector density of
the current $`\varphi \mapsto \int T \wedge \varphi`. Suppose that, almost everywhere, $`\Omega x`
tames the almost complex structure $`J(x)` with constant $`c_0 \ge 0`, $`\|J x v\| \le K \|v\|`, and
the two-vector representing $`\Omega x` has norm at most {lean}`B`. Then, for a positively oriented
orthonormal basis {lean}`b`,

$`c_0 \int \|\xi_T\| \le K \int (T \wedge \Omega)(b) + (K B + c_0) \int \operatorname{dist}(\star\xi_T, \operatorname{cone}(J))`,

where $`\operatorname{cone}(J(x))` is the cone of complex lines of $`J(x)`. No orthogonality of
$`J(x)` is needed. -/
theorem mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar (hc₀ : 0 ≤ c₀)
    (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v]) (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
      ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤ K * ∫ x, (T x).wedge (Ω x) b ∂μ +
      (K * B + c₀) * ∫ x, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  -- Apply the two-vector estimate to `⋆ξ_T`, which pairs with the two-vector of `Ω` to `T ∧ Ω`.
  have h := mul_integral_norm_le_mul_integral_inner_add_mul_integral_infDist
    (ξ := fun x ↦ o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x))) hc₀
    (ae_le_inner_ιMulti hΩ) hK hB (by simpa only [o.norm_hodgeStar] using hT)
    (by simpa only [inner_hodgeStar_eq_wedge hkl hb] using hP) hD
  simpa only [o.norm_hodgeStar, inner_hodgeStar_eq_wedge hkl hb] using h

include hkl hb in
/-- *Absorption of a small multiple of the mass, for the wedge pairing.* Under the hypotheses of
{name}`mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar`, with
$`K B + c_0 \ge 0`, suppose the cone defect is at most {lean}`ε` plus a small multiple {lean}`δ` of
the total norm,
$`\int \operatorname{dist}(\star\xi_T, \operatorname{cone}(J)) \le \varepsilon + \delta \int \|\xi_T\|`,
where $`(K B + c_0) \delta < c_0`. Then

$`\int \|\xi_T\| \le (K \int (T \wedge \Omega)(b) + (K B + c_0) \varepsilon) / (c_0 - (K B + c_0) \delta)`.
-/
theorem integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le
    (hc₀ : 0 ≤ c₀) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v])
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖) (hA : 0 ≤ K * B + c₀)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
      ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ) {ε δ : ℝ}
    (hDle : ∫ x, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε + δ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ)
    (hδ : (K * B + c₀) * δ < c₀) :
    ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤
      (K * ∫ x, (T x).wedge (Ω x) b ∂μ + (K * B + c₀) * ε) / (c₀ - (K * B + c₀) * δ) := by
  -- Apply the two-vector absorption to `⋆ξ_T`, which pairs with the two-vector of `Ω` to `T ∧ Ω`.
  have h := integral_norm_le_div_of_integral_infDist_le
    (ξ := fun x ↦ o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x))) hc₀
    (ae_le_inner_ιMulti hΩ) hK hA hB (by simpa only [o.norm_hodgeStar] using hT)
    (by simpa only [inner_hodgeStar_eq_wedge hkl hb] using hP) hD
    (by simpa only [o.norm_hodgeStar] using hDle) hδ
  simpa only [o.norm_hodgeStar, inner_hodgeStar_eq_wedge hkl hb] using h

open Filter Topology in
include hkl hb in
/-- *Mass absorption along a family.* Under the hypotheses of
{name}`mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar`, with $`c_0 > 0`,
$`K \ge 0` and $`B \ge 0`, let $`T_i` be fields of two-forms, indexed along a filter, whose wedge
pairing with {lean}`Ω` is eventually at most {lean}`P`, and whose cone defect is eventually at most
$`\varepsilon_i + \delta_i \int \|\xi_{T_i}\|`, with $`\varepsilon_i \to 0` and $`\delta_i \to 0`.
Then eventually

$`\int \|\xi_{T_i}\| \le 2 (K P + (K B + c_0)) / c_0`.

The bound depends on the family only through {lean}`P`. -/
theorem eventually_integral_norm_le_of_integral_infDist_hodgeStar_le {ι : Type*} {l : Filter ι}
    {T : ι → X → V [⋀^Fin 2]→L[ℝ] ℝ} {ε δ : ι → ℝ} {P : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K)
    (hB₀ : 0 ≤ B) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v])
    (hK : ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : ∀ᶠ i in l, Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T i x)‖) μ)
    (hP : ∀ᶠ i in l, Integrable (fun x ↦ (T i x).wedge (Ω x) b) μ)
    (hPle : ∀ᶠ i in l, ∫ x, (T i x).wedge (Ω x) b ∂μ ≤ P)
    (hD : ∀ᶠ i in l, Integrable (fun x ↦ infDist (o.hodgeStar hkl
      ((alternatingFormEquiv V 2).symm (T i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 V))) μ)
    (hDle : ∀ᶠ i in l, ∫ x, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T i x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε i + δ i * ∫ x, ‖(alternatingFormEquiv V 2).symm (T i x)‖ ∂μ)
    (hε : Tendsto ε l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᶠ i in l, ∫ x, ‖(alternatingFormEquiv V 2).symm (T i x)‖ ∂μ ≤
      2 * (K * P + (K * B + c₀)) / c₀ := by
  have hA : 0 ≤ K * B + c₀ := by positivity
  -- Eventually `εᵢ ≤ 1` and the absorbed multiple `(K B + c₀) δᵢ` of the mass is at most `c₀ / 2`.
  have hδ' : ∀ᶠ i in l, (K * B + c₀) * δ i ≤ c₀ / 2 := by
    have h := hδ.const_mul (K * B + c₀)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hT, hP, hPle, hD, hDle, hδ', hε.eventually (ge_mem_nhds one_pos)]
    with i hTi hPi hPlei hDi hDlei hδi hεi
  have h := integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le hkl hb
    hc₀.le hΩ hK hA hB hTi hPi hDi hDlei (by linarith)
  set M := ∫ x, ‖(alternatingFormEquiv V 2).symm (T i x)‖ ∂μ
  have hM₀ : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  rw [le_div_iff₀ (by linarith)] at h
  rw [le_div_iff₀ hc₀]
  nlinarith [mul_le_mul_of_nonneg_left hPlei hK₀, mul_le_mul_of_nonneg_left hεi hA,
    mul_le_mul_of_nonneg_left hδi hM₀]

omit [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] in
/-- An almost complex structure with a unitary frame is orthogonal, so $`K = 1` bounds it. -/
private theorem ae_norm_apply_le_one_mul
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o) :
    ∀ᵐ x ∂μ, ∀ v, ‖J x v‖ ≤ 1 * ‖v‖ :=
  hJ.mono fun _ ⟨_, h₀, h₂, _⟩ v ↦
    (norm_apply (inner_apply_apply_of_orthonormalBasis h₀ h₂) v).trans_le (one_mul _).ge

include hkl in
/-- For an almost complex structure with a positively oriented unitary frame, the cone of complex
lines is the positive cone, and the Hodge star preserves the distance to it. -/
private theorem ae_infDist_hodgeStar_complexLineCone_eq
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o) :
    ∀ᵐ x ∂μ, infDist (o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (T x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 V)) =
      infDist ((alternatingFormEquiv V 2).symm (T x)) ((J x).positiveCone : Set (⋀[ℝ]^2 V)) := by
  filter_upwards [hJ] with x ⟨e, h₀, h₂, he⟩
  rw [complexLineCone_eq_positiveCone (inner_apply_apply_of_orthonormalBasis h₀ h₂)]
  exact infDist_hodgeStar_positiveCone h₀ h₂ hkl he _

include hkl hb in
/-- *Mass control of a field of two-forms by its wedge pairing with a taming form, for unitary
frames.* Let {lean}`T` and {lean}`Ω` be fields of two-forms on an oriented four-dimensional real
inner product space, and write $`\xi_T` for the two-vector representing {lean}`T`,
$`T(u, w) = \langle \xi_T, u \wedge w \rangle`. Suppose that, almost everywhere, $`J(x)` has a
positively oriented unitary frame, $`\Omega x` tames $`J(x)` with constant $`c_0 \ge 0` and the
two-vector representing $`\Omega x` has norm at most {lean}`B`. Then, for a positively oriented
orthonormal basis {lean}`b`,

$`c_0 \int \|\xi_T\| \le \int (T \wedge \Omega)(b) + (B + c_0) \int \operatorname{dist}(\xi_T, \operatorname{positiveCone})`.
-/
theorem mul_integral_norm_le_integral_wedge_add_mul_integral_infDist
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o)
    (hc₀ : 0 ≤ c₀) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v])
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist ((alternatingFormEquiv V 2).symm (T x))
      ((J x).positiveCone : Set (⋀[ℝ]^2 V))) μ) :
    c₀ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤ ∫ x, (T x).wedge (Ω x) b ∂μ +
      (B + c₀) * ∫ x, infDist ((alternatingFormEquiv V 2).symm (T x))
        ((J x).positiveCone : Set (⋀[ℝ]^2 V)) ∂μ := by
  have hdist := ae_infDist_hodgeStar_complexLineCone_eq hkl (T := T) hJ
  have h := mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar hkl hb hc₀
    hΩ (ae_norm_apply_le_one_mul hJ) hB hT hP (hD.congr (hdist.mono fun _ hx ↦ hx.symm))
  rwa [integral_congr_ae hdist, one_mul, one_mul] at h

include hkl hb in
/-- *Absorption of a small multiple of the mass, for the wedge pairing and unitary frames.* Under
the hypotheses of
{name}`TauCeti.AlmostComplexStructure.mul_integral_norm_le_integral_wedge_add_mul_integral_infDist`,
with $`0 \le B`, suppose the cone defect is at most {lean}`ε` plus a small multiple {lean}`δ` of the
total norm,
$`\int \operatorname{dist}(\xi_T, \operatorname{positiveCone}) \le \varepsilon + \delta \int \|\xi_T\|`,
where $`(B + c_0) \delta < c_0`. Then

$`\int \|\xi_T\| \le (\int (T \wedge \Omega)(b) + (B + c_0) \varepsilon) / (c_0 - (B + c_0) \delta)`.
-/
theorem integral_norm_le_integral_wedge_add_mul_div_of_integral_infDist_le
    (hJ : ∀ᵐ x ∂μ, ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      J x (e 0) = e 1 ∧ J x (e 2) = e 3 ∧ e.toBasis.orientation = o)
    (hc₀ : 0 ≤ c₀) (hΩ : ∀ᵐ x ∂μ, ∀ v, c₀ * ‖v‖ ^ 2 ≤ Ω x ![v, J x v]) (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖(alternatingFormEquiv V 2).symm (Ω x)‖ ≤ B)
    (hT : Integrable (fun x ↦ ‖(alternatingFormEquiv V 2).symm (T x)‖) μ)
    (hP : Integrable (fun x ↦ (T x).wedge (Ω x) b) μ)
    (hD : Integrable (fun x ↦ infDist ((alternatingFormEquiv V 2).symm (T x))
      ((J x).positiveCone : Set (⋀[ℝ]^2 V))) μ) {ε δ : ℝ}
    (hDle : ∫ x, infDist ((alternatingFormEquiv V 2).symm (T x))
        ((J x).positiveCone : Set (⋀[ℝ]^2 V)) ∂μ ≤
      ε + δ * ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ)
    (hδ : (B + c₀) * δ < c₀) :
    ∫ x, ‖(alternatingFormEquiv V 2).symm (T x)‖ ∂μ ≤
      (∫ x, (T x).wedge (Ω x) b ∂μ + (B + c₀) * ε) / (c₀ - (B + c₀) * δ) := by
  have hdist := ae_infDist_hodgeStar_complexLineCone_eq hkl (T := T) hJ
  have h := integral_norm_le_mul_integral_wedge_add_mul_div_of_integral_infDist_hodgeStar_le hkl hb
    hc₀ hΩ (ae_norm_apply_le_one_mul hJ) (by linarith) hB hT hP
    (hD.congr (hdist.mono fun _ hx ↦ hx.symm)) (by rwa [integral_congr_ae hdist])
    (by rwa [one_mul])
  simpa only [one_mul] using h

end Form

end TauCeti.AlmostComplexStructure
