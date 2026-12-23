/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The convective functional of a bounded field

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`. For
a bounded field $`a` and $`b \in L^2(E; E)`, the functional
{forward}`TauCeti.SolenoidalW1p.convectiveL` applied to $`\mu`, $`a` and $`b`, on
$`H^1_{\sigma}(E)`, is the weak form
$`v \mapsto -\int \langle b, (a \cdot \nabla) v \rangle` of $`\operatorname{div}(b \otimes a)`,
where $`(b \otimes a)_{jk} = b_j a_k`. If $`a` is solenoidal and $`b \in H^1_{\sigma}(E)`, then it
is $`v \mapsto \int \langle (a \cdot \nabla) b, v \rangle`, the weak form of
$`\mathbb{P} (a \cdot \nabla) b`. It is {name}`TauCeti.SolenoidalW1p.divergenceL` applied to the
matrix field $`b \otimes a`, so an equation whose convective term is transported by a bounded field
is a linear Stokes system of {name}`TauCeti.IsLinearStokesSolution` with a matrix force. This is the
case of Leray's regularized equations,
{name (scope := "TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Basic")}`TauCeti.SolenoidalW1p.lerayConvectiveL`.

## Main declarations

* {forward}`TauCeti.SolenoidalW1p.convectiveL`: the functional $`\operatorname{div}(b \otimes a)` on
  $`H^1_{\sigma}(E)`, bilinear in $`a \in L^{\infty}` and $`b \in L^2`, with norm at most
  $`\|a\|_{\infty} \|b\|_2` ({forward}`TauCeti.SolenoidalW1p.norm_convectiveL_apply_le`). If $`a`
  and $`b` also lie in $`L^4`, its norm is at most $`\|a\|_4 \|b\|_4`
  ({forward}`TauCeti.SolenoidalW1p.norm_convectiveL_apply_le_of_memLp`), a bound that does not see
  $`\|a\|_{\infty}`.
* {forward}`TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply`: for solenoidal $`a` and
  $`b \in H^1_{\sigma}(E)` it is the weak form of $`(a \cdot \nabla) b`, and
  {forward}`TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply_self` is the cancellation
  $`\int \langle (a \cdot \nabla) v, v \rangle = 0`.

The cancellation is the antisymmetry of the convective form for a bounded velocity,
{name}`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero_of_memLp_top`.

## References

* R. Temam, _Navier–Stokes Equations: Theory and Numerical Analysis_, AMS Chelsea, 2001,
  Chapter II, §1 (the trilinear form and its antisymmetry).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace SolenoidalW1p

variable (μ) in
/-- The *convective functional* of a bounded field $`a` acting on $`b \in L^2(E; E)`: the functional
$`v \mapsto -\int \langle b, (a \cdot \nabla) v \rangle` on $`H^1_{\sigma}(E)`
({forward}`TauCeti.SolenoidalW1p.convectiveL_apply_apply_apply`). It is the weak form of
$`\operatorname{div}(b \otimes a)`, where $`(b \otimes a)_{jk} = b_j a_k`
({forward}`TauCeti.SolenoidalW1p.convectiveL_apply_apply`). If $`a` is solenoidal and
$`b \in H^1_{\sigma}(E)`, it is the weak form of the convective term $`(a \cdot \nabla) b`
({forward}`TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply`). -/
def convectiveL : Lp E ∞ μ →L[ℝ] Lp E 2 μ →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  compL ℝ (Lp E 2 μ) (Lp (E →L[ℝ] E) 2 μ) (StrongDual ℝ (SolenoidalW1p E 2 μ)) (divergenceL μ) ∘L
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2).flip

/-- The convective functional of {lean}`a` on {lean}`b` is the divergence of the matrix field
$`b \otimes a`, with $`(b \otimes a)(x) = \operatorname{rankOne}(\mathbb{R}, b(x), a(x))`. -/
theorem convectiveL_apply_apply (a : Lp E ∞ μ) (b : Lp E 2 μ) :
    convectiveL μ a b =
      divergenceL μ ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2 b a) :=
  (rfl)

/-- The convective functional of {lean}`a` on {lean}`b` sends {lean}`v` to
$`-\int \langle b, (a \cdot \nabla) v \rangle`. -/
theorem convectiveL_apply_apply_apply (a : Lp E ∞ μ) (b : Lp E 2 μ) (v : SolenoidalW1p E 2 μ) :
    convectiveL μ a b v = -∫ x, ⟪b x, weakFDerivL E 2 μ v x (a x)⟫_ℝ ∂μ := by
  rw [convectiveL_apply_apply, divergenceL_apply_apply]
  have hT : ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2 b a : E → E →L[ℝ] E)
      =ᵐ[μ] fun x ↦ rankOne ℝ (b x) (a x) :=
    (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder b a
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hT] with x hx
  rw [hx, hilbertSchmidtInner_rankOne_left]

/-- The convective functional of {lean}`a` on {lean}`b` has norm at most $`\|a\|_{\infty} \|b\|_2`.
-/
theorem norm_convectiveL_apply_le (a : Lp E ∞ μ) (b : Lp E 2 μ) :
    ‖convectiveL μ a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The field `(a · ∇) v` lies in `L²`, with norm at most `‖∇v‖₂ ‖a‖_∞ ≤ ‖v‖ ‖a‖_∞`.
  set G := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ 2 ∞ 2 (weakFDerivL E 2 μ v) a
  have hG : ‖G‖ ≤ ‖v‖ * ‖a‖ := by
    refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_holder_apply_apply_le _ _).trans ?_
    calc _ ≤ 1 * ‖weakFDerivL E 2 μ v‖ * ‖a‖ := by gcongr; exact norm_id_le
      _ ≤ ‖v‖ * ‖a‖ := by rw [one_mul]; gcongr; exact norm_weakFDerivL_apply_le v
  have hform : convectiveL μ a b v = -⟪b, G⟫_ℝ := by
    rw [convectiveL_apply_apply_apply, L2.inner_def]
    have hG : (G : E → E) =ᵐ[μ] fun x ↦ weakFDerivL E 2 μ v x (a x) :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder _ a
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hG] with x hx
    rw [hx]
  rw [hform, norm_neg]
  calc ‖⟪b, G⟫_ℝ‖ ≤ ‖b‖ * ‖G‖ := norm_inner_le_norm _ _
    _ ≤ ‖b‖ * (‖v‖ * ‖a‖) := by gcongr
    _ = ‖a‖ * ‖b‖ * ‖v‖ := by ring

/-- *The convective functional in $`L^4`.* If the bounded field {lean}`a` and the field {lean}`b`
also lie in $`L^4`, then the convective functional of {lean}`a` on {lean}`b` has norm at most
$`\|a\|_4 \|b\|_4`, by Hölder's inequality
$`\left|\int \langle b, (a \cdot \nabla) v \rangle\right| \le \|b\|_4 \|\nabla v\|_2 \|a\|_4`. -/
theorem norm_convectiveL_apply_le_of_memLp {a : Lp E ∞ μ} {b : Lp E 2 μ} (ha : MemLp a 4 μ)
    (hb : MemLp b 4 μ) :
    ‖convectiveL μ a b‖ ≤ (eLpNorm a 4 μ).toReal * (eLpNorm b 4 μ).toReal := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hV : MemLp (weakFDerivL E 2 μ v) 2 μ := Lp.memLp _
  rw [convectiveL_apply_apply_apply, norm_neg]
  calc ‖∫ x, ⟪b x, weakFDerivL E 2 μ v x (a x)⟫_ℝ ∂μ‖
      ≤ ∫ x, ‖b x‖ * (‖weakFDerivL E 2 μ v x‖ * ‖a x‖) ∂μ :=
        norm_integral_le_of_norm_le (hb.integrable_norm_mul_norm_mul_norm (s := 2) hV ha)
          (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)))
    _ ≤ (eLpNorm b 4 μ).toReal *
          ((eLpNorm (weakFDerivL E 2 μ v) 2 μ).toReal * (eLpNorm a 4 μ).toReal) :=
        integral_norm_mul_norm_mul_norm_le (s := 2) hb hV ha
    _ ≤ (eLpNorm b 4 μ).toReal * (‖v‖ * (eLpNorm a 4 μ).toReal) := by
        gcongr
        rw [← Lp.norm_def]
        exact norm_weakFDerivL_apply_le v
    _ = (eLpNorm a 4 μ).toReal * (eLpNorm b 4 μ).toReal * ‖v‖ := by ring

/-- *The convective functional is the convective term.* If $`a \in L^{\infty}` is solenoidal and
$`w \in H^1_{\sigma}(E)`, then the convective functional of {lean}`a` on {lean}`w` sends {lean}`v`
to $`\int \langle (a \cdot \nabla) w, v \rangle`. -/
theorem convectiveL_apply_toLpL_apply {a : Lp E ∞ μ} (ha : a ∈ solenoidalLp E ∞ μ)
    (w v : SolenoidalW1p E 2 μ) :
    convectiveL μ a (toLpL E 2 μ w) v =
      ∫ x, ⟪weakFDerivL E 2 μ w x (a x), (toLpL E 2 μ v : Lp E 2 μ) x⟫_ℝ ∂μ := by
  rw [convectiveL_apply_apply_apply,
    (mem_solenoidalLp_iff.1 ha).integral_inner_apply_eq_neg_integral_inner_apply_of_memLp_top
      (hasWeakFDerivOn w) (hasWeakFDerivOn v) (Lp.memLp a) (Lp.memLp _) (Lp.memLp _)
      (Lp.memLp _) (Lp.memLp _)]

/-- *Cancellation of the convective term.* If $`a \in L^{\infty}` is solenoidal, then
$`\int \langle (a \cdot \nabla) v, v \rangle = 0` for every $`v \in H^1_{\sigma}(E)`. -/
theorem convectiveL_apply_toLpL_apply_self {a : Lp E ∞ μ} (ha : a ∈ solenoidalLp E ∞ μ)
    (v : SolenoidalW1p E 2 μ) : convectiveL μ a (toLpL E 2 μ v) v = 0 := by
  rw [convectiveL_apply_toLpL_apply ha]
  exact (mem_solenoidalLp_iff.1 ha).integral_inner_apply_self_eq_zero_of_memLp_top
    (hasWeakFDerivOn v) (Lp.memLp a) (Lp.memLp _) (Lp.memLp _)

end SolenoidalW1p

end TauCeti
