/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.EvolutionSpace.SmulConst
public import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy identity of a Gelfand triple on explicit functions

For a Gelfand triple $`V \hookrightarrow H \hookrightarrow V^*`, given by $`\iota`, a continuous
$`\mathbb{R}`-linear map from $`V` to $`H`, an element $`u` of the energy space
$`L^2(a, b; V) \cap H^1(a, b; V^*)` ({forward_lean}`TauCeti.EvolutionSpace ι a b`) has a continuous
representative $`w : [a, b] \to H` satisfying the energy identity

$`\|w(t)\|^2 - \|w(s)\|^2 = 2 \int_s^t u'(r)(u(r)) \, dr`

({name}`TauCeti.EvolutionSpace.norm_sq_sub_norm_sq_eq_integral`). This file evaluates both sides on
three explicit families, through the separated energy functions $`t \mapsto f(t) v`
({name}`TauCeti.EvolutionSpace.smulConst`).

* *$`V = H = V^* = \mathbb{R}`.* Every real $`f \in L^2(a, b)` with weak derivative
  $`f' \in L^2(a, b)` is the energy-space element $`t \mapsto f(t) \cdot 1` of the triple
  $`\mathbb{R} \hookrightarrow \mathbb{R} \hookrightarrow \mathbb{R}^*`
  ({forward}`TauCeti.Examples.EnergyIdentity.value_smulConst_id_one`). Its continuous representative
  is the continuous representative $`g` of $`f` on $`[a, b]`
  ({forward (full := TauCeti.Examples.EnergyIdentity.toContinuousMap_smulConst_id_one_apply)}`toContinuousMap_smulConst_id_one_apply`),
  which is absolutely continuous
  ({name}`TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval`), and the energy identity reads
  $`g(t)^2 - g(s)^2 = 2 \int_s^t f' f`
  ({forward (full := TauCeti.Examples.EnergyIdentity.sq_sub_sq_eq_two_mul_integral)}`sq_sub_sq_eq_two_mul_integral`).
  The factor $`2` is forced: for every $`c \ne 2` the identity $`g(t)^2 - g(s)^2 = c \int_s^t f' f`
  fails for $`f(t) = t` on $`(0, 1)`
  ({forward (full := TauCeti.Examples.EnergyIdentity.not_forall_sq_sub_sq_eq_mul_integral)}`not_forall_sq_sub_sq_eq_mul_integral`).
* *Constant in time.* For $`v \in V` the function $`u(t) = v` has $`u' = 0`, its continuous
  representative is $`\iota v` at every time, and both sides of the energy identity vanish
  ({forward (full := TauCeti.Examples.EnergyIdentity.exists_timeDeriv_eq_zero)}`exists_timeDeriv_eq_zero`).
  For $`V = H^1_0(0, \pi)`, $`H = L^2(0, \pi)` and $`v = \sin(k(x))` this is the sine mode standing
  still
  ({forward (full := TauCeti.Examples.EnergyIdentity.exists_value_ae_eq_sin_and_timeDeriv_eq_zero)}`exists_value_ae_eq_sin_and_timeDeriv_eq_zero`).
* *Linear in time.* For $`v \in V` the function $`u(t) = t v` on $`(0, T)` has $`u' = v`, read in
  $`V^*`, its continuous representative is $`t \mapsto t \iota v`, and the energy identity between
  $`0` and $`t` reads $`t^2 \|\iota v\|^2 = 2 \int_0^t \tau \|\iota v\|^2 \, d\tau`
  ({forward (full := TauCeti.Examples.EnergyIdentity.exists_timeDeriv_ae_eq_const)}`exists_timeDeriv_ae_eq_const`).

All declarations are in the namespace TauCeti.Examples.EnergyIdentity.

## References

* L. C. Evans, _Partial Differential Equations_, second edition, §5.9.2, Theorem 3.
-/

public section

noncomputable section

namespace TauCeti.Examples.EnergyIdentity

open MeasureTheory Set ContinuousLinearMap TauCeti.EvolutionSpace TauCeti.PDE
open scoped InnerProductSpace Real

/-! ### $`V = H = V^* = \mathbb{R}` -/

section Real

variable {a b : ℝ} {f f' : Lp ℝ 2 (volume.restrict (Ioo a b))}

/-- *$`V = H = \mathbb{R}`: the energy space contains $`H^1(a, b)`.* A real $`f \in L^2(a, b)` with
weak derivative $`f' \in L^2(a, b)` is the value of the energy-space element
$`t \mapsto f(t) \cdot 1` of the triple
$`\mathbb{R} \hookrightarrow \mathbb{R} \hookrightarrow \mathbb{R}^*`. -/
theorem value_smulConst_id_one (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) :
    value (smulConst (ι := ContinuousLinearMap.id ℝ ℝ) hf (1 : ℝ)) = f :=
  Lp.ext <| (value_smulConst_ae hf 1).trans <| .of_eq <| by simp

/-- *$`V = H = \mathbb{R}`: the continuous representative.* The continuous representative of
{lean}`f`, as an element of the energy space of
$`\mathbb{R} \hookrightarrow \mathbb{R} \hookrightarrow \mathbb{R}^*`, is the continuous
representative {lean}`g` of {lean}`f` on $`[a, b]`, which is absolutely continuous
({name}`TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval`). -/
theorem toContinuousMap_smulConst_id_one_apply (hab : a < b)
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) (t : Icc a b) :
    toContinuousMap hab (smulConst (ι := ContinuousLinearMap.id ℝ ℝ) hf (1 : ℝ)) t = g t := by
  simp [toContinuousMap_smulConst_apply hab hf (1 : ℝ) hg hfg]

/-- *$`V = H = \mathbb{R}`: the energy identity.* For a real $`f \in L^2(a, b)` with weak derivative
$`f' \in L^2(a, b)` and its continuous representative {lean}`g`, the energy identity of
$`\mathbb{R} \hookrightarrow \mathbb{R} \hookrightarrow \mathbb{R}^*` reads
$`g(t)^2 - g(s)^2 = 2 \int_s^t f' f` for all $`s, t \in [a, b]`. -/
theorem sq_sub_sq_eq_two_mul_integral (hab : a < b)
    (hf : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) (s t : Icc a b) :
    g t ^ 2 - g s ^ 2 = 2 * ∫ r in (s : ℝ)..t, f' r * f r := by
  simpa using sq_sub_sq_mul_eq_integral_smulConst (ι := ContinuousLinearMap.id ℝ ℝ) hab hf
    (1 : ℝ) hg hfg .rfl s t

/-- *The factor $`2` is forced.* For $`c \ne 2` the identity $`g(1)^2 - g(0)^2 = c \int_0^1 f' f`
fails for some $`f \in L^2(0, 1)` with weak derivative $`f' \in L^2(0, 1)` and continuous
representative $`g`: for $`f(t) = t` both sides of the true identity equal $`1`, so
$`c \int_0^1 f' f = c / 2 \ne 1`. -/
theorem not_forall_sq_sub_sq_eq_mul_integral {c : ℝ} (hc : c ≠ 2) :
    ¬ ∀ (f f' : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (g : ℝ → ℝ),
      HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩ f f' 1 → ContinuousOn g (Icc 0 1) →
        f =ᵐ[volume.restrict (Ioo 0 1)] g →
          g 1 ^ 2 - g 0 ^ 2 = c * ∫ r in (0 : ℝ)..1, f' r * f r := by
  intro h
  set u : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := W1p.intervalCoord
  have hf := W1p.hasWeakLineDerivOn_one u
  have hfg : W1p.value u =ᵐ[volume.restrict (Ioo 0 1)] fun t ↦ t := W1p.value_intervalCoord
  -- The true identity for `f(t) = t` reads `1 = 2 ∫₀¹ f' f`, so the integral is `1 / 2`.
  have hI : ∫ r in (0 : ℝ)..1, W1p.gradient u r * W1p.value u r = 1 / 2 := by
    have h₂ := sq_sub_sq_eq_two_mul_integral one_pos hf (continuousOn_id' _) hfg
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
    norm_num at h₂
    linarith
  -- The claimed identity then reads `1 = c / 2`, forcing `c = 2`.
  have h₁ := h _ _ _ hf (continuousOn_id' _) hfg
  rw [hI] at h₁
  norm_num at h₁
  exact hc (by linarith)

end Real

/-! ### Constant and linear in time -/

section Separated

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : V →L[ℝ] H} {a b T : ℝ}

/-- *A function constant in time.* For $`v \in V` the constant function $`u(t) = v` lies in the
energy space $`L^2(a, b; V) \cap H^1(a, b; V^*)` with $`u' = 0`, its continuous representative is
{lean}`ι v` at every time, and both sides of its energy identity
$`\|w(t)\|^2 - \|w(s)\|^2 = 2 \int_s^t u'(r)(u(r)) \, dr` vanish. -/
theorem exists_timeDeriv_eq_zero (hab : a < b) (v : V) :
    ∃ u : EvolutionSpace ι a b, value u =ᵐ[volume.restrict (Ioo a b)] (fun _ ↦ v) ∧
      timeDeriv u = 0 ∧ (∀ t : Icc a b, toContinuousMap hab u t = ι v) ∧
      ∀ s t : Icc a b, ‖toContinuousMap hab u t‖ ^ 2 - ‖toContinuousMap hab u s‖ ^ 2 = 0 ∧
        2 * ∫ r in (s : ℝ)..t, timeDeriv u r (value u r) = 0 := by
  refine ⟨EvolutionSpace.const v, value_const_ae v, timeDeriv_const v,
    toContinuousMap_const_apply hab v, fun s t ↦ ?_⟩
  have h₀ : ‖toContinuousMap hab (EvolutionSpace.const (ι := ι) v) t‖ ^ 2 -
      ‖toContinuousMap hab (EvolutionSpace.const (ι := ι) v) s‖ ^ 2 = 0 := by
    rw [toContinuousMap_const_apply, toContinuousMap_const_apply, sub_self]
  exact ⟨h₀, (norm_sq_sub_norm_sq_eq_integral hab _ s t).symm.trans h₀⟩

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- *The sine mode standing still.* In the triple
$`H^1_0(0, \pi) \hookrightarrow L^2(0, \pi) \hookrightarrow H^{-1}(0, \pi)`, the function equal to
$`\sin(k(x))` at every time $`t \in (0, T)` lies in $`L^2(0, T; H^1_0(0, \pi))` with time derivative
$`0`, and both sides of its energy identity vanish. -/
theorem exists_value_ae_eq_sin_and_timeDeriv_eq_zero (hT : 0 < T) (k : ℕ) :
    ∃ u : EvolutionSpace (W1p0.valueL (mu := volume) (Omega := intervalDomain 0 π) (p := 2)) 0 T,
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        W1p.value (value u t : W1p volume (intervalDomain 0 π) 2)
          =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
            fun x ↦ Real.sin (k * x 0)) ∧
      timeDeriv u = 0 ∧
      ∀ s t : Icc 0 T, ‖toContinuousMap hT u t‖ ^ 2 - ‖toContinuousMap hT u s‖ ^ 2 = 0 ∧
        2 * ∫ r in (s : ℝ)..t, timeDeriv u r (value u r) = 0 := by
  obtain ⟨v, hv, -⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq Real.pi_pos k
  obtain ⟨u, hu, h0, -, hid⟩ := exists_timeDeriv_eq_zero
    (ι := W1p0.valueL (mu := volume) (Omega := intervalDomain 0 π) (p := 2)) hT v
  refine ⟨u, ?_, h0, hid⟩
  filter_upwards [hu] with t ht
  rw [ht]
  refine hv.trans (.of_eq (funext fun x ↦ ?_))
  congr 1
  field_simp
  ring

/-- *A function linear in time.* For $`v \in V` the function $`u(t) = t v` lies in the energy space
$`L^2(0, T; V) \cap H^1(0, T; V^*)` with $`u' = v`, read in $`V^*` as {lean}`ι.gelfandDual (ι v)`,
and its continuous representative is $`t \mapsto t \iota v`. Its energy identity between $`0` and
$`t` reads $`t^2 \|\iota v\|^2 = 2 \int_0^t \tau \|\iota v\|^2 \, d\tau`. -/
theorem exists_timeDeriv_ae_eq_const (hT : 0 < T) (v : V) :
    ∃ u : EvolutionSpace ι 0 T, value u =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ t • v) ∧
      timeDeriv u =ᵐ[volume.restrict (Ioo 0 T)] (fun _ ↦ ι.gelfandDual (ι v)) ∧
      (∀ t : Icc 0 T, toContinuousMap hT u t = (t : ℝ) • ι v) ∧
      ∀ t : Icc 0 T, (t : ℝ) ^ 2 * ‖ι v‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, r * ‖ι v‖ ^ 2 := by
  set f : W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 := W1p.intervalCoord
  have hf := W1p.hasWeakLineDerivOn_one f
  have hfg : W1p.value f =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ t := W1p.value_intervalCoord
  have hf' : W1p.gradient f =ᵐ[volume.restrict (Ioo 0 T)] fun _ ↦ 1 := W1p.gradient_intervalCoord
  refine ⟨smulConst hf v, ?_, ?_, toContinuousMap_smulConst_apply hT hf v (continuousOn_id' _) hfg,
    fun t ↦ ?_⟩
  · filter_upwards [value_smulConst_ae (ι := ι) hf v, hfg] with r hr hr'
    rw [hr, hr']
  · filter_upwards [timeDeriv_smulConst_ae (ι := ι) hf v, hf'] with r hr hr'
    rw [hr, hr', one_smul]
  · have hF : (fun r ↦ W1p.gradient f r * W1p.value f r) =ᵐ[volume.restrict (Ioo 0 T)]
        fun r ↦ r := by
      filter_upwards [hfg, hf'] with r hr hr'
      rw [hr, hr', one_mul]
    have h := sq_sub_sq_mul_eq_integral_smulConst (ι := ι) hT hf v (continuousOn_id' _) hfg hF
      ⟨0, left_mem_Icc.2 hT.le⟩ t
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← h]
    simp

end Separated

end TauCeti.Examples.EnergyIdentity
