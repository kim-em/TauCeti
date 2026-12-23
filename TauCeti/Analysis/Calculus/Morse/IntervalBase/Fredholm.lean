/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Fredholm
public import TauCeti.Analysis.Calculus.Morse.IntervalBase.Potential
import TauCeti.Analysis.Calculus.Morse.IntervalBase.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar trajectory operators of the interval base

The negative gradient of the interval base potential is $`a(t) = C t (1 - t^2)`. A trajectory from
$`0` to $`1` forces $`C > 0` and has a linearized operator $`\xi \mapsto \xi' - a'(\gamma) \xi` from
$`W^{1,2}(\mathbb{R}, \mathbb{R})` to $`L^2(\mathbb{R}, \mathbb{R})`. It is surjective of Fredholm
index one. The velocity spans its kernel, and its formal adjoint is injective. At the constant
endpoints, the operators are $`\frac{d}{ds} - C` and $`\frac{d}{ds} + 2 C`, both bijective for
$`C \ne 0`.

## Main declarations

* {forward}`TauCeti.index_trajectoryOperator_intervalBasePotential`,
  {forward}`TauCeti.exists_ker_trajectoryOperator_intervalBasePotential_eq_span`,
  {forward}`TauCeti.surjective_trajectoryOperator_intervalBasePotential` and
  {forward}`TauCeti.ker_trajectoryOperator_neg_intervalBasePotential_eq_bot`: the operator along a
  trajectory from $`0` to $`1`.
* {forward}`TauCeti.bijective_trajectoryOperator_intervalBasePotential_zero` and
  {forward}`TauCeti.bijective_trajectoryOperator_intervalBasePotential_one`: the operators at the
  constant trajectories.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps).
* M. Schwarz, _Morse Homology_, Progress in Mathematics *111*, Birkhäuser, 1993, Chapter 2
  (the linearized trajectory operator).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient Topology

namespace TauCeti

variable {C : ℝ}

open WeakDerivStep

variable {γ : ℝ → ℝ}
  {AL : Lp (ℝ →L[ℝ] ℝ) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}

/-- Along a trajectory of the base flow from $`0` to $`1`, the linearized operator
$`\xi \mapsto \xi' - a'(\gamma) \xi`, with $`a(t) = C t (1 - t^2)`, is Fredholm. -/
theorem isFredholm_trajectoryOperator_intervalBasePotential
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) AL).IsFredholm := by
  have hC := (hγ.pos_of_tendsto_intervalBasePotential hbot htop).ne'
  exact hγ.isFredholm_trajectoryOperator_hessianOperator (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC)
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC) hbot htop hAL

/-- *The base operator has index one.* Along a trajectory of the base flow from $`0` to $`1`, the
linearized operator $`\xi \mapsto \xi' - a'(\gamma) \xi` has index $`1`, the drop of the Morse index
from the maximum $`0` to the minimum $`1`. -/
theorem index_trajectoryOperator_intervalBasePotential
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) AL).index = 1 := by
  have hC := hγ.pos_of_tendsto_intervalBasePotential hbot htop
  rw [hγ.index_trajectoryOperator_hessianOperator (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC.ne')
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC.ne') hbot htop hAL,
    morseIndex_intervalBasePotential_zero hC, morseIndex_intervalBasePotential_one hC.le]
  simp

/-- *The kernel of the base operator is spanned by the velocity.* Along a trajectory {lean}`γ` of
the base flow from $`0` to $`1`, the kernel of $`\xi \mapsto \xi' - a'(\gamma) \xi` on
$`W^{1,2}(\mathbb{R}, \mathbb{R})` is the line through the element whose value is $`\gamma'`. -/
theorem exists_ker_trajectoryOperator_intervalBasePotential_eq_span
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    ∃ u : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      ⇑(prev (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) u)
          =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] deriv γ ∧
        (trajectoryOperator (p := 2) AL).ker = ℝ ∙ u :=
  hγ.exists_ker_trajectoryOperator_hessianOperator_eq_span (Module.finrank_self ℝ)
    (contDiff_intervalBasePotential C) hbot htop zero_ne_one hAL

/-- *The base operator is onto.* Along a trajectory of the base flow from $`0` to $`1`, the
linearized operator $`\xi \mapsto \xi' - a'(\gamma) \xi` from $`W^{1,2}(\mathbb{R}, \mathbb{R})` to
$`L^2(\mathbb{R}, \mathbb{R})` is surjective. -/
theorem surjective_trajectoryOperator_intervalBasePotential
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    Function.Surjective (trajectoryOperator (p := 2) AL) := by
  have hC := hγ.pos_of_tendsto_intervalBasePotential hbot htop
  exact (hγ.surjective_trajectoryOperator_hessianOperator_iff (Module.finrank_self ℝ)
    (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC.ne')
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC.ne') hbot htop zero_ne_one hAL).2
    (by rw [morseIndex_intervalBasePotential_zero hC, morseIndex_intervalBasePotential_one hC.le])

/-- *The adjoint of the base operator is injective.* Along a trajectory of the base flow from $`0`
to $`1`, the formal adjoint $`-d/ds - a'(\gamma)` of the linearized operator has trivial kernel on
$`W^{1,2}(\mathbb{R}, \mathbb{R})`: the kernel of $`\xi \mapsto \xi' + a'(\gamma) \xi` vanishes. -/
theorem ker_trajectoryOperator_neg_intervalBasePotential_eq_bot
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) (-AL)).ker = ⊥ := by
  have hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      AL s = ContinuousLinearMap.adjoint (AL s) := by
    filter_upwards [hAL] with s hs
    rw [hs]
    exact (contDiff_intervalBasePotential C).contDiffAt.isSelfAdjoint_hessianOperator.isSymmetric
      |>.clm_adjoint_eq.symm
  exact (surjective_trajectoryOperator_iff_ker_neg_eq_bot hadj
    (isFredholm_trajectoryOperator_intervalBasePotential hγ hbot htop hAL).isClosed_range).1
    (surjective_trajectoryOperator_intervalBasePotential hγ hbot htop hAL)

/-- *The base operator at $`0` is invertible.* For $`C \ne 0`, the linearized operator at the
constant trajectory at $`0`, which is $`\xi \mapsto \xi' - C \xi`, is a bijection from
$`W^{1,2}(\mathbb{R}, \mathbb{R})` onto $`L^2(\mathbb{R}, \mathbb{R})`. -/
theorem bijective_trajectoryOperator_intervalBasePotential_zero (hC : C ≠ 0)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun _ ↦ hessianOperator (intervalBasePotential C) 0) :
    Function.Bijective (trajectoryOperator (p := 2) AL) :=
  IsNondegenerateCriticalPoint.bijective_trajectoryOperator_hessianOperator
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC) hAL

/-- *The base operator at $`1` is invertible.* For $`C \ne 0`, the linearized operator at the
constant trajectory at $`1`, which is $`\xi \mapsto \xi' + 2 C \xi`, is a bijection from
$`W^{1,2}(\mathbb{R}, \mathbb{R})` onto $`L^2(\mathbb{R}, \mathbb{R})`. -/
theorem bijective_trajectoryOperator_intervalBasePotential_one (hC : C ≠ 0)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun _ ↦ hessianOperator (intervalBasePotential C) 1) :
    Function.Bijective (trajectoryOperator (p := 2) AL) :=
  IsNondegenerateCriticalPoint.bijective_trajectoryOperator_hessianOperator
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC) hAL

end TauCeti

end
