/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Manifold.Diffeomorph.Germ
import scripts.DocRoles

set_option doc.verso true

/-!
# Localized changes of variables as finite sums of global ones

Let $`e` be a smooth open partial homeomorphism of a finite-dimensional real normed space $`E` with
smooth inverse, such as a transition map between two charts of a manifold, and let $`\theta` be a
smooth function with compact support in the source of $`e`. This file writes the localized pullback
$`u \mapsto \theta \cdot (u \circ e)`, extended by $`0` off the source, as a finite sum
$`\sum_i \varphi_i \cdot (u \circ \Phi_i)` of pullbacks along bijections $`\Phi_i` of $`E` that are
smooth with bounded derivatives of every positive order, multiplied by Schwartz functions
$`\varphi_i` ({forward}`TauCeti.exists_sum_smul_comp_eq_smul_comp`).

Pullbacks along such bijections and multiplication by Schwartz functions are bounded on the usual
function spaces of $`E` (Lebesgue, Schwartz, Sobolev and Besov spaces), so this reduces the
boundedness of localized changes of variables on those spaces to the global mapping theorems: for
every additive map $`L` out of $`\mathcal{S}(E, F)` into a seminormed group, if
$`\|L (u \circ \Phi)\|` and $`\|L (\varphi \cdot u)\|` are bounded by multiples of $`\|L u\|` for
all such $`\Phi` and all Schwartz functions $`\varphi`, then so is
$`\|L (\theta \cdot (u \circ e))\|` ({forward}`TauCeti.exists_norm_le_of_eq_smul_comp`).

## The argument

Near each point of its source, $`e` agrees with such a bijection
({name}`TauCeti.exists_equiv_eventuallyEq_of_det_fderiv_ne_zero`). A finite partition of unity
$`\chi_i` on the support of $`\theta`, subordinate to the open sets where $`e` agrees with
bijections $`\Phi_i`, gives
$`\theta \cdot (u \circ e) = \sum_i (\theta \chi_i) \cdot (u \circ \Phi_i)`.

## Main results

* {forward}`TauCeti.exists_sum_smul_comp_eq_smul_comp`: a localized change of variables as a finite
  sum of global ones multiplied by Schwartz functions.
* {forward}`TauCeti.exists_norm_le_of_eq_smul_comp`: localized changes of variables are bounded in
  every norm in which global changes of variables and multiplication by Schwartz functions are.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §1
  (invariance of $`H^s` under diffeomorphisms, and its localization).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  Appendix B.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter Set
open scoped SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {F : Type*} [AddCommGroup F] [Module ℂ F] in
/-- *Localized changes of variables as finite sums.* Let {lean}`e` be a smooth open partial
homeomorphism of {lean}`E` with smooth inverse and {lean}`θ` a smooth function with compact support
in the source of {lean}`e`. There are finitely many Schwartz functions $`\varphi x` and bijections
$`\Phi x` of {lean}`E` that are smooth with smooth inverses with bounded derivatives of every
positive order, such that $`\theta \cdot (u \circ e)` is
$`\sum_x \varphi(x) \cdot (u \circ \Phi(x))` for every function $`u`. -/
theorem exists_sum_smul_comp_eq_smul_comp {e : OpenPartialHomeomorph E E}
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target) {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθe : tsupport θ ⊆ e.source) :
    ∃ (t : Finset e.source) (Φ : e.source → E ≃ E) (φ : e.source → 𝓢(E, ℂ)),
      (∀ x, ContDiff ℝ ∞ (Φ x) ∧ ContDiff ℝ ∞ (Φ x).symm ∧
        (∀ k, 1 ≤ k → ∃ C, ∀ y, ‖iteratedFDeriv ℝ k (Φ x) y‖ ≤ C) ∧
        (∀ k, 1 ≤ k → ∃ C, ∀ y, ‖iteratedFDeriv ℝ k (Φ x).symm y‖ ≤ C)) ∧
      ∀ (u : E → F) y, θ y • u (e y) = ∑ x ∈ t, φ x y • u (Φ x y) := by
  classical
  -- Near each point `x` of the source, `e` agrees with a bijection `Φ x` of `E` whose derivatives
  -- are bounded.
  choose Φ hΦ hΨ hΦb hΨb hΦe using fun x : e.source ↦
    exists_equiv_eventuallyEq_of_det_fderiv_ne_zero
      (eventually_of_mem (e.open_source.mem_nhds x.property) fun y hy ↦
        he.contDiffAt (e.open_source.mem_nhds hy))
      (e.det_fderiv_ne_zero_of_contDiffOn he he' (by simp) x.property)
  -- A finite partition of unity `χ x` on the support of `θ`, with `Φ x = e` on the support of
  -- `χ x`; the pieces `θ χ x` of `θ` are complex Schwartz functions.
  obtain ⟨t, χ, hχ, -, -, hsum⟩ := hθc.isCompact.exists_contDiff_tsupport_subset_finset_sum_eq_one
    (U := fun x : e.source ↦ interior {y | Φ x y = e y}) (fun _ ↦ isOpen_interior)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hθe hy⟩, mem_interior_iff_mem_nhds.2 (hΦe ⟨y, hθe hy⟩)⟩
  have hχΦ (x : e.source) (y : E) (hy : χ x y ≠ 0) : Φ x y = e y :=
    interior_subset ((hχ x).2.2 (subset_tsupport _ hy))
  let φ (x : e.source) : 𝓢(E, ℂ) :=
    (hθc.mul_right.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hθ.mul (hχ x).1))
  have hφ (x : e.source) (y : E) : φ x y = ((θ y * χ x y : ℝ) : ℂ) := (rfl)
  refine ⟨t, Φ, φ, fun x ↦ ⟨hΦ x, hΨ x, hΦb x, hΨb x⟩, fun u y ↦ ?_⟩
  simp only [hφ]
  rw [Finset.sum_congr rfl fun x _ ↦ show ((θ y * χ x y : ℝ) : ℂ) • u (Φ x y) =
      ((θ y * χ x y : ℝ) : ℂ) • u (e y) by
    by_cases h : χ x y = 0
    · simp [h]
    · rw [hχΦ x y h], ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum]
  by_cases hy : y ∈ tsupport θ
  · rw [hsum y hy, mul_one, Complex.coe_smul]
  · simp [image_eq_zero_of_notMem_tsupport hy]

section Norm

variable {F X G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup X]
  [FunLike G 𝓢(E, F) X] [AddMonoidHomClass G 𝓢(E, F) X]

/-- *Localized changes of variables are bounded.* Let {lean}`L` be an additive map out of
$`\mathcal{S}(E, F)` into a seminormed group such that the pullback along every bijection $`\Phi` of
{lean}`E` that is smooth with smooth inverse with bounded derivatives of every positive order, and
multiplication by every complex Schwartz function, are bounded in $`\|L \cdot\|`. Let {lean}`e` be a
smooth open partial homeomorphism of {lean}`E` with smooth inverse and {lean}`θ` a smooth function
with compact support in the source of {lean}`e`. Then $`u \mapsto \theta \cdot (u \circ e)`,
extended by $`0` off the source, is bounded in $`\|L \cdot\|`: there is a constant $`C` with
$`\|L v\| \le C \|L u\|` whenever $`v = \theta \cdot (u \circ e)`. -/
theorem exists_norm_le_of_eq_smul_comp (L : G)
    (hcomp : ∀ (Φ : E ≃ E) (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth),
      (∀ k, 1 ≤ k → ∃ C, ∀ y, ‖iteratedFDeriv ℝ k Φ y‖ ≤ C) →
      (∀ k, 1 ≤ k → ∃ C, ∀ y, ‖iteratedFDeriv ℝ k Φ.symm y‖ ≤ C) → ∃ C, ∀ u,
        ‖L (SchwartzMap.compCLM ℂ hΦ (hΨ.exists_norm_le_of_leftInverse Φ.left_inv) u)‖ ≤
          C * ‖L u‖)
    (hmul : ∀ φ : 𝓢(E, ℂ), ∃ C, ∀ u, ‖L (SchwartzMap.smulLeftCLM F (φ : E → ℂ) u)‖ ≤ C * ‖L u‖)
    {e : OpenPartialHomeomorph E E} (he : ContDiffOn ℝ ∞ e e.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθe : tsupport θ ⊆ e.source) :
    ∃ C, ∀ u v : 𝓢(E, F), (∀ x, v x = θ x • u (e x)) → ‖L v‖ ≤ C * ‖L u‖ := by
  obtain ⟨t, Φ, φ, hΦ, hsum⟩ := exists_sum_smul_comp_eq_smul_comp (F := F) he he' hθ hθc hθe
  choose hΦs hΨs hΦb hΨb using hΦ
  have hΦt (x : e.source) :=
    Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_of_pos (hΦs x) (hΦb x)
  have hΨt (x : e.source) :=
    Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_of_pos (hΨs x) (hΨb x)
  choose A hA using fun x ↦ hmul (φ x)
  choose B hB using fun x ↦ hcomp (Φ x) (hΦt x) (hΨt x) (hΦb x) (hΨb x)
  refine ⟨∑ x ∈ t, |A x| * B x, fun u v hv ↦ ?_⟩
  -- `v` is the sum of the pullbacks `u ∘ Φ x` multiplied by `φ x`.
  have hv' : v = ∑ x ∈ t, SchwartzMap.smulLeftCLM F (φ x : E → ℂ)
      (SchwartzMap.compCLM ℂ (hΦt x) ((hΨt x).exists_norm_le_of_leftInverse (Φ x).left_inv)
        u) := by
    ext y
    simp only [sum_apply, SchwartzMap.smulLeftCLM_apply_apply
      (SchwartzMap.hasTemperateGrowth _), SchwartzMap.compCLM_apply, Function.comp_apply, hv,
      hsum]
  rw [hv', map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [mul_assoc]
  exact ((hA x _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hB x u) (abs_nonneg _))

end Norm

end TauCeti
