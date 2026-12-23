/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import Mathlib.Algebra.Order.Chebyshev
import scripts.DocRoles

set_option doc.verso true

/-!
# Energy estimates for weakly coupled elliptic systems

For a finite family of $`H^1(\Omega)` functions coupled through bounded first- and zeroth-order
coefficients, {forward}`TauCeti.PDE.exists_forcing_energyFormH1_principal_eq_of_system` puts the
coupling of each component in $`L^2(\Omega)` and reduces its weak equation to a scalar
principal-part equation. {forward}`TauCeti.PDE.sum_norm_lowerOrderL_mul_le` bounds the coupling
uniformly over the components.

{forward}`TauCeti.PDE.UniformlyEllipticOn.exists_sum_norm_le_of_system` gives the Dirichlet energy
estimate
$`\sum_{\beta} \|u_{\beta}\|_{H^1(\Omega)} \le C (\sum_{\beta} \|u_{\beta}\|_{L^2(\Omega)} + \sum_{\beta} \|f_{\beta}\|_{L^2(\Omega)})`
on any open domain. These results supply the forcing and first-order estimates used in boundary
regularity for systems.

## References

L. C. Evans, _Partial Differential Equations_, Section 6.2.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {κ : Type*} [Fintype κ]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
  {b : κ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : κ → κ → EuclideanSpace ℝ ι → ℝ}
  {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2}

/-- *The forcing of one component of a weakly coupled system.* If $`u_{\beta} \in H^1(\Omega)` solve
the system
$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha}\rangle + c_{\alpha\beta} u_{\alpha})`
weakly, with $`f_{\beta} \in L^2(\Omega)` and essentially bounded
$`b_{\alpha\beta}, c_{\alpha\beta}`, then $`u_{\beta}` solves the scalar equation
$`-\partial_i(a^{ij} \partial_j u_{\beta}) = g` for some $`g \in L^2(\Omega)` with
$`\|g\| \le \|f_{\beta}\| + \sum_{\alpha} \|\Lambda_{\alpha\beta}\| \|u_{\alpha}\|_{H^1(\Omega)}`,
where $`\Lambda_{\alpha\beta} : H^1(\Omega) \to L^2(\Omega)` is the lower-order operator
$`w \mapsto \langle b_{\alpha\beta}, \nabla w\rangle + c_{\alpha\beta} w`. -/
theorem exists_forcing_energyFormH1_principal_eq_of_system
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (β : κ) :
    ∃ g : Lp ℝ 2 (mu.restrict Omega), (∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      ‖g‖ ≤ ‖f β‖ + ∑ α, ‖lowerOrderL (hb α β) (hc α β)‖ * ‖u α‖ := by
  refine ⟨f β + ∑ α, lowerOrderL (hb α β) (hc α β) (u α), fun v ↦ ?_, ?_⟩
  · rw [hu β v]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (f β) (∑ α, lowerOrderL (hb α β) (hc α β) (u α)),
      Lp.coeFn_fun_finsetSum Finset.univ fun α ↦ lowerOrderL (hb α β) (hc α β) (u α),
      ae_all_iff.2 fun α ↦ lowerOrderL_apply_ae (hb α β) (hc α β) (u α)] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂]
    simp only [h₃]
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    exact Finset.sum_le_sum fun α _ ↦ (lowerOrderL (hb α β) (hc α β)).le_opNorm (u α)

/-- The coupling of a weakly coupled system is bounded by a constant, depending only on the
coefficients, times the sum of the $`H^1` norms of the components. -/
theorem sum_norm_lowerOrderL_mul_le (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) (u : κ → W1p mu Omega 2) (β : κ) :
    ∑ α, ‖lowerOrderL (hb α β) (hc α β)‖ * ‖u α‖ ≤
      (∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖) * ∑ α, ‖u α‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (Finset.single_le_sum (fun β' _ ↦ norm_nonneg (lowerOrderL (hb α β') (hc α β')))
    (Finset.mem_univ β)).trans (Finset.single_le_sum (f := fun α ↦
      ∑ β', ‖lowerOrderL (hb α β') (hc α β')‖) (fun α' _ ↦
        Finset.sum_nonneg fun β' _ ↦ norm_nonneg (lowerOrderL (hb α' β') (hc α' β')))
    (Finset.mem_univ α))

/-- *The energy estimate for weakly coupled systems.* Let {lean}`a` be uniformly elliptic on
$`\Omega` and let $`b_{\alpha\beta}, c_{\alpha\beta} \in L^\infty(\Omega)`. There is a constant
$`C`, depending only on these data, such that every weak solution $`u_{\beta} \in H^1_0(\Omega)` of
the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha}\rangle + c_{\alpha\beta} u_{\alpha})`
in $`\Omega`, $`u_{\beta} = 0` on $`\partial\Omega`,

with $`f_{\beta} \in L^2(\Omega)`, satisfies
$`\sum_{\beta} \|u_{\beta}\|_{H^1(\Omega)} \le C (\sum_{\beta} \|u_{\beta}\|_{L^2(\Omega)} + \sum_{\beta} \|f_{\beta}\|_{L^2(\Omega)})`.
No boundedness or regularity of $`\Omega` is assumed. -/
theorem UniformlyEllipticOn.exists_sum_norm_le_of_system [DecidableEq ι]
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ham : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2},
      (∀ β, u β ∈ w1p0Submodule mu Omega 2) →
      (∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
          c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∑ β, ‖u β‖ ≤ C * (∑ β, ‖W1p.value (u β)‖ + ∑ β, ‖f β‖) := by
  have hlam : 0 < lam := ha.pos
  set M := ∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖
  have hM0 : 0 ≤ M := by positivity
  set q := lam / (2 * (Fintype.card κ + 1))
  have hq : 0 < q := by positivity
  refine ⟨(M + (lam / 2 + 1)) / q + 1, fun {f u} hu0 hu ↦ ?_⟩
  set S := ∑ β, ‖u β‖
  set T := ∑ β, ‖W1p.value (u β)‖
  set F := ∑ β, ‖f β‖
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcomp (β : κ) : lam / 2 * ‖u β‖ ^ 2 ≤
      (lam / 2 * T + F + M * S) * ‖W1p.value (u β)‖ := by
    obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β
    have hgar := ha.garding_energyFormH1_self_norm (beta := 0) (gamma := 0) (b := 0) (c := 0) ham
      aestronglyMeasurable_zero aestronglyMeasurable_zero (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (u β)
    have hE : energyFormH1 a 0 0 (u β) (u β) ≤ ‖g‖ * ‖W1p.value (u β)‖ := by
      have h := hg ⟨u β, hu0 β⟩
      have h' := real_inner_le_norm g (W1p.value (u β))
      rw [L2.inner_def] at h'
      simp only [RCLike.inner_apply, conj_trivial] at h'
      refine h.trans_le (le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall
        fun x => mul_comm _ _)) h')
    have hgM : ‖g‖ ≤ F + M * S :=
      hgle.trans (add_le_add (Finset.single_le_sum (fun α _ ↦ norm_nonneg (f α))
        (Finset.mem_univ β)) (sum_norm_lowerOrderL_mul_le hb hc u β))
    have htT : ‖W1p.value (u β)‖ ≤ T :=
      Finset.single_le_sum (fun α _ ↦ norm_nonneg (W1p.value (u α))) (Finset.mem_univ β)
    have ht0 := norm_nonneg (W1p.value (u β))
    have hlT := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htT ht0) (half_pos hlam).le
    rw [zero_pow two_ne_zero, zero_div, add_zero] at hgar
    nlinarith [mul_le_mul_of_nonneg_right hgM ht0]
  have hsum : lam / 2 * ∑ β, ‖u β‖ ^ 2 ≤ (lam / 2 * T + F + M * S) * T := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun β _ ↦ hcomp β
  have hCS : S ^ 2 ≤ (Fintype.card κ + 1) * ∑ β, ‖u β‖ ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun β ↦ ‖u β‖)).trans
      (mul_le_mul_of_nonneg_right (by simp) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hqS : q * S ^ 2 ≤ lam / 2 * ∑ β, ‖u β‖ ^ 2 := by
    calc q * S ^ 2 ≤ q * ((Fintype.card κ + 1) * ∑ β, ‖u β‖ ^ 2) := by gcongr
      _ = lam / 2 * ∑ β, ‖u β‖ ^ 2 := by simp only [q]; field_simp
  refine le_mul_of_mul_sq_le hq (by positivity) hM0 (_root_.add_nonneg hT0 hF0) ?_
  nlinarith [mul_nonneg hM0 hS0, mul_nonneg (mul_nonneg hM0 hS0) hF0, mul_nonneg hT0 hF0,
    mul_nonneg hlam.le (mul_nonneg hT0 hF0), mul_nonneg hlam.le (sq_nonneg F), sq_nonneg F]

end TauCeti.PDE
