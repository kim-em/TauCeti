/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Fredholm.MethodOfContinuity
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.WeakLimit
import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Compactness
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Reflexive
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.WeakConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{2,p}` Dirichlet problem for coefficients of vanishing mean oscillation

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,1}` graph boundary
({name}`Set.HasC11GraphBoundary`), and let

$$`L u = \operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u\rangle + c u`

have principal coefficients $`A` that are bounded and of vanishing mean oscillation on
$`\mathbb{R}^{n+1}` and uniformly elliptic on a neighbourhood of $`\overline{\Omega}`, neither
symmetric nor continuous in general, and lower-order coefficients $`b`, $`c` that are bounded and
measurable with $`c \le 0`. For every exponent $`1 < p < \infty` this file proves:

* *Unique solvability*
  ({forward}`TauCeti.PDE.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`):
  for every $`f \in L^p(\Omega)` the problem $`L u = f` almost everywhere in $`\Omega`,
  $`u \in W^{1,p}_0(\Omega)`, has exactly one solution $`u \in W^{2,p}(\Omega)`.
* *The a priori estimate*
  ({forward}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`):
  every $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` satisfies
  $`\|u\|_{W^{2,p}(\Omega)} \le C \|L u\|_{L^p(\Omega)}`.
* *The a priori estimate uniformly in the VMO modulus*
  ({forward}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le`):
  for every function $`\eta` with $`\eta(r) \to 0` as $`r \to 0^+`, one constant $`C` gives
  $`\|u\|_{W^{2,p}(\Omega)} \le C \|L u\|_{L^p(\Omega)}` for all coefficient fields $`A` with
  ellipticity constant $`\lambda`, bound $`\Lambda` and VMO modulus $`\eta_A \le \eta`, all $`b`
  with $`\|b\| \le \beta`, and all $`c \le 0` with $`|c| \le \kappa`. For $`b = 0` and
  $`p \ge n + 1`
  ({forward}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_vmoModulus_le`)
  there is a threshold $`\delta > 0` such that for every radius $`r_0 > 0` one constant serves all
  fields with $`\eta_A(r_0) \le \delta`. With a drift $`\|b\| \le \beta` the same holds for
  $`p \ge n + 1`
  ({forward}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le`).
  For every $`1 < p < \infty`, with a drift, a single-radius estimate whose threshold depends on
  $`r_0` is in
  {module -checked}`TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.SmallMeanOscillation`
  ({name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.SmallMeanOscillation")}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`),
  with its normalized form beside it.
* *The normalized threshold estimate, for $`p \ge n + 1`*: the threshold estimate with a drift as
  $`\lambda \|u\|_{W^{2,p}(\Omega)} \le C \|L u\|_{L^p(\Omega)}`, for all $`\lambda > 0` at once,
  where $`\delta` and $`C` depend on the coefficients only through the ellipticity ratio
  $`\Lambda / \lambda \le K`, the normalized bounds $`\|b\| / \lambda \le \beta` and
  $`|c| / \lambda \le \kappa` and the normalized VMO modulus $`\eta_A(r_0) / \lambda \le \delta`.
  This is
  {forward}`TauCeti.PDE.exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le`.
* *The normalized estimate uniformly in the VMO modulus, for every $`p`*: the estimate uniform in
  the VMO modulus as $`\lambda \|u\|_{W^{2,p}(\Omega)} \le C \|L u\|_{L^p(\Omega)}`, for all
  $`\lambda > 0` at once, where $`C` depends on the coefficients only through the ellipticity
  ratio $`\Lambda / \lambda \le K`, the normalized bounds $`\|b\| / \lambda \le \beta` and
  $`|c| / \lambda \le \kappa` and the normalized VMO modulus $`\eta_A / \lambda \le \eta`. This is
  {forward}`TauCeti.PDE.exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le`.

This is Chiarenza–Frasca–Longo's Theorem 4.4, for nonsymmetric coefficients with lower-order terms
and in every dimension; for continuous $`A` it is Gilbarg–Trudinger's Lemma 9.17 and Theorem 9.15
({name}`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq` and
{name}`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).

## The argument

* *Large exponents.* For $`n + 1 < p`, Morrey's embedding makes a solution $`u` of $`L u = 0`
  continuous on $`\overline{\Omega}`, vanishing on $`\partial\Omega`, and the
  Aleksandrov–Bakelman–Pucci maximum principle with a drift
  ({name}`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic`)
  gives $`u = 0`. The global estimate $`\|u\| \le C (\|L u\| + \|u\|_{L^p})`
  ({name}`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), Rellich–Kondrachov
  on the Lipschitz domain $`\Omega` and uniqueness remove $`\|u\|_{L^p}` by Peetre's argument
  ({name}`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`). Along
  $`L_t = (1 - t) \Delta + t L`, $`t \in [0, 1]`, the coefficients $`(1 - t) I + t A`, $`t b`,
  $`t c` are of the same kind, so each $`L_t` is bounded below on
  $`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)`. The Laplacian is onto $`L^p(\Omega)` from that space
  ({name}`TauCeti.exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`),
  and the method of continuity
  ({name}`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`)
  passes this to $`L`.
* *Every exponent.* For $`p \le n + 1` a solution of $`L u = 0` need not be continuous, so the
  maximum principle does not apply, and uniqueness comes from solvability at a large exponent
  instead. Each $`L_t` still satisfies the global estimate with the compact error
  $`\|u\|_{L^p}`. A simple function $`g` lies in $`L^q(\Omega)` for $`q = \max(p, n + 2)`, so
  $`L_t u = g` has a solution in $`W^{2,q}(\Omega) \cap W^{1,q}_0(\Omega)` by the first step,
  which lies in $`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` since $`\Omega` has finite measure
  ({name}`TauCeti.Wkp.ofExponentLEL`). The simple functions are dense in $`L^p(\Omega)`, and the
  Laplacian is injective on $`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)`
  ({name}`TauCeti.eq_zero_of_trace_iteratedGradient_eq_zero_of_hasC11GraphBoundary`), so the
  method of continuity for estimates with a compact error
  ({name}`ContinuousLinearMap.existsUnique_mem_apply_eq_of_compact_estimate_lineMap`) makes $`L`
  bijective: each $`L_t` is onto, hence Fredholm, and its index $`\dim \ker L_t` is constant along
  the segment, equal to that of the injective Laplacian.
* *Uniformity in the coefficients.* Peetre's argument gives a constant for one field $`A` at a
  time. For $`p \ge n + 1` the compact error $`\|u\|_{L^p}` is instead removed quantitatively: by
  Morrey's embedding $`u` is continuous on $`\overline{\Omega}` and zero on $`\partial\Omega`, and
  the Aleksandrov–Bakelman–Pucci estimate bounds $`\sup |u|`, hence $`\|u\|_{L^p}`, by
  $`C \|L u\|_{L^p}` with $`C` depending only on $`\Omega`, $`p` and $`\lambda`
  ({name}`TauCeti.exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_isLipschitzDomain`).
  With the estimate $`\|u\| \le C (\|L u\| + \|u\|_{L^p})`, uniform in the VMO modulus
  ({name}`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`), this gives
  the estimate uniform in the VMO modulus. With a drift, the Aleksandrov–Bakelman–Pucci estimate
  with a drift plays the same role, and its constant depends only on $`\Omega`, $`p`, $`\lambda`
  and the bound on $`b`. For every $`p`, the compact error is removed by compactness over the
  coefficients instead. If the estimate failed, there would be solutions $`u_k` with
  $`\|u_k\| = 1` and $`L_k u_k \to 0`. Fields with a common VMO modulus have an almost everywhere
  convergent subsequence whose limit $`A_0` is of the same kind
  ({name}`TauCeti.PDE.exists_memVMO_and_subseq_tendsto_ae_of_vmoModulus_le`), the bounded $`c_k`
  and $`b_k` have weak-\* limits $`c` with $`-\kappa \le c \le 0` and $`b` with
  $`\|b\| \le \beta`
  ({name}`MeasureTheory.Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le` and
  {name}`MeasureTheory.Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le`), and the
  $`u_k` have a weak limit $`u` in the reflexive space $`W^{2,p}(\Omega)`, with values and
  gradients converging in $`L^p(\Omega)` by Rellich–Kondrachov. Then $`c_k u_k \to c u` and
  $`\langle b_k, \nabla u_k\rangle \to \langle b, \nabla u\rangle` weakly in $`L^p(\Omega)`
  ({name}`MeasureTheory.Lp.tendsto_toWeakSpace_of_ae_eq_mul` and
  {name}`MeasureTheory.Lp.tendsto_toWeakSpace_of_ae_eq_inner`), so $`u` solves
  $`\operatorname{tr}(A_0 \circ D^2 u) + \langle b, \nabla u\rangle + c u = 0`
  ({name}`TauCeti.PDE.ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace`) and lies in
  $`W^{1,p}_0(\Omega)`, hence $`u = 0` by uniqueness, while the estimate with the compact error
  keeps $`\|u\|_{L^p}` away from zero.

## References

* F. Chiarenza, M. Frasca, P. Longo, _$`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients_, Trans. Amer. Math. Soc. *336* (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 5.2 (the method of continuity), Theorem 9.1 (the Aleksandrov–Bakelman–Pucci estimate),
  Theorem 9.15 and Lemma 9.17.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The coefficients $`(1 - t) I + t A`, $`t b` and $`t c` of $`(1 - t) \Delta + t L`,
$`t \in [0, 1]`, satisfy the hypotheses on {lean}`A`, {lean}`b` and $`c`, with the bounds
{lean}`max 1 Λ` and $`\min(1, \lambda)` on the principal part. -/
private theorem lineMap_coefficients {Omega : Opens E} {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E} {lam : ℝ}
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemVMO (fun x => (1 - t) • ContinuousLinearMap.id ℝ E + t • A x) volume ∧
      (∀ y, ‖(1 - t) • ContinuousLinearMap.id ℝ E + t • A y‖ ≤ max 1 Λ) ∧
      (∀ y ∈ W, ∀ ξ,
        min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪((1 - t) • ContinuousLinearMap.id ℝ E + t • A y) ξ, ξ⟫_ℝ) ∧
      AEStronglyMeasurable (fun x => t • b x) (volume.restrict (Omega : Set E)) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖t • b x‖ ≤ β) ∧
      AEStronglyMeasurable (fun x => t * c₀ x) (volume.restrict (Omega : Set E)) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), |t * c₀ x| ≤ κ) ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E), t * c₀ x ≤ 0 :=
  ⟨(memVMO_const _).add (hA.const_smul t),
    fun y => by simpa using ContinuousLinearMap.norm_one_sub_smul_id_add_smul_le (hAΛ y) ht,
    fun y hy => ContinuousLinearMap.min_one_mul_norm_sq_le_inner_one_sub_smul_id_add_smul_apply
      (hell y hy) ht,
    hb.const_smul t,
    hbβ.mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg (b x), ht.2],
    hc.const_mul t,
    hcκ.mono fun x hx => abs_mul_le_of_abs_le_one ((abs_of_nonneg ht.1).trans_le ht.2) hx,
    hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx⟩

/-- On a bounded open set with $`C^{1,1}` graph boundary, which is a Lipschitz domain, the
inclusion $`W^{2,p}(\Omega) \to L^p(\Omega)` is compact (Rellich–Kondrachov). -/
private theorem isCompactOperator_valueL_of_hasC11GraphBoundary {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary) :
    IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Omega) (p := p) 2) :=
  isCompactOperator_valueL_of_isLipschitzDomain
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ 1

/-- The Laplacian $`T_0 u = tr D^2u` and the operator
$`T_1 u = \operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u` as continuous linear
maps $`W^{2,p}(\Omega) \to L^p(\Omega)`, the endpoints of the segment along which the method of
continuity runs. -/
private theorem exists_laplacian_and_traceCLM_comp_add_inner_add_mul {Omega : Opens E}
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {b : E → E}
    {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ T₀ T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E)),
      (∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x)) ∧
      ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x := by
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E) (Λ := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (b := 0)
    (β := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  exact ⟨T₀, T₁, fun u => (hT₀ u).mono fun x hx => by simpa using hx, hT₁⟩

/-- Peetre's argument for the Dirichlet problem with VMO coefficients: uniqueness of solutions in
$`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` turns the global estimate with an $`L^p` error into the a
priori estimate $`\|u\| \le C \|L u\|`. -/
private theorem exists_norm_le_of_memVMO_of_eq_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (huniq : ∀ u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = 0) → u = 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  -- Theorem 9.14 for VMO coefficients.
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry hA
    hAΛ hW hΩW hlam hell hb hbβ hc hcκ
  -- `T` is injective on zero boundary values, hence bounded below there.
  obtain ⟨κ', hκ', hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator
    (isCompactOperator_valueL_of_hasC11GraphBoundary hΩ hbdry) T
    (fun u hu0 => hD u (T u) hu0 ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u _).1 rfl))
    (fun u hu0 hTu => huniq u hu0 (by
      filter_upwards [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u 0).1 hTu,
        Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h1 h2
      exact h1.trans h2))
  refine ⟨κ'⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u f).2 heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ']
  linarith

/-- The a priori estimate for the Dirichlet problem with VMO coefficients for $`n + 1 < p`, where
the Aleksandrov–Bakelman–Pucci maximum principle gives uniqueness. -/
private theorem exists_norm_le_of_memVMO_of_lt (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hell' : ∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun y hy =>
      hell y (hΩW (subset_closure hy))
  exact exists_norm_le_of_memVMO_of_eq_zero ((Nat.one_le_cast.2 (Nat.le_add_left 1 n)).trans_lt hpn)
    hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ fun u hu0 heq =>
      eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic
        (by rw [finrank_euclideanSpace_fin]; exact hpn.le) hp_top hΩ hL hlam hell' hbβ hc0 hu0 heq

/-- The Dirichlet problem in $`W^{2,p}` for VMO coefficients for $`n + 1 < p`, by the method of
continuity from the Laplacian: if $`T_0` and $`T_1` realize $`\Delta` and $`L` on
$`W^{2,p}(\Omega)`, each $`(1 - t) T_0 + t T_1`, the operator with coefficients $`(1 - t) I + t A`,
$`t b` and $`t c`, is bounded below on $`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)`. -/
private theorem existsUnique_of_memVMO_of_lt (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃! u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x := by
  have hp : 1 < p := (Nat.one_le_cast.2 (Nat.le_add_left 1 n)).trans_lt hpn
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, T₁, hT₀', hT₁⟩ :=
    exists_laplacian_and_traceCLM_comp_add_inner_add_mul (p := p) hA hAΛ hb hbβ hc hcκ
  -- Each `(1 - t) T₀ + t T₁` is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the Laplacian
  -- `T₀` is onto from it, so by the method of continuity `T₁` is bijective from it.
  refine (existsUnique_congr fun u => and_congr_right fun _ =>
    eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1
    (existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap (T₀ := T₀)
      (fun t ht => ?_) (fun g => ?_) f)
  · obtain ⟨hAt, hAtΛ, hellt, hbt, hbtβ, hct, hctκ, hct0⟩ :=
      lineMap_coefficients hA hAΛ hell hb hbβ hc hcκ hc0 ht
    obtain ⟨C, hC⟩ := exists_norm_le_of_memVMO_of_lt hpn hp_top hΩ hbdry hAt hAtΛ hW hΩW
      (lt_min one_pos hlam) hellt hbt hbtβ hct hctκ hct0
    exact ⟨C, fun u hu0 => hC u _ hu0
      (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀' hT₁ t u)⟩
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
      hp hp_top hΩ hbdry g
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hT₀' u, hu] with x h₁ h₂
  rw [h₁, h₂]

/-- Along the segment from the Laplacian {lean}`T₀` to
$`T_1 u = \operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u`, each
$`(1 - t) T_0 + t T_1` satisfies the global estimate with the compact error $`\|u\|_{L^p}` on
$`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)`, as the operator with coefficients $`(1 - t) I + t A`,
$`t b` and $`t c`. -/
private theorem exists_norm_le_mul_norm_lineMap_apply_add_norm_valueL (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T₀ T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ D : ℝ, ∀ u ∈ firstOrderW1p0Submodule volume Omega p 1,
      ‖u‖ ≤ D * (‖AffineMap.lineMap T₀ T₁ t u‖ + ‖valueL 2 u‖) := by
  obtain ⟨hAt, hAtΛ, hellt, hbt, hbtβ, hct, hctκ, -⟩ :=
    lineMap_coefficients hA hAΛ hell hb hbβ hc hcκ hc0 ht
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry
    hAt hAtΛ hW hΩW (lt_min one_pos hlam) hellt hbt hbtβ hct hctκ
  refine ⟨D, fun u hu0 => ?_⟩
  rw [valueL_apply]
  exact hD u _ (mem_firstOrderW1p0Submodule.1 hu0)
    (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t u)

/-- Along the segment from the Laplacian {lean}`T₀` to
$`T_1 u = \operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u`, each
$`(1 - t) T_0 + t T_1` maps $`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` onto the simple functions:
such a datum lies in $`L^q(\Omega)` for an exponent $`q \ge p` above $`n + 1`, where the problem is
solvable, and lowering the exponent of the solution from $`q` to {lean}`p` keeps its boundary values
and its derivatives. -/
private theorem exists_mem_firstOrderW1p0Submodule_lineMap_apply_eq_of_mem_simpleFunc
    (hp_top : p ≠ ⊤)
    {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T₀ T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {g : Lp ℝ p (volume.restrict (Omega : Set E))}
    (hg : g ∈ Lp.simpleFunc ℝ p (volume.restrict (Omega : Set E))) :
    ∃ u ∈ firstOrderW1p0Submodule volume Omega p 1, AffineMap.lineMap T₀ T₁ t u = g := by
  obtain ⟨hAt, hAtΛ, hellt, hbt, hbtβ, hct, hctκ, hct0⟩ :=
    lineMap_coefficients hA hAΛ hell hb hbβ hc hcκ hc0 ht
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The exponent `q = max p (n + 2)`.
  set q : ℝ≥0∞ := max p ((n + 2 : ℕ) : ℝ≥0∞)
  have : Fact (1 ≤ q) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans (le_max_left _ _)⟩
  have hpq : p ≤ q := le_max_left _ _
  have hgq : MemLp g q (volume.restrict (Omega : Set E)) :=
    ((SimpleFunc.memLp_top _ _).ae_eq
      (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩)).mono_exponent le_top
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ := existsUnique_of_memVMO_of_lt
    ((Nat.cast_lt.2 (Nat.lt_succ_self (n + 1))).trans_le (le_max_right _ _))
    (max_ne_top hp_top (ENNReal.natCast_ne_top _)) hΩ hbdry hAt hAtΛ hW hΩW
    (lt_min one_pos hlam) hellt hbt hbtβ hct hctκ hct0 (hgq.toLp g)
  -- Lower the exponent of the solution from `q` to `p`.
  set v := ofExponentLEL hpq 2 u
  refine ⟨v, mem_firstOrderW1p0Submodule.2 (firstOrder_ofExponentLEL_mem_w1p0Submodule hpq hu0),
    Lp.ext ?_⟩
  filter_upwards [ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t v,
    iteratedGradient_ofExponentLEL_ae hpq 1 u, iteratedGradient_lowerOrder_ofExponentLEL_ae hpq 0 u,
    value_ofExponentLEL_ae hpq 2 u, hu,
    hgq.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [← h₁, h₂, h₃, h₄, h₅, h₆]

/-- *The Dirichlet problem in $`W^{2,p}` for VMO coefficients* (Chiarenza–Frasca–Longo, Theorem
4.4). Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,1}` graph boundary
({name}`Set.HasC11GraphBoundary`), and let $`1 < p < \infty`. Let {lean}`A` be a field of
endomorphisms of $`\mathbb{R}^{n+1}` of vanishing mean oscillation, neither symmetric nor continuous
in general, bounded by {lean}`Λ` and elliptic with constant $`\lambda > 0` on an open set {lean}`W`
containing $`\operatorname{closure}(\Omega)`; let {lean}`b` and $`c` be measurable and bounded on
$`\Omega`, with $`c \le 0`. Then for every $`f \in L^p(\Omega)` there is exactly one
$`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` with
$`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = f` almost everywhere on
$`\Omega`. Its norm is bounded by a multiple of $`\|f\|`
({forward}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`).
-/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃! u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x := by
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, T₁, hT₀', hT₁⟩ :=
    exists_laplacian_and_traceCLM_comp_add_inner_add_mul (p := p) hA hAΛ hb hbβ hc hcκ
  -- The Laplacian `T₀` is injective on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`.
  have hinj : ∀ u ∈ firstOrderW1p0Submodule volume Omega p 1, T₀ u = 0 → u = 0 := by
    intro u hu0 hu
    refine eq_zero_of_trace_iteratedGradient_eq_zero_of_hasC11GraphBoundary hp hp_top hΩ hbdry
      (mem_firstOrderW1p0Submodule.1 hu0) ?_
    filter_upwards [hT₀' u, Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h₁ h₂
    rw [← h₁, hu, h₂, Pi.zero_apply]
  -- By the method of continuity for estimates with a compact error, `T₁` is bijective.
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    ContinuousLinearMap.existsUnique_mem_apply_eq_of_compact_estimate_lineMap
      (firstOrderW1p0Submodule volume Omega p 1)
      (isCompactOperator_valueL_of_hasC11GraphBoundary hΩ hbdry)
      (fun t ht => exists_norm_le_mul_norm_lineMap_apply_add_norm_valueL hp hp_top hΩ hbdry hA hAΛ
        hW hΩW hlam hell hb hbβ hc hcκ hc0 hT₀' hT₁ ht)
      (Lp.simpleFunc.dense hp_top)
      (fun t ht g hg => exists_mem_firstOrderW1p0Submodule_lineMap_apply_eq_of_mem_simpleFunc hp_top
        hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ hc0 hT₀' hT₁ ht hg) hinj f
  refine ⟨u, ⟨mem_firstOrderW1p0Submodule.1 hu0,
    (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1 hu⟩, fun v ⟨hv0, hv⟩ => ?_⟩
  exact huniq v ⟨mem_firstOrderW1p0Submodule.2 hv0,
    (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ v f).2 hv⟩

/-- Uniqueness for the homogeneous Dirichlet problem
$`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = 0`,
$`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)`, with principal coefficients of vanishing mean
oscillation. -/
private theorem eq_zero_of_traceCLM_comp_add_inner_add_mul_eq_zero_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) {u : Wkp volume Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = 0) :
    u = 0 := by
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  -- `u` and `0` both solve the problem with datum `0`.
  refine (existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ hc0 0).unique
    ⟨hu0, ?_⟩
    ⟨by rw [← firstOrderL_apply, map_zero]; exact zero_mem _,
      (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae 0 0).1 (map_zero T)⟩
  filter_upwards [heq, Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h₁ h₂
  rw [h₁, h₂, Pi.zero_apply]

/-- *The a priori estimate for the Dirichlet problem with VMO coefficients* (Chiarenza–Frasca–Longo,
Theorem 4.4; Gilbarg–Trudinger, Lemma 9.17, for continuous coefficients). Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,1}` graph boundary, and let
$`1 < p < \infty`. Let {lean}`A` be bounded by {lean}`Λ` and of vanishing mean oscillation on all of
$`\mathbb{R}^{n+1}`, and elliptic with constant $`\lambda > 0` on an open set
$`W \supseteq \operatorname{closure}(\Omega)`; let {lean}`b` and $`c` be measurable and bounded on
$`\Omega`, with $`c \le 0`. Then there is $`C` such that every
$`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies $`\|u\|_{W^{2,p}(\Omega)} \le C \|f\|_{L^p(\Omega)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ :=
  exists_norm_le_of_memVMO_of_eq_zero hp hp_top hΩ hbdry hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ
    fun _ hu0 heq => eq_zero_of_traceCLM_comp_add_inner_add_mul_eq_zero_of_memVMO hp hp_top hΩ hbdry
      hA hAΛ hW hΩW hlam hell hb hbβ hc hcκ hc0 hu0 heq

/-- The last step of the estimates uniform in the VMO modulus: the a priori estimate
$`\|u\| \le C (\|f\| + \|u\|_{L^p})` and the bound $`\|u\|_{L^p} \le D \|f\|` give
$`\|u\| \le \max C 0 (1 + D) \|f\|`. -/
private theorem le_max_mul_one_add_mul_of_le_mul_add {a v g C D : ℝ} (hu : a ≤ C * (g + v))
    (hv : v ≤ D * g) (hg : 0 ≤ g) (hv0 : 0 ≤ v) : a ≤ max C 0 * (1 + D) * g :=
  calc a ≤ max C 0 * (g + v) :=
        hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ ≤ max C 0 * (g + D * g) := by gcongr
    _ = max C 0 * (1 + D) * g := by ring

/-- *The a priori estimate for the Dirichlet problem with a drift, uniformly in the VMO modulus, for
$`p \ge n + 1`* (Chiarenza–Frasca–Longo, Theorem 4.4). Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a
bounded open set with $`C^{1,1}` graph boundary, let {lean}`W` be an open set containing the closure
of $`\Omega`, let $`n + 1 \le p < \infty` with $`1 < p`, and fix $`\lambda > 0` and bounds
{lean}`Λ`, {lean}`β`, {lean}`κ`. There is a threshold $`\delta > 0` such that for every radius
$`r_0 > 0` there is a constant $`C` with the following property. Let $`A` be a measurable field of
endomorphisms of $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, bounded by
{lean}`Λ` on $`\mathbb{R}^{n+1}` and elliptic with constant $`\lambda` on {lean}`W`, whose VMO
modulus satisfies $`\eta_A(r_0) \le \delta`, and let $`b`, $`c` be measurable with
$`\|b\| \le \beta`, $`|c| \le \kappa` and $`c \le 0` almost everywhere on $`\Omega`. Then every
$`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|u\|_{W^{2,p}(\Omega)} \le C \|f\|_{L^p(\Omega)}`.

The threshold depends only on $`\Omega`, {lean}`W`, {lean}`p`, $`\lambda`, {lean}`Λ`, {lean}`β` and
{lean}`κ`, and the constant only on these and $`r_0`: one constant serves for all coefficient fields
sharing a VMO modulus, which is how the constant of Chiarenza–Frasca–Longo depends on the
coefficients. The compact error $`\|u\|_{L^p}` of the global estimate is removed by the
Aleksandrov–Bakelman–Pucci estimate with a drift, which needs {lean}`p` at least the dimension
$`n + 1`. For every $`1 < p < \infty`, with a constant depending on a whole VMO modulus, see
{forward}`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le`;
with a threshold and a constant depending on a single radius $`r_0`, see
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.SmallMeanOscillation")}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`
in {module -checked}`TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.SmallMeanOscillation`; for a
single field of vanishing mean oscillation see
{name}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`.
-/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le
    (hp : 1 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * ‖f‖ := by
  -- The a priori estimate with the compact error `‖u‖_{Lᵖ}`, uniformly in the VMO modulus.
  obtain ⟨δ, hδ, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry hW hΩW Λ hlam β κ
  -- The Aleksandrov–Bakelman–Pucci bound `‖u‖_{Lᵖ} ≤ D ‖f‖_{Lᵖ}`, uniformly in the coefficients.
  obtain ⟨D, hD⟩ :=
    exists_norm_value_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_isLipschitzDomain
      hp_top (by rwa [finrank_euclideanSpace_fin])
      (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ hlam β
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨max C 0 * (1 + D),
    fun {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  have hu := hC hAm hAΛ hell hη hb hbβ hc hcκ u f hu0 heq
  have hv := hD ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx =>
    hell x (hΩW (subset_closure hx))) hbβ hc0 u f hu0 heq
  exact le_max_mul_one_add_mul_of_le_mul_add hu hv (norm_nonneg _) (norm_nonneg _)

/-- *The a priori estimate for the Dirichlet problem, uniformly in the VMO modulus, for
$`p \ge n + 1`* (Chiarenza–Frasca–Longo, Theorem 4.4). Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a
bounded open set with $`C^{1,1}` graph boundary, let {lean}`W` be an open set containing the closure
of $`\Omega`, let $`n + 1 \le p < \infty` with $`1 < p`, and fix $`\lambda > 0` and bounds
{lean}`Λ`, {lean}`κ`. There is a threshold $`\delta > 0` such that for every radius $`r_0 > 0` there
is a constant $`C` with the following property. Let $`A` be a measurable field of endomorphisms of
$`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, bounded by {lean}`Λ` on
$`\mathbb{R}^{n+1}` and elliptic with constant $`\lambda` on {lean}`W`, whose VMO modulus satisfies
$`\eta_A(r_0) \le \delta`, and let $`c` be measurable with $`|c| \le \kappa` and $`c \le 0` almost
everywhere on $`\Omega`. Then every $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`tr (A \circ D^2u) + c u = f \in L^p(\Omega)` almost everywhere on $`\Omega` satisfies

$`\|u\|_{W^{2,p}(\Omega)} \le C \|f\|_{L^p(\Omega)}`.

The threshold depends only on $`\Omega`, {lean}`W`, {lean}`p`, $`\lambda`, {lean}`Λ` and {lean}`κ`,
and the constant only on these and $`r_0`: one constant serves for all coefficient fields sharing a
VMO modulus, which is how the constant of Chiarenza–Frasca–Longo depends on the coefficients. This
is the case $`b = 0` of
{name}`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le`.
For every $`1 < p < \infty`, with a constant depending on a whole VMO modulus and with a drift, see
{forward}`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le`.
-/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {c₀ : E → ℝ}, AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le hp
      hpn hp_top hΩ hbdry hW hΩW Λ hlam 0 κ
  refine ⟨δ, hδ, fun hr₀ => (h hr₀).imp
    fun C hC {A} hAm hAΛ hell hη {c₀} hc hcκ hc0 u f hu0 heq => ?_⟩
  exact hC hAm hAΛ hell hη (b := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) hc
    hcκ hc0 u f hu0 (heq.mono fun x hx => by rwa [Pi.zero_apply, inner_zero_left, add_zero])

/-- *The a priori estimate for the Dirichlet problem with a drift, uniformly in the VMO modulus, for
$`p \ge n + 1`, with constants depending on the coefficients only through the ellipticity ratio*
(Chiarenza–Frasca–Longo, Theorem 4.4). Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open
set with $`C^{1,1}` graph boundary, let {lean}`W` be an open set containing the closure of
$`\Omega`, let $`n + 1 \le p < \infty` with $`1 < p`, and fix a bound {lean}`K` on the ellipticity
ratio and bounds {lean}`β`, {lean}`κ` on the normalized lower-order coefficients. There is a
threshold $`\delta > 0` such that for every radius $`r_0 > 0` there is a constant $`C` with the
following property. Let $`\lambda > 0`, let $`A` be a measurable field of endomorphisms of
$`\mathbb{R}^{n+1}`, bounded by $`K \lambda` on $`\mathbb{R}^{n+1}` and elliptic with constant
$`\lambda` on {lean}`W`, whose VMO modulus satisfies $`\eta_A(r_0) \le \lambda \delta`, and let
$`b`, $`c` be measurable with $`\|b\| \le \beta \lambda`, $`|c| \le \kappa \lambda` and $`c \le 0`
almost everywhere on $`\Omega`. Then every $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\lambda \|u\|_{W^{2,p}(\Omega)} \le C \|f\|_{L^p(\Omega)}`.

The threshold depends only on $`\Omega`, {lean}`W`, {lean}`p`, {lean}`K`, {lean}`β` and {lean}`κ`,
and the constant only on these and $`r_0`, not on $`\lambda`. This is the normalized form of
{name}`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le`:
the equation is invariant under dividing $`A`, $`b`, $`c` and $`f` by $`\lambda`, which turns the
coefficients into ones with ellipticity constant $`1`, bound {lean}`K`, VMO modulus
$`\eta_A / \lambda`, $`\|b\| / \lambda \le \beta` and $`|c| / \lambda \le \kappa`. The factor
$`\lambda` in the conclusion cannot be dropped: for $`A = \lambda I` and $`b = 0`, $`c = 0` the
solution of $`\lambda \Delta u = f` is $`\lambda^{-1}` times that of $`\Delta u = f`. -/
theorem
exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le
    (hp : 1 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (K : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ K * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lam * ‖u‖ ≤ C * ‖f‖ := by
  -- The estimate for ellipticity constant `1`, applied to the coefficients and data divided by `λ`.
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le hp
      hpn hp_top hΩ hbdry hW hΩW K one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcκ heq
  exact mul_norm_le_of_norm_le_mul_norm_inv_smul hlam
    (hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x) (hAm.const_smul _)
      (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ' (hc.const_mul _) hcκ'
      (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hlam).le hx) u _ hu0 heq')

/-- If {lean}`u` solves $`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = f`,
then $`a \cdot u` solves it with datum $`a \cdot f`. -/
private theorem ae_traceCLM_comp_add_inner_add_mul_smul_eq {Omega : Opens E}
    {A : E → E →L[ℝ] E} (hA : AEStronglyMeasurable A volume) {Λ : ℝ} (hAΛ : ∀ y, ‖A y‖ ≤ Λ)
    {b : E → E} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E))) {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E))) {κ : ℝ}
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) {u : Wkp volume Omega p 2}
    {f : Lp ℝ p (volume.restrict (Omega : Set E))}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) (a : ℝ) :
    ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 (a • u) x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 (a • u)) x⟫_ℝ + c₀ x * value 2 (a • u) x =
          (a • f) x := by
  -- The operator is a continuous linear map `T : W^{2,p}(Ω) → Lᵖ(Ω)`, which commutes with `a • ·`.
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.restrict (ae_of_all _ hAΛ) hb hbβ hc hcκ
  have key := eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT
  exact (key _ _).1 (by rw [map_smul, (key u f).2 heq])

/-- *The limit equation.* Let $`u_k` solve
$`\operatorname{tr}(A_k \circ D^2 u_k) + \langle b_k, \nabla u_k\rangle + c_k u_k = f_k` with
$`f_k \to 0` in $`L^p(\Omega)`, where $`\|A_k\| \le \Lambda` and $`A_k \to A_0` almost
everywhere, and the $`b_k` and $`c_k` are bounded in $`L^\infty(\Omega)` and converge weak-\* to
$`b_0` and $`c_0`. If $`u_k \to u_0` weakly in $`W^{2,p}(\Omega)` and the values and gradients
converge in $`L^p(\Omega)`, then
$`\operatorname{tr}(A_0 \circ D^2 u_0) + \langle b_0, \nabla u_0\rangle + c_0 u_0 = 0` almost
everywhere on $`\Omega`. -/
private theorem ae_traceCLM_comp_add_inner_add_mul_eq_zero_of_tendsto (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} {A : ℕ → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hAm : ∀ k, AEStronglyMeasurable (A k) volume) {Λ : ℝ} (hAΛ : ∀ k y, ‖A k y‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂volume, Tendsto (fun k => A k x) atTop (𝓝 (A₀ x))) {b : ℕ → E → E}
    {B : ℝ≥0} (hbB : ∀ k, eLpNorm (b k) ∞ (volume.restrict (Omega : Set E)) ≤ B) {b₀ : E → E}
    (hb₀ : MemLp b₀ ∞ (volume.restrict (Omega : Set E)))
    (hblim : ∀ Ψ : Lp E 1 (volume.restrict (Omega : Set E)),
      Tendsto (fun k => ∫ x, ⟪b k x, Ψ x⟫_ℝ ∂volume.restrict (Omega : Set E)) atTop
        (𝓝 (∫ x, ⟪b₀ x, Ψ x⟫_ℝ ∂volume.restrict (Omega : Set E))))
    {c : ℕ → E → ℝ} {C : ℝ≥0}
    (hcC : ∀ k, eLpNorm (c k) ∞ (volume.restrict (Omega : Set E)) ≤ C) {c₀ : E → ℝ}
    (hc₀ : MemLp c₀ ∞ (volume.restrict (Omega : Set E)))
    (hclim : ∀ ψ : Lp ℝ 1 (volume.restrict (Omega : Set E)),
      Tendsto (fun k => ∫ x, c k x * ψ x ∂volume.restrict (Omega : Set E)) atTop
        (𝓝 (∫ x, c₀ x * ψ x ∂volume.restrict (Omega : Set E))))
    {u : ℕ → Wkp volume Omega p 2} {u₀ : Wkp volume Omega p 2}
    (hu : Tendsto (fun k => toWeakSpace ℝ _ (u k)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hval : Tendsto (fun k => value 2 (u k)) atTop (𝓝 (value 2 u₀)))
    (hgrad : Tendsto (fun k => iteratedGradient 0 (lowerOrder 1 (u k))) atTop
      (𝓝 (iteratedGradient 0 (lowerOrder 1 u₀))))
    {f : ℕ → Lp ℝ p (volume.restrict (Omega : Set E))} (hf : Tendsto f atTop (𝓝 0))
    (heq : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A k x ∘L iteratedGradient 1 (u k) x) +
        ⟪b k x, iteratedGradient 0 (lowerOrder 1 (u k)) x⟫_ℝ + c k x * value 2 (u k) x =
          f k x) :
    ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A₀ x ∘L iteratedGradient 1 u₀ x) +
        ⟪b₀ x, iteratedGradient 0 (lowerOrder 1 u₀) x⟫_ℝ + c₀ x * value 2 u₀ x = 0 := by
  -- The lower-order terms `⟪bₖ, ∇uₖ⟫ + cₖ uₖ` lie in `Lᵖ(Ω)` and converge weakly to
  -- `⟪b₀, ∇u₀⟫ + c₀ u₀`.
  have hinner {b' : E → E} (hb' : MemLp b' ∞ (volume.restrict (Omega : Set E)))
      (g : Lp E p (volume.restrict (Omega : Set E))) :
      MemLp (fun x => ⟪b' x, g x⟫_ℝ) p (volume.restrict (Omega : Set E)) :=
    hb'.of_bilin (fun v w => ⟪v, w⟫_ℝ) 1 (Lp.memLp g) continuous_inner
      (ae_of_all _ fun x => by simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (b' x) (g x))
  have hD (k : ℕ) := hinner ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
    ((hbB k).trans_lt ENNReal.coe_lt_top))
    (iteratedGradient 0 (lowerOrder 1 (u k)))
  have hD₀ := hinner hb₀ (iteratedGradient 0 (lowerOrder 1 u₀))
  have hM (k : ℕ) : MemLp (c k * ⇑(value 2 (u k))) p (volume.restrict (Omega : Set E)) :=
    MemLp.mul ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
      ((hcC k).trans_lt ENNReal.coe_lt_top) : MemLp (c k) ∞ _) (Lp.memLp _)
  have hM₀ : MemLp (c₀ * ⇑(value 2 u₀)) p (volume.restrict (Omega : Set E)) :=
    hc₀.mul (Lp.memLp _)
  have hDlim := Lp.tendsto_toWeakSpace_of_ae_eq_inner hp_top hbB hblim hgrad
    (fun k => (hD k).coeFn_toLp) hD₀.coeFn_toLp
  have hMlim := Lp.tendsto_toWeakSpace_of_ae_eq_mul hp_top hcC hclim hval
    (fun k => (hM k).coeFn_toLp) hM₀.coeFn_toLp
  have hflim : Tendsto (fun k => toWeakSpace ℝ _ (f k)) atTop (𝓝 (toWeakSpace ℝ _ 0)) :=
    ((toWeakSpaceCLM ℝ _).continuous.tendsto 0).comp hf
  -- Moved to the right-hand side, they join the data, and the principal parts pass to the limit.
  have hlim := ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace hp hu
    (fun k => (hAm k).restrict) (fun k => ae_of_all _ (hAΛ k)) (ae_restrict_of_ae hAlim)
    (b := fun _ _ => (0 : E)) (b₀ := fun _ => 0) (fun _ => aestronglyMeasurable_const) (β := 0)
    (fun _ => ae_of_all _ fun _ => by simp) (ae_of_all _ fun _ => tendsto_const_nhds)
    (c := fun _ _ => 0) (c₀ := fun _ => 0) (fun _ => aestronglyMeasurable_const) (κ := 0)
    (fun _ => ae_of_all _ fun _ => by simp) (ae_of_all _ fun _ => tendsto_const_nhds)
    (f := fun k => f k - (hD k).toLp _ - (hM k).toLp _) (f₀ := 0 - hD₀.toLp _ - hM₀.toLp _)
    (by simpa only [map_sub] using (hflim.sub hDlim).sub hMlim) fun k => by
      filter_upwards [heq k, Lp.coeFn_sub (f k - (hD k).toLp _) ((hM k).toLp _),
        Lp.coeFn_sub (f k) ((hD k).toLp _), (hD k).coeFn_toLp, (hM k).coeFn_toLp]
        with x h₁ h₂ h₃ h₄ h₅
      rw [h₂, Pi.sub_apply, h₃, Pi.sub_apply, h₄, h₅, Pi.mul_apply, ← h₁]
      simp only [inner_zero_left, zero_mul, add_zero]
      ring
  filter_upwards [hlim, Lp.coeFn_sub (0 - hD₀.toLp _) (hM₀.toLp _), Lp.coeFn_sub 0 (hD₀.toLp _),
    hD₀.coeFn_toLp, hM₀.coeFn_toLp, Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₂, Pi.sub_apply, h₃, Pi.sub_apply, h₄, h₅, h₆, Pi.mul_apply] at h₁
  simp only [inner_zero_left, zero_mul, add_zero, Pi.zero_apply, zero_sub] at h₁
  rw [h₁]
  ring

/-- On a bounded open set with $`C^{1,1}` graph boundary, if $`u_k \to u_0` weakly in
$`W^{2,p}(\Omega)`, then the values and the gradients converge in $`L^p(\Omega)`
(Rellich–Kondrachov). -/
private theorem tendsto_value_and_tendsto_iteratedGradient_of_hasC11GraphBoundary
    {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {u : ℕ → Wkp volume Omega p 2}
    {u₀ : Wkp volume Omega p 2}
    (hu : Tendsto (fun k => toWeakSpace ℝ _ (u k)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun k => value 2 (u k)) atTop (𝓝 (value 2 u₀)) ∧
      Tendsto (fun k => iteratedGradient 0 (lowerOrder 1 (u k))) atTop
        (𝓝 (iteratedGradient 0 (lowerOrder 1 u₀))) := by
  have e₁ (v : Wkp volume Omega p 2) : valueL 2 v = value 2 v := valueL_apply 2 v
  have e₂ (v : Wkp volume Omega p 2) :
      iteratedGradientL 0 (lowerOrderL 1 v) = iteratedGradient 0 (lowerOrder 1 v) := by
    rw [lowerOrderL_apply, iteratedGradientL_apply]
  have hlow := ContinuousLinearMap.isDunfordPettis_def.1
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain
      (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin) hΩ
      1).isDunfordPettis hu
  have hval := ContinuousLinearMap.isDunfordPettis_def.1
    (isCompactOperator_valueL_of_hasC11GraphBoundary hΩ hbdry).isDunfordPettis hu
  refine ⟨by simpa only [Function.comp_apply, e₁] using hval, ?_⟩
  simpa only [Function.comp_def, e₂] using
    ((iteratedGradientL (mu := volume) (Omega := Omega) (p := p) 0).continuous.tendsto _).comp hlow

/-- *Compactness of normalized solutions.* Let $`u_k \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` be
bounded and solve
$`\operatorname{tr}(A_k \circ D^2 u_k) + \langle b_k, \nabla u_k \rangle + c_k u_k = f_k` with
$`f_k \to 0` in $`L^p(\Omega)`, for coefficients bounded by {lean}`Λ`, elliptic with constant
$`\lambda` on {lean}`W` and with VMO moduli below {lean}`η`, $`\|b_k\| \le \beta` and
$`-\kappa \le c_k \le 0`. Then the values of a subsequence tend to zero in $`L^p(\Omega)`. -/
private theorem exists_strictMono_tendsto_value_zero (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) {Λ : ℝ≥0} {lam : ℝ} (hlam : 0 < lam) {β κ : ℝ}
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) {A : ℕ → E → E →L[ℝ] E}
    (hAm : ∀ k, AEStronglyMeasurable (A k) volume) (hAΛ : ∀ k y, ‖A k y‖ ≤ Λ)
    (hell : ∀ k, ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A k y ξ, ξ⟫_ℝ)
    (hAη : ∀ k r, vmoModulus (A k) volume r ≤ η r) {b : ℕ → E → E}
    (hb : ∀ k, AEStronglyMeasurable (b k) (volume.restrict (Omega : Set E)))
    (hbβ : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b k x‖ ≤ β) {c : ℕ → E → ℝ}
    (hc : ∀ k, AEStronglyMeasurable (c k) (volume.restrict (Omega : Set E)))
    (hcκ : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E), |c k x| ≤ κ)
    (hc0 : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E), c k x ≤ 0)
    {u : ℕ → Wkp volume Omega p 2} (hbdd : Bornology.IsBounded (range u))
    (hu0 : ∀ k, firstOrder 1 (u k) ∈ w1p0Submodule volume Omega p)
    {f : ℕ → Lp ℝ p (volume.restrict (Omega : Set E))} (hf : Tendsto f atTop (𝓝 0))
    (heq : ∀ k, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A k x ∘L iteratedGradient 1 (u k) x) +
        ⟪b k x, iteratedGradient 0 (lowerOrder 1 (u k)) x⟫_ℝ + c k x * value 2 (u k) x =
          f k x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => value 2 (u (φ k))) atTop (𝓝 0) := by
  -- A subsequence of the principal coefficients converges almost everywhere to a field of the
  -- same class, a further one of the solutions weakly in the reflexive space `W^{2,p}(Ω)`, and
  -- further ones of the zero-order and first-order coefficients weak-* in `L^∞(Ω)`.
  obtain ⟨A₀, hA₀Λ, hA₀ell, hA₀, -, φ₁, hφ₁, hA₁⟩ :=
    exists_memVMO_and_subseq_tendsto_ae_of_vmoModulus_le hAm hAΛ hell hη hAη
  obtain ⟨u₀, φ₂, hφ₂, hu₂⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (Wkp.surjective_inclusionInDoubleDual hp hp_top 2) (hbdd.subset (range_comp_subset_range φ₁ u))
  have hcC (k : ℕ) : eLpNorm (c k) ∞ (volume.restrict (Omega : Set E)) ≤ κ.toNNReal := by
    rw [eLpNorm_exponent_top (hc k)]
    exact eLpNormEssSup_le_of_ae_bound ((hcκ k).mono fun x hx => by rwa [Real.norm_eq_abs])
  have hbB (k : ℕ) : eLpNorm (b k) ∞ (volume.restrict (Omega : Set E)) ≤ β.toNNReal := by
    rw [eLpNorm_exponent_top (hb k)]
    exact eLpNormEssSup_le_of_ae_bound (hbβ k)
  obtain ⟨H, -, φ₃, hφ₃, hH⟩ := Lp.exists_strictMono_tendsto_integral_mul_of_eLpNorm_le
    (μ := volume.restrict (Omega : Set E)) (p := ∞) (q := 1) ENNReal.one_ne_top κ.toNNReal
    fun j => hcC (φ₁ (φ₂ j))
  obtain ⟨b₀, hb₀, -, φ₄, hφ₄, hb₄⟩ := Lp.exists_strictMono_tendsto_integral_inner_of_eLpNorm_le
    (μ := volume.restrict (Omega : Set E)) (p := ∞) (q := 1) ENNReal.one_ne_top β.toNNReal
    fun j => hbB (φ₁ (φ₂ (φ₃ j)))
  set σ : ℕ → ℕ := fun j => φ₁ (φ₂ (φ₃ (φ₄ j)))
  have hσ : StrictMono σ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hu₄ : Tendsto (fun j => toWeakSpace ℝ _ (u (σ j))) atTop (𝓝 (toWeakSpace ℝ _ u₀)) :=
    hu₂.comp (hφ₃.comp hφ₄).tendsto_atTop
  have hH₄ (ψ : Lp ℝ 1 (volume.restrict (Omega : Set E))) :=
    (hH ψ).comp hφ₄.tendsto_atTop
  -- By Rellich's theorem, the values and the gradients converge in `Lᵖ(Ω)`.
  obtain ⟨hval, hgrad⟩ := tendsto_value_and_tendsto_iteratedGradient_of_hasC11GraphBoundary hΩ
    hbdry hu₄
  -- The weak-* limit of the `cₖ` keeps the bounds `-κ ≤ c ≤ 0`.
  have hcM (j : ℕ) : MemLp (c (σ j)) ∞ (volume.restrict (Omega : Set E)) :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 ((hcC _).trans_lt ENNReal.coe_lt_top)
  have hH0 := Lp.ae_le_of_tendsto_integral_mul hcM (Lp.memLp H) hH₄ (b := 0) fun _ => hc0 _
  have hHκ := Lp.ae_abs_le_of_tendsto_integral_mul hcM (Lp.memLp H) hH₄ fun _ => hcκ _
  -- The weak limit solves the homogeneous problem with the limit coefficients, so it vanishes.
  have hlim := ae_traceCLM_comp_add_inner_add_mul_eq_zero_of_tendsto hp hp_top
    (fun j => hAm (σ j)) (fun j => hAΛ (σ j))
    (hA₁.mono fun _ h => h.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop) (fun j => hbB _) hb₀
    hb₄ (fun j => hcC _) (Lp.memLp H) hH₄ hu₄ hval hgrad (hf.comp hσ.tendsto_atTop)
    fun j => heq _
  have hzero : u₀ = 0 := eq_zero_of_traceCLM_comp_add_inner_add_mul_eq_zero_of_memVMO hp hp_top
    hΩ hbdry hA₀ hA₀Λ hW hΩW hlam hA₀ell hb₀.aestronglyMeasurable (ae_le_lpNorm_exponent_top hb₀)
    (Lp.aestronglyMeasurable H) hHκ hH0
    (firstOrder_mem_w1p0Submodule_of_tendsto_toWeakSpace hu₄ (Eventually.of_forall fun _ => hu0 _))
    hlim
  exact ⟨σ, hσ, by simpa [hzero] using hval⟩

/-- *The a priori estimate for the Dirichlet problem, uniformly in the VMO modulus*
(Chiarenza–Frasca–Longo, Theorem 4.4). Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open
set with $`C^{1,1}` graph boundary, let {lean}`W` be an open set containing the closure of
$`\Omega`, let $`1 < p < \infty`, fix $`\lambda > 0` and bounds {lean}`Λ`, {lean}`β`, {lean}`κ`, and
let {lean}`η` be a function with $`\eta(r) \to 0` as $`r \to 0^+`. There is a constant $`C` with the
following property. Let $`A` be a measurable field of endomorphisms of $`\mathbb{R}^{n+1}`, neither
symmetric nor continuous in general, bounded by {lean}`Λ` on $`\mathbb{R}^{n+1}` and elliptic with
constant $`\lambda` on {lean}`W`, whose VMO modulus satisfies $`\eta_A(r) \le \eta(r)` for every
$`r`, let $`b` be a measurable vector field with $`\|b\| \le \beta`, and let $`c` be measurable with
$`|c| \le \kappa` and $`c \le 0`, both almost everywhere on $`\Omega`. Then every
$`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|u\|_{W^{2,p}(\Omega)} \le C \|f\|_{L^p(\Omega)}`.

The constant depends only on $`\Omega`, {lean}`W`, {lean}`p`, $`\lambda`, {lean}`Λ`, {lean}`β`,
{lean}`κ` and {lean}`η`. For every {lean}`p`, with a drift, it depends on the coefficients only
through $`\eta_A(r_0)` at one radius $`r_0`, below a threshold depending on $`r_0`
({name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.SmallMeanOscillation")}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le`,
in {module -checked}`TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.SmallMeanOscillation`). For
$`p \ge n + 1` the threshold does not depend on $`r_0`
({name}`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_vmoModulus_le_of_le`,
and {name}`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_vmoModulus_le`
for $`b = 0`). -/
theorem
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (β κ : ℝ) {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) → (∀ r, vmoModulus A volume r ≤ η r) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * ‖f‖ := by
  -- The estimate with the compact error `‖u‖_{Lᵖ}`, at a radius `r₀` where `η` is below the
  -- threshold.
  obtain ⟨δ, hδ, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry hW hΩW Λ hlam β κ
  obtain ⟨r₀, hηr₀, hr₀⟩ :=
    ((hη.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).and self_mem_nhdsWithin).exists
  obtain ⟨C₀, hC₀⟩ := hunif hr₀
  -- If no constant works, there are solutions `uₖ` with `‖uₖ‖ = 1` and data `‖fₖ‖ < 1 / (k + 1)`.
  by_contra! hcon
  choose A hAm hAΛ hell hAη b c hb hbβ hc hcκ hc0 u f hu0 heq hlt using
    fun k : ℕ => hcon ((k : ℝ) + 1)
  have hupos (k : ℕ) : 0 < ‖u k‖ :=
    (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ‖f k‖).trans_lt (hlt k)
  set v : ℕ → Wkp volume Omega p 2 := fun k => ‖u k‖⁻¹ • u k
  set g : ℕ → Lp ℝ p (volume.restrict (Omega : Set E)) := fun k => ‖u k‖⁻¹ • f k
  have hv (k : ℕ) : ‖v k‖ = 1 := by
    simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hupos k).ne']
  have hg : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hupos k), mul_one_div,
      le_div_iff₀ (by positivity)]
    linarith [hlt k]
  have hv0 (k : ℕ) : firstOrder 1 (v k) ∈ w1p0Submodule volume Omega p := by
    rw [← firstOrderL_apply, map_smul, firstOrderL_apply]
    exact Submodule.smul_mem _ _ (hu0 k)
  have hveq (k : ℕ) := ae_traceCLM_comp_add_inner_add_mul_smul_eq (hAm k) (hAΛ k) (hb k) (hbβ k)
    (hc k) (hcκ k) (heq k) ‖u k‖⁻¹
  -- Along a subsequence the values of `vₖ` tend to zero, against `1 ≤ C₀ (‖gₖ‖ + ‖vₖ‖_{Lᵖ})`.
  obtain ⟨φ, hφm, hφ⟩ := exists_strictMono_tendsto_value_zero hp hp_top hΩ hbdry hW hΩW hlam hη
    hAm hAΛ hell hAη hb hbβ hc hcκ hc0 (isBounded_iff_forall_norm_le.2 ⟨1, by
      rintro _ ⟨k, rfl⟩; exact (hv k).le⟩) hv0 hg hveq
  have hle (j : ℕ) : 1 ≤ C₀ * (‖g (φ j)‖ + ‖value 2 (v (φ j))‖) := by
    rw [← hv (φ j)]
    exact hC₀ (hAm (φ j)) (hAΛ (φ j)) (hell (φ j)) ((hAη (φ j) r₀).trans hηr₀.le) (hb (φ j))
      (hbβ (φ j)) (hc (φ j)) (hcκ (φ j)) _ _ (hv0 (φ j)) (hveq (φ j))
  have hlim : Tendsto (fun j => C₀ * (‖g (φ j)‖ + ‖value 2 (v (φ j))‖)) atTop (𝓝 0) := by
    simpa using ((hg.comp hφm.tendsto_atTop).norm.add hφ.norm).const_mul C₀
  linarith [ge_of_tendsto' hlim hle]

/-- *The a priori estimate for the Dirichlet problem with a drift, uniformly in the VMO modulus,
with a constant depending on the coefficients only through the ellipticity ratio*
(Chiarenza–Frasca–Longo, Theorem 4.4). Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open
set with $`C^{1,1}` graph boundary, let {lean}`W` be an open set containing the closure of
$`\Omega`, let $`1 < p < \infty`, fix a bound {lean}`K` on the ellipticity ratio and bounds
{lean}`β`, {lean}`κ` on the normalized lower-order coefficients, and let {lean}`η` be a function
with $`\eta(r) \to 0` as $`r \to 0^+`. There is a constant $`C` with the following property. Let
$`\lambda > 0`, let $`A` be a measurable field of endomorphisms of $`\mathbb{R}^{n+1}`, bounded by
$`K \lambda` on $`\mathbb{R}^{n+1}` and elliptic with constant $`\lambda` on {lean}`W`, whose VMO
modulus satisfies $`\eta_A(r) \le \lambda \eta(r)` for every $`r`, and let $`b`, $`c` be measurable
with $`\|b\| \le \beta \lambda`, $`|c| \le \kappa \lambda` and $`c \le 0` almost everywhere on
$`\Omega`. Then every $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2 u) + \langle b, \nabla u \rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\lambda \|u\|_{W^{2,p}(\Omega)} \le C \|f\|_{L^p(\Omega)}`.

The constant depends only on $`\Omega`, {lean}`W`, {lean}`p`, {lean}`K`, {lean}`β`, {lean}`κ` and
{lean}`η`, not on $`\lambda`. This is the normalized form of
{name}`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le`:
the equation is invariant under dividing $`A`, $`b`, $`c` and $`f` by $`\lambda`, which turns the
coefficients into ones with ellipticity constant $`1`, bound {lean}`K`, VMO modulus
$`\eta_A / \lambda \le \eta`, $`\|b\| / \lambda \le \beta` and $`|c| / \lambda \le \kappa`. The
factor $`\lambda` in the conclusion cannot be dropped: for $`A = \lambda I` and $`b = 0`, $`c = 0`
the solution of $`\lambda \Delta u = f` is $`\lambda^{-1}` times that of $`\Delta u = f`. -/
theorem
exists_mul_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (K : ℝ≥0) (β κ : ℝ)
    {η : ℝ → ℝ≥0∞} (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ K * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      (∀ r, vmoModulus A volume r ≤ ENNReal.ofReal lam * η r) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lam * ‖u‖ ≤ C * ‖f‖ := by
  -- The estimate for ellipticity constant `1`, applied to the coefficients and data divided by `λ`.
  obtain ⟨C, hC⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_forall_vmoModulus_le
      hp hp_top hΩ hbdry hW hΩW K one_pos β κ hη
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hAη {b c₀} hb hbβ hc hcκ hc0 u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  obtain ⟨hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcκ heq
  exact mul_norm_le_of_norm_le_mul_norm_inv_smul hlam
    (hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x) (hAm.const_smul _)
      (fun y => hAΛ' y (mem_univ y)) hell' (fun r => vmoModulus_inv_smul_le hlam (hAη r))
      (hb.const_smul _) hbβ' (hc.const_mul _) hcκ'
      (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hlam).le hx) u _ hu0 heq')

end PDE

end TauCeti

end
