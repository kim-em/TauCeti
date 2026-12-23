/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Segment
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Solvability and regularity of Krylov's shifted whole-space equation in $`W^{2,p}`

Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`0 < \lambda \le \Lambda`, neither symmetric nor continuous in general, whose operators $`a(x)`
have vanishing mean oscillation, and let $`1 < p < \infty`. This file proves that there is
$`\lambda_0 > 0` such that for every $`\mu \ge \lambda_0` and every $`f \in L^p(\mathbb{R}^{n+1})`
the equation

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere in $`\mathbb{R}^{n+1}`

has exactly one strong solution $`u \in W^{2,p}(\mathbb{R}^{n+1})`
({forward}`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`). Together
with the a priori estimate
{name}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`,

$`\mu \|u\|_{L^p} + \sqrt{\mu} \|\nabla u\|_{L^p} + \|D^2u\|_{L^p} \le C \|f\|_{L^p}`,

this is Krylov's whole-space theorem for $`1 < p < \infty`: for $`\mu` above both thresholds,
$`u \mapsto \sum_{ij} a_{ij} \partial_i \partial_j u - \mu u` is a bijection from
$`W^{2,p}(\mathbb{R}^{n+1})` onto $`L^p(\mathbb{R}^{n+1})` whose inverse obeys the estimate.

The threshold depends on $`a` only through $`\lambda`, $`\Lambda` and its VMO modulus: there are
$`K` and $`\delta > 0`, depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`, such that
$`\lambda_0 = K r_0^{-2}` serves for every locally integrable, uniformly elliptic field $`a` and
every radius $`r_0 > 0` with $`\eta_a(16 r_0) \le \delta`
({forward}`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`). This
is the form of the threshold in the a priori estimate
({name (full := TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le)}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`,
in the TauCeti.PDE namespace), and the statement for coefficients of vanishing mean oscillation
follows by choosing such a radius.

These inverses agree across exponents. For $`1 < p, r < \infty` there is $`\lambda_0 > 0` such that
for $`\mu \ge \lambda_0`, solutions $`u \in W^{2,p}(\mathbb{R}^{n+1})` and
$`w \in W^{2,r}(\mathbb{R}^{n+1})` of the same equation are equal almost everywhere
({forward}`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`). So the
equation improves integrability: if $`u \in W^{2,p}(\mathbb{R}^{n+1})` and
$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u \in L^r`, then $`u \in W^{2,r}(\mathbb{R}^{n+1})`
({forward}`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO`). The
a priori estimate alone gives no such conclusion, since it assumes $`u \in W^{2,r}`. Both thresholds
have the form $`\lambda_0 = K r_0^{-2}` as well, with $`K` and $`\delta` depending only on $`n`,
$`p`, $`r`, $`\lambda` and $`\Lambda`, for every radius $`r_0 > 0` with $`\eta_a(16 r_0) \le \delta`
({forward}`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le`
and
{forward}`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`).
A local strong solution multiplied by a cutoff solves the shifted equation on the whole space, with
the lower-order terms of the cutoff on the right, which is the form in which this regularity applies
to local solutions.

Without the shift this is the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation: a strong solution $`u \in W^{2,p}(\mathbb{R}^{n+1})` of
$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` with $`u, f \in L^r(\mathbb{R}^{n+1})` lies in
$`W^{2,r}(\mathbb{R}^{n+1})`, with the same weak Hessian
({forward}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`). For coefficients
uniformly close to a constant elliptic operator this is
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.IntegrabilityGain")}`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`;
coefficients of vanishing mean oscillation are close to constants only in mean, so the solution
operator of $`\Delta - \mu` alone does not give a contraction. The mean oscillation need only be
small at one radius: $`\eta_a(16 r_0) \le \delta` for some $`r_0 > 0`, with $`\delta` depending only
on $`n`, $`p`, $`r`, $`\lambda` and $`\Lambda`, suffices
({forward}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le`).

## The argument

* *The segment.* The coefficients $`a_t = t a + (1 - t) I`, $`t \in [0, 1]`, are uniformly elliptic
  with the constants $`\min(\lambda, 1)` and $`\max \Lambda 1`. Each $`a_t` differs from $`t a` by a
  constant, so its VMO modulus is $`t \eta_a \le \eta_a`, and the a priori estimate stated in terms
  of the VMO modulus holds for every $`a_t` with one constant above the one threshold $`K r_0^{-2}`
  ({name}`TauCeti.PDE.exists_forall_norm_le_lineMap_of_vmoModulus_le`). No compactness argument
  along the segment is needed.
* *The method of continuity.* For $`\mu > 0` this bounds the $`W^{2,p}` norm of $`u` by
  $`(1 + \mu^{-1}) C \|L_t u\|` uniformly in $`t`. At $`t = 0` the operator is $`\Delta - \mu`,
  which is onto ({name}`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`), so the method of
  continuity
  ({name}`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`,
  on the whole space where every function vanishes on the empty boundary) makes $`L_1` onto, and the
  bound makes it injective.
* *Agreement across exponents.* At $`t = 0` the solutions in $`W^{2,p}` and in $`W^{2,r}` agree,
  since both are convolutions with the heat resolvent kernel
  ({name}`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`). Along the segment, agreement
  passes from one parameter to the next by a contraction whose iterates agree in both spaces, since
  equal values have equal weak Hessians
  ({name}`TauCeti.Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap`, through
  {name}`TauCeti.PDE.value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap`).

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475, Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 5.2 (the method of continuity) and Lemma 9.16 (agreement of solutions across exponents
  by the same iterates, for continuous coefficients).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The segment from $`\Delta - \mu` -/

/-- *The segment with one bound, explicit in the VMO modulus.* For $`1 < p < \infty` and constants
$`\lambda, \Lambda` there are $`K, \delta > 0` with the following property. Let $`a` be locally
integrable and uniformly elliptic with constants $`\lambda, \Lambda`, let $`r_0 > 0` satisfy
$`\eta_a(16 r_0) \le \delta`, and let $`\mu \ge K r_0^{-2}`. Then there are constants $`K', C \ge 0`
such that the operators $`L_0 u = tr D^2u - \mu u` and
$`L_1 u = \sum_{ij} a_{ij} \partial_i \partial_j u - \mu u` from $`W^{2,p}(\mathbb{R}^{n+1})` to
$`L^p(\mathbb{R}^{n+1})` satisfy $`\|(L_1 - L_0) u\| \le K' \|u\|` and
$`\|u\| \le C \|(1 - t) L_0 u + t L_1 u\|` for every $`t \in [0, 1]`. -/
private theorem exists_segment_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∃ K' C : ℝ, 0 ≤ K' ∧ 0 ≤ C ∧
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K' * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⊤ p →
          ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  -- The a priori estimate for every field with the constants `min λ 1` and `max Λ 1`, which
  -- covers the segment from `Δ - μ`.
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top (min lam 1) (max Lam 1)
  refine ⟨K, δ, hK, hδ, fun {a r₀} hloc hell hr₀ hη μ hμ => ?_⟩
  have hμ0 : 0 < μ := (by positivity : 0 < K * (r₀ ^ 2)⁻¹).trans_le hμ
  obtain ⟨K', hK', hseg⟩ := exists_forall_norm_le_lineMap_of_vmoModulus_le (p := p)
    (𝒪 := fun Ω => Ω = ⊤) hloc hell hη fun hb hbell hbη μ hμ Ω hΩ u _ f heq => by
      subst hΩ
      exact hC hb hbell hr₀ hbη μ hμ u f (by rwa [Measure.ae_restrict_coe_opens_top] at heq)
  exact ⟨K', (1 + μ⁻¹) * C, hK', by positivity, hseg μ hμ hμ0 ⊤ rfl⟩

/-- *$`\Delta - \mu` is onto.* If $`L_0 u = tr D^2u - \mu u` on $`W^{2,p}(\mathbb{R}^{n+1})`,
$`\mu > 0`, then every $`g \in L^p(\mathbb{R}^{n+1})` is $`L_0 u` for some
$`u \in W^{2,p}(\mathbb{R}^{n+1})`. -/
private theorem surjective_trace_sub_mul (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ} (hμ : 0 < μ)
    {L₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) (g) :
    ∃ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⊤ p ∧ L₀ u = g := by
  obtain ⟨w, hw⟩ := Wkp.smul_valueL_sub_laplacianL_surjective hp hp_top hμ (-g)
  refine ⟨w, W1p.mem_w1p0Submodule_top hp_top _, Lp.ext ?_⟩
  have hf := Lp.coeFn_neg g
  rw [← hw] at hf
  filter_upwards [hf, Wkp.smul_valueL_sub_laplacianL_ae μ w, hL₀ w]
    with x h₁ h₂ h₃
  rw [h₂, Pi.neg_apply] at h₁
  rw [h₃]
  linarith

/-! ### Solvability -/

/-- *Krylov's shifted whole-space equation is uniquely solvable in $`W^{2,p}`, above a threshold
explicit in the VMO modulus.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are
$`K > 0` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with
the following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric
nor continuous in general, whose operators $`a(x)` are locally integrable and uniformly elliptic
with constants $`\lambda, \Lambda`, and let $`r_0 > 0` be a radius at which the VMO modulus
satisfies $`\eta_a(16 r_0) \le \delta`. Then for every $`\mu \ge K r_0^{-2}` and every
$`f \in L^p(\mathbb{R}^{n+1})` there is exactly one $`u \in W^{2,p}(\mathbb{R}^{n+1})` with

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere.

So the threshold $`\lambda_0 = K r_0^{-2}` depends on $`a` only through $`\lambda`, $`\Lambda` and
its VMO modulus. The a priori estimate (in the TauCeti.PDE namespace)
{name}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`
has a threshold of the same form, so above the larger of the two thresholds, and for $`r_0` below
both radii, $`u \mapsto \sum_{ij} a_{ij} \partial_i \partial_j u - \mu u` is a bijection from
$`W^{2,p}(\mathbb{R}^{n+1})` onto $`L^p(\mathbb{R}^{n+1})` whose inverse obeys that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, hseg⟩ := exists_segment_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨K, δ, hK, hδ, fun {a r₀} hloc hell hr₀ hη μ hμ f => ?_⟩
  have hμ0 : 0 < μ := (by positivity : 0 < K * (r₀ ^ 2)⁻¹).trans_le hμ
  obtain ⟨_, _, -, -, L₀, L₁, hL₀, hL₁, -, hnorm⟩ := hseg hloc hell hr₀ hη μ hμ
  have hiff : ∀ v, (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔
        L₁ v = f := fun v => by
    rw [← Measure.ae_restrict_coe_opens_top, ae_sum_mul_inner_sub_mul_eq_iff_coeFn_ae_eq hL₁,
      Lp.ext_iff]
  -- `Δ - μ` is onto, hence so is `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ`, by the method of continuity.
  obtain ⟨u, ⟨-, hu⟩, huniq⟩ :=
    Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => ⟨_, hnorm t ht⟩) (surjective_trace_sub_mul hp hp_top hμ0 hL₀) f
  exact ⟨u, (hiff u).2 hu, fun v hv => huniq v ⟨W1p.mem_w1p0Submodule_top hp_top _, (hiff v).1 hv⟩⟩

/-- *Krylov's shifted whole-space equation is uniquely solvable in $`W^{2,p}`.* Let
$`1 < p < \infty`, and let {lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly
elliptic with constants $`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean
oscillation. Then there is $`\lambda_0 > 0` such that for every $`\mu \ge \lambda_0` and every
$`f \in L^p(\mathbb{R}^{n+1})` there is exactly one $`u \in W^{2,p}(\mathbb{R}^{n+1})` with

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere.

The threshold depends on {lean}`a` through the radius below which its mean oscillation is small, as
{name}`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le` states. The
solution satisfies the a priori estimate
{name}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`
once $`\mu` is also above the threshold of that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-! ### Agreement of solutions across exponents -/

/-- *Solutions of Krylov's shifted equation agree across exponents, above a threshold explicit in
the VMO modulus.* Let $`1 < p, r < \infty` and $`0 < \lambda \le \Lambda`. There are $`K > 0` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, {lean}`r`, $`\lambda` and $`\Lambda`, with
the following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}` whose operators
$`a(x)` are locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and let
$`r_0 > 0` be a radius at which the VMO modulus satisfies $`\eta_a(16 r_0) \le \delta`. Then for
$`\mu \ge K r_0^{-2}`, if $`u \in W^{2,p}(\mathbb{R}^{n+1})` and $`w \in W^{2,r}(\mathbb{R}^{n+1})`
satisfy

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = \sum_{ij} a_{ij} \partial_i \partial_j w - \mu w`
almost everywhere,

then $`u = w` almost everywhere. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨K₁, δ₁, hK₁, hδ₁, hseg₁⟩ := exists_segment_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨K₂, δ₂, -, hδ₂, hseg₂⟩ := exists_segment_of_vmoModulus_le (n := n) hr hr_top lam Lam
  refine ⟨max K₁ K₂, min δ₁ δ₂, lt_max_of_lt_left hK₁, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ u w h => ?_⟩
  have hr₀' : 0 < (r₀ ^ 2)⁻¹ := by positivity
  have hμ0 : 0 < μ := (mul_pos (lt_max_of_lt_left hK₁) hr₀').trans_le hμ
  obtain ⟨K₁', C₁, hK₁', hC₁, L₀, L₁, hL₀, hL₁, hLK, hnorm⟩ := hseg₁ hloc hell hr₀
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀'.le).trans hμ)
  obtain ⟨K₂', C₂, hK₂', hC₂, L₀', L₁', hL₀', hL₁', hLK', hnorm'⟩ := hseg₂ hloc hell hr₀
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀'.le).trans hμ)
  -- At `t = 0` both solutions are convolutions with the heat resolvent kernel.
  have h₀ := fun (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
      (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2)
      (_ : Wkp.firstOrder 1 v ∈ w1p0Submodule volume ⊤ p)
      (_ : Wkp.firstOrder 1 w ∈ w1p0Submodule volume ⊤ r)
      (h₀ : (L₀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))] L₀' w) =>
    ae_restrict_of_ae (s := ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _))
      (Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq (v := v) (w := w) hp_top hr_top hμ0 (by
      rw [← Measure.ae_restrict_coe_opens_top (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))]
      filter_upwards [h₀, hL₀ v, hL₀' w] with x hx h₁ h₂
      rw [h₁, h₂] at hx
      linarith))
  rw [Filter.EventuallyEq, ← Measure.ae_restrict_coe_opens_top]
  exact value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap hK₁' hK₂' hC₁ hC₂ hL₀
    hL₁ hL₀' hL₁' hLK hLK' hnorm hnorm' (surjective_trace_sub_mul hp hp_top hμ0 hL₀)
    (surjective_trace_sub_mul hr hr_top hμ0 hL₀') h₀ (W1p.mem_w1p0Submodule_top hp_top _)
    (W1p.mem_w1p0Submodule_top hr_top _) (ae_restrict_of_ae h)

/-- *Solutions of Krylov's shifted equation agree across exponents.* Let $`1 < p, r < \infty`, and
let {lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is
$`\lambda_0 > 0` such that for $`\mu \ge \lambda_0`, if $`u \in W^{2,p}(\mathbb{R}^{n+1})` and
$`w \in W^{2,r}(\mathbb{R}^{n+1})` satisfy

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = \sum_{ij} a_{ij} \partial_i \partial_j w - \mu w`
almost everywhere,

then $`u = w` almost everywhere. The threshold depends on {lean}`a` through the radius below which
its mean oscillation is small, as
{name}`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le`
states. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le (n := n) hp hp_top hr
      hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- *$`W^{2,r}` regularity for Krylov's shifted equation, above a threshold explicit in the VMO
modulus.* Let $`1 < p, r < \infty` and $`0 < \lambda \le \Lambda`. There are $`K > 0` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, {lean}`r`, $`\lambda` and $`\Lambda`, with
the following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}` whose operators
$`a(x)` are locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and let
$`r_0 > 0` be a radius at which the VMO modulus satisfies $`\eta_a(16 r_0) \le \delta`. Then for
$`\mu \ge K r_0^{-2}`, if $`u \in W^{2,p}(\mathbb{R}^{n+1})` satisfies
$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere with
$`f \in L^r(\mathbb{R}^{n+1})`, then $`u \in W^{2,r}(\mathbb{R}^{n+1})`: some
$`w \in W^{2,r}(\mathbb{R}^{n+1})` equals $`u` almost everywhere. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le (n := n) hp hp_top hr
      hr_top lam Lam
  obtain ⟨K₂, δ₂, -, hδ₂, h₂⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hr hr_top lam Lam
  refine ⟨max K₁ K₂, min δ₁ δ₂, lt_max_of_lt_left hK₁, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ u f hu => ?_⟩
  have hr₀' : 0 ≤ (r₀ ^ 2)⁻¹ := by positivity
  obtain ⟨w, hw, -⟩ := h₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀').trans hμ) f
  refine ⟨w, (h₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀').trans hμ) u w ?_).symm⟩
  filter_upwards [hu, hw] with x h₁ h₂
  rw [h₁, h₂]

/-- *$`W^{2,r}` regularity for Krylov's shifted equation.* Let $`1 < p, r < \infty`, and let
{lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is
$`\lambda_0 > 0` such that for $`\mu \ge \lambda_0`, if $`u \in W^{2,p}(\mathbb{R}^{n+1})` satisfies
$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere with
$`f \in L^r(\mathbb{R}^{n+1})`, then $`u \in W^{2,r}(\mathbb{R}^{n+1})`: some
$`w \in W^{2,r}(\mathbb{R}^{n+1})` equals $`u` almost everywhere. The threshold depends on {lean}`a`
through the radius below which its mean oscillation is small, as stated by
{name}`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`.
-/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp
      hp_top hr hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- *Integrability gain for coefficients of small mean oscillation* (the counterpart of
Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let $`1 < p, r < \infty` and
$`0 < \lambda \le \Lambda`. There is $`\delta > 0`, depending only on {lean}`n`, {lean}`p`,
{lean}`r`, $`\lambda` and $`\Lambda`, with the following property. Let $`a` be a coefficient matrix
on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and whose VMO modulus
satisfies $`\eta_a(16 r_0) \le \delta` at some radius $`r_0 > 0`. Let
$`u \in W^{2,p}(\mathbb{R}^{n+1})` solve

$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` almost everywhere, where
$`u, f \in L^r(\mathbb{R}^{n+1})`.

Then $`u \in W^{2,r}(\mathbb{R}^{n+1})`: its value is the value of an element $`v` of
$`W^{2,r}(\mathbb{R}^{n+1})`, and the weak Hessians of $`u` and $`v` agree almost everywhere.
Coefficients of vanishing mean oscillation satisfy the hypothesis at a small enough radius
({forward}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`). -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp f r volume →
        MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r volume →
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨K, δ, -, hδ, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp
      hp_top hr hr_top lam Lam
  refine ⟨δ, hδ, fun {a r₀} hloc hell hr₀ hη u f hf hur heq => ?_⟩
  -- Shift by `μ = K r₀⁻²`: then `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f - μ u ∈ Lʳ`.
  set μ := K * (r₀ ^ 2)⁻¹
  have hg : MemLp (fun x => f x - μ * Wkp.value 2 u x) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hf.sub (hur.const_mul μ)).mono_measure Measure.restrict_le_self
  obtain ⟨v, hv⟩ := h hloc hell hr₀ hη μ le_rfl u (hg.toLp _) (by
    have hgv : (hg.toLp _ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
        fun x => f x - μ * Wkp.value 2 u x := by
      rw [← Measure.ae_restrict_coe_opens_top]
      exact hg.coeFn_toLp
    filter_upwards [heq, hgv] with x hx hx'
    rw [hx, hx'])
  refine ⟨v, hv, ?_⟩
  rw [← Measure.ae_restrict_coe_opens_top] at hv ⊢
  exact Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv

/-- *Integrability gain for coefficients of vanishing mean oscillation* (the counterpart of
Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let $`1 < p, r < \infty` and let {lean}`a` be a
coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`,
neither symmetric nor continuous in general, whose operators $`a(x)` have vanishing mean
oscillation. Let $`u \in W^{2,p}(\mathbb{R}^{n+1})` solve

$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` almost everywhere, where
$`u, f \in L^r(\mathbb{R}^{n+1})`.

Then $`u \in W^{2,r}(\mathbb{R}^{n+1})`: its value is the value of an element $`v` of
$`W^{2,r}(\mathbb{R}^{n+1})`, and the weak Hessians of {lean}`u` and $`v` agree almost everywhere.
For coefficients uniformly close to a constant elliptic operator this is
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.IntegrabilityGain")}`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`;
for coefficients whose mean oscillation is small at one radius it is
{name}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f r volume)
    (hur : MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r volume)
    (heq : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
        Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top hr hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact h hvmo.memBMO.locallyIntegrable hell hr₀ hη u hf hur heq

end PDE

end TauCeti
