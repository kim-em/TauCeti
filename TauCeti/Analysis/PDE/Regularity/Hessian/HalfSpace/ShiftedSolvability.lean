/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
public import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Resolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Segment
import TauCeti.Analysis.Sobolev.Wkp.Chain
import scripts.DocRoles

set_option doc.verso true

/-!
# Krylov's shifted equation on a half-space: solvability and regularity in $`W^{2,p}`

Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`0 < \lambda \le \Lambda`, neither symmetric nor continuous in general, whose operators $`a(x)`
have vanishing mean oscillation, and let $`1 < p < \infty`. Let
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, be a half-space. This file proves that
there is $`\lambda_0 > 0`, not depending on $`H`, such that for every $`\mu \ge \lambda_0` and every
$`f \in L^p(H)` the Dirichlet problem

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere in $`H`, $`u = 0` on
$`\partial H`,

has exactly one strong solution $`u \in W^{2,p}(H)`, the boundary condition meaning that the
first-order part of $`u` lies in $`W^{1,p}_0(H)` (in the TauCeti.PDE namespace,
{forward (full := TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt)}`exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`).
With the a priori estimate
{name (full := TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt)}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`
this is Krylov's theorem on a half-space: the shifted operator is an isomorphism from
$`W^{2,p}(H) \cap W^{1,p}_0(H)` onto $`L^p(H)`. The threshold depends on $`a` only through
$`\lambda`, $`\Lambda` and its VMO modulus: there are $`K` and $`\delta > 0`, depending only on
$`n`, $`p`, $`\lambda` and $`\Lambda`, such that $`\lambda_0 = K r_0^{-2}` serves for every locally
integrable, uniformly elliptic field $`a` and every radius $`r_0 > 0` with
$`\eta_a(16 r_0) \le \delta`
({forward (full := TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt)}`exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt`),
as in the a priori estimate
{name}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt`.

The solutions agree across exponents: for $`1 < p, r < \infty` and $`\mu` above a threshold,
solutions $`u \in W^{2,p}(H)` and $`w \in W^{2,r}(H)`, both vanishing on $`\partial H`, of the same
equation are equal almost everywhere
({forward (full := TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt)}`exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt`).
So the equation improves integrability up to the boundary: a solution $`u \in W^{2,p}(H)` vanishing
on $`\partial H` whose right-hand side lies in $`L^r(H)` lies in $`W^{2,r}(H)`
({forward (full := TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt)}`exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`),
and without the shift, a solution of $`\sum_{ij} a_{ij} \partial_i \partial_j u = f` with
$`u, f \in L^r(H)` lies in $`W^{2,r}(H)`
({forward}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt`). This is
the half-space counterpart of the whole-space integrability gain
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability")}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`.
Localized by a cutoff, it gives Gilbarg–Trudinger's Lemma 9.16 near a flat boundary portion for
coefficients of vanishing mean oscillation, as the whole-space statement gives the interior form.

These thresholds are explicit in the VMO modulus too: there are $`K` and $`\delta > 0`, depending
only on $`n`, $`p`, $`r`, $`\lambda` and $`\Lambda`, such that agreement across exponents and the
$`W^{2,r}` regularity hold for $`\mu \ge K r_0^{-2}` whenever $`\eta_a(16 r_0) \le \delta`. The
integrability gain needs only $`\eta_a(16 r_0) \le \delta` at some radius $`r_0 > 0`, for a locally
integrable, uniformly elliptic field whose mean oscillation need not vanish (in the TauCeti.PDE
namespace,
{forward (full := TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt)}`exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt`,
{forward (full := TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt)}`exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt`
and
{forward (full := TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt)}`exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt`).

## The argument

* *The segment.* The coefficients $`a_t = t a + (1 - t) I`, $`t \in [0, 1]`, are uniformly elliptic
  with the constants $`\min(\lambda, 1)` and $`\max \Lambda 1`. Each $`a_t` differs from $`t a` by a
  constant, so its VMO modulus is $`t \eta_a \le \eta_a`, and the half-space estimate stated in
  terms of the VMO modulus holds for every $`a_t` with one constant above the one threshold
  $`K r_0^{-2}`, which does not depend on the half-space
  ({name}`TauCeti.PDE.exists_forall_norm_le_lineMap_of_vmoModulus_le`, for the family of
  half-spaces). No compactness argument along the segment is needed.
* *Solvability.* At $`t = 0` the operator is $`\Delta - \mu`, which maps the functions vanishing on
  $`\partial H` onto $`L^p(H)`
  ({name}`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_inner_lt`).
  The method of continuity on $`W^{2,p}(H) \cap W^{1,p}_0(H)`
  ({name}`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`)
  carries surjectivity to $`t = 1`, and the estimate gives injectivity.
* *Agreement across exponents.* At $`t = 0`, solutions in $`W^{2,p}(H)` and in $`W^{2,r}(H)` of
  the same equation agree
  ({name}`TauCeti.Wkp.value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt`). Along the segment, agreement
  passes from one parameter to the next by a contraction whose iterates agree in both spaces
  ({name}`TauCeti.Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap`, through
  {name}`TauCeti.PDE.value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap`).

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475, Theorem 2.6 and its half-space counterpart.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 5.2 (the method of continuity) and Lemma 9.16.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-! ### The segment from $`\Delta - \mu` -/

/-- *The segment with one bound, explicit in the VMO modulus.* For $`1 < p < \infty` and constants
$`\lambda, \Lambda` there are $`K, \delta > 0` with the following property. Let $`a` be locally
integrable and uniformly elliptic with constants $`\lambda, \Lambda`, let $`r_0 > 0` satisfy
$`\eta_a(16 r_0) \le \delta`, and let $`\mu \ge K r_0^{-2}`. Then for every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}` there are constants $`K', C \ge 0` such that the
operators $`L_0 u = tr D^2u - \mu u` and $`L_1 u = \sum_{ij} a_{ij} \partial_i \partial_j u - \mu u`
from $`W^{2,p}(H)` to $`L^p(H)` satisfy $`\|(L_1 - L_0) u\| \le K' \|u\|`, and
$`\|u\| \le C \|(1 - t) L_0 u + t L_1 u\|` for every $`t \in [0, 1]` and every $`u` vanishing on
$`\partial H`. -/
private theorem exists_segment_of_vmoModulus_le_of_inner_lt (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∃ K' C : ℝ, 0 ≤ K' ∧ 0 ≤ C ∧
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K' * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
          ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  -- The a priori estimate for every field with the constants `min λ 1` and `max Λ 1`, which
  -- covers the segment from `Δ - μ`.
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top
      (min lam 1) (max Lam 1)
  refine ⟨K, δ, hK, hδ, fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH => ?_⟩
  have hμ0 : 0 < μ := (by positivity : 0 < K * (r₀ ^ 2)⁻¹).trans_le hμ
  obtain ⟨K', hK', hseg⟩ := exists_forall_norm_le_lineMap_of_vmoModulus_le (p := p)
    (𝒪 := fun H => ∃ ν c₀, ν ≠ 0 ∧ ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) hloc hell hη
    fun hb hbell hbη μ hμ _ ⟨_, _, hν, hH⟩ => hC hb hbell hr₀ hbη μ hμ hν hH
  exact ⟨K', (1 + μ⁻¹) * C, hK', by positivity, hseg μ hμ hμ0 H ⟨ν, c₀, hν, hH⟩⟩

/-! ### The operator $`\Delta - \mu` at the start of the segment -/

/-- *$`\Delta - \mu` is onto on a half-space.* If $`L_0 u = tr D^2u - \mu u` on
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\mu > 0`, then every $`g \in L^p(H)` is $`L_0 u`
for some $`u \in W^{2,p}(H)` vanishing on $`\partial H`. -/
private theorem surjective_trace_sub_mul_of_inner_lt (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ}
    (hμ : 0 < μ) {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ν : EuclideanSpace ℝ (Fin (n + 1))}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {L₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) (g) :
    ∃ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧ L₀ u = g := by
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ :=
    Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_trace_sub_mul_ae_eq_of_inner_lt hp hp_top
      hμ hν hH g
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hu, hL₀ u] with x h₁ h₂
  rw [h₂, h₁]

/-! ### Solvability -/

/-- *Krylov's shifted equation on a half-space is uniquely solvable in $`W^{2,p}`, above a threshold
explicit in the VMO modulus.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are
$`K > 0` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with
the following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric
nor continuous in general, whose operators $`a(x)` are locally integrable and uniformly elliptic
with constants $`\lambda, \Lambda`, and let $`r_0 > 0` be a radius at which the VMO modulus
satisfies $`\eta_a(16 r_0) \le \delta`. Then for every $`\mu \ge K r_0^{-2}`, every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0` and every $`f \in L^p(H)` there is
exactly one $`u \in W^{2,p}(H)` whose first-order part lies in $`W^{1,p}_0(H)` with

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere on $`H`.

So the threshold $`\lambda_0 = K r_0^{-2}` depends on $`a` only through $`\lambda`, $`\Lambda` and
its VMO modulus, and not on $`H`, as does that of the a priori estimate
{name}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt`. This
is the half-space counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability")}`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`.
-/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧
          ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, hseg⟩ :=
    exists_segment_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  refine ⟨K, δ, hK, hδ, fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH f => ?_⟩
  have hμ0 : 0 < μ := (by positivity : 0 < K * (r₀ ^ 2)⁻¹).trans_le hμ
  obtain ⟨_, _, -, -, L₀, L₁, hL₀, hL₁, -, hnorm⟩ := hseg hloc hell hr₀ hη μ hμ hν hH
  have hiff : ∀ v, (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔ L₁ v = f := fun v => by
    rw [ae_sum_mul_inner_sub_mul_eq_iff_coeFn_ae_eq hL₁, Lp.ext_iff]
  -- `Δ - μ` is onto, hence so is `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ`, by the method of continuity.
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => ⟨_, hnorm t ht⟩) (surjective_trace_sub_mul_of_inner_lt hp hp_top hμ0 hν hH hL₀) f
  exact ⟨u, ⟨hu0, (hiff u).2 hu⟩, fun v ⟨hv0, hv⟩ => huniq v ⟨hv0, (hiff v).1 hv⟩⟩

/-- *Krylov's shifted equation on a half-space is uniquely solvable in $`W^{2,p}`.* Let
$`1 < p < \infty`, and let {lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly
elliptic with constants $`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean
oscillation. Then there is $`\lambda_0 > 0` such that for every $`\mu \ge \lambda_0`, every
half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0` and every
$`f \in L^p(H)` there is exactly one $`u \in W^{2,p}(H)` whose first-order part lies in
$`W^{1,p}_0(H)` with

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere on $`H`.

The threshold does not depend on $`H`, and depends on {lean}`a` through the radius below which its
mean oscillation is small, as
{name}`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt`
states. This is the half-space counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability")}`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`.
-/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧
          ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt (n := n) hp
      hp_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-! ### Agreement of solutions across exponents -/

/-- *Solutions of Krylov's shifted equation on a half-space agree across exponents, above a
threshold explicit in the VMO modulus.* Let $`1 < p, r < \infty` and $`0 < \lambda \le \Lambda`.
There are $`K > 0` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, {lean}`r`, $`\lambda`
and $`\Lambda`, with the following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`
whose operators $`a(x)` are locally integrable and uniformly elliptic with constants
$`\lambda, \Lambda`, and let $`r_0 > 0` be a radius at which the VMO modulus satisfies
$`\eta_a(16 r_0) \le \delta`. Then for $`\mu \ge K r_0^{-2}` and every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, if $`u \in W^{2,p}(H)` and
$`w \in W^{2,r}(H)` have first-order parts in $`W^{1,p}_0(H)` and $`W^{1,r}_0(H)` and satisfy

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = \sum_{ij} a_{ij} \partial_i \partial_j w - \mu w`
almost everywhere on $`H`,

then $`u = w` almost everywhere on $`H`. This is the half-space counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability")}`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le`.
-/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 w := by
  obtain ⟨K₁, δ₁, hK₁, hδ₁, hseg₁⟩ :=
    exists_segment_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  obtain ⟨K₂, δ₂, -, hδ₂, hseg₂⟩ :=
    exists_segment_of_vmoModulus_le_of_inner_lt (n := n) hr hr_top lam Lam
  refine ⟨max K₁ K₂, min δ₁ δ₂, lt_max_of_lt_left hK₁, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH u w hu hw h => ?_⟩
  have hr₀' : 0 < (r₀ ^ 2)⁻¹ := by positivity
  have hμ0 : 0 < μ := (mul_pos (lt_max_of_lt_left hK₁) hr₀').trans_le hμ
  obtain ⟨K₁', C₁, hK₁', hC₁, L₀, L₁, hL₀, hL₁, hLK, hnorm⟩ := hseg₁ hloc hell hr₀
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀'.le).trans hμ) hν hH
  obtain ⟨K₂', C₂, hK₂', hC₂, L₀', L₁', hL₀', hL₁', hLK', hnorm'⟩ := hseg₂ hloc hell hr₀
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀'.le).trans hμ) hν hH
  exact value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap hK₁' hK₂' hC₁ hC₂
    hL₀ hL₁ hL₀' hL₁' hLK hLK' hnorm hnorm'
    (surjective_trace_sub_mul_of_inner_lt hp hp_top hμ0 hν hH hL₀)
    (surjective_trace_sub_mul_of_inner_lt hr hr_top hμ0 hν hH hL₀')
    (fun v w hv hw h₀ => Wkp.value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt hp_top hr_top hμ0 hν
      hH hv hw (by
        filter_upwards [hL₀ v, hL₀' w, h₀] with x h₁ h₂ h₃
        rw [← h₁, ← h₂, h₃])) hu hw h

/-- *Solutions of Krylov's shifted equation on a half-space agree across exponents.* Let
$`1 < p, r < \infty`, and let {lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly
elliptic with constants $`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean
oscillation. Then there is $`\lambda_0 > 0` such that for $`\mu \ge \lambda_0` and every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, if $`u \in W^{2,p}(H)` and
$`w \in W^{2,r}(H)` have first-order parts in $`W^{1,p}_0(H)` and $`W^{1,r}_0(H)` and satisfy

$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = \sum_{ij} a_{ij} \partial_i \partial_j w - \mu w`
almost everywhere on $`H`,

then $`u = w` almost everywhere on $`H`. The threshold does not depend on $`H`, and depends on
{lean}`a` through the radius below which its mean oscillation is small, as stated by (in the
TauCeti.PDE namespace)
{name}`exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt`. This
is the half-space counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability")}`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`.
-/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 w := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt
      (n := n) hp hp_top hr hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- *$`W^{2,r}` regularity for Krylov's shifted equation on a half-space, above a threshold explicit
in the VMO modulus.* Let $`1 < p, r < \infty` and $`0 < \lambda \le \Lambda`. There are $`K > 0` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, {lean}`r`, $`\lambda` and $`\Lambda`, with
the following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}` whose operators
$`a(x)` are locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and let
$`r_0 > 0` be a radius at which the VMO modulus satisfies $`\eta_a(16 r_0) \le \delta`. Then for
$`\mu \ge K r_0^{-2}` and every half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`,
$`\nu \ne 0`, if $`u \in W^{2,p}(H)` has first-order part in $`W^{1,p}_0(H)` and satisfies
$`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost everywhere on $`H` with
$`f \in L^r(H)`, then $`u \in W^{2,r}(H)` with first-order part in $`W^{1,r}_0(H)`: some such
$`w \in W^{2,r}(H)` equals $`u` almost everywhere on $`H`. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
          Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r ∧
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u := by
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le_of_inner_lt
      (n := n) hp hp_top hr hr_top lam Lam
  obtain ⟨K₂, δ₂, -, hδ₂, h₂⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt (n := n) hr
      hr_top lam Lam
  refine ⟨max K₁ K₂, min δ₁ δ₂, lt_max_of_lt_left hK₁, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH u f hu heq => ?_⟩
  have hr₀' : 0 ≤ (r₀ ^ 2)⁻¹ := by positivity
  obtain ⟨w, ⟨hw0, hw⟩, -⟩ := h₂ hloc hell hr₀
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀').trans hμ) hν hH f
  refine ⟨w, hw0, (h₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀').trans hμ) hν hH u w hu hw0 ?_).symm⟩
  filter_upwards [heq, hw] with x hx hx'
  rw [hx, hx']

/-- *$`W^{2,r}` regularity for Krylov's shifted equation on a half-space.* Let $`1 < p, r < \infty`,
and let {lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is
$`\lambda_0 > 0` such that for $`\mu \ge \lambda_0` and every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, if $`u \in W^{2,p}(H)` has first-order
part in $`W^{1,p}_0(H)` and satisfies $`\sum_{ij} a_{ij} \partial_i \partial_j u - \mu u = f` almost
everywhere on $`H` with $`f \in L^r(H)`, then $`u \in W^{2,r}(H)` with first-order part in
$`W^{1,r}_0(H)`: some such $`w \in W^{2,r}(H)` equals $`u` almost everywhere on $`H`. The threshold
depends on {lean}`a` through the radius below which its mean oscillation is small, as stated by (in
the TauCeti.PDE namespace)
{name}`exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt`.
-/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
          Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r ∧
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt
      (n := n) hp hp_top hr hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- *Integrability gain on a half-space for coefficients of small mean oscillation* (the counterpart
of Gilbarg–Trudinger, Lemma 9.16, near a flat boundary). Let $`1 < p, r < \infty` and
$`0 < \lambda \le \Lambda`. There is $`\delta > 0`, depending only on {lean}`n`, {lean}`p`,
{lean}`r`, $`\lambda` and $`\Lambda`, with the following property. Let $`a` be a coefficient matrix
on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and whose VMO modulus
satisfies $`\eta_a(16 r_0) \le \delta` at some radius $`r_0 > 0`. Let
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, and let $`u \in W^{2,p}(H)` have
first-order part in $`W^{1,p}_0(H)` and solve

$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` almost everywhere on $`H`, where $`u, f \in L^r(H)`.

Then $`u \in W^{2,r}(H)` with first-order part in $`W^{1,r}_0(H)`: its value is the value of such an
element $`v` of $`W^{2,r}(H)`, and the weak Hessians of $`u` and $`v` agree almost everywhere. This
is the half-space counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability")}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le`.
-/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        MemLp f r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H) →
        MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r
          ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H) →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
          Wkp.firstOrder 1 v ∈ w1p0Submodule volume H r ∧
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
            =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H]
              Wkp.iteratedGradient 1 u := by
  obtain ⟨K, δ, -, hδ, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le_of_inner_lt
      (n := n) hp hp_top hr hr_top lam Lam
  refine ⟨δ, hδ, fun {a r₀} hloc hell hr₀ hη H ν c₀ hν hH u hu f hf hur heq => ?_⟩
  -- Shift by `μ = K r₀⁻²`: then `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f - μ u ∈ Lʳ(H)`.
  have hg := hf.sub (hur.const_mul (K * (r₀ ^ 2)⁻¹))
  obtain ⟨v, hv0, hv⟩ := h hloc hell hr₀ hη _ le_rfl hν hH u (hg.toLp _) hu (by
    filter_upwards [heq, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx', Pi.sub_apply])
  exact ⟨v, hv0, hv, Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩

/-- *Integrability gain on a half-space for coefficients of vanishing mean oscillation* (the
counterpart of Gilbarg–Trudinger, Lemma 9.16, near a flat boundary). Let $`1 < p, r < \infty` and
let {lean}`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, neither symmetric nor continuous in general, whose operators $`a(x)` have
vanishing mean oscillation. Let $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, and
let $`u \in W^{2,p}(H)` have first-order part in $`W^{1,p}_0(H)` and solve

$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` almost everywhere on {lean}`H`, where
$`u, f \in L^r(H)`.

Then $`u \in W^{2,r}(H)` with first-order part in $`W^{1,r}_0(H)`: its value is the value of such an
element $`v` of $`W^{2,r}(H)`, and the weak Hessians of {lean}`u` and $`v` agree almost everywhere.
This is the half-space counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Solvability")}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`;
for coefficients whose mean oscillation is small at one radius it is
{name}`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt`.
-/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H))
    (hur : MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H))
    (heq : ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
      Wkp.firstOrder 1 v ∈ w1p0Submodule volume H r ∧
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H]
          Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top hr
      hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact h hvmo.memBMO.locallyIntegrable hell hr₀ hη hν hH u hu hf hur heq

end PDE

end TauCeti
