/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Density
public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Basic
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Convergence of Leray's regularized convective term

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, for
example Lebesgue measure. Leray constructs weak solutions of the Navier–Stokes equations as limits
of solutions $`u_i` of the regularized equations

$`\partial_t u + \mathbb{P}((\rho_i \star u) \cdot \nabla) u = \nu \Delta u + \mathbb{P} f`,
$`\operatorname{div}(u) = 0`,

in which the kernels $`\rho_i` are normalized bumps whose radii tend to zero. The energy bounds and
the bounds on the time derivatives of the regularized solutions give, through the Aubin–Lions
theorem, a subsequence that converges strongly in $`L^2(a, b; L^2(B))` for every bounded set
$`B \subseteq E`. This file shows that this local convergence passes to the limit in the convective
term, the only nonlinear term of the equations. Tested against a test field $`\varphi`,

$`\int \langle u_i, ((\rho_i \star u_i) \cdot \nabla) \varphi \rangle \to \int \langle u, (u \cdot \nabla) \varphi \rangle`
in $`L^1` in time

({forward}`TauCeti.SolenoidalW1p.tendsto_eLpNorm_lerayConvectiveL_add_integral_inner`). The
left-hand side is minus Leray's regularized convective term
$`\mathbb{P}((\rho_i \star u_i) \cdot \nabla) u_i` ({name}`TauCeti.SolenoidalW1p.lerayConvectiveL`)
applied to the element of $`H^1_{\sigma}(E)` given by $`\varphi`, and the right-hand side is the
convective term of the weak formulation of the Navier–Stokes equations
({name (scope := "TauCeti.Analysis.PDE.Incompressible.WeakSolution")}`TauCeti.IsNavierStokesWeakSolution`).
Time is an arbitrary measure space here.

## The argument

The derivative $`\nabla\varphi` vanishes outside the compact support $`K` of $`\varphi`. So both
sides are values of the bounded bilinear form
$`(a, b) \mapsto \int_K \langle a, (b \cdot \nabla) \varphi \rangle` on $`L^2(K)`: at the
restrictions to $`K` of $`u_i` and $`\rho_i \star u_i`, and at that of $`u` twice. Mollification
only sees a function near $`K`, so $`\rho_i \star u_i \to u` in $`L^2(a, b; L^2(K))` as well
({name}`TauCeti.tendsto_eLpNorm_LpToLpRestrictCLM_normedBumpLp_sub`), and Hölder's inequality in
time gives the convergence of the products in $`L^1`
({name}`ContinuousLinearMap.tendsto_eLpNorm_bilin_sub`).

## References

* J. Leray, _Sur le mouvement d'un liquide visqueux emplissant l'espace_, Acta Math. *63*
  (1934), 193–248.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  the proof of Theorem 4.7 (the limit of the regularized solutions).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace Convolution Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace SolenoidalW1p

section Form

variable (μ) (φ : 𝓓((⊤ : Opens E), E))

/-- The convective form $`(a, b) \mapsto \int_K \langle a, (b \cdot \nabla) \varphi \rangle` of a
test field {lean}`φ`, as a bounded bilinear form on $`L^2(K; E)`, where $`K` is the support of
{lean}`φ`. -/
private def testConvectiveForm :
    Lp E 2 (μ.restrict (tsupport (φ : E → E))) →L[ℝ]
      Lp E 2 (μ.restrict (tsupport (φ : E → E))) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _)
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL (μ.restrict (tsupport (φ : E → E))) ∞ 2 2
      (LpToLpRestrictCLM E (E →L[ℝ] E) ℝ μ ∞ (tsupport (φ : E → E))
        (TestFunction.ambientToLp ℝ ∞ μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))))

omit [FiniteDimensional ℝ E] in
/-- The integral $`\int \langle a, (b \cdot \nabla) \varphi \rangle` only involves {lean}`a` and
{lean}`b` on the support of {lean}`φ`, where it is the value of {name}`testConvectiveForm` at their
restrictions. -/
private theorem integral_inner_fderiv_apply_eq_testConvectiveForm (a b : Lp E 2 μ) :
    ∫ x, ⟪a x, fderiv ℝ (φ : E → E) x (b x)⟫_ℝ ∂μ =
      testConvectiveForm μ φ (LpToLpRestrictCLM E E ℝ μ 2 (tsupport (φ : E → E)) a)
        (LpToLpRestrictCLM E E ℝ μ 2 (tsupport (φ : E → E)) b) := by
  set K := tsupport (φ : E → E)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
    rw [Function.notMem_support.1 fun h ↦ hx (support_fderiv_subset ℝ h), zero_apply,
      inner_zero_right]]
  rw [testConvectiveForm, bilinearComp_apply, id_apply, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ K a, LpToLpRestrictCLM_coeFn ℝ K b,
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder (r := 2)
      (LpToLpRestrictCLM E (E →L[ℝ] E) ℝ μ ∞ K
        (TestFunction.ambientToLp ℝ ∞ μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)))
      (LpToLpRestrictCLM E E ℝ μ 2 K b),
    LpToLpRestrictCLM_coeFn ℝ K
      (TestFunction.ambientToLp ℝ ∞ μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)),
    ae_restrict_of_ae (TestFunction.coeFn_ambientToLp_fderivCLM (p := ∞) (ν := μ) (k := ⊤)
      le_top φ)] with x ha hb hM hD hφ
  rw [holderL_apply_apply, hM, id_apply, hD, hφ, ha, hb]

variable {μ φ}

/-- Leray's regularized convective term, for a kernel {lean}`ρ` represented by a normalized bump, at
the element of $`H^1_{\sigma}(E)` given by a test field {lean}`φ`, is minus the value of
{name}`testConvectiveForm` at the restrictions of {lean}`w` and of its mollification. -/
private theorem lerayConvectiveL_apply_eq_neg {ρ : Lp ℝ 2 μ} {phi : ContDiffBump (0 : E)}
    (hρ : (ρ : E → ℝ) =ᵐ[μ] phi.normed μ) (w : (solenoidalLp E 2 μ).toSubmodule)
    {v : SolenoidalW1p E 2 μ} (hv : v.IsTestField φ) :
    lerayConvectiveL ρ w w v = -testConvectiveForm μ φ
      (LpToLpRestrictCLM E E ℝ μ 2 (tsupport (φ : E → E)) w)
      (LpToLpRestrictCLM E E ℝ μ 2 (tsupport (φ : E → E))
        (normedBumpLp ENNReal.ofNat_ne_top phi μ w)) := by
  rw [lerayConvectiveL_apply_apply_apply, ← integral_inner_fderiv_apply_eq_testConvectiveForm]
  congr 1
  have hD := TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := μ) (k := ⊤) le_top φ
  rw [← hv.weakFDerivL_eq] at hD
  have hN := normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top phi (Lp.memLp (w : Lp E 2 μ))
  rw [Lp.toLp_coeFn] at hN
  have hc : (ρ : E → ℝ) ⋆[lsmul ℝ ℝ, μ] ((w : Lp E 2 μ) : E → E) =
      phi.normed μ ⋆[lsmul ℝ ℝ, μ] ((w : Lp E 2 μ) : E → E) :=
    convolution_congr _ hρ (EventuallyEq.refl _ _)
  refine integral_congr_ae ?_
  filter_upwards [hD, hN] with x hDx hNx
  rw [hDx, hc, hNx]

end Form

/-- *Leray's regularized convective term passes to the limit under local strong convergence.* Let
$`\rho_i \in L^2(E; \mathbb{R})` be represented by normalized bumps whose outer radii tend to zero.
Let $`w_i` and {lean}`u` be functions on a measure space $`(T, \tau)` with values in
$`L^2_{\sigma}(E)` and in $`L^2(E; E)`, with $`w_i` almost everywhere strongly measurable and
$`u \in L^2(\tau; L^2(E; E))`, such that $`w_i \to u` in $`L^2(\tau; L^2(B; E))` for every bounded
set $`B \subseteq E`. Then for every $`v \in H^1_{\sigma}(E)` given by a test field {lean}`φ`,
Leray's regularized convective term $`\mathbb{P}((\rho_i \star w_i) \cdot \nabla) w_i` at {lean}`v`,
which is $`-\int \langle w_i, ((\rho_i \star w_i) \cdot \nabla) \varphi \rangle`, converges in
$`L^1(\tau)` to $`-\int \langle u, (u \cdot \nabla) \varphi \rangle`. -/
theorem tendsto_eLpNorm_lerayConvectiveL_add_integral_inner {T ι : Type*} [MeasurableSpace T]
    {τ : Measure T} {l : Filter ι} [l.IsCountablyGenerated] {phi : ι → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (𝓝 0)) {ρ : ι → Lp ℝ 2 μ}
    (hρ : ∀ i, (ρ i : E → ℝ) =ᵐ[μ] (phi i).normed μ)
    {w : ι → T → (solenoidalLp E 2 μ).toSubmodule} {u : T → Lp E 2 μ}
    (hw : ∀ i, AEStronglyMeasurable (fun t ↦ (w i t : Lp E 2 μ)) τ) (hu : MemLp u 2 τ)
    (hwu : ∀ B : Set E, Bornology.IsBounded B → Tendsto (fun i ↦ eLpNorm (fun t ↦
      LpToLpRestrictCLM E E ℝ μ 2 B ((w i t : Lp E 2 μ) - u t)) 2 τ) l (𝓝 0))
    {v : SolenoidalW1p E 2 μ} {φ : 𝓓((⊤ : Opens E), E)} (hv : v.IsTestField φ) :
    Tendsto (fun i ↦ eLpNorm (fun t ↦ lerayConvectiveL (ρ i) (w i t) (w i t) v +
      ∫ x, ⟪u t x, fderiv ℝ (φ : E → E) x (u t x)⟫_ℝ ∂μ) 1 τ) l (𝓝 0) := by
  set K := tsupport (φ : E → E)
  have hK : Bornology.IsBounded K := φ.hasCompactSupport.isCompact.isBounded
  set R := LpToLpRestrictCLM E E ℝ μ 2 K
  have hRu : MemLp (fun t ↦ R (u t)) 2 τ := R.comp_memLp' hu
  -- Both convective terms are values of `testConvectiveForm`, at the restrictions to `K` of `wᵢ`
  -- and its mollification, and of `u` twice.
  have h := (testConvectiveForm μ φ).tendsto_eLpNorm_bilin_sub (r := 1)
    (f := fun i t ↦ R (w i t)) (g := fun i t ↦ R (normedBumpLp ENNReal.ofNat_ne_top (phi i) μ
      (w i t))) hRu hRu ((hwu K hK).congr fun i ↦ ?_)
    ((tendsto_eLpNorm_LpToLpRestrictCLM_normedBumpLp_sub ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top hphi hw hu one_pos (hwu _ hK.thickening)).congr fun i ↦ ?_)
  · refine h.congr fun i ↦ ?_
    rw [← eLpNorm_neg]
    congr 1
    ext t
    rw [Pi.neg_apply, lerayConvectiveL_apply_eq_neg (hρ i) _ hv,
      integral_inner_fderiv_apply_eq_testConvectiveForm]
    ring
  all_goals exact congrArg (eLpNorm · 2 τ) (funext fun t ↦ by simp only [Pi.sub_apply, map_sub, R])

end SolenoidalW1p

end TauCeti
