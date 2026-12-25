/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.GradientFlow.EVI.MinimizingMovement
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# Wasserstein $`\mathrm{EVI}_\lambda` gradient flows and convergence of JKO schemes

Let $`E` be a complete separable Hilbert space and let
$`\varphi : \operatorname{WassersteinSpace}(2, E) \to \operatorname{EReal}` be lower semicontinuous
and $`\lambda`-convex along generalized geodesics ($`\mathrm{lam}`-convex) based at every law of
$`P_2(E)`. In infinite dimensions, closed $`W_2`-balls and energy sublevels need not be compact, so
compactness-based minimizing movement arguments do not apply directly. Instead, generalized geodesic
convexity yields coercivity ({name}`TauCeti.GeneralizedGeodesicallyConvex.moreauYosida_ne_bot`),
existence and uniqueness of each Jordan–Kinderlehrer–Otto (JKO) step
({name}`TauCeti.GeneralizedGeodesicallyConvex.moreauYosidaResolvent_nonempty`,
{name}`TauCeti.GeneralizedGeodesicallyConvex.existsUnique_mem_moreauYosidaResolvent`), and
{name}`TauCeti.PenalizedConvex` ({name}`TauCeti.penalizedConvex_of_generalizedGeodesicallyConvex`).

Applying the metric $`\mathrm{EVI}_\lambda` convergence theory to
$`\operatorname{WassersteinSpace}(2, E)`, this file proves that from every initial law $`\mu_0` of
finite energy ($`\varphi \mu_0 \ne \top` and $`\varphi \mu_0 \ne \bot`) starts an
$`\mathrm{EVI}_\lambda` gradient flow $`u` (unique on $`[0, \infty)` by
{name}`TauCeti.IsEVISolution.eqOn`), and that piecewise constant JKO interpolants converge uniformly
to $`u` on compact time intervals as the time step tends to $`0`. When $`\varphi` never takes the
value $`\bot`, existence extends by contraction and stability to every
$`\mu_0 \in \operatorname{closure}\{\mu \mid \varphi(\mu) \ne \top\}`, characterizing the
$`\mathrm{EVI}_\lambda` domain.

## Main results

* {forward}`TauCeti.exists_isEVISolution_tendstoUniformlyOn_of_generalizedGeodesicallyConvex`: from
  every $`\mu_0` with $`\varphi \mu_0 \ne \top` and $`\varphi \mu_0 \ne \bot` starts an
  $`\mathrm{EVI}_\lambda` gradient flow $`u` with $`u 0 = \mu_0`, and all JKO schemes eventually
  starting at $`\mu_0` with positive step sizes $`\tau j \to 0` converge uniformly to $`u` on
  $`[0, T]` (Ambrosio–Gigli–Savaré, Theorems 4.0.4 and 11.2.1; Ambrosio–Gigli, Theorem 3.25).
* {forward}`TauCeti.exists_isEVISolution_of_mem_closure_of_generalizedGeodesicallyConvex`: when
  $`\varphi` never takes $`\bot`, an $`\mathrm{EVI}_\lambda` gradient flow starts from every
  $`\mu_0 \in \operatorname{closure}\{\mu \mid \varphi(\mu) \ne \top\}`.
* {forward}`TauCeti.eviDomain_eq_closure_of_generalizedGeodesicallyConvex`: when $`\varphi` never
  takes $`\bot`,
  $`\operatorname{eviDomain}(\mathrm{lam}, \varphi) = \operatorname{closure}\{\mu \mid \varphi(\mu) \ne \top\}`.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, Chapters 4 and 11 (Theorems 4.0.4 and 11.2.1).
* L. Ambrosio, N. Gigli, _A user's guide to optimal transport_, in *Modelling and Optimisation of
  Flows on Networks*, Lecture Notes in Math. 2062, Springer 2013, Theorem 3.25.
* R. Jordan, D. Kinderlehrer, F. Otto, *The variational formulation of the Fokker–Planck
  equation*, SIAM J. Math. Anal. 29 (1998), 1--17.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {lam : ℝ} {φ : WassersteinSpace 2 E → EReal}

/-- *Existence of Wasserstein $`\mathrm{EVI}_\lambda` flows and uniform convergence of JKO schemes*
(Ambrosio–Gigli–Savaré, Theorems 4.0.4 and 11.2.1; Ambrosio–Gigli, Theorem 3.25). Let
{lean}`φ : WassersteinSpace 2 E → EReal` be lower semicontinuous and {lean}`lam`-convex along
generalized geodesics based at every law of $`P_2(E)`. Then from every {lean}`μ₀` of finite energy
({lean}`φ μ₀ ≠ ⊤` and {lean}`φ μ₀ ≠ ⊥`) starts an $`\mathrm{EVI}_\lambda` flow $`u`
($`u 0 = \mu_0`), and each JKO interpolant $`t \mapsto J j \lceil t / \tau j\rceil_+` eventually
starting at {lean}`μ₀` with positive step sizes $`\tau j \to 0` converges uniformly to $`u` on
compact time intervals $`[0, T]`.
-/
theorem exists_isEVISolution_tendstoUniformlyOn_of_generalizedGeodesicallyConvex
    (hφ : LowerSemicontinuous φ) (hconv : ∀ ν, GeneralizedGeodesicallyConvex lam φ ν)
    {μ₀ : WassersteinSpace 2 E} (hμ₀ : φ μ₀ ≠ ⊤) (hμ₀bot : φ μ₀ ≠ ⊥) :
    ∃ u : ℝ → WassersteinSpace 2 E, u 0 = μ₀ ∧ IsEVISolution lam φ u ∧
      ∀ (τ : ℕ → ℝ≥0) (J : ℕ → ℕ → WassersteinSpace 2 E), (∀ᶠ j in atTop, 0 < τ j) →
        Tendsto τ atTop (𝓝 0) → (∀ᶠ j in atTop, J j 0 = μ₀) →
        (∀ᶠ j in atTop, ∀ k, J j (k + 1) ∈ moreauYosidaResolvent φ (τ j) (J j k)) →
        ∀ T : ℝ, TendstoUniformlyOn
          (fun j (t : ℝ) ↦ J j ⌈t / (τ j : ℝ)⌉₊) u atTop (Icc 0 T) := by
  set r₀ : ℝ := (2 * (|lam| + 1))⁻¹
  have hr₀ : 0 < r₀ := by positivity
  set τ₀ : ℝ≥0 := r₀.toNNReal
  have hτ₀ : 0 < τ₀ := Real.toNNReal_pos.2 hr₀
  have hpos : ∀ {δ : ℝ≥0}, δ ≤ τ₀ → 0 < 1 + lam * (δ : ℝ) := fun {δ} hδ ↦ by
    have hδr : (δ : ℝ) ≤ r₀ :=
      (NNReal.coe_le_coe.2 hδ).trans_eq (Real.coe_toNNReal r₀ hr₀.le)
    have habs : |lam * (δ : ℝ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg δ)]
      calc |lam| * (δ : ℝ) ≤ (|lam| + 1) * r₀ :=
            mul_le_mul (by linarith) hδr (NNReal.coe_nonneg _) (by positivity)
        _ = 1 / 2 := by dsimp [r₀]; field_simp
    linarith [(abs_le.1 habs).1]
  exact exists_isEVISolution_tendstoUniformlyOn_of_penalizedConvex hφ hτ₀ hτ₀
    (fun τ hτ hττ₀ ↦ penalizedConvex_of_generalizedGeodesicallyConvex hconv hτ (hpos hττ₀.le).le)
    ((hconv μ₀).moreauYosida_ne_bot (hφ.lowerSemicontinuousAt μ₀) hμ₀ hμ₀bot (hpos le_rfl) μ₀)
    hμ₀

/-- *Characterization of the Wasserstein $`\mathrm{EVI}_\lambda` domain* (Ambrosio–Gigli–Savaré,
Theorems 4.0.4 and 11.2.1). For an energy {lean}`φ` on $`P_2(E)` that is lower semicontinuous,
{lean}`lam`-convex along generalized geodesics based at every law, and never equal to $`\bot`,
{lean}`TauCeti.eviDomain lam φ = closure {μ | φ μ ≠ ⊤}`. -/
theorem eviDomain_eq_closure_of_generalizedGeodesicallyConvex
    (hφ : LowerSemicontinuous φ) (hconv : ∀ ν, GeneralizedGeodesicallyConvex lam φ ν)
    (hbot : ∀ ν, φ ν ≠ ⊥) : eviDomain lam φ = closure {μ | φ μ ≠ ⊤} :=
  eviDomain_eq_closure_of_subset hφ fun _ hμ ↦
    let ⟨u, hu0, hu, _⟩ :=
      exists_isEVISolution_tendstoUniformlyOn_of_generalizedGeodesicallyConvex hφ hconv hμ (hbot _)
    mem_eviDomain.2 ⟨u, hu, hu0⟩

/-- *Existence of Wasserstein $`\mathrm{EVI}_\lambda` flows on {lean}`closure {μ | φ μ ≠ ⊤}`*
(Ambrosio–Gigli–Savaré, Theorems 4.0.4 and 11.2.1). If {lean}`φ` is lower semicontinuous on
$`P_2(E)`, {lean}`lam`-convex along generalized geodesics based at every law, and never equal to
$`\bot`, then an $`\mathrm{EVI}_\lambda` gradient flow starts from every
{lean}`μ₀ ∈ closure {μ | φ μ ≠ ⊤}`. -/
theorem exists_isEVISolution_of_mem_closure_of_generalizedGeodesicallyConvex
    (hφ : LowerSemicontinuous φ) (hconv : ∀ ν, GeneralizedGeodesicallyConvex lam φ ν)
    (hbot : ∀ ν, φ ν ≠ ⊥) {μ₀ : WassersteinSpace 2 E}
    (hμ₀ : μ₀ ∈ closure {μ | φ μ ≠ ⊤}) :
    ∃ u : ℝ → WassersteinSpace 2 E, IsEVISolution lam φ u ∧ u 0 = μ₀ :=
  mem_eviDomain.1
    (eviDomain_eq_closure_of_generalizedGeodesicallyConvex hφ hconv hbot ▸ hμ₀)

end TauCeti
