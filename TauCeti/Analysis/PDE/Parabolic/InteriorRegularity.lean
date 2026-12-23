/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.Measurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Sets.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior $`H^2` regularity in space for parabolic equations

Let $`\Omega \subseteq \mathbb{R}^n` be open and let
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`,
with $`a(t, \cdot)` uniformly elliptic on $`\Omega` and symmetric for every time
$`t \in [t_0, t_1]`, Lipschitz in time
($`|\eta^T (a(t, x) - a(s, x)) \xi| \le L |t - s| \|\eta\| \|\xi\|`, as when $`\partial_t a` is
bounded), and $`b`, $`c` bounded and jointly measurable. Let $`u` be a weak solution of

$`\partial_t u + L(t) u = F` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, $`u(t_0) = u_0`,

with $`F \in L^2(t_0, t_1; L^2(\Omega))` and $`u_0 \in H^1_0(\Omega)`. By
{name}`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz`, the
time derivative $`\partial_t u` lies in $`L^2(t_0, t_1; L^2(\Omega))`. This file proves that $`u`
gains one more derivative in space where $`a` is Lipschitz in space uniformly in time, in two forms:

* on every ball $`B(x_0, r)` with $`B(x_0, 2 r) \subseteq \Omega` on which every $`a(t, \cdot)` is
  $`K`-Lipschitz, $`u \in L^2(t_0, t_1; H^2(B(x_0, r)))`
  ({forward}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_ball_of_isSymm_of_lipschitz`), where
  $`a` need not be Lipschitz in space away from the ball;
* if every point of $`\Omega` has a neighbourhood on which every $`a(t, \cdot)` is $`K`-Lipschitz,
  for one $`K`, then $`u \in L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`: on every open $`V` whose
  closure is compact and contained in $`\Omega`, $`u \in L^2(t_0, t_1; H^2(V))`
  ({forward}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm_of_lipschitz`). With the
  time regularity above, this is the interior form of the improved regularity of Evans, §7.1.3,
  Theorem 5: the solution lies in
  $`L^\infty(t_0, t_1; H^1_0(\Omega)) \cap L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))` with
  $`\partial_t u \in L^2(t_0, t_1; L^2(\Omega))`.

Quantitatively, on an open $`V` at distance $`\delta > 0` from $`\partial\Omega` (its
$`\delta`-thickening $`V_{\delta}` lies in $`\Omega`), at almost every time

$`\|U(t)\|_{W^{2,2}(V)} \le C (1 + \delta^{-2}) (\delta^2 \|F(t) - d(t)\|_{L^2(\Omega)} / \lambda + \|u(t)\|_{L^2(\Omega)})`,

and hence
$`\|U\|_{L^2(t_0, t_1; W^{2,2}(V))} \le C (1 + \delta^{-2}) (\delta^2 \|F - d\|_{L^2(L^2)} / \lambda + \|u\|_{L^2(L^2)})`,
with $`C` depending only on the dimension and on a bound $`M` for the dimensionless coefficient
parameters $`\Lambda / \lambda`, $`\delta \beta / \lambda`, $`\delta K / \lambda` and
$`\delta^2 \gamma / \lambda`
({forward}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_and_norm_le_of_thickening`). This
estimate needs only some $`d` with $`F - d \in L^2(t_0, t_1; L^2(\Omega))` and
$`\langle d(t), v \rangle + B_t(u(t), v) = \langle F(t), v \rangle` for almost every $`t` and every
$`v \in H^1_0(\Omega)`, where $`B_t` is the energy form of $`L(t)` (for a weak solution,
$`d = \partial_t u`), with no boundary condition, no initial value and no regularity of the
coefficients in time; $`V` need not be bounded.

For the weak solution of the parabolic Dirichlet problem above, the time-regularity estimate
({name (full := TauCeti.PDE.exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz)}`exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz`,
in the TauCeti.PDE namespace) bounds $`\int \|\partial_t u\|^2_{L^2}` and the energy estimate
({name}`TauCeti.PDE.integral_norm_sq_le_of_ae_add_energyFormH1_eq`) bounds $`\int \|u\|^2_{H^1}`,
both by $`\|u_0\|^2_{H^1}` and $`\int \|F\|^2_{L^2}`. Substituting them gives the interior
$`L^2(t_0, t_1; H^2(V))` estimate in terms of the data alone,

$`\int_{t_0}^{t_1} \|U\|^2_{W^{2,2}(V)} \le A \|u_0\|^2_{H^1(\Omega)} + B \int_{t_0}^{t_1} \|F\|^2_{L^2(\Omega)}`,

with $`A` and $`B` explicit in $`C`, $`\delta`, $`\lambda`, $`\Lambda`, $`\beta`, $`\gamma`, the
Lipschitz constant of $`a` in time and $`t_1 - t_0`
({forward}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_and_integral_norm_sq_le_of_isSymm_of_lipschitz`).

Time-independent coefficients are the case $`L = 0`
({forward}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_ball_of_isSymm`,
{forward}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm`), where the hypothesis on $`a`
is local Lipschitz continuity on $`\Omega`.

No regularity of $`\partial\Omega`, no boundedness of $`\Omega` and no sign condition on $`c` is
needed.

## The argument

For almost every $`t`, the weak equation says that $`u(t)` is a weak solution of the elliptic
equation

$`-\partial_i(a^{ij}(t, \cdot) \partial_j u(t)) + b^i(t, \cdot) \partial_i u(t) + c(t, \cdot) u(t) = F(t) - \partial_t u(t)`
in $`\Omega`,

whose right-hand side lies in $`L^2(\Omega)`.

On an open $`V` whose $`\delta`-thickening lies in $`\Omega`, the interior $`H^2` estimate
({name}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_norm_le_of_thickening`)
then puts the restriction of $`u(t)` to $`V` in $`W^{2,2}(V)`, with norm at most a constant times
$`\delta^2 \|F(t) - \partial_t u(t)\| / \lambda + \|u(t)\|`. The constant depends on $`a(t, \cdot)`
only through $`\lambda`, $`\Lambda` and $`K`, so it is uniform in $`t`, and the bound is square
integrable in $`t`. These elements are chosen measurably in $`t`: their values in $`L^2(V)` are
those of the restrictions of $`u(t)`, which depend measurably on $`t`, and an element of
$`W^{2,2}(V)` is determined by its value ({name}`TauCeti.Wkp.aestronglyMeasurable_of_ae_value_eq`).
On a ball $`B(x_0, r)` with $`B(x_0, 2 r) \subseteq \Omega`, this applies with $`\delta = r`.

On a general $`V`, finitely many such balls cover the compact set $`\operatorname{closure}(V)`, and
at almost every time the elements of $`W^{2,2}` on the balls glue to one on $`V`
({name}`TauCeti.Wkp.exists_glue`), with norm at most the sum of theirs.

The Lipschitz hypothesis on $`a` cannot be dropped: a time-independent weak solution of the elliptic
equation is a weak solution of the parabolic one with $`\partial_t u = 0`, and for the coefficient
with a jump of {module -checked}`TauCeti.Analysis.PDE.Regularity.JumpCoefficient` such solutions
need not lie in $`H^2` near the jump
({name (scope := "TauCeti.Analysis.PDE.Parabolic.JumpCoefficient")}`TauCeti.PDE.not_forall_exists_memLp_lowerOrder_eq_restrictL_jumpCoefficient`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §7.1.3, Theorem 5, which proves global
  $`H^2` regularity for smooth time-independent coefficients and a smooth boundary from the same
  elliptic estimate, applied at almost every time.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal Topology ENNReal Matrix

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {t₀ t₁ lam Lam beta gamma : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- If $`\langle d, v \rangle + B(u, v) = \langle F, v \rangle` for every $`v \in H^1_0(\Omega)`,
where $`B` is the energy form of $`L` (as for a weak solution of $`\partial_t u + L u = F` at a time
where $`\partial_t u = d`), then {lean}`u` is a weak solution of the elliptic equation
$`L u = F - d`. -/
private theorem energyFormH1_eq_integral_sub {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {F d : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (heq : ∀ v : W1p0 mu Omega 2,
      ⟪d, W1p0.valueL v⟫_ℝ + energyFormH1 a b c u (v : W1p mu Omega 2) = ⟪F, W1p0.valueL v⟫_ℝ)
    (v : W1p0 mu Omega 2) :
    energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, (F - d) x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have h : energyFormH1 a b c u (v : W1p mu Omega 2) = ⟪F - d, W1p0.valueL v⟫_ℝ := by
    rw [inner_sub_left, ← heq v]
    ring
  rw [h, W1p0.valueL_apply, ← dirichletForcing_apply, dirichletForcing_apply_eq_setIntegral]

/-- If at almost every time some $`U \in W^{2,2}(V)` extends the restriction of $`u(t)` to
{lean}`V`, with norm at most $`g(t)` for a square integrable {lean}`g`, then such elements can be
chosen as a square integrable family in time. -/
private theorem exists_memLp_of_ae_exists_norm_le {V : Opens (EuclideanSpace ℝ ι)}
    (hVΩ : V ≤ Omega) {u : ℝ → W1p mu Omega 2}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo t₀ t₁)))
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo t₀ t₁)))
    (hex : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∃ U : Wkp mu V 2 2,
      Wkp.lowerOrder 1 U = W1p.restrictL hVΩ (u t) ∧ ‖U‖ ≤ g t) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        Wkp.lowerOrder 1 (U t) = W1p.restrictL hVΩ (u t) ∧ ‖U t‖ ≤ g t := by
  classical
  -- A choice of these elements at every time, with the defining property almost everywhere.
  have hchoice : ∀ t, ∃ U : Wkp mu V 2 2, (∃ U' : Wkp mu V 2 2,
      Wkp.lowerOrder 1 U' = W1p.restrictL hVΩ (u t) ∧ ‖U'‖ ≤ g t) →
      Wkp.lowerOrder 1 U = W1p.restrictL hVΩ (u t) ∧ ‖U‖ ≤ g t := fun t =>
    if hU : ∃ U' : Wkp mu V 2 2, Wkp.lowerOrder 1 U' = W1p.restrictL hVΩ (u t) ∧ ‖U'‖ ≤ g t
    then ⟨hU.choose, fun _ => hU.choose_spec⟩ else ⟨0, fun h' => absurd h' hU⟩
  choose U hU using hchoice
  replace hU : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      Wkp.lowerOrder 1 (U t) = W1p.restrictL hVΩ (u t) ∧ ‖U t‖ ≤ g t :=
    hex.mono fun t ht => hU t ht
  refine ⟨U, MemLp.of_le hg ?_ (hU.mono fun t ht => ht.2.trans (Real.le_norm_self _)), hU⟩
  -- Measurability: the values of `U` are those of the restrictions of `u`.
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  refine Wkp.aestronglyMeasurable_of_ae_value_eq
    ((W1p.value.comp (W1p.restrictL hVΩ)).continuous.comp_aestronglyMeasurable hu) ?_
  filter_upwards [hU] with t ht
  rw [Wkp.value_succ, ht.1]
  exact (Wkp.value_one (mu := mu) (Omega := V) (p := 2) _).trans (by simp)

section TimeDependent

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}

/-- *The interior $`H^2` estimate in space for a parabolic equation* (Evans, §7.1.3, Theorem 5, in
its interior form). Fix {lean}`M`. There is a constant $`C`, depending only on the dimension $`n`
and on {lean}`M`, with the following property. Let $`V` be open, let $`\delta > 0`, and let the
$`\delta`-thickening $`V_{\delta}` of $`V` lie in $`\Omega`. Let
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`
have, for almost every $`t \in (t_0, t_1)`, $`a(t, \cdot)` uniformly elliptic on $`V_{\delta}` with
constants $`\lambda \le \Lambda` and $`K`-Lipschitz there in the operator norm of its bilinear
forms, and $`b(t, \cdot), c(t, \cdot) \in L^\infty(\Omega)` with $`\|b(t, \cdot)\| \le \beta` and
$`|c(t, \cdot)| \le \gamma` almost everywhere on $`V_{\delta}`, and suppose that
$`\Lambda \le M \lambda`, $`\delta \beta \le M \lambda`, $`\delta K \le M \lambda` and
$`\delta^2 \gamma \le M \lambda`. Let $`u \in L^2(t_0, t_1; H^1(\Omega))` and $`d` satisfy, for
almost every $`t` and every $`v \in H^1_0(\Omega)`,

$`\langle d(t), v \rangle + B_t(u(t), v) = \langle F(t), v \rangle`,

where $`B_t` is the energy form of $`L(t)`, with $`F - d \in L^2(t_0, t_1; L^2(\Omega))`; for
example, $`u` is a weak solution of $`\partial_t u + L(t) u = F` in $`(t_0, t_1) \times \Omega` and
$`d = \partial_t u`. No boundary condition is imposed on $`u`. Then there is a square integrable
curve $`U` in $`W^{2,2}(V)` whose first-order part at almost every time is the restriction of
$`u(t)` to $`V`, with, at almost every time,

$`\|U(t)\| \le C (1 + \delta^{-2}) (\delta^2 \|F(t) - d(t)\| / \lambda + \|u(t)\|)`,

the norms on the right being those of $`L^2(\Omega)`, and hence, in $`L^2(t_0, t_1)`,

$`\|U\| \le C (1 + \delta^{-2}) (\delta^2 \|F - d\| / \lambda + \|u\|)`.

The constant does not depend on the coefficients beyond the bound {lean}`M` on the dimensionless
parameters, nor on $`u`, $`t_0`, $`t_1` or $`V`, which need not be bounded. This is the interior
estimate
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_norm_le_of_thickening` for
$`L(t) u(t) = F(t) - d(t)`, applied at almost every time. -/
theorem exists_memLp_lowerOrder_eq_restrictL_and_norm_le_of_thickening [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega V : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : ℝ → EuclideanSpace ℝ ι → ℝ⦄
      ⦃t₀ t₁ δ lam Lam beta gamma : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃F d : ℝ → Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : ℝ → W1p mu Omega 2⦄ (hδ : 0 < δ)
      (hΩ : Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega),
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        UniformlyEllipticOn (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) (a t) lam Lam) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), LipschitzOnWith K (fun x => matrixBilinearForm (a t x))
        (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)))) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), MemLp (b t) ⊤ (mu.restrict Omega)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), MemLp (c t) ⊤ (mu.restrict Omega)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict
        (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), ‖b t x‖ ≤ beta) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict
        (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), |c t x| ≤ gamma) →
      Lam ≤ M * lam → δ * beta ≤ M * lam → δ * K ≤ M * lam → δ ^ 2 * gamma ≤ M * lam →
      MemLp (F - d) 2 (volume.restrict (Ioo t₀ t₁)) → MemLp u 2 (volume.restrict (Ioo t₀ t₁)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        ⟪d t, W1p0.valueL v⟫_ℝ + energyFormH1 (a t) (b t) (c t) (u t) (v : W1p mu Omega 2) =
          ⟪F t, W1p0.valueL v⟫_ℝ) →
      ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
          Wkp.lowerOrder 1 (U t) = W1p.restrictL (SetLike.coe_subset_coe.mp
            ((Metric.self_subset_thickening hδ _).trans hΩ)) (u t) ∧
          ‖U t‖ ≤ C * (1 + δ⁻¹ ^ 2) * (δ ^ 2 * ‖F t - d t‖ / lam + ‖W1p.value (u t)‖)) ∧
        eLpNorm U 2 (volume.restrict (Ioo t₀ t₁)) ≤ ENNReal.ofReal (C * (1 + δ⁻¹ ^ 2)) *
          (ENNReal.ofReal (δ ^ 2 / lam) * eLpNorm (F - d) 2 (volume.restrict (Ioo t₀ t₁)) +
            eLpNorm (fun t => W1p.value (u t)) 2 (volume.restrict (Ioo t₀ t₁))) := by
  obtain ⟨C, hC, hH2⟩ :=
    UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_norm_le_of_thickening (ι := ι) M
  refine ⟨C, hC, fun mu _ Omega V a b c t₀ t₁ δ lam Lam beta gamma K F d u hδ hΩ hell hK hb hc hβ
    hγ hMΛ hMβ hMK hMγ hFd hu heq => ?_⟩
  set μ := volume.restrict (Ioo t₀ t₁)
  -- Without times the statement is empty; otherwise some time gives `0 < λ`.
  rcases eq_or_ne μ 0 with hμ | hμ
  · exact ⟨0, by simp [hμ], by simp [hμ], by simp [hμ]⟩
  have : (ae μ).NeBot := ae_neBot.2 hμ
  have hlam : 0 < lam := let ⟨_, ht⟩ := hell.exists; ht.pos
  have hval : MemLp (fun t => W1p.value (u t)) 2 μ :=
    (W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp_memLp' hu
  set C' := C * (1 + δ⁻¹ ^ 2)
  have hVΩ : V ≤ Omega :=
    SetLike.coe_subset_coe.mp ((Metric.self_subset_thickening hδ _).trans hΩ)
  -- At almost every time, the interior estimate for `L(t) u(t) = F(t) - d(t)`.
  have hex : ∀ᵐ t ∂μ, ∃ U : Wkp mu V 2 2, Wkp.lowerOrder 1 U = W1p.restrictL hVΩ (u t) ∧
      ‖U‖ ≤ C' * (δ ^ 2 * ‖F t - d t‖ / lam + ‖W1p.value (u t)‖) := by
    filter_upwards [heq, hell, hK, hb, hc, hβ, hγ] with t ht hellt hKt hbt hct hβt hγt
    obtain ⟨U, hU, hUn⟩ := hH2 mu hδ hΩ hellt hKt hbt hct hβt hγt hMΛ hMβ hMK hMγ
      (energyFormH1_eq_integral_sub ht)
    refine ⟨U, hU, hUn.trans ?_⟩
    gcongr
    exacts [Lp.toReal_eLpNorm_restrict_le_norm _ hΩ, Lp.toReal_eLpNorm_restrict_le_norm _ hΩ]
  obtain ⟨U, hUL, hU⟩ := exists_memLp_of_ae_exists_norm_le hVΩ hu.aestronglyMeasurable
    ((((hFd.norm.const_mul (δ ^ 2 / lam)).add hval.norm).const_mul C').ae_eq
      (.of_forall fun t => by simp only [Pi.add_apply, Pi.sub_apply]; ring)) hex
  refine ⟨U, hUL, hU, ?_⟩
  -- The bound in `L²(t₀, t₁)`.
  calc eLpNorm U 2 μ ≤ ENNReal.ofReal C' * eLpNorm ((δ ^ 2 / lam) • (fun t => ‖(F - d) t‖) +
        fun t => ‖W1p.value (u t)‖) 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hUL.aestronglyMeasurable (hU.mono fun t ht =>
          ht.2.trans_eq ?_) 2
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (div_nonneg (sq_nonneg δ) hlam.le)
          (norm_nonneg _)) (norm_nonneg _))]
        ring
    _ ≤ _ := by
      gcongr
      refine (eLpNorm_add_le (by norm_num)).trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (div_nonneg (sq_nonneg δ) hlam.le),
        eLpNorm_norm _ hFd.aestronglyMeasurable, eLpNorm_norm _ hval.aestronglyMeasurable]

/-- *Interior $`H^2` regularity in space on balls, for time-dependent coefficients.* Let the
coefficients of
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`
satisfy, for every $`t \in [t_0, t_1]`: $`a(t, \cdot)` is measurable, uniformly elliptic on
$`\Omega` and symmetric almost everywhere, and {lean}`a` is {lean}`L`-Lipschitz in time; and let
{lean}`b`, {lean}`c` be bounded and jointly measurable. Let {lean}`u` be a weak solution of
$`\partial_t u + L(t) u = F` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, with forcing $`F \in L^2(t_0, t_1; L^2(\Omega))`, whose
continuous $`L^2(\Omega)`-valued representative starts at $`u_0 \in H^1_0(\Omega)`. If
$`B(x_0, 2 r) \subseteq \Omega` and every $`x \mapsto a(t, x)` is {lean}`K`-Lipschitz on
$`B(x_0, 2 r)` in the operator norm of its bilinear forms, then
$`u \in L^2(t_0, t_1; H^2(B(x_0, r)))`: there is a square integrable curve $`U` in
$`W^{2,2}(B(x_0, r))` whose first-order part at almost every time $`t` is the restriction of
$`u(t)`.

No regularity of $`\partial\Omega`, no boundedness of $`\Omega` and no sign condition on {lean}`c`
is assumed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_ball_of_isSymm_of_lipschitz [DecidableEq ι] {L : ℝ}
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, (a t x).IsSymm)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ} {K : ℝ≥0} (hr : 0 < r)
    (hball : Metric.ball x₀ (2 * r) ⊆ Omega)
    (hK : ∀ t ∈ Icc t₀ t₁,
      LipschitzOnWith K (fun x => matrixBilinearForm (a t x)) (Metric.ball x₀ (2 * r)))
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ U : ℝ → Wkp mu ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2 2,
      MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) = W1p.restrictL
        (SetLike.coe_subset_coe.mp ((Metric.ball_subset_ball (by linarith : r ≤ 2 * r)).trans
          hball)) (u t : W1p mu Omega 2) := by
  -- The time derivative `d ∈ L²(t₀, t₁; L²(Ω))`.
  obtain ⟨d, hd, -, hu'd, -⟩ :=
    exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz ha hell hsymm hLip
      hb hc hb_bound hc_bound hF h hu hu' heq hw hae h₀
  -- Without times the statement is empty; otherwise some time gives `0 < λ`.
  rcases le_or_gt t₁ t₀ with ht | ht
  · exact ⟨0, by simp [Ioo_eq_empty_of_le ht], by simp [Ioo_eq_empty_of_le ht]⟩
  have hlam : 0 < lam := (hell t₀ (left_mem_Icc.2 ht.le)).pos
  -- The interior estimate on `B(x₀, r)`, whose `r`-thickening lies in `B(x₀, 2 r)`.
  have hΩ : Metric.thickening r (Metric.ball x₀ r) ⊆ Metric.ball x₀ (2 * r) :=
    (Metric.thickening_ball x₀ r r).trans_eq (by rw [two_mul])
  obtain ⟨C, -, hH2⟩ := exists_memLp_lowerOrder_eq_restrictL_and_norm_le_of_thickening (ι := ι)
    (max (max (Lam / lam) (r * beta / lam)) (max (r * K / lam) (r ^ 2 * gamma / lam)))
  have hI : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), t ∈ Icc t₀ t₁ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht
  have hb' := hb_bound.mono fun _ =>
    ae_restrict_of_forall_mem (μ := mu) Omega.isOpen.measurableSet
  have hc' := hc_bound.mono fun _ =>
    ae_restrict_of_forall_mem (μ := mu) Omega.isOpen.measurableSet
  obtain ⟨U, hUL, hU, -⟩ := hH2 mu (V := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) hr
    (hΩ.trans hball) (hI.mono fun t ht => (hell t ht).mono_set (hΩ.trans hball))
    (hI.mono fun t ht => (hK t ht).mono hΩ)
    (hb.ae_memLp_top_of_ae_bound hb') (hc.ae_memLp_top_of_ae_bound hc')
    (hb'.mono fun _ h => ae_restrict_of_ae_restrict_of_subset (hΩ.trans hball) h)
    (hc'.mono fun t h => (ae_restrict_of_ae_restrict_of_subset (hΩ.trans hball) h).mono
      fun x hx => (Real.norm_eq_abs (c t x)).symm.trans_le hx)
    ((div_le_iff₀ hlam).1 ((le_max_left _ _).trans (le_max_left _ _)))
    ((div_le_iff₀ hlam).1 ((le_max_right _ _).trans (le_max_left _ _)))
    ((div_le_iff₀ hlam).1 ((le_max_left _ _).trans (le_max_right _ _)))
    ((div_le_iff₀ hlam).1 ((le_max_right _ _).trans (le_max_right _ _)))
    (hF.sub hd) ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp_memLp' hu)
    (by filter_upwards [heq, hu'd] with t ht hdt v
        rw [← hdt v]
        exact ht v)
  exact ⟨U, hUL, hU.mono fun t ht => ht.1⟩

/-- *Interior $`H^2` regularity in space for the parabolic Dirichlet problem with time-dependent
coefficients* (Evans, §7.1.3, Theorem 5, in its interior form). Let the coefficients of
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`
satisfy, for every $`t \in [t_0, t_1]`: $`a(t, \cdot)` is uniformly elliptic on $`\Omega` and
symmetric almost everywhere, {lean}`a` is {lean}`L`-Lipschitz in time, and {lean}`a` is locally
Lipschitz in space uniformly in time: every point of $`\Omega` has a neighbourhood on which every
$`x \mapsto a(t, x)` is $`K`-Lipschitz, for one $`K`, in the operator norm of its bilinear forms.
Let {lean}`b`, {lean}`c` be bounded and jointly measurable. Let {lean}`u` be a weak solution of
$`\partial_t u + L(t) u = F` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, with forcing $`F \in L^2(t_0, t_1; L^2(\Omega))`, whose
continuous $`L^2(\Omega)`-valued representative starts at $`u_0 \in H^1_0(\Omega)`. Then
$`u \in L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`: on every open {lean}`V` whose closure is compact
and contained in $`\Omega` there is a family $`t \mapsto U(t) \in W^{2,2}(V)` in $`L^2(t_0, t_1)`
whose first-order part is the restriction of $`u(t)` to {lean}`V` for almost every $`t`. No
regularity of $`\partial\Omega`, no boundedness of $`\Omega` and no sign condition on {lean}`c` is
needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_of_isSymm_of_lipschitz [DecidableEq ι] {L : ℝ}
    (hell : ∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hK : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, ∀ t ∈ Icc t₀ t₁,
      LipschitzOnWith K (fun y => matrixBilinearForm (a t y)) s)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, (a t x).IsSymm)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (u t : W1p mu Omega 2) := by
  classical
  -- Each `a(t, ·)` is locally Lipschitz, hence continuous and measurable, on `Ω`.
  have ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega) := fun t ht =>
    (continuousOn_of_continuousOn_matrixBilinearForm (LocallyLipschitzOn.continuousOn
      fun x hx => let ⟨K, s, hs, hKs⟩ := hK x hx
        ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hKs t ht⟩)).aestronglyMeasurable
      Omega.isOpen.measurableSet
  -- Around each point of `closure V`, a ball of twice the radius lies in `Ω` and in a neighbourhood
  -- where `a` is Lipschitz in space uniformly in time.
  have hloc : ∀ x ∈ closure (V : Set (EuclideanSpace ℝ ι)), ∃ r > 0, ∃ K : ℝ≥0,
      Metric.ball x (2 * r) ⊆ Omega ∧ ∀ t ∈ Icc t₀ t₁,
        LipschitzOnWith K (fun y => matrixBilinearForm (a t y)) (Metric.ball x (2 * r)) := by
    intro x hx
    obtain ⟨K, s, hs, hKs⟩ := hK x (hVΩ hx)
    obtain ⟨ε, hε, hεs⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem hs (Omega.isOpen.mem_nhds (hVΩ hx)))
    have h2 : 2 * (ε / 2) = ε := by ring
    refine ⟨ε / 2, by positivity, K, ?_, fun t ht => (hKs t ht).mono ?_⟩ <;> rw [h2]
    exacts [hεs.trans inter_subset_right, hεs.trans inter_subset_left]
  choose! r hr K hball hKr using hloc
  -- Finitely many of the balls `B(x, r(x))` cover `closure V`.
  obtain ⟨T, hT⟩ := hV.elim_nhds_subcover' (fun x _ => Metric.ball x (r x))
    fun x hx => Metric.ball_mem_nhds x (hr x hx)
  set B : T → Opens (EuclideanSpace ℝ ι) := fun i =>
    ⟨Metric.ball i.val.val (r i.val.val), Metric.isOpen_ball⟩
  have hcov : V ≤ ⨆ i, B i := Opens.le_iSup_iff_subset_iUnion.2 fun x hx =>
    let ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hT (subset_closure hx))
    mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  -- On each ball, `u ∈ L²(t₀, t₁; H²)`.
  choose U hUL hU using fun i : T =>
    exists_memLp_lowerOrder_eq_restrictL_ball_of_isSymm_of_lipschitz ha hell hsymm hLip hb hc
      hb_bound hc_bound (hr _ i.val.property) (hball _ i.val.property) (hKr _ i.val.property) hF
      h hu hu' heq hw hae h₀
  -- At almost every time, the elements of `W^{2,2}` on the balls glue to one on `V`.
  refine (exists_memLp_of_ae_exists_norm_le _
    ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp_memLp' hu).aestronglyMeasurable
      (g := fun t => ∑ i, ‖U i t‖) (memLp_finsetSum _ fun i _ => (hUL i).norm) ?_).imp
        fun W hW => ⟨hW.1, hW.2.mono fun t ht => ht.1⟩
  filter_upwards [ae_all_iff.2 hU] with t ht
  obtain ⟨v, hv, hvn⟩ := Wkp.exists_lowerOrder_eq_restrictL_of_forall_lowerOrder_eq_restrictL
    (k := 1) _ _ hcov (u t : W1p mu Omega 2) (fun i => U i t) fun i => by
      rw [Wkp.restrictL_one]
      exact ht i
  rw [Wkp.restrictL_one] at hv
  exact ⟨v, hv, hvn⟩

/-- *The interior $`L^2(H^2)` estimate for the parabolic Dirichlet problem in terms of the data*
(Evans, §7.1.3, Theorem 5, in its interior form, for time-dependent coefficients). Fix {lean}`M`.
There is a constant $`C`, depending only on the dimension $`n` and on {lean}`M`, with the following
property. Let
$`L(t) u = -\partial_i(a^{ij}(t, \cdot) \partial_j u) + b^i(t, \cdot) \partial_i u + c(t, \cdot) u`
on $`[t_0, t_1]`, $`t_0 \le t_1`, where for every $`t \in [t_0, t_1]` the principal coefficient
$`a(t, \cdot)` is measurable, uniformly elliptic on $`\Omega` with constants $`\lambda, \Lambda` and
symmetric almost everywhere, and $`a` is Lipschitz in time with constant $`L`. Let $`b` and $`c` be
jointly measurable on $`(t_0, t_1) \times \Omega`, with $`\|b(t, \cdot)\| \le \beta` and
$`|c(t, \cdot)| \le \gamma` on $`\Omega` for almost every $`t`. Let $`V` be open with its
$`\delta`-thickening $`V_{\delta}` inside $`\Omega`, let $`x \mapsto a(t, x)` be $`K`-Lipschitz on
$`V_{\delta}` in the operator norm of its bilinear forms for almost every $`t`, and suppose that
$`\Lambda \le M \lambda`, $`\delta \beta \le M \lambda`, $`\delta K \le M \lambda` and
$`\delta^2 \gamma \le M \lambda`. Let $`u` be a weak solution of $`\partial_t u + L(t) u = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing
$`F \in L^2(t_0, t_1; L^2(\Omega))`, whose continuous $`L^2(\Omega)`-valued representative starts at
$`u_0 \in H^1_0(\Omega)`. Then there is a square integrable curve $`U` in $`W^{2,2}(V)` whose
first-order part at almost every time is the restriction of $`u(t)` to $`V`, with

$`\int_{t_0}^{t_1} \|U\|^2_{W^{2,2}(V)} \le 3 C^2 (1 + \delta^{-2})^2 (\delta^4 \lambda^{-2} (\|F\|^2 + E) + I)`,

where $`\|F\|^2 = \int_{t_0}^{t_1} \|F\|^2_{L^2}`,
$`I = (\lambda/2)^{-1} e^{2\kappa T} (\|u_0\|^2_{H^1} + (\lambda/2)^{-1} \|F\|^2)` with
$`T = t_1 - t_0` and $`\kappa = \lambda/2 + |\gamma| + \beta^2/(2\lambda)` bounds
$`\int_{t_0}^{t_1} \|u\|^2_{H^1}` by the energy estimate, and
$`E = 2 e^{2 L_+ T / \lambda} ((\Lambda + \lambda/2) \|u_0\|^2_{H^1} + 2 \|F\|^2 + 2 (|\beta| + |\gamma| + \lambda/2)^2 I)`
with $`L_+ = \max L 0` bounds $`\int_{t_0}^{t_1} \|\partial_t u\|^2_{L^2}` by the time-regularity
estimate. So $`u` is bounded in $`L^2(t_0, t_1; H^2(V))` by $`\|u_0\|_{H^1}` and $`\|F\|_{L^2(L^2)}`
alone, with a constant that depends only on $`n`, {lean}`M`, $`\delta`, $`\lambda`, $`\Lambda`,
$`\beta`, $`\gamma`, $`L` and $`T`. No regularity of $`\partial\Omega`, no boundedness of $`\Omega`
or $`V` and no sign condition on $`c` is needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_and_integral_norm_sq_le_of_isSymm_of_lipschitz
    [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega V : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : ℝ → EuclideanSpace ℝ ι → ℝ⦄
      ⦃t₀ t₁ δ lam Lam beta gamma L : ℝ⦄ ⦃K : ℝ≥0⦄ ⦃F : ℝ → Lp ℝ 2 (mu.restrict Omega)⦄
      ⦃u₀ : W1p0 mu Omega 2⦄ ⦃u : ℝ → W1p0 mu Omega 2⦄ ⦃u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)⦄
      ⦃w : ℝ → Lp ℝ 2 (mu.restrict Omega)⦄ (_ : t₀ ≤ t₁) (hδ : 0 < δ)
      (hΩ : Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega),
      (∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega)) →
      (∀ t ∈ Icc t₀ t₁, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam) →
      (∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, (a t x).IsSymm) →
      (∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
        ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), LipschitzOnWith K (fun x => matrixBilinearForm (a t x))
        (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)))) →
      AEStronglyMeasurable (Function.uncurry b)
        ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)) →
      AEStronglyMeasurable (Function.uncurry c)
        ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma) →
      Lam ≤ M * lam → δ * beta ≤ M * lam → δ * K ≤ M * lam → δ ^ 2 * gamma ≤ M * lam →
      MemLp F 2 (volume.restrict (Ioo t₀ t₁)) →
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
          (W1p0.valueL (u t))) u' 1 →
      MemLp u 2 (volume.restrict (Ioo t₀ t₁)) → MemLp u' 2 (volume.restrict (Ioo t₀ t₁)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ⟪F t, W1p0.valueL v⟫_ℝ) →
      ContinuousOn w (Icc t₀ t₁) →
      (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w →
      w t₀ = W1p0.valueL u₀ →
      ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
          Wkp.lowerOrder 1 (U t) = W1p.restrictL (SetLike.coe_subset_coe.mp
            ((Metric.self_subset_thickening hδ _).trans hΩ)) (u t : W1p mu Omega 2)) ∧
        ∫ t in Ioo t₀ t₁, ‖U t‖ ^ 2 ≤ 3 * (C * (1 + δ⁻¹ ^ 2)) ^ 2 *
          (δ ^ 4 / lam ^ 2 * ((∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2) +
            2 * Real.exp (2 * max L 0 * (t₁ - t₀) / lam) *
              ((Lam + lam / 2) * ‖u₀‖ ^ 2 + 2 * (∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2) +
                2 * (|beta| + |gamma| + lam / 2) ^ 2 * ((lam / 2)⁻¹ *
                  Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t₁ - t₀)) *
                    (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2)))) +
            (lam / 2)⁻¹ * Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t₁ - t₀)) *
              (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2)) := by
  obtain ⟨C, hC, hH2⟩ := exists_memLp_lowerOrder_eq_restrictL_and_norm_le_of_thickening (ι := ι) M
  refine ⟨C, hC, fun mu _ Omega V a b c t₀ t₁ δ lam Lam beta gamma L K F u₀ u u' w ht hδ hΩ ha
    hell hsymm hLip hK hb hc hb_bound hc_bound hMΛ hMβ hMK hMγ hF h hu hu' heq hw hae h₀ => ?_⟩
  have hI : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), t ∈ Icc t₀ t₁ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht
  obtain ⟨hlam, hlL, -⟩ := uniformlyEllipticOn_iff.1 (hell t₀ (left_mem_Icc.2 ht))
  have hLam : 0 < Lam := hlam.trans_le hlL
  -- `d = ∂ₜu`; time regularity bounds `∫ ‖d‖²` and the energy estimate bounds `∫ ‖u‖²_{H¹}`.
  obtain ⟨d, hd, -, hu'd, hE⟩ :=
    exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz ht
      ha hell hsymm hLip hb hc hb_bound hc_bound hF h hu hu' heq hw hae h₀
  have hu2 := integral_norm_sq_le_of_ae_add_energyFormH1_eq ht hlam (hI.mono fun t ht => ha t ht)
    (hI.mono fun t ht => hell t ht) hb hc hb_bound hc_bound hF h hu hu' heq hw hae h₀
  -- The interior estimate for `L(t) u(t) = F(t) - d(t)` at almost every time.
  have hb' := hb_bound.mono fun _ =>
    ae_restrict_of_forall_mem (μ := mu) Omega.isOpen.measurableSet
  have hc' := hc_bound.mono fun _ =>
    ae_restrict_of_forall_mem (μ := mu) Omega.isOpen.measurableSet
  obtain ⟨U, hUL, hU, -⟩ := hH2 mu hδ hΩ (hI.mono fun t ht => (hell t ht).mono_set hΩ) hK
    (hb.ae_memLp_top_of_ae_bound hb') (hc.ae_memLp_top_of_ae_bound hc')
    (hb'.mono fun _ h => ae_restrict_of_ae_restrict_of_subset hΩ h)
    (hc'.mono fun t h => (ae_restrict_of_ae_restrict_of_subset hΩ h).mono
      fun x hx => (Real.norm_eq_abs (c t x)).symm.trans_le hx)
    hMΛ hMβ hMK hMγ (hF.sub hd) ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp_memLp' hu)
    (by filter_upwards [heq, hu'd] with t ht hdt v using hdt v ▸ ht v)
  refine ⟨U, hUL, hU.mono fun t ht => ht.1, ?_⟩
  -- Square and integrate the pointwise estimate, then bound `∫ ‖d‖²` and `∫ ‖u‖²_{H¹}` by the data.
  have hr : 0 ≤ δ ^ 2 / lam := div_nonneg (sq_nonneg δ) hlam.le
  have hle : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ‖U t‖ ≤ C * (1 + δ⁻¹ ^ 2) *
      (δ ^ 2 / lam * ‖F t‖ + δ ^ 2 / lam * ‖d t‖ + ‖u t‖) := hU.mono fun t ht => ht.2.trans <| by
    rw [mul_div_right_comm, ← mul_add]
    gcongr
    exacts [norm_sub_le _ _, (W1p.norm_value_le _).trans_eq (Submodule.norm_coe _)]
  have hint := (integral_norm_sq_le_sq_mul_of_norm_le hUL (((hF.norm.const_mul (δ ^ 2 / lam)).add
    (hd.norm.const_mul (δ ^ 2 / lam))).add hu.norm) (hle.mono fun t ht => ht.trans
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (mul_nonneg hC (by positivity))))).trans
    (mul_le_mul_of_nonneg_left (integral_norm_sq_le_three_mul (hF.norm.const_mul _)
      (hd.norm.const_mul _) hu.norm (ae_of_all _ fun _ => rfl)) (sq_nonneg _))
  simp only [norm_mul, norm_norm, Real.norm_of_nonneg hr, mul_pow, integral_const_mul] at hint
  refine hint.trans ?_
  calc _ = 3 * (C * (1 + δ⁻¹ ^ 2)) ^ 2 * (δ ^ 4 / lam ^ 2 * ((∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2) +
        ∫ t in Ioo t₀ t₁, ‖d t‖ ^ 2) + ∫ t in Ioo t₀ t₁, ‖u t‖ ^ 2) := by ring
    _ ≤ _ := by
      -- `∫ ‖u‖²_{H¹}` is bounded by the energy estimate `hu2`, which `gcongr` finds.
      gcongr 3 * _ * (_ * (_ + ?_) + ?_)
      -- `∫ ‖d‖²` is bounded at any time where the time-regularity estimate holds.
      rcases eq_or_ne (volume.restrict (Ioo t₀ t₁)) 0 with hμ | hμ
      · rw [hμ, integral_zero_measure]
        positivity
      · have : (ae (volume.restrict (Ioo t₀ t₁))).NeBot := ae_neBot.2 hμ
        obtain ⟨t, ht⟩ := hE.exists
        nlinarith [sq_nonneg ‖u t‖]

end TimeDependent

section TimeIndependent

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- *Interior $`H^2` regularity in space on balls for the parabolic Dirichlet problem.* Let the
coefficients of $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be independent of
time, with {lean}`a` uniformly elliptic on $`\Omega` and symmetric almost everywhere, and {lean}`b`,
{lean}`c` bounded and measurable. Let {lean}`u` be a weak solution of $`\partial_t u + L u = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing
$`F \in L^2(t_0, t_1; L^2(\Omega))`, whose continuous $`L^2(\Omega)`-valued representative starts at
$`u_0 \in H^1_0(\Omega)`. If $`B(x_0, 2 r) \subseteq \Omega` and $`x \mapsto a(x)` is Lipschitz on
$`B(x_0, 2 r)` in the operator norm of its bilinear forms, then
$`u \in L^2(t_0, t_1; H^2(B(x_0, r)))`: there is a square integrable curve $`U` in
$`W^{2,2}(B(x_0, r))` whose first-order part at almost every time $`t` is the restriction of
$`u(t)`.

No regularity of $`\partial\Omega`, no boundedness of $`\Omega` and no sign condition on {lean}`c`
is assumed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_ball_of_isSymm [DecidableEq ι]
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsymm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ} {K : ℝ≥0} (hr : 0 < r)
    (hball : Metric.ball x₀ (2 * r) ⊆ Omega)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Metric.ball x₀ (2 * r)))
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ U : ℝ → Wkp mu ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2 2,
      MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) = W1p.restrictL
        (SetLike.coe_subset_coe.mp ((Metric.ball_subset_ball (by linarith : r ≤ 2 * r)).trans
          hball)) (u t : W1p mu Omega 2) :=
  exists_memLp_lowerOrder_eq_restrictL_ball_of_isSymm_of_lipschitz (a := fun _ => a)
    (b := fun _ => b) (c := fun _ => c) (L := 0) (fun _ _ => ha) (fun _ _ => hell)
    (fun _ _ => hsymm) (fun _ _ _ _ => ae_of_all _ fun _ _ _ => by simp)
    hb.comp_snd hc.comp_snd (ae_of_all _ fun _ => hb_bound) (ae_of_all _ fun _ => hc_bound) hr
    hball (fun _ _ => hK) hF h hu hu' heq hw hae h₀

/-- *Interior $`H^2` regularity in space for the parabolic Dirichlet problem* (Evans, §7.1.3,
Theorem 5, in its interior form). Let the coefficients of
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be independent of time, with
{lean}`a` uniformly elliptic on $`\Omega`, symmetric almost everywhere and locally Lipschitz on
$`\Omega` in the operator norm of its bilinear forms, and {lean}`b`, {lean}`c` bounded and
measurable. Let {lean}`u` be a weak solution of $`\partial_t u + L u = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with forcing
$`F \in L^2(t_0, t_1; L^2(\Omega))`, whose continuous $`L^2(\Omega)`-valued representative starts at
$`u_0 \in H^1_0(\Omega)`. Then $`u \in L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`: on every open
{lean}`V` whose closure is compact and contained in $`\Omega` there is a family
$`t \mapsto U(t) \in W^{2,2}(V)` in $`L^2(t_0, t_1)` whose first-order part is the restriction of
$`u(t)` to {lean}`V` for almost every $`t`. No regularity of $`\partial\Omega`, no boundedness of
$`\Omega` and no sign condition on {lean}`c` is needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_of_isSymm [DecidableEq ι]
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι)) fun x => matrixBilinearForm (a x))
    (hsymm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (u t : W1p mu Omega 2) :=
  exists_memLp_lowerOrder_eq_restrictL_of_isSymm_of_lipschitz (a := fun _ => a)
    (b := fun _ => b) (c := fun _ => c) (L := 0) (fun _ _ => hell)
    (fun x hx => let ⟨K, s, hs, hKs⟩ := hK hx
      ⟨K, s, nhdsWithin_eq_nhds.2 (Omega.isOpen.mem_nhds hx) ▸ hs, fun _ _ => hKs⟩)
    (fun _ _ => hsymm) (fun _ _ _ _ => ae_of_all _ fun _ _ _ => by simp)
    hb.comp_snd hc.comp_snd (ae_of_all _ fun _ => hb_bound) (ae_of_all _ fun _ => hc_bound) hF h
    hu hu' heq hw hae h₀ hV hVΩ

end TimeIndependent

end PDE

end TauCeti
