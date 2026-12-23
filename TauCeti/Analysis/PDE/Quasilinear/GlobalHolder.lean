/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Quasilinear.Existence
public import TauCeti.Analysis.PDE.Regularity.Boundary.Normalized
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder continuous solutions of quasilinear Dirichlet problems

Let $`\Omega \subseteq \mathbb{R}^n` be a bounded Lipschitz domain, $`n \ge 1`, and let
$`A : \Omega \times \mathbb{R} \to \operatorname{Mat}(n, \mathbb{R})` be a Carathéodory coefficient:
$`x \mapsto A(x, s)` is measurable for every $`s`, and $`s \mapsto A(x, s)` is continuous for almost
every $`x`. Suppose that every $`A(\cdot, s)` is uniformly elliptic and bounded with the same
constants $`0 < \lambda \le \Lambda`. Consider the quasilinear Dirichlet problem

$`-\operatorname{div}(A(x, u) \nabla u) = f + \operatorname{div}(F)` in $`\Omega`, $`u = G` on
$`\partial\Omega`,

with $`f \in L^r(\Omega)`, $`r > 1`, $`r > n/2`, $`F \in L^q(\Omega; \mathbb{R}^n)`, $`q > 2`,
$`q > n`, and boundary values $`G` bounded by $`K_0` and $`K_1`-Lipschitz on $`\Omega`, attained in
the sense that $`u - g \in H^1_0(\Omega)` for some $`g \in H^1(\Omega)` whose value is $`G` almost
everywhere on $`\Omega`. Its weak form is

$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} f \varphi - \int_{\Omega} \langle F, \nabla\varphi\rangle`
for every $`\varphi \in H^1_0(\Omega)`.

This file proves that every weak solution agrees almost everywhere on $`\Omega` with a function that
is $`\alpha`-Hölder on $`\Omega` with constant

$`C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`,

for every exponent $`\alpha` with $`0 < \alpha < \min \alpha_0 (2 - n/r) (1 - n/q)`, where
$`\alpha_0 > 0` is a boundary De Giorgi exponent depending only on $`\Omega`, $`\lambda` and
$`\Lambda`, not on $`r` and $`q`, and $`C` depends on these and on $`r`, $`q` and $`\alpha`
({forward}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`). This is the range of
exponents of the linear estimate. In particular the estimate does not depend on $`A` beyond its
ellipticity constants, and it holds for every weak solution, whether or not the problem has only
one. The supremum of $`|u|` obeys the same bound, so $`u` agrees almost everywhere with an element
of the Hölder space $`C^{0,\alpha}(\Omega)` whose norm is at most
$`C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`
({forward}`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_quasilinear`). Weak solutions exist
in every dimension, so the problem has a weak solution with such a Hölder representative, in the
{name}`Set.IsLipschitzDomain` namespace
({forward (full := Set.IsLipschitzDomain.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith)}`exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith`).
Such a function extends uniquely to a Hölder function on the closure of $`\Omega`. A coefficient
that is uniformly elliptic on $`\operatorname{closure}(\Omega)`, and on each bounded range of $`s`
Hölder in $`x` and Lipschitz in $`s`, is a Carathéodory coefficient satisfying these hypotheses
({forward}`TauCeti.PDE.caratheodory_of_holderOnWith`).

The estimates are also stated normalized by the ellipticity constant: if
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, then $`\alpha_0` and $`C` depend on
$`\operatorname{ratio}` in place of $`\lambda` and $`\Lambda`, and the bounds hold for every
$`\lambda > 0`, with the data $`f` and $`F` still entering divided by $`\lambda`. In the
{name}`Set.IsLipschitzDomain` namespace these are
{forward (full := Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear_of_le_mul)}`exists_ae_eq_and_holderOnWith_quasilinear_of_le_mul`,
{forward (full := Set.IsLipschitzDomain.exists_le_and_ae_eq_and_holderOnWith_quasilinear_of_le_mul)}`exists_le_and_ae_eq_and_holderOnWith_quasilinear_of_le_mul`,
{forward (full := Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_quasilinear_of_le_mul)}`exists_ae_eq_extend_and_norm_le_quasilinear_of_le_mul`
and
{forward (full := Set.IsLipschitzDomain.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith_of_le_mul)}`exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith_of_le_mul`.
The forms for fixed $`\lambda, \Lambda` are the cases $`\operatorname{ratio} = \Lambda / \lambda`.

Two adapters feed the estimate. On $`\mathbb{R}^n`, for $`f \in L^q(\Omega)` with $`q > n`, it
applies with an exponent $`r \le q`
({forward}`Set.IsLipschitzDomain.exists_le_and_ae_eq_and_holderOnWith_quasilinear`). A weak solution
tested against test functions solves the equation against all of $`H^1_0(\Omega)`, in the form the
estimate uses
({forward}`TauCeti.PDE.energyFormH1_quasilinear_eq_setIntegral_sub_setIntegral_neg_inner`).

## The argument

A weak solution $`u` solves the linear problem with the frozen coefficient $`a(x) = A(x, u(x))`,
which is measurable ({name}`MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt`) and
uniformly elliptic with the constants $`\lambda, \Lambda`, so the global Hölder estimate for linear
equations with measurable coefficients
({name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`) applies to it. Its
exponent and constant were chosen before the coefficient, which is why the bound is uniform in $`A`.
The normalized forms apply in the same way the linear estimate normalized by the ellipticity
constant, {name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul`.

For existence, the data define the functional
$`\varphi \mapsto \int_{\Omega} f \varphi - \int_{\Omega} \langle F, \nabla\varphi\rangle` on
$`H^1_0(\Omega)`, continuous because $`r > 2n/(n + 2)`
({name}`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`) and $`q \ge 2`
({name}`TauCeti.PDE.divergenceForcing`). Schauder's theorem gives a weak solution
({name}`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`), to which the
estimate applies.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.29 (the global Hölder estimate) and Section 11.3 (quasilinear equations by
  Schauder's theorem, with Hölder estimates uniform in the frozen coefficient).
* M. Chipot, _Elliptic Equations: An Introductory Course_, Birkhäuser, 2009, Section 11.2.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace Set.IsLipschitzDomain

open TauCeti TauCeti.PDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Hölder continuity up to the boundary of weak solutions of quasilinear Dirichlet problems,
normalized by the ellipticity constant.* Let $`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a
bounded Lipschitz domain, and fix a bound {lean}`ratio` for the ellipticity ratio. There is an
exponent $`\alpha_0 > 0`, depending only on $`\Omega`, {lean}`ratio` and the normalization of the
additive Haar measure {lean}`mu`, with the following property. Let $`r > 1` with $`r > n/2`, let
$`q > 2` with $`q > n`, and let $`\alpha` be any exponent with
$`0 < \alpha < \min \alpha_0 (2 - n/r) (1 - n/q)`. There is $`C > 0`, depending only on these
quantities, such that the following holds. Let $`A` be a Carathéodory coefficient on $`\Omega` with
every $`A(\cdot, s)` uniformly elliptic with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`, and let $`f`, $`F`, $`u`, $`g` and
$`G` be as in {forward}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`, so that
$`u \in H^1(\Omega)` is a weak solution of
$`-\operatorname{div}(A(x, u) \nabla u) = f + \operatorname{div}(F)` with
$`u - g \in H^1_0(\Omega)`, and the value $`G` of $`g` is bounded by $`K_0` and $`K_1`-Lipschitz on
$`\Omega`. Then $`u` agrees almost everywhere on $`\Omega` with a function that is $`\alpha`-Hölder
on $`\Omega` with constant

$`C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`.

So the exponent and the constant are uniform over all coefficients whose ellipticity ratio is at
most {lean}`ratio`, whatever their ellipticity constant $`\lambda`. Compare
{forward}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`, whose $`\alpha_0` and
$`C` depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_ae_eq_and_holderOnWith_quasilinear_of_le_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam Lam : ℝ} {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u g : W1p mu Omega 2}
        {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x => A x s) lam Lam) →
        Lam ≤ ratio * lam →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (mu.restrict Omega)) →
        (∀ᵐ x ∂mu.restrict Omega, Continuous (A x)) →
        MemLp f r (mu.restrict Omega) →
        MemLp F q (mu.restrict Omega) →
        u - g ∈ w1p0Submodule mu Omega 2 →
        (∀ φ : W1p0 mu Omega 2,
          energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (φ : W1p mu Omega 2) x ∂mu -
              ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p mu Omega 2) x⟫ ∂mu) →
        W1p.value g =ᵐ[mu.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
        ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
          HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
              (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal
            α v Omega := by
  obtain ⟨α₀, hα₀, hlin⟩ :=
    hΩ.exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul (mu := mu) hb ratio
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hlin⟩ := hlin hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun hA hratio hAm hAc hf hF hug hu hgG hG hG0 => ?_⟩
  -- The coefficient frozen at `u` is measurable and uniformly elliptic with the constants `λ, Λ`.
  exact hlin (UniformlyEllipticOn.apply_of_forall hA _) hratio
    ((Lp.aestronglyMeasurable _).apply_of_forall_of_continuousAt hAm
      (hAc.mono fun _ hx => hx.continuousAt)) hf hF hug hu hgG hG hG0

/-- *Hölder continuity up to the boundary of weak solutions of quasilinear Dirichlet problems.* Let
$`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a bounded Lipschitz domain. There is an exponent
$`\alpha_0 > 0`, a boundary De Giorgi exponent depending only on $`\Omega`, $`\lambda`, $`\Lambda`
and the normalization of the additive Haar measure {lean}`mu`, with the following property. Let
$`r > 1` with $`r > n/2`, let $`q > 2` with $`q > n`, and let $`\alpha` be any exponent with
$`0 < \alpha < \min \alpha_0 (2 - n/r) (1 - n/q)`. There is $`C > 0`, depending only on these
quantities, such that the following holds. Let $`A` be a Carathéodory coefficient on $`\Omega` with
every $`A(\cdot, s)` uniformly elliptic with constants $`\lambda, \Lambda`, let $`f \in L^r(\Omega)`
and $`F \in L^q(\Omega; \mathbb{R}^n)`, and let $`G` be bounded by $`K_0` and $`K_1`-Lipschitz on
$`\Omega`. Let $`u \in H^1(\Omega)` be a weak solution of
$`-\operatorname{div}(A(x, u) \nabla u) = f + \operatorname{div}(F)` with boundary values $`G`:
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} f \varphi - \int_{\Omega} F \cdot \nabla\varphi`
for every $`\varphi \in H^1_0(\Omega)`, and $`u - g \in H^1_0(\Omega)` for some $`g \in H^1(\Omega)`
whose value is $`G` almost everywhere on $`\Omega`. Then $`u` agrees almost everywhere on $`\Omega`
with a function that is $`\alpha`-Hölder on $`\Omega` with constant

$`C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`.

The exponents are those of the linear estimate
{name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`, and $`\alpha_0` does not
depend on the data exponents $`r` and $`q`. -/
theorem exists_ae_eq_and_holderOnWith_quasilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u g : W1p mu Omega 2}
        {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x => A x s) lam Lam) →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (mu.restrict Omega)) →
        (∀ᵐ x ∂mu.restrict Omega, Continuous (A x)) →
        MemLp f r (mu.restrict Omega) →
        MemLp F q (mu.restrict Omega) →
        u - g ∈ w1p0Submodule mu Omega 2 →
        (∀ φ : W1p0 mu Omega 2,
          energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (φ : W1p mu Omega 2) x ∂mu -
              ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p mu Omega 2) x⟫ ∂mu) →
        W1p.value g =ᵐ[mu.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
        ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
          HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
              (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal
            α v Omega := by
  -- Uniform ellipticity forces `0 < λ`, so `Λ ≤ (Λ / λ) λ`.
  obtain ⟨α₀, hα₀, H⟩ :=
    hΩ.exists_ae_eq_and_holderOnWith_quasilinear_of_le_mul (mu := mu) hb (Lam / lam)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  exact ⟨C, hC, fun hA => H hA (div_mul_cancel₀ Lam (hA 0).pos.ne').ge⟩

/-- *The global Hölder estimate for $`f \in L^q(\Omega)` with $`q > n`, normalized by the
ellipticity constant.* Let $`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a bounded Lipschitz
domain, $`n < q \le \infty`, and fix a bound {lean}`ratio` for the ellipticity ratio. Then the
estimate of {name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear_of_le_mul` holds
with an exponent $`r \le q` for the right-hand side $`f`, so that it applies to every
$`f \in L^q(\Omega)`, and with the exponent $`n + 2` for the divergence datum $`F`, at one exponent
$`\alpha \in (0, 1]` and with one constant $`C > 0` depending only on $`\Omega`, {lean}`ratio`,
{lean}`q` and the normalization of {lean}`mu`, for coefficients with ellipticity constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`, whatever $`\lambda`. -/
theorem exists_le_and_ae_eq_and_holderOnWith_quasilinear_of_le_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ)
    {q : ℝ≥0∞} (hqn : (Fintype.card ι : ℝ≥0∞) < q) :
    ∃ (r α : ℝ≥0) (C : ℝ), (r : ℝ≥0∞) ≤ q ∧ 0 < α ∧ (α : ℝ) ≤ 1 ∧ 0 < C ∧
      ∀ {lam Lam : ℝ} {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u g : W1p mu Omega 2}
        {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x => A x s) lam Lam) →
        Lam ≤ ratio * lam →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (mu.restrict Omega)) →
        (∀ᵐ x ∂mu.restrict Omega, Continuous (A x)) →
        MemLp f r (mu.restrict Omega) →
        MemLp F ((Fintype.card ι + 2 : ℝ≥0) : ℝ≥0∞) (mu.restrict Omega) →
        u - g ∈ w1p0Submodule mu Omega 2 →
        (∀ φ : W1p0 mu Omega 2,
          energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (φ : W1p mu Omega 2) x ∂mu -
              ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p mu Omega 2) x⟫ ∂mu) →
        W1p.value g =ᵐ[mu.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
        ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
          HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
              (eLpNorm F ((Fintype.card ι + 2 : ℝ≥0) : ℝ≥0∞) (mu.restrict Omega)).toReal / lam +
                K₀ + K₁)).toNNReal α v Omega := by
  obtain ⟨r, hnr, hrq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hqn
  have hnr' : (Fintype.card ι : ℝ) < r := by exact_mod_cast hnr
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr' : (1 : ℝ) < r := by linarith
  have hr : (1 : ℝ≥0) < r := by exact_mod_cast hr'
  have hrn : (Fintype.card ι : ℝ) < 2 * r := by linarith
  have hqn' : (Fintype.card ι : ℝ) < ((Fintype.card ι + 2 : ℝ≥0) : ℝ) := by push_cast; linarith
  obtain ⟨α₀, hα₀, H⟩ := hΩ.exists_ae_eq_and_holderOnWith_quasilinear_of_le_mul (mu := mu) hb ratio
  -- Any exponent below `α₀` and the two Morrey gains will do.
  obtain ⟨α, hα, hαα₀, hαr, hαq⟩ := exists_pos_lt_and_lt_two_sub_div_and_lt_one_sub_div hα₀
    (Nat.cast_nonneg (Fintype.card ι)) hrn hqn'
  obtain ⟨C, hC, H⟩ := H hr hrn (by push_cast; linarith) hqn' hα hαα₀ hαr hαq
  exact ⟨r, α, C, hrq.le, hα, hαq.le.trans (sub_le_self _ (by positivity)), hC, H⟩

/-- *The global Hölder estimate for $`f \in L^q(\Omega)` with $`q > n`.* Let
$`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a bounded Lipschitz domain and $`n < q \le \infty`.
Then the estimate of {name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear` holds
with an exponent $`r \le q` for the right-hand side $`f`, so that it applies to every
$`f \in L^q(\Omega)`, and with the exponent $`n + 2` for the divergence datum $`F`, at one exponent
$`\alpha \in (0, 1]` and with one constant $`C > 0` depending only on $`\Omega`, $`\lambda`,
$`\Lambda`, {lean}`q` and the normalization of {lean}`mu`. -/
theorem exists_le_and_ae_eq_and_holderOnWith_quasilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (lam Lam : ℝ)
    {q : ℝ≥0∞} (hqn : (Fintype.card ι : ℝ≥0∞) < q) :
    ∃ (r α : ℝ≥0) (C : ℝ), (r : ℝ≥0∞) ≤ q ∧ 0 < α ∧ (α : ℝ) ≤ 1 ∧ 0 < C ∧
      ∀ {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u g : W1p mu Omega 2}
        {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x => A x s) lam Lam) →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (mu.restrict Omega)) →
        (∀ᵐ x ∂mu.restrict Omega, Continuous (A x)) →
        MemLp f r (mu.restrict Omega) →
        MemLp F ((Fintype.card ι + 2 : ℝ≥0) : ℝ≥0∞) (mu.restrict Omega) →
        u - g ∈ w1p0Submodule mu Omega 2 →
        (∀ φ : W1p0 mu Omega 2,
          energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (φ : W1p mu Omega 2) x ∂mu -
              ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p mu Omega 2) x⟫ ∂mu) →
        W1p.value g =ᵐ[mu.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
        ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
          HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
              (eLpNorm F ((Fintype.card ι + 2 : ℝ≥0) : ℝ≥0∞) (mu.restrict Omega)).toReal / lam +
                K₀ + K₁)).toNNReal α v Omega := by
  -- Uniform ellipticity forces `0 < λ`, so `Λ ≤ (Λ / λ) λ`.
  obtain ⟨r, α, C, hrq, hα, hα1, hC, H⟩ :=
    hΩ.exists_le_and_ae_eq_and_holderOnWith_quasilinear_of_le_mul (mu := mu) hb (Lam / lam) hqn
  exact ⟨r, α, C, hrq, hα, hα1, hC, fun hA => H hA (div_mul_cancel₀ Lam (hA 0).pos.ne').ge⟩

/-- *The global $`C^{0,\alpha}` estimate for weak solutions of quasilinear Dirichlet problems,
normalized by the ellipticity constant.* Let $`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a
bounded Lipschitz domain, and fix a bound {lean}`ratio` for the ellipticity ratio. There is an
exponent $`\alpha_0 > 0`, depending only on $`\Omega`, {lean}`ratio` and the normalization of the
additive Haar measure {lean}`mu`, with the following property. Let $`r > 1` with $`r > n/2`, let
$`q > 2` with $`q > n`, and let $`\alpha` be any exponent with
$`0 < \alpha < \min \alpha_0 (2 - n/r) (1 - n/q)`. There is $`C > 0`, depending only on these
quantities, such that the following holds. Let $`A` be a Carathéodory coefficient on $`\Omega` with
every $`A(\cdot, s)` uniformly elliptic with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`, and let $`f`, $`F`, $`u`, $`g` and
$`G` be as in {name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`. Then $`u`
agrees almost everywhere on $`\Omega` with an element $`v` of the Hölder space
$`C^{0,\alpha}(\Omega)` with

$`\|v\|_{C^{0,\alpha}(\Omega)} \le C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`.

Compare {forward}`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_quasilinear`, whose
$`\alpha_0` and $`C` depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_ae_eq_extend_and_norm_le_quasilinear_of_le_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam Lam : ℝ} {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u g : W1p mu Omega 2}
        {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x => A x s) lam Lam) →
        Lam ≤ ratio * lam →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (mu.restrict Omega)) →
        (∀ᵐ x ∂mu.restrict Omega, Continuous (A x)) →
        MemLp f r (mu.restrict Omega) →
        MemLp F q (mu.restrict Omega) →
        u - g ∈ w1p0Submodule mu Omega 2 →
        (∀ φ : W1p0 mu Omega 2,
          energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (φ : W1p mu Omega 2) x ∂mu -
              ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p mu Omega 2) x⟫ ∂mu) →
        W1p.value g =ᵐ[mu.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
        ∃ v : CkHolderSpaceOn 0 α Omega ℝ, W1p.value u =ᵐ[mu.restrict Omega] v.extend ∧
          ‖v‖ ≤ C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
            (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁) := by
  obtain ⟨α₀, hα₀, hlin⟩ :=
    hΩ.exists_ae_eq_extend_and_norm_le_add_divergence_of_le_mul (mu := mu) hb ratio
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hlin⟩ := hlin hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun hA hratio hAm hAc hf hF hug hu hgG hG hG0 => ?_⟩
  -- The coefficient frozen at `u` is measurable and uniformly elliptic with the constants `λ, Λ`.
  exact hlin (UniformlyEllipticOn.apply_of_forall hA _) hratio
    ((Lp.aestronglyMeasurable _).apply_of_forall_of_continuousAt hAm
      (hAc.mono fun _ hx => hx.continuousAt)) hf hF hug hu hgG hG hG0

/-- *The global $`C^{0,\alpha}` estimate for weak solutions of quasilinear Dirichlet problems.* Let
$`\Omega \subseteq \mathbb{R}^n`, $`n \ge 1`, be a bounded Lipschitz domain. There is an exponent
$`\alpha_0 > 0`, depending only on $`\Omega`, $`\lambda`, $`\Lambda` and the normalization of the
additive Haar measure {lean}`mu`, with the following property. Let $`r > 1` with $`r > n/2`, let
$`q > 2` with $`q > n`, and let $`\alpha` be any exponent with
$`0 < \alpha < \min \alpha_0 (2 - n/r) (1 - n/q)`. There is $`C > 0`, depending only on these
quantities, such that the following holds. Let $`A`, $`f`, $`F`, $`u`, $`g` and $`G` be as in
{name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`, so that
$`u \in H^1(\Omega)` is a weak solution of
$`-\operatorname{div}(A(x, u) \nabla u) = f + \operatorname{div}(F)` with
$`u - g \in H^1_0(\Omega)`, and the value $`G` of $`g` is bounded by $`K_0` and $`K_1`-Lipschitz on
$`\Omega`. Then $`u` agrees almost everywhere on $`\Omega` with an element $`v` of the Hölder space
$`C^{0,\alpha}(\Omega)` with

$`\|v\|_{C^{0,\alpha}(\Omega)} \le C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`,

a bound on the supremum of $`|v|` as well as on its $`\alpha`-Hölder seminorm. It does not depend on
$`A` beyond its ellipticity constants, and it holds for every weak solution. -/
theorem exists_ae_eq_extend_and_norm_le_quasilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u g : W1p mu Omega 2}
        {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x => A x s) lam Lam) →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (mu.restrict Omega)) →
        (∀ᵐ x ∂mu.restrict Omega, Continuous (A x)) →
        MemLp f r (mu.restrict Omega) →
        MemLp F q (mu.restrict Omega) →
        u - g ∈ w1p0Submodule mu Omega 2 →
        (∀ φ : W1p0 mu Omega 2,
          energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (φ : W1p mu Omega 2) x ∂mu -
              ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p mu Omega 2) x⟫ ∂mu) →
        W1p.value g =ᵐ[mu.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
        ∃ v : CkHolderSpaceOn 0 α Omega ℝ, W1p.value u =ᵐ[mu.restrict Omega] v.extend ∧
          ‖v‖ ≤ C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
            (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁) := by
  -- Uniform ellipticity forces `0 < λ`, so `Λ ≤ (Λ / λ) λ`.
  obtain ⟨α₀, hα₀, H⟩ :=
    hΩ.exists_ae_eq_extend_and_norm_le_quasilinear_of_le_mul (mu := mu) hb (Lam / lam)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  exact ⟨C, hC, fun hA => H hA (div_mul_cancel₀ Lam (hA 0).pos.ne').ge⟩

/-- *Existence of Hölder continuous weak solutions of quasilinear Dirichlet problems, with the
estimate normalized by the ellipticity constant.* Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a
bounded Lipschitz domain, and fix a bound {lean}`ratio` for the ellipticity ratio. There is an
exponent $`\alpha_0 > 0`, depending only on $`\Omega` and {lean}`ratio`, with the following
property. Let $`r > 1` with $`r > (n + 1)/2`, let $`q > 2` with $`q > n + 1`, and let $`\alpha` be
any exponent with $`0 < \alpha < \min \alpha_0 (2 - (n + 1)/r) (1 - (n + 1)/q)`. There is $`C > 0`,
depending only on these quantities, such that the following holds. Let $`A` be a Carathéodory
coefficient on $`\Omega` with every $`A(\cdot, s)` uniformly elliptic with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`, let $`f \in L^r(\Omega)` and
$`F \in L^q(\Omega; \mathbb{R}^{n+1})`, and let $`g \in H^1(\Omega)` have a value $`G` that is
bounded by $`K_0` and $`K_1`-Lipschitz on $`\Omega`. Then there is $`u \in H^1(\Omega)` with
$`u - g \in H^1_0(\Omega)` and

$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} f \varphi - \int_{\Omega} F \cdot \nabla\varphi`
for every $`\varphi \in H^1_0(\Omega)`,

which agrees almost everywhere on $`\Omega` with a function that is $`\alpha`-Hölder on $`\Omega`
with constant $`C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`. No
uniqueness is claimed. -/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith_of_le_mul
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (n + 1 : ℝ) < 2 * r → 2 < (q : ℝ) →
    (n + 1 : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (n + 1 : ℝ) / r → (α : ℝ) < 1 - (n + 1 : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam Lam : ℝ}
        {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {g : W1p volume Omega 2} {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (fun x => A x s) lam Lam) →
        Lam ≤ ratio * lam →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega)) →
        (∀ᵐ x ∂volume.restrict Omega, Continuous (A x)) →
        MemLp f r (volume.restrict Omega) →
        MemLp F q (volume.restrict Omega) →
        W1p.value g =ᵐ[volume.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G x| ≤ K₀) →
        ∃ u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
          (∀ φ : W1p0 volume Omega 2,
            energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p volume Omega 2) =
              ∫ x in Omega, f x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
                ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume) ∧
          ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
            W1p.value u =ᵐ[volume.restrict Omega] v ∧
            HolderOnWith (C * ((eLpNorm f r (volume.restrict Omega)).toReal / lam +
                (eLpNorm F q (volume.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal
              α v Omega := by
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  obtain ⟨α₀, hα₀, hreg⟩ :=
    hΩ.exists_ae_eq_and_holderOnWith_quasilinear_of_le_mul (mu := volume) hb ratio
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hreg⟩ := hreg hr (by rwa [hcard]) hq (by rwa [hcard]) hα hαα₀
    (by rwa [hcard]) (by rwa [hcard])
  refine ⟨C, hC, fun {lam Lam A f F g G K₀ K₁} hA hratio hAm hAc hf hF hgG hG hG0 => ?_⟩
  have hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ∞ := hb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hfin
  -- The forcing `φ ↦ ∫_Ω f φ - ∫_Ω F · ∇φ` is a continuous linear functional on `H¹₀(Ω)`.
  have hrn' : (Fintype.card (Fin (n + 1)) : ℝ) * (2 - r) < 2 * r :=
    mul_two_sub_lt_two_mul_of_lt_two_mul (Nat.cast_nonneg _) (by exact_mod_cast hr)
      (by rwa [hcard])
  obtain ⟨ℓf, hℓf⟩ := W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp hfin hr
    (by rwa [finrank_euclideanSpace]) hf
  have hF2 : MemLp F 2 (volume.restrict Omega) := hF.mono_exponent (by exact_mod_cast hq.le)
  have hℓ : ∀ φ : W1p0 volume Omega 2, (ℓf + divergenceForcing (hF2.toLp F)) φ =
      ∫ x in Omega, f x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
        ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume := fun φ => by
    rw [add_apply, hℓf, divergenceForcing_toLp_apply, ← sub_eq_add_neg]
  obtain ⟨u, hug, hu⟩ := exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq hA hAm
    hAc hb g (ℓf + divergenceForcing (hF2.toLp F))
  have hu' : ∀ φ : W1p0 volume Omega 2,
      energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p volume Omega 2) =
        ∫ x in Omega, f x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
          ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume :=
    fun φ => (hu φ).trans (hℓ φ)
  exact ⟨u, hug, hu', hreg hA hratio hAm hAc hf hF hug hu' hgG hG hG0⟩

/-- *Existence of Hölder continuous weak solutions of quasilinear Dirichlet problems.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded Lipschitz domain. There is an exponent
$`\alpha_0 > 0`, depending only on $`\Omega`, $`\lambda` and $`\Lambda`, with the following
property. Let $`r > 1` with $`r > (n + 1)/2`, let $`q > 2` with $`q > n + 1`, and let $`\alpha` be
any exponent with $`0 < \alpha < \min \alpha_0 (2 - (n + 1)/r) (1 - (n + 1)/q)`. There is $`C > 0`,
depending only on these quantities, such that the following holds. Let $`A` be a Carathéodory
coefficient on $`\Omega` with every $`A(\cdot, s)` uniformly elliptic with constants
$`\lambda, \Lambda`, let $`f \in L^r(\Omega)` and $`F \in L^q(\Omega; \mathbb{R}^{n+1})`, and let
$`g \in H^1(\Omega)` have a value $`G` that is bounded by $`K_0` and $`K_1`-Lipschitz on $`\Omega`.
Then there is $`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and

$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} f \varphi - \int_{\Omega} F \cdot \nabla\varphi`
for every $`\varphi \in H^1_0(\Omega)`,

which agrees almost everywhere on $`\Omega` with a function that is $`\alpha`-Hölder on $`\Omega`
with constant $`C (\|f\|_{L^r(\Omega)} / \lambda + \|F\|_{L^q(\Omega)} / \lambda + K_0 + K_1)`. No
uniqueness is claimed. -/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (n + 1 : ℝ) < 2 * r → 2 < (q : ℝ) →
    (n + 1 : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (n + 1 : ℝ) / r → (α : ℝ) < 1 - (n + 1 : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {g : W1p volume Omega 2} {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (fun x => A x s) lam Lam) →
        (∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega)) →
        (∀ᵐ x ∂volume.restrict Omega, Continuous (A x)) →
        MemLp f r (volume.restrict Omega) →
        MemLp F q (volume.restrict Omega) →
        W1p.value g =ᵐ[volume.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G x| ≤ K₀) →
        ∃ u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
          (∀ φ : W1p0 volume Omega 2,
            energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p volume Omega 2) =
              ∫ x in Omega, f x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
                ∫ x in Omega, ⟪F x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume) ∧
          ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
            W1p.value u =ᵐ[volume.restrict Omega] v ∧
            HolderOnWith (C * ((eLpNorm f r (volume.restrict Omega)).toReal / lam +
                (eLpNorm F q (volume.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal
              α v Omega := by
  -- Uniform ellipticity forces `0 < λ`, so `Λ ≤ (Λ / λ) λ`.
  obtain ⟨α₀, hα₀, H⟩ :=
    hΩ.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith_of_le_mul
      hb (Lam / lam)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  exact ⟨C, hC, fun hA => H hA (div_mul_cancel₀ Lam (hA 0).pos.ne').ge⟩

end Set.IsLipschitzDomain

namespace TauCeti.PDE

/-- *Carathéodory coefficients.* A coefficient field $`A(x, s)` which is uniformly elliptic on
$`\operatorname{closure}(\Omega)` for every $`s` and, on each range $`s \in [-M, M]`,
{lean}`α`-Hölder in $`x \in \operatorname{closure}(\Omega)` and Lipschitz in $`s`, satisfies on
{lean}`Ω` the hypotheses of the existence and the global Hölder theorems for quasilinear equations:
ellipticity, measurability in $`x` for every $`s` and continuity in $`s` for almost every $`x`. -/
theorem caratheodory_of_holderOnWith {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) :
    (∀ s, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun x => A x s)
      lam Lam) ∧ (∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Ω)) ∧
      ∀ᵐ x ∂volume.restrict Ω, Continuous (A x) := by
  refine ⟨fun s => (hA s).mono_set subset_closure, fun s => ?_,
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => ?_⟩
  · obtain ⟨Kx, hKx⟩ := hAx |s|
    exact ((continuousOn_of_continuousOn_matrixBilinearForm
      ((hKx s (abs_le.1 le_rfl)).continuousOn hα)).mono subset_closure).aestronglyMeasurable
        Ω.isOpen.measurableSet
  -- Every `s` is interior to `[-(|s| + 1), |s| + 1]`, on which `A x` is Lipschitz.
  refine continuous_of_continuous_matrixBilinearForm (continuous_iff_continuousAt.2 fun s => ?_)
  obtain ⟨L, hL⟩ := hAs (|s| + 1)
  exact (hL x (subset_closure hx)).continuousOn.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le s]) (by linarith [le_abs_self s]))

/-- *The weak form against $`H^1_0(\Omega)`.* Let $`A(x, s)` be a Carathéodory coefficient on
{lean}`Ω` with every $`A(\cdot, s)` uniformly elliptic with constants $`\lambda, \Lambda`, let
$`f \in L^2(\Omega)`, and let {lean}`c` be a constant with $`G - c \in L^2(\Omega)`. If
$`u \in H^1(\Omega)` solves $`-\partial_i(A^{ij}(x, u) \partial_j u) = f - \operatorname{div}(G)`
against test functions, then it solves it against every $`\varphi \in H^1_0(\Omega)` with {lean}`G`
replaced by $`G - c`, in the form
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} f \varphi - \int_{\Omega} \langle-(G - c), \nabla\varphi\rangle`
of the global Hölder estimate
{name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`: constants have zero
divergence. This is
{name}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner` on
$`B = \Omega`, for the coefficient frozen at {lean}`u`. -/
theorem energyFormH1_quasilinear_eq_setIntegral_sub_setIntegral_neg_inner {ι : Type*}
    [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (mu.restrict Ω))
    (hAc : ∀ᵐ x ∂mu.restrict Ω, Continuous (A x)) {u : W1p mu Ω 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    {c : EuclideanSpace ℝ ι} (hGc : MemLp (fun x => G x - c) 2 (mu.restrict Ω))
    (hf : MemLp f 2 (mu.restrict Ω))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
        (W1p.ofTestFunctionₗ mu Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫ ∂mu + ∫ x in Ω, f x * φ x ∂mu)
    (φ : W1p0 mu Ω 2) :
    energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p mu Ω 2) =
      ∫ x in Ω, f x * W1p.value (φ : W1p mu Ω 2) x ∂mu -
        ∫ x in Ω, ⟪-(G x - c), W1p.gradient (φ : W1p mu Ω 2) x⟫ ∂mu := by
  -- The coefficient frozen at `u` is bounded and measurable.
  have hell := UniformlyEllipticOn.apply_of_forall hA (W1p.value u)
  have ha : MemLp (fun x => energyIntegrand (A x (W1p.value u x)) 0 0) ⊤ (mu.restrict Ω) :=
    memLp_energyIntegrand_of_bounds hell.upper_nonneg
      ((Lp.aestronglyMeasurable _).apply_of_forall_of_continuousAt hAm
        (hAc.mono fun _ hx => hx.continuousAt)) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ hx η ξ => hell.upper_bound hx η ξ) (beta := 0)
      (fun _ _ => by simp) (gamma := 0) (fun _ _ => by simp)
  simpa only [W1p.restrictL_self] using
    forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner le_rfl ha hu hGc hf φ

end TauCeti.PDE
