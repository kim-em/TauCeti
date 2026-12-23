/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Poincare
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet problem with boundary values as traces

On an arbitrary open set $`\Omega \subseteq \mathbb{R}^n` the weak Dirichlet problem
$`L u = \mathcal{l}` in $`\Omega`, $`u = g` on $`\partial\Omega`, for
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`, $`g \in H^1(\Omega)` and
$`\mathcal{l} \in H^{-1}(\Omega) = (H^1_0(\Omega))^*`, asks for $`u \in H^1(\Omega)` with

$`u - g \in H^1_0(\Omega)` and $`a(u, v) = \mathcal{l} v` for every $`v \in H^1_0(\Omega)`,

and it has exactly one solution when the energy form is coercive on $`H^1_0(\Omega)`
({name}`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`). The boundary
condition is membership of $`u - g` in the closure of the test functions, which needs no regularity
of $`\partial\Omega`.

On a bounded Lipschitz domain it is the boundary condition in its classical sense. The trace
$`W^{1,2}(\Omega) \to L^2(\partial\Omega)` for surface measure on the frontier has kernel exactly
$`H^1_0(\Omega)` ({name}`TauCeti.W1p.ker_frontierTraceOfIsLipschitzDomain`), so
$`u - g \in H^1_0(\Omega)` says that $`u` and $`g` have the same boundary trace. This file states
the Dirichlet problem with this trace condition in two forms. For a bounded open
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` satisfying the intrinsic
Lipschitz-domain condition {name}`Set.IsLipschitzDomain`, the boundary values of
$`u \in H^1(\Omega)` are its trace {name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain` on
$`\operatorname{frontier}(\Omega)`, for any additive Haar measure. Lipschitz domains of the model
space $`\mathbb{R} \times E` of boundary charts ({name}`Set.IsLipschitzDomainWith`) are matched with
$`\Omega` by an affine isometry $`e` carrying $`\Omega` onto the Lipschitz domain $`V`, and there
the boundary values of $`u` are the model-space trace of $`u \circ e^{-1}` on
$`\operatorname{frontier}(V)`.

## Main declarations

* {forward}`TauCeti.PDE.existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq`:
  for a coercive energy form on a bounded Lipschitz domain, there is exactly one
  $`u \in H^1(\Omega)` with the same trace as $`g` and $`a(u, v) = \mathcal{l} v` for every
  $`v \in H^1_0(\Omega)`.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq)}`UniformlyEllipticOn.existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq`:
  the same for $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` with uniformly elliptic
  measurable $`a`, a small bounded measurable drift $`b` and bounded measurable $`c \ge 0` on a
  ball-contained domain.
* {forward}`TauCeti.PDE.existsUnique_frontierTrace_eq_forall_energyFormH1_eq`: for a coercive energy
  form on a bounded Lipschitz domain, there is exactly one $`u \in H^1(\Omega)` with the same trace
  as $`g` and $`a(u, v) = \mathcal{l} v` for every $`v \in H^1_0(\Omega)`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_frontierTrace_eq_forall_energyFormH1_eq`:
  the same for $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` with uniformly elliptic
  measurable $`a`, a small bounded measurable drift $`b` and bounded measurable $`c \ge 0` on a
  ball-contained domain, where coercivity follows from the Poincaré inequality of the ball.

The last two are stated in the coordinates of a model-space Lipschitz domain $`V`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.5, Theorem 2 (the kernel of the
  trace) and §6.2.2, Theorem 3 with the lifting of §6.2.1 (the Dirichlet problem with boundary
  data).
* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

section Intrinsic

variable {ι : Type*} [Fintype ι] [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- *The Dirichlet problem with trace boundary values on a Lipschitz domain.* Let $`\Omega` be a
bounded Lipschitz domain of {lean}`EuclideanSpace ℝ ι` with {lean}`ι` nonempty, let $`\mu` be an
additive Haar measure, and let the energy form be bounded and coercive on $`H^1_0(\Omega)`. For
every $`g \in H^1(\Omega)` and every $`\mathcal{l} \in H^{-1}(\Omega)` there is exactly one
$`u \in H^1(\Omega)` with the same trace on $`\operatorname{frontier}(\Omega)` as {lean}`g` and

$`a(u, v) = \mathcal{l} v` for every $`v \in H^1_0(\Omega)`.

This is the weak form of $`L u = \mathcal{l}` in $`\Omega`, $`u = g` on $`\partial\Omega`, with the
boundary condition read through the trace operator
{name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`. -/
theorem existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! u : W1p mu Omega 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ hb u =
          W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ hb g ∧
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq (p := 2)
    ENNReal.ofNat_ne_top hΩ hb] using
    existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive g ℓ

end Intrinsic

section Domain

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- *The Dirichlet problem with trace boundary values.* Let an affine isometry {lean}`e` carry
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` onto a bounded Lipschitz domain
{lean}`V`, and let the energy form be bounded and coercive on $`H^1_0(\Omega)`. For every
$`g \in H^1(\Omega)` and every $`\mathcal{l} \in H^{-1}(\Omega)` there is exactly one
$`u \in H^1(\Omega)` such that $`u \circ e^{-1}` and $`g \circ e^{-1}` have the same trace on
$`\operatorname{frontier}(V)` and

$`a(u, v) = \mathcal{l} v` for every $`v \in H^1_0(\Omega)`.

This is the weak form of $`L u = \mathcal{l}` in $`\Omega`, $`u = g` on $`\partial\Omega`, with the
boundary condition read through the trace operator {name}`TauCeti.W1p.frontierTrace`. -/
theorem existsUnique_frontierTrace_eq_forall_energyFormH1_eq
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Omega)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (g : W1p volume Omega 2)
    (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃! u : W1p volume Omega 2,
      W1p.frontierTrace ENNReal.ofNat_ne_top hV hb (W1p.compAffineIsometryEquivL e.symm hVΩ u) =
          W1p.frontierTrace ENNReal.ofNat_ne_top hV hb
            (W1p.compAffineIsometryEquivL e.symm hVΩ g) ∧
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq (p := 2)
    ENNReal.ofNat_ne_top hV hb e hVΩ] using
    existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive g ℓ

end Domain

section Euclidean

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam beta gamma : ℝ}

namespace UniformlyEllipticOn

/-- *The Dirichlet problem on a bounded Lipschitz domain, with trace boundary values.* Let $`\Omega`
be a Lipschitz domain of $`\mathbb{R}^{n+1}` inside a ball $`B(z, R)`. Let {lean}`a` be measurable
and uniformly elliptic on $`\Omega`, let the drift {lean}`b` be measurable with $`\|b\| \le \beta`
on $`\Omega` and $`2\beta R < \lambda`, and let {lean}`c` be measurable with $`0 \le c \le \gamma`
on $`\Omega`. For every $`g \in H^1(\Omega)` and every $`\mathcal{l} \in H^{-1}(\Omega)` there is
exactly one $`u \in H^1(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = \mathcal{l}` weakly in $`\Omega` with
$`u = g` on $`\partial\Omega` in the sense of traces
({name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`). The principal coefficient need not be
symmetric. Coercivity of the energy form comes from the Poincaré inequality on the ball; with no
drift ($`b = 0`, $`\beta = 0`) the smallness condition holds for every ball containing the bounded
set $`\Omega`. -/
theorem existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E')
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃! u : W1p volume Omega 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hball) u =
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hball) g ∧
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq (p := 2)
    ENNReal.ofNat_ne_top hΩ (Metric.isBounded_ball.subset hball)] using
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball ha hb hc hb_bound
      hc_bound hc_nonneg hball hsmall ℓ g

/-- *The Dirichlet problem on a bounded Lipschitz domain.* Let an affine isometry {lean}`e` carry
$`\Omega \subseteq \mathbb{R}^{n+1}` onto a bounded Lipschitz domain {lean}`V`, and let
$`\Omega \subseteq B(z, R)`. Let {lean}`a` be measurable and uniformly elliptic on $`\Omega`, let
the drift {lean}`b` be measurable with $`\|b\| \le \beta` on $`\Omega` and $`2\beta R < \lambda`,
and let {lean}`c` be measurable with $`0 \le c \le \gamma` on $`\Omega`. For every
$`g \in H^1(\Omega)` and every $`\mathcal{l} \in H^{-1}(\Omega)` there is exactly one
$`u \in H^1(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = \mathcal{l}` weakly in $`\Omega` with
$`u = g` on $`\partial\Omega` in the sense of traces: $`u \circ e^{-1}` and $`g \circ e^{-1}` have
the same trace on $`\operatorname{frontier}(V)`. The principal coefficient need not be symmetric.
Coercivity of the energy form comes from the Poincaré inequality on the ball; with no drift
($`b = 0`, $`\beta = 0`) the smallness condition holds for every ball containing the bounded set
$`\Omega`. -/
theorem existsUnique_frontierTrace_eq_forall_energyFormH1_eq
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hVb : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Omega) (g : W1p volume Omega 2)
    (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃! u : W1p volume Omega 2,
      W1p.frontierTrace ENNReal.ofNat_ne_top hV hVb (W1p.compAffineIsometryEquivL e.symm hVΩ u) =
          W1p.frontierTrace ENNReal.ofNat_ne_top hV hVb
            (W1p.compAffineIsometryEquivL e.symm hVΩ g) ∧
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq (p := 2)
    ENNReal.ofNat_ne_top hV hVb e hVΩ] using
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball ha hb hc hb_bound
      hc_bound hc_nonneg hball hsmall ℓ g

end UniformlyEllipticOn

end Euclidean

end PDE

end TauCeti
