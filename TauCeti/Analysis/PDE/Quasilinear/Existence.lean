/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Topology.Algebra.Module.ClosedSubmodule
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence for quasilinear divergence-form equations

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set, contained in a ball $`B(z, R)`, and
let $`A : \Omega \times \mathbb{R} \to \operatorname{Mat}(n + 1, \mathbb{R})` be a Carathéodory
coefficient: $`x \mapsto A(x, s)` is measurable for every $`s`, and $`s \mapsto A(x, s)` is
continuous for almost every $`x`. Suppose that every $`A(\cdot, s)` is uniformly elliptic and
bounded with the same constants $`0 < \lambda \le \Lambda`
({name}`TauCeti.PDE.UniformlyEllipticOn`). For boundary values $`g \in H^1(\Omega)` and a forcing
$`\mathcal{l} \in H^{-1}(\Omega) = (H^1_0(\Omega))^*` consider the quasilinear Dirichlet problem

$`-\operatorname{div}(A(x, u) \nabla u) = \mathcal{l}` in $`\Omega`, $`u - g \in H^1_0(\Omega)`,

whose weak form is
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \mathcal{l} \varphi` for every
$`\varphi \in H^1_0(\Omega)`, that is
$`\operatorname{energyFormH1}(x \mapsto A(x, \operatorname{value}(u)(x)), 0, 0, u, \varphi) = \mathcal{l}(\varphi)`.
For $`\mathcal{l}(\varphi) = \int f \varphi - \int \langle F, \nabla\varphi\rangle` with
$`f \in L^2(\Omega)` and $`F \in L^2(\Omega; \mathbb{R}^{n+1})`
({name}`TauCeti.PDE.dirichletForcing`, {name}`TauCeti.PDE.divergenceForcing`) this is
$`-\operatorname{div}(A(x, u) \nabla u) = f + \operatorname{div}(F)`.

This file proves that the problem has a weak solution on every bounded open set
({forward}`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`), in every
dimension and with no regularity of $`\partial\Omega`, and that every weak solution satisfies the
energy bound $`\|u - g\|_{H^1} \le 2((2R)^2 + 1)(\|\mathcal{l}\| + \Lambda \|g\|) / \lambda`
({forward (full := TauCeti.PDE.norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_quasilinear_eq_of_subset_ball)}`PDE.norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_quasilinear_eq_of_subset_ball`),
which depends on $`A` only through $`\lambda` and $`\Lambda`. No uniqueness is claimed. Since a weak
solution $`u` solves the linear equation with the measurable coefficient $`a = A(\cdot, u)`,
$`\lambda \le a \le \Lambda`, every regularity theorem for linear equations with bounded measurable
coefficients applies to it.

## The argument

The proof is Schauder's compact-map argument, run in $`L^2(\Omega)`. For $`v \in L^2(\Omega)`,
freezing the coefficient at $`v` gives the linear problem
$`-\operatorname{div}(A(x, v) \nabla u) = \mathcal{l}`, $`u - g \in H^1_0(\Omega)`, whose
coefficient $`x \mapsto A(x, v(x))` is measurable
({name}`MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt`) and uniformly elliptic
with the constants $`\lambda, \Lambda`. By Lax–Milgram it has exactly one weak solution $`S v`, and
the energy estimate bounds $`\|S v - g\|` by a constant $`K` that does not depend on $`v`. Let
$`T v \in L^2(\Omega)` be the value of $`S v`. The map $`S` is
{forward}`TauCeti.PDE.frozenSolution`, and its bound, the continuity of $`T` and the compactness of
its range are public ({forward}`TauCeti.PDE.norm_frozenSolution_sub_le`,
{forward}`TauCeti.PDE.continuous_value_frozenSolution`,
{forward}`TauCeti.PDE.isCompact_closure_range_value_frozenSolution`).

* $`T` is continuous. If $`v_k \to v` in $`L^2(\Omega)`, every subsequence has a further subsequence
  along which $`v_k \to v` almost everywhere, so $`A(x, v_k(x)) \to A(x, v(x))` almost everywhere.
  The frozen coefficients are bounded by $`\Lambda` uniformly, so the solutions converge in
  $`H^1(\Omega)` by dominated convergence
  ({name}`TauCeti.PDE.tendsto_of_forall_energyFormH1_eq_of_tendsto_ae`). More generally, the frozen
  solution depends continuously on the coefficient, the boundary values and the forcing together
  ({forward}`TauCeti.PDE.tendsto_frozenSolution`).
* $`T` has relatively compact range. Its values lie in the translate by the value of $`g` of the
  image of the ball of radius $`K + 1` of $`H^1_0(\Omega)` under the value map, which is relatively
  compact by the Rellich–Kondrachov theorem ({name}`TauCeti.W1p0.isCompactOperator_valueL`); no
  boundary regularity is needed, because $`S v - g` lies in $`H^1_0(\Omega)`.

Schauder's theorem ({name}`TauCeti.schauderFixedPoint_closedConvex_continuousOn`), applied to $`T`
on all of $`L^2(\Omega)`, gives a fixed point $`v = T v`, and $`u = S v` is a weak solution, since
the value of $`u` is $`v`.

## References

* M. Chipot, _Elliptic Equations: An Introductory Course_, Birkhäuser, 2009, Section 11.2
  (quasilinear equations). This is the $`L^2` argument followed here: freeze the coefficient,
  solve the linear problem, prove continuity of $`T` through almost everywhere convergent
  subsequences and dominated convergence, compactness by Rellich, and conclude by Schauder.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 11.1 (Schauder's fixed-point theorem), Theorem 8.3 (the linear Dirichlet problem) and
  Theorem 7.22 (the Rellich–Kondrachov theorem). Their quasilinear application, Section 11.3,
  takes a different route, through Hölder spaces.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix Topology

namespace TauCeti

namespace PDE

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {lam Lam : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}

/-- The coefficient frozen at a measurable function is measurable. -/
private theorem aestronglyMeasurable_comp
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    AEStronglyMeasurable (fun x => A x (v x)) (volume.restrict Omega) :=
  hv.apply_of_forall_of_continuousAt hAm (hAc.mono fun _ hx => hx.continuousAt)

/-- The energy integrand of a frozen coefficient is essentially bounded. -/
private theorem memLp_energyIntegrand_comp
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    MemLp (fun x => energyIntegrand (A x (v x)) 0 0) ⊤ (volume.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (UniformlyEllipticOn.apply_of_forall hA v).upper_nonneg
    (aestronglyMeasurable_comp hAm hAc hv) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ => (UniformlyEllipticOn.apply_of_forall hA v).upper_bound hx η ξ) (beta := 0)
    (fun _ _ => by simp) (gamma := 0) (fun _ _ => by simp)

/-- The energy form of a frozen coefficient is coercive on $`H^1_0(\Omega)` with the constant
$`\lambda / (2((2R)^2 + 1))`, which does not depend on the function the coefficient is frozen at. -/
private theorem mul_norm_sq_le_energyFormH1_comp
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega))
    (w : W1p0 volume Omega 2) :
    lam / (2 * ((2 * R) ^ 2 + 1)) * ‖w‖ ^ 2 ≤
      energyFormH1 (fun x => A x (v x)) 0 0 (w : W1p volume Omega 2) w := by
  have h := UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
    (UniformlyEllipticOn.apply_of_forall hA v)
    (aestronglyMeasurable_comp hAm hAc hv) (b := 0) (c := 0) aestronglyMeasurable_const
    aestronglyMeasurable_const (beta := 0) (gamma := 0) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => by simp) hball w.property
  have hlam := (hA 0).pos.ne'
  rwa [show (lam ^ 2 - 0 ^ 2 * (2 * R) ^ 2) / (2 * lam * ((2 * R) ^ 2 + 1)) =
    lam / (2 * ((2 * R) ^ 2 + 1)) by field_simp; ring] at h

/-- The frozen-coefficient solution map $`S` of the quasilinear Dirichlet problem: for
$`v : \mathbb{R}^{n+1} \to \mathbb{R}`, the weak solution $`u = S v` of the linear Dirichlet problem
$`-\operatorname{div}(A(x, v) \nabla u) = \mathcal{l}`, $`u - g \in H^1_0(\Omega)`, whose
coefficient is {lean}`A` frozen at {lean}`v`.

Under the hypotheses of
{forward}`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq` and for
measurable {lean}`v`, this problem has exactly one solution, and {lean}`frozenSolution A g ℓ v` is
it ({forward}`TauCeti.PDE.frozenSolution_sub_mem_w1p0Submodule`,
{forward}`TauCeti.PDE.forall_energyFormH1_frozenSolution_eq`,
{forward}`TauCeti.PDE.eq_frozenSolution_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`). -/
noncomputable def frozenSolution
    (A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : W1p volume Omega 2 :=
  Classical.epsilon fun u => u - g ∈ w1p0Submodule volume Omega 2 ∧
    ∀ φ : W1p0 volume Omega 2, energyFormH1 (fun x => A x (v x)) 0 0 u φ = ℓ φ

/-- Lax–Milgram for the frozen problem: it has exactly one weak solution. -/
private theorem existsUnique_frozen
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ φ : W1p0 volume Omega 2, energyFormH1 (fun x => A x (v x)) 0 0 u φ = ℓ φ := by
  have hR := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨R, hball⟩ := hR
  exact UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
    (UniformlyEllipticOn.apply_of_forall hA v) (aestronglyMeasurable_comp hAm hAc hv)
    (b := 0) (c := 0) aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0)
    (gamma := 0) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) hball
    (by rw [zero_mul]; exact (hA 0).pos) ℓ g

private theorem frozenSolution_spec
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    frozenSolution A g ℓ v - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ φ : W1p0 volume Omega 2,
        energyFormH1 (fun x => A x (v x)) 0 0 (frozenSolution A g ℓ v) φ = ℓ φ :=
  Classical.epsilon_spec (existsUnique_frozen hA hAm hAc hΩ g ℓ hv).exists

/-- The frozen solution has the boundary values {lean}`g`: $`S v - g \in H^1_0(\Omega)`. -/
theorem frozenSolution_sub_mem_w1p0Submodule
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    frozenSolution A g ℓ v - g ∈ w1p0Submodule volume Omega 2 :=
  (frozenSolution_spec hA hAm hAc hΩ g ℓ hv).1

/-- The frozen solution solves $`-\operatorname{div}(A(x, v) \nabla u) = \mathcal{l}` weakly. -/
theorem forall_energyFormH1_frozenSolution_eq
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega))
    (φ : W1p0 volume Omega 2) :
    energyFormH1 (fun x => A x (v x)) 0 0 (frozenSolution A g ℓ v) φ = ℓ φ :=
  (frozenSolution_spec hA hAm hAc hΩ g ℓ hv).2 φ

/-- Uniqueness for the frozen problem: every {lean}`u` with $`u - g \in H^1_0(\Omega)` solving
$`-\operatorname{div}(A(x, v) \nabla u) = \mathcal{l}` weakly is the frozen solution $`S v`. -/
theorem eq_frozenSolution_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {g u : W1p volume Omega 2} {ℓ : StrongDual ℝ (W1p0 volume Omega 2)}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega))
    (hug : u - g ∈ w1p0Submodule volume Omega 2)
    (hu : ∀ φ : W1p0 volume Omega 2, energyFormH1 (fun x => A x (v x)) 0 0 u φ = ℓ φ) :
    u = frozenSolution A g ℓ v :=
  (existsUnique_frozen hA hAm hAc hΩ g ℓ hv).unique ⟨hug, hu⟩
    (frozenSolution_spec hA hAm hAc hΩ g ℓ hv)

/-- The frozen solution $`S v` depends on {lean}`v` only through its values almost everywhere on
$`\Omega`. -/
theorem frozenSolution_congr_ae
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    {v v' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict Omega)) (hvv' : v =ᵐ[volume.restrict Omega] v') :
    frozenSolution A g ℓ v = frozenSolution A g ℓ v' :=
  eq_frozenSolution_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq hA hAm hAc hΩ (hv.congr hvv')
    (frozenSolution_sub_mem_w1p0Submodule hA hAm hAc hΩ g ℓ hv) fun φ => by
      rw [← forall_energyFormH1_frozenSolution_eq hA hAm hAc hΩ g ℓ hv φ]
      exact energyFormH1_congr_ae (hvv'.mono fun x hx => by simp only [hx]) .rfl .rfl _ _

/-- The frozen solution is homogeneous in the data: scaling the boundary values {lean}`g` and the
forcing {lean}`ℓ` by {lean}`θ` scales the solution of
$`-\operatorname{div}(A(x, v) \nabla u) = \mathcal{l}`, $`u - g \in H^1_0(\Omega)`, by {lean}`θ`. -/
theorem smul_frozenSolution
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) (θ : ℝ)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    θ • frozenSolution A g ℓ v = frozenSolution A (θ • g) (θ • ℓ) v := by
  have hspec := frozenSolution_spec hA hAm hAc hΩ g ℓ hv
  refine eq_frozenSolution_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq hA hAm hAc hΩ hv
    ?_ fun φ => ?_
  · have h := Submodule.smul_mem _ θ ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hspec.1)
    rwa [smul_sub, ClosedSubmodule.mem_toSubmodule_iff] at h
  · rw [smul_apply, smul_eq_mul, ← hspec.2 φ]
    exact energyFormH1_smul_left _ 0 0 θ _ _

/-- The energy form of a frozen coefficient has norm at most $`\Lambda` as a bilinear form on
$`H^1(\Omega)`. -/
private theorem norm_energyFormH1L_comp_le
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    ‖energyFormH1L (memLp_energyIntegrand_comp hA hAm hAc hv)‖ ≤ Lam := by
  simpa using norm_energyFormH1L_le_of_bounds (memLp_energyIntegrand_comp hA hAm hAc hv)
    (hA 0).upper_nonneg ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx η ξ =>
      (UniformlyEllipticOn.apply_of_forall hA v).upper_bound hx η ξ)
    le_rfl le_rfl (beta := 0) (gamma := 0) (by simp) (by simp)

/-- The energy bound for the linear problem with a frozen coefficient: if $`u - g \in H^1_0(\Omega)`
and $`-\operatorname{div}(A(x, v) \nabla u) = \mathcal{l}` weakly, then
$`\|u - g\| \le 2((2R)^2 + 1)(\|\mathcal{l}\| + \Lambda \|g\|) / \lambda`, whatever {lean}`v`. -/
private theorem norm_sub_le_of_forall_energyFormH1_comp_eq
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    {g u : W1p volume Omega 2} {ℓ : StrongDual ℝ (W1p0 volume Omega 2)}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega))
    (hug : u - g ∈ w1p0Submodule volume Omega 2)
    (hu : ∀ φ : W1p0 volume Omega 2, energyFormH1 (fun x => A x (v x)) 0 0 u φ = ℓ φ) :
    ‖u - g‖ ≤ 2 * ((2 * R) ^ 2 + 1) * (‖ℓ‖ + Lam * ‖g‖) / lam := by
  have hlam := (hA 0).pos
  have hcoeff := memLp_energyIntegrand_comp hA hAm hAc hv
  have h := norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq hcoeff
    (by positivity) (mul_norm_sq_le_energyFormH1_comp hA hAm hAc hball hv) hug hu
  calc ‖u - g‖ ≤ (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / (lam / (2 * ((2 * R) ^ 2 + 1))) := h
    _ ≤ (‖ℓ‖ + Lam * ‖g‖) / (lam / (2 * ((2 * R) ^ 2 + 1))) := by
      gcongr
      exact norm_energyFormH1L_comp_le hA hAm hAc hv
    _ = 2 * ((2 * R) ^ 2 + 1) * (‖ℓ‖ + Lam * ‖g‖) / lam := by field_simp

/-- The bound $`\|S v - g\| \le 2((2R)^2 + 1)(\|\mathcal{l}\| + \Lambda \|g\|) / \lambda` on the
frozen solutions, uniform in the function {lean}`v` the coefficient is frozen at. -/
theorem norm_frozenSolution_sub_le
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    ‖frozenSolution A g ℓ v - g‖ ≤ 2 * ((2 * R) ^ 2 + 1) * (‖ℓ‖ + Lam * ‖g‖) / lam :=
  have hspec := frozenSolution_spec hA hAm hAc (isBounded_ball.subset hball) g ℓ hv
  norm_sub_le_of_forall_energyFormH1_comp_eq hA hAm hAc hball hv hspec.1 hspec.2

/-- For one frozen coefficient the solution depends Lipschitz continuously on the data: with
$`C = \lambda / (2((2R)^2 + 1))`,
$`\|S' - S\| \le \|g' - g\| + (\|\mathcal{l}' - \mathcal{l}\| + \Lambda \|g' - g\|) / C` for the
frozen solutions $`S'` and $`S` with data $`(g', \mathcal{l}')` and $`(g, \mathcal{l})`. -/
private theorem norm_frozenSolution_sub_frozenSolution_le
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    (g g' : W1p volume Omega 2) (ℓ ℓ' : StrongDual ℝ (W1p0 volume Omega 2))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Omega)) :
    ‖frozenSolution A g' ℓ' v - frozenSolution A g ℓ v‖ ≤
      ‖g' - g‖ + (‖ℓ' - ℓ‖ + Lam * ‖g' - g‖) / (lam / (2 * ((2 * R) ^ 2 + 1))) := by
  have hΩ := isBounded_ball.subset hball
  have hspec := frozenSolution_spec hA hAm hAc hΩ g ℓ hv
  have hspec' := frozenSolution_spec hA hAm hAc hΩ g' ℓ' hv
  have hcoeff := memLp_energyIntegrand_comp hA hAm hAc hv
  -- The functional `B(g' - g, ·)` has norm at most `Λ ‖g' - g‖`.
  have hN (w : W1p0 volume Omega 2) :
      |energyFormH1 (fun x => A x (v x)) 0 0 (g' - g) (w : W1p volume Omega 2)| ≤
        Lam * ‖g' - g‖ * ‖w‖ := by
    rw [← Submodule.norm_coe w]
    refine (abs_energyFormH1_le_norm_energyFormH1L_mul hcoeff _ _).trans ?_
    gcongr
    exact norm_energyFormH1L_comp_le hA hAm hAc hv
  have hmem : frozenSolution A g' ℓ' v - frozenSolution A g ℓ v - (g' - g) ∈
      w1p0Submodule volume Omega 2 :=
    sub_sub_sub_comm (frozenSolution A g' ℓ' v) g' _ _ ▸ sub_mem hspec'.1 hspec.1
  simpa only [add_zero] using norm_sub_le_of_sub_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (b := 0) (c := 0) (a' := fun x => A x (v x)) (b' := 0) (c' := 0) (ℓ := ℓ') (ℓ' := ℓ)
    (u := frozenSolution A g' ℓ' v) (u' := frozenSolution A g ℓ v) (h := g' - g)
    (N := Lam * ‖g' - g‖) (D := 0) hcoeff (by have := (hA 0).pos; positivity)
    (mul_norm_sq_le_energyFormH1_comp hA hAm hAc hball hv)
    (mul_nonneg (hA 0).upper_nonneg (norm_nonneg _)) hN le_rfl
    (fun w => by rw [sub_self, abs_zero, zero_mul]) hmem hspec'.2 hspec.2

/-- *Continuity of the frozen solution in the coefficient, the data and the frozen function.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be bounded and let $`A_i` and {lean}`A` be Carathéodory
coefficients satisfying the hypotheses of
{forward}`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq` with common
constants $`\lambda, \Lambda`. Let $`v_i` and {lean}`v` be measurable on $`\Omega`, and suppose that
the frozen coefficients converge almost everywhere on $`\Omega`, $`A_i(x, v_i(x)) \to A(x, v(x))`,
along a countably generated filter. If the boundary values $`g_i \to g` in $`H^1(\Omega)` and the
forcings $`\mathcal{l}_i \to \mathcal{l}` in $`H^{-1}(\Omega)`, then the frozen solutions converge
in $`H^1(\Omega)`:
$`\operatorname{frozenSolution}(A_i, g_i, \mathcal{l}_i, v_i) \to \operatorname{frozenSolution}(A, g, \mathcal{l}, v)`.

For instance, the almost everywhere convergence holds when $`v_i \to v` almost everywhere and, for
almost every $`x`, $`A_i(x, \cdot) \to A(x, \cdot)` locally uniformly. -/
theorem tendsto_frozenSolution {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A' : α → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hA' : ∀ i s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A' i x s) lam Lam)
    (hAm' : ∀ i s, AEStronglyMeasurable (fun x => A' i x s) (volume.restrict Omega))
    (hAc' : ∀ i, ∀ᵐ x ∂volume.restrict Omega, Continuous (A' i x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {v' : α → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict Omega))
    (hv' : ∀ i, AEStronglyMeasurable (v' i) (volume.restrict Omega))
    (hlim : ∀ᵐ x ∂volume.restrict Omega, Tendsto (fun i => A' i x (v' i x)) l (𝓝 (A x (v x))))
    {g : W1p volume Omega 2} {g' : α → W1p volume Omega 2} (hg : Tendsto g' l (𝓝 g))
    {ℓ : StrongDual ℝ (W1p0 volume Omega 2)} {ℓ' : α → StrongDual ℝ (W1p0 volume Omega 2)}
    (hℓ : Tendsto ℓ' l (𝓝 ℓ)) :
    Tendsto (fun i => frozenSolution (A' i) (g' i) (ℓ' i) (v' i)) l
      (𝓝 (frozenSolution A g ℓ v)) := by
  obtain ⟨R, hball⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hspec := frozenSolution_spec hA hAm hAc hΩ g ℓ hv
  have hspec' (i : α) := frozenSolution_spec (hA' i) (hAm' i) (hAc' i) hΩ g ℓ (hv' i)
  -- With the limit data `(g, ℓ)`, the frozen solutions converge by dominated convergence, since
  -- the frozen coefficients converge almost everywhere and differ by at most `2Λ`.
  have h₁ : Tendsto (fun i => frozenSolution (A' i) g ℓ (v' i)) l
      (𝓝 (frozenSolution A g ℓ v)) := by
    refine tendsto_of_forall_energyFormH1_eq_of_tendsto_ae (Lam := Lam + Lam)
      (a' := fun i x => A' i x (v' i x)) (memLp_energyIntegrand_comp hA hAm hAc hv)
      (fun i => memLp_energyIntegrand_comp (hA' i) (hAm' i) (hAc' i) (hv' i))
      (by have := (hA 0).pos; positivity)
      (fun i => mul_norm_sq_le_energyFormH1_comp (hA' i) (hAm' i) (hAc' i) hball (hv' i))
      (fun i => aestronglyMeasurable_comp (hAm' i) (hAc' i) (hv' i))
      (fun i => (ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx =>
        abs_dotProduct_sub_mulVec_le ((hA (v x)).upper_bound hx) ((hA' i (v' i x)).upper_bound hx))
      hlim hspec.2 (fun i => (hspec' i).2) fun i => by
        simpa using sub_mem (hspec' i).1 hspec.1
  -- For each coefficient, changing the data from `(g, ℓ)` to `(gᵢ, ℓᵢ)` moves the frozen solution
  -- by `O(‖gᵢ - g‖ + ‖ℓᵢ - ℓ‖)`, uniformly in `i`.
  have h₂ : Tendsto (fun i => frozenSolution (A' i) (g' i) (ℓ' i) (v' i) -
      frozenSolution (A' i) g ℓ (v' i)) l (𝓝 0) := by
    have hg0 := tendsto_iff_norm_sub_tendsto_zero.1 hg
    -- The type is given explicitly so that the dual's norm topology is found.
    have hℓ0 := (tendsto_iff_norm_sub_tendsto_zero
      (E := StrongDual ℝ (W1p0 volume Omega 2))).1 hℓ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i =>
      norm_frozenSolution_sub_frozenSolution_le (hA' i) (hAm' i) (hAc' i) hball g (g' i) ℓ (ℓ' i)
        (hv' i)) ?_
    simpa using hg0.add ((hℓ0.add (hg0.const_mul Lam)).div_const _)
  simpa using h₂.add h₁

/-- The map $`T : v \mapsto S v`, the value of the frozen solution, is continuous on $`L^2(\Omega)`.
-/
theorem continuous_value_frozenSolution
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    Continuous fun v : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) =>
      W1p.value (frozenSolution A g ℓ v) := by
  rw [continuous_iff_seqContinuous]
  intro vs v hv
  -- Along a further subsequence of any subsequence, `vₖ → v` almost everywhere.
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, hms⟩ := (tendstoInMeasure_of_tendsto_Lp (hv.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  simp only [Function.comp_def]
  refine (W1p.value.continuous.tendsto _).comp (tendsto_frozenSolution (A' := fun _ => A)
    (g' := fun _ => g) (ℓ' := fun _ => ℓ) hA hAm hAc (fun _ => hA) (fun _ => hAm) (fun _ => hAc)
    hΩ (Lp.aestronglyMeasurable v) (fun _ => Lp.aestronglyMeasurable _) ?_ tendsto_const_nhds
    tendsto_const_nhds)
  filter_upwards [hms, hAc] with x hx hcx
  exact (hcx.tendsto _).comp hx

/-- The map $`T : v \mapsto S v`, the value of the frozen solution, has relatively compact range in
$`L^2(\Omega)`. -/
theorem isCompact_closure_range_value_frozenSolution
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    IsCompact (closure (range fun v : Lp ℝ 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) =>
        W1p.value (frozenSolution A g ℓ v))) := by
  have hR := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨R, hball⟩ := hR
  have hK : 0 ≤ 2 * ((2 * R) ^ 2 + 1) * (‖ℓ‖ + Lam * ‖g‖) / lam := by
    have := (hA 0).pos
    have := (hA 0).upper_nonneg
    positivity
  -- Rellich: the value map sends the ball of radius `K + 1` of `H¹₀(Ω)`, where `K` is the bound
  -- on the frozen solutions, to a relatively compact set.
  have hcpt := (isCompactOperator_iff_isCompact_closure_image_ball
    (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap
      (r := 2 * ((2 * R) ^ 2 + 1) * (‖ℓ‖ + Lam * ‖g‖) / lam + 1) (by linarith)).1
    (W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hΩ)
  have hS := hcpt.image (continuous_const_add (W1p.value g))
  refine hS.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS.isClosed)
  rintro _ ⟨v, rfl⟩
  have hspec := frozenSolution_spec hA hAm hAc hΩ g ℓ (Lp.aestronglyMeasurable v)
  let w : W1p0 volume Omega 2 :=
    ⟨frozenSolution A g ℓ v - g, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hspec.1⟩
  have hw : ‖w‖ < 2 * ((2 * R) ^ 2 + 1) * (‖ℓ‖ + Lam * ‖g‖) / lam + 1 := by
    rw [← Submodule.norm_coe w]
    exact (norm_frozenSolution_sub_le hA hAm hAc hball g ℓ (Lp.aestronglyMeasurable v)).trans_lt
      (lt_add_one _)
  refine ⟨W1p0.valueL w, subset_closure ⟨w, mem_ball_zero_iff.2 hw, rfl⟩, ?_⟩
  rw [W1p0.valueL_apply, Submodule.coe_mk, map_sub]
  exact add_sub_cancel _ _

/-- *Existence for the quasilinear Dirichlet problem.* Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a
bounded open set and let
$`A : \mathbb{R}^{n+1} \times \mathbb{R} \to \operatorname{Mat}(n + 1, \mathbb{R})` be a
Carathéodory coefficient on $`\Omega`: $`x \mapsto A x s` is almost everywhere strongly measurable
on $`\Omega` for every $`s`, and $`A(x)` is continuous for almost every $`x \in \Omega`. Suppose
every $`A(\cdot, s)` is uniformly elliptic and bounded on $`\Omega` with the constants
$`\lambda, \Lambda`. Then for every $`g \in H^1(\Omega)` and every $`\mathcal{l} \in H^{-1}(\Omega)`
there is $`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` solving
$`-\operatorname{div}(A(x, u) \nabla u) = \mathcal{l}` weakly:

$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \mathcal{l} \varphi` for every
$`\varphi \in H^1_0(\Omega)`.

No regularity of $`\partial\Omega` is assumed, and no uniqueness is claimed. Every solution obeys
the bound of
{forward}`PDE.norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_quasilinear_eq_of_subset_ball`.
-/
theorem exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃ u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ φ : W1p0 volume Omega 2,
        energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u φ = ℓ φ := by
  have hK := isCompact_closure_range_value_frozenSolution hA hAm hAc hΩ g ℓ
  rw [← image_univ] at hK
  have hfix := schauderFixedPoint_closedConvex_continuousOn
    (E := Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (f := fun v => W1p.value (frozenSolution A g ℓ v)) isClosed_univ convex_univ univ_nonempty
    (continuous_value_frozenSolution hA hAm hAc hΩ g ℓ).continuousOn (mapsTo_univ _ _) hK
  obtain ⟨v, -, hv⟩ := hfix
  -- At the fixed point `v`, the value of `u = S v` is `v` itself.
  have hv' : W1p.value (frozenSolution A g ℓ v) = v := hv.eq
  have hspec := frozenSolution_spec hA hAm hAc hΩ g ℓ (Lp.aestronglyMeasurable v)
  refine ⟨frozenSolution A g ℓ v, hspec.1, fun φ => ?_⟩
  rw [hv']
  exact hspec.2 φ

/-- *The energy bound for the quasilinear Dirichlet problem.* Under the hypotheses of
{name}`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`, with
$`\Omega \subseteq B(z, R)`, every $`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` solving
$`-\operatorname{div}(A(x, u) \nabla u) = \mathcal{l}` weakly satisfies

$`\|u - g\|_{H^1} \le 2((2R)^2 + 1)(\|\mathcal{l}\| + \Lambda \|g\|) / \lambda`.

The bound depends on {lean}`A` only through $`\lambda` and $`\Lambda`, and on $`\Omega` only through
the radius {lean}`R` of a ball containing it. -/
theorem norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_quasilinear_eq_of_subset_ball
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A x s) lam Lam)
    (hAm : ∀ s, AEStronglyMeasurable (fun x => A x s) (volume.restrict Omega))
    (hAc : ∀ᵐ x ∂volume.restrict Omega, Continuous (A x))
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    {g u : W1p volume Omega 2} {ℓ : StrongDual ℝ (W1p0 volume Omega 2)}
    (hug : u - g ∈ w1p0Submodule volume Omega 2)
    (hu : ∀ φ : W1p0 volume Omega 2,
      energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u φ = ℓ φ) :
    ‖u - g‖ ≤ 2 * ((2 * R) ^ 2 + 1) * (‖ℓ‖ + Lam * ‖g‖) / lam :=
  norm_sub_le_of_forall_energyFormH1_comp_eq hA hAm hAc hball (Lp.aestronglyMeasurable _) hug hu

end PDE

end TauCeti
