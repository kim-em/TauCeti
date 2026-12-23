/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet problem on domains contained in a slab or a ball

Consider a uniformly elliptic operator with bounded coefficients, nonnegative potential and drift
bounded by $`\beta`. If the domain lies in a slab of width $`P` or a ball of diameter $`P`, the
Poincaré inequality gives coercivity when $`\beta P < \lambda`, where $`\lambda` is the lower
ellipticity constant. Lax–Milgram then gives the unique zero-boundary solution, and on a
ball-contained domain it also gives the solution with prescribed Sobolev boundary values.

## The Poisson problem

Specialising to $`a = 1`, $`b = 0`, $`c = 0` on a domain contained in a ball gives
{forward}`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`: the Poisson
problem $`-\Delta u = f` in $`\Omega`, $`u = 0` on $`\partial\Omega`, has a unique weak solution
whenever $`\Omega` is contained in a ball. Unfolded through
{name}`TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff` the variational equation reads
$`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v`, the classical weak form of Poisson's
equation.

## Main results

All names below are relative to the namespace TauCeti.PDE.

* {forward (full := TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball)}`UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball`
  gives coercivity on $`H^1_0(\Omega)` when $`\Omega \subseteq B(z, R)` and $`2\beta R < \lambda`.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_slab)}`UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_slab`
  and
  {forward (full := TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball)}`UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`
  give the unique zero-boundary weak solution for square-integrable forcing on the respective
  domains.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball)}`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`
  gives the unique solution with prescribed Sobolev boundary values and $`H^{-1}` forcing on a
  domain contained in a ball.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded)}`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded`
  solves $`-\operatorname{div}(a \nabla u) + c(u) = f - \operatorname{div}(G)` on a bounded domain
  with $`c \ge 0`, square-integrable $`f` and $`G`, and prescribed boundary values
  $`u - g \in H^1_0(\Omega)`.
* {forward (full := TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball)}`existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`
  gives the unique weak solution to the zero-boundary Poisson problem on a domain contained in a
  ball.
* {forward (full := TauCeti.PDE.exists_energyFormH1_eq_integral_of_subset_ball)}`exists_energyFormH1_eq_integral_of_subset_ball`
  gives the Poisson solution in integral form, tested against every $`v \in H^1_0(\Omega)`.
* {forward (full := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded)}`exists_isCoercive_laplacian_of_isBounded`
  gives coercivity of the Laplacian energy form on $`H^1_0(\Omega)` for every bounded $`\Omega`.

## References

L. C. Evans, _Partial Differential Equations_, Section 6.2.2 (existence of weak solutions);
D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
Chapter 8, Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

/-! ### Existence on a slab- or ball-contained domain -/

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam beta gamma : ℝ}

namespace UniformlyEllipticOn

/-- *Existence and uniqueness for a domain trapped in a slab.* If
$`\Omega \subseteq \mathbb{R}^{n+1}` lies between the hyperplanes $`x_i = s` and $`x_i = t`, the
principal part is uniformly elliptic with constants $`\lambda \le \Lambda`, the drift is bounded by
$`\beta`, the mass coefficient is bounded by $`\gamma` and nonnegative, and the drift is small in
the sense $`\beta(t - s) < \lambda`, then the Dirichlet problem has exactly one weak solution for
every $`f \in L^2(\Omega)`. The Poincaré constant of the slab is its width, and the domain need not
be bounded: boundedness in one direction is enough. Neither $`0 \le \beta` nor $`s \le t` is
assumed, since either failing forces $`\Omega` to be empty. -/
theorem existsUnique_isWeakSolutionDirichlet_of_subset_slab
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {i : Fin (n + 1)} {s t : ℝ}
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc s t)
    (hsmall : beta * (t - s) < lam)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a b c f u := by
  -- Run the argument with the drift bound `max β 0` and the slab `Icc s (max s t)`.
  have hsmall' : max beta 0 * (max s t - s) < lam := by
    have := max_mul_max_lt_of_mul_lt h.pos hsmall
    have e : max (t - s) 0 = max s t - s := by
      rcases le_total s t with hst | hst <;> simp [hst]
    rwa [e] at this
  exact existsUnique_isWeakSolutionDirichlet_of_mul_norm_sq_le
    (memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
      (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound)
    (energyFormH1_poincare_constant_pos (le_max_right beta 0)
      (sub_nonneg.2 (le_max_left s t)) hsmall')
    (fun w => mul_norm_sq_le_energyFormH1_self_of_subset_slab h ha hb hc
      (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg
      (fun x hx => Icc_subset_Icc_right (le_max_right s t) (hslab x hx)) w.property) f

/-- *Coercivity on a domain inside a ball.* For
$`\Omega \subseteq B(z, R) \subseteq \mathbb{R}^{n+1}` with a uniformly elliptic principal part, a
drift bounded by $`\beta`, a bounded nonnegative mass coefficient and the smallness condition
$`2\beta R < \lambda`, the energy form is coercive on $`H^1_0(\Omega)`. The Poincaré constant used
is the diameter bound $`2R`, not the sharp one, so the smallness condition is not sharp either.
Neither $`0 \le \beta` nor $`0 \le R` is assumed, since either failing forces $`\Omega` to be empty.
-/
theorem isCoercive_energyFormH1L0_of_subset_ball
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
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega)) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  -- Run the argument with the drift bound `max β 0` and the radius `max R 0`.
  have hsmall' : max beta 0 * (2 * max R 0) < lam := by
    exact max_mul_two_mul_max_lt_of_mul_two_mul_lt h.pos hsmall
  exact isCoercive_energyFormH1L0 hcoeff
    (energyFormH1_poincare_constant_pos (le_max_right beta 0) (by positivity) hsmall')
    fun w => mul_norm_sq_le_energyFormH1_self_of_subset_ball h ha hb hc
      (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg
      (hball.trans (Metric.ball_subset_ball (le_max_left R 0))) w.property

/-- *Existence and uniqueness for a domain inside a ball.* For
$`\Omega \subseteq B(z, R) \subseteq \mathbb{R}^{n+1}` with a uniformly elliptic principal part, a
drift bounded by $`\beta`, a bounded nonnegative mass coefficient and the smallness condition
$`2\beta R < \lambda`, the Dirichlet problem has exactly one weak solution for every
$`f \in L^2(\Omega)`. The energy form is coercive by
{name}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball`. -/
theorem existsUnique_isWeakSolutionDirichlet_of_subset_ball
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
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet a b c f u := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_isWeakSolutionDirichlet hcoeff
    (h.isCoercive_energyFormH1L0_of_subset_ball ha hb hc hb_bound hc_bound hc_nonneg hball hsmall
      hcoeff) f

/-- *The Dirichlet problem with boundary values in $`H^1(\Omega)`, for a domain inside a ball.*
Under the hypotheses of
{name}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`, for
every $`\mathcal{l} \in H^{-1}(\Omega)` and every $`g \in H^1(\Omega)` there is exactly one
$`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and $`a(u, v) = \mathcal{l} v` for every
$`v \in H^1_0(\Omega)`: the weak solution of $`L u = \mathcal{l}` in $`\Omega`, $`u = g` on
$`\partial\Omega`. For $`f \in L^2(\Omega)` the forcing $`v \mapsto \int_{\Omega} f v` is
{name}`TauCeti.PDE.dirichletForcing` applied to $`f`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam) (ℓ : StrongDual ℝ (W1p0 volume Omega 2))
    (g : W1p volume Omega 2) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi => h.upper_bound hx eta xi) hb_bound hc_bound
  exact existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff
    (h.isCoercive_energyFormH1L0_of_subset_ball ha hb hc hb_bound hc_bound hc_nonneg hball hsmall
      hcoeff) g ℓ

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- *Weak solvability of the Dirichlet problem with a nonnegative zero-order term on a bounded
domain.* The Dirichlet problem $`-\partial_i(a^{ij} \partial_j u) + c u = f - \operatorname{div} G`
in $`\Omega`, $`u = g` on $`\partial\Omega`, with {lean}`a` uniformly elliptic and measurable on
$`\Omega`, {lean}`c` measurable with $`0 \le c \le \gamma`, $`f \in L^2(\Omega)` and
$`G \in L^2(\Omega; \mathbb{R}^{n+1})`, has exactly one weak solution on a bounded $`\Omega`:
exactly one $`u \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle + \int_{\Omega} c u v = \int_{\Omega} \langle G, \nabla v\rangle + \int_{\Omega} f v`
for every $`v \in H^1_0(\Omega)`. The energy form is coercive on $`H^1_0(\Omega)` since $`\Omega`
lies in a ball, and Lax–Milgram applies, by
{name}`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`.
-/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    (hf : MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (g : W1p volume Omega 2) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1p0Submodule volume Omega 2 ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 a 0 c u (v : W1p volume Omega 2) =
        (∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) +
          ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := by
  -- The right-hand side as a functional on `H¹₀(Ω)`.
  set ℓ := dirichletForcing (hf.toLp f) - divergenceForcing (hG.toLp G)
  have hℓ : ∀ v : W1p0 volume Omega 2, ℓ v =
      (∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) +
        ∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x := fun v => by
    rw [sub_apply, divergenceForcing_toLp_apply hG,
      dirichletForcing_apply_eq_setIntegral, sub_neg_eq_add, add_comm]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  obtain ⟨R, hR⟩ := hOmega.subset_ball 0
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      (b := 0) (beta := 0) ha aestronglyMeasurable_const hc (fun _ _ => by simp) hc_bound
      hc_nonneg hR (by simpa using h.pos) ℓ g
  exact ⟨u, ⟨hu0, fun v => (hu v).trans (hℓ v)⟩,
    fun u' hu' => huniq u' ⟨hu'.1, fun v => (hu'.2 v).trans (hℓ v).symm⟩⟩

end UniformlyEllipticOn

/-! ### The Poisson problem -/

/-- *The Poisson problem on a ball-contained domain.* For
$`\Omega \subseteq B(z, R) \subseteq \mathbb{R}^{n+1}` and every $`f \in L^2(\Omega)` there is
exactly one $`u \in H^1_0(\Omega)` solving $`-\Delta u = f` in $`\Omega`, $`u = 0` on
$`\partial\Omega`, weakly. This is the constant-coefficient case $`a = 1`, $`b = 0`, $`c = 0` of
{name}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`, where
the drift smallness condition is vacuous; unfolded through
{name}`TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff` the equation reads
$`\int_{\Omega} \nabla v \cdot \nabla u = \int_{\Omega} f v`. -/
theorem existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u :=
  UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (beta := 0) (fun _ _ => by simp) (gamma := 0)
    (fun _ _ => by simp) (fun _ _ => le_rfl) hball (by simp) f

/-- *The energy form of $`-\Delta` is coercive on a bounded domain.* On a bounded open
$`\Omega \subseteq \mathbb{R}^{n+1}` the coefficients of $`-\Delta` satisfy the integrability
condition of the energy form, and the form is coercive on $`H^1_0(\Omega)` by the Poincaré
inequality on a ball containing $`\Omega`. -/
theorem exists_isCoercive_laplacian_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      IsCoercive (energyFormH1L0 hcoeff) := by
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0) (beta := 0)
    (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  exact ⟨hcoeff, UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball
    (by simp) hcoeff⟩

/-- The weak solution in $`H^1_0(\Omega)` of $`-\Delta w = h`, for a domain $`\Omega` contained in a
ball and a right-hand side {lean}`h` in $`L^2(\Omega)`, tested against $`H^1_0(\Omega)`. -/
theorem exists_energyFormH1_eq_integral_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : MemLp h 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, h x * W1p.value (v : W1p volume Omega 2) x := by
  obtain ⟨u, hu, -⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball
    (hh.toLp h)
  refine ⟨u, fun v => ?_⟩
  have h1 := (isWeakSolutionDirichlet_iff _ _).1 hu v
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx]

end PDE

end TauCeti
