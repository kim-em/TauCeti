/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Analysis.PDE.EnergyForm.Garding
import scripts.DocRoles

set_option doc.verso true

/-!
# Galerkin approximation of the Dirichlet problem

For a divergence-form operator $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`
with energy form $`a(u, v)`, given by {name}`TauCeti.PDE.energyFormH1` applied to $`a`, $`b`, $`c`,
$`u`, $`v` and a right-hand side $`f \in L^2(\Omega)`, the weak Dirichlet problem asks for
$`u \in H^1_0(\Omega)` with $`a(u, v) = \int_{\Omega} f v` for all $`v \in H^1_0(\Omega)`
({name}`TauCeti.PDE.IsWeakSolutionDirichlet`). Its _Galerkin approximation_ in a subspace
$`V_h \subseteq H^1_0(\Omega)` asks for $`u_h \in V_h` with the same identity for the test functions
$`v \in V_h` only. For a finite-dimensional $`V_h`, such as a Lagrange finite element space, this is
a square linear system, and the conforming finite element method is the case where $`V_h` is a space
of continuous piecewise polynomials.

This file proves that the discrete problem is well posed, that its solution is quasi-optimal in
the gradient seminorm, and that its error in $`L^2(\Omega)` is controlled by duality:

* for a uniformly elliptic principal part with no drift and a bounded nonnegative mass coefficient,
  the Galerkin problem has exactly one solution in every finite-dimensional $`V_h`, on any open set
  $`\Omega` in dimension at least one. Injectivity is the whole argument: a $`u_h \in V_h` with
  $`a(u_h, v) = 0` for all $`v \in V_h` has $`\lambda \|\nabla u_h\|^2 \le a(u_h, u_h) = 0`, and an
  element of $`H^1_0(\Omega)` with zero gradient vanishes
  ({name (scope := "TauCeti.Analysis.Sobolev.W1p.ConnectedComponents")}`TauCeti.W1p0.eq_zero_of_gradient_eq_zero`).
  No Poincaré inequality, and hence no boundedness of $`\Omega`, is needed;
* *Céa's lemma*: for $`-\operatorname{div}(a \nabla u) = f`, the error satisfies
  $`\|\nabla(u - u_h)\| \le (\Lambda / \lambda) \|\nabla(u - v)\|` for every $`v \in V_h`, where
  $`\lambda` and $`\Lambda` are the ellipticity and boundedness constants of $`a`. The form is
  coercive with constant $`\lambda` and bounded by $`\Lambda` in the gradient seminorm, and the
  error is $`a`-orthogonal to $`V_h`;
* *the Aubin–Nitsche duality estimate*: for $`-\operatorname{div}(a \nabla u) = f` with $`a` bounded
  by $`\Lambda`, the error in $`L^2(\Omega)` is bounded by the error in the gradient seminorm times
  how well $`V_h` approximates the solutions of the adjoint problem
  $`-\operatorname{div}(a^T \nabla z) = g`. If for every $`g \in L^2(\Omega)` such a solution $`z`
  is within $`\delta \|g\|` of $`V_h` in the gradient seminorm, then
  $`\|u - u_h\|_{L^2} \le \Lambda \delta \|\nabla(u - u_h)\|`. Under $`H^2` regularity of the
  adjoint problem with constant $`C_{\mathrm{reg}}`, an approximation bound $`\varepsilon |w|_{H^2}`
  for the elements of $`H^2(\Omega)` whose first-order part lies in $`H^1_0(\Omega)` gives
  $`\delta = \varepsilon C_{\mathrm{reg}}`. For Lagrange finite elements on shape-regular meshes
  $`\varepsilon` is of the order of the mesh size $`h` (Brenner–Scott, Section 4.8), which is how
  the $`L^2` error gains a power of $`h` over the energy error.

## Main definitions and results

* {forward}`TauCeti.IsGalerkinSolution` $`a`, $`b`, $`c`, $`f`, $`V_h`, $`u_h`: $`u_h` solves the
  Galerkin problem in $`V_h`.
* {forward}`TauCeti.isGalerkinSolution_top_iff`: in $`V_h = H^1_0(\Omega)` it is the weak Dirichlet
  problem.
* {forward}`TauCeti.PDE.IsWeakSolutionDirichlet.isGalerkinSolution`: a weak solution lying in $`V_h`
  solves the Galerkin problem in $`V_h`.
* {forward}`TauCeti.IsGalerkinSolution.energyFormH1_sub_eq_zero`: Galerkin orthogonality,
  $`a(u - u_h, v) = 0` for $`v \in V_h`.
* {forward}`TauCeti.existsUnique_isGalerkinSolution_of_separatingLeft`: unique solvability in a
  finite-dimensional $`V_h` whenever the energy form separates $`V_h` on the left, that is,
  $`a(w, \cdot) = 0` on $`V_h` forces $`w = 0` for $`w \in V_h`.
* {forward}`TauCeti.existsUnique_isGalerkinSolution`: unique solvability for a uniformly elliptic
  operator with no drift and a bounded nonnegative mass coefficient.
* {forward}`TauCeti.IsGalerkinSolution.eq_of_mem`: the Galerkin method reproduces a weak solution
  lying in any $`V_h`.
* {forward}`TauCeti.norm_gradient_sub_le_div_mul_norm_gradient_sub`: Céa's lemma in the gradient
  seminorm.
* {forward}`TauCeti.IsGalerkinSolution.energyFormH1_coe_sub_eq_zero`: Galerkin orthogonality of the
  error $`u - u_h` as an element of $`H^1_0(\Omega)`.
* {forward}`TauCeti.PDE.IsWeakSolutionDirichlet.norm_value_sq_le_of_energyFormH1_eq_zero`: the
  duality step, $`\|e\|_{L^2}^2 \le \Lambda \|\nabla e\| \|\nabla(z - w)\|` for a solution $`z` of
  the adjoint problem with data $`e` and every $`w` with $`a(e, w) = 0`.
* {forward}`TauCeti.IsGalerkinSolution.norm_value_sub_sq_le`: the duality bound behind the
  Aubin–Nitsche estimate, $`\|u - u_h\|_{L^2}^2 \le \Lambda \|\nabla(u - u_h)\| \|\nabla(z - w)\|`
  for a solution $`z` of the adjoint problem with data $`u - u_h` and every $`w \in V_h`.
* {forward}`TauCeti.norm_value_le_of_dualApproximation`: the Aubin–Nitsche estimate
  $`\|e\|_{L^2} \le \Lambda \delta \|\nabla e\|` for every $`e \in H^1_0(\Omega)` with
  $`a(e, w) = 0` for $`w \in V_h`.
* {forward}`TauCeti.IsGalerkinSolution.norm_value_sub_le_of_dualApproximation`: the Aubin–Nitsche
  estimate $`\|u - u_h\|_{L^2} \le \Lambda \delta \|\nabla(u - u_h)\|`.
* {forward}`TauCeti.HasAdjointH2Regularity`: $`H^2` regularity of the adjoint Dirichlet problem,
  with {forward}`TauCeti.hasAdjointH2Regularity_iff` and monotonicity in the constant
  ({forward}`TauCeti.HasAdjointH2Regularity.mono`).
* {forward}`TauCeti.HasAdjointH2Regularity.norm_value_le`: the estimate for such an $`e` under
  $`H^2` regularity of the adjoint problem.
* {forward}`TauCeti.IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity`: the
  Aubin–Nitsche estimate under $`H^2` regularity of the adjoint problem.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemma 26.3, Theorem 32.2, and Lemma 32.11 with the smoothing property
  (32.18) for the duality estimate.
* S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd ed.,
  Springer, 2008: (2.8.1), and (5.4.7)–(5.4.8) for the duality estimate.
* J. Céa, _Approximation variationnelle des problèmes aux limites_, Ann. Inst. Fourier 14 (1964),
  345–444.
* J.-P. Aubin, *Behavior of the error of the approximate solutions of boundary value problems
  for linear elliptic operators by Galerkin's and finite difference methods*, Ann. Scuola Norm.
  Sup. Pisa (3) 21 (1967), 599–637.
* J. Nitsche, _Ein Kriterium für die Quasi-Optimalität des Ritzschen Verfahrens_, Numer. Math. 11
  (1968), 346–348.
* Prior formalization of the abstract duality argument:
  [lean-NASC](https://github.com/bjbraams/lean-NASC), commit [8efdbf7][leanNASC-8efdbf7],
  [NASC/Galerkin.lean][Galerkin],
  [NASC.norm\_weak\_galerkinError\_le\_of\_dualApproximation][Galerkin-169]; in Tau Ceti it is
  {name (scope := "TauCeti.NumericalAnalysis.Galerkin.AubinNitsche")}`ContinuousLinearMap.norm_le_of_dualApproximation`.
  The proofs here were written independently from the textbook arguments above.

[leanNASC-8efdbf7]: https://github.com/bjbraams/lean-NASC/tree/8efdbf7f67c0737f3a53a409e7c9b200b24c4896
[Galerkin]: https://github.com/bjbraams/lean-NASC/blob/8efdbf7f67c0737f3a53a409e7c9b200b24c4896/NASC/Galerkin.lean
[Galerkin-169]: https://github.com/bjbraams/lean-NASC/blob/8efdbf7f67c0737f3a53a409e7c9b200b24c4896/NASC/Galerkin.lean#L169
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace PDE
open scoped Matrix

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {f : Lp ℝ 2 (mu.restrict Omega)}
  {Vh : Submodule ℝ (W1p0 mu Omega 2)} {u uh uh' : W1p0 mu Omega 2}

variable (a b c f Vh uh) in
/-- *The Galerkin approximation of the Dirichlet problem* in a subspace
$`V_h \subseteq H^1_0(\Omega)`: $`u_h \in V_h` and $`a(u_h, v) = \int_{\Omega} f v` for every
$`v \in V_h`, for the energy form {lean}`a` of the divergence-form operator
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`. For $`V_h = H^1_0(\Omega)` this is the
weak Dirichlet problem {name}`TauCeti.PDE.IsWeakSolutionDirichlet`
({forward}`TauCeti.isGalerkinSolution_top_iff`). -/
structure IsGalerkinSolution : Prop where
  /-- The Galerkin solution lies in the trial space. -/
  mem : uh ∈ Vh
  /-- The weak equation holds against every test function of the trial space. -/
  energyFormH1_eq : ∀ v ∈ Vh,
    energyFormH1 a b c (uh : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v

/-- Being a Galerkin solution, written as the conjunction of its two conditions. -/
theorem isGalerkinSolution_iff :
    IsGalerkinSolution a b c f Vh uh ↔
      uh ∈ Vh ∧ ∀ v ∈ Vh,
        energyFormH1 a b c (uh : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v :=
  ⟨fun h => ⟨h.mem, h.energyFormH1_eq⟩, fun h => ⟨h.1, h.2⟩⟩

/-- *The Galerkin problem in the whole space is the weak Dirichlet problem.* -/
@[simp]
theorem isGalerkinSolution_top_iff :
    IsGalerkinSolution a b c f ⊤ u ↔ IsWeakSolutionDirichlet a b c f u := by
  rw [isGalerkinSolution_iff, isWeakSolutionDirichlet_iff_inner]
  simp only [Submodule.mem_top, true_and, forall_const, dirichletForcing_apply]

/-- A weak solution of the Dirichlet problem that lies in $`V_h` solves the Galerkin problem in
$`V_h`. -/
theorem PDE.IsWeakSolutionDirichlet.isGalerkinSolution
    (hu : IsWeakSolutionDirichlet a b c f u) (hmem : u ∈ Vh) : IsGalerkinSolution a b c f Vh u :=
  ⟨hmem, fun v _ => hu.energyFormH1_eq_dirichletForcing v⟩

/-- *Galerkin orthogonality.* If {lean}`u` is the weak solution and $`u_h` the Galerkin solution in
$`V_h`, the error $`u - u_h` is {lean}`a`-orthogonal to $`V_h`: $`a(u - u_h, v) = 0` for every
$`v \in V_h`. -/
theorem IsGalerkinSolution.energyFormH1_sub_eq_zero
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (huh : IsGalerkinSolution a b c f Vh uh) (hu : IsWeakSolutionDirichlet a b c f u)
    {v : W1p0 mu Omega 2} (hv : v ∈ Vh) :
    energyFormH1 a b c ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2)) (v : W1p mu Omega 2) = 0 := by
  rw [energyFormH1_sub_left hcoeff, hu.energyFormH1_eq_dirichletForcing v,
    huh.energyFormH1_eq v hv, sub_self]

/-- *Uniqueness of the Galerkin solution.* If $`a(w, v) = 0` for all $`v \in V_h` forces $`w = 0`
for $`w \in V_h`, the Galerkin problem in $`V_h` has at most one solution. -/
theorem IsGalerkinSolution.unique
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hVh : ∀ w ∈ Vh, (∀ v ∈ Vh,
      energyFormH1 a b c (w : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → w = 0)
    (huh : IsGalerkinSolution a b c f Vh uh) (huh' : IsGalerkinSolution a b c f Vh uh') :
    uh = uh' := by
  have hsub : uh - uh' = 0 := hVh _ (Vh.sub_mem huh.mem huh'.mem) fun v hv => by
    rw [Submodule.coe_sub, energyFormH1_sub_left hcoeff, huh.energyFormH1_eq v hv,
      huh'.energyFormH1_eq v hv, sub_self]
  exact sub_eq_zero.1 hsub

/-- *Existence and uniqueness of the Galerkin solution in a finite-dimensional space.* If $`V_h` is
finite-dimensional and the energy form separates $`V_h` on the left, that is, $`a(w, v) = 0` for all
$`v \in V_h` forces $`w = 0` for $`w \in V_h`, then for every $`f \in L^2(\Omega)` the Galerkin
problem in $`V_h` has exactly one solution. -/
theorem existsUnique_isGalerkinSolution_of_separatingLeft [FiniteDimensional ℝ Vh]
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hVh : ∀ w ∈ Vh, (∀ v ∈ Vh,
      energyFormH1 a b c (w : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → w = 0)
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! uh : W1p0 mu Omega 2, IsGalerkinSolution a b c f Vh uh := by
  -- The energy form restricted to `V_h × V_h` is left-separating, hence nondegenerate in finite
  -- dimension, and so identifies `V_h` with its dual.
  let B : LinearMap.BilinForm ℝ Vh := LinearMap.domRestrict₁₂
    (ContinuousLinearMap.toLinearMap₁₂ (energyFormH1L0 (mu := mu) (Omega := Omega) hcoeff)) Vh Vh
  have hB (w : Vh) {v : W1p0 mu Omega 2} (hv : v ∈ Vh) :
      B w ⟨v, hv⟩ = energyFormH1 a b c ((w : W1p0 mu Omega 2) : W1p mu Omega 2)
        (v : W1p mu Omega 2) := by
    rw [LinearMap.domRestrict₁₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      energyFormH1L0_apply]
  have hsep : B.SeparatingLeft := fun w hw =>
    Subtype.ext (hVh w w.property fun v hv => (hB w hv).symm.trans (hw ⟨v, hv⟩))
  -- Instance search and unification do not see through the `AddCommGroup` and `AddCommMonoid`
  -- structures of `V_h`, which come from the non-exposed `W1p0`, so the instance and the
  -- carrier `V_h` are supplied by hand.
  have : Module.Free ℝ Vh := Module.Free.of_divisionRing ℝ Vh
  have hnd := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (R₂ := ℝ) (M₂ := Vh) hsep
  obtain ⟨w, hw⟩ := (LinearMap.BilinForm.toDual (V := Vh) B hnd).surjective
    ((dirichletForcing f).toLinearMap.domRestrict Vh)
  have hsol : IsGalerkinSolution a b c f Vh w := ⟨w.property, fun v hv => by
    have hwv := (LinearMap.BilinForm.toDual_def hnd).symm.trans (LinearMap.congr_fun hw ⟨v, hv⟩)
    rwa [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, hB w hv] at hwv⟩
  exact ⟨w, hsol, fun uh huh => huh.unique hcoeff hVh hsol⟩

section Elliptic

variable [DecidableEq ι] {lam Lam gamma : ℝ}

/-- *Existence and uniqueness of the Galerkin solution.* Let {lean}`a` be measurable and uniformly
elliptic on $`\Omega` with constants $`\lambda` and $`\Lambda`, let the drift vanish on $`\Omega`
and let the mass coefficient {lean}`c` be measurable, bounded and nonnegative on $`\Omega`. Then for
every finite-dimensional $`V_h \subseteq H^1_0(\Omega)` and every $`f \in L^2(\Omega)` the Galerkin
problem in $`V_h` has exactly one solution. The open set $`\Omega` is arbitrary, and the dimension
is at least one: in dimension zero the gradient vanishes identically and uniqueness fails.
Ern–Guermond II, Lemma 26.3. -/
theorem existsUnique_isGalerkinSolution [Nonempty ι]
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (Vh : Submodule ℝ (W1p0 mu Omega 2)) [FiniteDimensional ℝ Vh]
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! uh : W1p0 mu Omega 2, IsGalerkinSolution a b c f Vh uh := by
  have hcoeff := h.memLp_energyIntegrand_of_drift_eq_zero_on ha hc hb_zero hc_bound
  exact existsUnique_isGalerkinSolution_of_separatingLeft hcoeff (fun w hw hw0 =>
    h.eq_zero_of_energyFormH1_self_eq_zero ha hc hb_zero hc_bound hc_nonneg (hw0 w hw)) f

/-- *The Galerkin method reproduces a weak solution lying in the trial space.* Under the hypotheses
of {name}`TauCeti.existsUnique_isGalerkinSolution` on the coefficients, if the weak solution
{lean}`u` lies in $`V_h` then the Galerkin solution in $`V_h` is {lean}`u`. The subspace $`V_h` need
not be finite-dimensional. -/
theorem IsGalerkinSolution.eq_of_mem [Nonempty ι]
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (huh : IsGalerkinSolution a b c f Vh uh) (hu : IsWeakSolutionDirichlet a b c f u)
    (hmem : u ∈ Vh) : uh = u := by
  have hcoeff := h.memLp_energyIntegrand_of_drift_eq_zero_on ha hc hb_zero hc_bound
  exact huh.unique hcoeff (fun w hw hw0 =>
    h.eq_zero_of_energyFormH1_self_eq_zero ha hc hb_zero hc_bound hc_nonneg (hw0 w hw))
    (hu.isGalerkinSolution hmem)

/-- *Céa's lemma in the gradient seminorm.* Let {lean}`a` be measurable and uniformly elliptic on
$`\Omega` with constants $`\lambda` and $`\Lambda`, let $`u \in H^1_0(\Omega)` be the weak solution
of $`-\operatorname{div}(a \nabla u) = f` and $`u_h` the Galerkin solution in a subspace $`V_h`.
Then for every $`v \in V_h`,

$`\|\nabla(u - u_h)\| \le (\Lambda / \lambda) \|\nabla(u - v)\|`.

Neither symmetry of {lean}`a` nor finite dimension of $`V_h` is assumed. This is the abstract lemma
{name}`LinearMap.norm_map_sub_le_div_mul_norm_map_sub` with the error measured through the gradient:
the form is coercive with constant $`\lambda` in the gradient seminorm on any open $`\Omega`,
bounded by $`\Lambda` in it, and the error is {lean}`a`-orthogonal to $`V_h`. Brenner–Scott (2.8.1);
Ern–Guermond II, Theorem 32.2. -/
theorem norm_gradient_sub_le_div_mul_norm_gradient_sub
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    {v : W1p0 mu Omega 2} (hv : v ∈ Vh) :
    ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ≤
      Lam / lam * ‖W1p.gradient ((u : W1p mu Omega 2) - (v : W1p mu Omega 2))‖ := by
  have hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega) := h.memLp_energyIntegrand_zero_zero ha
  have hB (x y : W1p0 mu Omega 2) : (energyFormH1L0 hcoeff).toLinearMap₁₂ x y =
      energyFormH1 a 0 0 (x : W1p mu Omega 2) (y : W1p mu Omega 2) := by
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, energyFormH1L0_apply]
  simpa only [Submodule.coe_sub] using
    (energyFormH1L0 hcoeff).toLinearMap₁₂.norm_map_sub_le_div_mul_norm_map_sub
      (fun x : W1p0 mu Omega 2 => W1p.gradient (x : W1p mu Omega 2)) h.pos
      -- Coercivity in the gradient seminorm: `λ ‖∇x‖² ≤ a(x, x)`.
      (fun x => by
        rw [hB, mul_assoc, ← sq]
        exact h.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) ha
          aestronglyMeasurable_const (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => le_rfl) _)
      -- Boundedness in the gradient seminorm: `a(x, y) ≤ Λ ‖∇x‖ ‖∇y‖`.
      (fun x y => by
        rw [hB, mul_assoc]
        exact (le_abs_self _).trans (abs_energyFormH1_zero_zero_le_of_bounds h.upper_nonneg
          ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun _ hx => h.upper_bound hx) _ _))
      huh.mem hv
      -- Galerkin orthogonality: `a(u - u_h, y) = 0` for `y ∈ V_h`.
      (fun y hy => by
        rw [hB, Submodule.coe_sub]
        exact huh.energyFormH1_sub_eq_zero hcoeff hu hy)

end Elliptic

section Duality

variable {Lam delta : ℝ}

/-- *The duality step for an energy-orthogonal error.* Let the principal coefficient {lean}`a`
satisfy $`|\eta^T a(x) \xi| \le \Lambda \|\eta\| \|\xi\|` on $`\Omega`, let $`e \in H^1_0(\Omega)`,
and let $`z \in H^1_0(\Omega)` be a weak solution of the adjoint problem
$`-\operatorname{div}(a^T \nabla z) = e`. Then for every $`w \in H^1_0(\Omega)` with $`a(e, w) = 0`,

$`\|e\|_{L^2}^2 \le \Lambda \|\nabla e\| \|\nabla(z - w)\|`.

Here {lean}`e` is the error of a Galerkin method, and $`a(e, w) = 0` for {lean}`w` in the trial
space. -/
theorem PDE.IsWeakSolutionDirichlet.norm_value_sq_le_of_energyFormH1_eq_zero (hLam : 0 ≤ Lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    {e z w : W1p0 mu Omega 2}
    (hz : IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 (W1p.value (e : W1p mu Omega 2)) z)
    (hw : energyFormH1 a 0 0 (e : W1p mu Omega 2) (w : W1p mu Omega 2) = 0) :
    ‖W1p.value (e : W1p mu Omega 2)‖ ^ 2 ≤
      Lam * (‖W1p.gradient (e : W1p mu Omega 2)‖ *
        ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖) := by
  -- Testing the adjoint problem with `e` gives `‖e‖² = a(e, z)`.
  have hez := hz.energyFormH1_eq_dirichletForcing e
  rw [dirichletForcing_apply, real_inner_self_eq_norm_sq,
    energyFormH1_zero_drift_transpose_apply] at hez
  -- Orthogonality `a(e, w) = 0` turns this into `‖e‖² = a(e, z - w)`.
  rw [← hez, ← sub_zero (energyFormH1 a 0 0 _ _), ← hw, ← energyFormH1_sub_right hcoeff]
  exact (le_abs_self _).trans (abs_energyFormH1_zero_zero_le_of_bounds hLam
    (ae_restrict_of_forall_mem Omega.isOpen.measurableSet ha_bound) _ _)

/-- *Galerkin orthogonality of the error in $`H^1_0(\Omega)`.* Let the principal coefficient
{lean}`a` be measurable on $`\Omega` with $`|\eta^T a(x) \xi| \le \Lambda \|\eta\| \|\xi\|` there,
let $`u \in H^1_0(\Omega)` be a weak solution of $`-\operatorname{div}(a \nabla u) = f` and $`u_h` a
Galerkin solution in a subspace $`V_h`. Then the error $`u - u_h`, as an element of
$`H^1_0(\Omega)`, satisfies $`a(u - u_h, w) = 0` for every $`w \in V_h`. -/
theorem IsGalerkinSolution.energyFormH1_coe_sub_eq_zero
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh) :
    ∀ w ∈ Vh, energyFormH1 a 0 0 ((u - uh : W1p0 mu Omega 2) : W1p mu Omega 2)
      (w : W1p mu Omega 2) = 0 := fun _ hw ↦ by
  rw [Submodule.coe_sub]
  exact huh.energyFormH1_sub_eq_zero (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) hu hw

/-- *The duality bound behind the Aubin–Nitsche estimate.* Let the principal coefficient {lean}`a`
be measurable on $`\Omega` with $`|\eta^T a(x) \xi| \le \Lambda \|\eta\| \|\xi\|` there, let
$`u \in H^1_0(\Omega)` be a weak solution of $`-\operatorname{div}(a \nabla u) = f` and $`u_h` a
Galerkin solution in a subspace $`V_h`. Let $`z \in H^1_0(\Omega)` be a weak solution of the adjoint
problem $`-\operatorname{div}(a^T \nabla z) = u - u_h`. Then for every $`w \in V_h`,

$`\|u - u_h\|_{L^2}^2 \le \Lambda \|\nabla(u - u_h)\| \|\nabla(z - w)\|`.

Neither ellipticity nor symmetry of {lean}`a` nor finite dimension of $`V_h` is assumed. -/
theorem IsGalerkinSolution.norm_value_sub_sq_le (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    {z : W1p0 mu Omega 2}
    (hz : IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0
      (W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))) z)
    {w : W1p0 mu Omega 2} (hw : w ∈ Vh) :
    ‖W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ^ 2 ≤
      Lam * (‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ *
        ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖) := by
  rw [← Submodule.coe_sub _ u uh] at hz ⊢
  exact hz.norm_value_sq_le_of_energyFormH1_eq_zero hLam
    (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) ha_bound
    (huh.energyFormH1_coe_sub_eq_zero ha ha_bound hu w hw)

/-- *The Aubin–Nitsche estimate for an energy-orthogonal error.* Let the principal coefficient
{lean}`a` satisfy $`|\eta^T a(x) \xi| \le \Lambda \|\eta\| \|\xi\|` on $`\Omega`, and let
$`e \in H^1_0(\Omega)` satisfy $`a(e, w) = 0` for every $`w` in a subspace $`V_h`. Suppose that the
adjoint problem $`-\operatorname{div}(a^T \nabla z) = e` has a weak solution $`z \in H^1_0(\Omega)`
and some $`w \in V_h` with $`\|\nabla(z - w)\| \le \delta \|e\|`. Then

$`\|e\|_{L^2} \le \Lambda \delta \|\nabla e\|`.

This is the duality argument of
{name (scope := "TauCeti.NumericalAnalysis.Galerkin.AubinNitsche")}`ContinuousLinearMap.norm_le_of_dualApproximation`
with the error measured in the gradient seminorm, in which the energy form is bounded by $`\Lambda`.
-/
theorem norm_value_le_of_dualApproximation (hLam : 0 ≤ Lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    {e : W1p0 mu Omega 2}
    (he : ∀ w ∈ Vh, energyFormH1 a 0 0 (e : W1p mu Omega 2) (w : W1p mu Omega 2) = 0)
    (hdual : ∃ z : W1p0 mu Omega 2,
      IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 (W1p.value (e : W1p mu Omega 2)) z ∧
        ∃ w ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖ ≤
          delta * ‖W1p.value (e : W1p mu Omega 2)‖) :
    ‖W1p.value (e : W1p mu Omega 2)‖ ≤ Lam * delta * ‖W1p.gradient (e : W1p mu Omega 2)‖ := by
  obtain ⟨z, hz, w, hw, hzw⟩ := hdual
  have hsq := hz.norm_value_sq_le_of_energyFormH1_eq_zero hLam hcoeff ha_bound (he w hw)
  rcases (norm_nonneg (W1p.value (e : W1p mu Omega 2))).eq_or_lt with h0 | hpos
  · -- `‖e‖_{L²} = 0` forces `e = 0`, since a Sobolev function is determined by its value.
    have he0 : (e : W1p mu Omega 2) = 0 :=
      W1p.ext_value (by rw [map_zero]; exact norm_eq_zero.1 h0.symm)
    simp only [he0, map_zero, norm_zero, mul_zero, le_refl]
  · -- `‖e‖² ≤ Λ ‖∇e‖ δ ‖e‖` with `‖e‖ > 0`.
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← sq]
    refine hsq.trans ?_
    calc Lam * (‖W1p.gradient (e : W1p mu Omega 2)‖ *
          ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖)
        ≤ Lam * (‖W1p.gradient (e : W1p mu Omega 2)‖ *
          (delta * ‖W1p.value (e : W1p mu Omega 2)‖)) := by gcongr
      _ = _ := by ring

/-- *The Aubin–Nitsche estimate for the Dirichlet problem.* Let the principal coefficient {lean}`a`
be measurable on $`\Omega` with $`|\eta^T a(x) \xi| \le \Lambda \|\eta\| \|\xi\|` there, let
$`u \in H^1_0(\Omega)` be a weak solution of $`-\operatorname{div}(a \nabla u) = f` and $`u_h` a
Galerkin solution in a subspace $`V_h`. Suppose that for every $`g \in L^2(\Omega)` the adjoint
problem $`-\operatorname{div}(a^T \nabla z) = g` has a weak solution $`z \in H^1_0(\Omega)` and some
$`w \in V_h` with $`\|\nabla(z - w)\| \le \delta \|g\|`. Then

$`\|u - u_h\|_{L^2} \le \Lambda \delta \|\nabla(u - u_h)\|`.

This is {name}`TauCeti.norm_value_le_of_dualApproximation` for the error $`u - u_h`, which is
orthogonal to $`V_h` in the energy form. Brenner–Scott (5.4.8); Ern–Guermond II, Lemma 32.11. -/
theorem IsGalerkinSolution.norm_value_sub_le_of_dualApproximation (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    (hdual : ∀ g : Lp ℝ 2 (mu.restrict Omega), ∃ z : W1p0 mu Omega 2,
      IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 g z ∧
        ∃ w ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖ ≤ delta * ‖g‖) :
    ‖W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ≤
      Lam * delta * ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ := by
  rw [← Submodule.coe_sub _ u uh]
  exact norm_value_le_of_dualApproximation hLam
    (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) ha_bound
    (huh.energyFormH1_coe_sub_eq_zero ha ha_bound hu) (hdual _)

variable (mu Omega a) in
/-- *$`H^2` regularity of the adjoint Dirichlet problem* with constant $`C_{\mathrm{reg}}`: for
every $`g \in L^2(\Omega)` the adjoint problem $`-\operatorname{div}(a^T \nabla z) = g` has a weak
solution $`z \in H^1_0(\Omega)` that is the first-order part of some $`w \in H^2(\Omega)` with
$`|w|_{H^2(\Omega)} \le C_{\mathrm{reg}} \|g\|_{L^2(\Omega)}`, where $`|\cdot|_{H^2(\Omega)}` is the
$`L^2` norm of the second weak derivative. For uniformly elliptic {lean}`a` with Lipschitz
coefficients on a convex bounded domain this is a theorem of elliptic regularity, not proved in Tau
Ceti; for the Laplacian it fails on nonconvex polygons such as the L-shaped domain. The Galerkin
error analysis takes it as a hypothesis
({forward}`TauCeti.IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity`). -/
def HasAdjointH2Regularity (Creg : ℝ) : Prop :=
  ∀ g : Lp ℝ 2 (mu.restrict Omega), ∃ z : W1p0 mu Omega 2,
    IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 g z ∧
      ∃ w : Wkp mu Omega 2 2, Wkp.firstOrder 1 w = (z : W1p mu Omega 2) ∧
        Wkp.seminorm 2 2 le_rfl w ≤ Creg * ‖g‖

/-- $`H^2` regularity of the adjoint Dirichlet problem, written out. -/
theorem hasAdjointH2Regularity_iff {Creg : ℝ} :
    HasAdjointH2Regularity mu Omega a Creg ↔
      ∀ g : Lp ℝ 2 (mu.restrict Omega), ∃ z : W1p0 mu Omega 2,
        IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 g z ∧
          ∃ w : Wkp mu Omega 2 2, Wkp.firstOrder 1 w = (z : W1p mu Omega 2) ∧
            Wkp.seminorm 2 2 le_rfl w ≤ Creg * ‖g‖ :=
  Iff.rfl

/-- $`H^2` regularity of the adjoint problem with constant $`C_{\mathrm{reg}}` holds with every
larger constant. -/
theorem HasAdjointH2Regularity.mono {Creg Creg' : ℝ} (h : HasAdjointH2Regularity mu Omega a Creg)
    (hle : Creg ≤ Creg') : HasAdjointH2Regularity mu Omega a Creg' :=
  hasAdjointH2Regularity_iff.2 fun g => by
    obtain ⟨z, hz, w, hwz, hw⟩ := hasAdjointH2Regularity_iff.1 h g
    exact ⟨z, hz, w, hwz, hw.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg g))⟩

/-- *The Aubin–Nitsche estimate for an energy-orthogonal error under $`H^2` regularity of the
adjoint problem.* Let the principal coefficient {lean}`a` satisfy
$`|\eta^T a(x) \xi| \le \Lambda \|\eta\| \|\xi\|` on $`\Omega`, let the adjoint problem have $`H^2`
regularity with constant $`C_{\mathrm{reg}}`, and let $`e \in H^1_0(\Omega)` satisfy $`a(e, w) = 0`
for every $`w` in a subspace $`V_h`. Suppose that $`\varepsilon \ge 0` and that for every
$`w \in H^2(\Omega)` whose first-order part $`z` lies in $`H^1_0(\Omega)` some $`v \in V_h` has
$`\|\nabla(z - v)\| \le \varepsilon |w|_{H^2(\Omega)}`. Then
$`\|e\|_{L^2} \le \Lambda \varepsilon C_{\mathrm{reg}} \|\nabla e\|`. -/
theorem HasAdjointH2Regularity.norm_value_le {Creg eps : ℝ}
    (hreg : HasAdjointH2Regularity mu Omega a Creg) (hLam : 0 ≤ Lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    {e : W1p0 mu Omega 2}
    (he : ∀ w ∈ Vh, energyFormH1 a 0 0 (e : W1p mu Omega 2) (w : W1p mu Omega 2) = 0)
    (heps : 0 ≤ eps)
    (happrox : ∀ (w : Wkp mu Omega 2 2) (z : W1p0 mu Omega 2),
      Wkp.firstOrder 1 w = (z : W1p mu Omega 2) →
        ∃ v ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (v : W1p mu Omega 2))‖ ≤
          eps * Wkp.seminorm 2 2 le_rfl w) :
    ‖W1p.value (e : W1p mu Omega 2)‖ ≤
      Lam * (eps * Creg) * ‖W1p.gradient (e : W1p mu Omega 2)‖ := by
  refine norm_value_le_of_dualApproximation hLam hcoeff ha_bound he ?_
  obtain ⟨z, hz, w, hwz, hw⟩ := hasAdjointH2Regularity_iff.1 hreg (W1p.value (e : W1p mu Omega 2))
  obtain ⟨v, hv, hzv⟩ := happrox w z hwz
  refine ⟨z, hz, v, hv, hzv.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hw heps

/-- *The Aubin–Nitsche estimate under $`H^2` regularity of the adjoint problem.* Let the principal
coefficient {lean}`a` be measurable on $`\Omega` with
$`|\eta^T a(x) \xi| \le \Lambda \|\eta\| \|\xi\|` there, and let the adjoint problem have $`H^2`
regularity with constant $`C_{\mathrm{reg}}`. Let $`u \in H^1_0(\Omega)` be a weak solution of
$`-\operatorname{div}(a \nabla u) = f` and $`u_h` a Galerkin solution in a subspace $`V_h`. Suppose
that $`\varepsilon \ge 0` and that for every $`w \in H^2(\Omega)` whose first-order part $`z` lies
in $`H^1_0(\Omega)` some $`v \in V_h` has $`\|\nabla(z - v)\| \le \varepsilon |w|_{H^2(\Omega)}`.
Then

$`\|u - u_h\|_{L^2} \le \Lambda \varepsilon C_{\mathrm{reg}} \|\nabla(u - u_h)\|`.

Brenner–Scott (5.4.7)–(5.4.8); Ern–Guermond II, Lemma 32.11 with (32.18). -/
theorem IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    {Creg eps : ℝ} (heps : 0 ≤ eps)
    (hreg : HasAdjointH2Regularity mu Omega a Creg)
    (happrox : ∀ (w : Wkp mu Omega 2 2) (z : W1p0 mu Omega 2),
      Wkp.firstOrder 1 w = (z : W1p mu Omega 2) →
        ∃ v ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (v : W1p mu Omega 2))‖ ≤
          eps * Wkp.seminorm 2 2 le_rfl w) :
    ‖W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ≤
      Lam * (eps * Creg) * ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ := by
  rw [← Submodule.coe_sub _ u uh]
  exact hreg.norm_value_le hLam (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) ha_bound
    (huh.energyFormH1_coe_sub_eq_zero ha ha_bound hu) heps happrox

end Duality

end Domain

end TauCeti
