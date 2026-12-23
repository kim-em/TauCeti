/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
public import TauCeti.Analysis.PDE.FredholmAlternative
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet spectrum of a divergence-form elliptic operator

For a divergence-form operator $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` on
an open set $`\Omega \subseteq \mathbb{R}^n`, a real number $`\kappa` is a *Dirichlet eigenvalue*
when the homogeneous Dirichlet problem $`L u = \kappa u` in $`\Omega`, $`u = 0` on
$`\partial\Omega`, has a nonzero weak solution: some $`u \in H^1_0(\Omega)`, $`u \ne 0`, with

$`a(u, v) = \kappa \int_{\Omega} u v` for every $`v \in H^1_0(\Omega)`,

where $`a` is the energy form of $`L`. This file develops that eigenvalue problem through the
*solution operator* $`S : L^2(\Omega) \to L^2(\Omega)`, which sends $`f` to the value of the weak
solution of $`L u = f`.

$`S` is the inverse of $`L` under the homogeneous boundary condition, and it is the object that
carries the spectral theory: it is compact for a bounded $`\Omega` because the inclusion
$`H^1_0(\Omega) \to L^2(\Omega)` is (Rellich--Kondrachov), it is symmetric when the energy form is,
and its nonzero eigenvalues are exactly the reciprocals of the Dirichlet eigenvalues. Mathlib's
spectral theorem for compact self-adjoint operators then applies, giving eigenvectors with dense
span in $`L^2(\Omega)` and finite-dimensional eigenspaces at the nonzero eigenvalues; the eigenvalue
$`0` is absent because the value map $`H^1_0(\Omega) \to L^2(\Omega)` has dense range. Assembling
Hilbert bases of the eigenspaces turns that density into an orthonormal basis of $`L^2(\Omega)` of
Dirichlet eigenfunctions, in which the solution operator is diagonal.

## Hypotheses, and what each result needs

No regularity of $`\partial\Omega` is used anywhere: the boundary condition is membership in
$`H^1_0(\Omega)`, the closure of $`C_c^{\infty}(\Omega)`. The hypotheses are carried separately and
named at each statement.

* *Coercivity* of the energy form on $`H^1_0(\Omega)` is what makes the solution operator exist at
  all.  It also forces every Dirichlet eigenvalue to be _positive_, and quantitatively to be at
  least the coercivity constant, because the $`L^2` norm of a Sobolev jet is dominated by its
  graph norm.  For a domain inside a ball this is the explicit Poincaré constant of
  {name}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball`, so the
  first Dirichlet eigenvalue is bounded below by the constant in the Poincaré inequality.
* *Boundedness* of $`\Omega` is what makes the solution operator compact, hence what gives
  finite-dimensional eigenspaces and the spectral theorem.  It is not needed for the eigenvalue
  bounds.
* *Symmetry* of the energy form is what makes the solution operator self-adjoint.  It is not
  an assumption on $`\Omega` either: with no drift and an almost everywhere symmetric principal
  coefficient it holds outright,
  by {name}`TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`.
* *Dense range* of the value map $`H^1_0(\Omega) \to L^2(\Omega)` rules out the eigenvalue $`0` of
  the solution operator: the kernel of the solution operator is exactly the orthogonal complement of
  its range. The density follows because the range contains all test functions and test functions
  are dense in $`L^2(\Omega)`.

## The Fredholm alternative in eigenvalue language

Reading the Fredholm alternative for a scalar mass shift through this vocabulary gives the familiar
statement: if $`\kappa` is _not_ a Dirichlet eigenvalue, then $`L u - \kappa u = f` has exactly one
weak solution for every $`f \in L^2(\Omega)`, with mass coefficient written explicitly as
$`c - \kappa` in
{forward}`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue`.

## The variational characterization

The first Dirichlet eigenvalue is not only the least one: it is the minimum of the Rayleigh quotient
$`a(u, u) / \|u\|^2_{L^2(\Omega)}` over $`H^1_0(\Omega)`, equivalently the largest constant $`C` for
which the Poincaré-type inequality $`C\|u\|^2_{L^2(\Omega)} \le a(u, u)` holds. The inequality
itself needs neither boundedness nor nonemptiness of $`\Omega`; boundedness together with
nonemptiness makes the minimum _attained_, through compactness of the solution operator and
nonvanishing of the value map.

## Main declarations

* {forward}`TauCeti.PDE.dirichletSolutionOperator`: the solution operator on $`L^2(\Omega)`, with
  {forward}`TauCeti.PDE.dirichletSolutionOperator_apply` identifying it as the value of the weak
  solution, and {forward}`TauCeti.PDE.isCompactOperator_dirichletSolutionOperator`,
  {forward}`TauCeti.PDE.isSymmetric_dirichletSolutionOperator` and
  {forward}`TauCeti.PDE.inner_dirichletSolutionOperator_self_nonneg`; on the empty domain it is zero
  ({forward}`TauCeti.PDE.dirichletSolutionOperator_eq_zero_of_eq_empty`).
* {forward}`TauCeti.PDE.IsDirichletEigenvalue`: the Dirichlet eigenvalue problem, with
  {forward}`TauCeti.PDE.isDirichletEigenvalue_iff_setIntegral` writing it as an integral identity
  and {forward}`TauCeti.PDE.isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const`
  matching it with a homogeneous weak equation for the mass coefficient $`c - \kappa`.
* {forward}`TauCeti.PDE.inner_value_eq_zero_of_energyFormH1_eq_of_ne`: for a symmetric form,
  eigenfunctions of distinct eigenvalues are orthogonal in $`L^2(\Omega)`, with
  {forward}`TauCeti.PDE.W1p.inner_value_eq_zero_of_energyFormH1_eq_of_ne` for any test space.
* {forward}`TauCeti.PDE.firstDirichletEigenvalue` and
  {forward}`TauCeti.PDE.isDirichletEigenvalue_first`: the least Dirichlet eigenvalue and its
  attainment on a nonempty bounded domain; on the empty domain it is $`0`
  ({forward}`TauCeti.PDE.firstDirichletEigenvalue_eq_zero_of_eq_empty`).
* {forward}`TauCeti.PDE.pos_of_isDirichletEigenvalue` and
  {forward}`TauCeti.PDE.le_of_isDirichletEigenvalue`: every Dirichlet eigenvalue is positive, and at
  least the coercivity constant.
* {forward}`TauCeti.PDE.isLeast_rayleighQuotient_firstDirichletEigenvalue`: the Rayleigh principle,
  that the first Dirichlet eigenvalue is the minimum of $`a(u, u) / \|u\|^2_{L^2(\Omega)}`, with its
  inequality half {forward}`TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le` and its
  reading as the optimal Poincaré constant
  {forward}`TauCeti.PDE.isGreatest_firstDirichletEigenvalue`.
* {forward}`TauCeti.PDE.isDirichletEigenvalue_iff_hasEigenvalue`: the reciprocal correspondence with
  the nonzero eigenvalues of the solution operator.
* {forward}`TauCeti.PDE.finiteDimensional_eigenspace_dirichletSolutionOperator` and
  {forward}`TauCeti.PDE.orthogonalComplement_iSup_eigenspaces_dirichletSolutionOperator_eq_bot`: the
  eigenspaces are finite dimensional and the eigenfunctions span a dense subspace of $`L^2(\Omega)`.
* {forward}`TauCeti.PDE.exists_hilbertBasis_forall_isDirichletEigenvalue`: the Dirichlet
  eigenfunctions form an orthonormal basis of $`L^2(\Omega)`, and the Dirichlet problem is solved in
  it by the eigenfunction expansion.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.le_of_isDirichletEigenvalue_of_subset_ball` and
  {forward}`TauCeti.PDE.le_of_isDirichletEigenvalue_laplacian_of_subset_ball`: the explicit lower
  bound on the Dirichlet spectrum of a domain inside a ball, and its $`-\Delta` case
  $`1/(2(4R^2 + 1)) \le \kappa`.

## References

L. C. Evans, _Partial Differential Equations_, Section 6.5 (eigenvalues and eigenfunctions);
D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
Chapter 8, Section 8.12; H. Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations*, Section 9.8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Bornology MeasureTheory Module.End Set TopologicalSpace
open scoped ENNReal InnerProduct InnerProductSpace

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### The solution operator on $`L^2(\Omega)` -/

/-- *The solution operator of the Dirichlet problem*: the map sending $`f \in L^2(\Omega)` to the
value of the unique weak solution of $`L u = f` in $`\Omega`, $`u = 0` on $`\partial\Omega`. It
inverts the Dirichlet problem, and it is the operator whose spectrum carries the Dirichlet
eigenvalue problem; {forward}`TauCeti.PDE.dirichletSolutionOperator_apply` identifies its value with
the Lax--Milgram solution. -/
def dirichletSolutionOperator
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    Lp ℝ 2 (mu.restrict Omega) →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
  hcoercive.formSolutionOperator W1p0.valueL

/-- The solution operator of the Dirichlet problem is the solution operator of the energy form
along the value inclusion $`H^1_0(\Omega) \to L^2(\Omega)`. -/
theorem dirichletSolutionOperator_def
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    dirichletSolutionOperator hcoeff hcoercive = hcoercive.formSolutionOperator W1p0.valueL :=
  (rfl)

/-- The abstract solution map of the energy form along the value inclusion is the weak solution
of the Dirichlet problem. -/
theorem formSolutionMap_valueL_eq_weakSolutionDirichlet
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    hcoercive.formSolutionMap W1p0.valueL f = weakSolutionDirichlet hcoeff hcoercive f := by
  refine (IsCoercive.eq_formSolutionMap hcoercive W1p0.valueL fun v ↦ ?_).symm
  rw [energyFormH1L0_apply, W1p0.valueL_apply]
  exact (isWeakSolutionDirichlet_iff_inner f _).mp
    (isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoercive f) v

/-- The solution operator returns the value component of the weak solution. -/
@[simp]
theorem dirichletSolutionOperator_apply
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    dirichletSolutionOperator hcoeff hcoercive f =
      W1p.value (weakSolutionDirichlet hcoeff hcoercive f : W1p mu Omega 2) := by
  unfold dirichletSolutionOperator
  rw [IsCoercive.formSolutionOperator_apply,
    formSolutionMap_valueL_eq_weakSolutionDirichlet hcoeff hcoercive f, W1p0.valueL_apply]

/-- *The solution operator is compact on a bounded domain*, by Rellich--Kondrachov. -/
theorem isCompactOperator_dirichletSolutionOperator
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) :
    IsCompactOperator (dirichletSolutionOperator hcoeff hcoercive) :=
  hcoercive.isCompactOperator_formSolutionOperator
    (W1p0.isCompactOperator_valueL (by simp) hOmega)

/-- *The solution operator is self-adjoint for a symmetric energy form.*  With no drift and an
almost everywhere symmetric principal coefficient the symmetry hypothesis is supplied by
{name}`TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`. -/
theorem isSymmetric_dirichletSolutionOperator
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2)) :
    LinearMap.IsSymmetric (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) := by
  unfold dirichletSolutionOperator
  exact hcoercive.isSymmetric_formSolutionOperator
    (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) (energyFormH1L0_comm hcoeff hsymm)

/-- *The solution operator is positive semidefinite*: its quadratic form is the energy of the
solution it produces. -/
theorem inner_dirichletSolutionOperator_self_nonneg
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    0 ≤ ⟪f, dirichletSolutionOperator hcoeff hcoercive f⟫_ℝ :=
  hcoercive.inner_formSolutionOperator_self_nonneg W1p0.valueL f

/-- *The solution operator is injective*: a forcing whose weak solution vanishes is zero,
because the value map $`H^1_0(\Omega) \to L^2(\Omega)` has dense range. -/
theorem dirichletSolutionOperator_injective
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    Function.Injective (dirichletSolutionOperator hcoeff hcoercive) := by
  rw [dirichletSolutionOperator_def]
  exact hcoercive.formSolutionOperator_injective W1p0.denseRange_valueL_two

/-- *On the empty domain the solution operator is zero*, since $`L^2(\emptyset)` is the zero space.
-/
theorem dirichletSolutionOperator_eq_zero_of_eq_empty
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)) = ∅) :
    dirichletSolutionOperator hcoeff hcoercive = 0 := by
  have := subsingleton_Lp_restrict_of_measure_eq_zero (E := ℝ) (p := 2) (μ := mu)
    (s := Omega) (by simp [hOmega])
  exact Subsingleton.elim _ _

/-! ### Dirichlet eigenvalues -/

/-- *A Dirichlet eigenvalue* of the divergence-form operator
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` on $`\Omega`: a real number
$`\kappa` for which the homogeneous Dirichlet problem $`L u = \kappa u` has a nonzero weak solution
$`u \in H^1_0(\Omega)`, that is

$`a(u, v) = \kappa \int_{\Omega} u v` for every $`v \in H^1_0(\Omega)`.

The boundary condition is membership in $`H^1_0(\Omega)`, so no regularity of $`\partial\Omega`
enters, and nothing is assumed about the coefficients here; each theorem below names the hypotheses
it uses. {forward}`TauCeti.PDE.isDirichletEigenvalue_iff_setIntegral` writes the condition out as an
integral identity. -/
def IsDirichletEigenvalue (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
    (kappa : ℝ) : Prop :=
  ∃ u : W1p0 mu Omega 2, u ≠ 0 ∧ ∀ v : W1p0 mu Omega 2,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      kappa * ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ

/-- Unfolding {name}`TauCeti.PDE.IsDirichletEigenvalue`: a nonzero $`u \in H^1_0(\Omega)` with
$`a(u, v) = \kappa \langle u, v\rangle_{L^2(\Omega)}` for every $`v \in H^1_0(\Omega)`. -/
theorem isDirichletEigenvalue_iff (kappa : ℝ) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      ∃ u : W1p0 mu Omega 2, u ≠ 0 ∧ ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          kappa * ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ :=
  Iff.rfl

/-- Being a Dirichlet eigenvalue, written out as the integral identity
$`a(u, v) = \kappa \int_{\Omega} u v`. -/
theorem isDirichletEigenvalue_iff_setIntegral (kappa : ℝ) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      ∃ u : W1p0 mu Omega 2, u ≠ 0 ∧ ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          kappa * ∫ x in Omega, W1p.value (u : W1p mu Omega 2) x *
            W1p.value (v : W1p mu Omega 2) x ∂mu := by
  simp only [IsDirichletEigenvalue, W1p.inner_value_eq_setIntegral]

/-- *Eigenfunctions of distinct eigenvalues are orthogonal*, whatever the test space. For an energy
form without drift and with an almost everywhere symmetric principal coefficient, if
$`u, v \in H^1(\Omega)` satisfy $`a(u, v) = \kappa \langle u, v\rangle_{L^2(\Omega)}` and
$`a(v, u) = \kappa' \langle v, u\rangle_{L^2(\Omega)}` with $`\kappa \ne \kappa'`, then {lean}`u`
and {lean}`v` are orthogonal in $`L^2(\Omega)`. This applies to Dirichlet and Neumann eigenfunctions
alike. -/
theorem W1p.inner_value_eq_zero_of_energyFormH1_eq_of_ne
    (ha : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {u v : W1p mu Omega 2} {kappa kappa' : ℝ} (hne : kappa ≠ kappa')
    (hu : energyFormH1 a 0 c u v = kappa * ⟪W1p.value u, W1p.value v⟫_ℝ)
    (hv : energyFormH1 a 0 c v u = kappa' * ⟪W1p.value v, W1p.value u⟫_ℝ) :
    ⟪W1p.value u, W1p.value v⟫_ℝ = 0 := by
  have key := hu.symm.trans ((energyFormH1_comm_of_isSymm_ae ha _ _).trans hv)
  rw [real_inner_comm (W1p.value u), ← sub_eq_zero, ← sub_mul, mul_eq_zero] at key
  exact key.resolve_left (sub_ne_zero.2 hne)

/-- *Eigenfunctions of distinct eigenvalues are orthogonal.* For an energy form without drift and
with an almost everywhere symmetric principal coefficient, two solutions of the Dirichlet eigenvalue
identity $`a(u, v) = \kappa \langle u, v\rangle_{L^2(\Omega)}` with different $`\kappa` are
orthogonal in $`L^2(\Omega)`. -/
theorem inner_value_eq_zero_of_energyFormH1_eq_of_ne
    (ha : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {u v : W1p0 mu Omega 2} {kappa kappa' : ℝ} (hne : kappa ≠ kappa')
    (hu : ∀ w : W1p0 mu Omega 2, energyFormH1 a 0 c (u : W1p mu Omega 2) (w : W1p mu Omega 2) =
      kappa * ⟪W1p.value (u : W1p mu Omega 2), W1p.value (w : W1p mu Omega 2)⟫_ℝ)
    (hv : ∀ w : W1p0 mu Omega 2, energyFormH1 a 0 c (v : W1p mu Omega 2) (w : W1p mu Omega 2) =
      kappa' * ⟪W1p.value (v : W1p mu Omega 2), W1p.value (w : W1p mu Omega 2)⟫_ℝ) :
    ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ = 0 :=
  W1p.inner_value_eq_zero_of_energyFormH1_eq_of_ne ha hne (hu v) (hv u)

/-- A domain with a Dirichlet eigenvalue is nonempty: on the empty domain the only element of
$`H^1_0(\Omega)` is $`0`. -/
theorem nonempty_of_isDirichletEigenvalue {kappa : ℝ}
    (hkappa : IsDirichletEigenvalue mu Omega a b c kappa) :
    (Omega : Set (EuclideanSpace ℝ ι)).Nonempty := by
  obtain ⟨u, hu, -⟩ := hkappa
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  refine hu (Subtype.ext (W1p.ext_value (Lp.ext ?_)))
  have hbot : ae (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) = ⊥ :=
    ae_eq_bot.2 (by rw [hempty, Measure.restrict_empty])
  rw [hbot]
  exact Filter.eventually_bot

/-- A Dirichlet eigenvalue is exactly a scalar mass shift with a nonzero homogeneous weak
solution. -/
theorem isDirichletEigenvalue_iff_exists_isWeakSolutionDirichletMassShift (kappa : ℝ) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      ∃ u : W1p0 mu Omega 2, u ≠ 0 ∧ IsWeakSolutionDirichletMassShift a b c kappa 0 u := by
  have hzero : ∀ v : W1p0 mu Omega 2,
      (∫ x in Omega, (0 : Lp ℝ 2 (mu.restrict Omega)) x *
        W1p.value (v : W1p mu Omega 2) x ∂mu) = 0 := fun v ↦ by
    rw [← dirichletForcing_apply_eq_setIntegral, dirichletForcing_apply, inner_zero_left]
  simp only [IsDirichletEigenvalue, isWeakSolutionDirichletMassShift_iff, hzero, sub_eq_zero]

/-- A Dirichlet eigenvalue is exactly a constant shift of the mass coefficient for which the
homogeneous Dirichlet equation has a nonzero weak solution. -/
theorem isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (kappa : ℝ) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      ∃ u : W1p0 mu Omega 2, u ≠ 0 ∧
        IsWeakSolutionDirichlet a b (fun x ↦ c x - kappa) 0 u := by
  rw [isDirichletEigenvalue_iff_exists_isWeakSolutionDirichletMassShift]
  simp only [isWeakSolutionDirichletMassShift_iff_isWeakSolutionDirichlet_sub_const hcoeff]

/-- *Every Dirichlet eigenvalue of a coercive form is positive.* Coercivity of the energy form on
$`H^1_0(\Omega)` is the only hypothesis: neither boundedness nor any regularity of $`\Omega` is
needed. -/
theorem pos_of_isDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ}
    (h : IsDirichletEigenvalue mu Omega a b c kappa) : 0 < kappa := by
  obtain ⟨u, hu, heq⟩ := h
  refine hcoercive.pos_of_forall_apply_eq_smul_inner
    (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) hu fun v ↦ ?_
  rw [energyFormH1L0_apply, W1p0.valueL_apply, W1p0.valueL_apply]
  exact heq v

/-- *The Dirichlet spectrum lies above the coercivity constant.* Any diagonal lower bound
$`C\|w\|^2_{H^1} \le a(w, w)` on $`H^1_0(\Omega)` bounds every Dirichlet eigenvalue below by
{lean}`C`. The {lean}`C` available on a bounded domain is a Poincaré constant, so this says that the
first Dirichlet eigenvalue is at least the Poincaré constant. -/
theorem le_of_isDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {kappa : ℝ} (h : IsDirichletEigenvalue mu Omega a b c kappa) : C ≤ kappa := by
  obtain ⟨u, hu, heq⟩ := h
  refine hcoercive.le_of_forall_apply_eq_smul_inner
    (J := W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))
    (fun w ↦ ?_) (fun w ↦ ?_) hu fun v ↦ ?_
  · rw [energyFormH1L0_apply]
    exact hlower w
  · rw [W1p0.valueL_apply]
    exact W1p.norm_value_le (w : W1p mu Omega 2)
  · rw [energyFormH1L0_apply, W1p0.valueL_apply, W1p0.valueL_apply]
    exact heq v

/-- The *first Dirichlet eigenvalue* is the reciprocal of the norm of the Dirichlet solution
operator.  On a nonempty bounded domain with symmetric energy form this value is attained and is
the least Dirichlet eigenvalue; see {forward}`TauCeti.PDE.isDirichletEigenvalue_first` and
{forward}`TauCeti.PDE.firstDirichletEigenvalue_le`. -/
def firstDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) : ℝ :=
  ‖dirichletSolutionOperator hcoeff hcoercive‖⁻¹

/-- The first Dirichlet eigenvalue is the reciprocal of the operator norm of the Dirichlet
solution operator. -/
theorem firstDirichletEigenvalue_def
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    firstDirichletEigenvalue hcoeff hcoercive =
      ‖dirichletSolutionOperator hcoeff hcoercive‖⁻¹ := (rfl)

/-- On the empty domain the first Dirichlet eigenvalue is $`0`, the reciprocal of the norm of the
zero solution operator, and it is not a Dirichlet eigenvalue
({name}`TauCeti.PDE.nonempty_of_isDirichletEigenvalue`). So the positivity and attainment of the
first eigenvalue ({forward}`TauCeti.PDE.firstDirichletEigenvalue_pos`,
{forward}`TauCeti.PDE.isDirichletEigenvalue_first`) need a nonempty domain. -/
theorem firstDirichletEigenvalue_eq_zero_of_eq_empty
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)) = ∅) :
    firstDirichletEigenvalue hcoeff hcoercive = 0 := by
  rw [firstDirichletEigenvalue_def,
    dirichletSolutionOperator_eq_zero_of_eq_empty hcoeff hcoercive hOmega, norm_zero, inv_zero]

/-- *Existence of a Dirichlet eigenvalue.*  On a nonempty bounded domain with a symmetric energy
form, the Dirichlet eigenvalue problem has a nonzero weak solution. -/
theorem exists_isDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    ∃ kappa : ℝ, IsDirichletEigenvalue mu Omega a b c kappa := by
  obtain ⟨kappa, -, u, hu, heq⟩ := hcoercive.exists_ne_zero_forall_apply_eq_smul_inner
    (W1p0.isCompactOperator_valueL (by simp) hOmega) (energyFormH1L0_comm hcoeff hsymm)
    (W1p0.valueL_ne_zero hOmega_nonempty)
  refine ⟨kappa, u, hu, fun v ↦ ?_⟩
  have hv := heq v
  rwa [energyFormH1L0_apply, W1p0.valueL_apply, W1p0.valueL_apply] at hv

/-- *The Dirichlet eigenvalues are the reciprocals of the nonzero eigenvalues of the solution
operator.*  This is the passage that turns the eigenvalue problem for the unbounded operator
$`L` into one for a bounded — and, on a bounded domain, compact — operator on $`L^2(\Omega)`. -/
theorem isDirichletEigenvalue_iff_hasEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ} (hkappa : kappa ≠ 0) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      HasEigenvalue (dirichletSolutionOperator hcoeff hcoercive :
        Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) kappa⁻¹ := by
  unfold dirichletSolutionOperator
  rw [hcoercive.hasEigenvalue_formSolutionOperator_iff W1p0.valueL hkappa]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [energyFormH1L0_apply, W1p0.valueL_apply, W1p0.valueL_apply]

/-- The first Dirichlet eigenvalue is attained on a nonempty bounded domain with symmetric energy
form. -/
theorem isDirichletEigenvalue_first
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsDirichletEigenvalue mu Omega a b c
      (firstDirichletEigenvalue hcoeff hcoercive) := by
  rw [firstDirichletEigenvalue_def]
  unfold dirichletSolutionOperator
  obtain ⟨u, hu, heq⟩ := hcoercive.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner
    (W1p0.isCompactOperator_valueL (by simp) hOmega) (energyFormH1L0_comm hcoeff hsymm)
    (W1p0.valueL_ne_zero hOmega_nonempty)
  refine ⟨u, hu, fun v ↦ ?_⟩
  have hv := heq v
  rwa [energyFormH1L0_apply, W1p0.valueL_apply, W1p0.valueL_apply] at hv

/-- The first Dirichlet eigenvalue is positive. -/
theorem firstDirichletEigenvalue_pos
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    0 < firstDirichletEigenvalue hcoeff hcoercive :=
  pos_of_isDirichletEigenvalue hcoeff hcoercive
    (isDirichletEigenvalue_first hcoeff hcoercive hOmega hsymm hOmega_nonempty)

/-- The first Dirichlet eigenvalue is no greater than any Dirichlet eigenvalue. -/
theorem firstDirichletEigenvalue_le
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ}
    (hkappa : IsDirichletEigenvalue mu Omega a b c kappa) :
    firstDirichletEigenvalue hcoeff hcoercive ≤ kappa := by
  obtain ⟨u, hu, heq⟩ := hkappa
  rw [firstDirichletEigenvalue_def, dirichletSolutionOperator_def]
  exact hcoercive.inv_norm_formSolutionOperator_le W1p0.valueL hu fun v ↦ by
    rw [energyFormH1L0_apply, heq v, W1p0.valueL_apply, W1p0.valueL_apply]

/-- A diagonal lower bound for the energy form bounds the first Dirichlet eigenvalue below. -/
theorem le_firstDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hlower : ∀ w : W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2)) :
    C ≤ firstDirichletEigenvalue hcoeff hcoercive :=
  le_of_isDirichletEigenvalue hcoeff hcoercive hlower
    (isDirichletEigenvalue_first hcoeff hcoercive hOmega hsymm hOmega_nonempty)

/-! ### The Rayleigh principle -/

/-- *The quantity {name}`firstDirichletEigenvalue` is a Poincaré constant for the energy form*:

$`\kappa_1 \|u\|^2_{L^2(\Omega)} \le a(u, u)` for every $`u \in H^1_0(\Omega)`,

and by {forward}`TauCeti.PDE.isGreatest_firstDirichletEigenvalue` it is the largest constant for
which this holds. Neither boundedness nor nonemptiness of $`\Omega` is needed here: only coercivity,
which makes the solution operator exist, and symmetry, which gives the energy form its
Cauchy--Schwarz inequality. -/
theorem firstDirichletEigenvalue_mul_norm_value_sq_le
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (u : W1p0 mu Omega 2) :
    firstDirichletEigenvalue hcoeff hcoercive * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) := by
  rw [firstDirichletEigenvalue_def]
  unfold dirichletSolutionOperator
  have h := hcoercive.inv_norm_formSolutionOperator_mul_norm_apply_sq_le
    (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) (energyFormH1L0_comm hcoeff hsymm) u
  rwa [energyFormH1L0_apply, W1p0.valueL_apply] at h

/-- *The Rayleigh principle for the Dirichlet problem.*  On a nonempty bounded domain with a
symmetric energy form, the first Dirichlet eigenvalue is the _minimum_ of the Rayleigh quotient

$`a(u, u) / \|u\|^2_{L^2(\Omega)}`

over the $`u \in H^1_0(\Omega)` with nonzero $`L^2` value; the minimum is attained at an
eigenfunction. Boundedness of $`\Omega` enters only through the attainment, by way of
Rellich--Kondrachov: the inequality alone is
{name}`TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le`. -/
theorem isLeast_rayleighQuotient_firstDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsLeast {r : ℝ | ∃ u : W1p0 mu Omega 2, W1p.value (u : W1p mu Omega 2) ≠ 0 ∧
        energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) /
          ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 = r}
      (firstDirichletEigenvalue hcoeff hcoercive) := by
  have hset : {r : ℝ | ∃ u : W1p0 mu Omega 2, W1p.value (u : W1p mu Omega 2) ≠ 0 ∧
      energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2) /
        ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 = r} =
      {r : ℝ | ∃ u : W1p0 mu Omega 2, W1p0.valueL u ≠ 0 ∧
        energyFormH1L0 hcoeff u u / ‖W1p0.valueL u‖ ^ 2 = r} := by
    simp only [W1p0.valueL_apply, energyFormH1L0_apply]
  rw [hset, firstDirichletEigenvalue_def]
  unfold dirichletSolutionOperator
  exact hcoercive.isLeast_rayleighQuotient (W1p0.isCompactOperator_valueL (by simp) hOmega)
    (energyFormH1L0_comm hcoeff hsymm) (W1p0.valueL_ne_zero hOmega_nonempty)

/-- *The quantity {name}`firstDirichletEigenvalue` is the optimal Poincaré constant* of the energy
form: it is the greatest $`C` with $`C \|u\|^2_{L^2(\Omega)} \le a(u, u)` for all
$`u \in H^1_0(\Omega)`. This is the Rayleigh principle read as an inequality, and it shows that the
bound {name}`TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le` is optimal. Boundedness of
$`\Omega` is not needed because this optimal-constant characterization does not assert attainment.
-/
theorem isGreatest_firstDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsGreatest {C : ℝ | ∀ u : W1p0 mu Omega 2,
        C * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
          energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2)}
      (firstDirichletEigenvalue hcoeff hcoercive) := by
  have hset : {C : ℝ | ∀ u : W1p0 mu Omega 2,
      C * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
        energyFormH1 a b c (u : W1p mu Omega 2) (u : W1p mu Omega 2)} =
      {C : ℝ | ∀ u : W1p0 mu Omega 2,
        C * ‖W1p0.valueL u‖ ^ 2 ≤ energyFormH1L0 hcoeff u u} := by
    simp only [W1p0.valueL_apply, energyFormH1L0_apply]
  rw [hset, firstDirichletEigenvalue_def]
  unfold dirichletSolutionOperator
  exact hcoercive.isGreatest_inv_norm_formSolutionOperator
    (energyFormH1L0_comm hcoeff hsymm) (W1p0.valueL_ne_zero hOmega_nonempty)

/-- *The eigenspaces of the Dirichlet problem are finite dimensional* on a bounded domain. -/
theorem finiteDimensional_eigenspace_dirichletSolutionOperator
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {nu : ℝ} (hnu : nu ≠ 0) :
    FiniteDimensional ℝ (eigenspace (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) nu) := by
  unfold dirichletSolutionOperator
  exact hcoercive.finiteDimensional_eigenspace_formSolutionOperator
    (W1p0.isCompactOperator_valueL (by simp) hOmega) hnu

/-- *The spectral theorem for the Dirichlet problem*: on a bounded domain and for a symmetric
energy form, the eigenvectors of the solution operator span a dense subspace of $`L^2(\Omega)`. -/
theorem orthogonalComplement_iSup_eigenspaces_dirichletSolutionOperator_eq_bot
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2)) :
    (⨆ nu : ℝ, eigenspace (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) nu)ᗮ = ⊥ := by
  unfold dirichletSolutionOperator
  exact hcoercive.orthogonalComplement_iSup_eigenspaces_formSolutionOperator_eq_bot
    (W1p0.isCompactOperator_valueL (by simp) hOmega) (energyFormH1L0_comm hcoeff hsymm)

/-- *The Dirichlet eigenfunctions span a dense subspace of $`L^2(\Omega)`.* The value map
$`H^1_0(\Omega) \to L^2(\Omega)` has dense range, so the eigenvalue $`0` of the solution operator is
absent and the eigenspaces at nonzero eigenvalues already have trivial orthogonal complement. -/
theorem orthogonalComplement_iSup_eigenspaces_ne_zero_dirichletSolutionOperator_eq_bot
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2)) :
    (⨆ nu : ℝ, ⨆ _ : nu ≠ 0, eigenspace (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) nu)ᗮ = ⊥ := by
  unfold dirichletSolutionOperator
  exact hcoercive.orthogonalComplement_iSup_eigenspaces_ne_zero_formSolutionOperator_eq_bot
    (W1p0.isCompactOperator_valueL (by simp) hOmega)
    (hcoercive.eigenspace_formSolutionOperator_zero_eq_bot W1p0.denseRange_valueL_two)
    (energyFormH1L0_comm hcoeff hsymm)

/-- *The Dirichlet eigenfunctions form an orthonormal basis of $`L^2(\Omega)`.* On a bounded domain
and for a symmetric energy form, $`L^2(\Omega)` has an orthonormal basis whose vectors are the
values of weak solutions $`u \in H^1_0(\Omega)` of $`L u = \kappa u` at positive Dirichlet
eigenvalues $`\kappa`, and the $`L^2(\Omega)` value of the weak solution to the Dirichlet problem
has the eigenfunction expansion
$`\operatorname{value}(u) = \sum \kappa^{-1} \langle e_k, f\rangle e_k`. No regularity of
$`\partial\Omega` enters, and $`L^2(\Omega)` is not assumed separable, so the basis is indexed by a
set of functions as in {name}`exists_hilbertBasis`. -/
theorem exists_hilbertBasis_forall_isDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2)) :
    ∃ (s : Set (Lp ℝ 2 (mu.restrict Omega)))
      (basis : HilbertBasis s ℝ (Lp ℝ 2 (mu.restrict Omega))) (kappa : s → ℝ)
      (u : s → W1p0 mu Omega 2),
      ⇑basis = ((↑) : s → Lp ℝ 2 (mu.restrict Omega)) ∧ (∀ f : s, 0 < kappa f) ∧
      (∀ f : s, IsDirichletEigenvalue mu Omega a b c (kappa f)) ∧
      (∀ f : s, W1p.value (u f : W1p mu Omega 2) = (f : Lp ℝ 2 (mu.restrict Omega))) ∧
      (∀ (f : s) (v : W1p0 mu Omega 2),
        energyFormH1 a b c (u f : W1p mu Omega 2) (v : W1p mu Omega 2) =
          kappa f * ⟪W1p.value (u f : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      ∀ f : Lp ℝ 2 (mu.restrict Omega),
        HasSum (fun g : s ↦ (kappa g)⁻¹ • basis.repr f g • basis g)
          (dirichletSolutionOperator hcoeff hcoercive f) := by
  obtain ⟨s, basis, kappa, u, hbasis, hpos, hune, hvalue, heq, hsum⟩ :=
    hcoercive.exists_hilbertBasis_forall_apply_eq_smul_inner
      (W1p0.isCompactOperator_valueL (by simp) hOmega) W1p0.denseRange_valueL_two
      (energyFormH1L0_comm hcoeff hsymm)
  have heq' : ∀ (f : s) (v : W1p0 mu Omega 2),
      energyFormH1 a b c (u f : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa f * ⟪W1p.value (u f : W1p mu Omega 2),
          W1p.value (v : W1p mu Omega 2)⟫_ℝ := fun f v ↦ by
    simpa only [energyFormH1L0_apply, W1p0.valueL_apply] using heq f v
  refine ⟨s, basis, kappa, u, hbasis, hpos, fun f ↦ ⟨u f, hune f, heq' f⟩,
    fun f ↦ ?_, heq', ?_⟩
  · simpa only [W1p0.valueL_apply] using hvalue f
  · unfold dirichletSolutionOperator
    exact hsum

/-- *The Fredholm alternative in eigenvalue language.* On a bounded domain, if $`\kappa` is not a
Dirichlet eigenvalue then $`L u - \kappa u = f` in $`\Omega`, $`u = 0` on $`\partial\Omega`, has
exactly one weak solution for every $`f \in L^2(\Omega)`. -/
theorem existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {kappa : ℝ}
    (hkappa : ¬ IsDirichletEigenvalue mu Omega a b c kappa) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, IsWeakSolutionDirichlet a b (fun x ↦ c x - kappa) f u := by
  rcases fredholmAlternative_isWeakSolutionDirichlet_sub_const hcoeff hcoercive hOmega kappa with
    hker | hsolve
  · exact (hkappa
      ((isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const hcoeff kappa).mpr
        hker)).elim
  · exact hsolve f

end Domain

/-! ### The Dirichlet spectrum of a domain inside a ball -/

section Euclidean

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam beta gamma : ℝ}

namespace UniformlyEllipticOn

/-- *A lower bound for the Dirichlet spectrum of a domain inside a ball.* For
$`\Omega \subseteq B(z, R) \subseteq \mathbb{R}^{n+1}` with a uniformly elliptic principal part, a
drift bounded by $`\beta`, a bounded nonnegative mass coefficient and the smallness condition
$`2\beta R < \lambda`, every Dirichlet eigenvalue satisfies

$`(\lambda^2 - 4\beta^2R^2)/(2\lambda(4R^2 + 1)) \le \kappa`.

The constant is the Poincaré constant of the ball, which is positive under the smallness
condition, so in particular the Dirichlet spectrum is bounded away from $`0`. -/
theorem le_of_isDirichletEigenvalue_of_subset_ball
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam) {kappa : ℝ}
    (hkappa : IsDirichletEigenvalue volume Omega a b c kappa) :
    (lam ^ 2 - beta ^ 2 * (2 * R) ^ 2) / (2 * lam * ((2 * R) ^ 2 + 1)) ≤ kappa := by
  obtain ⟨x, hx⟩ := nonempty_of_isDirichletEigenvalue hkappa
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x hx)
  have hR : 0 ≤ R := (Metric.mem_ball.1 (hball hx)).le.trans' dist_nonneg
  have hcoeff := memLp_energyIntegrand_of_bounds h.upper_nonneg ha hb hc
    (fun _x hx eta xi ↦ h.upper_bound hx eta xi) hb_bound hc_bound
  exact le_of_isDirichletEigenvalue hcoeff
    (isCoercive_energyFormH1L0 hcoeff
      (energyFormH1_poincare_constant_pos hbeta (by linarith) hsmall)
      (fun w ↦ mul_norm_sq_le_energyFormH1_self_of_subset_ball h ha hb hc hb_bound hc_bound
        hc_nonneg hball w.property))
    (fun w ↦ mul_norm_sq_le_energyFormH1_self_of_subset_ball h ha hb hc hb_bound hc_bound
      hc_nonneg hball w.property)
    hkappa

end UniformlyEllipticOn

/-- *The Dirichlet spectrum of $`-\Delta` on a domain inside a ball.* For
$`\Omega \subseteq B(z, R) \subseteq \mathbb{R}^{n+1}`, every $`\kappa` for which
$`-\Delta u = \kappa u` in $`\Omega`, $`u = 0` on $`\partial\Omega`, has a nonzero weak solution
satisfies $`1/(2(4R^2 + 1)) \le \kappa`; in particular the first Dirichlet eigenvalue of $`-\Delta`
is positive. The bound is the Poincaré constant of the ball, not the sharp eigenvalue. -/
theorem le_of_isDirichletEigenvalue_laplacian_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R) {kappa : ℝ}
    (hkappa : IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 kappa) :
    1 / (2 * ((2 * R) ^ 2 + 1)) ≤ kappa := by
  have key := UniformlyEllipticOn.le_of_isDirichletEigenvalue_of_subset_ball
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hball (by simp) hkappa
  simpa using key

/-- *Every Dirichlet eigenvalue of $`-\Delta` is positive* on a domain inside a ball. -/
theorem pos_of_isDirichletEigenvalue_laplacian_of_subset_ball
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R) {kappa : ℝ}
    (hkappa : IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 kappa) :
    0 < kappa :=
  lt_of_lt_of_le (by positivity)
    (le_of_isDirichletEigenvalue_laplacian_of_subset_ball hball hkappa)

end Euclidean

end PDE

end TauCeti
