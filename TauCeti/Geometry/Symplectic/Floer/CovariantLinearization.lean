/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.TimeDependentFlow
public import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Difference
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Frame
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Intrinsic map variation of the Floer equation

For a torsion-free connection on the target, differentiate the inhomogeneous Floer operator
$`F(u) = u_s - X_{Ks} + J(u)(u_t - X_{Kt})` along a family of maps. Its covariant derivative is

$`D_u \xi = \nabla_s \xi - \nabla_\xi X_{Ks} + (\nabla_\xi J)(u_t - X_{Kt}) + J(\nabla_t \xi - \nabla_\xi X_{Kt})`.

All vectors live in the actual tangent fibre of the target. The derivative of $`J` is the
induced Hom connection, not the ordinary derivative of a matrix in a chosen chart. The
variation field is the actual parameter velocity of the family, and the interchange of
parameter and domain derivatives follows from torsion-freeness and joint $`C^2` regularity.
Domain-dependent coefficients are allowed; coefficients are held fixed during this map
variation. No Floer equation, compatibility of the connection with $`J`, or metric is required.
This is a pointwise formula, not a Sobolev or Fredholm assertion. The bundle differentiability
result also allows arbitrary parameter-dependent coefficients, with regularity required only
of their pullbacks along the map family.

The linearization at $`z` depends only on the germ of the field at $`z`
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_congr_of_eventuallyEq)}`floerLinearization_congr_of_eventuallyEq`).
It is a first-order operator with the symbol of $`\partial_s + J \partial_t`: for a scalar function
$`f`, $`D_u (f \xi) = f D_u \xi + (\partial_s f) \xi + (\partial_t f) J \xi`
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_fun_smul)}`floerLinearization_fun_smul`).
Read in a frame $`\Phi` along $`u`, that is, on fields $`\Phi \zeta` with coefficients $`\zeta` in
the model fibre, it is a real Cauchy–Riemann operator:

$`D_u (\Phi \zeta) = D_u (\Phi \zeta(z)) + \Phi (\partial_s \zeta) + J \Phi (\partial_t \zeta)`

at $`z`, where the first term, the operator applied to the frame with coefficients frozen at $`z`,
is the zeroth-order term
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_apply_apply)}`floerLinearization_apply_apply`).
This is the form in which the linearized operator along a map into a manifold becomes an operator
$`\partial_s + J' \partial_t + S` on maps into a vector space.

At a solution of the Floer equation the linearization does not depend on the connection. Two
torsion-free connections with difference tensor $`\Delta` give linearizations differing by
$`\Delta(\xi, F(u))`
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_sub_floerLinearization)}`floerLinearization_sub_floerLinearization`),
so they agree wherever $`F(u)` vanishes
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_eq_of_floerOperator_eq_zero)}`floerLinearization_eq_of_floerOperator_eq_zero`).
There, on the velocity of a map family, the linearization is the ordinary derivative of the Floer
operator of the family read in the tangent trivialization at $`u(z)`
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero)}`floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero`).
So the linearized operator at a solution, whose surjectivity is the regularity condition for moduli
spaces of Floer solutions, is determined by the solution and the Floer data alone.

The nonlinear operator is written with partial curve velocities, so its definition does not depend
on any choice of connection. For a differentiable map,
{forward (full := TauCeti.SmoothTwoForm.floerOperator_eq)}`floerOperator_eq` identifies it with the
coordinate expression of the intrinsic perturbed derivative $`du - X_K`.

At the stationary cylinder $`u(s, t) = \varphi_{s_0, t}(x)` over a trajectory of the time-dependent
Hamiltonian flow $`\varphi` of $`G`, with $`Ks = 0` and $`Kt = G_t`, the linearization at each point
$`(s, t)` of the strip where the trajectory is defined at time $`t` is the operator
$`\xi \mapsto \nabla_s \xi + J(\nabla_t \xi - \nabla_\xi X_{G_t})` on fields along $`u`: the
$`\nabla J` term multiplies $`u_t - X_{G_t}(u)`, which vanishes along a trajectory
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_timeDependentFlowOf)}`floerLinearization_timeDependentFlowOf`).
This operator is invariant under translation in $`s` when $`J` is independent of $`s`. The covariant
variational equation $`\nabla_t (d\varphi_{s_0, t} v) = \nabla_{d\varphi_{s_0, t} v} X_{G_t}` of the
flow ({name}`CovariantDerivative.alongCurve_mfderiv_timeDependentFlowOf`) therefore says that the
$`s`-independent field $`\xi(s, t) = d\varphi_{s_0, t} v` lies in its kernel at every point of that
strip, for every $`v \in T_x M`, every family $`J` and every torsion-free connection
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_eq_zero)}`floerLinearization_mfderiv_timeDependentFlowOf_eq_zero`).
None of this assumes periodicity.

When the Hamiltonian vector field $`X_{G_t}` is $`1`-periodic in $`t` and the trajectory is a
$`1`-periodic orbit, that is, $`x` is a fixed point of the time-one map $`\varphi_{s_0, s_0 + 1}`
lying in its flow domain, the trajectory is defined for all time, so the strip is all of
$`\mathbb{R}^2`, and the operator descends to the cylinder $`\mathbb{R} \times S^1` when $`J` is
also $`1`-periodic in $`t`. Then $`\xi` is $`1`-periodic in $`t` when $`v` is fixed by the
derivative of the time-one map ({name}`TauCeti.mfderiv_timeDependentFlowOf_add_period_apply_of_eq`),
and it vanishes nowhere when $`v \ne 0`. So a degenerate orbit gives a nowhere-vanishing $`C^1`
kernel field on $`\mathbb{R}^2` which is independent of $`s` and $`1`-periodic in $`t`
({forward (full := TauCeti.SmoothTwoForm.exists_ne_zero_floerLinearization_eq_zero_of_not_isNondegenerateFixedPt)}`exists_ne_zero_floerLinearization_eq_zero_of_not_isNondegenerateFixedPt`),
the same field for every family $`J` and every torsion-free connection.

Conversely, in the frame $`\Phi(s, t) = d\varphi_{s_0, t}(x)` of the linearized flow the
linearization at the stationary cylinder has no zeroth-order term,
$`D_u (\Phi \zeta) = \Phi (\partial_s \zeta) + J \Phi (\partial_t \zeta)`
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_apply)}`floerLinearization_mfderiv_timeDependentFlowOf_apply`).
So when $`J` has injective values, the coefficients of an $`s`-independent kernel field are
constant, and its periodicity makes their value a fixed vector of the derivative of the time-one
map. At a nondegenerate orbit such a field therefore vanishes
({forward (full := TauCeti.SmoothTwoForm.eq_zero_of_floerLinearization_eq_zero_of_isNondegenerateFixedPt)}`eq_zero_of_floerLinearization_eq_zero_of_isNondegenerateFixedPt`),
and the orbit is nondegenerate exactly when the linearization at its stationary cylinder has no
nonzero $`s`-independent, $`1`-periodic $`C^1` kernel field
({forward (full := TauCeti.SmoothTwoForm.isNondegenerateFixedPt_iff_forall_eq_zero_of_floerLinearization_eq_zero)}`isNondegenerateFixedPt_iff_forall_eq_zero_of_floerLinearization_eq_zero`).
This is the manifold counterpart of the vector-space criterion
{name (scope := "TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator")}`TauCeti.SymplecticForm.isNondegenerateFixedPt_iff_forall_eq_zero_of_asymptoticOperator_eq_zero`,
where
{name (scope := "TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator")}`TauCeti.SymplecticForm.floerLinearization_eq_stationaryCylinderOperator`
identifies the linearization at a stationary cylinder with the asymptotic operator.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Sections 3.1 and 8.1 (linearization and Hamiltonian perturbations).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the linearized operator at a stationary solution and
  nondegenerate periodic orbits).
-/

public noncomputable section

open Bundle CovariantDerivative
open TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The intrinsic Floer operator $`u_s - X_{Ks} + J(u)(u_t - X_{Kt})`, with partial derivatives
expressed as velocities of the two coordinate curves. -/
def floerOperator (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ) : TangentSpace I (u z) :=
  curveVelocity I (fun s ↦ u (s, z.2)) z.1 - ω.hamiltonianVectorField (Ks z) (u z) +
    J z (u z) (curveVelocity I (fun t ↦ u (z.1, t)) z.2 -
      ω.hamiltonianVectorField (Kt z) (u z))

/-- The partial-velocity expression for the intrinsic Floer operator. -/
theorem floerOperator_def (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    ω.floerOperator J Ks Kt u z =
      curveVelocity I (fun s ↦ u (s, z.2)) z.1 - ω.hamiltonianVectorField (Ks z) (u z) +
        J z (u z) (curveVelocity I (fun t ↦ u (z.1, t)) z.2 -
          ω.hamiltonianVectorField (Kt z) (u z)) := (rfl)

/-- For a differentiable map the Floer operator is $`du - X_K` on the real coordinate
vector plus {lean}`J` applied to $`du - X_K` on the imaginary coordinate vector. -/
theorem floerOperator_eq (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) :
    ω.floerOperator J Ks Kt u z =
      ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal +
        J z (u z) (ω.perturbedMFDeriv Ks Kt u z stdComplexLineImag) := by
  have hu' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
      (fun p : ℝ × ℝ ↦ u (p.1, p.2)) (z.1, z.2) := by
    simpa only [Prod.mk.eta] using hu
  rw [floerOperator_def, perturbedMFDeriv_apply_stdComplexLineReal,
    perturbedMFDeriv_apply_stdComplexLineImag,
    curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t)) hu',
    curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t)) hu']
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- *The {lean}`J`-direction derivative of the Floer operator.* Along the line $`J + q Y` of
domain-dependent endomorphism fields, the intrinsic Floer operator is affine in {lean}`q`, with
derivative $`Y(u)(\partial_t u - X_{Kt})` in the tangent fibre at {lean}`u z`. -/
theorem hasDerivAt_floerOperator_add_smul (ω : SmoothTwoForm I M)
    (J Y : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ) (q : ℝ) :
    HasDerivAt (fun q : ℝ ↦ (ω.floerOperator (fun w x ↦ J w x + q • Y w x) Ks Kt u z : E))
      (Y z (u z) (curveVelocity I (fun t ↦ u (z.1, t)) z.2 -
        ω.hamiltonianVectorField (Kt z) (u z)) : E) q := by
  set ξ := curveVelocity I (fun t ↦ u (z.1, t)) z.2 - ω.hamiltonianVectorField (Kt z) (u z)
  have h (q : ℝ) : ω.floerOperator (fun w x ↦ J w x + q • Y w x) Ks Kt u z =
      ω.floerOperator J Ks Kt u z + q • Y z (u z) ξ := by
    simp only [floerOperator_def, _root_.add_apply, _root_.smul_apply, ξ]
    abel
  have hd := ((hasDerivAt_id q).smul_const (F := E) (Y z (u z) ξ : E)).const_add (F := E)
    (ω.floerOperator J Ks Kt u z : E)
  exact (hd.congr_deriv (one_smul ℝ (Y z (u z) ξ : E))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ h q)

variable [FiniteDimensional ℝ E]

/-- For almost complex coefficients, the zero equation is complex linearity of $`du - X_K`. -/
theorem floerOperator_eq_zero_iff (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x))
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) :
    ω.floerOperator (fun w x ↦ (J w x).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0 ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap := by
  rw [floerOperator_eq ω _ Ks Kt hu, ω.isComplexLinearMap_perturbedMFDeriv_iff]
  simp only [perturbedMFDeriv_apply_stdComplexLineReal,
    perturbedMFDeriv_apply_stdComplexLineImag, LinearMap.coe_toContinuousLinearMap']

/-- The map-direction linearization formula for a torsion-free target connection and fixed
domain-dependent coefficients. The $`\nabla J` term uses the induced endomorphism connection.
{forward}`alongCurve_floerOperator` gives its derivative interpretation under torsion-freeness. -/
def floerLinearization (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)
    (ξ : ∀ z, TangentSpace I (u z)) (z : ℝ × ℝ) : TangentSpace I (u z) :=
  alongCurve cov (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) z.1 -
      cov (ω.hamiltonianVectorField (Ks z)) (u z) (ξ z) +
    cov.hom cov (J z) (u z) (ξ z)
      (curveVelocity I (fun t ↦ u (z.1, t)) z.2 - ω.hamiltonianVectorField (Kt z) (u z)) +
    J z (u z) (alongCurve cov (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) z.2 -
      cov (ω.hamiltonianVectorField (Kt z)) (u z) (ξ z))

/-- The full covariant formula for the map-direction linearization. -/
theorem floerLinearization_def (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)
    (ξ : ∀ z, TangentSpace I (u z)) (z : ℝ × ℝ) :
    ω.floerLinearization cov J Ks Kt u ξ z =
      alongCurve cov (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) z.1 -
          cov (ω.hamiltonianVectorField (Ks z)) (u z) (ξ z) +
        cov.hom cov (J z) (u z) (ξ z)
          (curveVelocity I (fun t ↦ u (z.1, t)) z.2 - ω.hamiltonianVectorField (Kt z) (u z)) +
        J z (u z) (alongCurve cov (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) z.2 -
          cov (ω.hamiltonianVectorField (Kt z)) (u z) (ξ z)) := (rfl)

section Algebra

variable (ω : SmoothTwoForm I M)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
  (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)
  (ξ η : ∀ z, TangentSpace I (u z)) (z : ℝ × ℝ)

/-- The intrinsic linearization sends the zero direction to zero. -/
@[simp]
theorem floerLinearization_zero : ω.floerLinearization cov J Ks Kt u 0 z = 0 := by
  simp [floerLinearization_def]

variable {ξ η z} in
/-- The intrinsic linearization at {lean}`z` depends only on the germ of the direction at {lean}`z`.
-/
theorem floerLinearization_congr_of_eventuallyEq (h : ∀ᶠ w in 𝓝 z, ξ w = η w) :
    ω.floerLinearization cov J Ks Kt u ξ z = ω.floerLinearization cov J Ks Kt u η z := by
  have hs : Filter.Tendsto (fun s : ℝ ↦ (s, z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  have ht : Filter.Tendsto (fun t : ℝ ↦ (z.1, t)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  simp only [floerLinearization_def, h.self_of_nhds,
    alongCurve_congr cov (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) (hs.eventually h),
    alongCurve_congr cov (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) (ht.eventually h)]

/-- The intrinsic linearization commutes with constant real scaling. -/
@[simp]
theorem floerLinearization_smul (c : ℝ) :
    ω.floerLinearization cov J Ks Kt u (c • ξ) z =
      c • ω.floerLinearization cov J Ks Kt u ξ z := by
  simp only [floerLinearization_def, Pi.smul_apply, alongCurve_const_smul, map_smul,
    smul_apply, smul_sub, smul_add, map_sub]

/-- The intrinsic linearization is additive on directions differentiable along the two
coordinate curves. -/
theorem floerLinearization_add
    (hξs : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) (u z)) z.1)
    (hηs : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ η (s, z.2)) (u z)) z.1)
    (hξt : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) (u z)) z.2)
    (hηt : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ η (z.1, t)) (u z)) z.2) :
    ω.floerLinearization cov J Ks Kt u (ξ + η) z =
      ω.floerLinearization cov J Ks Kt u ξ z + ω.floerLinearization cov J Ks Kt u η z := by
  simp only [floerLinearization_def, Pi.add_apply,
    alongCurve_add cov _ _ _ hξs hηs, alongCurve_add cov _ _ _ hξt hηt,
    map_add, add_apply, map_sub]
  abel

/-- *The scalar Leibniz rule for the linearization.* For a function {lean}`f` on the domain and a
field {lean}`ξ` along {lean}`u`, both differentiable along the two coordinate curves through
{lean}`z` ({lean}`ξ` through its coordinate readings),

$`D_u (f \xi) = f D_u \xi + (\partial_s f) \xi + (\partial_t f) J \xi`.

So the linearized operator is a first-order operator whose symbol is that of
$`\partial_s + J \partial_t`. -/
theorem floerLinearization_fun_smul {f : ℝ × ℝ → ℝ}
    (hfs : DifferentiableAt ℝ (fun s ↦ f (s, z.2)) z.1)
    (hft : DifferentiableAt ℝ (fun t ↦ f (z.1, t)) z.2)
    (hξs : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) (u z)) z.1)
    (hξt : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) (u z)) z.2) :
    ω.floerLinearization cov J Ks Kt u (fun w ↦ f w • ξ w) z =
      f z • ω.floerLinearization cov J Ks Kt u ξ z + deriv (fun s ↦ f (s, z.2)) z.1 • ξ z +
        deriv (fun t ↦ f (z.1, t)) z.2 • J z (u z) (ξ z) := by
  obtain ⟨s, t⟩ := z
  dsimp only at *
  simp only [floerLinearization_def, alongCurve_smul cov _ _ _ hfs hξs,
    alongCurve_smul cov _ _ _ hft hξt, map_add, map_sub, map_smul, smul_apply]
  module

/-- *The linearization in a frame along the map.* Let $`\Phi w` be linear maps from the model fibre
{lean}`E` to the tangent spaces along {lean}`u`, such as a frame of $`u^* TM`, and let {lean}`ζ` be
a map into {lean}`E`, both differentiable along the two coordinate curves through {lean}`z`. The
linearized operator applied to the field {lean}`fun w ↦ Φ w (ζ w)` is

$`D_u (\Phi \zeta) = D_u (\Phi \zeta(z)) + \Phi (\partial_s \zeta) + J \Phi (\partial_t \zeta)`

at {lean}`z`, where $`D_u (\Phi \zeta(z))` is the operator applied to the field
{lean}`fun w ↦ Φ w (ζ z)` whose coefficient is frozen at its value at {lean}`z`; for frames with
differentiable coordinate readings it is linear in {lean}`ζ z` ({name}`floerLinearization_add`,
{name}`floerLinearization_smul`). So read in the frame {lean}`Φ` the linearized operator is a real
Cauchy–Riemann operator $`\partial_s + J' \partial_t + S`, with $`J' = \Phi^{-1} J \Phi` and
zeroth-order term $`S \zeta(z) = \Phi^{-1} D_u (\Phi \zeta(z))`. -/
theorem floerLinearization_apply_apply (Φ : ∀ w, E →L[ℝ] TangentSpace I (u w)) {ζ : ℝ × ℝ → E}
    (hΦs : ∀ v, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ Φ (s, z.2) v) (u z)) z.1)
    (hΦt : ∀ v, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ Φ (z.1, t) v) (u z)) z.2)
    (hζs : DifferentiableAt ℝ (fun s ↦ ζ (s, z.2)) z.1)
    (hζt : DifferentiableAt ℝ (fun t ↦ ζ (z.1, t)) z.2) :
    ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w (ζ w)) z =
      ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w (ζ z)) z +
        Φ z (deriv (fun s ↦ ζ (s, z.2)) z.1) +
          J z (u z) (Φ z (deriv (fun t ↦ ζ (z.1, t)) z.2)) := by
  obtain ⟨s, t⟩ := z
  dsimp only at *
  simp only [floerLinearization_def,
    alongCurve_apply_apply cov _ (fun r ↦ Φ (r, t)) (fun r ↦ ζ (r, t)) hΦs hζs,
    alongCurve_apply_apply cov _ (fun r ↦ Φ (s, r)) (fun r ↦ ζ (s, r)) hΦt hζt, map_add, map_sub]
  abel

end Algebra

omit [FiniteDimensional ℝ E] in
/-- For a jointly $`C^2` map family and arbitrary parameter-dependent coefficients, the Floer
operator is differentiable into the tangent bundle whenever the endomorphisms and Hamiltonian
vector fields pulled back along the parameter curve are differentiable there. No ambient
regularity of the coefficient fields or connection is required. -/
theorem mdifferentiableAt_floerOperator_family (ω : SmoothTwoForm I M)
    (J : ℝ → ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ → ℝ × ℝ → M → ℝ) {u : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (Function.uncurry u) (q, z))
    (hJ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun a ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u a z) (J a z (u a z))) q)
    (hKs : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun a ↦ TotalSpace.mk' E (u a z) (ω.hamiltonianVectorField (Ks a z) (u a z))) q)
    (hKt : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun a ↦ TotalSpace.mk' E (u a z) (ω.hamiltonianVectorField (Kt a z) (u a z))) q) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun a ↦ TotalSpace.mk' E (u a z) (ω.floerOperator (J a) (Ks a) (Kt a) (u a) z)) q := by
  have hγ := ((mdifferentiableAt_totalSpace_iff _ _).1 hKt).1
  have hVs := (hu.contMDiffAt_prod_fst_slice.contMDiffAt_curveVelocity_snd_slice
    (f := fun a s ↦ u a (s, z.2)) (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hVt := (hu.contMDiffAt_prod_snd_slice.contMDiffAt_curveVelocity_snd_slice
    (f := fun a t ↦ u a (z.1, t)) (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hΔs := hVs.sub_sectionAlong hKs
  have hΔt := hVt.sub_sectionAlong hKt
  have hJΔt := hJ.clm_bundle_apply hΔt
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (u q z)
  apply (differentiableAt_sectionCoord_iff _ _ hγ hbase).1
  simpa only [floerOperator_def, sectionCoord_fun_add] using!
    (differentiableAt_sectionCoord _ _ hΔs hbase).add
      (differentiableAt_sectionCoord _ _ hJΔt hbase)

omit [FiniteDimensional ℝ E] in
/-- For a jointly $`C^2` map family, if {lean}`J z` and the Hamiltonian vector fields of
{lean}`Ks z` and {lean}`Kt z` are differentiable at {lean}`u q z`, the fixed-coefficient Floer
operator is differentiable as a map into the tangent bundle along the parameter curve. -/
theorem mdifferentiableAt_floerOperator (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (Function.uncurry u) (q, z))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u q z))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u q z))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u q z)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun a ↦ TotalSpace.mk' E (u a z) (ω.floerOperator J Ks Kt (u a) z)) q := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun a ↦ u a z) q := (hu.comp q
    (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left z)).contMDiffAt).mdifferentiableAt
      (by norm_num)
  exact ω.mdifferentiableAt_floerOperator_family (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt)
    hu (hJ.comp q hγ) (hKs.comp q hγ) (hKt.comp q hγ)

/-- *Intrinsic first variation of the Floer operator.* For a jointly $`C^2` map family and a
torsion-free target connection, the covariant parameter derivative of the nonlinear operator
is its map-direction linearization on the actual parameter velocity. Only differentiability
of the coefficient fields at the image point is needed. -/
theorem alongCurve_floerOperator (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (Function.uncurry u) (q, z))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u q z))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u q z))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u q z)) :
    alongCurve cov (fun a ↦ u a z) (fun a ↦ ω.floerOperator J Ks Kt (u a) z) q =
      ω.floerLinearization cov J Ks Kt (u q)
        (fun w ↦ curveVelocity I (fun a ↦ u a w) q) z := by
  let γ := fun a ↦ u a z
  let Vs := fun a ↦ curveVelocity I (fun s ↦ u a (s, z.2)) z.1
  let Vt := fun a ↦ curveVelocity I (fun t ↦ u a (z.1, t)) z.2
  have hs := hu.contMDiffAt_prod_fst_slice
  have ht := hu.contMDiffAt_prod_snd_slice
  have hVs' := (hs.contMDiffAt_curveVelocity_snd_slice (f := fun a s ↦ u a (s, z.2))
    (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hVt' := (ht.contMDiffAt_curveVelocity_snd_slice (f := fun a t ↦ u a (z.1, t))
    (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hγ := ((mdifferentiableAt_totalSpace_iff _ _).1 hVt').1
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (u q z)
  have hVs := differentiableAt_sectionCoord γ Vs hVs' hbase
  have hVt := differentiableAt_sectionCoord γ Vt hVt' hbase
  have hXs := hKs.comp q hγ
  have hXt := hKt.comp q hγ
  have hΔs := hVs'.sub_sectionAlong hXs
  have hΔt := hVt'.sub_sectionAlong hXt
  have hJΔt := (hJ.comp q hγ).clm_bundle_apply hΔt
  simp_rw [floerOperator_def]
  rw [alongCurve_add cov γ _ _
    (differentiableAt_sectionCoord _ _ hΔs hbase)
    (differentiableAt_sectionCoord _ _ hJΔt hbase),
    alongCurve_clm_apply cov γ _ (J z) hJ hΔt,
    alongCurve_sub cov γ Vs _ hVs (differentiableAt_sectionCoord _ _ hXs hbase),
    alongCurve_sub cov γ Vt _ hVt (differentiableAt_sectionCoord _ _ hXt hbase),
    alongCurve_pullback cov γ _ (hasMFDerivAt_curveVelocity hγ) hKs,
    alongCurve_pullback cov γ _ (hasMFDerivAt_curveVelocity hγ) hKt]
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hscomm := alongCurve_curveVelocity_comm cov htor (f := fun a s ↦ u a (s, z.2))
    (by simpa only [minSmoothness_of_isRCLikeNormedField] using hs)
  have htcomm := alongCurve_curveVelocity_comm cov htor (f := fun a t ↦ u a (z.1, t))
    (by simpa only [minSmoothness_of_isRCLikeNormedField] using ht)
  rw [← hscomm, ← htcomm, floerLinearization_def]
  abel

/-- *Changing the connection in the linearized Floer operator.* For two torsion-free target
connections $`\nabla` and $`\nabla'` with difference tensor $`\Delta` =
{name}`CovariantDerivative.difference` applied to $`\nabla` and $`\nabla'`, the two intrinsic
linearizations at a map {lean}`u` differ at {lean}`z` by $`\Delta` applied to the direction and to
the value of the Floer operator there:

$`D_u \xi - D'_u \xi = \Delta(\xi, F(u))`.

The direction {lean}`ξ` is arbitrary, the map need only be differentiable along the two coordinate
lines through {lean}`z`, and the coefficient fields need only be differentiable at {lean}`u z`. -/
theorem floerLinearization_sub_floerLinearization (ω : SmoothTwoForm I M)
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (htor : cov.IsTorsionFree) (htor' : cov'.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M} (ξ : ∀ z, TangentSpace I (u z)) {z : ℝ × ℝ}
    (hus : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ u (s, z.2)) z.1)
    (hut : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ u (z.1, t)) z.2)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u z))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u z)) :
    ω.floerLinearization cov J Ks Kt u ξ z - ω.floerLinearization cov' J Ks Kt u ξ z =
      cov.difference cov' (u z) (ξ z) (ω.floerOperator J Ks Kt u z) := by
  have hc := htor.difference_apply_comm htor' (u z)
  set w := curveVelocity I (fun t ↦ u (z.1, t)) z.2 - ω.hamiltonianVectorField (Kt z) (u z)
  have hs := sub_eq_iff_eq_add'.mp (alongCurve_sub_alongCurve cov cov' (fun s ↦ ξ (s, z.2)) hus)
  have ht := sub_eq_iff_eq_add'.mp (alongCurve_sub_alongCurve cov cov' (fun t ↦ ξ (z.1, t)) hut)
  have hX (K : ℝ × ℝ → M → ℝ) (hK : MDiffAt (T% (ω.hamiltonianVectorField (K z))) (u z)) :
      cov (ω.hamiltonianVectorField (K z)) (u z) (ξ z) =
        cov' (ω.hamiltonianVectorField (K z)) (u z) (ξ z) +
          cov.difference cov' (u z) (ξ z) (ω.hamiltonianVectorField (K z) (u z)) := by
    rw [← hc, cov.difference_apply cov' hK, sub_apply]
    abel
  have hJw : cov.hom cov (J z) (u z) (ξ z) w =
      cov'.hom cov' (J z) (u z) (ξ z) w +
        (cov.difference cov' (u z) (ξ z) (J z (u z) w) -
          J z (u z) (cov.difference cov' (u z) (ξ z) w)) := by
    rw [hc (ξ z), hc (ξ z), ← cov.hom_apply_sub_hom_apply cov cov' cov' hJ (ξ z) w]
    abel
  rw [floerLinearization_def, floerLinearization_def, hs, ht, hX Ks hKs, hX Kt hKt, hJw,
    floerOperator_def]
  simp only [map_add, map_sub, w]
  abel

/-- *At a solution the linearized Floer operator does not depend on the connection.* If the Floer
operator vanishes at {lean}`z`, any two torsion-free target connections give the same intrinsic
linearization there, in every direction. -/
theorem floerLinearization_eq_of_floerOperator_eq_zero (ω : SmoothTwoForm I M)
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (htor : cov.IsTorsionFree) (htor' : cov'.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ × ℝ → M} (ξ : ∀ z, TangentSpace I (u z)) {z : ℝ × ℝ}
    (hus : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ u (s, z.2)) z.1)
    (hut : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ u (z.1, t)) z.2)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u z))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u z))
    (hF : ω.floerOperator J Ks Kt u z = 0) :
    ω.floerLinearization cov J Ks Kt u ξ z = ω.floerLinearization cov' J Ks Kt u ξ z := by
  rw [← sub_eq_zero, ω.floerLinearization_sub_floerLinearization htor htor' J Ks Kt ξ hus hut hJ
    hKs hKt, hF, map_zero]

/-- *At a solution the linearized Floer operator is a coordinate derivative.* For a jointly $`C^2`
map family whose member at {lean}`q` solves the Floer equation at {lean}`z`, the intrinsic
linearization on the parameter velocity is the ordinary derivative of the Floer operator of the
family, read in the canonical tangent trivialization at {lean}`u q z`. No connection appears on the
right. -/
theorem floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero
    (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) {u : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (Function.uncurry u) (q, z))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u q z))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (u q z))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (u q z))
    (hF : ω.floerOperator J Ks Kt (u q) z = 0) :
    ω.floerLinearization cov J Ks Kt (u q) (fun w ↦ curveVelocity I (fun a ↦ u a w) q) z =
      deriv (sectionCoord ℝ (F := E) (fun a ↦ u a z)
        (fun a ↦ ω.floerOperator J Ks Kt (u a) z) (u q z)) q := by
  rw [← ω.alongCurve_floerOperator cov htor J Ks Kt hu hJ hKs hKt, ← alongCurveWithin_univ,
    cov.alongCurveWithin_eq_derivWithin_sectionCoord_of_eq_zero _ _ hF, derivWithin_univ]

section StationaryCylinder

variable [T2Space M] [BoundarylessManifold I M]

/-- *The linearization at a stationary cylinder.* Let {lean}`G` be a time-dependent Hamiltonian
whose vector field $`X_{G_t}` is jointly $`C^1`, with time-dependent flow $`\varphi`, and let
$`u(s, t) = \varphi_{s_0, t}(x)` be the stationary cylinder over the trajectory of {lean}`x` from
time {lean}`s₀`. For the cylindrical perturbation $`Ks = 0`, $`Kt = G_t`, at every point where the
trajectory is defined, the linearized Floer operator acts on any field {lean}`ξ` along $`u` as
$`\nabla_s \xi + J(\nabla_t \xi - \nabla_\xi X_{G_t})`: the $`\nabla J` term multiplies
$`u_t - X_{G_t}(u)`, which vanishes along a trajectory. -/
theorem floerLinearization_timeDependentFlowOf (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M} (ξ : ∀ z : ℝ × ℝ, TangentSpace I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)) {z : ℝ × ℝ}
    (h : ((s₀, z.2), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t)) :
    ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x) ξ z =
      alongCurve cov
          (fun _ ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)
          (fun s ↦ ξ (s, z.2)) z.1 +
        J z (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)
          (alongCurve cov
              (fun t ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x)
              (fun t ↦ ξ (z.1, t)) z.2 -
            cov (ω.hamiltonianVectorField (G z.2))
              (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x) (ξ z)) := by
  -- The stationary cylinder solves the field equation in `t`, so the `∇J` term drops out.
  rw [floerLinearization_def]
  dsimp only
  rw [curveVelocity_timeDependentFlowOf hX h, hamiltonianVectorField_const]
  simp only [CovariantDerivative.zero, sub_self, map_zero, zero_apply, sub_zero, add_zero,
    Pi.zero_apply]

/-- *The linearized flow lies in the kernel of the linearization at a stationary cylinder.* Let
{lean}`G` be a time-dependent Hamiltonian whose vector field $`X_{G_t}` is jointly $`C^2`, with
time-dependent flow $`\varphi`, and let $`u(s, t) = \varphi_{s_0, t}(x)` be the stationary cylinder
over the trajectory of {lean}`x` from time {lean}`s₀`. For the cylindrical perturbation $`Ks = 0`,
$`Kt = G_t`, every family {lean}`J` and every torsion-free connection, the $`s`-independent field
$`\xi(s, t) = d\varphi_{s_0, t} v` is annihilated by the linearized Floer operator, at every point
where the trajectory is defined.
-/
theorem floerLinearization_mfderiv_timeDependentFlowOf_eq_zero (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M} (v : TangentSpace I x) {z : ℝ × ℝ}
    (h : ((s₀, z.2), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t)) :
    ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x)
        (fun w ↦ mfderiv I I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2) x v) z = 0 := by
  -- The variational equation cancels the `t`-terms of the stationary-cylinder formula.
  rw [floerLinearization_timeDependentFlowOf ω cov J (hX.of_le (by norm_num)) _ h]
  dsimp only
  rw [alongCurve_mfderiv_timeDependentFlowOf (X := fun t ↦ ω.hamiltonianVectorField (G t)) cov
      htor hX h v, sub_self, map_zero, add_zero]
  -- Along the constant curve in `s`, the field is constant, so its covariant derivative vanishes.
  exact alongCurve_const_const cov
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)
    (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x v) z.1

/-- Along a $`C^2` Hamiltonian flow, each field $`t \mapsto d\varphi_{s_0, t}(x) v` of the
linearized flow has a coordinate reading differentiable at every time where the trajectory is
defined. -/
private theorem differentiableAt_sectionCoord_mfderiv_timeDependentFlowOf (ω : SmoothTwoForm I M)
    {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ t : ℝ} {x : M}
    (h : ((s₀, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t)) (v : E) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E)
      (fun t ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x)
      (fun t ↦ mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t) x v)
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x)) t :=
  differentiableAt_sectionCoord _ _
    ((contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf (m := 1) (n := 2) (by norm_num) hX
      v h).mdifferentiableAt one_ne_zero)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)

/-- *The linearization at a stationary cylinder in the frame of the linearized flow.* Let {lean}`G`
be a time-dependent Hamiltonian whose vector field $`X_{G_t}` is jointly $`C^2`, with time-dependent
flow $`\varphi`, and let $`u(s, t) = \varphi_{s_0, t}(x)` be the stationary cylinder over the
trajectory of {lean}`x` from time {lean}`s₀`, with the cylindrical perturbation $`Ks = 0`,
$`Kt = G_t`. Read in the frame $`\Phi(s, t) = d\varphi_{s_0, t}(x)` of the linearized flow, the
linearized Floer operator has no zeroth-order term: for every family {lean}`J`, every torsion-free
connection and every map {lean}`ζ` into $`T_x M` differentiable along the two coordinate curves
through {lean}`z`,

$`D_u (\Phi \zeta) = \Phi (\partial_s \zeta) + J \Phi (\partial_t \zeta)`

at every point {lean}`z` where the trajectory is defined. -/
theorem floerLinearization_mfderiv_timeDependentFlowOf_apply (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M} {ζ : ℝ × ℝ → E} {z : ℝ × ℝ}
    (h : ((s₀, z.2), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hζs : DifferentiableAt ℝ (fun s ↦ ζ (s, z.2)) z.1)
    (hζt : DifferentiableAt ℝ (fun t ↦ ζ (z.1, t)) z.2) :
    ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x)
        (fun w ↦ mfderiv I I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2) x (ζ w)) z =
      mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x
          (deriv (fun s ↦ ζ (s, z.2)) z.1 : E) +
        J z (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)
          (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x
            (deriv (fun t ↦ ζ (z.1, t)) z.2 : E)) := by
  -- The linearized flow with frozen coefficient `ζ z` lies in the kernel.
  have h₀ := floerLinearization_mfderiv_timeDependentFlowOf_eq_zero ω cov htor J hX (ζ z) h
  set φ := timeDependentFlowOf fun t ↦ ω.hamiltonianVectorField (G t)
  -- The frame is constant along the `s`-curve, which is itself constant.
  have hΦs (v : E) : DifferentiableAt ℝ (sectionCoord ℝ (F := E)
      (fun _ : ℝ ↦ φ s₀ z.2 x) (fun _ ↦ mfderiv I I (φ s₀ z.2) x v) (φ s₀ z.2 x)) z.1 :=
    (differentiableAt_const _).congr_of_eventuallyEq (.of_forall fun s ↦ sectionCoord_apply _ _ _ s)
  -- Along the `t`-curve, the linearized flow is a `C¹` field.
  have hΦt (v : E) : DifferentiableAt ℝ (sectionCoord ℝ (F := E)
      (fun t ↦ φ s₀ t x) (fun t ↦ mfderiv I I (φ s₀ t) x v) (φ s₀ z.2 x)) z.2 :=
    differentiableAt_sectionCoord_mfderiv_timeDependentFlowOf ω hX h v
  refine (floerLinearization_apply_apply ω cov J _ _ _ _ (fun w ↦ mfderiv I I (φ s₀ w.2) x) hΦs
    hΦt hζs hζt).trans ?_
  -- The frame is typed on the model fibre `E` and `h₀` on `T_x M`; the two agree by defeq.
  rw [add_assoc]
  exact (congrArg (· + _) h₀).trans (zero_add _)

/-- *A degenerate $`1`-periodic orbit gives a periodic kernel element of the linearization.* Let
{lean}`G` be a time-dependent Hamiltonian whose vector field is $`1`-periodic and jointly $`C^2`,
and let {lean}`x` be a fixed point of the time-one map $`\varphi_{s_0, s_0 + 1}`, with the flow from
$`(s_0, x)` defined at time $`s_0 + 1`, which is not nondegenerate. Along the stationary cylinder
over the orbit of {lean}`x` there is a nowhere-vanishing $`C^1` field $`\xi`, independent of $`s`
and $`1`-periodic in $`t`, which the linearized Floer operator annihilates for every family $`J` and
every torsion-free connection. {name}`floerLinearization_mfderiv_timeDependentFlowOf_eq_zero` gives
such a field explicitly, as the linearized flow of a nonzero vector fixed by the derivative of the
time-one map. -/
theorem exists_ne_zero_floerLinearization_eq_zero_of_not_isNondegenerateFixedPt
    (ω : SmoothTwoForm I M) {G : ℝ → M → ℝ}
    (hper : Function.Periodic (fun t ↦ ω.hamiltonianVectorField (G t)) 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M}
    (h : ((s₀, s₀ + 1), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hfix : Function.IsFixedPt
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x)
    (hdeg : ¬IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x) :
    ∃ ξ : ∀ z : ℝ × ℝ, TangentSpace I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ TotalSpace.mk' E
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x) (ξ z)) ∧
      (∀ z, ξ z ≠ 0) ∧ (∀ z a, ξ (a, z.2) = ξ z) ∧ (∀ z, ξ (z.1, z.2 + 1) = ξ z) ∧
      ∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree →
        ∀ (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) z,
          ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
            (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x)
            ξ z = 0 := by
  have hX₁ := hX.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hall (t : ℝ) := mem_timeDependentFlowDomain_of_isFixedPt hX₁ hper one_ne_zero h hfix t
  have hdiff : MDifferentiableAt I I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x :=
    mdifferentiableAt_timeDependentFlowOf hX₁ h
  -- Degeneracy provides a nonzero vector fixed by the derivative of the time-one map.
  obtain ⟨v, hv, hv0⟩ : ∃ v : TangentSpace I x, mfderiv I I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x v = v ∧
        v ≠ 0 := by
    simpa only [isNondegenerateFixedPt_iff, hfix, hdiff, true_and, not_forall,
      exists_prop] using hdeg
  refine ⟨fun w ↦ mfderiv I I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2) x v,
    fun z ↦ (contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf (m := 1) (n := 2)
      (by norm_num) hX v (hall z.2)).comp z
        (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt,
    fun z hz ↦ hv0 (injective_mfderiv_timeDependentFlowOf hX₁ (hall z.2)
      (hz.trans (map_zero _).symm)), fun _ _ ↦ rfl,
    fun z ↦ mfderiv_timeDependentFlowOf_add_period_apply_of_eq hX₁ hper h hfix hv z.2,
    fun cov htor J z ↦
      floerLinearization_mfderiv_timeDependentFlowOf_eq_zero ω cov htor J hX v (hall z.2)⟩

/-- *The stationary kernel of the linearization at a stationary cylinder.* Let {lean}`G` be a
time-dependent Hamiltonian whose vector field $`X_{G_t}` is jointly $`C^2`, with time-dependent flow
$`\varphi`, and let {lean}`x` be a point whose trajectory from time {lean}`s₀` is defined for all
time, so that $`u(s, t) = \varphi_{s_0, t}(x)` is a stationary cylinder on all of $`\mathbb{R}^2`.
Let {lean}`J` be a family with injective values along $`u`, such as a family of almost complex
structures, and $`\nabla` a torsion-free connection. Every field {lean}`ξ` along $`u` which is
independent of $`s`, differentiable along the curves $`t \mapsto u(s, t)` and annihilated by the
linearized Floer operator is a field of the linearized flow: $`\xi(s, t) = d\varphi_{s_0, t}(x) v`
for a single vector $`v \in T_x M`. This is the converse of
{name}`TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_eq_zero`.

Indeed, in the frame $`\Phi(t) = d\varphi_{s_0, t}(x)` the coefficients $`\zeta` of {lean}`ξ`
satisfy $`J \Phi (\partial_t \zeta) = 0`
({name}`TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_apply`), so they are
constant. -/
theorem exists_eq_mfderiv_timeDependentFlowOf_of_floerLinearization_eq_zero
    (ω : SmoothTwoForm I M) {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M}
    (hall : ∀ t, ((s₀, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hJ : ∀ z : ℝ × ℝ, Function.Injective
      (J z (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)))
    {ξ : ∀ z : ℝ × ℝ, TangentSpace I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t))
      s₀ z.2 x)}
    (hξ : ∀ z : ℝ × ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun t ↦ TotalSpace.mk' E
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x) (ξ (z.1, t))) z.2)
    (hs : ∀ z a, ξ (a, z.2) = ξ z)
    (hker : ∀ z, ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
      (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x) ξ z = 0) :
    ∃ v : TangentSpace I x, ∀ z, ξ z = mfderiv I I (timeDependentFlowOf (fun t ↦
      ω.hamiltonianVectorField (G t)) s₀ z.2) x v := by
  have hX₁ := hX.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  -- The linearized flow `Φ(t) = dφ_{s₀, t}(x)` is a frame along each curve `t ↦ u(s, t)`.
  have hinj (t : ℝ) : Function.Injective (mfderiv I I (timeDependentFlowOf (fun t ↦
    ω.hamiltonianVectorField (G t)) s₀ t) x) :=
    injective_mfderiv_timeDependentFlowOf hX₁ (hall t)
  -- `T_x M` is definitionally the model fibre `E`, so `dφ_{s₀, t}(x)` is an endomorphism of the
  -- finite-dimensional space `E`, and injectivity gives surjectivity.
  have hsurj (t : ℝ) : Function.Surjective (mfderiv I I (timeDependentFlowOf (fun t ↦
    ω.hamiltonianVectorField (G t)) s₀ t) x) :=
    LinearMap.surjective_of_injective
      (f := (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t) x :
        E →L[ℝ] E).toLinearMap) (hinj t)
  -- The coefficients `ζ` of `ξ` in that frame.
  let ζ : ℝ × ℝ → E := fun w ↦ Function.surjInv (hsurj w.2) (ξ w)
  have hζ (w : ℝ × ℝ) : mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t))
    s₀ w.2) x (ζ w) = ξ w :=
    Function.surjInv_eq _ _
  have hζs (w : ℝ × ℝ) : (fun s ↦ ζ (s, w.2)) = fun _ ↦ ζ w :=
    funext fun s ↦ congrArg (Function.surjInv (hsurj w.2)) (hs w s)
  -- The frame lemma takes maps out of the model fibre `E`, so the frame `dφ_{s₀, t}(x)` is typed on
  -- `E`, which is definitionally `T_x M`.
  have hζt (w : ℝ × ℝ) : DifferentiableAt ℝ (fun t ↦ ζ (w.1, t)) w.2 :=
    differentiableAt_of_eventually_apply_eq (F := E)
      (fun t ↦ (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t) x :
        E →L[ℝ] TangentSpace I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x)))
      (differentiableAt_sectionCoord_mfderiv_timeDependentFlowOf ω hX (hall w.2))
      ⟨hinj w.2, hsurj w.2⟩
      (differentiableAt_sectionCoord _ _ (hξ w)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
      (Filter.Eventually.of_forall fun t ↦ hζ (w.1, t))
  -- In the frame, the kernel equation says that `ζ` does not depend on `t`.
  have hderiv (w : ℝ × ℝ) : deriv (fun t ↦ ζ (w.1, t)) w.2 = 0 := by
    have hD := floerLinearization_mfderiv_timeDependentFlowOf_apply ω cov htor J hX (hall w.2)
      (hζs w ▸ differentiableAt_const _) (hζt w)
    -- The coefficients do not depend on `s`, so the `∂_s` term vanishes.
    have h₀ : mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2) x
      (deriv (fun s ↦ ζ (s, w.2)) w.1 : E) = 0 := by
      rw [hζs w, deriv_const]
      exact map_zero _
    have hξeq : (fun w ↦ mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t))
      s₀ w.2) x (ζ w)) = ξ := funext hζ
    rw [hξeq, hker, h₀, zero_add] at hD
    exact hinj w.2 ((hJ w (hD.symm.trans (map_zero _).symm)).trans (map_zero _).symm)
  refine ⟨ζ (0, s₀), fun z ↦ ?_⟩
  rw [← hζ z, is_const_of_deriv_eq_zero (f := fun t ↦ ζ (z.1, t)) (fun t ↦ hζt (z.1, t))
    (fun t ↦ hderiv (z.1, t)) z.2 s₀, congrFun (hζs (0, s₀)) z.1]

/-- *At a nondegenerate orbit the linearization has no periodic stationary kernel.* Let {lean}`G` be
a time-dependent Hamiltonian whose vector field is $`1`-periodic and jointly $`C^2`, and let
{lean}`x` be a nondegenerate fixed point of the time-one map $`\varphi_{s_0, s_0 + 1}`, with the
flow from $`(s_0, x)` defined at time $`s_0 + 1`. Let {lean}`J` be a family with injective values
along the stationary cylinder $`u(s, t) = \varphi_{s_0, t}(x)`, such as a family of almost complex
structures, and $`\nabla` a torsion-free connection. A field {lean}`ξ` along $`u`, independent of
$`s`, $`1`-periodic in $`t` and differentiable along the curves $`t \mapsto u(s, t)`, which the
linearized Floer operator annihilates, vanishes: it is the field $`d\varphi_{s_0, t}(x) v` of the
linearized flow
({name}`TauCeti.SmoothTwoForm.exists_eq_mfderiv_timeDependentFlowOf_of_floerLinearization_eq_zero`),
and periodicity says that $`d\varphi_{s_0, s_0 + 1}(x)` fixes $`v`. -/
theorem eq_zero_of_floerLinearization_eq_zero_of_isNondegenerateFixedPt (ω : SmoothTwoForm I M)
    {G : ℝ → M → ℝ} (hper : Function.Periodic (fun t ↦ ω.hamiltonianVectorField (G t)) 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M}
    (h : ((s₀, s₀ + 1), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hfix : Function.IsFixedPt
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x)
    (hnd : IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t))
      s₀ (s₀ + 1)) x)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hJ : ∀ z : ℝ × ℝ, Function.Injective
      (J z (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)))
    {ξ : ∀ z : ℝ × ℝ, TangentSpace I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t))
      s₀ z.2 x)}
    (hξ : ∀ z : ℝ × ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (fun t ↦ TotalSpace.mk' E
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ t x) (ξ (z.1, t))) z.2)
    (hs : ∀ z a, ξ (a, z.2) = ξ z) (hp : ∀ z, ξ (z.1, z.2 + 1) = ξ z)
    (hker : ∀ z, ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
      (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x) ξ z = 0)
    (z : ℝ × ℝ) : ξ z = 0 := by
  have hall := mem_timeDependentFlowDomain_of_isFixedPt (hX.of_le (by norm_num)) hper one_ne_zero
    h hfix
  obtain ⟨v, hv⟩ := exists_eq_mfderiv_timeDependentFlowOf_of_floerLinearization_eq_zero ω hX hall
    cov htor J hJ hξ hs hker
  -- At `t = s₀` the frame is the identity, and at `t = s₀ + 1` periodicity brings `ξ` back.
  have hfixv : mfderiv I I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x v = v := by
    have h₁ := (hv (z.1, s₀ + 1)).symm.trans ((hp (z.1, s₀)).trans (hv (z.1, s₀)))
    rw [mfderiv_timeDependentFlowOf_self] at h₁
    exact h₁
  rw [hv z, (isNondegenerateFixedPt_iff.mp hnd).2.2 v hfixv]
  exact map_zero _

/-- *Nondegeneracy of an orbit through the linearization at its stationary cylinder.* Let {lean}`G`
be a time-dependent Hamiltonian whose vector field is $`1`-periodic and jointly $`C^2`, and let
{lean}`x` be a fixed point of the time-one map $`\varphi_{s_0, s_0 + 1}`, with the flow from
$`(s_0, x)` defined at time $`s_0 + 1`. Let {lean}`J` be a family with injective values along the
stationary cylinder $`u(s, t) = \varphi_{s_0, t}(x)` and $`\nabla` a torsion-free connection. Then
{lean}`x` is nondegenerate exactly when every $`C^1` field along $`u` which is independent of $`s`,
$`1`-periodic in $`t` and annihilated by the linearized Floer operator vanishes. This is the
manifold counterpart of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator")}`TauCeti.SymplecticForm.isNondegenerateFixedPt_iff_forall_eq_zero_of_asymptoticOperator_eq_zero`.
-/
theorem isNondegenerateFixedPt_iff_forall_eq_zero_of_floerLinearization_eq_zero
    (ω : SmoothTwoForm I M) {G : ℝ → M → ℝ}
    (hper : Function.Periodic (fun t ↦ ω.hamiltonianVectorField (G t)) 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M}
    (h : ((s₀, s₀ + 1), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hfix : Function.IsFixedPt
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hJ : ∀ z : ℝ × ℝ, Function.Injective
      (J z (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x))) :
    IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ (s₀ + 1)) x ↔
      ∀ ξ : ∀ z : ℝ × ℝ, TangentSpace I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x),
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 (fun z ↦ TotalSpace.mk' E
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x) (ξ z)) →
        (∀ z a, ξ (a, z.2) = ξ z) → (∀ z, ξ (z.1, z.2 + 1) = ξ z) →
        (∀ z, ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
          (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x)
          ξ z = 0) →
        ∀ z, ξ z = 0 := by
  refine ⟨fun hnd ξ hξ hs hp hker ↦
    eq_zero_of_floerLinearization_eq_zero_of_isNondegenerateFixedPt ω hper hX h hfix hnd cov htor
      J hJ (fun z ↦ ?_) hs hp hker, fun hall ↦ ?_⟩
  · -- A `C¹` field on the cylinder is differentiable along each curve `t ↦ u(z.1, t)`.
    exact ((hξ (z.1, z.2)).comp z.2
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right z.1)).contMDiffAt).mdifferentiableAt
      one_ne_zero
  · -- A degenerate orbit has a nonzero such field.
    by_contra hdeg
    obtain ⟨ξ, hξ, hne, hs, hp, hker⟩ :=
      exists_ne_zero_floerLinearization_eq_zero_of_not_isNondegenerateFixedPt ω hper hX h hfix hdeg
    exact hne 0 (hall ξ hξ hs hp (hker cov htor J) 0)

end StationaryCylinder

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Under the canonical target tangent identification, the intrinsic Floer operator for a
constant form agrees with the vector-space operator at differentiable maps. -/
theorem floerOperator_constSmooth (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {u : ℝ × ℝ → V} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) :
    NormedSpace.fromTangentSpace (u z)
        (ω.constSmooth.floerOperator (fun w x ↦
          (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap ∘L
            J w x ∘L (NormedSpace.fromTangentSpace x).toContinuousLinearMap) Ks Kt u z) =
      ω.floerOperator J Ks Kt u z := by
  rw [SmoothTwoForm.floerOperator_eq ω.constSmooth _ Ks Kt hu.mdifferentiableAt, map_add]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,
    fromTangentSpace_perturbedMFDeriv_constSmooth_apply, floerOperator_def,
    perturbedFDeriv_apply_stdComplexLineReal, perturbedFDeriv_apply_stdComplexLineImag]

end TauCeti.SymplecticForm
