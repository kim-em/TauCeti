/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.IsotropicOscillator
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic orbits of the isotropic oscillator as a Hamiltonian manifold

Give the phase space $`V \times V` of a finite-dimensional real inner product space $`V` its
standard symplectic form $`\omega_0`, read as a constant two-form on the manifold $`V \times V`
({name}`TauCeti.SymplecticForm.constSmooth`), and consider the isotropic harmonic oscillator
$`H(q, p) = \|p\|^2 / (2m) + m \nu^2 \|q\|^2 / 2` with $`m \nu \ne 0`. This file reads the explicit
evolution {name}`TauCeti.isotropicOscillatorEvolution` of
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.IsotropicOscillator` in the manifold
formalism of Hamiltonian Floer theory: the maximal time-dependent flow
{name}`TauCeti.timeDependentFlowOf`, its periodic solutions {name}`TauCeti.periodicSolutions` and
the nondegeneracy {name}`TauCeti.IsNondegenerateFixedPt` of fixed points of its time-$`T` maps.

* The Hamiltonian vector field is jointly smooth in time and position
  ({forward}`TauCeti.contMDiff_hamiltonianVectorField_isotropicOscillator`), and its flow from time
  $`s` to time $`t` is the evolution for the time $`t - s`
  ({forward}`TauCeti.timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator`).
* A curve is a $`T`-periodic solution exactly when it is the orbit of its starting point and that
  point is the equilibrium $`0` or $`T` is a multiple of the period $`2\pi / \nu`
  ({forward}`TauCeti.mem_periodicSolutions_hamiltonianVectorField_isotropicOscillator_iff`). So when
  $`T` is not a multiple of $`2\pi / \nu`, the only $`T`-periodic solution is the constant one at
  $`0` ({forward}`TauCeti.periodicSolutions_hamiltonianVectorField_isotropicOscillator`).
* The time-$`T` map, a linear map, fixes $`x` exactly when $`x = 0` or $`T` is a multiple of
  $`2\pi / \nu`
  ({forward}`TauCeti.isFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator_iff`).
  When $`T` is not such a multiple, $`1` is not an eigenvalue of it, so its fixed point $`0` is
  nondegenerate
  ({forward}`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator`).

When $`T` is a multiple of $`2\pi / \nu`, the time-$`T` map is the identity and, for nontrivial
$`V`, no fixed point is nondegenerate. So for nontrivial $`V`,
{forward}`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator_iff`
says that $`x` is a nondegenerate fixed point exactly when $`x = 0` and $`T` is not such a multiple.

For $`m = \nu = 1` the Hamiltonian is $`(\|q\|^2 + \|p\|^2) / 2`
({forward}`TauCeti.centralForceHamiltonian_one_one`) and the flow is the rotation
$`(q, p) \mapsto (\cos t q + \sin t p, -\sin t q + \cos t p)` of period $`2\pi`. Since $`1` is not a
multiple of $`2\pi`, its only $`1`-periodic orbit is the constant orbit at $`0`
({forward}`TauCeti.periodicSolutions_hamiltonianVectorField_unitOscillator`), and this orbit is
nondegenerate
({forward}`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_unitOscillator`).
On the plane $`V = \mathbb{R}`, in the complex coordinate $`z = q + i p`, the time-$`t` map is
multiplication by $`e^{-it}`
({forward}`TauCeti.timeDependentFlowOf_hamiltonianVectorField_unitOscillator_complex`): the time-one
map, which is its own differential, is the rotation through the angle $`1`, with eigenvalues
$`e^{\pm i}` over $`\mathbb{C}`, neither of which is $`1`.

## Main results

* {forward}`TauCeti.timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator`: the flow is the
  explicit evolution.
* {forward}`TauCeti.mem_periodicSolutions_hamiltonianVectorField_isotropicOscillator_iff`,
  {forward}`TauCeti.periodicSolutions_hamiltonianVectorField_isotropicOscillator`: the periodic
  solutions.
* {forward}`TauCeti.isFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator_iff`,
  {forward}`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator`:
  fixed points of the time-$`T` maps and the nondegeneracy of $`0`.
* {forward}`TauCeti.periodicSolutions_hamiltonianVectorField_unitOscillator`,
  {forward}`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_unitOscillator`,
  {forward}`TauCeti.timeDependentFlowOf_hamiltonianVectorField_unitOscillator_complex`: the
  oscillator $`(\|q\|^2 + \|p\|^2) / 2` has the constant orbit at $`0` as its only, nondegenerate,
  $`1`-periodic orbit, and on the plane its flow is multiplication by $`e^{-it}`.

For nontrivial $`V`,
{forward}`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator_iff`
characterizes the nondegenerate fixed points of the time-$`T` maps.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (nondegenerate 1-periodic orbits).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 5 (the harmonic oscillator).
-/

public section

open Real Function
open scoped Manifold ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m ν : ℝ}

/-! ### The flow of the isotropic oscillator -/

/-- The Hamiltonian vector field of the isotropic oscillator, for the constant standard symplectic
form on $`V \times V` and read as a time-dependent field, is jointly smooth in time and position. -/
theorem contMDiff_hamiltonianVectorField_isotropicOscillator (m ν : ℝ) {n : WithTop ℕ∞} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V × V)) 𝓘(ℝ, V × V).tangent n
      (fun p : ℝ × (V × V) ↦ (⟨p.2, (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
        (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2) p.2⟩ :
          TangentBundle 𝓘(ℝ, V × V) (V × V))) := by
  simp_rw [SymplecticForm.hamiltonianVectorField_constSmooth,
    hamiltonianVectorField_isotropicOscillator]
  set L := isotropicOscillatorVelocity (V := V) m ν
  exact contMDiff_tangentBundle_mk_modelSpace contMDiff_snd (L.contMDiff.comp contMDiff_snd)

/-- A curve that is an orbit of the evolution of the isotropic oscillator, started at time
{lean}`s`, solves the time-dependent equation of its Hamiltonian vector field on the manifold
$`V \times V`. -/
private theorem hasMFDerivAt_of_eq_isotropicOscillatorEvolution (hm : m ≠ 0) (hν : ν ≠ 0)
    {γ : ℝ → V × V} {s : ℝ} {x : V × V}
    (hγ : ∀ u, γ u = isotropicOscillatorEvolution m ν (u - s) x) (u : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V × V) γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
        (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2) (γ u))) := by
  have h := ((hasDerivAt_isotropicOscillatorEvolution hm hν x (u - s)).comp_sub_const u s)
    |>.congr_of_eventuallyEq (.of_forall hγ)
  rw [← hγ u] at h
  rw [SymplecticForm.hamiltonianVectorField_constSmooth]
  exact h.hasFDerivAt.hasMFDerivAt

/-- *The flow of the isotropic oscillator.* For $`m \nu \ne 0`, the maximal time-dependent flow of
the Hamiltonian vector field of the isotropic oscillator, from time {lean}`s` to time {lean}`t`, is
its explicit evolution for the time $`t - s`. -/
theorem timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator (hm : m ≠ 0) (hν : ν ≠ 0)
    (s t : ℝ) (x : V × V) :
    timeDependentFlowOf (fun _ ↦ (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
        (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2)) s t x =
      isotropicOscillatorEvolution m ν (t - s) x := by
  simpa using timeDependentFlowOf_eq_of_forall_hasMFDerivAt
    (contMDiff_hamiltonianVectorField_isotropicOscillator (V := V) m ν)
    (hasMFDerivAt_of_eq_isotropicOscillatorEvolution (s := s) (x := x) hm hν fun _ ↦ rfl) s t

/-! ### Periodic solutions -/

/-- *The periodic solutions of the isotropic oscillator.* For $`m \nu \ne 0`, a curve {lean}`γ` is a
{lean}`T`-periodic solution of the Hamiltonian vector field of the isotropic oscillator exactly when
it is the orbit of its starting point {lean}`γ 0` under the evolution, and either {lean}`γ 0` is the
equilibrium $`0` or {lean}`T` is a multiple of the period $`2\pi / \nu`. -/
theorem mem_periodicSolutions_hamiltonianVectorField_isotropicOscillator_iff (hm : m ≠ 0)
    (hν : ν ≠ 0) {T : ℝ} {γ : ℝ → V × V} :
    γ ∈ periodicSolutions (fun _ ↦ (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
        (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2)) T ↔
      γ = (fun t ↦ isotropicOscillatorEvolution m ν t (γ 0)) ∧
        (γ 0 = 0 ∨ T ∈ AddSubgroup.zmultiples (2 * π / ν)) := by
  rw [mem_periodicSolutions]
  refine ⟨fun ⟨hγ, hT⟩ ↦ ?_, fun ⟨hγ, h⟩ ↦ ?_⟩
  · -- A solution of the time-dependent equation is the curve of the flow through its starting
    -- point, and the flow is the evolution.
    have hγ' : γ = fun t ↦ isotropicOscillatorEvolution m ν t (γ 0) := funext fun t ↦ by
      rw [← timeDependentFlowOf_eq_of_forall_hasMFDerivAt
          (contMDiff_hamiltonianVectorField_isotropicOscillator (V := V) m ν) hγ 0 t,
        timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator hm hν, sub_zero]
    refine ⟨hγ', or_iff_not_imp_left.2 fun h0 ↦
      (isotropicOscillatorEvolution_eq_self_iff hm hν h0 T).1 ?_⟩
    have h := hT 0
    rw [zero_add, hγ'] at h
    simpa using h
  · refine ⟨fun u ↦ ?_, fun t ↦ ?_⟩
    · exact hasMFDerivAt_of_eq_isotropicOscillatorEvolution hm hν
        (fun v ↦ by rw [sub_zero]; exact congrFun hγ v) u
    · rw [hγ]
      rcases h with h | ⟨n, hn⟩
      · simp [h]
      · rw [← hn]
        exact (periodic_isotropicOscillatorEvolution (m := m) hν (γ 0)).zsmul n t

/-- *Away from the period lattice, the only periodic orbit of the isotropic oscillator is the
equilibrium.* For $`m \nu \ne 0` and {lean}`T` not a multiple of the period $`2\pi / \nu`, the only
{lean}`T`-periodic solution of the Hamiltonian vector field of the isotropic oscillator is the
constant curve at $`0`. -/
theorem periodicSolutions_hamiltonianVectorField_isotropicOscillator (hm : m ≠ 0) (hν : ν ≠ 0)
    {T : ℝ} (hT : T ∉ AddSubgroup.zmultiples (2 * π / ν)) :
    periodicSolutions (fun _ ↦ (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
        (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2)) T = {fun _ ↦ 0} := by
  ext γ
  rw [mem_periodicSolutions_hamiltonianVectorField_isotropicOscillator_iff hm hν,
    Set.mem_singleton_iff, or_iff_left hT]
  refine ⟨fun ⟨hγ, h0⟩ ↦ ?_, fun hγ ↦ ?_⟩
  · rw [hγ, h0]
    simp
  · subst hγ
    simp

/-! ### Fixed points of the time-$`T` maps -/

/-- For $`m \nu \ne 0`, the time-$`T` map of the isotropic oscillator fixes {lean}`x` exactly when
{lean}`x` is the equilibrium $`0` or $`T` is a multiple of the period $`2\pi / \nu`. -/
theorem isFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator_iff
    (hm : m ≠ 0) (hν : ν ≠ 0) (s t : ℝ) {x : V × V} :
    IsFixedPt (timeDependentFlowOf (fun _ ↦
        (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
          (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2)) s t) x ↔
      x = 0 ∨ t - s ∈ AddSubgroup.zmultiples (2 * π / ν) := by
  rw [IsFixedPt, timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator hm hν]
  by_cases hx : x = 0
  · simp [hx]
  · rw [isotropicOscillatorEvolution_eq_self_iff hm hν hx, or_iff_right hx]

/-- *The equilibrium of the isotropic oscillator is a nondegenerate fixed point.* For $`m \nu \ne 0`
and $`t - s` not a multiple of the period $`2\pi / \nu`, the origin is a nondegenerate fixed point
of the flow of the isotropic oscillator from time {lean}`s` to time {lean}`t`: this flow is a linear
map without the eigenvalue $`1`. -/
theorem isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator
    (hm : m ≠ 0) (hν : ν ≠ 0) {s t : ℝ} (h : t - s ∉ AddSubgroup.zmultiples (2 * π / ν)) :
    IsNondegenerateFixedPt 𝓘(ℝ, V × V) (timeDependentFlowOf (fun _ ↦
        (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
          (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2)) s t) 0 := by
  have hflow :=
    funext (timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator (V := V) hm hν s t)
  rw [hflow]
  set L := isotropicOscillatorEvolution (V := V) m ν (t - s)
  rw [L.hasFDerivAt.isNondegenerateFixedPt_iff_injective_id_sub (by simp [IsFixedPt]),
    injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  refine h ((isotropicOscillatorEvolution_eq_self_iff hm hν hv0 (t - s)).1 ?_)
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hv
  exact hv.symm

/-- *Nondegenerate fixed points of the isotropic oscillator.* For $`m \nu \ne 0` and nontrivial
{lean}`V`, a point {lean}`x` is a nondegenerate fixed point of the flow of the isotropic oscillator
from time {lean}`s` to time {lean}`t` exactly when {lean}`x` is the equilibrium $`0` and $`t - s` is
not a multiple of the period $`2\pi / \nu`. At a multiple of the period the flow is the identity,
whose fixed points are all degenerate. -/
theorem isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator_iff
    [Nontrivial V] (hm : m ≠ 0) (hν : ν ≠ 0) {s t : ℝ} {x : V × V} :
    IsNondegenerateFixedPt 𝓘(ℝ, V × V) (timeDependentFlowOf (fun _ ↦
        (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
          (centralForceHamiltonian m fun r ↦ m * ν ^ 2 * r ^ 2 / 2)) s t) x ↔
      x = 0 ∧ t - s ∉ AddSubgroup.zmultiples (2 * π / ν) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, h⟩ ↦ hx ▸
    isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator hm hν h⟩
  have hfix := (isFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator_iff
    (V := V) hm hν s t).1 hx.isFixedPt
  -- At a multiple of the period the flow is the identity, so `1 - dφ` vanishes.
  have h : t - s ∉ AddSubgroup.zmultiples (2 * π / ν) := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V × V)
    have hflow :=
      funext (timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator (V := V) hm hν s t)
    rw [hflow] at hx
    set L := isotropicOscillatorEvolution (V := V) m ν (t - s)
    have hinj := (L.hasFDerivAt.isNondegenerateFixedPt_iff_injective_id_sub hx.isFixedPt).1 hx
    refine hv (hinj (a₂ := 0) ?_)
    rw [map_zero, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ((isotropicOscillatorEvolution_eq_self_iff hm hν hv (t - s)).2 h).symm
  exact ⟨hfix.resolve_right h, h⟩

/-! ### The oscillator $`(\|q\|^2 + \|p\|^2) / 2` -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The isotropic oscillator of unit mass and unit frequency is $`(\|q\|^2 + \|p\|^2) / 2`. -/
theorem centralForceHamiltonian_one_one :
    (centralForceHamiltonian 1 fun r ↦ 1 * 1 ^ 2 * r ^ 2 / 2 : V × V → ℝ) =
      fun x ↦ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) / 2 := by
  ext ⟨q, p⟩
  simp only [centralForceHamiltonian_apply]
  ring

/-- *The only $`1`-periodic orbit of $`(\|q\|^2 + \|p\|^2) / 2` is the equilibrium.* The Hamiltonian
flow of $`(\|q\|^2 + \|p\|^2) / 2` on $`V \times V`, the isotropic oscillator of unit mass and unit
frequency, is the rotation of period $`2\pi`, so its only $`1`-periodic solution is the constant
curve at $`0`.
-/
theorem periodicSolutions_hamiltonianVectorField_unitOscillator :
    periodicSolutions (fun _ ↦ (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
        fun x ↦ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) / 2) 1 = {fun _ ↦ 0} := by
  rw [← centralForceHamiltonian_one_one]
  refine periodicSolutions_hamiltonianVectorField_isotropicOscillator one_ne_zero one_ne_zero
    fun ⟨n, hn⟩ ↦ (one_ne_zero : (1 : ℝ) ≠ 0) ?_
  -- `1 ∈ 2πℤ` would give `cos 1 = 1`, but `0` is the only such point of `(-2π, 2π)`.
  refine (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [two_le_pi])).1 ?_
  exact (cos_eq_one_iff 1).2 ⟨n, by simpa using hn⟩

/-- *The equilibrium of $`(\|q\|^2 + \|p\|^2) / 2` is a nondegenerate $`1`-periodic orbit.* The
origin is a nondegenerate fixed point of the time-one map of the Hamiltonian flow of
$`(\|q\|^2 + \|p\|^2) / 2` on $`V \times V`, the rotation through the angle $`1`. -/
theorem isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_unitOscillator :
    IsNondegenerateFixedPt 𝓘(ℝ, V × V) (timeDependentFlowOf (fun _ ↦
        (stdSymplecticForm (V := V)).constSmooth.hamiltonianVectorField
          fun x ↦ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) / 2) 0 1) 0 := by
  rw [← centralForceHamiltonian_one_one]
  refine isNondegenerateFixedPt_timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator
    one_ne_zero one_ne_zero fun ⟨n, hn⟩ ↦ (one_ne_zero : (1 : ℝ) ≠ 0) ?_
  -- `1 ∈ 2πℤ` would give `cos 1 = 1`, but `0` is the only such point of `(-2π, 2π)`.
  refine (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [two_le_pi])).1 ?_
  exact (cos_eq_one_iff 1).2 ⟨n, by simpa using hn⟩

/-- *The flow of $`(q^2 + p^2) / 2` on the plane is multiplication by $`e^{-it}`.* In the complex
coordinate $`z = q + i p` of the plane $`\mathbb{R} \times \mathbb{R}`, the time-{lean}`t` map of
the Hamiltonian flow of $`(q^2 + p^2) / 2`, the isotropic oscillator of unit mass and unit
frequency, is the rotation $`z \mapsto e^{-it} z`. -/
theorem timeDependentFlowOf_hamiltonianVectorField_unitOscillator_complex (t : ℝ) (z : ℂ) :
    Complex.equivRealProd.symm (timeDependentFlowOf (fun _ ↦
        (stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField
          fun x ↦ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) / 2) 0 t (Complex.equivRealProd z)) =
      Complex.exp (-(t * Complex.I)) * z := by
  rw [← centralForceHamiltonian_one_one,
    timeDependentFlowOf_hamiltonianVectorField_isotropicOscillator one_ne_zero one_ne_zero]
  apply Complex.ext <;>
    simp [isotropicOscillatorEvolution_apply, Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, add_comm]

end TauCeti
