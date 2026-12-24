/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Action
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Fibration
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Period.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Rotation
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The period lattice of the bound Kepler problem

A particle of mass $`m > 0` in a plane $`V`, with orthonormal basis $`b`, moving in the attractive
Kepler potential $`-\kappa / r`, $`\kappa > 0`, has the energy
$`H(q, p) = \|p\|^2 / (2m) - \kappa / \|q\|` and the angular momentum $`L(q, p) = q_1p_2 - q_2p_1`.
Over every open set $`U` of regular bound values $`(E, \mathcal{l})`, $`\mathcal{l} \ne 0` and
$`-m \kappa^2 / (2 \mathcal{l}^2) < E < 0`, the map $`F = (H, L)` is a regular Lagrangian torus
fibration ({name}`TauCeti.isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler`). This
file computes its period lattice $`\Lambda_c \subseteq T^*_c U`, the covectors at $`c` whose induced
flow on the fibre over $`c` is the identity
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice`).

The covector $`s \, dE + \theta \, d\mathcal{l}` acts on the fibre by the time-$`s` map of the
Kepler flow after the rotation of the plane by the angle $`\theta`, the time-$`\theta` map of the
flow of $`L`. Let $`x` be a state over $`c = (E, \mathcal{l})`.

* If the motion through the rotated state returns to $`x` after the time $`s`, then the distance
  $`\|q\|` and the pairing $`\langle q, p \rangle`, which the rotation does not change, return to
  their values at time $`0`. The motion is not circular, since $`E` lies above the circular energy,
  so its Runge–Lenz vector is nonzero and $`s` is a whole multiple of the Kepler period
  $`T(E) = 2\pi \sqrt{m / \kappa} a^{3/2}`, $`a = \kappa / (-2E)`
  ({name}`TauCeti.exists_int_eq_mul_of_forall_hasDerivAt_kepler`). After whole periods the motion is
  back at its start ({name}`TauCeti.periodic_of_forall_hasDerivAt_kepler`), so the rotation by
  $`\theta` fixes $`q \ne 0`, and $`\theta` is a whole multiple of $`2\pi`.
* Conversely the Kepler flow has period $`T(E)` and the rotations have period $`2\pi`.

So $`\Lambda_c` consists of the covectors $`j T(E) \, dE + k 2\pi \, d\mathcal{l}`,
$`j, k \in \mathbb{Z}` ({forward}`TauCeti.mem_periodLattice_kepler_iff`,
{forward}`TauCeti.periodLattice_kepler_eq_closure`). In terms of the radial action
$`I_r(E, \mathcal{l}) = \kappa \sqrt{m / (-2E)} - |\mathcal{l}|`, whose composite with $`F` is
{name}`TauCeti.keplerRadialAction` ({name}`TauCeti.keplerRadialAction_eq_comp`), the differential is
$`dI_r = (T(E) / 2\pi) \, dE - \operatorname{sign}(\mathcal{l}) \, d\mathcal{l}`, so $`\Lambda_c` is
spanned by $`2\pi \, dI_r` and $`2\pi \, d\mathcal{l}`
({forward}`TauCeti.periodLattice_kepler_eq_closure_fderiv`). So the radial action $`I_r` and the
signed angular action $`I_{\theta} = \mathcal{l}` are action variables of the fibration on each
component $`\mathcal{l} > 0`, $`\mathcal{l} < 0` of the regular bound values: $`2\pi \, dI_r` and
$`2\pi \, dI_{\theta}` form a basis of every period lattice.

## Main results

* {forward}`TauCeti.mem_periodLattice_kepler_iff`: a covector $`\alpha` is a period exactly when
  $`\alpha(e_0)` is a whole multiple of $`T(E)` and $`\alpha(e_1)` a whole multiple of $`2\pi`.
* {forward}`TauCeti.periodLattice_kepler_eq_closure`: the period lattice is spanned by $`T(E) \, dE`
  and $`2\pi \, d\mathcal{l}`.
* {forward}`TauCeti.periodLattice_kepler_eq_closure_fderiv`: the period lattice is spanned by
  $`2\pi \, dI_r` and $`2\pi \, d\mathcal{l}`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 50.
* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706.
-/

public section

noncomputable section

open Function Set TopologicalSpace Real
open scoped InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (b : OrthonormalBasis (Fin 2) ℝ V) {m κ : ℝ}

/-- An integral curve on an open subset {lean}`W` of the punctured phase space of the Hamiltonian
vector field of the restriction of {lean}`f`, for the restriction of the standard symplectic form,
solves Hamilton's equations for {lean}`f` in $`V \times V`. -/
private theorem hasDerivAt_coe_coe_of_isMIntegralCurve {W : Opens (puncturedPhaseSpace V)}
    {f : V × V → ℝ} {γ : ℝ → W}
    (hγ : IsMIntegralCurve γ (SmoothTwoForm.hamiltonianVectorField
      (SmoothForm.mpullback (Subtype.val : W → puncturedPhaseSpace V) contMDiff_subtypeVal
        (SmoothForm.mpullback (Subtype.val : puncturedPhaseSpace V → V × V) contMDiff_subtypeVal
          (stdSymplecticForm (V := V)).constSmooth))
      (fun y ↦ f (y : puncturedPhaseSpace V)))) (t : ℝ) :
    HasDerivAt (fun s ↦ ((γ s : puncturedPhaseSpace V) : V × V))
      ((stdSymplecticForm (V := V)).hamiltonianVectorField f (γ t : puncturedPhaseSpace V)) t :=
  (stdSymplecticForm (V := V)).hasDerivAt_coe_of_isMIntegralCurve
    (isMIntegralCurve_iff_isMIntegralCurveOn.2
      ((hγ.isMIntegralCurveOn univ).coe_of_hamiltonianVectorField_mpullback_subtype_val
        (f := f ∘ Subtype.val))) t

/-- *Kepler motions through a rotated bound state.* Let {lean}`X` be a state off the collision set
with regular bound value, and let {lean}`η` be a Kepler motion, defined for all time and avoiding
the centre, which starts at the rotation of {lean}`X` by the angle {lean}`θ`. Then {lean}`η` reaches
{lean}`X` at the time {lean}`s` exactly when {lean}`s` is a whole multiple of the Kepler period
$`2\pi \sqrt{m / \kappa} a^{3/2}` of the energy $`E = -\kappa / (2a)` of {lean}`X` and {lean}`θ` is
a whole multiple of $`2\pi`. -/
private theorem kepler_apply_eq_rotation_iff [Fact (Module.finrank ℝ V = 2)] (hm : 0 < m)
    (hκ : 0 < κ) {o : Orientation ℝ V (Fin 2)} (hb : b.toBasis.orientation = o) {η : ℝ → V × V}
    (hη : ∀ t, HasDerivAt η ((stdSymplecticForm (V := V)).hamiltonianVectorField
      (centralForceHamiltonian m fun r ↦ -κ / r) (η t)) t)
    (hηq : ∀ t, (η t).1 ≠ 0) {X : V × V} (hX : X.1 ≠ 0)
    (hXc : centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) X ∈ keplerBoundRegularValues m κ)
    {θ : ℝ} (hη0 : η 0 = (o.rotation θ X.1, o.rotation θ X.2)) (s : ℝ) :
    η s = X ↔ (∃ j : ℤ, s = j * (2 * π * √(m / κ) *
        (κ / (-2 * centralForceHamiltonian m (fun r ↦ -κ / r) X)) ^ (3 / 2 : ℝ))) ∧
      ∃ k : ℤ, θ = k * (2 * π) := by
  -- The rotated state has the same energy and angular momentum as `X`, a regular bound value.
  obtain ⟨hℓ, hEmin, hE⟩ := mem_keplerBoundRegularValues.1 hXc
  simp only [centralForceEnergyMomentumMap_zero, centralForceEnergyMomentumMap_one] at hℓ hEmin hE
  have ha : 0 < κ / (-2 * centralForceHamiltonian m (fun r ↦ -κ / r) X) :=
    div_pos hκ (by linarith)
  have hηE : centralForceHamiltonian m (fun r ↦ -κ / r) (η 0) =
      -κ / (2 * (κ / (-2 * centralForceHamiltonian m (fun r ↦ -κ / r) X))) := by
    rw [hη0, centralForceHamiltonian_linearIsometryEquiv]
    field_simp
  have hηL : angularMomentum (b 0) (b 1) (η 0) = angularMomentum (b 0) (b 1) X := by
    rw [hη0, angularMomentum_rotation b hb]
  have hηA : rungeLenz m κ (η 0) ≠ 0 := by
    rw [rungeLenz_ne_zero_iff_lt_centralForceHamiltonian b hm (hηq 0) (hηL ▸ hℓ), hηL, hη0,
      centralForceHamiltonian_linearIsometryEquiv]
    exact hEmin
  have hper := periodic_of_forall_hasDerivAt_kepler hm hκ ha hη hηq hηE
  constructor
  · intro heq
    -- The rotation preserves `‖q‖` and `⟪q, p⟫`, so `s` is a whole number of periods.
    obtain ⟨j, hj⟩ := exists_int_eq_mul_of_forall_hasDerivAt_kepler hm hκ ha hη hηq hηE hηA
      (s := s) (by rw [heq, hη0]; simp) (by rw [heq, hη0]; simp)
    refine ⟨⟨j, hj⟩, ?_⟩
    -- Returning after whole periods, the Kepler motion only undoes the rotation by `θ`.
    have h0 : η s = η 0 := by
      rw [hj]
      simpa using hper.int_mul j 0
    rw [heq, hη0] at h0
    rcases (o.rotation_eq_self_iff X.1 θ).1 (congrArg Prod.fst h0).symm with h | h
    · exact absurd h hX
    · obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.1 h
      exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  · rintro ⟨⟨j, hj⟩, k, hk⟩
    have hrot0 : ((θ : ℝ) : Real.Angle) = 0 :=
      Real.Angle.coe_eq_zero_iff.2 ⟨k, by rw [hk, zsmul_eq_mul]⟩
    have h0 := hper.int_mul j 0
    rw [zero_add, ← hj, hη0, hrot0] at h0
    simpa using h0

/-- *The periods of the joint flow of the Kepler energy and angular momentum.* Let {lean}`W` be an
open set of states off the collision set all of which have regular bound values, and let $`x \in W`
have energy $`E`. The vector {lean}`v` is a period of {lean}`x` for the joint Hamiltonian flow
action of $`F = (H, L)` on {lean}`W`, that is the time-$`v_0` map of the Kepler flow after the
rotation by the angle $`v_1` fixes {lean}`x`, exactly when $`v_0` is a whole multiple of the Kepler
period $`2\pi \sqrt{m / \kappa} a^{3/2}`, $`a = \kappa / (-2E)`, and $`v_1` is a whole multiple of
$`2\pi`. -/
private theorem mem_hamiltonianFlowStabilizer_kepler_iff (hm : 0 < m) (hκ : 0 < κ)
    {W : Opens (puncturedPhaseSpace V)}
    (hW : ∀ y : W, centralForceEnergyMomentumMap b m (fun r ↦ -κ / r)
      ((y : puncturedPhaseSpace V) : V × V) ∈ keplerBoundRegularValues m κ)
    {σ : SmoothTwoForm 𝓘(ℝ, V × V) W}
    (hσeq : σ = SmoothForm.mpullback (Subtype.val : W → puncturedPhaseSpace V)
      contMDiff_subtypeVal (SmoothForm.mpullback (Subtype.val : puncturedPhaseSpace V → V × V)
        contMDiff_subtypeVal (stdSymplecticForm (V := V)).constSmooth))
    (hσ : σ.IsSymplectic) {F : W → Fin 2 → ℝ}
    (hFeq : F = fun y : W ↦ centralForceEnergyMomentumMap b m (fun r ↦ -κ / r)
      ((y : puncturedPhaseSpace V) : V × V))
    (hF : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ) ∞ F)
    (hcomm : ∀ i j y, σ.poissonBracket (F · i) (F · j) y = 0)
    (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i))) (x : W)
    (v : Fin 2 → ℝ) :
    v ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc x ↔
      (∃ j : ℤ, v 0 = j * (2 * π * √(m / κ) * (κ / (-2 * centralForceHamiltonian m
        (fun r ↦ -κ / r) ((x : puncturedPhaseSpace V) : V × V))) ^ (3 / 2 : ℝ))) ∧
      ∃ k : ℤ, v 1 = k * (2 * π) := by
  subst hσeq hFeq
  have : Fact (Module.finrank ℝ V = 2) := ⟨by simp [Module.finrank_eq_card_basis b.toBasis]⟩
  set o : Orientation ℝ V (Fin 2) := b.toBasis.orientation with ho
  -- The axes of the action move along the Hamiltonian flows of `H` and `L` in `V × V`.
  have hcurve (i : Fin 2) (z : W) (t : ℝ) : HasDerivAt
      (fun s ↦ (((hσ.hamiltonianFlowAction hF hcomm hc (Pi.single i s)).toMul z :
        puncturedPhaseSpace V) : V × V))
      ((stdSymplecticForm (V := V)).hamiltonianVectorField
        (fun w ↦ centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) w i)
        (((hσ.hamiltonianFlowAction hF hcomm hc (Pi.single i t)).toMul z :
          puncturedPhaseSpace V) : V × V)) t := by
    have h := hσ.isMIntegralCurve_hamiltonianFlowAction_smul hF hcomm hc (Pi.single i 1) z
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, single_dotProduct, one_mul] at h
    exact hasDerivAt_coe_coe_of_isMIntegralCurve
      (f := fun w ↦ centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) w i) h t
  set X : V × V := ((x : puncturedPhaseSpace V) : V × V)
  -- The second axis rotates the plane.
  have hrot (t : ℝ) : (((hσ.hamiltonianFlowAction hF hcomm hc (Pi.single 1 t)).toMul x :
      puncturedPhaseSpace V) : V × V) = (o.rotation t X.1, o.rotation t X.2) := by
    have h := eq_rotation_of_forall_hasDerivAt_angularMomentum b ho.symm
      (fun s ↦ by simpa using hcurve 1 x s) t
    simpa [hσ.hamiltonianFlowAction_zero_apply] using h
  -- The first axis, started at the rotated state, is a Kepler motion `η`.
  set y := (hσ.hamiltonianFlowAction hF hcomm hc (Pi.single 1 (v 1))).toMul x with hy
  set η : ℝ → V × V := fun s ↦ (((hσ.hamiltonianFlowAction hF hcomm hc (Pi.single 0 s)).toMul y :
    puncturedPhaseSpace V) : V × V) with hηdef
  have hη (t : ℝ) : HasDerivAt η ((stdSymplecticForm (V := V)).hamiltonianVectorField
      (centralForceHamiltonian m fun r ↦ -κ / r) (η t)) t := by
    simpa using hcurve 0 y t
  have hηq (t : ℝ) : (η t).1 ≠ 0 := mem_puncturedPhaseSpace.1
    ((hσ.hamiltonianFlowAction hF hcomm hc (Pi.single 0 t)).toMul y : W).val.property
  have hη0 : η 0 = (o.rotation (v 1) X.1, o.rotation (v 1) X.2) := by
    simp [hηdef, hy, hrot]
  -- `v` acts by the flow of `H` for the time `v₀` after the rotation by `v₁`.
  have hAv : (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x =
      (hσ.hamiltonianFlowAction hF hcomm hc (Pi.single 0 (v 0))).toMul y := by
    have hv : v = Pi.single 0 (v 0) + Pi.single 1 (v 1) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [hσ.hamiltonianFlowAction_add_apply]
  rw [SmoothTwoForm.IsSymplectic.mem_hamiltonianFlowStabilizer, hAv, Subtype.ext_iff,
    Subtype.ext_iff]
  exact kepler_apply_eq_rotation_iff b hm hκ ho.symm hη hηq
    (mem_puncturedPhaseSpace.1 x.val.property) (hW x) hη0 (v 0)

/-- *The period lattice of the bound Kepler problem.* Let $`m, \kappa > 0` and let {lean}`U` be an
open set of regular bound values. At a value $`c = (E, \mathcal{l}) \in U`, a covector {lean}`α`
lies in the period lattice of the Lagrangian torus fibration $`(H, L)` over {lean}`U` exactly when
its coefficient of $`dE` is a whole multiple of the Kepler period
$`T(E) = 2\pi \sqrt{m / \kappa} a^{3/2}`, $`a = \kappa / (-2E)`, and its coefficient of
$`d\mathcal{l}` is a whole multiple of $`2\pi`. -/
theorem mem_periodLattice_kepler_iff (hm : 0 < m) (hκ : 0 < κ) {U : Opens (Fin 2 → ℝ)}
    (hU : U ≤ keplerBoundRegularValues m κ) (c : U) {α : (Fin 2 → ℝ) →L[ℝ] ℝ} :
    α ∈ (isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler b hm hκ hU).periodLattice
        ((((SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := V))
          ).mpullback_subtype_val _).mpullback_subtype_val _).isClosed) c ↔
      (∃ j : ℤ, α (Pi.single 0 1) =
        j * (2 * π * √(m / κ) * (κ / (-2 * (c : Fin 2 → ℝ) 0)) ^ (3 / 2 : ℝ))) ∧
      ∃ k : ℤ, α (Pi.single 1 1) = k * (2 * π) := by
  set h := isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler b hm hκ hU
  obtain ⟨x, rfl⟩ := h.surjective c
  have hκv : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ (Subtype.val : U → Fin 2 → ℝ) :=
    contMDiff_subtypeVal
  -- The covector `α` is the differential of `c ↦ v ⬝ᵥ c` for `vᵢ = α eᵢ`.
  set v : Fin 2 → ℝ := fun i ↦ α (Pi.single i 1) with hv
  have hα (w : Fin 2 → ℝ) : α w = v ⬝ᵥ w := by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    simp [hv, dotProduct, mul_comm]
  have hdα : mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (fun c : U ↦ v ⬝ᵥ (c : Fin 2 → ℝ))
      ⟨centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x.val.val, x.property⟩ = α := by
    rw [show (fun c : U ↦ v ⬝ᵥ (c : Fin 2 → ℝ)) = α ∘ Subtype.val from
      funext fun c ↦ (hα c).symm]
    exact α.mvfderiv_comp_subtype_val _
  rw [h.mem_periodLattice_iff_mem_hamiltonianFlowStabilizer _ _ hκv ⟨x, rfl⟩ v hdα]
  refine (mem_hamiltonianFlowStabilizer_kepler_iff b hm hκ (fun y ↦ hU y.property) rfl _ rfl _ _ _
    x v).trans ?_
  simp only [hv, centralForceEnergyMomentumMap_zero]

/-- *The period lattice of the bound Kepler problem is spanned by $`T \, dE` and
$`2\pi \, d\mathcal{l}`.* Let $`m, \kappa > 0` and let {lean}`U` be an open set of regular bound
values. At $`c = (E, \mathcal{l}) \in U` the period lattice of the Lagrangian torus fibration
$`(H, L)` over {lean}`U` is the lattice spanned by $`T(E) \, dE` and $`2\pi \, d\mathcal{l}`, for
the Kepler period $`T(E) = 2\pi \sqrt{m / \kappa} a^{3/2}`, $`a = \kappa / (-2E)`. -/
theorem periodLattice_kepler_eq_closure (hm : 0 < m) (hκ : 0 < κ) {U : Opens (Fin 2 → ℝ)}
    (hU : U ≤ keplerBoundRegularValues m κ) (c : U) :
    (isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler b hm hκ hU).periodLattice
        ((((SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := V))
          ).mpullback_subtype_val _).mpullback_subtype_val _).isClosed) c =
      AddSubgroup.closure
        {(2 * π * √(m / κ) * (κ / (-2 * (c : Fin 2 → ℝ) 0)) ^ (3 / 2 : ℝ)) •
            (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ),
          (2 * π) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)} := by
  ext α
  rw [mem_periodLattice_kepler_iff b hm hκ hU c, AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨⟨j, hj⟩, k, hk⟩
    refine ⟨j, k, ContinuousLinearMap.ext fun w ↦ ?_⟩
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp [Fin.sum_univ_two, hj, hk, zsmul_eq_mul]
    ring
  · rintro ⟨j, k, rfl⟩
    refine ⟨⟨j, ?_⟩, k, ?_⟩ <;> simp [zsmul_eq_mul]

/-- *The period lattice of the bound Kepler problem is spanned by $`2\pi \, dI_r` and
$`2\pi \, d\mathcal{l}`.* Let $`m, \kappa > 0` and let {lean}`U` be an open set of regular bound
values. At $`c \in U` the period lattice of the Lagrangian torus fibration $`(H, L)` over {lean}`U`
is the lattice spanned by $`2\pi \, dI_r` and $`2\pi \, d\mathcal{l}`, where
$`I_r(E, \mathcal{l}) = \kappa \sqrt{m / (-2E)} - |\mathcal{l}|` is the radial action, so that
$`I_r \circ (H, L)` is {name}`TauCeti.keplerRadialAction`
({name}`TauCeti.keplerRadialAction_eq_comp`), and $`\mathcal{l}` is the signed angular action
$`I_{\theta}`. So $`I_r` and $`I_{\theta}` are action variables of the fibration: $`2\pi` times
their differentials form a basis of every period lattice. -/
theorem periodLattice_kepler_eq_closure_fderiv (hm : 0 < m) (hκ : 0 < κ)
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerBoundRegularValues m κ) (c : U) :
    (isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler b hm hκ hU).periodLattice
        ((((SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := V))
          ).mpullback_subtype_val _).mpullback_subtype_val _).isClosed) c =
      AddSubgroup.closure
        {(2 * π) • fderiv ℝ (fun c : Fin 2 → ℝ ↦ κ * √(m / (-2 * c 0)) - |c 1|) c,
          (2 * π) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)} := by
  obtain ⟨hℓ, -, hE⟩ := mem_keplerBoundRegularValues.1 (hU c.property)
  set E := (c : Fin 2 → ℝ) 0 with hEdef
  set p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  set p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  -- `dI_r = Ω_r⁻¹ dE - sign(ℓ) dℓ`, with `2π Ω_r⁻¹ = T(E)`.
  have hd : HasFDerivAt (fun c : Fin 2 → ℝ ↦ κ * √(m / (-2 * c 0)) - |c 1|)
      ((κ * √(m / (-2 * E)) / (-2 * E)) • p₀ - (SignType.sign ((c : Fin 2 → ℝ) 1) : ℝ) • p₁)
      c := by
    have h := (((hasDerivAt_sqrt_div m (x := -2 * E) (by linarith)).comp_hasFDerivAt
      (c : Fin 2 → ℝ) (p₀.hasFDerivAt.const_mul (-2))).const_mul κ).sub
      ((hasDerivAt_abs hℓ).comp_hasFDerivAt (c : Fin 2 → ℝ) p₁.hasFDerivAt)
    refine h.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 2
    field_simp
  have hT : 2 * π * (κ * √(m / (-2 * E)) / (-2 * E)) =
      2 * π * √(m / κ) * (κ / (-2 * E)) ^ (3 / 2 : ℝ) := by
    rw [mul_sqrt_div_div_eq_sqrt_mul_rpow_kepler hm hκ hE]
    ring
  rw [hd.fderiv, periodLattice_kepler_eq_closure b hm hκ hU c, ← hEdef]
  -- The sign of `ℓ` is a unit, so it changes the basis by an integral shear.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = SignType.sign ((c : Fin 2 → ℝ) 1) := by
    rcases hℓ.lt_or_gt with h | h
    · exact ⟨-1, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  have hshear : (2 * π) • ((κ * √(m / (-2 * E)) / (-2 * E)) • p₀ -
      (SignType.sign ((c : Fin 2 → ℝ) 1) : ℝ) • p₁) =
      (2 * π * √(m / κ) * (κ / (-2 * E)) ^ (3 / 2 : ℝ)) • p₀ + (-n) • ((2 * π) • p₁) := by
    rw [← hT, ← hn, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg]
    module
  ext α
  rw [AddSubgroup.mem_closure_pair, AddSubgroup.mem_closure_pair, hshear]
  constructor
  · rintro ⟨j, k, rfl⟩
    exact ⟨j, k + j * n, by module⟩
  · rintro ⟨j, k, rfl⟩
    exact ⟨j, k - j * n, by module⟩

end TauCeti
