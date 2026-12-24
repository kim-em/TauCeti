/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Period.Lattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Global action–angle coordinates of the bound Kepler problem

A particle of mass $`m > 0` in a plane $`V`, with orthonormal basis $`b`, moving in the attractive
Kepler potential $`-\kappa / r`, $`\kappa > 0`, has the energy
$`H(q, p) = \|p\|^2 / (2m) - \kappa / \|q\|` and the angular momentum $`L(q, p) = q_1p_2 - q_2p_1`.
Over every open set $`U` of regular bound values $`(E, \mathcal{l})`, $`\mathcal{l} \ne 0` and
$`-m \kappa^2 / (2 \mathcal{l}^2) < E < 0`, the map $`F = (H, L)` is a regular Lagrangian torus
fibration ({name}`TauCeti.isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler`), and its
period lattice is spanned by $`2\pi\, dI_r` and $`2\pi\, d\mathcal{l}`
({name}`TauCeti.periodLattice_kepler_eq_closure_fderiv`), where
$`I_r = \kappa \sqrt{m / (-2E)} - |\mathcal{l}|` is the radial action and
$`I_{\theta} = \mathcal{l}` the signed angular action.

This file shows that these actions are the actions of *global action–angle coordinates*: there is an
injective local diffeomorphism $`\Phi` from the states over $`U` into the cotangent bundle
$`T\cdot T^2` of the torus $`T^2 = (\mathbb{R} / 2\pi\mathbb{Z})^2` which pulls the canonical
symplectic form back to the standard symplectic form, and whose actions are $`(I_r, I_{\theta})`
({forward}`TauCeti.exists_injective_actionAngle_centralForceEnergyMomentumMap_kepler`). This holds
over the whole set of regular bound values, across both of its components $`\mathcal{l} > 0` and
$`\mathcal{l} < 0`, and in particular over each of them.

The chart comes from Duistermaat's criterion
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_injective_actionAngle_iff)}`exists_injective_actionAngle_iff`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`). Its
hypotheses are checked as follows.

* *The actions.* The map
  $`a(E, \mathcal{l}) = (\kappa \sqrt{m / (-2E)} - |\mathcal{l}|, \mathcal{l})` is smooth on the
  regular bound values, where $`E < 0` and $`\mathcal{l} \ne 0`, and it is injective, since
  $`\mathcal{l}` is its second coordinate and $`E \mapsto \kappa \sqrt{m / (-2E)}` is injective on
  $`E < 0`.
* *Exact periods.* The period lattice at $`c` is spanned by $`2\pi\, dI_r` and
  $`2\pi\, d\mathcal{l}`, the values at $`c` of $`2\pi` times the differentials of the two
  coordinates of $`a`.
* *A Lagrangian section.* The _pericentre state_ ({forward}`TauCeti.keplerPeriapsisState`)
  $`s(E, \mathcal{l}) = (r_- b_0, (\mathcal{l} / r_-) b_1)`, for the pericentre radius $`r_-` of
  $`(E, \mathcal{l})` ({name}`TauCeti.keplerPeriapsisRadius`), has energy $`E` and angular momentum
  $`\mathcal{l}` ({forward}`TauCeti.centralForceEnergyMomentumMap_keplerPeriapsisState`). Its
  position stays on the line of $`b_0` and its momentum on the line of $`b_1`, and these lines are
  orthogonal, so the standard symplectic form $`\langle q, p' \rangle - \langle p, q' \rangle`
  vanishes on any two of its tangent vectors: $`s` is a smooth Lagrangian section of $`F` over $`U`,
  so the Lagrangian class of the fibration vanishes.

## Main definitions

* {forward}`TauCeti.keplerPeriapsisState`: the state at the pericentre with a given energy and
  angular momentum.

## Main results

* {forward}`TauCeti.centralForceEnergyMomentumMap_keplerPeriapsisState`: the pericentre state has
  the prescribed energy and angular momentum.
* {forward}`TauCeti.contDiffAt_keplerPeriapsisState`,
  {forward}`TauCeti.stdSymplecticForm_fderiv_keplerPeriapsisState_eq_zero`: on the regular bound
  values the pericentre state is smooth, and everywhere the standard symplectic form vanishes on its
  tangent vectors.
* {forward}`TauCeti.exists_lagrangian_section_centralForceEnergyMomentumMap_kepler`: the pericentre
  states form a smooth Lagrangian section of the bound Kepler fibration.
* {forward}`TauCeti.exists_injective_actionAngle_centralForceEnergyMomentumMap_kepler`: global
  action–angle coordinates of the bound Kepler problem, with actions $`(I_r, I_{\theta})`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 49 and 50.
* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706.
-/

public section

noncomputable section

open Function Set TopologicalSpace Real
open TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : OrthonormalBasis (Fin 2) ℝ V) {m κ : ℝ}

/-! ### The pericentre state -/

/-- The *pericentre state* of the Kepler problem with mass {lean}`m` and coupling {lean}`κ` at the
value $`c = (E, \mathcal{l})`: the state $`(r_- b_0, (\mathcal{l} / r_-) b_1)` at the pericentre
radius $`r_-`, given by {name}`TauCeti.keplerPeriapsisRadius` at $`m`, $`\kappa`, $`\mathcal{l}`,
$`E`, with position along $`b_0` and momentum along $`b_1`. For a bound value it has energy $`E` and
angular momentum $`\mathcal{l}`
({forward}`TauCeti.centralForceEnergyMomentumMap_keplerPeriapsisState`). -/
def keplerPeriapsisState (m κ : ℝ) (c : Fin 2 → ℝ) : V × V :=
  (keplerPeriapsisRadius m κ (c 1) (c 0) • b 0,
    (c 1 / keplerPeriapsisRadius m κ (c 1) (c 0)) • b 1)

/-- The position of the pericentre state is $`r_- b_0`. -/
@[simp]
theorem keplerPeriapsisState_fst (m κ : ℝ) (c : Fin 2 → ℝ) :
    (keplerPeriapsisState b m κ c).1 = keplerPeriapsisRadius m κ (c 1) (c 0) • b 0 :=
  (rfl)

/-- The momentum of the pericentre state is $`(\mathcal{l} / r_-) b_1`. -/
@[simp]
theorem keplerPeriapsisState_snd (m κ : ℝ) (c : Fin 2 → ℝ) :
    (keplerPeriapsisState b m κ c).2 = (c 1 / keplerPeriapsisRadius m κ (c 1) (c 0)) • b 1 :=
  (rfl)

/-- The pericentre state of a bound value is off the collision set: its position has the
positive length $`r_-`. -/
theorem keplerPeriapsisState_fst_ne_zero (hm : 0 < m) (hκ : 0 < κ) {c : Fin 2 → ℝ}
    (hℓ : c 1 ≠ 0) (hmin : -(m * κ ^ 2) / (2 * c 1 ^ 2) ≤ c 0) (hE : c 0 < 0) :
    (keplerPeriapsisState b m κ c).1 ≠ 0 :=
  smul_ne_zero (kepler_turningRadii_pos_le hm hκ hℓ hmin hE).1.ne' (b.orthonormal.ne_zero 0)

/-- *The pericentre state has the prescribed energy and angular momentum.* For $`m, \kappa > 0` and
a value $`c = (E, \mathcal{l})` with $`\mathcal{l} \ne 0` and
$`-m \kappa^2 / (2 \mathcal{l}^2) \le E < 0`, the state $`(r_- b_0, (\mathcal{l} / r_-) b_1)` has
energy $`E` and angular momentum $`\mathcal{l}`: its angular momentum is
$`r_- (\mathcal{l} / r_-) = \mathcal{l}`, and its energy is the effective potential
$`\mathcal{l}^2 / (2 m r_-^2) - \kappa / r_-`, which takes the value $`E` at the turning radius
$`r_-`. -/
theorem centralForceEnergyMomentumMap_keplerPeriapsisState (hm : 0 < m) (hκ : 0 < κ)
    {c : Fin 2 → ℝ} (hℓ : c 1 ≠ 0) (hmin : -(m * κ ^ 2) / (2 * c 1 ^ 2) ≤ c 0) (hE : c 0 < 0) :
    centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) (keplerPeriapsisState b m κ c) = c := by
  set r := keplerPeriapsisRadius m κ (c 1) (c 0) with hr
  have hr0 : 0 < r := (kepler_turningRadii_pos_le hm hκ hℓ hmin hE).1
  have hV : effectivePotential m (c 1) (fun r ↦ -κ / r) r = c 0 :=
    (effectivePotential_kepler_eq_iff hm hκ hℓ hmin hE hr0).2 (Or.inl rfl)
  rw [← Prod.mk.eta (p := keplerPeriapsisState b m κ c)]
  funext i
  fin_cases i
  · -- The energy is the effective potential at the radius `r₋`.
    rw [effectivePotential_apply] at hV
    simp only [Fin.zero_eta, Fin.isValue, centralForceEnergyMomentumMap_zero,
      centralForceHamiltonian_apply, keplerPeriapsisState_fst, keplerPeriapsisState_snd, ← hr,
      norm_smul, OrthonormalBasis.norm_eq_one, mul_one, norm_div, Real.norm_eq_abs, abs_of_pos hr0]
    rw [← hV, div_pow, sq_abs]
    field_simp
  · simp [← hr, inner_smul_left, b.inner_eq_ite]
    field_simp

/-- *The pericentre radius is smooth* as a function of the value $`(E, \mathcal{l})` on the regular
bound values, where the discriminant $`\kappa^2 + 2 E \mathcal{l}^2 / m` is positive and $`E \ne 0`.
-/
theorem contDiffAt_keplerPeriapsisRadius (hm : 0 < m) {c : Fin 2 → ℝ}
    (hc : c ∈ keplerBoundRegularValues m κ) :
    ContDiffAt ℝ ∞ (fun c : Fin 2 → ℝ ↦ keplerPeriapsisRadius m κ (c 1) (c 0)) c := by
  obtain ⟨hℓ, hmin, hE⟩ := mem_keplerBoundRegularValues.1 hc
  have hd : 0 < κ ^ 2 + 2 * c 0 * c 1 ^ 2 / m := by
    have hbound := (div_lt_iff₀ (by positivity : 0 < 2 * c 1 ^ 2)).1 hmin
    have : 0 < (m * κ ^ 2 + 2 * c 0 * c 1 ^ 2) / m := div_pos (by linarith) hm
    rwa [add_div, mul_div_cancel_left₀ _ hm.ne'] at this
  have hE' : -2 * c 0 ≠ 0 := by simpa using hE.ne
  simp only [keplerPeriapsisRadius_def]
  fun_prop (disch := first | exact hd.ne' | exact hE')

/-- *The pericentre state is smooth* on the regular bound values. -/
theorem contDiffAt_keplerPeriapsisState (hm : 0 < m) (hκ : 0 < κ) {c : Fin 2 → ℝ}
    (hc : c ∈ keplerBoundRegularValues m κ) :
    ContDiffAt ℝ ∞ (keplerPeriapsisState b m κ) c := by
  obtain ⟨hℓ, hmin, hE⟩ := mem_keplerBoundRegularValues.1 hc
  have hr := contDiffAt_keplerPeriapsisRadius (κ := κ) hm hc
  exact (hr.smul contDiffAt_const).prodMk (((contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 c).div hr
    (kepler_turningRadii_pos_le hm hκ hℓ hmin.le hE).1.ne').smul contDiffAt_const)

/-- *The pericentre states are isotropic.* The differential of
$`c \mapsto (r_- b_0, (\mathcal{l} / r_-) b_1)` takes values in the product of the line of $`b_0`
with the line of $`b_1`, which are orthogonal, so the standard symplectic form
$`\langle q, p' \rangle - \langle p, q' \rangle` vanishes on any two of its values. Where the map is
not differentiable its {name}`fderiv` is zero, so this holds at every value {lean}`c`. -/
theorem stdSymplecticForm_fderiv_keplerPeriapsisState_eq_zero (m κ : ℝ) (c v w : Fin 2 → ℝ) :
    stdSymplecticForm (fderiv ℝ (keplerPeriapsisState b m κ) c v)
      (fderiv ℝ (keplerPeriapsisState b m κ) c w) = 0 := by
  by_cases hd : DifferentiableAt ℝ (keplerPeriapsisState b m κ) c
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  set S := keplerPeriapsisState b m κ
  set r : (Fin 2 → ℝ) → ℝ := fun c ↦ keplerPeriapsisRadius m κ (c 1) (c 0)
  set g : (Fin 2 → ℝ) → ℝ := fun c ↦ c 1 / r c
  -- The coefficients `r₋` and `ℓ / r₋` are the inner products of the position with `b₀` and of
  -- the momentum with `b₁`, so they are differentiable together with the pericentre state.
  have hr : DifferentiableAt ℝ r c := by
    have h : r = fun c ↦ ⟪(S c).1, b 0⟫_ℝ := by funext c; simp [S, r, inner_smul_left]
    exact h ▸ hd.fst.inner ℝ (differentiableAt_const _)
  have hg : DifferentiableAt ℝ g c := by
    have h : g = fun c ↦ ⟪(S c).2, b 1⟫_ℝ := by funext c; simp [S, g, r, inner_smul_left]
    exact h ▸ hd.snd.inner ℝ (differentiableAt_const _)
  have hS : HasFDerivAt S
      (((fderiv ℝ r c).smulRight (b 0)).prod ((fderiv ℝ g c).smulRight (b 1))) c :=
    (hr.hasFDerivAt.smul_const (b 0)).prodMk (hg.hasFDerivAt.smul_const (b 1))
  rw [hS.fderiv, stdSymplecticForm_apply]
  simp [inner_smul_left, inner_smul_right, b.inner_eq_ite]

/-! ### Global action–angle coordinates -/

variable [FiniteDimensional ℝ V]

local instance keplerActionAngleTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- *A Lagrangian section of the bound Kepler fibration.* Let $`m, \kappa > 0` and let {lean}`U` be
an open set of regular bound values. The pericentre states
$`c \mapsto (r_- b_0, (\mathcal{l} / r_-) b_1)` form a smooth section $`s` of the energy–momentum
map $`(H, L)` over {lean}`U`, from {lean}`U` to the states off the collision set lying over
{lean}`U`, along which the standard symplectic form pulls back to zero. So the Lagrangian class of
the Lagrangian torus fibration $`(H, L)` over {lean}`U` vanishes. -/
theorem exists_lagrangian_section_centralForceEnergyMomentumMap_kepler (hm : 0 < m) (hκ : 0 < κ)
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerBoundRegularValues m κ) :
    ∃ (s : U → U.comap ⟨centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
          (Subtype.val : puncturedPhaseSpace V → V × V),
          (isIntegrableSystem_centralForceEnergyMomentumMap b hm.ne'
            (contDiffOn_kepler_potential κ)).contMDiff.continuous⟩)
      (hs : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, V × V) ∞ s),
      (∀ c, centralForceEnergyMomentumMap b m (fun r ↦ -κ / r)
          ((s c : puncturedPhaseSpace V) : V × V) = c) ∧
        SmoothForm.mpullback s hs (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
            (stdSymplecticForm (V := V)).constSmooth)) = 0 := by
  have hval (c : U) := mem_keplerBoundRegularValues.1 (hU c.property)
  have hF (c : U) : centralForceEnergyMomentumMap b m (fun r ↦ -κ / r)
      (keplerPeriapsisState b m κ c) = c :=
    centralForceEnergyMomentumMap_keplerPeriapsisState b hm hκ (hval c).1 (hval c).2.1.le
      (hval c).2.2
  set s : U → U.comap ⟨centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
      (Subtype.val : puncturedPhaseSpace V → V × V),
      (isIntegrableSystem_centralForceEnergyMomentumMap b hm.ne'
        (contDiffOn_kepler_potential κ)).contMDiff.continuous⟩ := fun c ↦
    ⟨⟨keplerPeriapsisState b m κ c, mem_puncturedPhaseSpace.2 <|
      keplerPeriapsisState_fst_ne_zero b hm hκ (hval c).1 (hval c).2.1.le (hval c).2.2⟩,
      Opens.mem_comap.2 (by simp [hF c])⟩
  -- The section, read in the phase space, is the pericentre state.
  have hcomp : (Subtype.val ∘ Subtype.val ∘ s : U → V × V) =
      keplerPeriapsisState b m κ ∘ Subtype.val :=
    rfl
  have hS : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, V × V) ∞
      (keplerPeriapsisState b m κ ∘ (Subtype.val : U → Fin 2 → ℝ)) := fun c ↦
    (contDiffAt_keplerPeriapsisState b hm hκ (hU c.property)).contMDiffAt.comp c
      contMDiff_subtypeVal.contMDiffAt
  have hs : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, V × V) ∞ s := by
    rw [← ContMDiff.subtypeVal_comp_iff, ← ContMDiff.subtypeVal_comp_iff, hcomp]
    exact hS
  refine ⟨s, hs, hF, SmoothBundleForm.ext_eval₂ fun c v w ↦ ?_⟩
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback, SmoothForm.eval₂_mpullback,
    SmoothBundleForm.eval₂_zero, hcomp, Manifold.mfderiv_comp_subtype_val_apply,
    Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv]
  exact (SymplecticForm.constSmooth_apply _ _ _ _).trans
    (stdSymplecticForm_fderiv_keplerPeriapsisState_eq_zero b m κ c v w)

/-- The actions $`(E, \mathcal{l}) \mapsto (\kappa \sqrt{m / (-2E)} - |\mathcal{l}|, \mathcal{l})`
of the bound Kepler problem: the radial action and the signed angular action as functions of the
energy and the angular momentum. -/
private def keplerActionMap (m κ : ℝ) (c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![κ * √(m / (-2 * c 0)) - |c 1|, c 1]

/-- The actions are smooth on the regular bound values, where $`E < 0` and $`\mathcal{l} \ne 0`. -/
private theorem contDiffAt_keplerActionMap (hm : m ≠ 0) {c : Fin 2 → ℝ}
    (hc : c ∈ keplerBoundRegularValues m κ) : ContDiffAt ℝ ∞ (keplerActionMap m κ) c := by
  obtain ⟨hℓ, -, hE⟩ := mem_keplerBoundRegularValues.1 hc
  have hE' : -2 * c 0 ≠ 0 := by simpa using hE.ne
  have hs : m / (-2 * c 0) ≠ 0 := div_ne_zero hm hE'
  refine contDiffAt_pi.2 fun i ↦ ?_
  fin_cases i
  · simp only [keplerActionMap, Fin.zero_eta, Matrix.cons_val_zero]
    refine ContDiffAt.sub ?_ (ContDiffAt.abs ?_ hℓ) <;>
      fun_prop (disch := first | exact hE' | exact hs)
  · simp only [keplerActionMap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

/-- The actions are injective on the regular bound values: $`\mathcal{l}` is the second action, and
$`E \mapsto \kappa \sqrt{m / (-2E)}` is injective on $`E < 0`. -/
private theorem keplerActionMap_injOn (hm : 0 < m) (hκ : 0 < κ) :
    InjOn (keplerActionMap m κ) (keplerBoundRegularValues m κ) := by
  intro c hc c' hc' h
  obtain ⟨-, -, hE⟩ := mem_keplerBoundRegularValues.1 hc
  obtain ⟨-, -, hE'⟩ := mem_keplerBoundRegularValues.1 hc'
  have h1 : c 1 = c' 1 := by simpa [keplerActionMap] using congrFun h 1
  have h0 := congrFun h 0
  simp only [keplerActionMap, Fin.isValue, Matrix.cons_val_zero, h1, sub_left_inj,
    mul_right_inj' hκ.ne'] at h0
  rw [Real.sqrt_inj (div_pos hm (by linarith)).le (div_pos hm (by linarith)).le,
    div_eq_div_iff (by linarith) (by linarith)] at h0
  have h0' : c 0 = c' 0 := by nlinarith
  funext i
  fin_cases i
  · exact h0'
  · exact h1

/-- The differential of the {lean}`j`-th action on {lean}`U` is that of the {lean}`j`-th coordinate
of the action map. -/
private theorem mfderiv_keplerActionMap_comp_subtypeVal_apply (hm : m ≠ 0)
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerBoundRegularValues m κ) (c : U) (j : Fin 2)
    (v : Fin 2 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (keplerActionMap m κ ∘ Subtype.val) c v j =
      fderiv ℝ (fun x : Fin 2 → ℝ ↦ keplerActionMap m κ x j) c v := by
  have hA := ((contDiffAt_keplerActionMap hm (hU c.property)).differentiableAt
    (by simp)).hasFDerivAt
  rw [(hasFDerivAt_pi'.1 hA j).fderiv]
  refine (congrFun ((Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, Fin 2 → ℝ))
    (J := 𝓘(ℝ, Fin 2 → ℝ)) (f := keplerActionMap m κ) (x := c) v).trans
      (hA.mfderiv_apply v)) j).trans ?_
  rw [NormedSpace.fromTangentSpace_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  exact congrArg (fun u ↦ fderiv ℝ (keplerActionMap m κ) c u j)
    (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) _ v)

/-- The covectors $`2\pi da_j` of the actions $`a = (I_r, \mathcal{l})` on {lean}`U` are
$`2\pi\, dI_r` and $`2\pi\, d\mathcal{l}`. -/
private theorem smul_proj_comp_mfderiv_keplerActionMap (hm : m ≠ 0) {U : Opens (Fin 2 → ℝ)}
    (hU : U ≤ keplerBoundRegularValues m κ) (c : U) :
    (fun j ↦ (2 * π) • ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (keplerActionMap m κ ∘ Subtype.val) c) :
          (Fin 2 → ℝ) →L[ℝ] ℝ)) =
      ![(2 * π) • fderiv ℝ (fun c : Fin 2 → ℝ ↦ κ * √(m / (-2 * c 0)) - |c 1|) c,
        (2 * π) • ContinuousLinearMap.proj 1] := by
  funext j
  -- The composites are typed through the tangent spaces of `Fin 2 → ℝ`, which are `Fin 2 → ℝ`
  -- only up to definitional unfolding, so `smul_apply` and `comp_apply` cannot rewrite them; each
  -- value is restated through `change`.
  fin_cases j <;> ext v
  · change 2 * π * mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        (keplerActionMap m κ ∘ Subtype.val) c v 0 =
      2 * π * fderiv ℝ (fun c : Fin 2 → ℝ ↦ κ * √(m / (-2 * c 0)) - |c 1|) c v
    rw [mfderiv_keplerActionMap_comp_subtypeVal_apply hm hU]
    simp [keplerActionMap]
  · change 2 * π * mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        (keplerActionMap m κ ∘ Subtype.val) c v 1 = 2 * π * v 1
    have h1 : (fun x : Fin 2 → ℝ ↦ keplerActionMap m κ x 1) = fun x ↦ x 1 := by
      funext x
      simp [keplerActionMap]
    rw [mfderiv_keplerActionMap_comp_subtypeVal_apply hm hU, h1,
      (hasFDerivAt_apply 1 (c : Fin 2 → ℝ)).fderiv, ContinuousLinearMap.proj_apply]

/-- *The bound Kepler problem has global action–angle coordinates.* Let $`m, \kappa > 0` and let
{lean}`U` be an open set of regular bound values $`(E, \mathcal{l})`, $`\mathcal{l} \ne 0` and
$`-m \kappa^2 / (2 \mathcal{l}^2) < E < 0`, for instance
{lean}`TauCeti.keplerBoundRegularValues m κ` itself, with both of its components $`\mathcal{l} > 0`
and $`\mathcal{l} < 0`. On the open set of states off the collision set lying over {lean}`U` there
is an injective local diffeomorphism $`\Phi` into the cotangent bundle of the torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^2` which pulls the canonical symplectic form back to the standard
symplectic form, and whose actions are the radial action $`I_r = \kappa \sqrt{m / (-2H)} - |L|`
({name}`TauCeti.keplerRadialAction`) and the signed angular action $`I_{\theta} = L`. -/
theorem exists_injective_actionAngle_centralForceEnergyMomentumMap_kepler (hm : 0 < m) (hκ : 0 < κ)
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerBoundRegularValues m κ) :
    ∃ (Φ : U.comap ⟨centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
          (Subtype.val : puncturedPhaseSpace V → V × V),
          (isIntegrableSystem_centralForceEnergyMomentumMap b hm.ne'
            (contDiffOn_kepler_potential κ)).contMDiff.continuous⟩ →
        CotangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (Fin 2 → AddCircle (2 * π)))
      (hΦ : IsLocalDiffeomorph 𝓘(ℝ, V × V)
        ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (Fin 2 → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (Fin 2 → AddCircle (2 * π))) =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
            (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
              (stdSymplecticForm (V := V)).constSmooth) ∧
        ∀ y, CotangentBundle.torusActions (2 * π) (Φ y) =
          ![keplerRadialAction b m κ ((y : puncturedPhaseSpace V) : V × V),
            angularMomentum (b 0) (b 1) ((y : puncturedPhaseSpace V) : V × V)] := by
  set h := isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler b hm hκ hU
  have hσc := (((SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := V))
    ).mpullback_subtype_val (puncturedPhaseSpace V)).mpullback_subtype_val
    (U.comap ⟨_, (isIntegrableSystem_centralForceEnergyMomentumMap b hm.ne'
      (contDiffOn_kepler_potential κ)).contMDiff.continuous⟩)).isClosed
  have ha : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ (keplerActionMap m κ ∘ Subtype.val :
      U → Fin 2 → ℝ) := fun c ↦
    (contDiffAt_keplerActionMap hm.ne' (hU c.property)).contMDiffAt.comp c
      contMDiff_subtypeVal.contMDiffAt
  have hinj : Injective (keplerActionMap m κ ∘ Subtype.val : U → Fin 2 → ℝ) :=
    fun c c' hcc' ↦ Subtype.ext (keplerActionMap_injOn hm hκ (hU c.property) (hU c'.property) hcc')
  -- The period lattice, spanned by `2π dI_r` and `2π dℓ`, is spanned by the `2π da_j`.
  have hΛ (c : U) : h.periodLattice hσc c = AddSubgroup.closure (range fun j ↦
      (2 * π) • ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (keplerActionMap m κ ∘ Subtype.val) c) :
          (Fin 2 → ℝ) →L[ℝ] ℝ)) := by
    rw [periodLattice_kepler_eq_closure_fderiv b hm hκ hU c,
      smul_proj_comp_mfderiv_keplerActionMap hm.ne' hU c, Matrix.range_cons_cons_empty]
  obtain ⟨s, hsm, hs, hsσ⟩ :=
    exists_lagrangian_section_centralForceEnergyMomentumMap_kepler b hm hκ hU
  obtain ⟨Φ, hΦ, hΦi, hΦσ, hΦa⟩ := (h.exists_injective_actionAngle_iff (2 * π) hσc
    (a := keplerActionMap m κ ∘ Subtype.val) (by simp)).2
      ⟨ha, hinj, hΛ, s, hsm, fun c ↦ Subtype.ext (hs c), hsσ⟩
  refine ⟨Φ, hΦ, hΦi, hΦσ, fun y ↦ ?_⟩
  rw [hΦa y]
  funext i
  fin_cases i <;> simp [keplerActionMap, keplerRadialAction_apply]

end TauCeti
