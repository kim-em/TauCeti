/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.MeasureTheory.Integral.Bochner.Alternating
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.MeasureTheory.Function.Jacobian.Alternating
import scripts.DocRoles

set_option doc.verso true

/-!
# The oriented integration current of a Euclidean open set

Let $`E` be a real vector space of finite dimension $`m` with an orientation $`o`, and let $`\Omega`
be an open subset of $`E`. The _integration current_ $`[[\Omega]]` of $`\Omega` is the top-degree
current $`\omega \mapsto \int_{\Omega} \omega`, a continuous linear functional on the test
$`m`-forms
$`\mathcal{D}^{n}(\Omega, E [\textstyle\bigwedge^{\mathrm{Fin}\, m}]\to_L[\mathbb{R}]\, \mathbb{R})`.
In coordinates, for any basis $`b` of $`E` with orientation $`o`,
$`[[\Omega]]\,\omega = \int \omega(x)(b)\, d\mu_b(x)`, the integral of the
coefficient of $`\omega` in the basis $`b` against the Haar measure normalized by $`b`. This does
not depend on the choice of $`b`: the factor $`\det_b(b')` ({name}`Module.Basis.det` of $`b` applied
to $`b'`) by which the coefficient changes and the factor $`|\det_b(b')|^{-1}` by which the measure
changes cancel for bases of the same orientation ({name}`Module.Basis.integral_signed_apply_eq`). No
inner product or choice of measure on $`E` is needed to define $`[[\Omega]]`; only the Borel
structure enters. Continuity comes from Mathlib's {name}`TestFunction.integralAgainstBilinCLM`.

This is the comparison current of the constancy theorem: on a connected open set, a top-degree
current with zero boundary is a constant multiple of $`[[\Omega]]`. Here we prove that $`[[\Omega]]`
itself has zero boundary, $`[[\Omega]] (d \omega) = 0`, which is Stokes' theorem for compactly
supported forms on an open set; that reversing the orientation negates it; that it is compatible
with extending test forms by zero from a smaller open set; and its normalizations in degree zero and
on inner product spaces.

The integration current is natural under changes of coordinates. If $`\Phi : E \to E` is smooth on
$`\Omega`, maps $`\Omega` injectively onto $`\Omega'`, and is proper from $`\Omega` to $`\Omega'`,
then the pushforward $`\Phi_\# [[\Omega]] = [[\Omega]] \circ \Phi^*` along the pullback of test
forms {name}`TestFunction.pullbackCLM` is $`[[\Omega']]` when the Jacobian determinant of $`\Phi` is
nonnegative on $`\Omega`, and $`-[[\Omega']]` when it is nonpositive. This is the change of
variables formula $`\int_\Omega \Phi^* \omega = \pm \int_{\Omega'} \omega` for compactly supported
top-degree forms. The Jacobian may vanish at some points, as for $`x \mapsto x^3`. On a preconnected
$`\Omega` on which the Jacobian does not vanish, its sign is constant, so
$`\Phi_\# [[\Omega]] = \pm [[\Omega']]`. The maps are self-maps of $`E`, as are the transition maps
between charts with values in a model space.

## Main declarations

* {forward}`Orientation.integrationCurrent`: the oriented integration current $`[[\Omega]]` of
  $`\Omega` for the orientation $`o`.
* {forward}`Orientation.integrationCurrent_apply`:
  $`[[\Omega]]\,\omega = \int \omega(x)(b)\, d\mu_b(x)`, where $`\mu_b` is the Haar measure
  {name}`Module.Basis.addHaar` of $`b` for every basis $`b` of orientation $`o`;
  {forward}`Orientation.integrationCurrent_apply_eq_signBasis_mul` computes it in an arbitrary
  basis.
* {forward}`Orientation.integrationCurrent_apply_eq_integral_volume`: on an inner product space,
  $`[[\Omega]]\,\omega = \int \omega(x)(b)\, dx` against the volume for every positively oriented
  orthonormal basis $`b`.
* {forward}`Orientation.integrationCurrent_neg`: $`[[\Omega]]` changes sign with the orientation.
* {forward}`Orientation.integrationCurrent_comp_extDerivCLM`: $`[[\Omega]]` has zero boundary,
  $`[[\Omega]] \circ d = 0`.
* {forward}`Orientation.integrationCurrent_monoCLM`: restriction to a smaller open set.
* {forward}`Orientation.integrationCurrent_positiveOrientation_apply`: in dimension zero, the
  positively oriented point is the Dirac current at the origin.
* {forward}`Orientation.integrationCurrent_pullbackCLM`: change of variables,
  $`[[\Omega]](\Phi^* \omega) = \varepsilon\, [[\Omega']]\,\omega` when the Jacobian determinant of
  $`\Phi` has the sign $`\varepsilon = \pm1` on $`\Omega`;
  {forward}`Orientation.integrationCurrent_pullbackCLM_of_nonneg` and
  {forward}`Orientation.integrationCurrent_pullbackCLM_of_nonpos` are the two cases.
* {forward}`Orientation.integrationCurrent_comp_pullbackCLM`: the pushforward $`\Phi_\# [[\Omega]]`
  is $`\varepsilon [[\Omega']]`.
* {forward}`Orientation.exists_integrationCurrent_comp_pullbackCLM_eq_smul`: on a preconnected
  $`\Omega` with nonvanishing Jacobian, $`\Phi_\# [[\Omega]] = \pm [[\Omega']]`.

## References

* H. Federer, _Geometric Measure Theory_, §4.1.7.
* J. M. Lee, _Introduction to Smooth Manifolds_, second edition, Chapter 16 (including the
  diffeomorphism invariance of the integral of a form).
-/

public section

namespace Orientation

open MeasureTheory TopologicalSpace TestFunction Module
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω Ω' : Opens E} {m : ℕ} {n : ℕ∞}

/-- The *oriented integration current* $`[[\Omega]]` of an open set {lean}`Ω` of an oriented real
vector space {lean}`E` of dimension {lean}`m`: the continuous linear functional
$`\omega \mapsto \int_{\Omega} \omega` on test {lean}`m`-forms on {lean}`Ω`. For any basis $`b` of
orientation {lean}`o` it is $`\omega \mapsto \int \omega(x)(b)\, d\mu_b(x)`
({forward}`Orientation.integrationCurrent_apply`). If {lean}`m` is not the dimension of {lean}`E`,
it is zero. -/
noncomputable def integrationCurrent (o : Orientation ℝ E (Fin m)) (Ω : Opens E) :
    𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  if h : finrank ℝ E = m then
    letI b := finBasisOfFinrankEq ℝ E h
    (o.signBasis b : ℝ) •
      integralAgainstBilinCLM
        (ContinuousLinearMap.mul ℝ ℝ ∘L ContinuousAlternatingMap.apply ℝ E ℝ ⇑b)
        b.addHaar (fun _ ↦ (1 : ℝ))
  else 0

/-- The integration current $`[[\Omega]]` evaluated on a test top form {lean}`ω`, computed in an
arbitrary basis {lean}`b`: it is the integral of the coefficient $`\omega x b` against the Haar
measure normalized by {lean}`b`, multiplied by the sign {lean}`o.signBasis b` of {lean}`b` relative
to the orientation {lean}`o`. -/
theorem integrationCurrent_apply_eq_signBasis_mul (o : Orientation ℝ E (Fin m)) (Ω : Opens E)
    (b : Basis (Fin m) ℝ E) (ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω ω = (o.signBasis b : ℝ) * ∫ x, ω x b ∂b.addHaar := by
  have h : finrank ℝ E = m := by simpa using finrank_eq_card_basis b
  rw [← (finBasisOfFinrankEq ℝ E h).integral_signed_apply_eq o b]
  simp only [integrationCurrent, h, ↓reduceDIte, FunLike.coe_smul, Pi.smul_apply,
    integralAgainstBilinCLM_eq_integral ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _)]
  simp

/-- The integration current $`[[\Omega]]` evaluated on a test top form {lean}`ω` is the integral of
the coefficient $`\omega x b` against the Haar measure normalized by {lean}`b`, for every basis
{lean}`b` of the given orientation. -/
theorem integrationCurrent_apply (o : Orientation ℝ E (Fin m)) (Ω : Opens E)
    (b : Basis (Fin m) ℝ E) (hb : b.orientation = o) (ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω ω = ∫ x, ω x b ∂b.addHaar := by
  subst hb
  simp [integrationCurrent_apply_eq_signBasis_mul _ Ω b]

/-- On a finite-dimensional inner product space, the integration current $`[[\Omega]]` evaluated on
a test top form {lean}`ω` is the integral of $`\omega x b` against the volume, for every orthonormal
basis {lean}`b` of the given orientation. -/
theorem integrationCurrent_apply_eq_integral_volume {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (o : Orientation ℝ F (Fin m)) (b : OrthonormalBasis (Fin m) ℝ F)
    (hb : b.toBasis.orientation = o) (ω : 𝓓^{n}(Ω, F [⋀^Fin m]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω ω = ∫ x, ω x b ∂volume := by
  rw [integrationCurrent_apply o Ω b.toBasis hb, b.addHaar_eq_volume, b.coe_toBasis]

/-- The integration current vanishes when the degree is not the dimension of the space. -/
theorem integrationCurrent_eq_zero_of_finrank_ne (o : Orientation ℝ E (Fin m)) (Ω : Opens E)
    (h : finrank ℝ E ≠ m) :
    (o.integrationCurrent Ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ) = 0 := by
  simp [integrationCurrent, h]

/-- *Orientation reversal*: the integration current of the opposite orientation is the negative
of the integration current. -/
@[simp]
theorem integrationCurrent_neg (o : Orientation ℝ E (Fin m)) (Ω : Opens E) :
    ((-o).integrationCurrent Ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      -o.integrationCurrent Ω := by
  by_cases h : finrank ℝ E = m
  · ext ω
    let b := finBasisOfFinrankEq ℝ E h
    simp [integrationCurrent_apply_eq_signBasis_mul _ Ω b]
  · simp [integrationCurrent_eq_zero_of_finrank_ne _ Ω h]

/-- *Stokes' theorem for test forms*: the integration current annihilates every exact test
form. -/
@[simp]
theorem integrationCurrent_extDerivCLM {k : ℕ} (o : Orientation ℝ E (Fin (k + 1)))
    (Ω : Opens E) (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω (extDerivCLM ω) = 0 := by
  by_cases h : finrank ℝ E = k + 1
  · let b := finBasisOfFinrankEq ℝ E h
    rw [integrationCurrent_apply_eq_signBasis_mul o Ω b]
    simp_rw [extDerivCLM_apply]
    rw [(b.integral_extDeriv_eq_zero (ω.contDiff.of_le (by simp)) ω.hasCompactSupport).2,
      mul_zero]
  · simp [integrationCurrent_eq_zero_of_finrank_ne o Ω h]

/-- The integration current has *zero boundary*: $`[[\Omega]] \circ d = 0`. -/
theorem integrationCurrent_comp_extDerivCLM {k : ℕ} (o : Orientation ℝ E (Fin (k + 1)))
    (Ω : Opens E) :
    o.integrationCurrent Ω ∘L (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) = 0 := by
  ext ω
  simp

/-- The integration current is compatible with restriction: on a test form extended by zero from
a smaller open set {lean}`Ω'`, the integration current of {lean}`Ω` is that of {lean}`Ω'`. -/
@[simp]
theorem integrationCurrent_monoCLM (o : Orientation ℝ E (Fin m)) (h : Ω' ≤ Ω)
    (ω : 𝓓^{n}(Ω', E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω (monoCLM ℝ ω : 𝓓^{n}(Ω, E [⋀^Fin m]→L[ℝ] ℝ)) =
      o.integrationCurrent Ω' ω := by
  by_cases hm : finrank ℝ E = m
  · let b := finBasisOfFinrankEq ℝ E hm
    rw [integrationCurrent_apply_eq_signBasis_mul o Ω b,
      integrationCurrent_apply_eq_signBasis_mul o Ω' b]
    simp [monoCLM_apply, h]
  · simp [integrationCurrent_eq_zero_of_finrank_ne o _ hm]

/-- *Degree zero*: on a zero-dimensional space, the integration current of the positive
orientation is the Dirac current at the origin. -/
theorem integrationCurrent_positiveOrientation_apply [Subsingleton E] (Ω : Opens E)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin 0]→L[ℝ] ℝ)) :
    (positiveOrientation : Orientation ℝ E (Fin 0)).integrationCurrent Ω ω = ω 0 ![] := by
  let b : Basis (Fin 0) ℝ E := Basis.empty E
  rw [integrationCurrent_apply _ Ω b (Basis.orientation_isEmpty b), b.addHaar_eq_dirac,
    integral_dirac, Matrix.empty_eq b]

section Pullback

variable {Φ : E → E} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set E, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ Φ ⁻¹' K)}

/-- *Change of variables for the integration current*: if {lean}`Φ` maps {lean}`Ω` injectively onto
{lean}`Ω'` and its Jacobian determinant has the sign $`\varepsilon = \pm1` on {lean}`Ω` (it may
vanish), then $`[[\Omega]](\Phi^* \omega) = \varepsilon\, [[\Omega']]\,\omega` for every test top
form {lean}`ω` on {lean}`Ω'`. -/
theorem integrationCurrent_pullbackCLM (o : Orientation ℝ E (Fin m)) (hinj : Set.InjOn Φ Ω)
    (himage : Φ '' Ω = Ω') (ε : ℤˣ)
    (hε : ∀ x ∈ Ω, (fderiv ℝ Φ x).det = ε * |(fderiv ℝ Φ x).det|)
    (ω : 𝓓(Ω', E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω (pullbackCLM Φ hΦ hΦp ω) = ε * o.integrationCurrent Ω' ω := by
  by_cases hm : finrank ℝ E = m
  swap
  · simp [integrationCurrent_eq_zero_of_finrank_ne o _ hm]
  let b := finBasisOfFinrankEq ℝ E hm
  have hεε : ((ε : ℤ) : ℝ) * ε = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  -- The signed Jacobian change of variables on `Ω`, with source sign `ε` and target sign `1`.
  have hcov := integral_image_signed_apply_basis_eq_integral_pullback (μ := b.addHaar) b
    Ω.isOpen.measurableSet
    (fun x hx ↦ ((hΦ.differentiableOn (by simp) x hx).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun _ ↦ ε) (fun _ ↦ 1)
    (fun x hx ↦ by
      rw [Units.val_one, Int.cast_one, mul_one, ← ContinuousLinearMap.det]
      linear_combination ((ε : ℤ) : ℝ) * hε x hx + |(fderiv ℝ Φ x).det| * hεε) ω
  simp only [Units.val_one, Int.cast_one, one_mul] at hcov
  -- Both coefficient integrals over `E` are integrals over the open sets carrying the tests.
  have hsource : ∫ x, pullbackCLM Φ hΦ hΦp ω x b ∂b.addHaar =
      ∫ x in Ω, (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) b ∂b.addHaar := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    congr 1
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have htarget : ∫ y, ω y b ∂b.addHaar = ∫ y in Φ '' Ω, ω y b ∂b.addHaar := by
    rw [himage]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ by simp [ω.zero_on_compl hy])).symm
  rw [integrationCurrent_apply_eq_signBasis_mul o Ω b,
    integrationCurrent_apply_eq_signBasis_mul o Ω' b, hsource, htarget, hcov, integral_const_mul]
  linear_combination -(o.signBasis b : ℝ) * (∫ x in Ω,
    (ω (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) b ∂b.addHaar) * hεε

/-- *Diffeomorphism invariance of the integration current*: if {lean}`Φ` maps {lean}`Ω` injectively
onto {lean}`Ω'` and its Jacobian determinant has the sign $`\varepsilon = \pm1` on {lean}`Ω`, then
the pushforward $`\Phi_\# [[\Omega]] = [[\Omega]] \circ \Phi^*` is $`\varepsilon [[\Omega']]`. -/
theorem integrationCurrent_comp_pullbackCLM (o : Orientation ℝ E (Fin m))
    (hinj : Set.InjOn Φ Ω) (himage : Φ '' Ω = Ω') (ε : ℤˣ)
    (hε : ∀ x ∈ Ω, (fderiv ℝ Φ x).det = ε * |(fderiv ℝ Φ x).det|) :
    o.integrationCurrent Ω ∘L pullbackCLM Φ hΦ hΦp = (ε : ℝ) • o.integrationCurrent Ω' := by
  ext ω
  exact integrationCurrent_pullbackCLM o hinj himage ε hε ω

/-- *Change of variables, orientation-preserving case*: if {lean}`Φ` maps {lean}`Ω` injectively onto
{lean}`Ω'` with nonnegative Jacobian determinant, then
$`[[\Omega]](\Phi^* \omega) = [[\Omega']]\,\omega`. -/
theorem integrationCurrent_pullbackCLM_of_nonneg (o : Orientation ℝ E (Fin m))
    (hinj : Set.InjOn Φ Ω) (himage : Φ '' Ω = Ω') (hdet : ∀ x ∈ Ω, 0 ≤ (fderiv ℝ Φ x).det)
    (ω : 𝓓(Ω', E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω (pullbackCLM Φ hΦ hΦp ω) = o.integrationCurrent Ω' ω := by
  simpa using integrationCurrent_pullbackCLM o hinj himage 1
    (fun x hx ↦ by simp [abs_of_nonneg (hdet x hx)]) ω

/-- *Change of variables, orientation-reversing case*: if {lean}`Φ` maps {lean}`Ω` injectively onto
{lean}`Ω'` with nonpositive Jacobian determinant, then
$`[[\Omega]](\Phi^* \omega) = -[[\Omega']]\,\omega`. -/
theorem integrationCurrent_pullbackCLM_of_nonpos (o : Orientation ℝ E (Fin m))
    (hinj : Set.InjOn Φ Ω) (himage : Φ '' Ω = Ω') (hdet : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≤ 0)
    (ω : 𝓓(Ω', E [⋀^Fin m]→L[ℝ] ℝ)) :
    o.integrationCurrent Ω (pullbackCLM Φ hΦ hΦp ω) = -o.integrationCurrent Ω' ω := by
  simpa using integrationCurrent_pullbackCLM o hinj himage (-1)
    (fun x hx ↦ by simp [abs_of_nonpos (hdet x hx)]) ω

/-- *Diffeomorphism invariance on a preconnected domain*: if {lean}`Φ` maps a preconnected {lean}`Ω`
injectively onto {lean}`Ω'` and its Jacobian determinant does not vanish on {lean}`Ω`, then the
pushforward $`\Phi_\# [[\Omega]]` is $`[[\Omega']]` or $`-[[\Omega']]`. -/
theorem exists_integrationCurrent_comp_pullbackCLM_eq_smul (o : Orientation ℝ E (Fin m))
    (hΩ : IsPreconnected (Ω : Set E)) (hinj : Set.InjOn Φ Ω) (himage : Φ '' Ω = Ω')
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0) :
    ∃ ε : ℤˣ, o.integrationCurrent Ω ∘L pullbackCLM Φ hΦ hΦp =
      (ε : ℝ) • o.integrationCurrent Ω' := by
  have hcont : ContinuousOn (fun x ↦ (fderiv ℝ Φ x).det) Ω :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΦ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp))
  rcases hΩ.eq_or_eq_neg_of_sq_eq hcont hcont.abs (fun x _ ↦ by simp [sq_abs])
      (fun hx ↦ abs_ne_zero.2 (hdet _ hx)) with h | h
  · refine ⟨1, integrationCurrent_comp_pullbackCLM o hinj himage 1 fun x hx ↦ ?_⟩
    rw [Units.val_one, Int.cast_one, one_mul]
    exact h hx
  · refine ⟨-1, integrationCurrent_comp_pullbackCLM o hinj himage (-1) fun x hx ↦ ?_⟩
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact h hx

end Pullback

end Orientation
