/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.ModularForms.BinaryForms
public import TauCeti.NumberTheory.ModularForms.GeodesicIntegral.BetweenCusps
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.MvPolynomial.Conjugation
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Integral
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import scripts.DocRoles

set_option doc.verso true

/-!
# The period integral of a cusp form against a binary form

Let $`f` be a cusp form of weight $`k = w + 2` on an arithmetic subgroup and $`P` a binary form of
degree $`w` with coefficients in a commutative semiring $`R` mapping to $`\mathbb{C}`. The *period
integrand* is the one-form $`f(z) P(z, 1) dz`, and its integrals

$`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`

along the geodesics between cusps $`\alpha, \beta \in \mathbb{P}^1(\mathbb{Q})` are the *periods* of
$`f`. They are the values of the period pairing between cusp forms and modular symbols, under which
the symbol $`\{\alpha, \beta\} \otimes P` is sent to the integral above; the pairing itself, its
descent to the coinvariants $`\mathbb{M}_w(\Gamma; R)` and its Hecke equivariance are built on the
results of this file.

Two facts about the integrand are established. First, its *transformation law* under a matrix
$`g \in \operatorname{GL}(2, \mathbb{Q})` of positive determinant: substituting
$`z \mapsto g \cdot z` in $`f(z) P(z, 1) dz` produces
$`(\det g)^{-w} \cdot (f \mid[k] g)(z) \cdot P(az + b, cz + d) dz`, and for
$`\gamma \in \operatorname{SL}(2, \mathbb{Z})` this is the one-form of $`f \mid[k] \gamma` against
$`P \mid \gamma`, the right action of {name}`TauCeti.binaryFormRep`. This is what makes the periods
compatible with the relation
$`\{\gamma\alpha, \gamma\beta\} \otimes P = \{\alpha, \beta\} \otimes (P \mid \gamma)` defining
modular symbols. Second, *absolute convergence*: both endpoints of the geodesic are cusps, and the
integrand is integrable along the whole geodesic. Moving each endpoint to $`i\infty` reduces this to
the exponential decay of a cusp form there, which beats the polynomial growth of $`P`. The same
estimate, uniform on vertical strips, gives the hypotheses of
{name}`TauCeti.cuspIntegral_add_adjacent`, so the periods are *additive*:
$`\int_{\gamma}^{\beta} + \int_{\beta}^{\alpha} = \int_{\gamma}^{\alpha}`, the analytic form of the
relation $`\{\alpha, \beta\} + \{\beta, \gamma\} = \{\alpha, \gamma\}` of modular symbols. Third,
the *reflection* $`J = \operatorname{diag}(-1, 1)`, of determinant $`-1`: the slash by it is the
conjugate form $`\tau \mapsto \operatorname{conj}(f(-\operatorname{conj}(\tau)))`, and the periods
of the conjugate form are, up to sign, the conjugates of the periods of $`f` against the reflected
binary form with conjugated coefficients. Only the statements through {name}`TauCeti.binaryFormRep`
on $`R` need $`R` to be a ring.

## Main definitions

* {forward}`TauCeti.ModularSymbols.periodIntegrand` applied to $`f` and $`P`: the function
  $`z \mapsto f(z) \cdot P(z, 1)` on $`\mathbb{H}`.

## Main results

* {forward}`TauCeti.ModularSymbols.periodIntegrand_add_left`,
  {forward}`TauCeti.ModularSymbols.periodIntegrand_sum_left`,
  {forward}`TauCeti.ModularSymbols.periodIntegrand_smul_left`: the integrand is $`\mathbb{C}`-linear
  in the function, so that the periods define a linear map on cusp forms.
* {forward}`TauCeti.ModularSymbols.periodIntegrand_add_right`,
  {forward}`TauCeti.ModularSymbols.periodIntegrand_smul_right`: the integrand is $`R`-linear in the
  binary form, so that the periods extend linearly to the module of modular symbols, and
  {forward}`TauCeti.ModularSymbols.periodIntegrand_mapHomogeneousSubmodule`: it does not change when
  the coefficients of the form are mapped into $`\mathbb{C}`.
* {forward}`TauCeti.ModularSymbols.periodIntegrand_slash_apply`: the weight-$`2` slash of the
  integrand by a rational matrix $`g` of positive determinant is
  $`(\det g)^{-w} \cdot (f \mid[k] g)(\tau) \cdot P(a\tau + b, c\tau + d)`.
* {forward}`TauCeti.ModularSymbols.mdifferentiable_periodIntegrand`: the integrand of a holomorphic
  $`f` is holomorphic.
* {forward}`TauCeti.ModularSymbols.integrableOn_resToImagAxis_periodIntegrand_slash`: *absolute
  convergence* of the period integral of a cusp form of weight $`w + 2` against a binary form of
  degree $`w` along the geodesic between any two distinct cusps.
* {forward}`TauCeti.ModularSymbols.integrableOn_periodIntegrand_ray`: in every weight, the period
  integrand of a cusp form is integrable along every vertical ray.
* {forward}`TauCeti.ModularSymbols.tendsto_periodIntegrand_slash`: the slashed integrand tends to
  $`0` at $`i\infty` uniformly on vertical strips;
  {forward}`TauCeti.ModularSymbols.tendsto_periodIntegrand`: so does the integrand itself, in every
  weight.
* {forward}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_add_adjacent`: *additivity* of the
  periods,
  $`\int_{\alpha}^{\beta} f(z) P(z, 1) dz + \int_{\beta}^{\gamma} f(z) P(z, 1) dz = \int_{\alpha}^{\gamma} f(z) P(z, 1) dz`.
* {forward}`TauCeti.ModularSymbols.cuspIntegral_mul_sub_pow`: the period
  $`\int_{\alpha}^{\beta} f(z) (z - \tau)^w dz` is a polynomial in $`\tau` whose coefficients are
  the periods $`\int_{\alpha}^{\beta} f(z) z^j dz`.
* {forward}`TauCeti.ModularSymbols.periodIntegrand_slash_mapGL`: for
  $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`, slashing the integrand of $`f` against $`P` by
  $`\gamma` gives the integrand of $`f \mid[k] \gamma` against $`P \mid \gamma`.
* {forward}`TauCeti.ModularSymbols.geodesicIntegral_mapGL_mul_periodIntegrand`: the transformation
  law
  $`\int_{\gamma\beta}^{\gamma\alpha} f(z) P(z, 1) dz = \int_{\beta}^{\alpha} (f \mid[k] \gamma)(z) (P \mid \gamma)(z, 1) dz`
  for $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`, and
  {forward}`TauCeti.ModularSymbols.geodesicIntegral_mapGL_mul_periodIntegrand_of_mem`: its form for
  $`\gamma` in the level of $`f`, and
  {forward}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_mapGL_smul_of_mem`: the same between
  arbitrary cusps,
  $`\int_{\gamma\beta}^{\gamma\alpha} f(z) P(z, 1) dz = \int_{\beta}^{\alpha} f(z) (P \mid \gamma)(z, 1) dz`.
* {forward}`TauCeti.ModularSymbols.periodIntegrand_slash_ratJ`,
  {forward}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_slash_ratJ`: the integrand and the
  periods of the conjugate form $`\tau \mapsto \operatorname{conj}(f(-\operatorname{conj}(\tau)))`,
  the slash by the rational reflection $`J = \operatorname{diag}(-1, 1)`, against a binary form $`P`
  with coefficients in any commutative semiring $`S` with an {name}`Algebra` structure over $`S` on
  $`\mathbb{C}`,
  $`\int_a^b \operatorname{conj}(f(-\operatorname{conj}(z))) P(z, 1) dz = -\operatorname{conj}\left(\int_{-a}^{-b} f(z) (\operatorname{conj}(P))(-z, 1) dz\right)`,
  where $`\operatorname{conj}(P)` has the conjugate coefficients;
  {forward}`TauCeti.ModularSymbols.periodIntegrand_slash_ratJ_of_real`,
  {forward}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_slash_ratJ_of_real`: the same with
  $`P` in place of $`\operatorname{conj}(P)` when conjugation fixes the coefficients.
* {forward}`TauCeti.ModularSymbols.periodIntegrand_adjugate_slash`: for an integral matrix $`\delta`
  of positive determinant, slashing the integrand of $`f` against
  $`P \mid \operatorname{adj}(\delta)` by $`\delta` gives the integrand of $`f \mid[k] \delta`
  against $`P`, and {forward}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_slash`: the
  resulting substitution
  $`\int_{\beta}^{\alpha} (f \mid[k] \delta)(z) P(z, 1) dz = \int_{\delta\beta}^{\delta\alpha} f(z) (P \mid \operatorname{adj}(\delta))(z, 1) dz`,
  the adjunction between the slash action on forms and the action of integral matrices on modular
  symbols that underlies the Hecke equivariance of the period pairing.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §8.2, (8.2.15)–(8.2.16).
* Y. I. Manin, _Parabolic points and zeta functions of modular curves_, Izv. Akad. Nauk SSSR
  Ser. Mat. *36* (1972), 19–66, §1.
* R. Pollack, _Overconvergent modular symbols_, Arizona Winter School 2011 lecture notes, §2.7,
  for the period symbol of a cusp form.
* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §2.1, for the involution $`\iota`.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §4.6, for the conjugate form $`f_{\rho}`.
-/

public section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory ModularGroup
  MulOpposite MvPolynomial Set Topology
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Pointwise

namespace TauCeti.ModularSymbols

variable {R : Type*} {w : ℕ}

section CommSemiring

variable [CommSemiring R] [Algebra R ℂ]

/-- The *period integrand* $`z \mapsto f(z) \cdot P(z, 1)` of a function
$`f : \mathbb{H} \to \mathbb{C}` against a binary form {lean}`P` of degree {lean}`w`: the one-form
$`f(z) P(z, 1) dz` whose integrals along geodesics between cusps are the periods of {lean}`f`. -/
noncomputable def periodIntegrand (f : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) R w) : ℍ → ℂ :=
  fun z ↦ f z * aeval ![(z : ℂ), 1] (P : MvPolynomial (Fin 2) R)

@[simp]
theorem periodIntegrand_apply (f : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) R w) (z : ℍ) :
    periodIntegrand f P z = f z * aeval ![(z : ℂ), 1] (P : MvPolynomial (Fin 2) R) := by
  rw [periodIntegrand]

/-- The period integrand of the zero function vanishes. -/
@[simp]
theorem periodIntegrand_zero_left (P : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand (0 : ℍ → ℂ) P = 0 := by
  funext z
  simp

/-- The period integrand is additive in the function. -/
@[simp]
theorem periodIntegrand_add_left (f g : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand (f + g) P = periodIntegrand f P + periodIntegrand g P := by
  funext z
  simp [add_mul]

/-- The period integrand commutes with finite sums of functions. -/
@[simp]
theorem periodIntegrand_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand (∑ i ∈ s, f i) P = ∑ i ∈ s, periodIntegrand (f i) P := by
  funext z
  simp [Finset.sum_mul]

/-- The period integrand is $`\mathbb{C}`-linear in the function. -/
@[simp]
theorem periodIntegrand_smul_left (c : ℂ) (f : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand (c • f) P = c • periodIntegrand f P := by
  funext z
  simp [mul_assoc]

/-- The period integrand against the zero form vanishes. -/
@[simp]
theorem periodIntegrand_zero_right (f : ℍ → ℂ) :
    periodIntegrand f (0 : homogeneousSubmodule (Fin 2) R w) = 0 := by
  funext z
  simp

/-- The period integrand is additive in the binary form. -/
@[simp]
theorem periodIntegrand_add_right (f : ℍ → ℂ) (P Q : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand f (P + Q) = periodIntegrand f P + periodIntegrand f Q := by
  funext z
  simp [mul_add]

/-- The period integrand is {lean}`R`-linear in the binary form. -/
@[simp]
theorem periodIntegrand_smul_right (f : ℍ → ℂ) (r : R) (P : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand f (r • P) = r • periodIntegrand f P := by
  funext z
  simp [Algebra.smul_def, mul_left_comm]

/-- Mapping the coefficients of the binary form into $`\mathbb{C}` does not change the period
integrand. -/
@[simp]
theorem periodIntegrand_mapHomogeneousSubmodule (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand f (mapHomogeneousSubmodule (algebraMap R ℂ) w P) = periodIntegrand f P := by
  funext z
  rw [periodIntegrand_apply, periodIntegrand_apply, coe_mapHomogeneousSubmodule_apply,
    aeval_map_algebraMap]

/-! ### The transformation law -/

/-- *The transformation law of the period integrand.* Slashing $`f(z) P(z, 1)` in weight $`2` by a
rational matrix {lean}`g` of positive determinant gives
$`(\det g)^{-w} \cdot (f \mid[k] g)(\tau) \cdot P(a\tau + b, c\tau + d)`, where $`k = w + 2` and
$`a\tau + b`, $`c\tau + d` are the numerator and denominator of the Möbius action of {lean}`g`: the
factors $`(c\tau + d)` of the two slashes combine with the homogeneity of {lean}`P` in degree
{lean}`w`. -/
theorem periodIntegrand_slash_apply {k : ℤ} (hk : k = w + 2) (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) (τ : ℍ) :
    (periodIntegrand f P ∣[(2 : ℤ)] g) τ =
      ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ (-(w : ℤ)) * (f ∣[k] g) τ *
        aeval ![num (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) τ,
          denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g) τ]
          (P : MvPolynomial (Fin 2) R) := by
  subst hk
  set g' := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g with hg'
  have hdet' : (g' : Matrix (Fin 2) (Fin 2) ℝ).det = ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℝ) := by
    rw [hg', Matrix.GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      eq_ratCast]
  have hdetpos : 0 < (g'.det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hdet']
    exact_mod_cast hg
  have hden : denom g' τ ≠ 0 := denom_ne_zero g' τ
  have hD : ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  -- homogeneity: `P(aτ + b, cτ + d) = (cτ + d) ^ w · P(g • τ, 1)`
  have hP : aeval ![num g' τ, denom g' τ] (P : MvPolynomial (Fin 2) R) =
      denom g' τ ^ w * aeval ![((g' • τ : ℍ) : ℂ), 1] (P : MvPolynomial (Fin 2) R) := by
    have h := ((mem_homogeneousSubmodule w _).mp P.property).aeval_smul_of_algebra ![((g' • τ : ℍ) :
        ℂ), 1]
      (denom g' τ)
    rw [smul_eq_mul] at h
    rw [← h]
    congr 1
    ext i
    fin_cases i
    · simp [coe_smul_of_det_pos hdetpos]
      field_simp
    · simp
  rw [ModularForm.rat_slash_apply_of_det_pos _ hg, ModularForm.rat_slash_apply_of_det_pos _ hg,
    periodIntegrand_apply, ← hg', hP]
  simp only [Matrix.GeneralLinearGroup.val_det_apply]
  have hcast : ((((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℝ)) : ℂ) =
      ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) := by norm_cast
  rw [hdet', abs_of_pos (by exact_mod_cast hg), hcast]
  -- the determinant and denominator exponents combine as `-w + (w + 1) = 1` and
  -- `-(w + 2) + w = -2`
  have e1 : ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ (-(w : ℤ)) *
      ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ ((w : ℤ) + 2 - 1) =
        ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ ((2 : ℤ) - 1) := by
    rw [← zpow_add₀ hD]
    congr 1
    ring
  have e2 : denom g' τ ^ (-((w : ℤ) + 2)) * denom g' τ ^ w = denom g' τ ^ (-(2 : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hden]
    congr 1
    ring
  calc _ = (((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ (-(w : ℤ)) *
        ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ ((w : ℤ) + 2 - 1)) *
        (denom g' τ ^ (-((w : ℤ) + 2)) * denom g' τ ^ w) * f (g' • τ) *
        aeval ![((g' • τ : ℍ) : ℂ), 1] (P : MvPolynomial (Fin 2) R) := by
        rw [e1, e2]
        ring
    _ = _ := by ring

/-! ### Absolute convergence -/

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

/-- The period integrand of a holomorphic function is holomorphic. -/
theorem mdifferentiable_periodIntegrand {f : ℍ → ℂ} (hf : MDiff f)
    (P : homogeneousSubmodule (Fin 2) R w) : MDiff (periodIntegrand f P) :=
  hf.mul (MvPolynomial.mdifferentiable_aeval_coe _)

/-- *Convergence at $`i\infty`*: for a cusp form {lean}`f` of weight $`w + 2` and a binary form
{lean}`P` of degree {lean}`w`, the slashed integrand $`(f(z) P(z, 1)) \mid[2] g` is integrable along
the imaginary axis away from $`0`, by exponential decay of $`f \mid[k] g` against polynomial growth
of {lean}`P`. -/
theorem integrableOn_resToImagAxis_periodIntegrand_slash_Ici [Γ.IsArithmetic] [CuspFormClass F Γ k]
    (f : F) (hk : k = w + 2) (P : homogeneousSubmodule (Fin 2) R w) {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) :
    IntegrableOn (resToImagAxis (periodIntegrand f P ∣[(2 : ℤ)] g)) (Ici 1) := by
  set g' := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g with hg'
  -- continuity along the axis, from holomorphy
  have hmd : MDiff (periodIntegrand f P ∣[(2 : ℤ)] g) := by
    rw [ModularForm.rat_slash]
    exact (mdifferentiable_periodIntegrand (ModularFormClass.holo f) P).slash 2 g'
  have hcont : ContinuousOn (resToImagAxis (periodIntegrand f P ∣[(2 : ℤ)] g)) (Ici 1) :=
    fun t ht ↦ (differentiableAt_resToImagAxis_of_mDiffAt _ (zero_lt_one.trans_le ht)
      (hmd _)).continuousAt.continuousWithinAt
  -- exponential decay of `f ∣[k] g`, polynomial growth of `P`
  obtain ⟨c, hc, hdecay⟩ := exists_isBigO_resToImagAxis_rat_slash_exp f g
  have hpoly := isBigO_aeval_num_denom ((mem_homogeneousSubmodule w _).mp P.property).totalDegree_le
      g'
  have hO : resToImagAxis (periodIntegrand f P ∣[(2 : ℤ)] g) =O[atTop]
      fun t ↦ Real.exp (-(c / 2) * t) := by
    have h1 : resToImagAxis (periodIntegrand f P ∣[(2 : ℤ)] g) =ᶠ[atTop]
        fun t ↦ ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ (-(w : ℤ)) *
          (resToImagAxis (f ∣[k] g) t *
            aeval ![num g' (Complex.I * t), denom g' (Complex.I * t)]
              (P : MvPolynomial (Fin 2) R)) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
        periodIntegrand_slash_apply hk f P hg, mul_assoc, ← hg']
    have h2 : (fun t : ℝ ↦ Real.exp (-c * t) * t ^ w) =O[atTop]
        fun t ↦ Real.exp (-(c / 2) * t) := by
      refine ((isBigO_refl (fun t : ℝ ↦ Real.exp (-c * t)) atTop).mul
        (isLittleO_pow_exp_pos_mul_atTop w (half_pos hc)).isBigO).congr_right fun t ↦ ?_
      rw [← Real.exp_add]
      ring_nf
    exact ((hdecay.mul hpoly).const_mul_left _).congr' h1.symm EventuallyEq.rfl |>.trans h2
  exact LocallyIntegrableOn.integrableOn_of_isBigO_atTop
    (hcont.locallyIntegrableOn measurableSet_Ici) hO
    ⟨Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 (half_pos hc)⟩

/-- *Absolute convergence of the period integral.* For a cusp form {lean}`f` of weight $`w + 2` on
an arithmetic subgroup, a binary form {lean}`P` of degree {lean}`w`, and a rational matrix {lean}`g`
of positive determinant, the integrand of $`\int_{g \cdot 0}^{g \cdot \infty} f(z) P(z, 1) dz` is
integrable along the whole geodesic between the two distinct cusps $`g \cdot 0` and
$`g \cdot \infty`: each endpoint is moved to $`i\infty`, the finite one by the reflection {name}`S`.
-/
theorem integrableOn_resToImagAxis_periodIntegrand_slash [Γ.IsArithmetic] [CuspFormClass F Γ k]
    (f : F) (hk : k = w + 2) (P : homogeneousSubmodule (Fin 2) R w) {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) :
    IntegrableOn (resToImagAxis (periodIntegrand f P ∣[(2 : ℤ)] g)) (Ioi 0) := by
  refine integrableOn_resToImagAxis_Ioi_of_slash_S
    (integrableOn_resToImagAxis_periodIntegrand_slash_Ici f hk P hg) ?_
  have hS : ((mapGL ℚ S : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
  have hgS : 0 < ((g * mapGL ℚ S : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [Units.val_mul, Matrix.det_mul, hS, mul_one]
    exact hg
  have := integrableOn_resToImagAxis_periodIntegrand_slash_Ici f hk P hgS
  rwa [SlashAction.slash_mul, ModularForm.rat_slash_mapGL,
    ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at this

/-- The period integrand of a binary form, expanded around {lean}`τ`: $`f(z) P(z, 1)` is a
combination of the functions $`f(z) (z - \tau)^l`, $`l \le w`. -/
private theorem periodIntegrand_eq_sum (f : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) R w)
    (τ : ℂ) :
    periodIntegrand f P = ∑ j : Fin (w + 1), ∑ l ∈ Finset.range (j + 1),
      (algebraMap R ℂ ((binaryFormMonomialBasis R w).repr P j) * τ ^ ((j : ℕ) - l) *
        ((j : ℕ).choose l : ℂ)) • fun z : ℍ ↦ f z * ((z : ℂ) - τ) ^ l := by
  have hP (z : ℍ) : aeval ![(z : ℂ), 1] (P : MvPolynomial (Fin 2) R) = ∑ j : Fin (w + 1),
      algebraMap R ℂ ((binaryFormMonomialBasis R w).repr P j) * (z : ℂ) ^ (j : ℕ) := by
    conv_lhs => rw [← (binaryFormMonomialBasis R w).sum_repr P]
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, coe_binaryFormMonomialBasis, Algebra.smul_def]
    simp
  funext z
  simp only [periodIntegrand_apply, hP, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz : (z : ℂ) ^ (j : ℕ) = ∑ l ∈ Finset.range (j + 1),
      ((z : ℂ) - τ) ^ l * τ ^ ((j : ℕ) - l) * ((j : ℕ).choose l : ℂ) := by
    rw [← add_pow, sub_add_cancel]
  rw [hz, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- *Integrability along vertical rays.* In every weight, the period integrand $`f(z) P(z, 1)` of a
cusp form on an arithmetic subgroup is integrable along the vertical ray from any
$`\tau \in \mathbb{H}`. -/
theorem integrableOn_periodIntegrand_ray [Γ.IsArithmetic] [CuspFormClass F Γ k] (f : F)
    (P : homogeneousSubmodule (Fin 2) R w) (τ : ℍ) :
    IntegrableOn (fun t : ℝ ↦ periodIntegrand f P (ofComplex (τ + t * I))) (Ioi 0) := by
  rw [periodIntegrand_eq_sum f P τ]
  simp only [Finset.sum_apply]
  refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
  exact CuspFormClass.integrableOn_ray_smul_eichlerIntegrand f Γ.strictWidthInfty_pos
    Γ.strictWidthInfty_mem_strictPeriods l τ _

/-- *Decay on vertical strips*: for a cusp form {lean}`f` of weight $`w + 2` on an arithmetic
subgroup, a binary form {lean}`P` of degree {lean}`w`, and a rational matrix {lean}`g` of positive
determinant, the slashed integrand $`(f(z) P(z, 1)) \mid[2] g` tends to $`0` at $`i\infty` uniformly
on every vertical strip: the exponential decay of $`f \mid[k] g` beats the polynomial growth of
{lean}`P`, which on a strip is polynomial in the imaginary part. -/
theorem tendsto_periodIntegrand_slash [Γ.IsArithmetic] [CuspFormClass F Γ k] (f : F)
    (hk : k = w + 2) (P : homogeneousSubmodule (Fin 2) R w) {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) (a b : ℝ) :
    Tendsto (periodIntegrand f P ∣[(2 : ℤ)] g) (atImInfty ⊓ 𝓟 {τ | τ.re ∈ Icc a b}) (𝓝 0) := by
  set g' := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g with hg'
  set l := atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}
  -- on the strip, `|τ| = O(Im τ)`, so `P(aτ + b, cτ + d) = O((Im τ) ^ w)`
  have hone : (fun _ : ℍ ↦ (1 : ℝ)) =O[l] fun τ ↦ τ.im :=
    UpperHalfPlane.isBigO_one_im.mono inf_le_left
  have hcoe := UpperHalfPlane.isBigO_coe_im_strip a b
  have haffine (c d : ℂ) : (fun τ : ℍ ↦ c * τ + d) =O[l] fun τ ↦ τ.im :=
    (hcoe.const_mul_left c).add ((isBigO_const_const d one_ne_zero l).trans hone)
  have hpoly : (fun τ : ℍ ↦ aeval ![num g' τ, denom g' τ] (P : MvPolynomial (Fin 2) R)) =O[l]
      fun τ ↦ τ.im ^ w := by
    refine TauCeti.isBigO_aeval_of_totalDegree_le
      ((mem_homogeneousSubmodule w _).mp P.property).totalDegree_le (fun i ↦ ?_) hone
    fin_cases i
    · simpa [num] using haffine (g' 0 0 : ℂ) (g' 0 1 : ℂ)
    · simpa [denom] using haffine (g' 1 0 : ℂ) (g' 1 1 : ℂ)
  obtain ⟨c, hc, hdecay⟩ := exists_isBigO_rat_slash_exp f g
  refine (UpperHalfPlane.tendsto_mul_of_isBigO_exp inf_le_left hc (hdecay.const_mul_left
    (((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) ^ (-(w : ℤ)))) hpoly).congr fun τ ↦ ?_
  rw [periodIntegrand_slash_apply hk f P hg, ← hg']

/-- *Decay on vertical strips, in every weight*: for a cusp form {lean}`f` on an arithmetic subgroup
and a binary form {lean}`P`, the period integrand $`f(z) P(z, 1)` tends to $`0` at $`i\infty`
uniformly on every vertical strip. Unlike
{name}`TauCeti.ModularSymbols.tendsto_periodIntegrand_slash`, the degree of {lean}`P` need not match
the weight of {lean}`f`. -/
theorem tendsto_periodIntegrand [Γ.IsArithmetic] [CuspFormClass F Γ k] (f : F)
    (P : homogeneousSubmodule (Fin 2) R w) (a b : ℝ) :
    Tendsto (periodIntegrand f P) (atImInfty ⊓ 𝓟 {τ | τ.re ∈ Icc a b}) (𝓝 0) := by
  set l := atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}
  have hone : (fun _ : ℍ ↦ (1 : ℝ)) =O[l] fun τ ↦ τ.im :=
    UpperHalfPlane.isBigO_one_im.mono inf_le_left
  have hpoly : (fun τ : ℍ ↦ aeval ![(τ : ℂ), 1] (P : MvPolynomial (Fin 2) R)) =O[l]
      fun τ ↦ τ.im ^ w := by
    refine TauCeti.isBigO_aeval_of_totalDegree_le
      ((mem_homogeneousSubmodule w _).mp P.property).totalDegree_le (fun i ↦ ?_) hone
    fin_cases i
    · exact UpperHalfPlane.isBigO_coe_im_strip a b
    · exact (isBigO_const_const (1 : ℂ) one_ne_zero l).trans hone
  obtain ⟨c, hc, hdecay⟩ := exists_isBigO_rat_slash_exp f 1
  rw [SlashAction.slash_one] at hdecay
  exact (UpperHalfPlane.tendsto_mul_of_isBigO_exp inf_le_left hc hdecay hpoly).congr fun τ ↦ by
    rw [periodIntegrand_apply]

/-- *The periods are additive*: for a cusp form {lean}`f` of weight $`w + 2` on an arithmetic
subgroup and a binary form {lean}`P` of degree {lean}`w`, the periods satisfy
$`\int_{\alpha}^{\beta} f(z) P(z, 1) dz + \int_{\beta}^{\gamma} f(z) P(z, 1) dz = \int_{\alpha}^{\gamma} f(z) P(z, 1) dz`
for all cusps {lean}`α`, {lean}`β`, {lean}`γ`. Since the symbol $`\{\alpha, \beta\} \otimes P` pairs
to $`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`, this is the analytic counterpart of the relation
$`\{\alpha, \beta\} + \{\beta, \gamma\} = \{\alpha, \gamma\}` of modular symbols, and is what lets
the periods define a linear functional on degree-zero divisors on the cusps. -/
theorem cuspIntegral_periodIntegrand_add_adjacent [Γ.IsArithmetic] [CuspFormClass F Γ k]
    (f : F) (hk : k = w + 2) (P : homogeneousSubmodule (Fin 2) R w) (α β γ : OnePoint ℚ) :
    cuspIntegral (periodIntegrand f P) α β + cuspIntegral (periodIntegrand f P) β γ =
      cuspIntegral (periodIntegrand f P) α γ :=
  cuspIntegral_add_adjacent (mdifferentiable_periodIntegrand (ModularFormClass.holo f) P)
    (fun _ hg ↦ integrableOn_resToImagAxis_periodIntegrand_slash_Ici f hk P hg)
    (fun _ hg ↦ tendsto_periodIntegrand_slash f hk P hg) α β γ

/-- *The period polynomial is a polynomial in {lean}`τ` with periods as coefficients.* For a cusp
form {lean}`f` of weight $`w + 2` on an arithmetic subgroup, $`\tau \in \mathbb{C}` and cusps
{lean}`α`, {lean}`β`, the binomial expansion of $`(z - \tau)^w` gives

$`\int_{\alpha}^{\beta} f(z) (z - \tau)^w dz = \sum_{j \le w} \binom{w}{j} (-\tau)^{w-j} \int_{\alpha}^{\beta} f(z) z^j dz`,

where $`f(z) z^j` is the period integrand of {lean}`f` against the monomial $`X_0^j X_1^{w-j}`. -/
theorem cuspIntegral_mul_sub_pow [Γ.IsArithmetic] [CuspFormClass F Γ k] (f : F)
    (hk : k = w + 2) (τ : ℂ) (α β : OnePoint ℚ) :
    cuspIntegral (fun z ↦ f z * ((z : ℂ) - τ) ^ w) α β =
      ∑ j ∈ Finset.range (w + 1),
        (w.choose j : ℂ) * (-τ) ^ (w - j) * cuspIntegral (fun z ↦ f z * (z : ℂ) ^ j) α β := by
  rcases eq_or_ne α β with rfl | hαβ
  · simp
  obtain ⟨g, hg, rfl, rfl⟩ := OnePoint.exists_smul_zero_infty_eq hαβ
  replace hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det := hg ▸ one_pos
  set c : ℕ → ℂ := fun j ↦ (w.choose j : ℂ) * (-τ) ^ (w - j) with hc
  -- each term is the period integrand of a multiple of the monomial `X₀ʲ X₁ʷ⁻ʲ`
  have hint (j : ℕ) (hj : j ∈ Finset.range (w + 1)) :
      IntegrableOn (resToImagAxis ((c j • fun z : ℍ ↦ f z * (z : ℂ) ^ j) ∣[(2 : ℤ)] g))
        (Ioi 0) := by
    let P : homogeneousSubmodule (Fin 2) ℂ w := ⟨X 0 ^ j * X 1 ^ (w - j), by
      simpa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hj)] using
        (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) j).mul (isHomogeneous_X_pow 1 (w - j))⟩
    have hP : periodIntegrand f (c j • P) = c j • fun z : ℍ ↦ f z * (z : ℂ) ^ j := by
      rw [periodIntegrand_smul_right]
      congr 1
      funext z
      simp [P]
    simpa only [hP] using integrableOn_resToImagAxis_periodIntegrand_slash f hk (c j • P) hg
  have hsum : (fun z : ℍ ↦ f z * ((z : ℂ) - τ) ^ w) =
      ∑ j ∈ Finset.range (w + 1), c j • fun z : ℍ ↦ f z * (z : ℂ) ^ j := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, sub_eq_add_neg, add_pow,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, cuspIntegral_sum _ hint]
  exact Finset.sum_congr rfl fun j _ ↦ cuspIntegral_smul _ _ _ _

end CommSemiring

/-! ### The transformation law under $`\operatorname{SL}(2, \mathbb{Z})` -/

variable [CommRing R] [Algebra R ℂ] {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

/-- *The transformation law under $`\operatorname{SL}(2, \mathbb{Z})`*: slashing the integrand of
{lean}`f` against {lean}`P` by $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` gives the integrand of
$`f \mid[k] \gamma` against $`P \mid \gamma`, the right action of {lean}`γ` on binary forms
({name}`TauCeti.binaryFormRep`). -/
theorem periodIntegrand_slash_mapGL {k : ℤ} (hk : k = w + 2) (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) (γ : SL(2, ℤ)) :
    periodIntegrand f P ∣[(2 : ℤ)] (mapGL ℚ γ) =
      periodIntegrand (f ∣[k] γ) (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
  have hdet : ((mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
  funext τ
  rw [periodIntegrand_slash_apply hk f P (by rw [hdet]; exact one_pos) τ, periodIntegrand_apply,
    hdet, ModularForm.rat_slash_mapGL, ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    ← ModularForm.SL_slash, map_mapGL, coe_binaryFormRep_apply, aeval_linearSubst]
  push_cast
  rw [_root_.one_zpow, one_mul]
  congr 2
  ext i
  fin_cases i <;> simp [num, denom, mapGL_coe_matrix, Matrix.map_apply]

/-- *The transformation law of the periods under $`\operatorname{SL}(2, \mathbb{Z})`*:
$`\int_{\gamma g \cdot 0}^{\gamma g \cdot \infty} f(z) P(z, 1) dz = \int_{g \cdot 0}^{g \cdot \infty} (f \mid[k] \gamma)(z) (P \mid \gamma)(z, 1) dz`,
the substitution $`z \mapsto \gamma \cdot z` in the period integral. The identity holds for every
rational {lean}`g` (it is {name}`Matrix.GeneralLinearGroup.geodesicIntegral_mul` and the
transformation law of the integrand); both sides are period integrals along geodesics when
$`0 < \det g`. -/
theorem geodesicIntegral_mapGL_mul_periodIntegrand {k : ℤ} (hk : k = w + 2) (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) (γ : SL(2, ℤ)) (g : GL (Fin 2) ℚ) :
    (mapGL ℚ γ * g).geodesicIntegral (periodIntegrand f P) =
      g.geodesicIntegral
        (periodIntegrand (f ∣[k] γ) (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P)) := by
  rw [Matrix.GeneralLinearGroup.geodesicIntegral_mul, periodIntegrand_slash_mapGL hk]

/-- *The periods of a form respect the modular-symbol relation*: for {lean}`γ` in the level
{lean}`Γ` of a slash-invariant {lean}`f`,
$`\int_{\gamma g \cdot 0}^{\gamma g \cdot \infty} f(z) P(z, 1) dz = \int_{g \cdot 0}^{g \cdot \infty} f(z) (P \mid \gamma)(z, 1) dz`,
the analytic counterpart of
$`\{\gamma\alpha, \gamma\beta\} \otimes P = \{\alpha, \beta\} \otimes (P \mid \gamma)` in
$`\mathbb{M}_w(\Gamma; R)`. As for {name}`geodesicIntegral_mapGL_mul_periodIntegrand`, the identity
holds for every rational {lean}`g`, and both sides are period integrals along geodesics when
$`0 < \det g`. -/
theorem geodesicIntegral_mapGL_mul_periodIntegrand_of_mem {Γ : Subgroup SL(2, ℤ)}
    [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k] (f : F) (hk : k = w + 2)
    (P : homogeneousSubmodule (Fin 2) R w) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (g : GL (Fin 2) ℚ) :
    (mapGL ℚ γ * g).geodesicIntegral (periodIntegrand f P) =
      g.geodesicIntegral
        (periodIntegrand f (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P)) := by
  rw [geodesicIntegral_mapGL_mul_periodIntegrand hk, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

/-- *The periods between cusps respect the modular-symbol relation*: for {lean}`γ` in the level
{lean}`Γ` of a slash-invariant {lean}`f` and cusps {lean}`α`, {lean}`β`,
$`\int_{\gamma\beta}^{\gamma\alpha} f(z) P(z, 1) dz = \int_{\beta}^{\alpha} f(z) (P \mid \gamma)(z, 1) dz`,
the analytic counterpart of
$`\{\gamma\alpha, \gamma\beta\} \otimes P = \{\alpha, \beta\} \otimes (P \mid \gamma)` in
$`\mathbb{M}_w(\Gamma; R)`
({name (scope := "TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic")}`TauCeti.ModularSymbols.symbol_mapGL_smul`).
-/
theorem cuspIntegral_periodIntegrand_mapGL_smul_of_mem {Γ : Subgroup SL(2, ℤ)}
    [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k] (f : F) (hk : k = w + 2)
    (P : homogeneousSubmodule (Fin 2) R w) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (α β : OnePoint ℚ) :
    cuspIntegral (periodIntegrand f P) (mapGL ℚ γ • β) (mapGL ℚ γ • α) =
      cuspIntegral
        (periodIntegrand f (binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P)) β α := by
  have hdet : 0 < ((mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
    exact one_pos
  rw [← cuspIntegral_slash _ hdet, periodIntegrand_slash_mapGL hk, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

/-! ### The reflection {name}`J` and the conjugate form -/

section Reflection

open scoped ComplexConjugate

/-- *The period integrand of the conjugate form.* The slash $`f \mid[k] J` by the rational
reflection $`J = \operatorname{diag}(-1, 1)` ({name}`TauCeti.UpperHalfPlane.ratJ`) is the conjugate
form $`\tau \mapsto \operatorname{conj}(f(-\operatorname{conj}(\tau)))` in every weight {lean}`k`
({name}`TauCeti.UpperHalfPlane.slash_J_apply`; it is the form $`f_{\rho}` of Miyake, §4.6, in
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.Conjugate`). Its period integrand
against a binary form {lean}`P` is the weight-$`2` slash by {name}`J` of the period integrand of
{lean}`f` against $`(\operatorname{conj}(P))(-X, Y)`, where $`\operatorname{conj}(P)` is {lean}`P`
with its coefficients mapped into $`\mathbb{C}` and conjugated. -/
theorem periodIntegrand_slash_ratJ {S : Type*} [CommSemiring S] [Algebra S ℂ] (k : ℤ)
    (f : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) S w) :
    periodIntegrand (f ∣[k] UpperHalfPlane.ratJ) P =
      periodIntegrand f (binaryFormRep ℂ w (op !![-1, 0; 0, 1])
        (mapHomogeneousSubmodule ((starRingEnd ℂ).comp (algebraMap S ℂ)) w P)) ∣[(2 : ℤ)]
          UpperHalfPlane.ratJ := by
  funext τ
  rw [periodIntegrand_apply, UpperHalfPlane.slash_ratJ_apply, UpperHalfPlane.slash_ratJ_apply,
    periodIntegrand_apply, map_mul, coe_binaryFormRep_apply, aeval_linearSubst,
    coe_mapHomogeneousSubmodule_apply, ← conj_conj (aeval _ (P : MvPolynomial (Fin 2) S)),
    conj_aeval_eq_aeval_map ![(τ : ℂ), 1]]
  congr 4
  funext i
  fin_cases i <;> simp [coe_J_smul, mulVec, dotProduct, Fin.sum_univ_two]

/-- *The periods of the conjugate form.* For cusps {lean}`a`, {lean}`b` and a binary form {lean}`P`
with coefficients in any commutative semiring {name}`S` with {lean}`[Algebra S ℂ]`,
$`\int_a^b \operatorname{conj}(f(-\operatorname{conj}(z))) P(z, 1) dz = -\operatorname{conj}\left(\int_{-a}^{-b} f(z) (\operatorname{conj}(P))(-z, 1) dz\right)`
in every weight, where $`\operatorname{conj}(P)` is {lean}`P` with its coefficients mapped into
$`\mathbb{C}` and conjugated, and {name}`J` acts on the cusps by $`x \mapsto -x`
({name}`TauCeti.UpperHalfPlane.ratJ_smul_coe`). The conjugate form is
{name}`TauCeti.UpperHalfPlane.slash_J_apply` (Miyake's $`f_{\rho}`, §4.6, in
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.Conjugate`). This is the homological
form of the identity $`\psi_f \mid \iota = (-1)^k \operatorname{conj}(\psi_{f^c})` between the
period symbol $`\psi_f` of Pollack's Arizona Winter School notes, §2.7, and the involution $`\iota`
of Pollack–Stevens, §2.1, in which {name (full := Filter.Tendsto.conj)}`conj` also conjugates the
coefficients of the polynomials. -/
theorem cuspIntegral_periodIntegrand_slash_ratJ {S : Type*} [CommSemiring S] [Algebra S ℂ]
    (k : ℤ) (f : ℍ → ℂ) (P : homogeneousSubmodule (Fin 2) S w) (a b : OnePoint ℚ) :
    cuspIntegral (periodIntegrand (f ∣[k] UpperHalfPlane.ratJ) P) a b =
      -conj (cuspIntegral (periodIntegrand f (binaryFormRep ℂ w (op !![-1, 0; 0, 1])
        (mapHomogeneousSubmodule ((starRingEnd ℂ).comp (algebraMap S ℂ)) w P)))
          (UpperHalfPlane.ratJ • a) (UpperHalfPlane.ratJ • b)) := by
  rw [periodIntegrand_slash_ratJ, cuspIntegral_slash_of_det_neg _ (by simp)]

/-- *The period integrand of the conjugate form, real coefficients.* When complex conjugation fixes
the coefficients {lean}`algebraMap R ℂ` applied to $`r \in R`, as for $`R = \mathbb{Z}`,
$`\mathbb{Q}` or $`\mathbb{R}`, the integrand of $`f \mid[k] J` against {lean}`P` is the weight-$`2`
slash by {name}`J` of the integrand of {lean}`f` against
$`P(-X, Y) = P \mid \operatorname{diag}(-1, 1)`. This is
{name}`TauCeti.ModularSymbols.periodIntegrand_slash_ratJ` with $`\operatorname{conj}(P) = P`. -/
theorem periodIntegrand_slash_ratJ_of_real
    (hR : ∀ r : R, conj (algebraMap R ℂ r) = algebraMap R ℂ r) (k : ℤ) (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    periodIntegrand (f ∣[k] UpperHalfPlane.ratJ) P =
      periodIntegrand f (binaryFormRep R w (op !![-1, 0; 0, 1]) P) ∣[(2 : ℤ)]
        UpperHalfPlane.ratJ := by
  rw [periodIntegrand_slash_ratJ, show (starRingEnd ℂ).comp (algebraMap R ℂ) = algebraMap R ℂ from
    RingHom.ext hR, ← mapHomogeneousSubmodule_binaryFormRep,
    periodIntegrand_mapHomogeneousSubmodule]

/-- *The periods of the conjugate form, real coefficients.* When complex conjugation fixes the
coefficients {lean}`algebraMap R ℂ` applied to $`r \in R`, as for $`R = \mathbb{Z}`, $`\mathbb{Q}`
or $`\mathbb{R}`,
$`\int_a^b \operatorname{conj}(f(-\operatorname{conj}(z))) P(z, 1) dz = -\operatorname{conj}\left(\int_{-a}^{-b} f(z) P(-z, 1) dz\right)`
in every weight: {name}`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_slash_ratJ` with
$`\operatorname{conj}(P) = P`. On modular symbols this is the identity
$`\psi_f \mid \iota = (-1)^k \operatorname{conj}(\psi_{f^c})` of Pollack's Arizona Winter School
notes, §2.7, and Pollack–Stevens, §2.1, for the coefficients that conjugation fixes. -/
theorem cuspIntegral_periodIntegrand_slash_ratJ_of_real
    (hR : ∀ r : R, conj (algebraMap R ℂ r) = algebraMap R ℂ r) (k : ℤ) (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) (a b : OnePoint ℚ) :
    cuspIntegral (periodIntegrand (f ∣[k] UpperHalfPlane.ratJ) P) a b =
      -conj (cuspIntegral (periodIntegrand f (binaryFormRep R w (op !![-1, 0; 0, 1]) P))
        (UpperHalfPlane.ratJ • a) (UpperHalfPlane.ratJ • b)) := by
  rw [periodIntegrand_slash_ratJ_of_real hR, cuspIntegral_slash_of_det_neg _ (by simp)]

end Reflection

/-! ### The transformation law under integral matrices -/

/-- *The transformation law under integral matrices of positive determinant.* For a rational matrix
{lean}`g` with integral entries {lean}`A` and $`0 < \det g`, slashing the integrand of {lean}`f`
against $`P \mid \operatorname{adj}(A)` in weight $`2` by {lean}`g` gives the integrand of
$`f \mid[k] g` against {lean}`P`: the adjugate sends $`(a\tau + b, c\tau + d)` to
$`\det g \cdot (\tau, 1)`, and the resulting factor $`(\det g)^w` cancels the $`(\det g)^{-w}` of
{name}`periodIntegrand_slash_apply`. On $`\operatorname{SL}(2, \mathbb{Z})` the adjugate is the
inverse, and this is {name}`periodIntegrand_slash_mapGL` read backwards. -/
theorem periodIntegrand_adjugate_slash {k : ℤ} (hk : k = w + 2) (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) {g : GL (Fin 2) ℚ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) :
    periodIntegrand f (binaryFormRep R w (op (adjugate A)) P) ∣[(2 : ℤ)] g =
      periodIntegrand (f ∣[k] g) P := by
  funext τ
  set g' := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g with hg'
  -- the adjugate sends `(aτ + b, cτ + d)` to `det g • (τ, 1)`
  have hvec : ((adjugate A).map (Int.cast : ℤ → R)).map (algebraMap R ℂ) *ᵥ
      ![num g' τ, denom g' τ] = ((g : Matrix (Fin 2) (Fin 2) ℚ).det : ℂ) • ![(τ : ℂ), 1] := by
    have hent (i j : Fin 2) : ((g' i j : ℝ) : ℂ) = ((A i j : ℤ) : ℂ) := by
      simp [hg', hA]
    rw [hA, det_fin_two]
    ext i
    fin_cases i <;>
      simp [adjugate_fin_two, num, denom, mulVec, dotProduct, Fin.sum_univ_two, hent] <;> ring
  rw [periodIntegrand_slash_apply hk f _ hg τ, periodIntegrand_apply, coe_binaryFormRep_apply,
    aeval_linearSubst, ← hg', hvec, ((mem_homogeneousSubmodule w _).mp
        P.property).aeval_smul_of_algebra,
    smul_eq_mul, _root_.zpow_neg, zpow_natCast]
  field_simp

/-- *The substitution $`z \mapsto g \cdot z` for integral matrices of positive determinant*: for a
rational matrix {lean}`g` with integral entries {lean}`A` and $`0 < \det g`,
$`\int_{\beta}^{\alpha} (f \mid[k] g)(z) P(z, 1) dz = \int_{g\beta}^{g\alpha} f(z) (P \mid \operatorname{adj}(A))(z, 1) dz`.
Since the symbol $`\{\alpha, \beta\} \otimes P` pairs to $`\int_{\beta}^{\alpha} f(z) P(z, 1) dz`,
this says that slashing a form by {lean}`g` is adjoint to the action
$`\{\alpha, \beta\} \otimes P \mapsto \{g\alpha, g\beta\} \otimes (P \mid \operatorname{adj}(A))` of
{lean}`g` on modular symbols. -/
theorem cuspIntegral_periodIntegrand_slash {k : ℤ} (hk : k = w + 2) (f : ℍ → ℂ)
    (P : homogeneousSubmodule (Fin 2) R w) {g : GL (Fin 2) ℚ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) (α β : OnePoint ℚ) :
    cuspIntegral (periodIntegrand (f ∣[k] g) P) β α =
      cuspIntegral (periodIntegrand f (binaryFormRep R w (op (adjugate A)) P)) (g • β)
        (g • α) := by
  rw [← periodIntegrand_adjugate_slash hk f P hA hg, cuspIntegral_slash _ hg]

end TauCeti.ModularSymbols

end
