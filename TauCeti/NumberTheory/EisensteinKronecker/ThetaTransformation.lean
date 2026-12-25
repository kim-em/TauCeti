/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EisensteinKronecker.Completed
public import TauCeti.NumberTheory.EisensteinKronecker.Dual

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.ChangeOfVariables
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta transformation formula of the Eisenstein–Kronecker theta function

Let $`\Lambda \subseteq \mathbb{C}^{\iota}` be a full lattice,
$`H(z, w) = \sum_i h_i z_i \overline{w_i}` a positive definite diagonal Hermitian form, $`\Lambda^*`
the dual of $`\Lambda` for the alternating pairing
$`\langle z, w\rangle = \operatorname{Im} H(z, w)` and $`\operatorname{vol}_H \Lambda` its metric
covolume. For the multi-index $`\nu = 0` the Eisenstein–Kronecker theta function

$`\Theta(z, w, t; \Lambda) = \sum_{\lambda \in \Lambda, \lambda \ne -z} \exp(2\pi i \langle \lambda, w\rangle) \exp(-\pi t H(z + \lambda, z + \lambda))`

satisfies, for $`t > 0`, the transformation formula

$`\Theta(z, w, t; \Lambda) + \delta_{z \in \Lambda} e(\langle w, z\rangle) = \frac{e(\langle w, z\rangle)}{\operatorname{vol}_H \Lambda \cdot t^d} \cdot \left(\Theta(w, z, 1/t; \Lambda^*) + \delta_{w \in \Lambda^*} e(\langle z, w\rangle)\right)`,

where $`e(x) = \exp(2\pi i x)` and $`d` is the cardinality of $`\iota`
({forward}`TauCeti.EisensteinKronecker.kroneckerTheta_zero_functional_equation`). The two correction
terms restore the summands at $`\lambda = -z` and at $`\mu = -w`, which
{name}`TauCeti.EisensteinKronecker.kroneckerTheta` omits. They are the source of the two possible
poles of the completed series $`\pi^{-s} \Gamma(s) K^0(z, w, s)`, at $`s = 0` and at $`s = d`. The
formula is the input for the meromorphic continuation of $`K^0` and its functional equation
exchanging $`(\Lambda, z, w)` with $`(\Lambda^*, w, z)`: split the Mellin integral of
{name}`TauCeti.EisensteinKronecker.mellin_kroneckerTheta` at $`t = 1` and apply the formula to the
part near $`0`.

The formula is Poisson summation over a lattice ({name}`SchwartzMap.tsum_eq_tsum_dual_fourier`)
applied to the Gaussian $`x \mapsto \exp(-\pi t H(x, x))` twisted by the character
$`x \mapsto e(\langle x, w\rangle)`. To apply it, the space $`\mathbb{C}^{\iota}` is identified with
the Euclidean space {forward_lean}`EuclideanSpace ℂ ι` by $`x \mapsto (\sqrt{h}_i x_i)`, which
carries the real inner product $`\operatorname{Re} H` to the Euclidean one. Under this
identification the Euclidean covolume of $`\Lambda` is $`\operatorname{vol}_H \Lambda`, and the
Euclidean dual of $`\Lambda` is $`-i \Lambda^*`, since
$`\operatorname{Re} H(-i u, m) = \operatorname{Im} H(u, m)`. The Fourier transform of the twisted
Gaussian is $`t^{-d} \exp(-\pi H(\xi - i w, \xi - i w) / t)`, by
{name}`fourier_gaussian_innerProductSpace'`.

## Main results

* {forward}`TauCeti.EisensteinKronecker.kroneckerTheta_zero_functional_equation`: the theta
  transformation formula for $`\nu = 0`.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, proof of Proposition 3.13.
* A. Weil, _Elliptic functions according to Eisenstein and Kronecker_.
-/

public section

noncomputable section

open Complex ComplexConjugate MeasureTheory
open scoped Real RealInnerProductSpace FourierTransform SchwartzMap

namespace TauCeti.EisensteinKronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ι → ℝ}

/-! ### The Euclidean model of $`(\mathbb{C}^{\iota}, \operatorname{Re} H)` -/

/-- The complex-linear automorphism $`x \mapsto (\sqrt{h}_i x_i)` of $`\mathbb{C}^{\iota}`. -/
private def sqrtScale (hh : ∀ i, 0 < h i) : (ι → ℂ) ≃L[ℂ] (ι → ℂ) :=
  (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfUnit
    (Units.mk0 ((√(h i) : ℝ) : ℂ)
      (ofReal_ne_zero.2 (Real.sqrt_pos.2 (hh i)).ne'))).toContinuousLinearEquiv

omit [DecidableEq ι] in
private theorem sqrtScale_apply (hh : ∀ i, 0 < h i) (x : ι → ℂ) (i : ι) :
    sqrtScale hh x i = (√(h i) : ℂ) * x i := by
  simp [sqrtScale, LinearEquiv.smulOfUnit]

/-- The real-linear isomorphism $`u \mapsto (u_i / \sqrt{h}_i)` from {lean}`EuclideanSpace ℂ ι` onto
$`\mathbb{C}^{\iota}`. Its inverse $`x \mapsto (\sqrt{h}_i x_i)` carries $`\operatorname{Re} H` to
the Euclidean inner product. -/
private def euclideanModel (hh : ∀ i, 0 < h i) : EuclideanSpace ℂ ι ≃L[ℝ] (ι → ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).trans ((sqrtScale hh).symm.restrictScalars ℝ)

omit [DecidableEq ι] in
private theorem euclideanModel_symm_apply (hh : ∀ i, 0 < h i) (x : ι → ℂ) (i : ι) :
    (euclideanModel hh).symm x i = (√(h i) : ℂ) * x i := by
  simp [euclideanModel, sqrtScale_apply]

/-- The Euclidean model carries $`\operatorname{Re} H` to the real inner product. -/
private theorem inner_euclideanModel_symm (hh : ∀ i, 0 < h i) (x y : ι → ℂ) :
    ⟪(euclideanModel hh).symm x, (euclideanModel hh).symm y⟫ = (hermitianPairing h x y).re := by
  rw [PiLp.inner_apply, hermitianPairing_apply, re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : ((√(h i) : ℝ) : ℂ) * (√(h i) : ℝ) = h i := by
    rw [← ofReal_mul, Real.mul_self_sqrt (hh i).le]
  rw [Complex.inner, euclideanModel_symm_apply, euclideanModel_symm_apply, ← conj_re]
  congr 1
  simp only [map_mul, conj_ofReal, conj_conj]
  linear_combination (x i * conj (y i)) * hs

private theorem norm_euclideanModel_symm_sq (hh : ∀ i, 0 < h i) (x : ι → ℂ) :
    ‖(euclideanModel hh).symm x‖ ^ 2 = (hermitianPairing h x x).re := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanModel_symm]

/-- The image of {lean}`Λ` in the Euclidean model. -/
private abbrev modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ)) :
    Submodule ℤ (EuclideanSpace ℂ ι) :=
  ZLattice.comap ℝ Λ (euclideanModel hh).toLinearMap

omit [DecidableEq ι] in
/-- The Euclidean covolume of the image of {lean}`Λ` is the metric covolume
$`\operatorname{vol}_H \Lambda`. -/
private theorem covolume_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume (modelLattice hh Λ) = metricCovolume h Λ := by
  classical
  -- The coordinate map `ofLp` preserves volume, and `(sqrtScale hh)⁻¹` has complex determinant
  -- `∏ᵢ (√hᵢ)⁻¹`.
  have hofLp : MeasurePreserving (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ) := by
    simpa only [PiLp.coe_continuousLinearEquiv, MeasurableEquiv.coe_toLp_symm] using
      PiLp.volume_preserving_symm_measurableEquiv_toLp fun _ : ι ↦ ℂ
  have hdet : LinearMap.det ((sqrtScale hh).symm.toLinearMap : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) =
      ∏ i, (((√(h i) : ℝ) : ℂ))⁻¹ := by
    have : ((sqrtScale hh).symm.toLinearMap : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) =
        (Matrix.diagonal fun i ↦ (((√(h i) : ℝ) : ℂ))⁻¹).mulVecLin := by
      refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      obtain ⟨y, rfl⟩ := (sqrtScale hh).surjective x
      have hi : ((√(h i) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (hh i)).ne'
      simp [sqrtScale_apply, hi]
    rw [this, Matrix.det_mulVecLin, Matrix.det_diagonal]
  have hcomp : modelLattice hh Λ = ZLattice.comap ℝ
      (ZLattice.comap ℝ Λ ((sqrtScale hh).symm.restrictScalars ℝ).toLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).toLinearMap := by
    rw [ZLattice.comap_comp, modelLattice, euclideanModel,
      ContinuousLinearEquiv.trans_toLinearEquiv, LinearEquiv.coe_trans]
  rw [hcomp]
  refine (ZLattice.covolume_comap
    (ZLattice.comap ℝ Λ ((sqrtScale hh).symm.restrictScalars ℝ).toLinearMap)
    (F := EuclideanSpace ℂ ι) (he := hofLp)).trans ?_
  refine (ZLattice.covolume_comap_restrictScalars Λ (sqrtScale hh).symm).trans ?_
  rw [hdet, metricCovolume_def, map_prod, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [normSq_inv, inv_inv, normSq_ofReal, Real.mul_self_sqrt (hh i).le]

/-- The Euclidean dual of the image of {lean}`Λ` is the image of $`-i \Lambda^*`: a vector {lean}`m`
lies in it exactly when $`i m`, read back in $`\mathbb{C}^{\iota}`, lies in the alternating dual
$`\Lambda^*`. -/
private theorem mem_dual_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    {m : EuclideanSpace ℂ ι} :
    m ∈ ZLattice.dual (modelLattice hh Λ) ↔ I • euclideanModel hh m ∈ alternatingDual h Λ := by
  -- `Re H(u, l) = Im H(i u, l)` turns one integrality condition into the other.
  have key (l : ι → ℂ) : ⟪m, (euclideanModel hh).symm l⟫ =
      (hermitianPairing h (I • euclideanModel hh m) l).im := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, I_mul_im, ← inner_euclideanModel_symm,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [ZLattice.mem_dual, mem_alternatingDual]
  constructor
  · intro hm l hl
    obtain ⟨k, hk⟩ := hm ((euclideanModel hh).symm l) (by simpa using hl)
    exact ⟨k, by rw [← key, hk]⟩
  · intro hm y hy
    obtain ⟨k, hk⟩ := hm (euclideanModel hh y) hy
    refine ⟨k, ?_⟩
    rw [← (euclideanModel hh).symm_apply_apply y, key, hk]

omit [DecidableEq ι] in
/-- A sum over the image of {lean}`Λ` is a sum over {lean}`Λ`. -/
private theorem tsum_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    (F : EuclideanSpace ℂ ι → ℂ) :
    ∑' ℓ : modelLattice hh Λ, F ℓ = ∑' l : Λ, F ((euclideanModel hh).symm l) :=
  ((ZLattice.comap_equiv ℝ Λ (euclideanModel hh).toLinearEquiv).toEquiv.tsum_eq
    fun ℓ ↦ F ℓ).symm

/-- A sum over the Euclidean dual of the image of {lean}`Λ` is a sum over $`\Lambda^*`, through
$`\mu \mapsto -i \mu`. -/
private theorem tsum_dual_modelLattice (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    (F : EuclideanSpace ℂ ι → ℂ) :
    ∑' m : ZLattice.dual (modelLattice hh Λ), F m =
      ∑' m : alternatingDual h Λ, F ((euclideanModel hh).symm (-I • (m : ι → ℂ))) := by
  let e : ZLattice.dual (modelLattice hh Λ) ≃ alternatingDual h Λ :=
    Equiv.subtypeEquiv
      { toFun := fun m ↦ I • euclideanModel hh m
        invFun := fun m ↦ (euclideanModel hh).symm (-I • m)
        left_inv := fun m ↦ by simp [smul_smul]
        right_inv := fun m ↦ by simp [smul_smul] }
      fun _ ↦ mem_dual_modelLattice hh Λ
  exact (e.symm.tsum_eq fun m ↦ F m).symm

/-! ### Poisson summation for the twisted Gaussian -/

/-- The twisted Gaussian $`\exp(-\pi t \|x\|^2 + 2\pi i \langle a, x\rangle)` with $`a = i w`, at
the image of {lean}`y`. -/
private theorem cexp_euclideanModel_symm (hh : ∀ i, 0 < h i) (w y : ι → ℂ) (t : ℝ) :
    cexp (-((π * t : ℝ) : ℂ) * ‖(euclideanModel hh).symm y‖ ^ 2 +
        2 * π * I * ⟪(euclideanModel hh).symm (I • w), (euclideanModel hh).symm y⟫) =
      cexp (2 * π * I * (hermitianPairing h y w).im) *
        Real.exp (-π * (hermitianPairing h y y).re * t) := by
  have hphase : ⟪(euclideanModel hh).symm (I • w), (euclideanModel hh).symm y⟫ =
      (hermitianPairing h y w).im := by
    rw [inner_euclideanModel_symm, map_smul, LinearMap.smul_apply, smul_eq_mul, I_mul_re,
      im_hermitianPairing_swap, neg_neg]
  rw [hphase, ← ofReal_pow, norm_euclideanModel_symm_sq, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Fourier transform of the twisted Gaussian, $`t^{-d} \exp(-\pi \|a - \xi\|^2 / t)` with
$`a = i w`, at the point $`\xi = -i \mu` of the Euclidean dual, times the phase
$`e(\langle z, \xi\rangle)` of Poisson summation.
-/
private theorem fourier_term_euclideanModel_symm (hh : ∀ i, 0 < h i) (z w m : ι → ℂ) (t : ℝ) :
    ((π : ℂ) / ((π * t : ℝ) : ℂ)) ^ ((Module.finrank ℝ (EuclideanSpace ℂ ι) : ℂ) / 2) *
        cexp (-(π : ℂ) ^ 2 *
          ‖(euclideanModel hh).symm (I • w) - (euclideanModel hh).symm (-I • m)‖ ^ 2 /
            ((π * t : ℝ) : ℂ)) *
        cexp (2 * π * I * ⟪(euclideanModel hh).symm z, (euclideanModel hh).symm (-I • m)⟫) =
      ((t ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * (cexp (2 * π * I * (hermitianPairing h m z).im) *
        Real.exp (-π * (hermitianPairing h (w + m) (w + m)).re * t⁻¹)) := by
  have hnorm : (‖(euclideanModel hh).symm (I • w) - (euclideanModel hh).symm (-I • m)‖ : ℂ) ^ 2 =
      ((hermitianPairing h (w + m) (w + m)).re : ℂ) := by
    rw [← map_sub, ← ofReal_pow, norm_euclideanModel_symm_sq]
    simp [← smul_add]
  have hphase : ⟪(euclideanModel hh).symm z, (euclideanModel hh).symm (-I • m)⟫ =
      (hermitianPairing h m z).im := by
    rw [inner_euclideanModel_symm, im_hermitianPairing_swap]
    simp [-hermitianPairing_apply]
  -- `finrank ℝ ℂ^ι = 2d`, so the prefactor `(π / (π t))^(2d / 2)` is `t^(-d)`.
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
    simp [(euclideanModel hh).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, mul_comm]
  rw [hnorm, hphase, hfinrank]
  push_cast
  field_simp
  simp

/-- *Poisson summation for the Eisenstein–Kronecker theta function.* For $`t > 0`,
$`\sum_{\lambda \in \Lambda} e(\langle z + \lambda, w\rangle) \exp(-\pi t H(z + \lambda, z + \lambda)) = (\operatorname{vol}_H \Lambda \cdot t^d)^{-1} \sum_{\mu \in \Lambda^*} e(\langle \mu, z\rangle) \exp(-\pi H(w + \mu, w + \mu) / t)`.
-/
private theorem tsum_cexp_mul_rexp_eq (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z w : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h (z + l) w).im) *
        Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) =
      ((metricCovolume h Λ * t ^ Fintype.card ι : ℝ) : ℂ)⁻¹ *
        ∑' m : alternatingDual h Λ, cexp (2 * π * I * (hermitianPairing h m z).im) *
          Real.exp (-π * (hermitianPairing h (w + m) (w + m)).re * t⁻¹) := by
  have hb : 0 < ((π * t : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos ht
  -- Poisson summation for the Gaussian `exp(-π t ‖x‖²)` twisted by the plane wave `e(⟪x, a⟫)`,
  -- `a = i w`, over the image of `Λ` in the Euclidean model.
  let f : 𝓢(EuclideanSpace ℂ ι, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x ↦ (𝐞 ⟪x, (euclideanModel hh).symm (I • w)⟫ : ℂ))
      (SchwartzMap.gaussian hb)
  have hf : (f : EuclideanSpace ℂ ι → ℂ) = fun x ↦
      cexp (-((π * t : ℝ) : ℂ) * ‖x‖ ^ 2 + 2 * π * I * ⟪(euclideanModel hh).symm (I • w), x⟫) := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (Real.hasTemperateGrowth_fourierChar_inner _),
      SchwartzMap.gaussian_apply, Real.fourierChar_apply, smul_eq_mul, ← Complex.exp_add,
      real_inner_comm]
    congr 1
    push_cast
    ring
  have hP :=
    SchwartzMap.tsum_eq_tsum_dual_fourier f (modelLattice hh Λ) ((euclideanModel hh).symm z)
  rw [covolume_modelLattice, tsum_modelLattice hh Λ fun x ↦ f ((euclideanModel hh).symm z + x),
    tsum_dual_modelLattice hh Λ fun x ↦ 𝓕 (f : EuclideanSpace ℂ ι → ℂ) x *
      cexp (2 * π * I * ⟪(euclideanModel hh).symm z, x⟫)] at hP
  beta_reduce at hP
  simp only [← map_add, hf, fourier_gaussian_innerProductSpace' hb, cexp_euclideanModel_symm,
    fourier_term_euclideanModel_symm] at hP
  rw [hP, tsum_mul_left, ← mul_assoc, ofReal_mul, mul_inv]

/-! ### The theta transformation formula -/

open scoped Classical in
/-- The full theta sum over {lean}`Λ`, including the summand at $`\lambda = -z`, is
{name}`kroneckerTheta` plus that summand $`e(\langle-z, w\rangle) = e(\langle w, z\rangle)` when
$`z \in \Lambda`. -/
private theorem tsum_cexp_mul_rexp_eq_kroneckerTheta (hh : ∀ i, 0 < h i)
    (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z w : ι → ℂ) {t : ℝ}
    (ht : 0 < t) :
    ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h l w).im) *
        Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) =
      kroneckerTheta h Λ 0 z w t + if z ∈ Λ then cexp (2 * π * I * (hermitianPairing h w z).im)
        else 0 := by
  set c := cexp (2 * π * I * (hermitianPairing h w z).im) with hc
  -- The omitted summand at `-z`, as a family over `Λ`.
  have hsingle : HasSum (fun l : Λ ↦ if (l : ι → ℂ) = -z then c else 0)
      (if z ∈ Λ then c else 0) := by
    split_ifs with hz
    · convert hasSum_ite_eq (⟨-z, neg_mem hz⟩ : Λ) c using 2 with l
      simp [Subtype.ext_iff]
    · convert hasSum_zero with l
      refine ite_eq_right_iff.2 fun hl ↦ (hz ?_).elim
      rw [← neg_neg z, ← hl]
      exact neg_mem l.property
  refine (((hasSum_kroneckerTheta Λ 0 z w hh ht).add hsingle).congr_fun fun l ↦ ?_).tsum_eq
  by_cases hl : (l : ι → ℂ) = -z
  · simp [hl, hc, kroneckerThetaTerm_neg_self, im_hermitianPairing_swap h z w,
      -hermitianPairing_apply]
  · simp [hl, kroneckerThetaTerm_of_ne _ z w t hl]

open scoped Classical in
/-- *The theta transformation formula* for the Eisenstein–Kronecker theta function with $`\nu = 0`.
For a full lattice $`\Lambda \subseteq \mathbb{C}^{\iota}`, a positive definite diagonal Hermitian
form $`H`, $`z, w \in \mathbb{C}^{\iota}` and $`t > 0`,

$`\Theta(z, w, t; \Lambda) + \delta_{z \in \Lambda} e(\langle w, z\rangle) = \frac{e(\langle w, z\rangle)}{\operatorname{vol}_H \Lambda \cdot t^d} \cdot \left(\Theta(w, z, 1/t; \Lambda^*) + \delta_{w \in \Lambda^*} e(\langle z, w\rangle)\right)`,

where $`\Theta = \operatorname{kroneckerTheta}(h) \cdot 0`,
$`\langle z, w\rangle = \operatorname{Im} H(z, w)`, $`e(x) = \exp(2\pi i x)`, $`\Lambda^*` is the
alternating dual and $`\operatorname{vol}_H \Lambda` the metric covolume. The terms with $`\delta`
are the summands at $`\lambda = -z` and at $`\mu = -w` that the theta function omits. -/
theorem kroneckerTheta_zero_functional_equation (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z w : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    kroneckerTheta h Λ 0 z w t +
        (if z ∈ Λ then cexp (2 * π * I * (hermitianPairing h w z).im) else 0) =
      cexp (2 * π * I * (hermitianPairing h w z).im) /
          ((metricCovolume h Λ * t ^ Fintype.card ι : ℝ) : ℂ) *
        (kroneckerTheta h (alternatingDual h Λ) 0 w z t⁻¹ +
          if w ∈ alternatingDual h Λ then cexp (2 * π * I * (hermitianPairing h z w).im)
            else 0) := by
  have hh' (i : ι) : h i ≠ 0 := (hh i).ne'
  have := discreteTopology_alternatingDual Λ hh'
  have := isZLattice_alternatingDual Λ hh'
  -- `e(⟨z + λ, w⟩) = e(⟨z, w⟩) e(⟨λ, w⟩)`, and `e(⟨w, z⟩) e(⟨z, w⟩) = 1`.
  have hphase := exp_mul_exp_im_hermitianPairing h z w
  have hshift : ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h (z + l) w).im) *
        Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) =
      cexp (2 * π * I * (hermitianPairing h z w).im) *
        ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h l w).im) *
          Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [map_add, LinearMap.add_apply, add_im, ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  -- Poisson summation for the shifted sum, then cancel the phase `e(⟨z, w⟩)` with `hphase`.
  have hP := hshift.symm.trans (tsum_cexp_mul_rexp_eq hh Λ z w ht)
  rw [← tsum_cexp_mul_rexp_eq_kroneckerTheta hh Λ z w ht,
    ← tsum_cexp_mul_rexp_eq_kroneckerTheta hh (alternatingDual h Λ) w z (inv_pos.2 ht)]
  set S := ∑' l : Λ, cexp (2 * π * I * (hermitianPairing h l w).im) *
    Real.exp (-π * (hermitianPairing h (z + l) (z + l)).re * t)
  linear_combination cexp (2 * π * I * (hermitianPairing h w z).im) * hP - S * hphase

end TauCeti.EisensteinKronecker
