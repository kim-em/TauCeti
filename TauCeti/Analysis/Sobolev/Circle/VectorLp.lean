/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Fourier.Uniqueness
import scripts.DocRoles

set_option doc.verso true

/-!
# The circle Sobolev space $`H^0(S^1, E)` is $`L^2(S^1, E)`

Let $`E` be a complex Hilbert space. The Fourier-coefficient Sobolev space
$`H^0 = H^0(\operatorname{AddCircle}(T), E)` of {module}`TauCeti.Analysis.Sobolev.Circle.Basic` is
the space $`\mathcal{l}^2(\mathbb{Z}, E)` of square-summable $`E`-valued coefficient sequences. This
file identifies it with the square-integrable $`E`-valued functions on the circle, for normalized
Haar measure, by the vector-valued Parseval identity. For $`E = \mathbb{C}` this is
{name}`TauCeti.CircleSobolev.toLpₗᵢ`, built from Mathlib's scalar Fourier basis
{name}`AddCircle.fourierBasis`; Mathlib has no vector-valued Fourier basis.

The vector-valued Fourier modes are the isometric embeddings $`x \mapsto e_n x` of $`E` into
$`L^2(\operatorname{AddCircle}(T), E)`, where
$`(e_n x)(t) = \operatorname{fourier}(n)(t) \cdot x` for the scalar mode {name}`AddCircle.fourier`
({forward}`TauCeti.CircleSobolev.fourierModeₗᵢ`). Their inner products are those of the scalar
Fourier modes times those of $`E`, so they form an orthogonal family, and they pair with an $`L^2`
function $`f` through its Fourier coefficients ({name}`AddCircle.fourierCoeff`, which Mathlib
defines for vector values): $`\langle e_n x, f \rangle = \langle x, \hat{f}(n) \rangle`
({forward}`TauCeti.CircleSobolev.inner_fourierModeₗᵢ_left`). A function orthogonal to every mode
therefore has vanishing Fourier coefficients, and is zero by the uniqueness of Fourier coefficients
of integrable functions
({name}`MeasureTheory.Integrable.ae_eq_zero_of_forall_fourierCoeff_eq_zero`). Hence the modes span a
dense subspace, and $`L^2(\operatorname{AddCircle}(T), E)` is the Hilbert sum of the modes
({forward}`TauCeti.CircleSobolev.isHilbertSum_fourierModeₗᵢ`).

The Hilbert sum identifies $`L^2(\operatorname{AddCircle}(T), E)` with
$`\mathcal{l}^2(\mathbb{Z}, E)`, which is $`H^0`. Applied pointwise, this turns $`H^0`-valued maps
into maps with values in $`L^2(\operatorname{AddCircle}(T), E)`; for example, it turns the slices of
square-integrable sections of the cylinder $`\mathbb{R} \times S^1` into loops in $`H^0`
({name (scope := "TauCeti.Analysis.Sobolev.Cylinder.Slice.Fourier")}`TauCeti.CylinderSobolev.sliceLpₗᵢ`).

## Main definitions

* {forward}`TauCeti.CircleSobolev.fourierModeₗᵢ` applied to $`T` and $`n`: the Fourier mode
  $`x \mapsto e_n x` as a linear isometry over $`\mathbb{C}` from $`E` to
  $`L^2(\operatorname{AddCircle}(T), E)`.
* {forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ` applied to $`T`: the linear isometric equivalence
  over $`\mathbb{C}` from $`H^0(\operatorname{AddCircle}(T), E)` to
  $`L^2(\operatorname{AddCircle}(T), E)`.

## Main statements

* {forward}`TauCeti.CircleSobolev.isHilbertSum_fourierModeₗᵢ`:
  $`L^2(\operatorname{AddCircle}(T), E)` is the Hilbert sum of the Fourier modes.
* {forward}`TauCeti.CircleSobolev.fourierCoeff_toVectorLpₗᵢ` and
  {forward}`TauCeti.CircleSobolev.coeff_toVectorLpₗᵢ_symm`: the Fourier coefficients of
  the image of $`a` under {forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ` $`T` are the coefficients
  of $`a`.
* {forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ_single`: the monomial $`x e^{in\theta}` goes to the
  mode $`e_n x`.
* {forward}`TauCeti.CircleSobolev.toVectorLpₗᵢ_complex`: for $`E = \mathbb{C}` it is
  {name}`TauCeti.CircleSobolev.toLpₗᵢ`.

## References

* Y. Katznelson, _An Introduction to Harmonic Analysis_, 3rd ed., Cambridge University Press,
  2004, Chapter I (the Fourier coefficients of $`L^2` functions and Parseval's identity).
-/

public section

noncomputable section

open MeasureTheory AddCircle
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

namespace CircleSobolev

variable (T : ℝ) [hT : Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The vector-valued Fourier modes -/

/-- *The vector-valued Fourier modes.* The isometric embedding $`x \mapsto e_n x` of {lean}`E` into
$`L^2(\operatorname{AddCircle}(T), E)`, for normalized Haar measure, where
$`(e_n(x))(t) = \operatorname{fourier}(n, t) \cdot x`. -/
def fourierModeₗᵢ (n : ℤ) : E →ₗᵢ[ℂ] Lp E 2 (haarAddCircle (T := T)) :=
  { (fourierModeLp (T := T) 2 n).toLinearMap with
    norm_map' := norm_fourierModeLp n }

/-- The Hilbert-space Fourier mode is the general $`L^p` mode at exponent two. -/
theorem fourierModeₗᵢ_apply (n : ℤ) (x : E) :
    fourierModeₗᵢ T n x = fourierModeLp (T := T) 2 n x := by
  simp only [fourierModeₗᵢ, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe]

/-- The Fourier mode $`e_n x` is almost everywhere the function
{lean}`fun t ↦ AddCircle.fourier n t • x`. -/
theorem coeFn_fourierModeₗᵢ (n : ℤ) (x : E) :
    fourierModeₗᵢ T n x =ᵐ[haarAddCircle] fun t ↦ AddCircle.fourier n t • x := by
  rw [fourierModeₗᵢ_apply]
  exact coeFn_fourierModeLp n x

/-- The Fourier modes are orthonormal in the sense that
$`\langle e_m x, e_n y \rangle = \delta_{mn} \langle x, y \rangle`. -/
theorem inner_fourierModeₗᵢ_fourierModeₗᵢ (m n : ℤ) (x y : E) :
    ⟪fourierModeₗᵢ T m x, fourierModeₗᵢ T n y⟫_ℂ = (if m = n then 1 else 0) * ⟪x, y⟫_ℂ := by
  have h := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := T)) m n
  rw [AddCircle.fourierLp, AddCircle.fourierLp, ContinuousMap.inner_toLp] at h
  rw [L2.inner_def, ← h, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierModeₗᵢ T m x, coeFn_fourierModeₗᵢ T n y] with t hm hn
  rw [hm, hn, inner_smul_left, inner_smul_right]
  ring

/-- The vector-valued Fourier modes form an orthogonal family. -/
theorem orthogonalFamily_fourierModeₗᵢ :
    OrthogonalFamily ℂ (fun _ : ℤ ↦ E) (fourierModeₗᵢ T) := fun m n hmn x y ↦ by
  simp [inner_fourierModeₗᵢ_fourierModeₗᵢ, hmn]

/-! ### Fourier coefficients of $`L^2` functions -/

variable [CompleteSpace E]

/-- *Fourier coefficients as inner products.* The pairing of the Fourier mode $`e_n x` with
$`f \in L^2(\operatorname{AddCircle}(T), E)` is the pairing of {lean}`x` with the {lean}`n`-th
Fourier coefficient of {lean}`f`. -/
theorem inner_fourierModeₗᵢ_left (n : ℤ) (x : E) (f : Lp E 2 (haarAddCircle (T := T))) :
    ⟪fourierModeₗᵢ T n x, f⟫_ℂ = ⟪x, AddCircle.fourierCoeff f n⟫_ℂ := by
  rw [L2.inner_def, AddCircle.fourierCoeff, ←
    integral_inner (((Lp.memLp f).integrable one_le_two).fourier_smul (-n))]
  refine integral_congr_ae ((coeFn_fourierModeₗᵢ T n x).mono fun t ht ↦ ?_)
  dsimp only at ht ⊢
  rw [ht, inner_smul_left, inner_smul_right, AddCircle.fourier_neg]

/-- The Fourier coefficients of the mode $`e_n x` are {lean}`x` at {lean}`n` and $`0` elsewhere. -/
@[simp]
theorem fourierCoeff_fourierModeₗᵢ (n : ℤ) (x : E) :
    AddCircle.fourierCoeff (fourierModeₗᵢ T n x) = Pi.single n x := by
  funext m
  simp only [fourierModeₗᵢ_apply, fourierCoeff_fourierModeLp, Pi.single_apply]

/-- *The vector-valued Parseval theorem.* $`L^2(\operatorname{AddCircle}(T), E)` is the Hilbert sum
of the Fourier modes $`x \mapsto e_n x`. -/
theorem isHilbertSum_fourierModeₗᵢ :
    IsHilbertSum ℂ (fun _ : ℤ ↦ E) (fourierModeₗᵢ T) := by
  refine IsHilbertSum.mk (orthogonalFamily_fourierModeₗᵢ T) ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ((Lp.memLp f).integrable one_le_two).ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ ?_
  have h : ⟪fourierModeₗᵢ T n (AddCircle.fourierCoeff f n), f⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem n (LinearMap.mem_range_self _ _)) hf
  rwa [inner_fourierModeₗᵢ_left, inner_self_eq_zero] at h

/-! ### $`H^0` is $`L^2` of the circle -/

/-- *$`H^0(S^1, E)` is $`L^2(S^1, E)`.* The linear isometric equivalence between $`H^0` with values
in a complex Hilbert space {lean}`E` and the square-integrable {lean}`E`-valued functions on
{lean}`AddCircle T`, for normalized Haar measure, sending a coefficient sequence to the $`L^2` sum
of its Fourier series. -/
def toVectorLpₗᵢ : CircleSobolev 0 E ≃ₗᵢ[ℂ] Lp E 2 (haarAddCircle (T := T)) :=
  toℓ2ₗᵢ.trans (isHilbertSum_fourierModeₗᵢ T).linearIsometryEquiv.symm

/-- The Fourier series of $`a \in H^0` converges in $`L^2` to {lean}`toVectorLpₗᵢ T a`. -/
theorem hasSum_fourierModeₗᵢ_coeff (a : CircleSobolev 0 E) :
    HasSum (fun n ↦ fourierModeₗᵢ T n (a.coeff n)) (toVectorLpₗᵢ T a) := by
  convert (isHilbertSum_fourierModeₗᵢ T).hasSum_linearIsometryEquiv_symm (toℓ2ₗᵢ a) using 1
  · ext n
    rw [coe_toℓ2ₗᵢ, toℓ2_apply, weight_zero_left, one_smul]
  · rw [toVectorLpₗᵢ, LinearIsometryEquiv.trans_apply]

/-- The Fourier coefficients of the $`L^2` function of $`a \in H^0` are the coefficients of
{lean}`a`. -/
@[simp]
theorem fourierCoeff_toVectorLpₗᵢ (a : CircleSobolev 0 E) (n : ℤ) :
    AddCircle.fourierCoeff (toVectorLpₗᵢ T a) n = a.coeff n := by
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [← inner_fourierModeₗᵢ_left]
  refine (((innerSL ℂ (fourierModeₗᵢ T n x)).hasSum
    (hasSum_fourierModeₗᵢ_coeff T a)).unique ?_)
  convert _root_.hasSum_single n fun m hm ↦ ?_ using 1
  · simp
  · simp [inner_fourierModeₗᵢ_fourierModeₗᵢ, Ne.symm hm]

/-- The coefficients of the element of $`H^0` attached to an $`L^2` function are its Fourier
coefficients. -/
@[simp]
theorem coeff_toVectorLpₗᵢ_symm (f : Lp E 2 (haarAddCircle (T := T))) (n : ℤ) :
    ((toVectorLpₗᵢ T).symm f).coeff n = AddCircle.fourierCoeff f n := by
  rw [← fourierCoeff_toVectorLpₗᵢ T, LinearIsometryEquiv.apply_symm_apply]

/-- The Fourier monomial $`x e^{in\theta}` of $`H^0` is the Fourier mode $`e_n x`. -/
@[simp]
theorem toVectorLpₗᵢ_single (n : ℤ) (x : E) :
    toVectorLpₗᵢ T (single n x) = fourierModeₗᵢ T n x :=
  (toVectorLpₗᵢ T).symm.injective <| by
    rw [LinearIsometryEquiv.symm_apply_apply]
    ext m
    rw [coeff_toVectorLpₗᵢ_symm, fourierCoeff_fourierModeₗᵢ, coeff_single]

/-- For scalar values, {name}`toVectorLpₗᵢ` is the identification
{name}`TauCeti.CircleSobolev.toLpₗᵢ` built from Mathlib's Fourier basis. -/
theorem toVectorLpₗᵢ_complex : toVectorLpₗᵢ (E := ℂ) T = toLpₗᵢ T :=
  LinearIsometryEquiv.ext fun a ↦ (toVectorLpₗᵢ T).symm.injective <| by
    rw [LinearIsometryEquiv.symm_apply_apply]
    ext n
    rw [coeff_toVectorLpₗᵢ_symm, fourierCoeff_toLpₗᵢ]

end CircleSobolev

end TauCeti
