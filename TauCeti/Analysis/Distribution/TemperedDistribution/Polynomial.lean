/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.MulLeft
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import scripts.DocRoles

set_option doc.verso true

/-!
# Tempered distributions with spectrum at the origin are the polynomials

On a finite-dimensional real inner product space $`E`, a tempered distribution $`u` with values in a
normed space $`F` has its Fourier transform supported in $`\{0\}` if and only if $`u` is a
polynomial function with coefficients in $`F`. This is the sense in which the homogeneous
Littlewood–Paley decomposition $`u = \sum_{j \in \mathbb{Z}} P_j u` holds modulo polynomials, and in
which the homogeneous Besov spaces $`\dot B^s_{p,q}` are spaces of distributions modulo polynomials:
the homogeneous blocks $`P_j` see $`u` only modulo distributions whose Fourier transform vanishes on
$`E \setminus \{0\}`
({name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley")}`TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_of_isVanishingOn_fourier_sub`),
and the reconstruction
{name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley")}`TemperedDistribution.exists_tendsto_sum_homogeneousLittlewoodPaleyBlock_add`
recovers $`u` modulo the same class. Both hold for distributions with values in any normed space
$`F`, and so does the characterization here.

The polynomial functions are the submodule {forward}`TemperedDistribution.polynomialFunctions` (for
$`E` and $`F`) of $`\mathcal{S}'(E, F)` spanned by the functions
$`x \mapsto \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle c` with $`c \in F`. A scalar
function $`g` of temperate growth acts as the tempered distribution
$`\operatorname{smulLeftCLM}(\mathbb{C}, g, 1)`, $`f \mapsto \int g f`, where $`1` is the constant
function, the tempered distribution {name}`MeasureTheory.Measure.toTemperedDistribution` of
{name}`MeasureTheory.volume`; the function $`g c` acts as $`f \mapsto \left(\int g f\right) c`, the
post-composition of $`\operatorname{smulLeftCLM}(\mathbb{C}, g, 1)` with $`z \mapsto z \cdot c`.
Only scalar integrals occur, so $`F` need not be complete. For $`F = \mathbb{C}` the polynomial
functions are spanned by the products of linear forms
({forward}`TemperedDistribution.polynomialFunctions_complex_eq_span`); in the coordinates of any
basis $`b` of $`E` they are exactly the functions $`x \mapsto P(\operatorname{repr}_b(x))` for
complex polynomials $`P`
({forward}`TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`).

## The argument

The inverse Fourier transform of a derivative of the Dirac distribution at the origin is a
monomial:

$`\mathcal{F}^-(\partial_{m_0} \cdots \partial_{m_{n-1}} \delta_0) = (-2\pi i)^n \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle`

({forward}`TemperedDistribution.fourierInv_iteratedLineDerivOp_delta_zero`), by induction on $`n`
from $`\mathcal{F}^- \delta_0 = 1` and
$`\mathcal{F}^-(\partial_m T) = -2\pi i \langle x, m\rangle \mathcal{F}^- T`, and with coefficients
$`c \in F` the same holds after post-composition with $`z \mapsto z \cdot c`
({forward}`TemperedDistribution.fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero`).
So $`\mathcal{F}^-` maps the span of the distributions $`f \mapsto (\partial^m \delta_0)(f) \cdot c`
onto the polynomial functions
({forward}`TemperedDistribution.polynomialFunctions_eq_map_fourierInv`). A tempered distribution
with values in $`F` is supported in $`\{0\}` exactly when it lies in that span
({name}`Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span`), and
$`\mathcal{F}` is a linear equivalence, which gives the characterization
({forward}`TemperedDistribution.isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions`).

## Main declarations

* {forward}`TemperedDistribution.polynomialFunctions`: the polynomial functions on $`E` with values
  in $`F` as a submodule of $`\mathcal{S}'(E, F)`, with
  {forward (full := TemperedDistribution.polynomialFunctions_eq_span)}`polynomialFunctions_eq_span`,
  the monomials
  {forward (full := TemperedDistribution.postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions)}`postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions`,
  the constants
  {forward (full := TemperedDistribution.postcomp_toSpanSingleton_toTemperedDistribution_volume_mem_polynomialFunctions)}`postcomp_toSpanSingleton_toTemperedDistribution_volume_mem_polynomialFunctions`,
  and the closure under multiplication by linear forms
  {forward (full := TemperedDistribution.smulLeftCLM_inner_mem_polynomialFunctions)}`smulLeftCLM_inner_mem_polynomialFunctions`.
* {forward}`TemperedDistribution.polynomialFunctions_complex_eq_span`: the scalar polynomial
  functions are spanned by the products of linear forms, with the scalar monomials
  {forward (full := TemperedDistribution.smulLeftCLM_prod_inner_mem_polynomialFunctions)}`smulLeftCLM_prod_inner_mem_polynomialFunctions`
  and the constant
  {forward (full := TemperedDistribution.toTemperedDistribution_volume_mem_polynomialFunctions)}`toTemperedDistribution_volume_mem_polynomialFunctions`.
* {forward}`TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`: the scalar
  polynomial functions are the functions $`x \mapsto P(\operatorname{repr}_b(x))` for
  {forward_lean (ns := TemperedDistribution)}`(P : MvPolynomial ι ℂ)`, for any basis $`b`.
* {forward}`TemperedDistribution.fourierInv_iteratedLineDerivOp_delta_zero` and
  {forward}`TemperedDistribution.fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero`:
  the inverse Fourier transform of $`\partial^m \delta_0`, and of
  $`f \mapsto (\partial^m \delta_0)(f) \cdot c`.
* {forward}`TemperedDistribution.isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions` and
  {forward}`TemperedDistribution.dsupport_fourier_subset_singleton_zero_iff_mem_polynomialFunctions`:
  a tempered distribution with values in $`F` has spectrum in $`\{0\}` if and only if it is a
  polynomial function with coefficients in $`F`.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, Section 2.4 (distributions supported at a point, and tempered distributions
  whose Fourier transform is supported at the origin).
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (homogeneous Besov spaces as spaces of distributions modulo polynomials).
-/

public section

open MeasureTheory Set Submodule
open FourierTransform Distribution Real
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (E F) in
/-- The *polynomial functions* on {lean}`E` with values in {lean}`F`, as tempered distributions: the
complex span of the functions $`x \mapsto \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle c`
with $`c \in F`. Such a function acts on Schwartz functions by
$`f \mapsto \left(\int \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle f(x)\,dx\right) c`,
the scalar product $`\operatorname{smulLeftCLM}(\mathbb{C}, \prod_i \langle \cdot, m_i\rangle, 1)`
of the constant $`1`, which is {lean}`(volume : Measure E).toTemperedDistribution` with the values
sent along $`z \mapsto z \cdot c`; only scalar integrals occur, so {lean}`F` need not be complete.
The empty product gives the constant functions $`c`. For $`F = \mathbb{C}` these are spanned by the
products of linear forms alone
({forward}`TemperedDistribution.polynomialFunctions_complex_eq_span`); in the coordinates of a basis
they are the functions $`x \mapsto P(x_1, \ldots, x_n)` for complex polynomials $`P`
({forward}`TemperedDistribution.mem_polynomialFunctions_iff_exists_mvPolynomial`). -/
noncomputable def polynomialFunctions : Submodule ℂ 𝓢'(E, F) :=
  span ℂ (⋃ n : ℕ, range fun p : (Fin n → E) × F ↦
    PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ p.2)
      (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, p.1 i⟫ : ℂ))
        (volume : Measure E).toTemperedDistribution))

/-- The polynomial functions are the span of the products of linear forms times vectors. -/
theorem polynomialFunctions_eq_span : polynomialFunctions E F =
    span ℂ (⋃ n : ℕ, range fun p : (Fin n → E) × F ↦
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ p.2)
        (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, p.1 i⟫ : ℂ))
          (volume : Measure E).toTemperedDistribution)) :=
  (rfl)

/-- A product $`x \mapsto \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle c` of linear forms
and a vector is a polynomial function. -/
theorem postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions {n : ℕ}
    (m : Fin n → E) (c : F) :
    PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
        (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
          (volume : Measure E).toTemperedDistribution) ∈ polynomialFunctions E F :=
  subset_span (mem_iUnion.2 ⟨n, (m, c), rfl⟩)

/-- A product $`x \mapsto \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle` of linear forms is
a scalar polynomial function. -/
@[simp]
theorem smulLeftCLM_prod_inner_mem_polynomialFunctions {n : ℕ} (m : Fin n → E) :
    smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ)) (volume : Measure E).toTemperedDistribution ∈
      polynomialFunctions E ℂ := by
  have h := postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions m (1 : ℂ)
  rwa [PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul, one_smul] at h

/-- *Scalar polynomial functions.* The scalar polynomial functions are the span of the products
$`x \mapsto \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle` of linear forms, the empty
product being the constant function $`1`, the tempered distribution
{name}`MeasureTheory.Measure.toTemperedDistribution` of {name}`MeasureTheory.volume`. -/
theorem polynomialFunctions_complex_eq_span : polynomialFunctions E ℂ =
    span ℂ (⋃ n : ℕ, range fun m : Fin n → E ↦
      smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
        (volume : Measure E).toTemperedDistribution) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, p, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul]
    exact smul_mem _ _ (subset_span (mem_iUnion.2 ⟨n, p.1, rfl⟩))
  · rintro _ ⟨_, ⟨n, rfl⟩, m, rfl⟩
    exact smulLeftCLM_prod_inner_mem_polynomialFunctions m

/-- A constant function {lean}`c` is a polynomial function. -/
theorem postcomp_toSpanSingleton_toTemperedDistribution_volume_mem_polynomialFunctions (c : F) :
    PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
      (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E F := by
  simpa using postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions
    (E := E) Fin.elim0 c

/-- The constant function $`1` is a scalar polynomial function. -/
@[simp]
theorem toTemperedDistribution_volume_mem_polynomialFunctions :
    (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E ℂ := by
  simpa using smulLeftCLM_prod_inner_mem_polynomialFunctions (E := E) Fin.elim0

/-- The product of a polynomial function with a linear form {lean}`fun x : E ↦ (⟪x, w⟫ : ℂ)` is a
polynomial function. -/
theorem smulLeftCLM_inner_mem_polynomialFunctions {u : 𝓢'(E, F)}
    (hu : u ∈ polynomialFunctions E F) (w : E) :
    smulLeftCLM F (fun x : E ↦ (⟪x, w⟫ : ℂ)) u ∈ polynomialFunctions E F := by
  refine (span_le (p := (polynomialFunctions E F).comap _).2 ?_) hu
  rintro _ ⟨_, ⟨n, rfl⟩, p, rfl⟩
  have hprod : (fun x : E ↦ ∏ i, (⟪x, p.1 i⟫ : ℂ)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.prod _ fun i _ ↦ by fun_prop
  rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe, ← postcomp_smulLeftCLM,
    smulLeftCLM_smulLeftCLM_apply hprod (by fun_prop)]
  convert postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions
    (Fin.cons w p.1) p.2 using 4
  funext x
  simp [Fin.prod_univ_succ, mul_comm]

/-- *The inverse Fourier transform of a derivative of $`\delta_0` is a monomial.* For directions
$`m_0, \ldots, m_{n-1}`, $`\mathcal{F}^-(\partial_{m_0} \cdots \partial_{m_{n-1}} \delta_0)` is the
function $`x \mapsto (-2\pi i)^n \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle`. -/
theorem fourierInv_iteratedLineDerivOp_delta_zero {n : ℕ} (m : Fin n → E) :
    𝓕⁻ (∂^{m} (delta (0 : E))) = (-(2 * π * Complex.I)) ^ n •
      smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
        (volume : Measure E).toTemperedDistribution := by
  induction n with
  | zero => simp [fourierInv_delta_zero]
  | succ n ih =>
    have hprod : (fun x : E ↦ ∏ i, (⟪x, Fin.tail m i⟫ : ℂ)).HasTemperateGrowth :=
      Function.HasTemperateGrowth.prod _ fun i _ ↦ by fun_prop
    rw [LineDeriv.iteratedLineDerivOp_succ_left, fourierInv_lineDerivOp_eq, ih, map_smul,
      smulLeftCLM_smulLeftCLM_apply hprod (by fun_prop), smul_smul, pow_succ']
    congr 3
    funext x
    simp [Fin.prod_univ_succ, Fin.tail, mul_comm]

/-- *The inverse Fourier transform of a derivative of $`\delta_0` with values in {lean}`F`.* For
directions $`m_0, \ldots, m_{n-1}` and $`c \in F`, the inverse Fourier transform of
$`f \mapsto (\partial_{m_0} \cdots \partial_{m_{n-1}} \delta_0)(f) \cdot c` is the function
$`x \mapsto (-2\pi i)^n \langle x, m_0\rangle \cdots \langle x, m_{n-1}\rangle c`. -/
theorem fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero {n : ℕ}
    (m : Fin n → E) (c : F) :
    𝓕⁻ (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
        (∂^{m} (delta (0 : E)))) = (-(2 * π * Complex.I)) ^ n •
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ c)
        (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, m i⟫ : ℂ))
          (volume : Measure E).toTemperedDistribution) := by
  rw [fourierInv_postcomp, fourierInv_iteratedLineDerivOp_delta_zero, map_smul]

/-- *The polynomial functions are the inverse Fourier transforms of the distributions supported
at the origin*: the image under $`\mathcal{F}^-` of the span of the distributions
$`f \mapsto (\partial^m \delta_0)(f) \cdot c`, $`c \in F`. -/
theorem polynomialFunctions_eq_map_fourierInv :
    polynomialFunctions E F =
      (span ℂ (⋃ n : ℕ, range fun p : (Fin n → E) × F ↦
        PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) (ContinuousLinearMap.toSpanSingleton ℂ p.2)
          (∂^{p.1} (delta (0 : E))))).map
        ((fourierEquiv ℂ 𝓢'(E, F)).symm : 𝓢'(E, F) →ₗ[ℂ] 𝓢'(E, F)) := by
  have hc (n : ℕ) : (-(2 * π * Complex.I)) ^ n ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 (mul_ne_zero (by simp [pi_ne_zero]) Complex.I_ne_zero))
  rw [map_span]
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, p, rfl⟩
    have h := fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero p.1 p.2
    rw [← inv_smul_eq_iff₀ (hc n)] at h
    simp only [← h]
    exact smul_mem _ _ (subset_span ⟨_, ⟨_, ⟨n, rfl⟩, p, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, p, rfl⟩, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, fourierEquiv_symm_apply,
      fourierInv_postcomp_toSpanSingleton_iteratedLineDerivOp_delta_zero]
    exact smul_mem _ _
      (postcomp_toSpanSingleton_smulLeftCLM_prod_inner_mem_polynomialFunctions p.1 p.2)

/-- *Tempered distributions with spectrum at the origin are the polynomials.* The Fourier transform
of a tempered distribution {lean}`u` with values in {lean}`F` vanishes on $`E \setminus \{0\}` if
and only if {lean}`u` is a polynomial function with coefficients in {lean}`F`. -/
theorem isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions {u : 𝓢'(E, F)} :
    IsVanishingOn (𝓕 u : 𝓢'(E, F)) {0}ᶜ ↔ u ∈ polynomialFunctions E F := by
  rw [polynomialFunctions_eq_map_fourierInv, mem_map_equiv, LinearEquiv.symm_symm,
    fourierEquiv_apply, ← Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span,
    Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_compl_singleton,
    disjoint_compl_left_iff_subset]

/-- *Tempered distributions with spectrum at the origin are the polynomials*, stated with the
support: the Fourier transform of a tempered distribution {lean}`u` with values in {lean}`F` is
supported in $`\{0\}` if and only if {lean}`u` is a polynomial function with coefficients in
{lean}`F`.
-/
theorem dsupport_fourier_subset_singleton_zero_iff_mem_polynomialFunctions {u : 𝓢'(E, F)} :
    dsupport (𝓕 u : 𝓢'(E, F)) ⊆ {0} ↔ u ∈ polynomialFunctions E F := by
  rw [← isVanishingOn_fourier_compl_zero_iff_mem_polynomialFunctions,
    Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _ isOpen_compl_singleton,
    disjoint_compl_left_iff_subset]

section Coordinates

variable {ι : Type*} (b : Module.Basis ι ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
/-- {name}`Function.HasTemperateGrowth.mvPolynomial_eval_basis_repr` for complex polynomials, stated
with the coercion {name}`Complex.ofReal` of this file's statements so that it can be rewritten with.
-/
private theorem hasTemperateGrowth_eval_repr (P : MvPolynomial ι ℂ) :
    (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P).HasTemperateGrowth :=
  have : Finite ι := Module.Finite.finite_basis b
  Function.HasTemperateGrowth.mvPolynomial_eval_basis_repr b P

/-- Polynomials in the coordinates of {lean}`b` act additively as tempered distributions. -/
private theorem smulLeftCLM_eval_repr_add (P Q : MvPolynomial ι ℂ) :
    smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (P + Q))
        (volume : Measure E).toTemperedDistribution =
      smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P)
          (volume : Measure E).toTemperedDistribution +
        smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) Q)
          (volume : Measure E).toTemperedDistribution := by
  have h : (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (P + Q)) =
      (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P) +
        fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) Q := by
    ext x
    simp
  rw [h, smulLeftCLM_add (hasTemperateGrowth_eval_repr b P) (hasTemperateGrowth_eval_repr b Q),
    add_apply]

/-- A polynomial in the coordinates of {lean}`b` is a polynomial function. -/
private theorem smulLeftCLM_eval_repr_mem_polynomialFunctions (P : MvPolynomial ι ℂ) :
    smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P)
      (volume : Measure E).toTemperedDistribution ∈ polynomialFunctions E ℂ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, smulLeftCLM_const]
    exact smul_mem _ _ toTemperedDistribution_volume_mem_polynomialFunctions
  | add p q hp hq =>
    rw [smulLeftCLM_eval_repr_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    -- The coordinate `xᵢ` is the linear form `⟪·, w⟫` of the Riesz representative `w` of
    -- `b.coord i`.
    have : Finite ι := Module.Finite.finite_basis b
    set w := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b.coord i))
    have h : (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (p * MvPolynomial.X i)) =
        (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) p) * fun x ↦ (⟪x, w⟫ : ℂ) := by
      ext x
      simp only [Pi.mul_apply, map_mul, MvPolynomial.eval_X, w]
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp
    rw [h, ← smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_eval_repr b p) (by fun_prop)]
    exact smulLeftCLM_inner_mem_polynomialFunctions hp w

/-- *Polynomial functions in coordinates.* For a basis {lean}`b` of {lean}`E`, the polynomial
functions are the functions $`x \mapsto P(\operatorname{repr}_b(x))` for complex polynomials $`P` in
the coordinates of {lean}`b`. -/
theorem mem_polynomialFunctions_iff_exists_mvPolynomial {u : 𝓢'(E, ℂ)} :
    u ∈ polynomialFunctions E ℂ ↔ ∃ P : MvPolynomial ι ℂ,
      u = smulLeftCLM ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P)
        (volume : Measure E).toTemperedDistribution := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have : Finite ι := Module.Finite.finite_basis b
    have : Fintype ι := Fintype.ofFinite ι
    rw [polynomialFunctions_complex_eq_span] at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      -- Expanding `x` in the basis `b`, `⟪x, m⟫ = ∑ₖ ⟪b k, m⟫ xₖ` is linear in the coordinates.
      obtain ⟨n, m, rfl⟩ := mem_iUnion.1 hv
      refine ⟨∏ j, ∑ k, MvPolynomial.C (⟪b k, m j⟫ : ℂ) * MvPolynomial.X k, ?_⟩
      dsimp only
      congr 2
      funext x
      simp only [map_prod, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h : ⟪x, m j⟫ = ∑ k, ⟪b k, m j⟫ * b.repr x k := by
        conv_lhs => rw [← b.sum_repr x]
        simp_rw [sum_inner, real_inner_smul_left, mul_comm]
      exact_mod_cast h
    | zero => exact ⟨0, by simp only [map_zero, smulLeftCLM_const]; exact (zero_smul ℂ _).symm⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨P, rfl⟩ := hv
      obtain ⟨Q, rfl⟩ := hv'
      exact ⟨P + Q, (smulLeftCLM_eval_repr_add b P Q).symm⟩
    | smul c v _ hv =>
      obtain ⟨P, rfl⟩ := hv
      refine ⟨c • P, ?_⟩
      have h : (fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) (c • P)) =
          c • fun x ↦ MvPolynomial.eval (fun i ↦ (b.repr x i : ℂ)) P := by
        ext x
        simp
      rw [h, smulLeftCLM_smul (hasTemperateGrowth_eval_repr b P), smul_apply]
  · rintro ⟨P, rfl⟩
    exact smulLeftCLM_eval_repr_mem_polynomialFunctions b P

end Coordinates

end TemperedDistribution
