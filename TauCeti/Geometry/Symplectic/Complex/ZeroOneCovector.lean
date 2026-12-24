/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Dual
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`(0,1)`-covectors of an orthogonal complex structure

Let $`J` be an orthogonal complex structure on a real inner product space $`V`. A $`(0,1)`-covector
of $`(V, J)` is a real-linear functional $`D : V \to \mathbb{C}` that is complex antilinear,
$`D(J(w)) = -i D(w)` ({forward}`TauCeti.AlmostComplexStructure.zeroOneCovectors`); these form a
complex vector space, the fibre of $`\Lambda^{0,1}` on an almost complex manifold. The
complex-antilinear part $`\partial\operatorname{bar}(L, w) = (L(w) + i(L, J(w))) / 2` of a
real-linear $`L : V \to \mathbb{C}` is such a covector.

*The metric isomorphism.* The $`(0,1)`-part of the metric dual of a vector $`v`, doubled, is

$`v^\flat(w) = \langle v, w\rangle - i \langle J(v), w\rangle`

({forward}`TauCeti.AlmostComplexStructure.zeroOneFlat`), the conjugate of the Hermitian inner
product of $`(V, J)`
({forward}`TauCeti.AlmostComplexStructure.zeroOneFlat_apply_apply_eq_conj_inner`). It is a
$`(0,1)`-covector ({forward}`TauCeti.AlmostComplexStructure.zeroOneFlat_mem_zeroOneCovectors`), it
turns $`J` into $`i`, $`(J(v))^\flat = i v^\flat`
({forward}`TauCeti.AlmostComplexStructure.zeroOneFlat_apply_left`), and its real part is the metric
dual of $`v`. So $`v \mapsto v^\flat` is a complex linear isomorphism from $`V`, with the complex
structure $`J`, onto its $`(0,1)`-covectors, when $`V` is complete
({forward}`TauCeti.AlmostComplexStructure.zeroOneFlatEquiv`); the preimage of a covector is the
vector metrically dual to its real part ({name}`ContinuousLinearMap.reGradient`).

*$`\partial\operatorname{bar}` in the metric.* If $`g_1` and $`p` represent the real and imaginary
parts of $`L`, then $`2 \partial\operatorname{bar}(L) = (g_1 + J p)^\flat`
({forward}`TauCeti.AlmostComplexStructure.zeroOneFlat_add_apply_apply`,
{forward}`TauCeti.AlmostComplexStructure.zeroOneFlat_add_eq_two_smul_complexAntilinearPart`): the
vector $`g_1 + J p` of {module -checked}`TauCeti.Geometry.Symplectic.Complex.AntilinearPart` is the
vector metrically dual to $`2 \partial\operatorname{bar}(L)`.

*Expansion in an orthonormal basis.* In every orthonormal basis $`b`,
$`\sum_i L(b_i) b_i^\flat = 2 \partial\operatorname{bar}(L)`
({forward}`TauCeti.AlmostComplexStructure.sum_smul_zeroOneFlat_apply`). More generally, a
real-linear map $`T` out of $`V` that is complex linear for $`J`, $`T(J(v)) = i T(v)`, satisfies
$`\sum_i L(b_i) T(b_i) = T(v)` when $`v` is dual to the real part of
$`2 \partial\operatorname{bar}(L)`
({forward}`TauCeti.AlmostComplexStructure.sum_smul_apply_eq_apply_of_inner_eq_re`). Thus the
expansion depends only on the complex-antilinear part of $`L`.

*The Hermitian metric.* In every orthonormal basis $`b`, the Hilbert–Schmidt pairing of two such
covectors is twice the Hermitian form of $`(V, J)`,

$`\sum_i \overline{v^\flat(b_i)} w^\flat(b_i) = 2 (\langle v, w\rangle - i \langle v, J(w)\rangle)`

({forward}`TauCeti.AlmostComplexStructure.sum_conj_zeroOneFlat_mul_zeroOneFlat`), so taking
$`w = v`, $`\sum_i |v^\flat(b_i)|^2 = 2 \|v\|^2`
({forward}`TauCeti.AlmostComplexStructure.sum_norm_sq_zeroOneFlat`).

Through Clifford multiplication on the canonical spinor these identify the negative half-spinors of
the canonical $`\mathrm{Spin}^c` structure of an almost Hermitian four-manifold with
$`\Lambda^{0,1}`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor")}`TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorZeroOneEquiv`).
In the pointwise model, for a real-linear $`L : V \to \mathbb{C}` on the canonical line, the Dirac
symbol $`\sum_i L(b_i) c(b_i) u_0` is $`c(v) u_0` with $`v^\flat = 2 \partial\operatorname{bar}(L)`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac")}`TauCeti.SeibergWitten.sum_smul_ι_apply_eq_ι_apply_of_inner_eq_re`),
and on the fibres of the canonical $`\mathrm{Spin}^c` structure it is
$`2 \partial\operatorname{bar}(L)` under that identification
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor") (full := TauCeti.OrthonormalFrameBundle.coe_canonicalNegativeHalfSpinorZeroOneEquiv_sum_smul_cliffordMul_apply)}`coe_canonicalNegativeHalfSpinorZeroOneEquiv_sum_smul_cliffordMul_apply`,
in the namespace
{name (scope := "TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic")}`TauCeti.OrthonormalFrameBundle`).

## Main definitions

* {forward}`TauCeti.AlmostComplexStructure.zeroOneCovectors`: the complex-antilinear real
  functionals.
* {forward}`TauCeti.AlmostComplexStructure.zeroOneFlat`:
  $`v \mapsto \langle v, \cdot\rangle - i \langle J(v), \cdot\rangle`.
* {forward}`TauCeti.AlmostComplexStructure.zeroOneFlatEquiv`: the complex linear isomorphism of
  $`(V, J)` with its $`(0,1)`-covectors.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.zeroOneFlat_add_apply_apply`:
  $`2 \partial\operatorname{bar}(L) = (g_1 + J p)^\flat`.
* {forward}`TauCeti.AlmostComplexStructure.sum_conj_zeroOneFlat_mul_zeroOneFlat`: the
  Hilbert–Schmidt pairing is twice the Hermitian form.
* {forward}`TauCeti.AlmostComplexStructure.sum_smul_zeroOneFlat_apply`:
  $`\sum_i L(b_i) b_i^\flat = 2 \partial\operatorname{bar}(L)`.
* {forward}`TauCeti.AlmostComplexStructure.sum_smul_apply_eq_apply_of_inner_eq_re`:
  $`\sum_i L(b_i) T(b_i) = T(v)` for complex linear $`T` and $`v` dual to the real part of
  $`2 \partial\operatorname{bar}(L)`.

## References

* D. Huybrechts, _Complex Geometry_, Springer, 2005, Section 1.2.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate RealInnerProductSpace

namespace TauCeti.AlmostComplexStructure

/-! ### The $`(0,1)`-covectors -/

section ZeroOneCovectors

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  (J : AlmostComplexStructure V)

/-- *The $`(0,1)`-covectors* of a complex structure {lean}`J`: the real-linear functionals
$`D : V \to \mathbb{C}` that are complex antilinear, $`D(J(w)) = -i D(w)`. They form a complex
subspace of the real-linear functionals. -/
def zeroOneCovectors : Submodule ℂ (V →L[ℝ] ℂ) where
  carrier :=
    {D | IsComplexAntilinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ I) (D : V →ₗ[ℝ] ℂ)}
  add_mem' hD hD' := hD.add hD'
  zero_mem' := isComplexAntilinear_zero
  smul_mem' z D hD := isComplexAntilinear_of_apply fun w ↦ by
    simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, DistribSMul.toLinearMap_apply, smul_eq_mul, hD.apply w]
    ring

variable {J}

/-- A $`(0,1)`-covector is complex antilinear, for {lean}`J` on {lean}`V` and multiplication by $`i`
on $`\mathbb{C}`. -/
theorem mem_zeroOneCovectors_iff_isComplexAntilinear {D : V →L[ℝ] ℂ} :
    D ∈ zeroOneCovectors J ↔
      IsComplexAntilinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ I) (D : V →ₗ[ℝ] ℂ) :=
  Iff.rfl

/-- The pointwise form of membership: $`D(J(w)) = -i D(w)` for every $`w`. -/
@[simp]
theorem mem_zeroOneCovectors {D : V →L[ℝ] ℂ} :
    D ∈ zeroOneCovectors J ↔ ∀ w, D (J w) = -(I * D w) :=
  ⟨fun hD w ↦ hD.apply w, fun hD ↦ isComplexAntilinear_of_apply hD⟩

end ZeroOneCovectors

/-! ### The metric isomorphism -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : AlmostComplexStructure V}

variable (J) in
/-- *The $`(0,1)`-part of the metric dual*, doubled:
$`v^\flat(w) = \langle v, w\rangle - i \langle J(v), w\rangle`. For an orthogonal {lean}`J` on a
complete space it is a complex linear isomorphism from $`(V, J)` onto the $`(0,1)`-covectors
({forward}`TauCeti.AlmostComplexStructure.zeroOneFlatEquiv`). -/
def zeroOneFlat : V →ₗ[ℝ] V →L[ℝ] ℂ where
  toFun v := ofRealCLM.comp (innerSL ℝ v) - I • ofRealCLM.comp (innerSL ℝ (J v))
  map_add' v w := by
    ext u
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ofRealCLM_apply, map_add, smul_eq_mul]
    ring
  map_smul' r v := by
    ext u
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ofRealCLM_apply, map_smul,
      RingHom.id_apply, ofReal_mul, smul_eq_mul, real_smul]
    ring

@[simp]
theorem zeroOneFlat_apply_apply (v w : V) :
    zeroOneFlat J v w = (⟪v, w⟫ : ℂ) - ⟪J v, w⟫ * I := by
  simp [zeroOneFlat, mul_comm I]

theorem re_zeroOneFlat_apply_apply (v w : V) : (zeroOneFlat J v w).re = ⟪v, w⟫ := by
  simp

theorem im_zeroOneFlat_apply_apply (v w : V) : (zeroOneFlat J v w).im = -⟪J v, w⟫ := by
  simp

/-- *{lean}`J` becomes $`i`*: $`(J(v))^\flat = i v^\flat`. -/
theorem zeroOneFlat_apply_left (v : V) : zeroOneFlat J (J v) = I • zeroOneFlat J v := by
  ext w
  simp only [zeroOneFlat_apply_apply, apply_apply, inner_neg_left, ofReal_neg,
    smul_apply, smul_eq_mul]
  linear_combination (⟪J v, w⟫ : ℂ) * I_sq

/-- The metric dual of $`v` is the real part of $`v^\flat`, so $`v \mapsto v^\flat` is injective. -/
theorem zeroOneFlat_injective : Function.Injective (zeroOneFlat J) := by
  intro v w h
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [real_inner_comm v u, real_inner_comm w u, ← re_zeroOneFlat_apply_apply (J := J), h,
    re_zeroOneFlat_apply_apply]

/-- $`v^\flat(w)` is the conjugate of the Hermitian inner product
$`\langle v, w\rangle + i \langle J(v), w\rangle` of $`(V, J)`
({name}`TauCeti.AlmostComplexStructure.complexInnerProductSpace`). -/
theorem zeroOneFlat_apply_apply_eq_conj_inner (hJ : ∀ v, ‖J v‖ = ‖v‖) (v w : V) :
    letI := J.complexInnerProductSpace hJ
    zeroOneFlat J v w = conj (inner ℂ v w) := by
  let := J.complexInnerProductSpace hJ
  rw [complexInnerProductSpace_inner, zeroOneFlat_apply_apply]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

variable (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- *$`v^\flat` is a $`(0,1)`-covector* when {lean}`J` is orthogonal:
$`v^\flat(J(w)) = -i v^\flat(w)`. -/
theorem zeroOneFlat_mem_zeroOneCovectors (v : V) : zeroOneFlat J v ∈ zeroOneCovectors J := by
  refine mem_zeroOneCovectors.2 fun w ↦ ?_
  have h : ⟪v, J w⟫ = -⟪J v, w⟫ := by
    rw [real_inner_comm, inner_apply_left_eq_neg_swap hJ]
  simp only [zeroOneFlat_apply_apply, hJ, h, ofReal_neg]
  linear_combination -(⟪J v, w⟫ : ℂ) * I_sq

/-- *Every $`(0,1)`-covector is $`v^\flat`*, on a complete space, for the vector $`v` metrically
dual to its real part. -/
theorem exists_zeroOneFlat_eq [CompleteSpace V] {D : V →L[ℝ] ℂ} (hD : D ∈ zeroOneCovectors J) :
    ∃ v, zeroOneFlat J v = D := by
  refine ⟨D.reGradient, ?_⟩
  have hv := D.inner_reGradient
  ext w
  apply Complex.ext
  · rw [re_zeroOneFlat_apply_apply, hv]
  · -- The imaginary part of `D w` is the real part of `D (J w) = -i D w`.
    rw [im_zeroOneFlat_apply_apply, inner_apply_left_eq_neg_swap hJ, neg_neg, real_inner_comm,
      hv, mem_zeroOneCovectors.1 hD w]
    simp

/-- *$`(V, J)` is isomorphic to its $`(0,1)`-covectors* through the metric, for an orthogonal
{lean}`J` on a complete space:
$`v \mapsto v^\flat = \langle v, \cdot\rangle - i \langle J(v), \cdot\rangle` is complex linear for
the complex structure {lean}`J` of {lean}`V`, and bijective. -/
def zeroOneFlatEquiv [CompleteSpace V] :
    letI := J.complexModule
    V ≃ₗ[ℂ] zeroOneCovectors J :=
  letI := J.complexModule
  LinearEquiv.ofBijective
    { toFun v := ⟨zeroOneFlat J v, zeroOneFlat_mem_zeroOneCovectors hJ v⟩
      map_add' v w := Subtype.ext (map_add _ v w)
      map_smul' z v := Subtype.ext <| by
        simp only [Submodule.coe_smul]
        ext w
        rw [complexModule_smul_def, map_add, map_smul, map_smul, zeroOneFlat_apply_left]
        simp only [add_apply, smul_apply, real_smul, smul_eq_mul]
        linear_combination (zeroOneFlat J v w) * re_add_im z }
    ⟨fun v w h ↦ zeroOneFlat_injective (congrArg Subtype.val h), fun D ↦
      (exists_zeroOneFlat_eq hJ D.property).imp fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem coe_zeroOneFlatEquiv_apply [CompleteSpace V] (v : V) :
    (zeroOneFlatEquiv hJ v : V →L[ℝ] ℂ) = zeroOneFlat J v :=
  (rfl)

/-- The inverse of $`v \mapsto v^\flat` sends a $`(0,1)`-covector {lean}`D` to the vector $`v` with
$`v^\flat = D`. -/
@[simp]
theorem zeroOneFlat_zeroOneFlatEquiv_symm_apply [CompleteSpace V] (D : zeroOneCovectors J) :
    zeroOneFlat J ((zeroOneFlatEquiv hJ).symm D) = D := by
  rw [← coe_zeroOneFlatEquiv_apply hJ, LinearEquiv.apply_symm_apply]

/-! ### $`\partial\operatorname{bar}` in the metric -/

/-- *$`2 \partial\operatorname{bar}(L) = (g_1 + J p)^\flat`.* If {lean}`g₁` and {lean}`p` represent
the real and imaginary parts of $`L : V \to \mathbb{C}`, then
$`(g_1 + J p)^\flat(w) = L(w) + i L(J(w))` for every {lean}`w`. -/
theorem zeroOneFlat_add_apply_apply {L : V → ℂ} {g₁ p : V} (h₁ : ∀ v, ⟪g₁, v⟫ = (L v).re)
    (h₂ : ∀ v, ⟪p, v⟫ = (L v).im) (w : V) :
    zeroOneFlat J (g₁ + J p) w = L w + I * L (J w) := by
  apply Complex.ext
  · rw [re_zeroOneFlat_apply_apply, inner_add_left, h₁, inner_apply_left_eq_neg_swap hJ,
      real_inner_comm, h₂]
    simp
  · rw [im_zeroOneFlat_apply_apply, map_add, apply_apply, inner_add_left, inner_neg_left,
      inner_apply_left_eq_neg_swap hJ, real_inner_comm g₁ (J w), h₁, h₂]
    simp

/-- *$`2 \partial\operatorname{bar}(L) = (g_1 + J p)^\flat`* for the complex-antilinear part of a
real-linear {lean}`L`, for {lean}`J` on {lean}`V` and multiplication by $`i` on $`\mathbb{C}`. -/
theorem zeroOneFlat_add_eq_two_smul_complexAntilinearPart {L : V →L[ℝ] ℂ} {g₁ p : V}
    (h₁ : ∀ v, ⟪g₁, v⟫ = (L v).re) (h₂ : ∀ v, ⟪p, v⟫ = (L v).im) :
    (zeroOneFlat J (g₁ + J p) : V →ₗ[ℝ] ℂ) =
      (2 : ℝ) • complexAntilinearPart J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ I)
        (L : V →ₗ[ℝ] ℂ) := by
  ext w
  rw [ContinuousLinearMap.coe_coe, zeroOneFlat_add_apply_apply hJ h₁ h₂, LinearMap.smul_apply,
    complexAntilinearPart_apply]
  simp only [ContinuousLinearMap.coe_coe, DistribSMul.toLinearMap_apply, smul_eq_mul,
    smul_add, real_smul, ofReal_inv, ofReal_ofNat]
  ring

/-! ### The Hermitian metric -/

/-- *The Hilbert–Schmidt pairing of $`(0,1)`-covectors is twice the Hermitian form*: in every
orthonormal basis,
$`\sum_i \overline{v^\flat(b_i)} w^\flat(b_i) = 2 (\langle v, w\rangle - i \langle v, J(w)\rangle)`.
-/
theorem sum_conj_zeroOneFlat_mul_zeroOneFlat {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (v w : V) :
    ∑ i, conj (zeroOneFlat J v (b i)) * zeroOneFlat J w (b i) =
      2 * ((⟪v, w⟫ : ℂ) - ⟪v, J w⟫ * I) := by
  have hsum (x y : V) : ∑ i, ⟪x, b i⟫ * ⟪y, b i⟫ = ⟪x, y⟫ := by
    simpa only [real_inner_comm (b _) y] using b.sum_inner_mul_inner x y
  have h : ⟪v, J w⟫ = -⟪J v, w⟫ := by
    rw [real_inner_comm, inner_apply_left_eq_neg_swap hJ]
  -- Both parts reduce to sums of products of real inner products with the basis.
  apply Complex.ext
  · simp [mul_re, Finset.sum_add_distrib, hsum, hJ]
    ring
  · simp [mul_im, Finset.sum_add_distrib, hsum, h]
    ring

/-- *The Hilbert–Schmidt norm of $`v^\flat`* is $`\sqrt{2} \|v\|`: in every orthonormal basis,
$`\sum_i |v^\flat(b_i)|^2 = 2 \|v\|^2`. -/
theorem sum_norm_sq_zeroOneFlat {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (v : V) :
    ∑ i, ‖zeroOneFlat J v (b i)‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  -- The real part of the Hilbert–Schmidt pairing of `v♭` with itself.
  have h := congrArg re (sum_conj_zeroOneFlat_mul_zeroOneFlat hJ b v v)
  simp only [re_sum, conj_mul', ← ofReal_pow, ofReal_re] at h
  rw [h, inner_self_apply hJ, real_inner_self_eq_norm_sq]
  simp [-ofReal_pow]

/-! ### Expansion in an orthonormal basis -/

/-- For a map {lean}`T` complex linear for {lean}`J`, the sum $`\sum_i L(b_i) T(b_i)` is $`T(v)`
whenever {lean}`v` is dual to the real part of $`2 \partial\operatorname{bar}(L)`. In particular
this applies if $`v^\flat = 2 \partial\operatorname{bar}(L)`. -/
theorem sum_smul_apply_eq_apply_of_inner_eq_re {M : Type*} [AddCommGroup M]
    [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (T : V →ₗ[ℝ] M) (hT : ∀ v, T (J v) = I • T v) (L : V →L[ℝ] ℂ)
    {v : V} (hv : ∀ w, ⟪v, w⟫ = (L w + I * L (J w)).re) :
    ∑ i, L (b i) • T (b i) = T v := by
  -- `v` is `g₁ + J p` for the vectors `g₁` and `p` dual to the real and imaginary parts of `L`.
  obtain ⟨g₁, p, h₁, h₂⟩ := b.exists_inner_eq_re_and_inner_eq_im L
  have hv' : v = g₁ + J p := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [hv, ← re_zeroOneFlat_apply_apply (J := J), zeroOneFlat_add_apply_apply hJ h₁ h₂]
  rw [hv', map_add, hT, b.sum_smul_apply_eq_add T h₁ h₂]

/-- *The $`(0,1)`-duals of an orthonormal basis expand $`2 \partial\operatorname{bar}(L)`*: for a
real-linear $`L : V \to \mathbb{C}`, in every orthonormal basis
$`\sum_i L(b_i) b_i^\flat = 2 \partial\operatorname{bar}(L)`, that is
$`\left(\sum_i L(b_i) b_i^\flat\right)(w) = L(w) + i L(J(w))`. -/
theorem sum_smul_zeroOneFlat_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (L : V →L[ℝ] ℂ) (w : V) :
    (∑ i, L (b i) • zeroOneFlat J (b i)) w = L w + I * L (J w) := by
  obtain ⟨g₁, p, h₁, h₂⟩ := b.exists_inner_eq_re_and_inner_eq_im L
  rw [b.sum_smul_apply_eq_add (zeroOneFlat J) h₁ h₂, ← zeroOneFlat_apply_left, ← map_add,
    zeroOneFlat_add_apply_apply hJ h₁ h₂]

end TauCeti.AlmostComplexStructure
