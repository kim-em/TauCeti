/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.Fourier
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.QuadraticForm.Continuity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weil index as the scalar in the Fourier transform of $`\psi \circ Q`

Let $`K` be a nonarchimedean local field, $`\psi` a nontrivial continuous additive character of
$`K`, $`Q` a quadratic form on $`K^{\iota}` with nondegenerate polar form $`B_Q` of Gram matrix
$`A`, and $`dx` the product of the self-dual measures of $`\psi`. The function $`\psi \circ Q` is
not integrable, but it defines a distribution on the Schwartz–Bruhat space of locally constant
compactly supported functions, and its Fourier transform for the positive kernel $`\psi (x \cdot y)`
is

$`\gamma_{\psi}(Q) |\det A|^{-1/2} \psi (-Q (A^{-1} y))`,

that is, for every Schwartz–Bruhat function $`f` with transform
$`\hat{f}(x) = \int \psi(x \cdot y) f(y) \, dy`,

$`\int \psi(Q(x)) \hat{f}(x) \, dx = \gamma_{\psi}(Q) |\det A|^{-1/2} \int \psi(-Q(A^{-1} y)) f(y) \, dy`

({forward}`AddChar.integral_mul_fourierIntegral_eq_weilIndex_mul`). Here $`\hat{f}` is Mathlib's
{name}`VectorFourier.fourierIntegral` for the character $`\psi^{-1}` and the dot product, whose
kernel $`\psi^{-1} (-(y \cdot x))` is $`\psi (x \cdot y)`
({name}`VectorFourier.fourierIntegral_inv_dotProductBilin` in
{module}`TauCeti.Analysis.Fourier.CharacterAnnihilator`).

The proof completes the square. The transform $`\hat{f}` has compact support
({name}`VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant`), so the left side is
an integral over a large box $`L = (P^m)^{\iota}`, and Mathlib's swap of a Fourier transform across
a product integral ({name}`VectorFourier.integral_fourierIntegral_smul_eq_flip`) moves the $`y`
integral outside. For $`z = A^{-1} y` the dot product $`x \cdot y` is $`B_Q (x, z)`
({name}`LinearMap.BilinForm.apply_inv_toMatrix'_mulVec`), so $`Q x + x \cdot y = Q (x + z) - Q z`
({name}`QuadraticMap.map_add_inv_toMatrix'_mulVec`), and when $`z \in L` translation invariance
gives $`\int_L \psi(Q(x) + x \cdot y) \, dx = \psi(-Q(z)) \int_L \psi(Q(x)) \, dx`. Taking $`L`
large enough to contain $`A^{-1}` of the support of $`f` and for $`\int_L \psi \circ Q` to be the
stable Gauss integral $`\gamma_{\psi}(Q) |\det A|^{-1/2}`
({name}`AddChar.exists_quadraticGaussIntegral_eq_weilIndex_mul`) gives the formula.

## Main results

* {forward}`AddChar.integral_mul_fourierIntegral_eq_weilIndex_mul`: the Fourier transform of the
  distribution $`\psi \circ Q` is $`\gamma_{\psi}(Q) |\det A|^{-1/2} \psi (-Q (A^{-1} y))`.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Measure Topology ValuativeRel TauCeti Set Function Matrix
open scoped ENNReal

namespace AddChar

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : AddChar K Circle}
  {Q : QuadraticForm K (ι → K)}

/-- Completing the square: for $`z = A^{-1} y`, with $`A` the Gram matrix of the nondegenerate polar
form of {lean}`Q`, $`\psi(Q(x)) \psi(x \cdot y) = \psi(Q(x + z)) \psi(-Q(z))`. -/
private theorem char_mul_char_dotProduct_eq (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (x y : ι → K) :
    (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y) =
      ψ (Q (x + (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) *
        ψ (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) := by
  have hA := isUnit_iff_ne_zero.mpr
    (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  rw [QuadraticMap.map_add_inv_toMatrix'_mulVec hA, ← Circle.coe_mul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  abel

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K]
  [BorelSpace K]

/-- Completing the square on a compact open subgroup: if {lean}`L` contains $`A^{-1} y`, translating
{lean}`L` by $`A^{-1} y` gives
$`\int_L \psi(Q(x)) \psi(x \cdot y) \, dx = \psi(-Q(A^{-1} y)) \int_L \psi(Q(x)) \, dx`. -/
private theorem setIntegral_char_mul_char_dotProduct
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (L : AddSubgroup (ι → K)) {y : ι → K}
    (hy : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y ∈ L) :
    ∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y)
        ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      ψ (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) *
        ∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ) ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) := by
  simp_rw [char_mul_char_dotProduct_eq hQ]
  rw [integral_mul_const, mul_comm]
  congr 1
  simp_rw [add_comm _ (_ *ᵥ y)]
  exact setIntegral_add_left_eq_self_of_mem (fun x ↦ (ψ (Q x) : ℂ)) hy

omit [DecidableEq ι] in
/-- Fubini on a compact set {lean}`L` containing the support of $`\hat{f}`: by Mathlib's swap of a
Fourier transform across a product integral,
$`\int \psi(Q(x)) \hat{f}(x) \, dx = \int f(y) \int_L \psi(Q(x)) \psi(x \cdot y) \, dx \, dy`. -/
private theorem integral_mul_fourierIntegral_eq_integral_mul_setIntegral (hψ : Continuous ψ)
    {f : (ι → K) → ℂ} (hf : Integrable f (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure))
    {L : Set (ι → K)} (hL : IsCompact L)
    (hFL : tsupport (VectorFourier.fourierIntegral ψ⁻¹ (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure)
      (dotProductBilin K K) f) ⊆ L) :
    ∫ x, (ψ (Q x) : ℂ) * VectorFourier.fourierIntegral ψ⁻¹
        (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) (dotProductBilin K K) f x
        ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      ∫ y, f y * ∫ x in L, (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y) ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure)
        ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) := by
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set F := VectorFourier.fourierIntegral ψ⁻¹ μ (dotProductBilin K K) f
  have hLm : MeasurableSet L := hL.isClosed.measurableSet
  have hg : Integrable (L.indicator fun x ↦ (ψ (Q x) : ℂ)) μ :=
    ((continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous Q))).continuousOn
      |>.integrableOn_compact hL).integrable_indicator hLm
  have hflip : (dotProductBilin K K : LinearMap.BilinForm K (ι → K)).flip = dotProductBilin K K :=
    LinearMap.BilinForm.isSymm_iff_flip.mp isSymm_dotProductBilin
  calc ∫ x, (ψ (Q x) : ℂ) * F x ∂μ
      = ∫ x, F x • L.indicator (fun x ↦ (ψ (Q x) : ℂ)) x ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ L
        · simp [indicator_of_mem hx, mul_comm]
        · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hFL h)]
    _ = _ := by
        rw [VectorFourier.integral_fourierIntegral_smul_eq_flip (AddChar.continuous_inv hψ)
          (continuous_fst.dotProduct continuous_snd) hf hg, hflip]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [VectorFourier.fourierIntegral_inv_dotProductBilin, ← integral_indicator hLm,
          smul_eq_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ L
        · simp [indicator_of_mem hx, Circle.smul_def, dotProduct_comm y, mul_comm]
        · simp [indicator_of_notMem hx]

/-- *The Fourier transform of the distribution $`\psi \circ Q`.* For a continuous nontrivial
{lean}`ψ`, a quadratic form {lean}`Q` on $`K^{\iota}` whose polar form has nondegenerate Gram matrix
$`A`, the product $`dx` of the self-dual measures of {lean}`ψ`, and a locally constant compactly
supported {lean}`f`, whose transform for the positive kernel is
$`\hat{f}(x) = \int \psi(x \cdot y) f(y) \, dy`,
$`\int \psi(Q(x)) \hat{f}(x) \, dx = \gamma_{\psi}(Q) |\det A|^{-1/2} \int \psi(-Q(A^{-1} y)) f(y) \, dy`.
-/
theorem integral_mul_fourierIntegral_eq_weilIndex_mul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {f : (ι → K) → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∫ x, (ψ (Q x) : ℂ) * VectorFourier.fourierIntegral ψ⁻¹
        (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) (dotProductBilin K K) f x
        ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) =
      ψ.weilIndex Q *
        ((√(normalizedAbsoluteValue K
          (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ))⁻¹ *
        ∫ y, (ψ (-Q ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y)) : ℂ) *
          f y ∂(Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) := by
  set μ := Measure.pi fun _ : ι ↦ ψ.selfDualMeasure
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  set F := VectorFourier.fourierIntegral ψ⁻¹ μ (dotProductBilin K K) f
  have hψ' : Continuous (ψ⁻¹ : AddChar K Circle) := AddChar.continuous_inv hψ
  have hdot : (dotProductBilin K K : LinearMap.BilinForm K (ι → K)).Nondegenerate :=
    (TauCeti.dotProductBilin_isPerfPair K ι).nondegenerate
  have hF : HasCompactSupport F :=
    VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant hψ' (inv_ne_one.mpr h1)
      hdot μ hf hfc
  -- A box `L = (P ^ m)^ι` containing the support of `F` and `A⁻¹` of the support of `f`, on which
  -- the integral of `ψ ∘ Q` is the stable Gauss integral.
  obtain ⟨m₀, hm₀⟩ := exists_quadraticGaussIntegral_eq_weilIndex_mul hψ h1 hQ
  obtain ⟨n₁, hn₁⟩ := hF.isCompact.exists_subset_valuationBox
  obtain ⟨n₂, hn₂⟩ := (hfc.isCompact.image
    ((continuous_const (y := A⁻¹)).matrix_mulVec continuous_id)).exists_subset_valuationBox
  set m := min m₀ (min n₁ n₂)
  set L : Set (ι → K) := (valuationBox K ι m : Set (ι → K))
  have hFL : tsupport F ⊆ L := fun x hx ↦ valuationBox_anti (by omega) (hn₁ hx)
  have hfL : ∀ y, f y ≠ 0 → A⁻¹ *ᵥ y ∈ L := fun y hy ↦
    valuationBox_anti (by omega) (hn₂ ⟨y, subset_tsupport f hy, rfl⟩)
  rw [integral_mul_fourierIntegral_eq_integral_mul_setIntegral hψ
    (hf.continuous.integrable_of_hasCompactSupport hfc) (isCompact_valuationBox m) hFL]
  calc ∫ y, f y * ∫ x in L, (ψ (Q x) : ℂ) * ψ (x ⬝ᵥ y) ∂μ ∂μ
      = ∫ y, (ψ (-Q (A⁻¹ *ᵥ y)) : ℂ) * f y * ∫ x in L, (ψ (Q x) : ℂ) ∂μ ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hy : f y = 0
        · simp [hy]
        · rw [setIntegral_char_mul_char_dotProduct hQ (valuationBox K ι m) (hfL y hy)]
          ring
    _ = _ := by
        have hγ : ∫ x in L, (ψ (Q x) : ℂ) ∂μ = ψ.quadraticGaussIntegral Q m := by
          rw [quadraticGaussIntegral_def, ← coe_valuationBox]
        rw [integral_mul_const, hγ, hm₀ m (by omega), mul_comm]

end AddChar
