/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
public import TauCeti.Analysis.PDE.Incompressible.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.Postcomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray projection of complex $`L^2` fields

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure, and let
$`E_{\mathbb{C}} = \operatorname{WithLp}(2, \operatorname{Complexification}(E))` be the
Hilbert-space complexification of $`E`. On the Fourier side the Leray projection $`\mathbb{P}` acts
at each frequency $`\xi` as the orthogonal projection $`P(\xi) = 1 - \xi \otimes \xi / \|\xi\|^2` of
$`E_{\mathbb{C}}` onto the complement of $`\xi` ({name}`TauCeti.coeFn_fourier_lerayProjection`).
This file makes $`P(\xi)` a symbol and the Fourier multiplier with this symbol an operator on
complex fields.

{forward}`TauCeti.complexLerayProjection` applied to $`E` is the Fourier multiplier on
$`L^2(E; E_{\mathbb{C}})` with the matrix symbol $`P(\xi)`
({forward}`TauCeti.lerayProjectionSymbol`). It is an orthogonal projection, it fixes exactly the
fields with $`\langle \xi, \hat{u}(\xi) \rangle = 0` almost everywhere and annihilates exactly those
with $`\hat{u}(\xi) \in \mathbb{C} \xi`, and on the complexification of a real field it is the Leray
projection {name}`TauCeti.lerayProjection`
({forward}`TauCeti.complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ`).

## Main declarations

* {forward}`TauCeti.lerayProjectionSymbol`: the symbol $`P(\xi)`, with
  {forward}`TauCeti.lerayProjectionSymbol_apply` and
  {forward}`TauCeti.isStarProjection_lerayProjectionSymbol`. It is even
  ({forward}`TauCeti.lerayProjectionSymbol_neg`) and commutes with complex conjugation
  ({forward}`TauCeti.lerayProjectionSymbol_complexificationConj`).
* {forward}`TauCeti.complexLerayProjection`, characterized by
  {forward}`TauCeti.coeFn_fourier_complexLerayProjection` and
  {forward}`TauCeti.complexLerayProjection_eq_iff`;
  {forward}`TauCeti.isStarProjection_complexLerayProjection` and
  {forward}`TauCeti.norm_complexLerayProjection_le`.
* {forward}`TauCeti.complexLerayProjection_conj_compLp`: the complex Leray projection commutes with
  conjugation, so it maps real fields to real fields.

## References

* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, AMS, 2022, (1.42)–(1.43) (the symbol of $`\mathbb{P}`).
-/

public section

noncomputable section

open MeasureTheory WithLp
open FourierTransform
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### The symbol -/

variable (E) in
/-- The *symbol of the Leray projection* at the frequency {lean}`ξ`: the orthogonal projection of
the complexification $`E_{\mathbb{C}}` onto the orthogonal complement of {lean}`ξ`, which is
$`1 - \xi \otimes \xi / \|\xi\|^2` ({forward}`TauCeti.lerayProjectionSymbol_apply`). At $`\xi = 0`
it is the identity ({forward}`TauCeti.lerayProjectionSymbol_zero`). -/
def lerayProjectionSymbol (ξ : E) : E_ℂ →L[ℂ] E_ℂ :=
  (ℂ ∙ toLp 2 (Complexification.ofReal ξ))ᗮ.starProjection

/-- The symbol of the Leray projection is the orthogonal projection onto the complement of the
frequency. -/
theorem lerayProjectionSymbol_def (ξ : E) :
    lerayProjectionSymbol E ξ = (ℂ ∙ toLp 2 (Complexification.ofReal ξ))ᗮ.starProjection := by
  rw [lerayProjectionSymbol]

/-- The symbol of the Leray projection removes the component along the frequency:
$`P(\xi) v = v - (\langle \xi, v \rangle / \|\xi\|^2) \xi`. -/
theorem lerayProjectionSymbol_apply (ξ : E) (v : E_ℂ) :
    lerayProjectionSymbol E ξ v =
      v - (⟪toLp 2 (Complexification.ofReal ξ), v⟫_ℂ / (‖ξ‖ : ℂ) ^ 2) •
        toLp 2 (Complexification.ofReal ξ) := by
  rw [lerayProjectionSymbol_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, complexification_norm_toLp_ofReal]
  norm_cast

/-- The symbol of the Leray projection as an operator:
$`P(\xi) = 1 - \|\xi\|^{-2} \langle \xi, \cdot \rangle \xi`. -/
theorem lerayProjectionSymbol_eq_id_sub (ξ : E) :
    lerayProjectionSymbol E ξ = ContinuousLinearMap.id ℂ E_ℂ -
      ((‖ξ‖ : ℂ) ^ 2)⁻¹ • (innerSL ℂ (toLp 2 (Complexification.ofReal ξ))).smulRight
        (toLp 2 (Complexification.ofReal ξ)) := by
  ext v
  simp [lerayProjectionSymbol_apply, div_eq_inv_mul, mul_smul]

/-- At the zero frequency the symbol of the Leray projection is the identity. -/
@[simp]
theorem lerayProjectionSymbol_zero : lerayProjectionSymbol E 0 = ContinuousLinearMap.id ℂ E_ℂ := by
  ext v
  simp [lerayProjectionSymbol_apply]

/-- The symbol of the Leray projection fixes exactly the vectors orthogonal to the frequency. -/
theorem lerayProjectionSymbol_apply_eq_self_iff {ξ : E} {v : E_ℂ} :
    lerayProjectionSymbol E ξ v = v ↔ ⟪toLp 2 (Complexification.ofReal ξ), v⟫_ℂ = 0 := by
  rw [lerayProjectionSymbol_def, Submodule.starProjection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- The symbol of the Leray projection annihilates exactly the complex multiples of the
frequency. -/
theorem lerayProjectionSymbol_apply_eq_zero_iff {ξ : E} {v : E_ℂ} :
    lerayProjectionSymbol E ξ v = 0 ↔ v ∈ ℂ ∙ toLp 2 (Complexification.ofReal ξ) := by
  rw [lerayProjectionSymbol_def, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

/-- The symbol of the Leray projection is a contraction at every frequency. -/
theorem norm_lerayProjectionSymbol_le (ξ : E) : ‖lerayProjectionSymbol E ξ‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

/-- The symbol of the Leray projection is even. -/
@[simp]
theorem lerayProjectionSymbol_neg (ξ : E) :
    lerayProjectionSymbol E (-ξ) = lerayProjectionSymbol E ξ := by
  have h : (toLp 2 (Complexification.ofReal (-ξ)) : E_ℂ) = -toLp 2 (Complexification.ofReal ξ) := by
    rw [← toLp_neg]
    congr 1
    ext <;> simp
  ext v
  simp only [lerayProjectionSymbol_apply, norm_neg, sub_right_inj]
  rw [h, inner_neg_left, neg_div, neg_smul, smul_neg, neg_neg]

/-- The symbol of the Leray projection commutes with conjugation. -/
theorem lerayProjectionSymbol_complexificationConj (ξ : E) (v : E_ℂ) :
    lerayProjectionSymbol E ξ (complexificationConj E v) =
      complexificationConj E (lerayProjectionSymbol E ξ v) := by
  have h := inner_complexificationConj (toLp 2 (Complexification.ofReal ξ)) v
  rw [complexificationConj_toLp_ofReal] at h
  rw [lerayProjectionSymbol_apply, lerayProjectionSymbol_apply, map_sub, map_smulₛₗ,
    complexificationConj_toLp_ofReal, h, map_div₀, map_pow, Complex.conj_ofReal]

variable [FiniteDimensional ℝ E]

/-- The symbol of the Leray projection is an orthogonal projection at every frequency. -/
theorem isStarProjection_lerayProjectionSymbol (ξ : E) :
    IsStarProjection (lerayProjectionSymbol E ξ) := by
  rw [lerayProjectionSymbol_def]
  exact isStarProjection_starProjection

variable [MeasurableSpace E]

/-- The symbol of the Leray projection is almost everywhere strongly measurable for every
measure. It is continuous away from $`\xi = 0`. -/
theorem aestronglyMeasurable_lerayProjectionSymbol [OpensMeasurableSpace E] (μ : Measure E) :
    AEStronglyMeasurable (lerayProjectionSymbol E) μ := by
  have he : Continuous fun ξ : E ↦ toLp 2 (Complexification.ofReal ξ) :=
    (complexificationOfRealₗᵢ E).continuous.congr complexificationOfRealₗᵢ_apply
  have hc : Continuous fun ξ : E ↦ (innerSL ℂ (toLp 2 (Complexification.ofReal ξ))).smulRight
      (toLp 2 (Complexification.ofReal ξ)) := by fun_prop
  have hm : Measurable fun ξ : E ↦ ((‖ξ‖ : ℂ) ^ 2)⁻¹ := by fun_prop
  simp_rw [funext lerayProjectionSymbol_eq_id_sub]
  exact aestronglyMeasurable_const.sub (hm.aestronglyMeasurable.smul hc.aestronglyMeasurable)

/-! ### The Leray projection of complex $`L^2` fields -/

variable [BorelSpace E]

variable (E) in
/-- The symbol of the Leray projection as an element of $`L^{\infty}`. -/
def lerayProjectionSymbolLinfty : Lp (E_ℂ →L[ℂ] E_ℂ) ∞ (volume : Measure E) :=
  MemLp.toLp (lerayProjectionSymbol E) (memLp_top_of_bound (f := lerayProjectionSymbol E)
    (aestronglyMeasurable_lerayProjectionSymbol volume) 1
    (.of_forall norm_lerayProjectionSymbol_le))

/-- The $`L^{\infty}` symbol of the Leray projection is the symbol almost everywhere. -/
theorem coeFn_lerayProjectionSymbolLinfty :
    (lerayProjectionSymbolLinfty E : E → E_ℂ →L[ℂ] E_ℂ) =ᵐ[volume] lerayProjectionSymbol E := by
  rw [lerayProjectionSymbolLinfty]
  exact MemLp.coeFn_toLp _

variable (E) in
/-- The *Leray projection of complex fields*
$`\mathbb{P} : L^2(E; E_{\mathbb{C}}) \to L^2(E; E_{\mathbb{C}})`: the Fourier multiplier with the
symbol $`P(\xi) = 1 - \xi \otimes \xi / \|\xi\|^2` ({name}`TauCeti.lerayProjectionSymbol`), so that
$`\widehat{\mathbb{P} f}(\xi) = P(\xi) \hat{f}(\xi)`
({forward}`TauCeti.coeFn_fourier_complexLerayProjection`). On the complexification of a real field
it is the Leray projection {name}`TauCeti.lerayProjection`
({forward}`TauCeti.complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ`). -/
def complexLerayProjection : Lp E_ℂ 2 (volume : Measure E) →L[ℂ] Lp E_ℂ 2 (volume : Measure E) :=
  Lp.fourierOperatorMultiplierCLM (lerayProjectionSymbolLinfty E)

/-- The complex Leray projection is the operator-valued Fourier multiplier with symbol
{name}`TauCeti.lerayProjectionSymbol`. -/
theorem complexLerayProjection_eq_fourierOperatorMultiplierCLM :
    complexLerayProjection E = Lp.fourierOperatorMultiplierCLM (lerayProjectionSymbolLinfty E) := by
  rw [complexLerayProjection]

/-- *The symbol of the complex Leray projection*:
$`\widehat{\mathbb{P} f}(\xi) = P(\xi) \hat{f}(\xi)` for almost every $`\xi`. -/
theorem coeFn_fourier_complexLerayProjection (f : Lp E_ℂ 2 (volume : Measure E)) :
    𝓕 (complexLerayProjection E f) =ᵐ[volume] fun ξ ↦ lerayProjectionSymbol E ξ (𝓕 f ξ) := by
  rw [complexLerayProjection_eq_fourierOperatorMultiplierCLM, lerayProjectionSymbolLinfty]
  exact Lp.coeFn_fourier_fourierOperatorMultiplierCLM_toLp f _

/-- The complex Leray projection is characterized by its symbol: $`\mathbb{P} f = g` exactly when
$`P(\xi) \hat{f}(\xi) = \hat{g}(\xi)` for almost every $`\xi`. -/
theorem complexLerayProjection_eq_iff {f g : Lp E_ℂ 2 (volume : Measure E)} :
    complexLerayProjection E f = g ↔
      ∀ᵐ ξ, lerayProjectionSymbol E ξ (𝓕 f ξ) = 𝓕 g ξ := by
  rw [complexLerayProjection_eq_fourierOperatorMultiplierCLM,
    Lp.fourierOperatorMultiplierCLM_eq_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [coeFn_lerayProjectionSymbolLinfty] with ξ h
  rw [h]

/-- *The complex Leray projection extends the real one*: on the complexification of a real field
$`u \in L^2(E; E)` it is the complexification of the Leray projection $`\mathbb{P} u`. In particular
it maps real fields to real fields. -/
theorem complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ
    (u : Lp E 2 (volume : Measure E)) :
    complexLerayProjection E ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) =
      (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u) := by
  rw [complexLerayProjection_eq_iff]
  filter_upwards [coeFn_fourier_lerayProjection u] with ξ h
  rw [h, lerayProjectionSymbol_apply]

/-- The complex Leray projection is an orthogonal projection: idempotent and self-adjoint. -/
theorem isStarProjection_complexLerayProjection : IsStarProjection (complexLerayProjection E) := by
  rw [complexLerayProjection_eq_fourierOperatorMultiplierCLM]
  refine Lp.isStarProjection_fourierOperatorMultiplierCLM ?_
  filter_upwards [coeFn_lerayProjectionSymbolLinfty] with ξ h
  rw [h]
  exact isStarProjection_lerayProjectionSymbol ξ

/-- The complex Leray projection is idempotent. -/
@[simp]
theorem complexLerayProjection_complexLerayProjection (f : Lp E_ℂ 2 (volume : Measure E)) :
    complexLerayProjection E (complexLerayProjection E f) = complexLerayProjection E f :=
  DFunLike.congr_fun (isStarProjection_complexLerayProjection (E := E)).isIdempotentElem.eq f

/-- The complex Leray projection has operator norm at most $`1`. -/
theorem norm_complexLerayProjection_le : ‖complexLerayProjection E‖ ≤ 1 :=
  IsStarProjection.norm_le (E := Lp E_ℂ 2 (volume : Measure E) →L[ℂ] Lp E_ℂ 2 (volume : Measure E))
    isStarProjection_complexLerayProjection

/-- The complex Leray projection does not increase $`L^2` norms. -/
theorem norm_complexLerayProjection_apply_le (f : Lp E_ℂ 2 (volume : Measure E)) :
    ‖complexLerayProjection E f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using (complexLerayProjection E).le_of_opNorm_le
    norm_complexLerayProjection_le f

/-- *Solenoidal fields on the Fourier side.* The complex Leray projection fixes exactly the
fields whose Fourier transform is orthogonal to the frequency almost everywhere. -/
theorem complexLerayProjection_eq_self_iff {f : Lp E_ℂ 2 (volume : Measure E)} :
    complexLerayProjection E f = f ↔
      ∀ᵐ ξ, ⟪toLp 2 (Complexification.ofReal ξ), 𝓕 f ξ⟫_ℂ = 0 := by
  rw [complexLerayProjection_eq_iff]
  exact Filter.eventually_congr (.of_forall fun ξ ↦ lerayProjectionSymbol_apply_eq_self_iff)

/-- *Gradients on the Fourier side.* The complex Leray projection annihilates exactly the fields
whose Fourier transform is a complex multiple of the frequency almost everywhere. -/
theorem complexLerayProjection_eq_zero_iff {f : Lp E_ℂ 2 (volume : Measure E)} :
    complexLerayProjection E f = 0 ↔ ∀ᵐ ξ, 𝓕 f ξ ∈ ℂ ∙ toLp 2 (Complexification.ofReal ξ) := by
  rw [complexLerayProjection_eq_iff, FourierTransform.fourier_zero]
  refine Filter.eventually_congr ?_
  filter_upwards [Lp.coeFn_zero E_ℂ 2 (volume : Measure E)] with ξ h
  rw [h, Pi.zero_apply, lerayProjectionSymbol_apply_eq_zero_iff]

/-- *The complex Leray projection commutes with conjugation*, so it maps real fields to real
fields. -/
theorem complexLerayProjection_conj_compLp (f : Lp E_ℂ 2 (volume : Measure E)) :
    complexLerayProjection E ((complexificationConj E).compLp f) =
      (complexificationConj E).compLp (complexLerayProjection E f) := by
  set L := complexificationConj E
  have hneg {P : E → Prop} (h : ∀ᵐ ξ, P ξ) : ∀ᵐ ξ : E, P (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae h
  rw [complexLerayProjection_eq_iff, Lp.fourier_conj_compLp, Lp.fourier_conj_compLp]
  filter_upwards [L.coeFn_compLp (𝓕⁻ f : Lp E_ℂ 2 (volume : Measure E)),
    L.coeFn_compLp (𝓕⁻ (complexLerayProjection E f) : Lp E_ℂ 2 (volume : Measure E)),
    Lp.coeFn_fourierInv f, Lp.coeFn_fourierInv (complexLerayProjection E f),
    hneg (coeFn_fourier_complexLerayProjection f)] with ξ h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅, lerayProjectionSymbol_neg, lerayProjectionSymbol_complexificationConj]

end TauCeti
