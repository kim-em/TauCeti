/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.SkewAdjoint
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousCoordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The free entries of the group $`U^0` of the split form and its Lebesgue measure

Let $`U^0` = {forward_lean (ns := TauCeti)}`TauCeti.besselU0 ϱ (middleGram N)` be the group of
complex isometries of the split form of $`\operatorname{diag}(1_{\kappa}, -N)` (basis $`e_a`,
$`x_i`, $`z`, $`e^*_a`) that are block unitriangular for the levels and fix the frame
$`(e_0, \ldots, e_{\varrho-1}, z)`, for $`N \ne 0`. The *free entries* of a matrix $`u`
({forward}`Matrix.besselFreeEntries`) are

* the complex entries $`u (e_a, x_i)`, for $`a < \varrho` and $`i \in \kappa`;
* the complex entries $`u(e_a, e^*_b)`, for $`a < b < \varrho`;
* the real numbers $`\operatorname{Im} u(e_a, e^*_a)`, for $`a < \varrho`.

They take values in {forward_lean}`TauCeti.BesselFreeCoords ϱ κ`, a product of copies of
$`\mathbb{C}` and $`\mathbb{R}` with its Lebesgue measure. The other entries of an element of $`U^0`
are forced by the form: by {name}`TauCeti.besselU0EquivEichlerParams`, $`u` is the Eichler matrix of
its coordinates $`(\omega, \mu)`, with $`u(e_a, x_i) = \operatorname{star}(\omega_{ia})` and
$`u(e_a, e^*_b) = -\mu_{ab}`, and $`\mu + \mu^H = \omega^H \omega` determines the entries of $`\mu`
below the diagonal and the real parts of its diagonal entries from the free ones
({forward}`TauCeti.besselOmegaOfFreeCoords`, {forward}`TauCeti.besselMuOfFreeCoords`). So the free
entries are a homeomorphism from $`U^0` onto {forward_lean}`TauCeti.BesselFreeCoords ϱ κ`
({forward}`TauCeti.besselU0FreeEntriesHomeomorph`), and the measure $`\mu^0` =
{forward_lean (ns := TauCeti)}`TauCeti.besselU0Volume N`, the pull-back of Lebesgue measure along
them, is carried back to Lebesgue measure by the free entries
({forward}`TauCeti.measurePreserving_besselU0FreeEntriesHomeomorph`). For $`N = 1`, $`U^0` is the
unipotent group fixing the frame in the real group $`G_1`, and $`\mu^0` is the measure on it in
which integrals over the Bessel subgroup of $`G_1` are written in coordinates.

## Main definitions

* {forward_lean}`TauCeti.BesselFreeCoords ϱ κ`: the space of free coordinates.
* {forward_lean}`Matrix.besselFreeEntries u`: the free entries of a matrix $`u`.
* {forward}`TauCeti.besselOmegaOfFreeCoords`, {forward}`TauCeti.besselMuOfFreeCoords`: the
  coordinates $`(\omega, \mu)` of the element of $`U^0` with given free entries.
* {forward}`TauCeti.besselU0FreeEntriesHomeomorph`: the free entries as a homeomorphism from $`U^0`
  onto {forward_lean}`TauCeti.BesselFreeCoords ϱ κ`.
* {forward_lean}`TauCeti.besselU0Volume N`: the measure $`\mu^0` on $`U^0`.
* {forward}`TauCeti.besselFreeCoordsMulCorrection` of $`x` and $`y`: the correction term of the
  product law of $`U^0` in the free entries.

## Main results

* {forward}`TauCeti.besselOmegaOfFreeCoords_besselFreeEntries`,
  {forward}`TauCeti.besselMuOfFreeCoords_besselFreeEntries`: the coordinates $`(\omega, \mu)` of an
  element of $`U^0` are given by its free entries.
* {forward}`TauCeti.injective_besselFreeEntries`: the free entries are injective on $`U^0`.
* {forward}`TauCeti.besselFreeEntries_mul`: the product law of $`U^0` in the free entries, with the
  correction term {forward}`TauCeti.besselFreeCoordsMulCorrection`.
* {forward}`TauCeti.measurePreserving_besselU0FreeEntriesHomeomorph`,
  {forward}`TauCeti.besselU0Volume_eq_map`: the free entries carry $`\mu^0` to Lebesgue measure.
* {forward}`TauCeti.sigmaFinite_besselU0Volume`: $`\mu^0` is σ-finite.

## References

* The free entries and the measure follow the Lean project grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  [src/Lib/DiscreteSeries/Bessel/Basic.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/DiscreteSeries/Bessel/Basic.lean)
  and
  [src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean),
  declarations the source's free-entries map New.RealPlace.freeEntries, its free-entry predicate
  New.RealPlace.IsFreeEntry₀, its measure New.Shape.besselHaar₀, its lemma that the free entries are
  injective on besselU0 and its lemma that the free entries are measure-preserving for besselHaar₀.
  There $`\mu^0` is the image of Lebesgue measure under an explicit parametrisation of $`U^0` by a
  complex $`\varrho \times \kappa` matrix and a real $`\varrho \times \varrho` matrix; here it is
  the pull-back of Lebesgue measure along the free entries, which are shown to be a homeomorphism
  through the Eichler matrices.
* H. Xue, _Bessel models for real unitary groups: the tempered case_, Duke Math. J. 172 (2023).
-/

public section

open Matrix MeasureTheory

namespace TauCeti

/-- The space of the free coordinates of $`U^0`: a complex number for each $`(a, i)` with
$`a < \varrho` and $`i \in \kappa`, a complex number for each $`(a, b)` with $`a < b < \varrho`, and
a real number for each $`a < \varrho`. -/
abbrev BesselFreeCoords (ϱ : ℕ) (κ : Type*) : Type _ :=
  (Fin ϱ → κ → ℂ) × ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)

end TauCeti

namespace Matrix

open TauCeti

variable {ϱ : ℕ} {κ : Type*}

/-- The *free entries* of a matrix {lean}`u` on the basis of the split form: the entries
$`u (e_a, x_i)`, the entries $`u(e_a, e^*_b)` for $`a < b`, and the imaginary parts of the entries
$`u(e_a, e^*_a)`. -/
def besselFreeEntries (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) : BesselFreeCoords ϱ κ :=
  (fun a i ↦ u (.inl a) (.inr (.inl (.inl i))),
    fun p ↦ u (.inl p.val.1) (.inr (.inr p.val.2)), fun a ↦ (u (.inl a) (.inr (.inr a))).im)

theorem besselFreeEntries_def (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    besselFreeEntries u = (fun a i ↦ u (.inl a) (.inr (.inl (.inl i))),
      fun p ↦ u (.inl p.val.1) (.inr (.inr p.val.2)), fun a ↦ (u (.inl a) (.inr (.inr a))).im) :=
  (rfl)

/-- The free entries depend continuously on the matrix. -/
@[fun_prop]
theorem continuous_besselFreeEntries :
    Continuous (besselFreeEntries : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ → _) := by
  unfold besselFreeEntries
  fun_prop

/-- The Eichler matrix depends continuously on its coordinates. -/
@[fun_prop]
theorem _root_.Continuous.matrix_besselEichler {X R : Type*} [TopologicalSpace X] [Ring R]
    [StarAddMonoid R] [TopologicalSpace R] [ContinuousNeg R] [ContinuousStar R] [DecidableEq κ]
    {ω : X → Matrix κ (Fin ϱ) R} {μ : X → Matrix (Fin ϱ) (Fin ϱ) R} (hω : Continuous ω)
    (hμ : Continuous μ) : Continuous fun x ↦ besselEichler (ω x) (μ x) := by
  simp only [besselEichler_def]
  refine continuous_matrix ?_
  rintro (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr,
      conjTranspose_apply] <;> fun_prop

/-- The tuple $`e^* + e a + x c` depends continuously on $`(a, c)`. -/
@[fun_prop]
theorem _root_.Continuous.matrix_besselDualCols {X R : Type*} [TopologicalSpace X] [Zero R] [One R]
    [TopologicalSpace R] {a : X → Matrix (Fin ϱ) (Fin ϱ) R} {c : X → Matrix κ (Fin ϱ) R}
    (ha : Continuous a) (hc : Continuous c) : Continuous fun x ↦ besselDualCols (a x) (c x) := by
  refine continuous_matrix ?_
  rintro (i | (i | ⟨⟩) | i) b <;>
    simp only [besselDualCols_def, fromRows_apply_inl, fromRows_apply_inr] <;> fun_prop

end Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*}

/-- The $`x`-coordinates $`\omega` of the element of $`U^0` with free coordinates {lean}`c`:
$`\omega_{ia} = \operatorname{star}(c(a, i))`. -/
def besselOmegaOfFreeCoords (c : BesselFreeCoords ϱ κ) : Matrix κ (Fin ϱ) ℂ :=
  of fun i a ↦ star (c.1 a i)

/-- The entries of {lean}`TauCeti.besselOmegaOfFreeCoords c`. -/
@[simp] theorem besselOmegaOfFreeCoords_apply (c : BesselFreeCoords ϱ κ) (i : κ) (a : Fin ϱ) :
    besselOmegaOfFreeCoords c i a = star (c.1 a i) :=
  (rfl)

/-- The coordinates $`\omega` depend continuously on the free coordinates. -/
@[fun_prop]
theorem continuous_besselOmegaOfFreeCoords :
    Continuous (besselOmegaOfFreeCoords : BesselFreeCoords ϱ κ → _) := by
  refine continuous_matrix fun i a ↦ ?_
  simp only [besselOmegaOfFreeCoords, of_apply]
  fun_prop

/-- The free entries of the Eichler matrix of $`(\omega, \mu)` give back {lean}`ω`. -/
@[simp] theorem besselOmegaOfFreeCoords_besselFreeEntries_besselEichler [DecidableEq κ]
    (ω : Matrix κ (Fin ϱ) ℂ) (μ : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    besselOmegaOfFreeCoords (besselFreeEntries (besselEichler ω μ)) = ω := by
  ext i a
  simp [besselOmegaOfFreeCoords, besselFreeEntries_def, besselEichler_def]

/-- The point of free coordinates $`0` has $`\omega = 0`. -/
@[simp] theorem besselOmegaOfFreeCoords_zero :
    besselOmegaOfFreeCoords (0 : BesselFreeCoords ϱ κ) = 0 := by
  ext i a
  simp

/-- Multiplying the free coordinates $`u (e_a, x_i)` by {lean}`ρ` multiplies $`\omega` by {lean}`ρ`.
-/
theorem besselOmegaOfFreeCoords_dilate (ρ : ℝ) (c : BesselFreeCoords ϱ κ) :
    besselOmegaOfFreeCoords (ρ • c.1, ρ ^ 2 • c.2) = (ρ : ℂ) • besselOmegaOfFreeCoords c := by
  ext i a
  simp [Complex.real_smul]

variable [Fintype κ]

/-- Lebesgue measure on the free coordinates is an additive Haar measure. -/
instance : (volume : Measure (BesselFreeCoords ϱ κ)).IsAddHaarMeasure :=
  have : (volume : Measure (Fin ϱ → κ → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ))).IsAddHaarMeasure
    := Measure.prod.instIsAddHaarMeasure _ _
  Measure.prod.instIsAddHaarMeasure _ _

/-- The $`e`-coordinates $`\mu` of the element of $`U^0` with free coordinates {lean}`c`:
$`\mu_{ab} = -c (a, b)` above the diagonal, and below the diagonal and on its real part the values
forced by $`\mu + \mu^H = \omega^H \omega` for
{forward_lean}`ω = TauCeti.besselOmegaOfFreeCoords c`. -/
noncomputable def besselMuOfFreeCoords (c : BesselFreeCoords ϱ κ) : Matrix (Fin ϱ) (Fin ϱ) ℂ :=
  of fun a b ↦
    if h : a < b then -c.2.1 ⟨(a, b), h⟩
    else if h : b < a then
      ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a b + star (c.2.1 ⟨(b, a), h⟩)
    else ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a a / 2 - Complex.I * c.2.2 a

/-- The entries of {lean}`TauCeti.besselMuOfFreeCoords c`. -/
theorem besselMuOfFreeCoords_apply (c : BesselFreeCoords ϱ κ) (a b : Fin ϱ) :
    besselMuOfFreeCoords c a b =
      if h : a < b then -c.2.1 ⟨(a, b), h⟩
      else if h : b < a then
        ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a b + star (c.2.1 ⟨(b, a), h⟩)
      else
        ((besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c) a a / 2 - Complex.I * c.2.2 a :=
  (rfl)

/-- The coordinates $`\mu` depend continuously on the free coordinates. -/
@[fun_prop]
theorem continuous_besselMuOfFreeCoords :
    Continuous (besselMuOfFreeCoords : BesselFreeCoords ϱ κ → _) := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [besselMuOfFreeCoords, of_apply]
  split_ifs <;> fun_prop

/-- The point of free coordinates $`0` has $`\mu = 0`. -/
@[simp] theorem besselMuOfFreeCoords_zero :
    besselMuOfFreeCoords (0 : BesselFreeCoords ϱ κ) = 0 := by
  ext a b
  simp [besselMuOfFreeCoords_apply]

/-- Multiplying the free coordinates $`u (e_a, x_i)` by {lean}`ρ` and the others by $`\rho^2`
multiplies $`\mu` by $`\rho^2`. -/
theorem besselMuOfFreeCoords_dilate (ρ : ℝ) (c : BesselFreeCoords ϱ κ) :
    besselMuOfFreeCoords (ρ • c.1, ρ ^ 2 • c.2) = ((ρ : ℂ) ^ 2) • besselMuOfFreeCoords c := by
  ext a b
  rw [besselMuOfFreeCoords_apply, besselOmegaOfFreeCoords_dilate, Matrix.smul_apply,
    besselMuOfFreeCoords_apply]
  split_ifs
  · simp [Complex.real_smul]
  all_goals
    simp only [Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.ofReal_mul, Complex.real_smul,
      Complex.coe_smul, star_trivial, smul_eq_mul, Complex.ofReal_pow, star_mul', star_pow,
      RCLike.star_def, Complex.conj_ofReal]
    ring

/-- The coordinates $`(\omega, \mu)` attached to free coordinates satisfy
$`\mu + \mu^H = \omega^H \omega`. -/
theorem besselMuOfFreeCoords_add_conjTranspose (c : BesselFreeCoords ϱ κ) :
    besselMuOfFreeCoords c + (besselMuOfFreeCoords c)ᴴ =
      (besselOmegaOfFreeCoords c)ᴴ * besselOmegaOfFreeCoords c := by
  have hW := (isHermitian_conjTranspose_mul_self (besselOmegaOfFreeCoords c)).apply
  ext a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselMuOfFreeCoords, h, h.not_gt, hW]
  · simp [besselMuOfFreeCoords, Complex.ext_iff, Complex.conj_eq_iff_im.1 (hW a a)]
  · simp [besselMuOfFreeCoords, h, h.not_gt]

/-- The coordinates $`\mu` split as the sum of those of the free coordinates $`(0, q)`, which are
skew-Hermitian, and those of $`(x, 0)`, which depend only on $`\omega`. -/
theorem besselMuOfFreeCoords_mk_eq_add (x : Fin ϱ → κ → ℂ)
    (q : ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)) :
    besselMuOfFreeCoords (x, q) =
      besselMuOfFreeCoords ((0 : Fin ϱ → κ → ℂ), q) + besselMuOfFreeCoords (x, 0) := by
  ext a b
  simp only [besselMuOfFreeCoords_apply, Matrix.add_apply]
  split_ifs <;> simp [besselOmegaOfFreeCoords, Matrix.mul_apply] <;> ring

/-- The free coordinates $`(0, q)` have $`\mu = -S` for the skew-Hermitian matrix
$`S = \operatorname{skewAdjointOfStrictUpper}(q_1) + \operatorname{diag}(i(q_2))`, with entries
$`q_1(a, b)` above the diagonal and $`i q_2(a)` on it. -/
theorem neg_besselMuOfFreeCoords_zero_mk
    (q : ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ)) :
    -besselMuOfFreeCoords ((0 : Fin ϱ → κ → ℂ), q) =
      skewAdjointOfStrictUpper q.1 + Matrix.diagonal fun a ↦ Complex.I * q.2 a := by
  ext a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselMuOfFreeCoords_apply, h, h.ne]
  · simp [besselMuOfFreeCoords_apply, besselOmegaOfFreeCoords, Matrix.mul_apply]
  · simp [besselMuOfFreeCoords_apply, besselOmegaOfFreeCoords, Matrix.mul_apply, h, h.ne',
      h.not_gt]

/-- The free entries of the Eichler matrix attached to free coordinates {lean}`c` are {lean}`c`. -/
@[simp]
theorem besselFreeEntries_besselEichler_besselOmegaOfFreeCoords_besselMuOfFreeCoords [DecidableEq κ]
    (c : BesselFreeCoords ϱ κ) :
    besselFreeEntries (besselEichler (besselOmegaOfFreeCoords c) (besselMuOfFreeCoords c)) = c := by
  have hW := (isHermitian_conjTranspose_mul_self (besselOmegaOfFreeCoords c)).apply
  refine Prod.ext (funext₂ fun a i ↦ ?_) (Prod.ext (funext fun p ↦ ?_) (funext fun a ↦ ?_))
  · simp [besselFreeEntries_def, besselEichler_def, besselOmegaOfFreeCoords]
  · simp [besselFreeEntries_def, besselEichler_def, besselMuOfFreeCoords, p.property]
  · simp [besselFreeEntries_def, besselEichler_def, besselMuOfFreeCoords,
      Complex.conj_eq_iff_im.1 (hW a a)]

/-- For $`\mu + \mu^H = \omega^H \omega`, the free entries of the Eichler matrix of $`(\omega, \mu)`
give back {lean}`μ`. -/
@[simp] theorem besselMuOfFreeCoords_besselFreeEntries_besselEichler [DecidableEq κ]
    {ω : Matrix κ (Fin ϱ) ℂ} {μ : Matrix (Fin ϱ) (Fin ϱ) ℂ} (h : μ + μᴴ = ωᴴ * ω) :
    besselMuOfFreeCoords (besselFreeEntries (besselEichler ω μ)) = μ := by
  ext a b
  have hab := congrFun₂ h a b
  simp only [Matrix.add_apply, conjTranspose_apply, Complex.star_def] at hab
  rw [besselMuOfFreeCoords, of_apply, besselOmegaOfFreeCoords_besselFreeEntries_besselEichler]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselFreeEntries_def, besselEichler_def, h]
  · -- the diagonal: `2 Re μ_aa = (ωᴴ ω)_aa`, a real number
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im] at hab
    simp [besselFreeEntries_def, besselEichler_def, Complex.ext_iff, ← hab.1, ← hab.2]
  · simp only [h.not_gt, ↓reduceDIte, h, besselEichler_def, besselFreeEntries_def,
      fromBlocks_apply₁₂, fromCols_apply_inl, conjTranspose_apply, RCLike.star_def,
      fromCols_apply_inr, Matrix.neg_apply, Complex.neg_im, star_neg]
    linear_combination -hab

/-- The *correction term of the product law of $`U^0` in the free entries*: for the free entries
$`x = c_1(u)` and $`y = c_1(v)` at the positions $`(e_a, x_i)` and the matrix $`P = x y^H`, with
entries $`P_{ab} = \sum_i x_{ai} \operatorname{conj}(y_{bi})`, the entries $`-P_{ab}` for $`a < b`
and the real numbers $`-\operatorname{Im} P_{aa}`. These are the free entries of
$`-\omega(u)^H \omega(v)`. -/
def besselFreeCoordsMulCorrection (x y : Fin ϱ → κ → ℂ) :
    ({p : Fin ϱ × Fin ϱ // p.1 < p.2} → ℂ) × (Fin ϱ → ℝ) :=
  (fun p ↦ -(Matrix.of x * (Matrix.of y)ᴴ) p.val.1 p.val.2,
    fun a ↦ -((Matrix.of x * (Matrix.of y)ᴴ) a a).im)

/-- The defining equation of {name}`TauCeti.besselFreeCoordsMulCorrection`. -/
theorem besselFreeCoordsMulCorrection_def (x y : Fin ϱ → κ → ℂ) :
    besselFreeCoordsMulCorrection x y =
      (fun p ↦ -(Matrix.of x * (Matrix.of y)ᴴ) p.val.1 p.val.2,
        fun a ↦ -((Matrix.of x * (Matrix.of y)ᴴ) a a).im) :=
  (rfl)

/-- The entry of the correction term at $`(a, b)` with $`a < b` is
$`-\sum_i x_{ai} \operatorname{conj}(y_{bi})`. -/
@[simp] theorem besselFreeCoordsMulCorrection_fst_apply (x y : Fin ϱ → κ → ℂ)
    (p : {p : Fin ϱ × Fin ϱ // p.1 < p.2}) :
    (besselFreeCoordsMulCorrection x y).1 p = -∑ i, x p.val.1 i * star (y p.val.2 i) := by
  simp [besselFreeCoordsMulCorrection_def, Matrix.mul_apply]

/-- The entry of the correction term at {lean}`a` is
$`-\operatorname{Im} \sum_i x_{ai} \operatorname{conj}(y_{ai})`. -/
@[simp] theorem besselFreeCoordsMulCorrection_snd_apply (x y : Fin ϱ → κ → ℂ) (a : Fin ϱ) :
    (besselFreeCoordsMulCorrection x y).2 a = -(∑ i, x a i * star (y a i)).im := by
  simp [besselFreeCoordsMulCorrection_def, Matrix.mul_apply]

/-- The correction term vanishes when its first argument does. -/
@[simp] theorem besselFreeCoordsMulCorrection_zero_left (y : Fin ϱ → κ → ℂ) :
    besselFreeCoordsMulCorrection 0 y = 0 := by
  ext <;> simp

/-- The correction term vanishes when its second argument does. -/
@[simp] theorem besselFreeCoordsMulCorrection_zero_right (x : Fin ϱ → κ → ℂ) :
    besselFreeCoordsMulCorrection x 0 = 0 := by
  ext <;> simp

/-- The correction term depends continuously on the free entries. -/
@[fun_prop]
theorem _root_.Continuous.besselFreeCoordsMulCorrection {X : Type*} [TopologicalSpace X]
    {x y : X → Fin ϱ → κ → ℂ} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t ↦ besselFreeCoordsMulCorrection (x t) (y t) := by
  simp only [besselFreeCoordsMulCorrection_def, Matrix.mul_apply, conjTranspose_apply, of_apply]
  fun_prop

variable [DecidableEq κ]

/-- *The free coordinates identify {lean}`TauCeti.BesselFreeCoords ϱ κ` with the coordinates
$`(\omega, \mu)` of $`U^0`*, the pairs with $`\mu + \mu^H = \omega^H \omega`. The inverse sends
$`(\omega, \mu)` to the free entries of its Eichler matrix. -/
noncomputable def besselFreeCoordsEquivEichlerParams :
    BesselFreeCoords ϱ κ ≃ besselEichlerParams ℂ ϱ κ where
  toFun c := ⟨(besselOmegaOfFreeCoords c, besselMuOfFreeCoords c),
    mem_besselEichlerParams.2 (besselMuOfFreeCoords_add_conjTranspose c)⟩
  invFun p := besselFreeEntries (besselEichler p.val.1 p.val.2)
  left_inv := besselFreeEntries_besselEichler_besselOmegaOfFreeCoords_besselMuOfFreeCoords
  right_inv p := Subtype.ext (Prod.ext (besselOmegaOfFreeCoords_besselFreeEntries_besselEichler _ _)
    (besselMuOfFreeCoords_besselFreeEntries_besselEichler (mem_besselEichlerParams.1 p.property)))

/-- The pair attached to free coordinates {lean}`c` is $`(\omega, \mu)` as given by
{name}`TauCeti.besselOmegaOfFreeCoords` and {name}`TauCeti.besselMuOfFreeCoords`. -/
@[simp] theorem coe_besselFreeCoordsEquivEichlerParams_apply (c : BesselFreeCoords ϱ κ) :
    (besselFreeCoordsEquivEichlerParams c : Matrix κ (Fin ϱ) ℂ × Matrix (Fin ϱ) (Fin ϱ) ℂ) =
      (besselOmegaOfFreeCoords c, besselMuOfFreeCoords c) :=
  (rfl)

/-- The free coordinates attached to a pair $`(\omega, \mu)` are the free entries of its Eichler
matrix. -/
@[simp] theorem besselFreeCoordsEquivEichlerParams_symm_apply (p : besselEichlerParams ℂ ϱ κ) :
    besselFreeCoordsEquivEichlerParams.symm p = besselFreeEntries (besselEichler p.val.1 p.val.2) :=
  (rfl)

/-- Reading the free entries off the coordinates $`(\omega, \mu)` of $`u \in U^0` gives the free
entries of {lean}`u`. -/
private theorem besselFreeEntries_eq_symm_besselU0Equiv {N : ℂ} (hN : IsLeftRegular N)
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselFreeCoordsEquivEichlerParams.symm (besselU0EquivEichlerParams hN u) =
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  rw [besselFreeCoordsEquivEichlerParams_symm_apply, coe_besselU0EquivEichlerParams_apply,
    besselEichler_besselOmega_besselMu hN u.property]

/-- *The free entries are a homeomorphism from $`U^0` onto {lean}`TauCeti.BesselFreeCoords ϱ κ`*,
for the split form of $`\operatorname{diag}(1_{\kappa}, -N)` with $`N \ne 0`. -/
noncomputable def besselU0FreeEntriesHomeomorph {N : ℂ} (hN : N ≠ 0) :
    besselU0 ϱ (middleGram (κ := κ) N) ≃ₜ BesselFreeCoords ϱ κ where
  toEquiv :=
    (besselU0EquivEichlerParams (mul_right_injective₀ hN)).trans
      besselFreeCoordsEquivEichlerParams.symm
  continuous_toFun :=
    (continuous_congr fun u ↦
      (besselFreeEntries_eq_symm_besselU0Equiv (mul_right_injective₀ hN) u).symm).1 <|
      continuous_besselFreeEntries.comp
        (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  continuous_invFun := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      Topology.IsInducing.subtypeVal.continuous_iff.2 <| Units.continuous_iff.2 ⟨?_, ?_⟩
    · refine (continuous_congr fun c ↦ ?_).1
        (continuous_besselOmegaOfFreeCoords.matrix_besselEichler continuous_besselMuOfFreeCoords)
      simp
    · refine (continuous_congr fun c ↦ ?_).1
        (continuous_besselOmegaOfFreeCoords.neg.matrix_besselEichler
          ((continuous_besselOmegaOfFreeCoords.matrix_conjTranspose.matrix_mul
            continuous_besselOmegaOfFreeCoords).sub continuous_besselMuOfFreeCoords))
      simp only [Function.comp_apply, Equiv.invFun_as_coe, Equiv.symm_trans_apply,
        Equiv.symm_symm, besselU0EquivEichlerParams_symm_apply]
      exact (coe_inv_besselEichlerU0 N _).symm

/-- The homeomorphism {name}`TauCeti.besselU0FreeEntriesHomeomorph` sends {lean}`u` to its free
entries. -/
@[simp] theorem besselU0FreeEntriesHomeomorph_apply {N : ℂ} (hN : N ≠ 0)
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselU0FreeEntriesHomeomorph hN u =
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  besselFreeEntries_eq_symm_besselU0Equiv (mul_right_injective₀ hN) u

/-- The inverse of {name}`TauCeti.besselU0FreeEntriesHomeomorph` sends free coordinates {lean}`c` to
the Eichler matrix of {lean}`(TauCeti.besselOmegaOfFreeCoords c, TauCeti.besselMuOfFreeCoords c)`.
-/
@[simp] theorem besselU0FreeEntriesHomeomorph_symm_apply {N : ℂ} (hN : N ≠ 0)
    (c : BesselFreeCoords ϱ κ) :
    (besselU0FreeEntriesHomeomorph (κ := κ) hN).symm c =
      besselEichlerU0 N (besselMuOfFreeCoords_add_conjTranspose c) := by
  rw [← Homeomorph.coe_symm_toEquiv]
  simp only [besselU0FreeEntriesHomeomorph, Equiv.symm_trans_apply, Equiv.symm_symm,
    besselU0EquivEichlerParams_symm_apply, coe_besselFreeCoordsEquivEichlerParams_apply]

/-- The coordinate $`\omega(u)` of $`u \in U^0` is given by its free entries. -/
@[simp] theorem besselOmegaOfFreeCoords_besselFreeEntries {N : ℂ}
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselOmegaOfFreeCoords (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      besselOmega ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  ext i a
  simp [besselFreeEntries_def, apply_inl_x_of_mem_besselU0 u.property]

/-- The coordinate $`\mu(u)` of $`u \in U^0` is given by its free entries. -/
@[simp] theorem besselMuOfFreeCoords_besselFreeEntries {N : ℂ}
    (u : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselMuOfFreeCoords (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) =
      besselMu ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  ext a b
  have hab := congrFun₂ (besselMu_add_conjTranspose ((mem_besselU0 ϱ _).mp u.property).2) a b
  simp only [Matrix.add_apply, conjTranspose_apply, Complex.star_def] at hab
  rw [besselMuOfFreeCoords, of_apply, besselOmegaOfFreeCoords_besselFreeEntries]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [besselFreeEntries_def, h]
  · -- the diagonal: `2 Re μ_aa = (ωᴴ ω)_aa`, a real number
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im] at hab
    simp [besselFreeEntries_def, Complex.ext_iff, ← hab.1, ← hab.2]
  · simp only [h.not_gt, ↓reduceDIte, h, besselFreeEntries_def, besselMu_apply,
      RCLike.star_def, map_neg] at hab ⊢
    linear_combination -hab

/-- *The free entries are injective on $`U^0`*, for the split form of
$`\operatorname{diag}(1_{\kappa}, -N)` with $`N \ne 0`. -/
theorem injective_besselFreeEntries {N : ℂ} (hN : N ≠ 0) :
    Function.Injective fun u : besselU0 ϱ (middleGram (κ := κ) N) ↦
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by
  simpa only [← besselU0FreeEntriesHomeomorph_apply hN] using
    (besselU0FreeEntriesHomeomorph (κ := κ) hN).injective

/-- *The product law of $`U^0` in the free entries*, for the split form of
$`\operatorname{diag}(1_{\kappa}, -N)`: $`c(uv) = c(u) + c(v) + (0, q(c_1(u), c_1(v)))`, with $`q`
the correction term {name}`TauCeti.besselFreeCoordsMulCorrection`. It is the composition law
$`\mu(uv) = \mu(u) + \mu(v) + \omega(u)^H \omega(v)` of the coordinates $`(\omega, \mu)`, read in
the free entries. -/
theorem besselFreeEntries_mul {N : ℂ} (u v : besselU0 ϱ (middleGram (κ := κ) N)) :
    besselFreeEntries (((u * v : besselU0 ϱ (middleGram (κ := κ) N)) : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) +
        besselFreeEntries ((v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) +
        (0, besselFreeCoordsMulCorrection
          (besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1
          (besselFreeEntries ((v : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1) := by
  have hv := ((mem_besselU0 ϱ _).mp v.property).2
  have hω := besselOmega_mul (besselU0_le_besselU ϱ _ u.property) hv
  have hμ := besselMu_mul u.property hv
  -- the free entries of `w ∈ U⁰` are `star (ω_{ia})`, `-μ_{ab}` and `-Im μ_{aa}`
  have hc (w : besselU0 ϱ (middleGram (κ := κ) N)) :
      besselFreeEntries ((w : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      (fun a i ↦ star (besselOmega ((w : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i a),
        fun p ↦ -besselMu ((w : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) p.val.1 p.val.2,
        fun a ↦ -(besselMu ((w : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) a a).im) := by
    simp [besselFreeEntries_def, apply_inl_x_of_mem_besselU0 w.property, besselMu_apply]
  rw [hc, hc u, hc v, Subgroup.coe_mul, hω, hμ]
  refine Prod.ext (funext₂ fun a i ↦ ?_) (Prod.ext (funext fun p ↦ ?_) (funext fun a ↦ ?_)) <;>
    simp [Matrix.mul_apply] <;> ring

variable (ϱ κ) in
/-- The measure $`\mu^0` on $`U^0`: the pull-back of Lebesgue measure on
{lean}`TauCeti.BesselFreeCoords ϱ κ` along the free entries. -/
noncomputable def besselU0Volume (N : ℂ) [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    Measure (besselU0 ϱ (middleGram (κ := κ) N)) :=
  volume.comap fun u ↦
    besselFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- The defining equation of {name}`TauCeti.besselU0Volume`. -/
theorem besselU0Volume_def (N : ℂ) [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    besselU0Volume ϱ κ N = volume.comap fun u : besselU0 ϱ (middleGram (κ := κ) N) ↦
      besselFreeEntries
        ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  (rfl)

/-- *The free entries carry $`\mu^0` to Lebesgue measure*, as the measurable equivalence
{name}`TauCeti.besselU0FreeEntriesHomeomorph`, for the split form of
$`\operatorname{diag}(1_{\kappa}, -N)` with $`N \ne 0`. -/
theorem measurePreserving_besselU0FreeEntriesHomeomorph {N : ℂ} (hN : N ≠ 0)
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    MeasurePreserving (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) hN).toMeasurableEquiv
      (besselU0Volume ϱ κ N) volume := by
  have hf := funext (besselU0FreeEntriesHomeomorph_apply (ϱ := ϱ) (κ := κ) hN)
  have he := (besselU0FreeEntriesHomeomorph (ϱ := ϱ) (κ := κ) hN).measurableEmbedding
  refine ⟨(besselU0FreeEntriesHomeomorph hN).toMeasurableEquiv.measurable, ?_⟩
  rw [Homeomorph.toMeasurableEquiv_coe, besselU0Volume_def, ← hf, he.map_comap,
    Homeomorph.range_coe, Measure.restrict_univ]

variable (ϱ κ) in
/-- *$`\mu^0` is the image of Lebesgue measure under the inverse of the free entries*, for the split
form of $`\operatorname{diag}(1_{\kappa}, -N)` with $`N \ne 0`. -/
theorem besselU0Volume_eq_map {N : ℂ} (hN : N ≠ 0)
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    besselU0Volume ϱ κ N = volume.map (besselU0FreeEntriesHomeomorph hN).symm := by
  rw [← Homeomorph.toMeasurableEquiv_symm_coe,
    ((measurePreserving_besselU0FreeEntriesHomeomorph hN).symm _).map_eq]

/-- *$`\mu^0` is σ-finite*, being the pull-back of Lebesgue measure along the continuous free
entries. -/
instance sigmaFinite_besselU0Volume {N : ℂ} [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))]
    [OpensMeasurableSpace (besselU0 ϱ (middleGram (κ := κ) N))] :
    SigmaFinite (besselU0Volume ϱ κ N) := by
  rw [besselU0Volume_def]
  exact SigmaFinite.comap _ (continuous_besselFreeEntries.comp (Units.continuous_val.comp
    (continuous_subtypeVal.comp continuous_subtypeVal))).measurable.nullMeasurable

end TauCeti
