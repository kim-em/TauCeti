/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
import scripts.DocRoles

set_option doc.verso true

/-!
# Second moments of finite Rademacher sums

The Rademacher second moment
$`R_2(y) = \left(\mathbb{E}_\varepsilon \left\|\sum_i \varepsilon_i y_i\right\|^2\right)^{1/2}` of a
finite family $`y` in a seminormed group is the quadratic mean of the norms of its signed sums, the
signs $`\varepsilon : \iota \to \mathbb{Z}^x` being averaged uniformly over the finite sign cube. It
agrees with $`\operatorname{rademacherMoment}(2, y)` and is the quantity in which Rademacher type
and cotype are defined. Being a finite average, it needs neither completeness, nor scalars, nor a
measure space.

Sign-cube orthogonality and the Rademacher Fourier coefficient map {name}`TauCeti.rademacherCoeff`
live in {module}`TauCeti.Analysis.Normed.Module.RademacherSum.Signs`, and the general $`p`-th moment
$`K_p(y)` lives in {module}`TauCeti.Analysis.Normed.Module.RademacherSum.Moment`.

Here we record the specialization of the general moment API to $`R_2` — absolute homogeneity,
invariance under reindexing, zero-padding and zero extension, comparison along bounded additive
maps, the value on {name}`Pi.single` at $`i` with value $`x`, and the summand bounds
$`\|y_i\| \le R_2(y) \le \sum_i \|y_i\|` — and evaluate $`R_2` in inner product spaces. Independent
signs within blocks and independent signs on the blocks recover the second moment of the full family
({forward (full := TauCeti.rademacherSecondMoment_prod_sq)}`rademacherSecondMoment_prod_sq`).
Because distinct signs are orthogonal on average, in an inner product space $`R_2(y)` is the
$`\mathcal{l}^2` norm $`\left(\sum_i \|y_i\|^2\right)^{1/2}` of the family; in particular $`n`
copies of a vector $`y` of a real normed space have $`R_2 = \sqrt{n} \|y\|`. In an inner product
space, a uniform bound on the norms of signed sums also bounds the sum of squared norms.

## Main declarations

* {forward}`TauCeti.rademacherSecondMoment`: the Rademacher second moment $`R_2(y)`.
* {forward}`TauCeti.rademacherMoment_two`:
  $`\operatorname{rademacherMoment}(2, y) = \operatorname{rademacherSecondMoment}(y)`.
* {forward}`TauCeti.rademacherSecondMoment_comp_equiv`: invariance under reindexing.
* {forward}`TauCeti.rademacherSecondMoment_sumElim_zero` and
  {forward}`TauCeti.rademacherSecondMoment_extend_zero`: invariance under padding with zeros and
  under zero extension along an injection.
* {forward}`TauCeti.rademacherSecondMoment_single`: $`R_2(\operatorname{Pi.single}(i, x)) = \|x\|`.
* {forward}`TauCeti.rademacherSecondMoment_comp_separationQuotient`: invariance under passing to the
  separation quotient.
* {forward}`TauCeti.rademacherSecondMoment_smul_const`: $`R_2(a_i \cdot y) = R_2(a) \|y\|`.
* {forward}`TauCeti.norm_le_rademacherSecondMoment` and
  {forward}`TauCeti.rademacherSecondMoment_le_sum_norm`: $`\|y_i\| \le R_2(y) \le \sum_i \|y_i\|`,
  the lower bound in real normed spaces.
* {forward}`TauCeti.rademacherSecondMoment_eq_norm_toLp_two`: in an inner product space $`R_2(y)` is
  the $`\mathcal{l}^2` norm of $`y`.
* {forward}`TauCeti.sum_norm_sq_le_sq_of_forall_norm_sum_units_smul_le`: a uniform bound $`M` on
  signed sums over a finite set in an inner product space bounds the sum of squared norms by $`M^2`.
* {forward}`TauCeti.rademacherSecondMoment_const`: $`\operatorname{card} \iota` copies of $`y` have
  $`R_2 = \sqrt{\operatorname{card} \iota} \|y\|`.

## References

* G. Pisier, _Grothendieck's theorem, past and present_, Bull. Amer. Math. Soc. 49 (2012), §9.
* F. Albiac and N. J. Kalton, _Topics in Banach Space Theory_, §6.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces II_,
  Springer, 2017, Theorem 7.3.8 (block randomization).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι κ 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [SeminormedAddCommGroup E]

/-- The Rademacher second moment
$`R_2(y) = \left(\mathbb{E}_\varepsilon \left\|\sum_i \varepsilon_i y_i\right\|^2\right)^{1/2}` of a
finite family, the signs $`\varepsilon : \iota \to \mathbb{Z}^x` being averaged uniformly over the
sign cube. -/
def rademacherSecondMoment (y : ι → E) : ℝ :=
  √(𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2)

/-- The defining average of the Rademacher second moment. -/
theorem rademacherSecondMoment_def (y : ι → E) :
    rademacherSecondMoment y = √(𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2) :=
  (rfl)

/-- At exponent $`2`, {name}`rademacherMoment` agrees with {name}`rademacherSecondMoment`. -/
theorem rademacherMoment_two (y : ι → E) :
    rademacherMoment 2 y = rademacherSecondMoment y := by
  rw [rademacherMoment_def, rademacherSecondMoment_def, Real.sqrt_eq_rpow]
  simp

/-- Rademacher second moments are nonnegative. -/
theorem rademacherSecondMoment_nonneg (y : ι → E) : 0 ≤ rademacherSecondMoment y :=
  Real.sqrt_nonneg _

/-- Squaring the Rademacher second moment recovers the average squared norm of the signed
sums. -/
theorem rademacherSecondMoment_sq (y : ι → E) :
    rademacherSecondMoment y ^ 2 = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 :=
  Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)

/-- A bound on the average squared norm of the signed sums bounds the Rademacher second
moment. -/
theorem rademacherSecondMoment_le_of_sq_le {y : ι → E} {c : ℝ} (hc : 0 ≤ c)
    (h : 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 ≤ c ^ 2) : rademacherSecondMoment y ≤ c :=
  Real.sqrt_le_iff.2 ⟨hc, h⟩

/-- If every signed sum of {lean}`y` is at most {lean}`K` times the corresponding signed sum of
{lean}`z`, then $`R_2(y) \le K R_2(z)`. -/
theorem rademacherSecondMoment_le_mul {F : Type*} [SeminormedAddCommGroup F] {y : ι → E}
    {z : ι → F} {K : ℝ} (h : ∀ ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ≤ K * ‖∑ i, ε i • z i‖) :
    rademacherSecondMoment y ≤ K * rademacherSecondMoment z := by
  simpa only [rademacherMoment_two] using rademacherMoment_le_mul two_pos h

/-- An additive map with $`\|f x\| \le M \|x\|` multiplies Rademacher second moments by at most
{lean}`M`. -/
theorem rademacherSecondMoment_map_le {F 𝓕 : Type*} [SeminormedAddCommGroup F] [FunLike 𝓕 E F]
    [AddMonoidHomClass 𝓕 E F] (f : 𝓕) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) (y : ι → E) :
    rademacherSecondMoment (fun i ↦ f (y i)) ≤ M * rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_map_le two_pos f hM y

/-- An additive map with $`\|x\| \le K \|f x\|` divides Rademacher second moments by at most
{lean}`K`. -/
theorem rademacherSecondMoment_le_mul_map {F 𝓕 : Type*} [SeminormedAddCommGroup F]
    [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] (f : 𝓕) {K : ℝ} (hK : ∀ x, ‖x‖ ≤ K * ‖f x‖)
    (y : ι → E) :
    rademacherSecondMoment y ≤ K * rademacherSecondMoment (fun i ↦ f (y i)) := by
  simpa only [rademacherMoment_two] using rademacherMoment_le_mul_map two_pos f hK y

/-- Passing to the separation quotient preserves the Rademacher second moment. -/
@[simp]
theorem rademacherSecondMoment_comp_separationQuotient (y : ι → E) :
    rademacherSecondMoment (fun i ↦ SeparationQuotient.mk (y i)) =
      rademacherSecondMoment y :=
  le_antisymm
    (by
      simpa using rademacherSecondMoment_map_le
        (SeparationQuotient.mkAddMonoidHom (M := E)) (M := 1)
        (fun x ↦ by simp [SeparationQuotient.norm_mk]) y)
    (by
      simpa using rademacherSecondMoment_le_mul_map
        (SeparationQuotient.mkAddMonoidHom (M := E)) (K := 1)
        (fun x ↦ by simp [SeparationQuotient.norm_mk]) y)

/-- The zero family has Rademacher second moment zero. -/
@[simp]
theorem rademacherSecondMoment_zero : rademacherSecondMoment (0 : ι → E) = 0 := by
  simpa only [rademacherMoment_two] using rademacherMoment_zero (ι := ι) (E := E) two_ne_zero

/-- An empty Rademacher sum has second moment zero. -/
@[simp]
theorem rademacherSecondMoment_of_isEmpty [IsEmpty ι] (y : ι → E) :
    rademacherSecondMoment y = 0 := by
  simpa only [rademacherMoment_two] using rademacherMoment_of_isEmpty two_ne_zero y

/-- Reindexing a family along an equivalence does not change its Rademacher second moment. -/
theorem rademacherSecondMoment_comp_equiv (e : κ ≃ ι) (y : ι → E) :
    rademacherSecondMoment (y ∘ e) = rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_comp_equiv e 2 y

/-- Padding a family with zeros does not change its Rademacher second moment. -/
theorem rademacherSecondMoment_sumElim_zero (y : ι → E) :
    rademacherSecondMoment (Sum.elim y (0 : κ → E)) = rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_sumElim_zero (κ := κ) 2 y

/-- Extending a family by zero along an injection does not change its Rademacher second
moment. -/
theorem rademacherSecondMoment_extend_zero {f : κ → ι} (hf : Function.Injective f) (y : κ → E) :
    rademacherSecondMoment (Function.extend f y 0) = rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_extend_zero hf 2 y

/-- Averaging the squared norm of one row's signed sum over all matrix signs gives
the squared Rademacher second moment of that row. -/
theorem expect_norm_sum_units_smul_row_sq (y : ι × κ → E) (i : ι) :
    (𝔼 ε : (ι × κ) → ℤˣ, ‖∑ j, ε (i, j) • y (i, j)‖ ^ 2) =
      rademacherSecondMoment (fun j ↦ y (i, j)) ^ 2 := by
  simpa only [rademacherSecondMoment_sq] using
    expect_sum_units_smul_row (fun x : E ↦ ‖x‖ ^ 2) y i

/-- Independent randomization within blocks and then of the blocks has the same
second moment as independent randomization of the entire family. -/
theorem rademacherSecondMoment_prod_sq (y : ι × κ → E) :
    rademacherSecondMoment y ^ 2 =
      𝔼 δ : (ι × κ) → ℤˣ,
        rademacherSecondMoment (fun i ↦ ∑ j, δ (i, j) • y (i, j)) ^ 2 := by
  simpa only [rademacherSecondMoment_sq] using
    expect_sum_units_smul_prod (fun x : E ↦ ‖x‖ ^ 2) y

/-- The Rademacher second moment of {name}`Pi.single` at $`i` with value $`x` is $`\|x\|`. -/
@[simp]
theorem rademacherSecondMoment_single (i : ι) (x : E) :
    rademacherSecondMoment (Pi.single i x) = ‖x‖ := by
  simpa only [rademacherMoment_two] using rademacherMoment_single two_ne_zero i x

/-- Multiplying a family by a scalar multiplies its Rademacher second moment by the norm of
that scalar. -/
theorem rademacherSecondMoment_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (y : ι → E) :
    rademacherSecondMoment (fun i ↦ c • y i) = ‖c‖ * rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using rademacherMoment_smul two_ne_zero c y

/-- The Rademacher second moment of a family of multiples of one vector is that of the family of
coefficients times the norm of the vector. -/
theorem rademacherSecondMoment_smul_const [NormedField 𝕜] [NormedSpace 𝕜 E] (a : ι → 𝕜)
    (y : E) : rademacherSecondMoment (fun i ↦ a i • y) = rademacherSecondMoment a * ‖y‖ := by
  simpa only [rademacherMoment_two] using rademacherMoment_smul_const two_ne_zero a y

/-- The Rademacher second moment is at most the sum of the norms, the norm of every signed
sum being at most that sum. -/
theorem rademacherSecondMoment_le_sum_norm (y : ι → E) :
    rademacherSecondMoment y ≤ ∑ i, ‖y i‖ := by
  simpa only [rademacherMoment_two] using rademacherMoment_le_sum_norm two_pos y

/-- Every member of a family has norm at most the Rademacher second moment of the family: the signed
sums for $`\varepsilon` and for the sign pattern agreeing with $`-\varepsilon` off {lean}`i` add up
to $`2 \varepsilon_i y_i`. -/
theorem norm_le_rademacherSecondMoment [NormedSpace ℝ E] (y : ι → E) (i : ι) :
    ‖y i‖ ≤ rademacherSecondMoment y := by
  simpa only [rademacherMoment_two] using norm_le_rademacherMoment one_le_two y i

section InnerProductSpace

variable [RCLike 𝕜] {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
include 𝕜 in
/-- In an inner product space the average squared norm of the signed sums of a family is the sum
of the squared norms of its members. -/
theorem expect_norm_sum_units_smul_sq (y : ι → H) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  have h (ε : ι → ℤˣ) : ‖∑ i, ε i • y i‖ ^ 2 =
      ∑ i, ∑ j, ((ε i : ℤ) : ℝ) * (ε j : ℤ) * RCLike.re (inner 𝕜 (y i) (y j)) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, inner_smul_left, inner_smul_right]
    ring
  simp_rw [h, expect_sum_comm, ← expect_mul, expect_units_apply_mul_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true, norm_sq_eq_re_inner (𝕜 := 𝕜)]

variable (𝕜) in
include 𝕜 in
/-- If all signed sums of the vectors $`w(i)` over {lean}`s` have norm at most {lean}`M`, then the
sum of their squared norms is at most $`M^2`. The signs are the units of $`\mathbb{Z}`. -/
theorem sum_norm_sq_le_sq_of_forall_norm_sum_units_smul_le {α : Type*} {s : Finset α}
    (w : α → H) {M : ℝ} (h : ∀ ε : α → ℤˣ, ‖∑ i ∈ s, ε i • w i‖ ≤ M) :
    ∑ i ∈ s, ‖w i‖ ^ 2 ≤ M ^ 2 := by
  classical
  have hsigned (ε : s → ℤˣ) : ‖∑ i : s, ε i • w i‖ ≤ M := by
    let δ (i : α) : ℤˣ := if hi : i ∈ s then ε ⟨i, hi⟩ else 1
    have hδ (i : s) : δ i = ε i := dite_eq_left i.property
    have hsum : ∑ i ∈ s, δ i • w i = ∑ i : s, ε i • w i := by
      calc
        ∑ i ∈ s, δ i • w i = ∑ i : s, δ i • w i :=
          Finset.sum_subtype s (fun _ ↦ Iff.rfl) _
        _ = _ := by simp only [hδ]
    rw [← hsum]
    exact h δ
  have havg : (𝔼 ε : s → ℤˣ, ‖∑ i : s, ε i • w i‖ ^ 2) ≤ M ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun ε _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hsigned ε) _
  rwa [expect_norm_sum_units_smul_sq 𝕜,
    ← Finset.sum_subtype s (fun _ ↦ Iff.rfl) (fun i ↦ ‖w i‖ ^ 2)] at havg

variable (𝕜) in
include 𝕜 in
/-- In an inner product space the Rademacher second moment of a family is its $`\mathcal{l}^2` norm.
-/
theorem rademacherSecondMoment_eq_norm_toLp_two (y : ι → H) :
    rademacherSecondMoment y = ‖WithLp.toLp 2 y‖ := by
  rw [rademacherSecondMoment, expect_norm_sum_units_smul_sq 𝕜, PiLp.norm_eq_of_L2]

end InnerProductSpace

/-- In a real normed space the Rademacher second moment of $`\operatorname{card} \iota` copies of a
vector {lean}`y` is $`\sqrt{\operatorname{card} \iota} \|y\|`. -/
theorem rademacherSecondMoment_const [NormedSpace ℝ E] (y : E) :
    rademacherSecondMoment (fun _ : ι ↦ y) = √(Fintype.card ι) * ‖y‖ := by
  have h := rademacherSecondMoment_smul_const (fun _ : ι ↦ (1 : ℝ)) y
  simp only [one_smul] at h
  rw [h, rademacherSecondMoment_eq_norm_toLp_two ℝ, PiLp.norm_eq_of_L2]
  simp

end TauCeti
