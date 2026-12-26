/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
public import TauCeti.Probability.Malliavin.Kernel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt
import scripts.DocRoles

set_option doc.verso true

/-!
# Contractions of kernels of multiple Wiener–Itô integrals

For a σ-finite measure space $`(T, \mu)`, the kernels of order $`q` of multiple Wiener–Itô integrals
on $`H = L^2(T, \mu)` are the elements of $`L^2(\mu^q)`, where $`\mu^q` =
{name}`TauCeti.kernelMeasure` μ q. For kernels $`f` of order $`p` and $`g` of order $`q` and
$`r \le \min p q`, the contraction of $`r` variables is

$`(f \otimes_r g)(s, t) = \int f(s, u)\, g(t, u) \, d\mu^r(u)`, for $`s \in T^{p-r}` and
$`t \in T^{q-r}`,

a kernel of order $`p + q - 2r`. The point $`x = (s, t)` of $`T^{p+q-2r}` and the integration
variable $`u` are distributed among the arguments of $`f` and $`g` by
{forward}`TauCeti.contractionArgLeft` and {forward}`TauCeti.contractionArgRight`. Contractions enter
the product formula for multiple integrals, the formulas for the norm of the Malliavin derivative
and for the fourth cumulant of an element of a fixed chaos, and the fourth moment theorem.

The contraction of two square-integrable kernels is square integrable, with
$`\|f \otimes_r g\| \le \|f\| \, \|g\|`. Splitting $`T^{p+q-2r}` into $`T^{p-r} \times T^{q-r}`,
$`T^p` into $`T^{p-r} \times T^r` and $`T^q` into $`T^{q-r} \times T^r` by concatenation of tuples
({name}`TauCeti.measurePreserving_append_kernelMeasure`) turns the contraction into the composition
of the kernels $`(s, u) \mapsto f(s, u)` and $`(u, t) \mapsto g(t, u)`, which is bounded by
{name}`TauCeti.eLpNorm_integral_mul_kernel_le`. On $`L^2` classes it is the composed kernel
{name}`TauCeti.compKernel`, whose bilinearity ({name}`TauCeti.compKernel_add_left` and its
companions) gives that of the contraction. In particular the contraction is a continuous bilinear
map of norm at most $`1`.

## Main definitions

* {forward}`TauCeti.contractionArgLeft`, {forward}`TauCeti.contractionArgRight`: the arguments of
  $`f` and $`g` in the contraction.
* {forward}`TauCeti.contraction` μ r f g: the contraction $`f \otimes_r g`, the $`L^2` class of the
  integral above, and $`0` when that integral is not square integrable (which does not happen for
  $`r \le \min p q`).
* {forward}`TauCeti.contractionL` μ hr: for $`r \le \min p q`, the contraction as a continuous
  bilinear map.

## Main results

* {forward}`TauCeti.coeFn_contraction`: for $`r \le \min p q`, $`f \otimes_r g` is represented by
  the integral above.
* {forward}`TauCeti.norm_contraction_le`: $`\|f \otimes_r g\| \le \|f\| \, \|g\|`, from the bound
  {forward}`TauCeti.eLpNorm_integral_contraction_le` for arbitrary measurable functions.
* {forward}`TauCeti.compMeasurePreserving_contraction`: after splitting the tuples by concatenation,
  $`f \otimes_r g` is the composed kernel {name}`TauCeti.compKernel` of $`(s, u) \mapsto f(s, u)`
  and $`(u, t) \mapsto g(t, u)`.
* {forward}`TauCeti.contraction_add_left`, {forward}`TauCeti.contraction_smul_left`,
  {forward}`TauCeti.contraction_add_right`, {forward}`TauCeti.contraction_smul_right`: bilinearity.
* {forward}`TauCeti.norm_contractionL_le`: the bundled contraction has operator norm at most $`1`.
* {forward}`TauCeti.coeFn_contraction_eq_inner`: the full contraction $`f \otimes_p g` of two
  kernels of order $`p` is the constant $`\langle f, g \rangle`.

## References

* D. Nualart, _The Malliavin Calculus and Related Topics_, 2nd ed., Springer, 2006, p. 10
  (contractions of kernels).
* I. Nourdin and G. Peccati, _Normal Approximations with Malliavin Calculus_, Cambridge
  University Press, 2012, p. 41 and Appendix B.4 (contractions).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {T : Type*} [MeasurableSpace T]

variable (μ : Measure T)

/-- The variables of $`f` in the contraction $`f \otimes_r g`: the first $`p - r` come from
{lean}`x`, the last {lean}`r` from the integration variable {lean}`u`. Used only for
{lean}`r ≤ min p q`. -/
def contractionArgLeft (p q r : ℕ) (x : Fin (p + q - 2 * r) → T) (u : Fin r → T) : Fin p → T :=
  fun i ↦ if hi : (i : ℕ) < p - r ∧ (i : ℕ) < p + q - 2 * r then x ⟨i, hi.2⟩
    else u ⟨i - (p - r), by have := i.isLt; omega⟩

/-- The variables of $`g` in the contraction $`f \otimes_r g`: the first $`q - r` come from the last
$`q - r` coordinates of {lean}`x`, the last {lean}`r` from {lean}`u`. Used only for
{lean}`r ≤ min p q`. -/
def contractionArgRight (p q r : ℕ) (x : Fin (p + q - 2 * r) → T) (u : Fin r → T) : Fin q → T :=
  fun j ↦ if hj : (j : ℕ) < q - r ∧ p - r + (j : ℕ) < p + q - 2 * r then x ⟨p - r + j, hj.2⟩
    else u ⟨j - (q - r), by have := j.isLt; omega⟩

/-- The arguments of $`f` in the contraction depend measurably on the pair $`(x, u)`. -/
theorem measurable_contractionArgLeft (p q r : ℕ) :
    Measurable fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦
      contractionArgLeft p q r z.1 z.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold contractionArgLeft
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- The arguments of $`g` in the contraction depend measurably on the pair $`(x, u)`. -/
theorem measurable_contractionArgRight (p q r : ℕ) :
    Measurable fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦
      contractionArgRight p q r z.1 z.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold contractionArgRight
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

omit [MeasurableSpace T] in
/-- For {lean}`r ≤ min p q`, at the point $`x = (s, t)` of $`T^{p-r} \times T^{q-r}` the arguments
of $`f` in the contraction are $`(s, u)`. -/
theorem contractionArgLeft_append {p q r : ℕ} (hr : r ≤ min p q) (s : Fin (p - r) → T)
    (t : Fin (q - r) → T) (u : Fin r → T) :
    contractionArgLeft p q r (Fin.append s t ∘ Fin.cast (by omega)) u =
      Fin.append s u ∘ Fin.cast (by omega) := by
  funext i
  simp only [contractionArgLeft, Function.comp_apply, Fin.append_apply_cast]
  split_ifs <;> first | rfl | omega

omit [MeasurableSpace T] in
/-- For {lean}`r ≤ min p q`, at the point $`x = (s, t)` of $`T^{p-r} \times T^{q-r}` the arguments
of $`g` in the contraction are $`(t, u)`. -/
theorem contractionArgRight_append {p q r : ℕ} (hr : r ≤ min p q) (s : Fin (p - r) → T)
    (t : Fin (q - r) → T) (u : Fin r → T) :
    contractionArgRight p q r (Fin.append s t ∘ Fin.cast (by omega)) u =
      Fin.append t u ∘ Fin.cast (by omega) := by
  funext i
  simp only [contractionArgRight, Function.comp_apply, Fin.append_apply_cast]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- The $`L^2` bound behind the contraction: for measurable {lean}`F` and {lean}`G` on $`T^p` and
$`T^q`, the function $`x \mapsto \int F(s, u)\, G(t, u) \, d\mu^r(u)` of
$`x = (s, t) \in T^{p-r} \times T^{q-r}` has $`L^2` norm at most $`\|F\|_2 \, \|G\|_2`. -/
theorem eLpNorm_integral_contraction_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {F : (Fin p → T) → ℝ} {G : (Fin q → T) → ℝ} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (fun x ↦ ∫ u, F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)
        ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r)) ≤
      eLpNorm F 2 (kernelMeasure μ p) * eLpNorm G 2 (kernelMeasure μ q) := by
  have eN := measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r))
  have eP := measurePreserving_append_kernelMeasure μ (by omega : p = (p - r) + r)
  have eQ := (measurePreserving_append_kernelMeasure μ (by omega : q = (q - r) + r)).comp
    (Measure.measurePreserving_swap (μ := kernelMeasure μ r) (ν := kernelMeasure μ (q - r)))
  have hΦ : StronglyMeasurable fun x ↦ ∫ u, F (contractionArgLeft p q r x u) *
      G (contractionArgRight p q r x u) ∂kernelMeasure μ r :=
    ((hF.comp (measurable_contractionArgLeft p q r)).mul
      (hG.comp (measurable_contractionArgRight p q r))).stronglyMeasurable.integral_prod_right'
  rw [← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable eN,
    ← eLpNorm_comp_measurePreserving hF.aestronglyMeasurable eP,
    ← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable eQ, Function.comp_def]
  -- After the splittings, the contraction is the composition of the kernels `F` and `G`.
  simp only [contractionArgLeft_append hr, contractionArgRight_append hr]
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
    eLpNorm_integral_mul_kernel_le (μ := kernelMeasure μ (p - r)) (ν := kernelMeasure μ r)
      (ρ := kernelMeasure μ (q - r)) (hF.comp eP.measurable).aestronglyMeasurable
      (hG.comp eQ.measurable).aestronglyMeasurable

/-- The contraction $`f \otimes_r g` of {lean}`r` variables of kernels {lean}`f` of order {lean}`p`
and {lean}`g` of order {lean}`q`, $`(f \otimes_r g)(s, t) = \int f(s, u)\, g(t, u) \, d\mu^r(u)` for
$`s \in T^{p-r}`, $`t \in T^{q-r}`. It is used for {lean}`r ≤ min p q`; otherwise it is $`0` when
the integral is not square integrable. -/
def contraction (r : ℕ) {p q : ℕ} (f : Lp ℝ 2 (kernelMeasure μ p))
    (g : Lp ℝ 2 (kernelMeasure μ q)) : Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  open Classical in
  if h : MemLp (fun x ↦ ∫ u, f (contractionArgLeft p q r x u) *
      g (contractionArgRight p q r x u) ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r))
  then h.toLp _ else 0

variable {μ}

/-- For {lean}`r ≤ min p q` the integral defining $`f \otimes_r g` is square integrable. -/
theorem memLp_integral_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    MemLp (fun x ↦ ∫ u, f (contractionArgLeft p q r x u) * g (contractionArgRight p q r x u)
      ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r)) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_integral_contraction_le μ hr (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable g).measurable).trans_lt
        (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top)

/-- For {lean}`r ≤ min p q`, $`f \otimes_r g` is represented by
$`x \mapsto \int f(s, u)\, g(t, u) \, d\mu^r(u)`. -/
theorem coeFn_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f g =ᵐ[kernelMeasure μ (p + q - 2 * r)] fun x ↦
      ∫ u, f (contractionArgLeft p q r x u) * g (contractionArgRight p q r x u)
        ∂kernelMeasure μ r := by
  rw [contraction, dite_eq_left (memLp_integral_contraction hr f g)]
  exact MemLp.coeFn_toLp _

/-- The contraction is bounded by the product of the norms: $`\|f \otimes_r g\| \le \|f\| \, \|g\|`.
-/
theorem norm_contraction_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    ‖contraction μ r f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul,
    eLpNorm_congr_ae (coeFn_contraction hr f g)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g))
    (eLpNorm_integral_contraction_le μ hr (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable g).measurable)

/-- After splitting $`T^{p+q-2r}`, $`T^p` and $`T^q` by concatenation of tuples, the contraction is
the composed kernel of $`(s, u) \mapsto f(s, u)` and $`(u, t) \mapsto g(t, u)`. -/
theorem compMeasurePreserving_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
        (by omega : p + q - 2 * r = (p - r) + (q - r))) (contraction μ r f g) =
      compKernel
        (Lp.compMeasurePreserving _ (measurePreserving_append_kernelMeasure μ
          (by omega : p = (p - r) + r)) f)
        (Lp.compMeasurePreserving _ ((measurePreserving_append_kernelMeasure μ
          (by omega : q = (q - r) + r)).comp Measure.measurePreserving_swap) g) := by
  have eN := measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r))
  have eP := measurePreserving_append_kernelMeasure μ (by omega : p = (p - r) + r)
  have eQ := (measurePreserving_append_kernelMeasure μ (by omega : q = (q - r) + r)).comp
    (Measure.measurePreserving_swap (μ := kernelMeasure μ r) (ν := kernelMeasure μ (q - r)))
  -- `z = (s, t)`; for almost every `z`, almost every section of either kernel is the pulled-back
  -- representative of `f` or `g`.
  have hfst := Measure.quasiMeasurePreserving_fst (μ := kernelMeasure μ (p - r))
    (ν := kernelMeasure μ (q - r))
  have hsnd := Measure.quasiMeasurePreserving_snd (μ := kernelMeasure μ (p - r))
    (ν := kernelMeasure μ (q - r))
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (contraction μ r f g) eN,
    eN.quasiMeasurePreserving.ae_eq_comp (coeFn_contraction hr f g),
    coeFn_compKernel (Lp.compMeasurePreserving _ eP f) (Lp.compMeasurePreserving _ eQ g),
    hfst.ae (Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving f eP)),
    hsnd.ae (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving g eQ)))]
    with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃]
  simp only [Function.comp_apply, contractionArgLeft_append hr, contractionArgRight_append hr]
  refine integral_congr_ae ?_
  filter_upwards [h₄, h₅] with u hu hu'
  exact (congrArg₂ (· * ·) hu hu').symm

/-- The contraction is additive in its left argument. -/
theorem contraction_add_left [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f₁ f₂ : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r (f₁ + f₂) g = contraction μ r f₁ g + contraction μ r f₂ g := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [map_add, compMeasurePreserving_contraction hr, compKernel_add_left]

/-- The contraction is homogeneous in its left argument. -/
theorem contraction_smul_left [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) (a : ℝ)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r (a • f) g = a • contraction μ r f g := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [Lp.compMeasurePreserving_smul, compMeasurePreserving_contraction hr,
    compKernel_smul_left]

/-- The contraction is additive in its right argument. -/
theorem contraction_add_right [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g₁ g₂ : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f (g₁ + g₂) = contraction μ r f g₁ + contraction μ r f g₂ := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [map_add, compMeasurePreserving_contraction hr, compKernel_add_right]

/-- The contraction is homogeneous in its right argument. -/
theorem contraction_smul_right [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) (a : ℝ)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f (a • g) = a • contraction μ r f g := by
  refine (Lp.isometry_compMeasurePreserving (measurePreserving_append_kernelMeasure μ
    (by omega : p + q - 2 * r = (p - r) + (q - r)))).injective ?_
  simp only [Lp.compMeasurePreserving_smul, compMeasurePreserving_contraction hr,
    compKernel_smul_right]

variable (μ) in
/-- For {lean}`r ≤ min p q`, the contraction $`(f, g) \mapsto f \otimes_r g` as a continuous
bilinear map, of norm at most $`1`. -/
def contractionL [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    Lp ℝ 2 (kernelMeasure μ p) →L[ℝ] Lp ℝ 2 (kernelMeasure μ q) →L[ℝ]
      Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (contraction μ r) (contraction_add_left hr) (contraction_smul_left hr)
      (contraction_add_right hr) (contraction_smul_right hr)) 1
    fun f g ↦ by simpa [one_mul] using norm_contraction_le hr f g

/-- The bundled contraction applied to {lean}`f` and {lean}`g` is $`f \otimes_r g`. -/
@[simp]
theorem contractionL_apply [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contractionL μ hr f g = contraction μ r f g := (rfl)

/-- The bundled contraction has operator norm at most $`1`. -/
theorem norm_contractionL_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    ‖contractionL μ hr‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The full contraction $`f \otimes_p g` of two kernels of order {lean}`p` is the constant
$`\langle f, g \rangle` on the one-point space $`T^0`. -/
theorem coeFn_contraction_eq_inner [SigmaFinite μ] {p : ℕ} (f g : Lp ℝ 2 (kernelMeasure μ p)) :
    contraction μ p f g =ᵐ[kernelMeasure μ (p + p - 2 * p)] fun _ ↦ ⟪f, g⟫_ℝ := by
  filter_upwards [coeFn_contraction (le_of_eq (min_self p).symm) f g] with x hx
  have hL : ∀ u, contractionArgLeft p p p x u = u := fun u ↦ by
    funext i
    simp [contractionArgLeft]
  have hR : ∀ u, contractionArgRight p p p x u = u := fun u ↦ by
    funext i
    simp [contractionArgRight]
  simp only [hx, hL, hR, L2.inner_def, RCLike.inner_apply, conj_trivial]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)

end TauCeti
