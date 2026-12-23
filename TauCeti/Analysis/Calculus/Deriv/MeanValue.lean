/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean value theorem and monotonicity

Mathlib's {name}`monotoneOn_of_hasDerivWithinAt_nonneg` asks for continuity on a convex set
$`D \subseteq \mathbb{R}` and for derivatives within $`\operatorname{interior}(D)` at each interior
point ({name}`HasDerivWithinAt` applied to $`f`, $`f'(x)`, $`\operatorname{interior}(D)` and $`x`).
When the function has a derivative ({name}`HasDerivAt`) at every point of $`D`, both hypotheses
follow, and {forward}`TauCeti.monotoneOn_of_hasDerivAt_nonneg` packages this common special case; as
in Mathlib, the derivative need only be nonnegative on $`\operatorname{interior}(D)`.
{forward}`TauCeti.strictMonoOn_of_hasDerivAt_pos` is the strict analogue, and
{forward}`TauCeti.strictMonoOn_Icc_of_hasDerivAt_pos` its variant for a closed interval $`[a, b]`,
which asks for a derivative only on the open interval $`(a, b)` and for continuity on $`[a, b]`.

{forward}`TauCeti.exists_derivWithin_Icc_eq_slope` is the mean value theorem for a function
differentiable on a closed interval $`[l, r]`, with the derivative taken within $`[l, r]` and the
two points of $`[l, r]` in either order.

If $`f` is continuous on $`[a, b]` and has at every point of $`(a, b)` a derivative
({name}`HasDerivAt`) lying in a nonempty set $`s`, then for all $`u, v \in [a, b]` some $`d \in s`
satisfies $`f(v) - f(u) = d \cdot (v - u)`
({forward}`TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt`); for $`u \ne v` this says that the
secant slope lies in $`s`, and for $`u = v` every $`d \in s` works. Unlike
{forward}`TauCeti.exists_derivWithin_Icc_eq_slope`, it asks only for continuity on $`[a, b]` and for
derivatives on the open interval $`(a, b)`, places the slope in an arbitrary set $`s` instead of
equating it with a derivative value, and covers $`u = v`.

## Main results

* {forward}`TauCeti.monotoneOn_of_hasDerivAt_nonneg`: monotonicity from a nonnegative derivative.
* {forward}`TauCeti.strictMonoOn_of_hasDerivAt_pos`: strict monotonicity from a positive derivative.
* {forward}`TauCeti.strictMonoOn_Icc_of_hasDerivAt_pos`: strict monotonicity on $`[a, b]` from a
  positive derivative on $`(a, b)`.
* {forward}`TauCeti.le_of_tendsto_endpoints_of_deriv_ge`: a vanishing lower error bound for
  derivatives orders the limiting endpoint values.
* {forward}`TauCeti.mem_Icc_of_derivWithin_ne_zero`: a nonzero derivative within $`[l, r]` lies in
  $`[l, r]`.
* {forward}`TauCeti.derivWithin_ne_zero_of_abs_div_le`: a curvature bound prevents the derivative
  from vanishing on $`[l, r]`.
* {forward}`TauCeti.exists_derivWithin_Icc_eq_slope`: the slope of $`f` between two distinct points
  of $`[l, r]` is the derivative of $`f` within $`[l, r]` at some point of $`[l, r]`.
* {forward}`TauCeti.sub_le_of_hasDerivAt_deriv_le`: an upper second-derivative bound controls
  the increase over an interval $`[a, b]` when the initial derivative vanishes.
* {forward}`TauCeti.exists_hasDerivAt_add_sub_two_mul_eq`: the mean value theorem for second
  differences.
* {forward}`TauCeti.abs_add_sub_two_mul_add_le`: a second derivative bounded by $`M` on $`(a, b]`
  bounds the second differences $`K(x + h) - 2 K(x) + K(x - h)` on $`[a, b]` by $`M h^2`.
* {forward}`TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt`: if $`f` is continuous on $`[a, b]`
  with derivative in a nonempty set $`s` at every point of $`(a, b)`, then for all
  $`u, v \in [a, b]` some $`d \in s` satisfies $`f(v) - f(u) = d \cdot (v - u)`.
* {forward}`TauCeti.exists_abs_deriv_le_of_abs_le`: a function bounded by $`C` at both endpoints of
  $`[p, q]` has a derivative bounded by $`2 C / (q - p)` somewhere in $`(p, q)`.
* {forward}`TauCeti.eqOn_Iio_of_deriv_eq`: two functions differentiable on $`(-\infty, a)` with
  equal derivatives there and a common limit at $`a^-` coincide on $`(-\infty, a)`.

## The mean value theorem for second differences

If $`f` is continuous on $`[x - h, x + h]` and twice differentiable on $`(x - h, x + h)`, then the
symmetric second difference is $`f (x + h) + f (x - h) - 2 f x = h^2 f''(\xi)` for some
$`\xi \in (x - h, x + h)` ({forward}`TauCeti.exists_hasDerivAt_add_sub_two_mul_eq`). The proof
applies Mathlib's {name}`exists_hasDerivAt_eq_slope` twice: to $`y \mapsto f (y + h) - f y` on
$`[x - h, x]`, and then to $`f'` on $`[\eta, \eta + h]`. Consequently, a second derivative bounded
by $`M` on $`(a, b]` bounds these second differences on $`[a, b]` by $`M h^2`
({forward}`TauCeti.abs_add_sub_two_mul_add_le`).

## References

* Prior formalization of {forward}`TauCeti.exists_mem_sub_eq_mul_sub_of_hasDerivAt` for intervals
  $`s`: [lean-NASC](https://github.com/bjbraams/lean-NASC) by B. J. Braams, commit
  [e3d2bb7][leanNASC-e3d2bb7], [NASC/VerifiedComputation/Enclosures.lean][Enclosures], the source's
  interval-slope lemma, which assumes derivatives within $`[a, b]` ({name}`HasDerivWithinAt`) in
  $`s` at every point of $`[a, b]`. The proof here is adapted from it: the mean value theorem
  ({name}`exists_deriv_eq_slope`) for $`u < v`, symmetry for $`v < u`, and any $`d \in s` for
  $`u = v`.

[leanNASC-e3d2bb7]: https://github.com/bjbraams/lean-NASC/tree/e3d2bb762f29fb8e5e385a4442b55f0983e73661
[Enclosures]: https://github.com/bjbraams/lean-NASC/blob/e3d2bb762f29fb8e5e385a4442b55f0983e73661/NASC/VerifiedComputation/Enclosures.lean
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- A function with a derivative at every point of a convex set $`D \subseteq \mathbb{R}`,
nonnegative on the interior of {lean}`D`, is monotone on {lean}`D`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- If $`G'' \le M` on $`[a, b]` and {lean}`G' a = 0`, then {lean}`G b - G a ≤ M / 2 * (b - a) ^ 2`.
-/
theorem sub_le_of_hasDerivAt_deriv_le {G G' G'' : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b)
    (hG : ∀ s ∈ Icc a b, HasDerivAt G (G' s) s)
    (hG' : ∀ s ∈ Icc a b, HasDerivAt G' (G'' s) s) (h0 : G' a = 0)
    (h : ∀ s ∈ Icc a b, G'' s ≤ M) : G b - G a ≤ M / 2 * (b - a) ^ 2 := by
  have h1 : MonotoneOn (fun s ↦ M * (s - a) - G' s) (Icc a b) :=
    monotoneOn_of_hasDerivAt_nonneg (f' := fun s ↦ M - G'' s) (convex_Icc a b)
      (fun s hs ↦ ((((hasDerivAt_id' s).sub_const a).const_mul M).fun_sub
        (hG' s hs)).congr_deriv (by ring))
      fun s hs ↦ sub_nonneg.2 (h s (interior_subset hs))
  have h2 : MonotoneOn (fun s ↦ M / 2 * ((s - a) * (s - a)) - G s) (Icc a b) :=
    monotoneOn_of_hasDerivAt_nonneg (f' := fun s ↦ M * (s - a) - G' s) (convex_Icc a b)
      (fun s hs ↦ (((((hasDerivAt_id' s).sub_const a).fun_mul
        ((hasDerivAt_id' s).sub_const a)).const_mul (M / 2)).fun_sub
        (hG s hs)).congr_deriv (by ring))
      fun s hs ↦ by
        have := h1 ⟨le_rfl, hab⟩ (interior_subset hs) (interior_subset hs).1
        simp only [sub_self, mul_zero, h0] at this
        exact this
  have := h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [sub_self, mul_zero, zero_sub] at this
  linarith [sq (b - a)]

/-- A function with a derivative at every point of a convex set $`D \subseteq \mathbb{R}`, positive
on the interior of {lean}`D`, is strictly monotone on {lean}`D`. -/
theorem strictMonoOn_of_hasDerivAt_pos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 < f' x) :
    StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) hf'

/-- A function continuous on $`[a, b]` with positive derivative on $`(a, b)` is strictly
increasing on $`[a, b]`. -/
theorem strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hfc
    (fun x hx => (hf x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun x hx => hf' x (by rwa [interior_Icc] at hx))

/-- For a family of functions continuous on $`[a, b]` and differentiable on $`(a, b)`,
a derivative lower bound $`-B(j)` with {lean}`B` tending to zero orders the limiting endpoint
values. -/
theorem le_of_tendsto_endpoints_of_deriv_ge
    {ι : Type*} {l : Filter ι} [l.NeBot] {a b A A' : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} {B : ι → ℝ} (hcont : ∀ j, ContinuousOn (f j) (Icc a b))
    (hd : ∀ j t, t ∈ Ioo a b → DifferentiableAt ℝ (f j) t ∧ -B j ≤ deriv (f j) t)
    (ha : Tendsto (fun j ↦ f j a) l (𝓝 A))
    (hb : Tendsto (fun j ↦ f j b) l (𝓝 A'))
    (hBlim : Tendsto B l (𝓝 0)) : A ≤ A' := by
  have hbound (j : ι) : f j a - f j b ≤ B j * (b - a) := by
    have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (hcont j)
      (by rw [interior_Icc]; exact fun t ht ↦ (hd j t ht).1.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun t ht ↦ (hd j t ht).2)
      a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
    linarith
  have hlim : Tendsto (fun j ↦ B j * (b - a)) l (𝓝 0) := by
    simpa only [zero_mul] using hBlim.mul_const (b - a)
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto (ha.sub hb) hlim
    (Eventually.of_forall hbound))

/-- A point with a nonzero derivative within a closed interval belongs to that interval. -/
theorem mem_Icc_of_derivWithin_ne_zero {f : ℝ → ℝ} {l r c : ℝ}
    (hc : derivWithin f (Icc l r) c ≠ 0) : c ∈ Icc l r := by
  by_contra h
  exact hc (derivWithin_zero_of_notMem_closure (by simpa using h))

/-- *Mean value theorem inside an interval.* If {lean}`f` is differentiable on $`[l, r]` and
$`a \ne b` lie in $`[l, r]`, the slope of {lean}`f` between {lean}`a` and {lean}`b` is the
derivative of {lean}`f` within $`[l, r]` at some point of $`[l, r]`. -/
theorem exists_derivWithin_Icc_eq_slope {f : ℝ → ℝ} {l r a b : ℝ}
    (hf : DifferentiableOn ℝ f (Icc l r)) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b) :
    ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
  have key {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hlt : a < b) :
      ∃ t ∈ Icc l r, derivWithin f (Icc l r) t = (f b - f a) / (b - a) := by
    have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hlt (hf.continuousOn.mono hsub)
      (hf.mono (Ioo_subset_Icc_self.trans hsub))
    refine ⟨t, hsub (Ioo_subset_Icc_self ht), ?_⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds (ha.1.trans_lt ht.1) (ht.2.trans_le hb.2))]
  rcases hab.lt_or_gt with hab | hba
  · exact key ha hb hab
  · obtain ⟨t, ht, h⟩ := key hb ha hba
    exact ⟨t, ht, h.trans (by rw [← neg_sub (f b), ← neg_sub b, neg_div_neg_eq])⟩

/-- *A curvature bound keeps the derivative away from zero.* Let {lean}`f` be twice continuously
differentiable on $`[l, r]` with derivative $`f'` and second derivative $`f''` within $`[l, r]`, let
$`f' (c) \ne 0` at some {lean}`c` (so $`c \in [l, r]`), and let $`|f'' (s) / (2 f' (t))| \le M` for
all $`s, t \in [l, r]`, with Lean's convention that the quotient is $`0` where $`f'(t) = 0`. Then
$`f'` vanishes nowhere on $`[l, r]`. -/
theorem derivWithin_ne_zero_of_abs_div_le {f : ℝ → ℝ} {l r c M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (hc' : derivWithin f (Icc l r) c ≠ 0)
    (hM : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
      |iteratedDerivWithin 2 f (Icc l r) s / (2 * derivWithin f (Icc l r) t)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc l r) : derivWithin f (Icc l r) t ≠ 0 := by
  have hc : c ∈ Icc l r := mem_Icc_of_derivWithin_ne_zero hc'
  set D := derivWithin f (Icc l r)
  have hlr : l < r := by
    rcases (hc.1.trans hc.2).eq_or_lt with rfl | h
    · obtain rfl : c = l := le_antisymm hc.2 hc.1
      refine absurd (derivWithin_zero_of_not_accPt ?_) hc'
      rw [Icc_self, accPt_principal_iff_nhdsWithin]
      simp
    · exact h
  have hD : ContDiffOn ℝ 1 D (Icc l r) := hf.derivWithin (uniqueDiffOn_Icc hlr) (by norm_num)
  have hD2 (s : ℝ) : iteratedDerivWithin 2 f (Icc l r) s = derivWithin D (Icc l r) s := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  -- If `f' (t) = 0`, then `f'` takes the values `f' (c) / (n + 1)` on `[l, r]`, which forces
  -- `|f''| ≤ 2 M |f' (c)| / (n + 1)` for all `n`, so `f'' = 0`, `f'` is constant and `f' (c) = 0`.
  intro h0
  have hzero (s : ℝ) (hs : s ∈ Icc l r) : iteratedDerivWithin 2 f (Icc l r) s = 0 := by
    have hbound (n : ℕ) : |iteratedDerivWithin 2 f (Icc l r) s| ≤ 2 * M * |D c| / (n + 1) := by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hmem : D c / (n + 1) ∈ uIcc (D t) (D c) := by
        rw [h0, mem_uIcc]
        rcases le_total 0 (D c) with h | h
        · exact Or.inl ⟨by positivity, div_le_self h (by linarith)⟩
        · exact Or.inr ⟨(le_div_iff₀ hn).mpr (by nlinarith),
            div_nonpos_of_nonpos_of_nonneg h hn.le⟩
      obtain ⟨u, hu, hDu⟩ := intermediate_value_uIcc (hD.continuousOn.mono (uIcc_subset_Icc ht hc))
        hmem
      have h2 : 2 * D u ≠ 0 := by
        rw [hDu]
        exact mul_ne_zero two_ne_zero (div_ne_zero hc' hn.ne')
      calc |iteratedDerivWithin 2 f (Icc l r) s|
          = |iteratedDerivWithin 2 f (Icc l r) s / (2 * D u)| * |2 * D u| := by
            rw [← abs_mul, div_mul_cancel₀ _ h2]
        _ ≤ M * |2 * D u| := by gcongr; exact hM s hs u (uIcc_subset_Icc ht hc hu)
        _ = 2 * M * |D c| / (n + 1) := by
            simp only [hDu, abs_mul, abs_div, abs_of_pos hn, abs_two]
            ring
    have hlim : Tendsto (fun n : ℕ ↦ 2 * M * |D c| / (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact abs_nonpos_iff.mp (ge_of_tendsto' hlim hbound)
  rcases eq_or_ne t c with rfl | htc
  · exact hc' h0
  obtain ⟨u, hu, hu'⟩ := exists_derivWithin_Icc_eq_slope (hD.differentiableOn one_ne_zero) ht hc htc
  rw [← hD2, hzero u hu, h0, sub_zero, eq_comm, div_eq_zero_iff] at hu'
  exact hu'.elim hc' (sub_ne_zero.mpr htc.symm)

/-- *Mean value theorem for second differences.* If {lean}`f` is continuous on $`[x - h, x + h]`,
with derivative {lean}`f'` on $`(x - h, x + h)` which itself has derivative {lean}`f''` there, then
$`f (x + h) + f (x - h) - 2 f x = h^2 f'' \xi` for some $`\xi \in (x - h, x + h)`. -/
theorem exists_hasDerivAt_add_sub_two_mul_eq {f f' f'' : ℝ → ℝ} {x h : ℝ} (hh : 0 < h)
    (hfc : ContinuousOn f (Icc (x - h) (x + h)))
    (hf : ∀ y ∈ Ioo (x - h) (x + h), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Ioo (x - h) (x + h), HasDerivAt f' (f'' y) y) :
    ∃ ξ ∈ Ioo (x - h) (x + h), f (x + h) + f (x - h) - 2 * f x = h ^ 2 * f'' ξ := by
  -- First mean value theorem: for `y ↦ f (y + h) - f y` on `[x - h, x]`.
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fun y => f (y + h) - f y)
    (fun y => f' (y + h) - f' y) (by linarith : x - h < x)
    ((hfc.comp (continuousOn_id.add continuousOn_const) fun y hy =>
        show y + h ∈ _ from ⟨by linarith [hy.1], by linarith [hy.2]⟩).sub
      (hfc.mono (Icc_subset_Icc le_rfl (by linarith))))
    (fun y hy => ((hf (y + h) ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp_add_const y h).sub
      (hf y ⟨hy.1, by linarith [hy.2]⟩))
  -- Second mean value theorem: for `f'` on `[η, η + h]`.
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : η < η + h)
    (fun y hy => (hf' y ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.2]⟩).continuousAt
      |>.continuousWithinAt)
    (fun y hy => hf' y ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.2]⟩)
  refine ⟨ξ, ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ.2]⟩, ?_⟩
  rw [sub_add_cancel, sub_sub_cancel] at hηeq
  rw [add_sub_cancel_left] at hξeq
  rw [hξeq, hηeq]
  field_simp
  ring

/-- *Second differences from a bounded second derivative.* If {lean}`K` is continuous on $`[a, b]`
and twice continuously differentiable on $`(a, b]`, with second derivative within $`(a, b]` bounded
by {lean}`M` there, then $`|K (x + h) - 2 K x + K (x - h)| \le M h^2` whenever $`a \le x - h` and
$`x + h \le b`. -/
theorem abs_add_sub_two_mul_add_le {K : ℝ → ℝ} {a b M : ℝ} (hc : ContinuousOn K (Icc a b))
    (hK2 : ContDiffOn ℝ 2 K (Ioc a b))
    (hM : ∀ t ∈ Ioc a b, |iteratedDerivWithin 2 K (Ioc a b) t| ≤ M)
    {x h : ℝ} (hh : 0 ≤ h) (ha : a ≤ x - h) (hb : x + h ≤ b) :
    |K (x + h) - 2 * K x + K (x - h)| ≤ M * h ^ 2 := by
  obtain ⟨hdiff, -, hK1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1
    (hK2.mono Ioo_subset_Ioc_self)
  have hdd : DifferentiableOn ℝ (deriv K) (Ioo a b) := hK1.differentiableOn one_ne_zero
  rcases hh.eq_or_lt with rfl | hpos
  · ring_nf
    simp
  have hsub : Ioo (x - h) (x + h) ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_add_sub_two_mul_eq hpos
    (hc.mono (Icc_subset_Icc ha hb))
    (fun y hy ↦ (hdiff.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy))).hasDerivAt)
    (fun y hy ↦ (hdd.differentiableAt (isOpen_Ioo.mem_nhds (hsub hy))).hasDerivAt)
  -- At interior points the second derivative within `(a, b]` is `deriv (deriv K)`.
  have h2 : iteratedDerivWithin 2 K (Ioc a b) ξ = deriv (deriv K) ξ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc a b)
      ((hK2.mono Ioo_subset_Ioc_self).contDiffAt (isOpen_Ioo.mem_nhds (hsub hξ)))
      (Ioo_subset_Ioc_self (hsub hξ)), iteratedDeriv_succ, iteratedDeriv_one]
  rw [show K (x + h) - 2 * K x + K (x - h) = K (x + h) + K (x - h) - 2 * K x by ring, heq,
    abs_mul, abs_of_nonneg (sq_nonneg h), ← h2, mul_comm]
  gcongr
  exact hM ξ (Ioo_subset_Ioc_self (hsub hξ))

/-- *Secant slopes lie in a set containing the derivatives.* Let {lean}`f` be continuous on
$`[a, b]` and, at every point of $`(a, b)`, have a derivative ({name}`HasDerivAt`) that lies in a
nonempty set {lean}`s`. Then for all $`u, v \in [a, b]` some $`d \in s` satisfies
$`f(v) - f(u) = d \cdot (v - u)`. For $`u \ne v` this places the secant slope
{lean}`(f v - f u) / (v - u)` in {lean}`s`; for $`u = v` every $`d \in s` works, which is why
{lean}`s` is assumed nonempty. -/
theorem exists_mem_sub_eq_mul_sub_of_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hs : s.Nonempty) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, ∃ d ∈ s, HasDerivAt f d y) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : ∃ d ∈ s, f v - f u = d * (v - u) := by
  have hlt {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
      ∃ d ∈ s, f v - f u = d * (v - u) := by
    have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f huv (hf.mono (Icc_subset_Icc hu.1 hv.2))
      fun z hz ↦ (hderiv z (hsub hz)).elim fun _ h ↦ h.2.differentiableAt.differentiableWithinAt
    obtain ⟨d, hds, hdf⟩ := hderiv c (hsub hc)
    rw [hdf.deriv, eq_div_iff (sub_ne_zero.mpr huv.ne')] at hslope
    exact ⟨d, hds, hslope.symm⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt hu hv huv
  · obtain ⟨d, hd⟩ := hs
    exact ⟨d, hd, by simp⟩
  · obtain ⟨d, hd, h⟩ := hlt hv hu hvu
    exact ⟨d, hd, by linarith⟩

/-- *A derivative bound from endpoint values.* If {lean}`f` is continuous on $`[p, q]`, $`p < q`,
has derivative {lean}`f'` on $`(p, q)`, and {lean}`|f p| ≤ C` and {lean}`|f q| ≤ C`, then
$`|f' \xi| \le 2 C / (q - p)` at some $`\xi \in (p, q)`. -/
theorem exists_abs_deriv_le_of_abs_le {f f' : ℝ → ℝ} {p q C : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) (hf' : ∀ y ∈ Ioo p q, HasDerivAt f (f' y) y)
    (hp : |f p| ≤ C) (hq : |f q| ≤ C) : ∃ ξ ∈ Ioo p q, |f' ξ| ≤ 2 * C / (q - p) := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hpq hf hf'
  refine ⟨ξ, hξ, ?_⟩
  rw [hξeq, abs_div, abs_of_pos (sub_pos.2 hpq)]
  gcongr
  linarith [abs_sub (f q) (f p)]

/-- Two functions differentiable on $`(-\infty, a)` with equal derivatives there and the same limit
at $`a^-` coincide on $`(-\infty, a)`: they differ by a constant, which the limits force to vanish.
-/
theorem eqOn_Iio_of_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {a : ℝ} {L : E} (hf : DifferentiableOn ℝ f (Iio a))
    (hg : DifferentiableOn ℝ g (Iio a)) (hfg : EqOn (deriv f) (deriv g) (Iio a))
    (hfL : Tendsto f (𝓝[<] a) (𝓝 L)) (hgL : Tendsto g (𝓝[<] a) (𝓝 L)) :
    EqOn f g (Iio a) := by
  obtain ⟨C, hC⟩ := isOpen_Iio.exists_eq_add_of_deriv_eq isPreconnected_Iio hf hg hfg
  have hC0 : C = 0 := by
    have h : Tendsto f (𝓝[<] a) (𝓝 (L + C)) :=
      (hgL.add_const C).congr' (eventuallyEq_nhdsWithin_of_eqOn hC).symm
    simpa using tendsto_nhds_unique h hfL
  intro t ht
  simpa [hC0] using hC ht

end TauCeti
