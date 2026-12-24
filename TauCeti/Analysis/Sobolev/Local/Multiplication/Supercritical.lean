/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of local Sobolev maps for $`kp > 2`, including $`p \le 2`

Let $`\Omega \subseteq \mathbb{C}` be open and let $`B : F \times G \to H` be continuous bilinear
with $`F` and $`G` finite-dimensional. This file proves that $`W^{k,p}_{\mathrm{loc}}(\Omega)` is an
algebra under $`B` whenever $`1 < p < \infty` and $`kp > 2`. For $`p > 2` this is
{name (scope := "TauCeti.Analysis.Sobolev.Local.Multiplication.Higher")}`TauCeti.MemWkpLoc.bilin_succ`;
the point here is the range $`p \le 2`. There $`f` and $`g` are still locally bounded, but their
weak derivatives of order $`j` with $`(k - j) p \le 2` need not be. Terms of the Leibniz rule in
which neither factor is locally bounded are controlled by the Sobolev embedding at every order and
Hölder's inequality with finite exponents; terms with a locally bounded factor may still use
$`L^\infty_{\mathrm{loc}}` bounds.

The algebra property is the diagonal case of a statement with three orders. If
$`f \in W^{a,p}_{\mathrm{loc}}`, $`g \in W^{b,p}_{\mathrm{loc}}`, $`c \le a`, $`c \le b` and
$`(a + b - c) p > 2`, then $`B(f, g) \in W^{c,p}_{\mathrm{loc}}`. The proof is by induction on $`c`.

* At $`c = 0`, the Sobolev embedding $`W^{a,p}_{\mathrm{loc}} \subset L^s_{\mathrm{loc}}` for
  $`1/p - 1/s \le a/2` and its analogue for $`g` give exponents $`s_f` and $`s_g` with
  $`1/s_f + 1/s_g = 1/p`, and Hölder's inequality puts $`B(f, g)` in $`L^p_{\mathrm{loc}}`. When
  $`ap > 2` the factor $`f` is locally bounded instead, and similarly for $`g`.
* For $`c + 1`, the weak Leibniz rule $`D B(f, g) = B(Df, g) + B(f, Dg)` holds with finite Hölder
  exponents chosen from the same embedding, and both terms are products with the same value of
  $`a + b - c` and one order less, for the bilinear maps {name}`ContinuousLinearMap.precompL` of
  $`B` over ℂ and {name}`ContinuousLinearMap.precompR` of $`B` over ℂ.

The Leibniz step needs $`p > 1`: at $`p = 1` a factor of order one has an integrable derivative
only, which pairs with no finite exponent of the other factor.

The local bounds that accompany these statements are in
{module -checked}`TauCeti.Analysis.Sobolev.Local.Multiplication.Bound.Supercritical`.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.memLpLoc_bilin_of_two_lt_add_mul`: $`B(f, g) \in L^p_{\mathrm{loc}}`
  for $`(a + b) p > 2`.
* {forward}`TauCeti.HasWeakFDerivOn.bilin_of_two_lt_add_mul` and
  {forward}`TauCeti.HasWeakFDerivOn.bilin_of_two_lt_mul`: the weak Leibniz rule
  $`D B(f, g) = B(Df, g) + B(f, Dg)` for $`f \in W^{a+1,p}_{\mathrm{loc}}` and
  $`g \in W^{b+1,p}_{\mathrm{loc}}` with $`(a + b + 1) p > 2`.
* {forward}`TauCeti.MemWkpLoc.bilin_of_two_lt_add_sub_mul`: $`B(f, g) \in W^{c,p}_{\mathrm{loc}}`
  for $`(a + b - c) p > 2`.
* {forward}`TauCeti.MemWkpLoc.bilin_of_two_lt_mul`,
  {forward}`TauCeti.MemWkpLoc.clm_apply_of_two_lt_mul` and
  {forward}`TauCeti.MemWkpLoc.compL_of_two_lt_mul`: the algebra property of
  $`W^{k,p}_{\mathrm{loc}}` for $`kp > 2`.
* {forward}`TauCeti.exists_holderTriple_of_two_lt_add_mul`: the Hölder exponents for products in
  which neither factor is locally bounded.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1.
* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, second edition, Theorem 4.39.
-/

public noncomputable section

open MeasureTheory TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Opens ℂ}

/-- The Sobolev embedding $`W^{m,p}_{\mathrm{loc}} \subset L^s_{\mathrm{loc}}` in terms of the
reciprocal $`t = 1/s`, which is how the exponents of products are chosen below. -/
private theorem MemWkpLoc.memLpLoc_inv_ofReal {p : ℝ≥0} {m : ℕ} {u : ℂ → F}
    (hu : MemWkpLoc p Ω m u) (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) (htp : t ≤ (p : ℝ)⁻¹)
    (hpt : (p : ℝ)⁻¹ ≤ t + m / 2) : MemLpLoc (ENNReal.ofReal t)⁻¹ Ω u := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le (by exact_mod_cast hp)
  lift t to ℝ≥0 using ht.le
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_inv ht0]
  refine hu.memLpLoc_of_inv_sub_inv_le_div_two hp ?_ ?_
  · rw [← NNReal.coe_le_coe, NNReal.coe_inv, ← inv_le_inv₀ (inv_pos.2 ht) hp0, inv_inv]
    exact htp
  · rw [NNReal.coe_inv, inv_inv]
    linarith

/-- The exponent {lean}`(ENNReal.ofReal t)⁻¹` is at least one when $`t \le 1`. -/
private theorem one_le_inv_ofReal {t : ℝ} (ht : t ≤ 1) : 1 ≤ (ENNReal.ofReal t)⁻¹ :=
  ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 ht)

/-- The exponent {lean}`(ENNReal.ofReal t)⁻¹` is finite when $`0 < t`. -/
private theorem inv_ofReal_ne_top {t : ℝ} (ht : 0 < t) : (ENNReal.ofReal t)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne'

/-- The Hölder condition for the exponents {lean}`(ENNReal.ofReal t)⁻¹` and
{lean}`(ENNReal.ofReal t')⁻¹`. -/
private theorem inv_inv_ofReal_add_le {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (h : t + t' ≤ 1) :
    (ENNReal.ofReal t)⁻¹⁻¹ + (ENNReal.ofReal t')⁻¹⁻¹ ≤ 1 := by
  rw [inv_inv, inv_inv, ← ENNReal.ofReal_add ht ht']
  exact ENNReal.ofReal_le_one.2 h

/-- Without local boundedness of a factor of order {lean}`m`, that is for $`m p \le 2`, the
reciprocal exponent satisfies $`m/2 \le 1/p`. -/
private theorem div_two_le_inv_of_not_two_lt_mul {p : ℝ≥0} (hp0 : (0 : ℝ) < p) {m : ℕ}
    (h : ¬ 2 < (m : ℝ≥0∞) * p) : (m : ℝ) / 2 ≤ (p : ℝ)⁻¹ := by
  have : (m : ℝ) * p ≤ 2 := by
    rw [not_lt] at h
    exact_mod_cast h
  rw [div_le_iff₀ two_pos, inv_mul_eq_div, le_div_iff₀ hp0]
  linarith

/-- *Hölder exponents for products without a bounded factor.* Let $`1 \le p`, and let {lean}`a` and
{lean}`b` be orders with $`a p \le 2`, $`b p \le 2` and $`(a + b) p > 2`. There are finite exponents
$`s, t \ge p` with $`1/s + 1/t = 1/p`, $`1/p - 1/s \le a/2` and $`1/p - 1/t \le b/2`. By the Sobolev
embedding, a factor in $`W^{a,p}_{\mathrm{loc}}` is then in $`L^s_{\mathrm{loc}}` and one in
$`W^{b,p}_{\mathrm{loc}}` in $`L^t_{\mathrm{loc}}`, and Hölder's inequality puts their product in
$`L^p_{\mathrm{loc}}`. -/
theorem exists_holderTriple_of_two_lt_add_mul {p : ℝ≥0} (hp : 1 ≤ p) {a b : ℕ}
    (ha : ¬ 2 < (a : ℝ≥0∞) * p) (hb : ¬ 2 < (b : ℝ≥0∞) * p)
    (hab : 2 < ((a + b : ℕ) : ℝ≥0) * p) :
    ∃ s t : ℝ≥0, p ≤ s ∧ p ≤ t ∧ (p : ℝ)⁻¹ - (s : ℝ)⁻¹ ≤ a / 2 ∧
      (p : ℝ)⁻¹ - (t : ℝ)⁻¹ ≤ b / 2 ∧ ENNReal.HolderTriple s t p := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le (by exact_mod_cast hp)
  have hxa := div_two_le_inv_of_not_two_lt_mul hp0 ha
  have hxb := div_two_le_inv_of_not_two_lt_mul hp0 hb
  -- Raise `1/p - a/2` and `1/p - b/2` by half the defect `ε = ((a + b)/2 - 1/p)/2 > 0`.
  set x : ℝ := (p : ℝ)⁻¹ with hx
  have hxab : 2 * x < a + b := by
    have : (2 : ℝ) < (a + b) * p := by exact_mod_cast hab
    rw [hx, ← div_eq_mul_inv, div_lt_iff₀ hp0]
    exact this
  set ε : ℝ := ((a + b) / 2 - x) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have htf : 0 < x - a / 2 + ε := by linarith
  have htg : 0 < x - b / 2 + ε := by linarith
  let s : ℝ≥0 := ⟨(x - a / 2 + ε)⁻¹, by positivity⟩
  let t : ℝ≥0 := ⟨(x - b / 2 + ε)⁻¹, by positivity⟩
  have hs : (s : ℝ)⁻¹ = x - a / 2 + ε := inv_inv _
  have ht : (t : ℝ)⁻¹ = x - b / 2 + ε := inv_inv _
  have hs0 : (0 : ℝ) < s := inv_pos.2 htf
  have ht0 : (0 : ℝ) < t := inv_pos.2 htg
  refine ⟨s, t, ?_, ?_, by rw [hs]; linarith, by rw [ht]; linarith, ⟨?_⟩⟩
  · rw [← NNReal.coe_le_coe, ← inv_le_inv₀ hs0 hp0, hs]
    linarith
  · rw [← NNReal.coe_le_coe, ← inv_le_inv₀ ht0 hp0, ht]
    linarith
  · -- `1/s + 1/t = 1/p`, checked in `ℝ`.
    rw [← ENNReal.coe_inv (by exact_mod_cast hs0.ne'),
      ← ENNReal.coe_inv (by exact_mod_cast ht0.ne'), ← ENNReal.coe_inv (by exact_mod_cast hp0.ne'),
      ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast
    rw [hs, ht]
    ring

/-- The reciprocal exponents for the Leibniz step. For $`0 < x < 1` there is
$`T : \mathbb{N} \to \mathbb{R}` with $`0 < T m \le x \le T m + m/2` for every $`m`, and
$`T m + T n \le 1` whenever $`2x < m + n`. With $`x = 1/p`, a factor of order $`m` then lies in
$`L^{1/T m}_{\mathrm{loc}}`, and Hölder's inequality applies to the pairs of orders in the Leibniz
rule. -/
private theorem exists_leibniz_inv_exponents {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ T : ℕ → ℝ, (∀ m, 0 < T m) ∧ (∀ m, T m ≤ x) ∧ (∀ m : ℕ, x ≤ T m + m / 2) ∧
      ∀ m n : ℕ, 2 * x < m + n → T m + T n ≤ 1 := by
  -- Take `T m = max (x - m/2) δ`, where the floor `δ > 0` keeps every exponent finite.
  set δ : ℝ := x * (1 - x) / 2 with hδ_def
  have hδ : 0 < δ := by
    rw [hδ_def]
    nlinarith
  have hδx : δ ≤ x := by
    rw [hδ_def]
    nlinarith
  have hxδ : x + δ ≤ 1 := by
    rw [hδ_def]
    nlinarith
  refine ⟨fun m => max (x - m / 2) δ, fun m => lt_max_of_lt_right hδ,
    fun m => max_le (by linarith [m.cast_nonneg (α := ℝ)]) hδx,
    fun m => by linarith [le_max_left (x - m / 2) δ], fun m n hmn => ?_⟩
  simp only [max_def]
  split_ifs <;> linarith

/-- *Products of local Sobolev maps in $`L^p`.* Let $`1 \le p` and let
$`f \in W^{a,p}_{\mathrm{loc}}(\Omega, F)` and $`g \in W^{b,p}_{\mathrm{loc}}(\Omega, G)` with
$`(a + b) p > 2`. Then $`B(f, g)` is in $`L^p_{\mathrm{loc}}(\Omega, H)`. -/
theorem MemWkpLoc.memLpLoc_bilin_of_two_lt_add_mul (B : F →L[ℝ] G →L[ℝ] H) {p : ℝ≥0}
    (hp : 1 ≤ p) {a b : ℕ} {f : ℂ → F} {g : ℂ → G} (hf : MemWkpLoc p Ω a f)
    (hg : MemWkpLoc p Ω b g) (hab : 2 < ((a + b : ℕ) : ℝ≥0) * p) :
    MemLpLoc p Ω (fun z => B (f z) (g z)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  -- Hölder's inequality on each compact set, for any exponents `s`, `t` with `1/s + 1/t = 1/p`.
  have holder {s t : ℝ≥0∞} [ENNReal.HolderTriple s t p] (hfs : MemLpLoc s Ω f)
      (hgt : MemLpLoc t Ω g) : MemLpLoc p Ω (fun z => B (f z) (g z)) :=
    memLpLoc_iff.2 fun K hKΩ hK => B.memLp_of_bilin (p : ℝ≥0∞)
      (memLpLoc_iff.1 hfs K hKΩ hK) (memLpLoc_iff.1 hgt K hKΩ hK)
  -- If one factor is locally bounded, Hölder's inequality with `L^∞` suffices.
  by_cases ha : 2 < (a : ℝ≥0∞) * p
  · exact holder (hf.memLpLoc_top_of_two_lt_mul hp1 ha) hg.memLpLoc
  by_cases hb : 2 < (b : ℝ≥0∞) * p
  · exact holder hf.memLpLoc (hg.memLpLoc_top_of_two_lt_mul hp1 hb)
  -- Otherwise the Sobolev embedding gives finite Hölder exponents for both factors.
  obtain ⟨s, t, hps, hpt, hs, ht, hst⟩ := exists_holderTriple_of_two_lt_add_mul hp ha hb hab
  exact holder (hf.memLpLoc_of_inv_sub_inv_le_div_two hp hps hs)
    (hg.memLpLoc_of_inv_sub_inv_le_div_two hp hpt ht)

/-- *The weak Leibniz rule for $`kp > 2`, with two orders.* Let $`1 < p`, let
$`f \in W^{a+1,p}_{\mathrm{loc}}(\Omega, F)` and $`g \in W^{b+1,p}_{\mathrm{loc}}(\Omega, G)` have
weak derivatives {lean}`Df` and {lean}`Dg` on {lean}`Ω`, and let $`(a + b + 1) p > 2`. Then
$`B(Df, g) + B(f, Dg)` is a weak derivative of $`B(f, g)` on {lean}`Ω`. For $`p \le 2` the factors
and their derivatives need not be locally bounded, and the products are integrable by the Sobolev
embedding of each factor and Hölder's inequality. -/
theorem HasWeakFDerivOn.bilin_of_two_lt_add_mul [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H)
    {p : ℝ≥0} (hp : 1 < p) {a b : ℕ} {f : ℂ → F} {g : ℂ → G} {Df : ℂ → ℂ →L[ℝ] F}
    {Dg : ℂ → ℂ →L[ℝ] G}
    (hDf : HasWeakFDerivOn volume Ω f Df) (hDg : HasWeakFDerivOn volume Ω g Dg)
    (hf : MemWkpLoc p Ω (a + 1) f) (hg : MemWkpLoc p Ω (b + 1) g)
    (hab : 2 < ((a + b + 1 : ℕ) : ℝ≥0) * p) :
    HasWeakFDerivOn volume Ω (fun z => B (f z) (g z))
      (fun z => B.precompL ℂ (Df z) (g z) + B.precompR ℂ (f z) (Dg z)) := by
  have hDfa := hf.memWkpLoc_of_hasWeakFDerivOn hDf
  have hDgb := hg.memWkpLoc_of_hasWeakFDerivOn hDg
  -- A factor of order `m` is placed in `L^{1/T m}_loc`, for the exponents `T` of
  -- `exists_leibniz_inv_exponents` at `x = 1/p`.
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans (by exact_mod_cast hp)
  set x : ℝ := (p : ℝ)⁻¹ with hx
  have hx0 : 0 < x := inv_pos.2 hp0
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have hxab : 2 * x < a + b + 1 := by
    have : (2 : ℝ) < ((a + b + 1 : ℕ) : ℝ) * p := by exact_mod_cast hab
    push_cast at this
    rw [hx, ← div_eq_mul_inv, div_lt_iff₀ hp0]
    exact this
  obtain ⟨T, hT0, hTx, hxT, hsum⟩ := exists_leibniz_inv_exponents hx0 hx1
  -- These local `Fact` instances supply the `[Fact (1 ≤ _)]` arguments of
  -- `HasWeakFDerivOn.bilin_of_memLp` below.
  have hP (m : ℕ) : Fact (1 ≤ (ENNReal.ofReal (T m))⁻¹) :=
    ⟨one_le_inv_ofReal ((hTx m).trans hx1.le)⟩
  have hfP := hf.memLpLoc_inv_ofReal hp.le (hT0 _) (hTx _) (hxT _)
  have hDfP := hDfa.memLpLoc_inv_ofReal hp.le (hT0 _) (hTx _) (hxT _)
  have hgP := hg.memLpLoc_inv_ofReal hp.le (hT0 _) (hTx _) (hxT _)
  have hDgP := hDgb.memLpLoc_inv_ofReal hp.le (hT0 _) (hTx _) (hxT _)
  exact hDf.bilin_of_memLp B (inv_ofReal_ne_top (hT0 _)) (inv_ofReal_ne_top (hT0 _))
    (inv_ofReal_ne_top (hT0 _)) (inv_ofReal_ne_top (hT0 _))
    (inv_inv_ofReal_add_le (hT0 _).le (hT0 _).le (hsum (a + 1) (b + 1) (by push_cast; linarith)))
    (inv_inv_ofReal_add_le (hT0 _).le (hT0 _).le (hsum a (b + 1) (by push_cast; linarith)))
    (inv_inv_ofReal_add_le (hT0 _).le (hT0 _).le (hsum (a + 1) b (by push_cast; linarith)))
    hDg (fun K hK hKΩ => memLpLoc_iff.1 hfP K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hDfP K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hgP K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hDgP K hKΩ hK)

/-- *The weak Leibniz rule for $`kp > 2`.* Let $`1 < p` and $`(k + 1) p > 2`, and let
$`f \in W^{k+1,p}_{\mathrm{loc}}(\Omega, F)` and $`g \in W^{k+1,p}_{\mathrm{loc}}(\Omega, G)` have
weak derivatives {lean}`Df` and {lean}`Dg` on {lean}`Ω`. Then $`B(Df, g) + B(f, Dg)` is a weak
derivative of $`B(f, g)` on {lean}`Ω`.
-/
theorem HasWeakFDerivOn.bilin_of_two_lt_mul [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H)
    {p : ℝ≥0} (hp : 1 < p) {k : ℕ} {f : ℂ → F} {g : ℂ → G} {Df : ℂ → ℂ →L[ℝ] F} {Dg : ℂ → ℂ →L[ℝ] G}
    (hDf : HasWeakFDerivOn volume Ω f Df) (hDg : HasWeakFDerivOn volume Ω g Dg)
    (hf : MemWkpLoc p Ω (k + 1) f) (hg : MemWkpLoc p Ω (k + 1) g)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0) * p) :
    HasWeakFDerivOn volume Ω (fun z => B (f z) (g z))
      (fun z => B.precompL ℂ (Df z) (g z) + B.precompR ℂ (f z) (Dg z)) :=
  hDf.bilin_of_two_lt_add_mul B hp hDg hf hg
    (hkp.trans_le (mul_le_mul_left (Nat.cast_le.2 (by omega)) _))

/-- *Products of local Sobolev maps with three orders.* Let $`1 < p`, let
$`f \in W^{a,p}_{\mathrm{loc}}(\Omega, F)` and $`g \in W^{b,p}_{\mathrm{loc}}(\Omega, G)`, and let
$`c \le a`, $`c \le b` with $`(a + b - c) p > 2`. Then $`B(f, g)` is in
$`W^{c,p}_{\mathrm{loc}}(\Omega, H)`. -/
theorem MemWkpLoc.bilin_of_two_lt_add_sub_mul [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H)
    {p : ℝ≥0} (hp : 1 < p) {a b c : ℕ} {f : ℂ → F} {g : ℂ → G} (hf : MemWkpLoc p Ω a f)
    (hg : MemWkpLoc p Ω b g) (hca : c ≤ a) (hcb : c ≤ b)
    (habc : 2 < ((a + b - c : ℕ) : ℝ≥0) * p) :
    MemWkpLoc p Ω c (fun z => B (f z) (g z)) := by
  induction c generalizing F G H a b with
  | zero => exact memWkpLoc_zero_iff.2 (hf.memLpLoc_bilin_of_two_lt_add_mul B hp.le hg habc)
  | succ c ih =>
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨Df, hDf, hDfa⟩ := hf.exists_weakFDeriv_of_isOpen
    obtain ⟨Dg, hDg, hDgb⟩ := hg.exists_weakFDeriv_of_isOpen
    have hD := hDf.bilin_of_two_lt_add_mul B hp hDg hf hg
      (habc.trans_le (mul_le_mul_left (Nat.cast_le.2 (by omega)) _))
    -- Both terms of the Leibniz rule keep the value of `a + b - c` and lose one order.
    have habc' : a + (b + 1) - c = a + 1 + (b + 1) - (c + 1) := by omega
    have habc'' : a + 1 + b - c = a + 1 + (b + 1) - (c + 1) := by omega
    refine memWkpLoc_succ_iff_of_isOpen.2 ⟨(hf.memLpLoc_bilin_of_two_lt_add_mul B hp.le hg
      (habc.trans_le (mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le _ _)) _))), _, hD, ?_⟩
    exact (ih (B.precompL ℂ) hDfa hg (by omega) (by omega) (by rwa [habc'])).add
      (ih (B.precompR ℂ) hf hDgb (by omega) (by omega) (by rwa [habc'']))

/-- *The algebra property for $`kp > 2`.* Let $`1 < p` and $`k p > 2`. For
$`f \in W^{k,p}_{\mathrm{loc}}(\Omega, F)` and $`g \in W^{k,p}_{\mathrm{loc}}(\Omega, G)`, the
product $`B(f, g)` is in $`W^{k,p}_{\mathrm{loc}}(\Omega, H)`. This includes $`p \le 2` for
$`k \ge 2`. -/
theorem MemWkpLoc.bilin_of_two_lt_mul [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H) {p : ℝ≥0}
    (hp : 1 < p) {k : ℕ} (hkp : 2 < (k : ℝ≥0) * p) {f : ℂ → F} {g : ℂ → G}
    (hf : MemWkpLoc p Ω k f) (hg : MemWkpLoc p Ω k g) :
    MemWkpLoc p Ω k (fun z => B (f z) (g z)) :=
  hf.bilin_of_two_lt_add_sub_mul B hp hg le_rfl le_rfl (by rwa [Nat.add_sub_cancel])

/-- *Coefficient fields acting on local Sobolev maps for $`kp > 2`.* Let $`1 < p` and $`k p > 2`. A
coefficient field $`A \in W^{k,p}_{\mathrm{loc}}` on $`\Omega` with values in continuous
$`\mathbb{R}`-linear maps from $`F` to $`G` applied to $`u \in W^{k,p}_{\mathrm{loc}}(\Omega; F)`
gives $`z \mapsto A(z)(u(z)) \in W^{k,p}_{\mathrm{loc}}(\Omega; G)`. -/
theorem MemWkpLoc.clm_apply_of_two_lt_mul {p : ℝ≥0} (hp : 1 < p) {k : ℕ}
    (hkp : 2 < (k : ℝ≥0) * p) {A : ℂ → F →L[ℝ] G} {u : ℂ → F} (hA : MemWkpLoc p Ω k A)
    (hu : MemWkpLoc p Ω k u) : MemWkpLoc p Ω k (fun z => A z (u z)) :=
  hA.bilin_of_two_lt_mul (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hp hkp hu

/-- *Composition of local Sobolev fields of linear maps for $`kp > 2`.* Let $`1 < p` and $`k p > 2`.
If $`A \in W^{k,p}_{\mathrm{loc}}` on $`\Omega` with values in continuous $`\mathbb{R}`-linear maps
from $`G` to $`H` and $`C \in W^{k,p}_{\mathrm{loc}}` on $`\Omega` with values in continuous
$`\mathbb{R}`-linear maps from $`F` to $`G`, then $`z \mapsto A(z) \circ C(z)` in
$`W^{k,p}_{\mathrm{loc}}` on $`\Omega` with values in continuous $`\mathbb{R}`-linear maps from $`F`
to $`H`. -/
theorem MemWkpLoc.compL_of_two_lt_mul [FiniteDimensional ℝ H] {p : ℝ≥0} (hp : 1 < p) {k : ℕ}
    (hkp : 2 < (k : ℝ≥0) * p) {A : ℂ → G →L[ℝ] H} {C : ℂ → F →L[ℝ] G}
    (hA : MemWkpLoc p Ω k A) (hC : MemWkpLoc p Ω k C) :
    MemWkpLoc p Ω k (fun z => (A z).comp (C z)) :=
  hA.bilin_of_two_lt_mul (ContinuousLinearMap.compL ℝ F G H) hp hkp hC

/-- The check at `p = 4/3` and `k = 2`: here `kp = 8/3 > 2` while `p < 2`, outside the range
`p > 2` of `TauCeti.MemWkpLoc.bilin_succ`, and `W^{2,4/3}_loc` is an algebra. -/
example [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H) {f : ℂ → F} {g : ℂ → G}
    (hf : MemWkpLoc (4 / 3 : ℝ≥0) Ω 2 f) (hg : MemWkpLoc (4 / 3 : ℝ≥0) Ω 2 g) :
    MemWkpLoc (4 / 3 : ℝ≥0) Ω 2 (fun z => B (f z) (g z)) :=
  hf.bilin_of_two_lt_mul B (by norm_num) (by norm_num) hg

end TauCeti
