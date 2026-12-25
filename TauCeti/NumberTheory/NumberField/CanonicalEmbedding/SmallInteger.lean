/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic integers of prescribed size at the infinite places

Let $`K` be a number field of degree $`d` and discriminant $`D_K`. Minkowski's convex body theorem,
applied to the lattice $`\mathcal{O} K` and the box of the mixed space cut out by $`\|x w\| < f w`,
produces a nonzero algebraic integer $`a` with $`w(a) < f(w)` at every infinite place $`w` as soon
as the volume $`\prod_w f(w)^{\operatorname{mult}(w)}` of the box, up to the factor
$`\operatorname{convexBodyLTFactor}(K)`, exceeds the Minkowski bound of $`\mathcal{O} K`. This file
fixes the explicit threshold {forward}`TauCeti.NumberField.unitConst` $`K = 2^d \cdot \sqrt{|D_K|}`,
which is at least that bound. A box with
$`\operatorname{unitConst}(K) \le \prod_w f(w)^{\operatorname{mult}(w)}` therefore suffices: the
strict inequality that Minkowski's theorem needs comes from
$`2 \le \operatorname{convexBodyLTFactor}(K)`.

The balanced form moves size from all infinite places to one. Given an infinite place $`w_0` and a
positive real $`t`, it produces a nonzero algebraic integer $`a` with $`w a \cdot t` bounded at
every $`w \ne w_0` and $`w_0 a \cdot t` bounded by a constant times
$`t^{d / \operatorname{mult}(w_0)}`. Multiplying a vector by $`a` therefore turns a bound $`t` at
every infinite place into a bound at $`w_0` alone, while keeping the vector in every
$`\mathcal{O} K`-module it belonged to. This is how Evertse and Schlickewei concentrate the
successive minima of a parallelepiped at one infinite place.

## Main results

* {forward}`TauCeti.NumberField.unitConst`: the threshold $`2^d \cdot \sqrt{|}D_K|`, with
  $`2 \le \operatorname{unitConst}(K)` and
  {forward_lean (ns := TauCeti.NumberField)}`unitConst ℚ = 2`.
* {forward}`TauCeti.NumberField.minkowskiBound_one_le_ofReal_unitConst`: the Minkowski bound of
  $`\mathcal{O} K` is at most {forward}`TauCeti.NumberField.unitConst` $`K`.
* {forward}`TauCeti.NumberField.exists_ne_zero_forall_infinitePlace_lt`: if $`f \ge 0` and
  $`\operatorname{unitConst}(K) \le \prod_w f(w)^{\operatorname{mult}(w)}`, some nonzero
  $`a : \mathcal{O} K` has $`w(a) < f(w)` at every infinite place $`w`.
* {forward}`TauCeti.NumberField.exists_ne_zero_forall_infinitePlace_mul_le`: the balanced form at
  one infinite place $`w_0`.

## References

* J.-H. Evertse and H. P. Schlickewei, _A quantitative version of the absolute subspace theorem_,
  J. reine angew. Math. 548 (2002), 21–127, §9.
* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press (2006),
  Appendix C.2.
-/

public section

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- *The Minkowski threshold for one algebraic integer*: $`2^{[K : \mathbb{Q}]} \cdot \sqrt{|D_K|}`.
A box of the mixed space whose nonnegative radii $`f(w)` have
$`\prod_w f(w)^{\operatorname{mult}(w)}` at least this value holds a nonzero algebraic integer
({forward}`TauCeti.NumberField.exists_ne_zero_forall_infinitePlace_lt`). -/
noncomputable def unitConst : ℝ :=
  2 ^ finrank ℚ K * √|(discr K : ℝ)|

/-- {lean}`unitConst K` unfolded. -/
theorem unitConst_def : unitConst K = 2 ^ finrank ℚ K * √|(discr K : ℝ)| := (rfl)

/-- {lean}`unitConst K` is positive, since the discriminant of a number field is nonzero. -/
theorem unitConst_pos : 0 < unitConst K := by
  have : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  rw [unitConst_def]
  positivity

/-- {lean}`unitConst K` is at least $`2`, since $`[K : \mathbb{Q}] \ge 1` and $`|D_K| \ge 1`. -/
theorem two_le_unitConst : 2 ≤ unitConst K := by
  have hd : 2 ≤ (2 : ℝ) ^ finrank ℚ K := le_self_pow₀ one_le_two finrank_pos.ne'
  have hD : 1 ≤ √|(discr K : ℝ)| :=
    Real.one_le_sqrt.2 (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  rw [unitConst_def]
  nlinarith

/-- {lean}`unitConst K` is at least $`1`. -/
theorem one_le_unitConst : 1 ≤ unitConst K :=
  one_le_two.trans (two_le_unitConst K)

/-- The threshold of $`\mathbb{Q}` is $`2`, since $`[\mathbb{Q} : \mathbb{Q}] = 1` and
$`D_{\mathbb{Q}} = 1`. -/
@[simp]
theorem unitConst_rat : unitConst ℚ = 2 := by
  simp [unitConst_def]

/-- The Minkowski bound of {lean}`𝓞 K` is at most {lean}`unitConst K`. -/
theorem minkowskiBound_one_le_ofReal_unitConst :
    minkowskiBound K ↑1 ≤ ENNReal.ofReal (unitConst K) := by
  classical
  -- The Minkowski bound is `2⁻¹ ^ r₂ · √|D_K| · 2 ^ d`, and `2⁻¹ ^ r₂ ≤ 1`.
  have hmb : minkowskiBound K ↑1 =
      (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
    simp
  have hu : ENNReal.ofReal (unitConst K) = NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K := by
    rw [unitConst_def, mul_comm, ENNReal.ofReal_mul (by positivity)]
    simp [← Int.norm_eq_abs, ← coe_nnNorm, ← Real.coe_sqrt]
  rw [hmb, hu, mul_assoc]
  exact mul_le_of_le_one_left bot_le (pow_le_one₀ bot_le (ENNReal.inv_le_one.2 one_le_two))

variable {K}

/-- *Minkowski's theorem for one algebraic integer*: if the radii $`f w \ge 0` at the infinite
places have {lean}`unitConst K ≤ ∏ w, f w ^ mult w`, some nonzero algebraic integer $`a` has
$`w(a) < f(w)` at every infinite place $`w`. -/
theorem exists_ne_zero_forall_infinitePlace_lt {f : InfinitePlace K → ℝ} (hf : ∀ w, 0 ≤ f w)
    (h : unitConst K ≤ ∏ w, f w ^ mult w) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ w : InfinitePlace K, w (a : K) < f w := by
  classical
  let g : InfinitePlace K → ℝ≥0 := fun w ↦ (f w).toNNReal
  have hprod : ENNReal.ofReal (unitConst K) ≤ ((∏ w, g w ^ mult w : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    simp only [g, NNReal.coe_prod, NNReal.coe_pow, Real.coe_toNNReal _ (hf _)]
  have hfin : ENNReal.ofReal (unitConst K) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hne : ENNReal.ofReal (unitConst K) ≠ 0 := by
    simpa using unitConst_pos K
  obtain ⟨a, ha, hlt⟩ := exists_ne_zero_mem_ringOfIntegers_lt K (f := g) <| by
    rw [convexBodyLT_volume]
    calc minkowskiBound K ↑1 ≤ ENNReal.ofReal (unitConst K) :=
          minkowskiBound_one_le_ofReal_unitConst K
      _ < 2 * ENNReal.ofReal (unitConst K) := by
        rw [two_mul]
        exact ENNReal.lt_add_right hfin hne
      _ ≤ (convexBodyLTFactor K : ℝ≥0∞) * ((∏ w, g w ^ mult w : ℝ≥0) : ℝ≥0∞) := by
        gcongr
        exact_mod_cast two_le_convexBodyLTFactor K
  exact ⟨a, ha, fun w ↦ (hlt w).trans_eq (Real.coe_toNNReal _ (hf w))⟩

/-- *Balancing one algebraic integer at an infinite place* (after Evertse–Schlickewei 2002, §9): for
an infinite place {lean}`w₀` and $`t > 0` there is a nonzero algebraic integer $`a` with
$`w a \cdot t \le C` at every infinite place $`w \ne w_0` and
$`w_0(a) \cdot t \le C \cdot t^{d / \operatorname{mult}(w_0)}`, where $`d = [K : \mathbb{Q}]` and
$`C = \operatorname{unitConst}(K)^{1 / d}`. -/
theorem exists_ne_zero_forall_infinitePlace_mul_le (w₀ : InfinitePlace K) {t : ℝ} (ht : 0 < t) :
    ∃ a : 𝓞 K, a ≠ 0 ∧
      (∀ w : InfinitePlace K, w ≠ w₀ →
        w (a : K) * t ≤ unitConst K ^ ((finrank ℚ K : ℝ)⁻¹)) ∧
      w₀ (a : K) * t ≤
        unitConst K ^ ((finrank ℚ K : ℝ)⁻¹) * t ^ ((finrank ℚ K : ℝ) / mult w₀) := by
  classical
  set d := finrank ℚ K
  set C := unitConst K ^ ((d : ℝ)⁻¹)
  have hC : 0 < C := Real.rpow_pos_of_pos (unitConst_pos K) _
  have hm : (mult w₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 mult_ne_zero
  -- The exponent of `t` at each place: `d / mult w₀ - 1` at `w₀` and `-1` elsewhere. Its sum
  -- weighted by the multiplicities vanishes, so the box has volume `C ^ d = unitConst K`.
  set e : InfinitePlace K → ℝ := fun w ↦ (if w = w₀ then (d : ℝ) / mult w₀ else 0) - 1
  have he : ∑ w, (mult w : ℝ) * e w = 0 := by
    simp only [e, mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_div_cancel₀ _ hm, ← Nat.cast_sum, sum_mult_eq, sub_self]
  have hvol : ∏ w, (C * t ^ e w) ^ mult w = unitConst K :=
    calc ∏ w, (C * t ^ e w) ^ mult w = ∏ w, C ^ mult w * t ^ ((mult w : ℝ) * e w) :=
          Finset.prod_congr rfl fun w _ ↦ by
            rw [mul_pow, ← Real.rpow_mul_natCast ht.le, mul_comm (e w)]
      _ = C ^ d * t ^ ∑ w, (mult w : ℝ) * e w := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq,
            Real.rpow_sum_of_pos ht]
      _ = unitConst K := by
          rw [he, Real.rpow_zero, mul_one,
            Real.rpow_inv_natCast_pow (unitConst_pos K).le finrank_pos.ne']
  obtain ⟨a, ha, hlt⟩ := exists_ne_zero_forall_infinitePlace_lt (f := fun w ↦ C * t ^ e w)
    (fun w ↦ by positivity) hvol.ge
  have hbound (w : InfinitePlace K) : w (a : K) * t ≤ C * t ^ (e w + 1) := by
    rw [Real.rpow_add ht, Real.rpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlt w).le ht.le
  refine ⟨a, ha, fun w hw ↦ ?_, ?_⟩
  · simpa [e, hw] using hbound w
  · simpa [e] using hbound w₀

end TauCeti.NumberField
