/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Sobolev.Wkp.BilinOfAeMul
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication in $`W^{k,\infty}(\Omega)`

For every open set $`\Omega` of a finite-dimensional real inner product space and every order $`k`,
the Sobolev space $`W^{k,\infty}(\Omega)` is closed under pointwise multiplication, and
multiplication is a bounded bilinear map
$`W^{k,\infty}(\Omega) \times W^{k,\infty}(\Omega) \to W^{k,\infty}(\Omega)`
({forward}`TauCeti.Wkp.mulTopL`). This is the endpoint $`p = \infty` of the algebra property of
$`W^{k,p}` for $`k > n / p`: at $`p = \infty` the condition holds at every order, including
$`k = 0`, where the space is $`L^{\infty}(\Omega)`. Neither boundedness nor boundary regularity of
$`\Omega` is assumed.

More generally, multiplication by an element of $`W^{k,\infty}(\Omega)` preserves $`W^{k,p}(\Omega)`
for every $`1 \le p \le \infty` ({forward}`TauCeti.Wkp.exists_value_ae_eq_mul_top`). This is how
coefficients with $`k` bounded weak derivatives act on Sobolev functions of order $`k`, as the
lower-order coefficients of an elliptic equation do in the interior regularity bootstrap.

A positive-order element of $`W^{k,\infty}(\Omega)` has a representative that is locally Lipschitz
on $`\Omega`, the precise representative of its first-order part
({name}`TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`), whose classical directional
derivatives are almost everywhere its weak ones
({name}`TauCeti.W1p.lineDeriv_preciseRepresentative_ae_eq`). The Leibniz rule with a locally
Lipschitz factor ({name}`TauCeti.HasWeakLineDerivOn.locallyLipschitzOn_smul`) then gives the weak
Leibniz rule $`\partial_v(u w) = (\partial_v u) w + u (\partial_v w)`
({forward}`TauCeti.Wkp.hasWeakLineDerivOn_value_mul_top`), where the other factor $`u` may lie in
any $`W^{k+1,p}(\Omega)`. Higher orders follow by induction, describing $`W^{k+1,p}` by first
derivatives ({name}`TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn`): both terms of the
Leibniz rule are products of an element of $`W^{k,p}` and an element of $`W^{k,\infty}`. The factor
in $`W^{k,\infty}` is bounded, so Hölder's inequality with the exponents $`p` and $`\infty` keeps
every product in $`L^p`, and no interpolation inequality is needed. Boundedness of the bilinear map
comes from the closed graph theorem, through the shared construction
{name}`TauCeti.Wkp.bilinOfAeMul`.

The closed graph theorem gives no control of the constant. The same induction does: in dimension
$`n`, the Sobolev seminorms of the product satisfy the *Leibniz estimate*

$`|u w|_{j,p} \le n^j \sum_{i \le j} \binom{j}{i} |w|_{i,\infty} |u|_{j-i,p}`

({forward}`TauCeti.Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul`), with a constant
independent of $`\Omega` and every term of total order $`j`. This is the form in which a coefficient
with bounded derivatives multiplies a Sobolev function in estimates that must be invariant under
dilations, such as interior regularity estimates on balls whose constants depend only on
dimensionless combinations of the coefficient bounds and the radius.

The same induction controls division by a factor bounded below: if $`w \ge \lambda > 0` and
$`z = v w`, then the seminorms of $`v` are bounded by those of $`z` divided by $`\lambda`, with a
constant depending only on the dimension, the order and a bound for $`|w|_{i,\infty} / \lambda`
({forward}`TauCeti.Wkp.exists_forall_seminorm_le_of_value_ae_eq_mul_of_le`). Each derivative
$`\partial_i v` is the quotient of $`\partial_i z - v \partial_i w` by $`w`, one order lower.

## Main declarations

* {forward}`TauCeti.Wkp.hasWeakLineDerivOn_value_mul_top`: the weak Leibniz rule for the product of
  a positive-order element of $`W^{k,p}(\Omega)` and one of $`W^{k,\infty}(\Omega)`, possibly of
  different orders.
* {forward}`TauCeti.Wkp.exists_value_ae_eq_mul_top`: the product of an element of $`W^{k,p}(\Omega)`
  and one of $`W^{k,\infty}(\Omega)` lies in $`W^{k,p}(\Omega)`; for $`p = \infty`,
  $`W^{k,\infty}(\Omega)` is closed under multiplication.
* {forward}`TauCeti.Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul`: the Leibniz estimate
  for the seminorms of such a product, and {forward}`TauCeti.Wkp.seminorm_le_of_value_ae_eq_mul`,
  its form for constant bounds.
* {forward}`TauCeti.Wkp.exists_forall_seminorm_le_of_value_ae_eq_mul_of_le`: the seminorm estimate
  for division by a factor bounded below.
* {forward}`TauCeti.Wkp.mulTopL`: multiplication on $`W^{k,\infty}(\Omega)` as a bounded bilinear
  map, characterized by {forward}`TauCeti.Wkp.value_mulTopL_ae` and
  {forward}`TauCeti.Wkp.eq_mulTopL_iff`.
* {forward}`TauCeti.Wkp.mulTopL_comm`, {forward}`TauCeti.Wkp.mulTopL_assoc`: the product is
  commutative and associative.
* {forward}`TauCeti.Wkp.lowerOrder_mulTopL`: it commutes with forgetting the highest derivative.
* {forward}`TauCeti.Wkp.lineDerivL_mulTopL`: the Leibniz rule for the bundled product.

## References

* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 4.39.
* L. C. Evans, R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, revised ed.,
  §4.2.3 (Lipschitz functions and $`W^{1,\infty}`).

The induction on the order is adapted from Tau Ceti contribution
[#1135](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1135),
_multiplication in $`W^{k,p}(\mathbb{R}^n)` for $`p > n` at every order_.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti

/-- The sums of the Leibniz estimate with constant bounds: for $`l \le k`, $`n, Y \ge 0` and any
{lean}`j`, $`n^{l+j} \sum_{s \le l} \binom{l}{s} X Y \le (n+1)^{k+j} 2^k |X| Y`. -/
theorem pow_mul_sum_choose_mul_le {n X Y : ℝ} (hn : 0 ≤ n) (hY : 0 ≤ Y) {j l k : ℕ}
    (hl : l ≤ k) :
    n ^ (l + j) * ∑ s ∈ Finset.range (l + 1), (l.choose s : ℝ) * X * Y ≤
      (n + 1) ^ (k + j) * 2 ^ k * |X| * Y := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpow : n ^ (l + j) * 2 ^ l ≤ (n + 1) ^ (k + j) * 2 ^ k :=
    mul_le_mul ((pow_le_pow_left₀ hn (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))) (pow_le_pow_right₀ one_le_two hl)
      (by positivity) (by positivity)
  calc n ^ (l + j) * (2 ^ l * X * Y) = n ^ (l + j) * 2 ^ l * X * Y := by ring
    _ ≤ n ^ (l + j) * 2 ^ l * |X| * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self X) (by positivity)) hY
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (abs_nonneg X)) hY

namespace Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The weak Leibniz rule -/

/-- *The weak Leibniz rule with a factor in $`W^{k,\infty}(\Omega)`.* The product of
$`u \in W^{i+1,p}(\Omega)` and $`w \in W^{m+1,\infty}(\Omega)` has, in every direction {lean}`v`,
the weak derivative $`(\partial_v u) w + u (\partial_v w)`. -/
theorem hasWeakLineDerivOn_value_mul_top {i m : ℕ} (u : Wkp mu Omega p (i + 1))
    (w : Wkp mu Omega ∞ (m + 1)) (v : E) :
    HasWeakLineDerivOn mu Omega (fun x => value (i + 1) u x * value (m + 1) w x)
      (fun x => value i (lineDerivL v i u) x * value (m + 1) w x +
        value (i + 1) u x * value m (lineDerivL v m w) x) v := by
  -- The precise representative `ψ` of `w` is locally Lipschitz, equal to `w` almost everywhere,
  -- and its classical directional derivative is almost everywhere `∂ᵥw`.
  have hll := W1p.locallyLipschitzOn_preciseRepresentative (firstOrder m w)
  have hψ := W1p.ae_eq_preciseRepresentative (firstOrder m w)
  have hdψ := W1p.lineDeriv_preciseRepresentative_ae_eq (firstOrder m w) v
  have hgrad := ((W1p.hasWeakFDerivOn (firstOrder m w)).hasWeakLineDerivOn v).ae_eq
    (by simpa only [value_firstOrder] using hasWeakLineDerivOn_lineDerivL v m w)
  rw [value_firstOrder] at hll hψ hdψ
  refine (((hasWeakLineDerivOn_lineDerivL v i u).locallyLipschitzOn_smul hll).congr_ae
    ?_).congr_ae_deriv ?_
  · filter_upwards [hψ] with x hx
    rw [smul_eq_mul, ← hx, mul_comm]
  · filter_upwards [hψ, hdψ, hgrad] with x hx hdx hgx
    rw [smul_eq_mul, smul_eq_mul, ← hx, hdx, ← innerSL_apply_apply ℝ, hgx]
    ring

/-- The weak Leibniz rule with the two products on the right represented by elements {lean}`z₁` and
{lean}`z₂` of $`W^{k,p}(\Omega)`. -/
private theorem hasWeakLineDerivOn_value_mul_top_of_value_ae_eq {k : ℕ}
    (u : Wkp mu Omega p (k + 1)) (w : Wkp mu Omega ∞ (k + 1)) (v : E) {z₁ z₂ : Wkp mu Omega p k}
    (hz₁ : (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lineDerivL v k u) x * value k (lowerOrder k w) x)
    (hz₂ : (value k z₂ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lowerOrder k u) x * value k (lineDerivL v k w) x) :
    HasWeakLineDerivOn mu Omega (fun x => value (k + 1) u x * value (k + 1) w x)
      (value k (z₁ + z₂)) v := by
  refine (hasWeakLineDerivOn_value_mul_top u w v).congr_ae_deriv ?_
  filter_upwards [hz₁, hz₂, value_add_ae k z₁ z₂] with x h₁ h₂ h₃
  rw [h₃, Pi.add_apply, h₁, h₂, ← value_succ, ← value_succ]

/-! ### Products of every order -/

/-- The pointwise product of an $`L^p` value and an $`L^{\infty}` value is in $`L^p`. -/
private theorem memLp_value_mul_top {i m : ℕ} (u : Wkp mu Omega p i) (w : Wkp mu Omega ∞ m) :
    MemLp (fun x => value i u x * value m w x) p (mu.restrict Omega) :=
  (Lp.memLp (value i u)).mul (Lp.memLp (value m w))

/-- *Multiplication by $`W^{k,\infty}(\Omega)` preserves $`W^{k,p}(\Omega)`.* For
$`u \in W^{k,p}(\Omega)` and $`w \in W^{k,\infty}(\Omega)` some element of $`W^{k,p}(\Omega)` has
value $`u w` almost everywhere on $`\Omega`. For $`p = \infty` this says that
$`W^{k,\infty}(\Omega)` is closed under multiplication. -/
theorem exists_value_ae_eq_mul_top : ∀ (k : ℕ) (u : Wkp mu Omega p k) (w : Wkp mu Omega ∞ k),
    ∃ z : Wkp mu Omega p k,
      (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x
  | 0, u, w => ⟨(memLp_value_mul_top u w).toLp _, by
      rw [value_zero]
      exact (memLp_value_mul_top u w).coeFn_toLp⟩
  | k + 1, u, w => by
    -- By the Leibniz rule each directional derivative of `u w` is a sum of two products of
    -- an element of `W^{k,p}(Ω)` and one of `W^{k,∞}(Ω)`, which lie in `W^{k,p}(Ω)` by induction.
    have hd : ∀ v : E, ∃ d : Wkp mu Omega p k, HasWeakLineDerivOn mu Omega
        (fun x => value (k + 1) u x * value (k + 1) w x) (value k d) v := by
      intro v
      obtain ⟨z₁, hz₁⟩ := exists_value_ae_eq_mul_top k (lineDerivL v k u) (lowerOrder k w)
      obtain ⟨z₂, hz₂⟩ := exists_value_ae_eq_mul_top k (lowerOrder k u) (lineDerivL v k w)
      exact ⟨z₁ + z₂, hasWeakLineDerivOn_value_mul_top_of_value_ae_eq u w v hz₁ hz₂⟩
    choose d hd using hd
    exact exists_value_ae_eq_of_forall_hasWeakLineDerivOn k (memLp_value_mul_top u w) d hd

/-! ### The Leibniz estimate -/

/-- Hölder's inequality with the exponents $`\infty` and {lean}`p` for the values of a product. -/
private theorem norm_value_le_of_value_ae_eq_mul {i m l : ℕ} {u : Wkp mu Omega p i}
    {w : Wkp mu Omega ∞ m} {z : Wkp mu Omega p l}
    (hz : (value l z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value i u x * value m w x) :
    ‖value l z‖ ≤ ‖value m w‖ * ‖value i u‖ :=
  Lp.norm_le_mul_norm_of_ae_eq_smul (Lp.ae_norm_le_norm_top (value m w))
    (hz.trans (.of_forall fun _ => mul_comm _ _))

/-- The directional derivative of a product splits into two products, by the weak Leibniz rule. -/
private theorem lineDerivL_eq_add_of_value_ae_eq_mul {k : ℕ} {u : Wkp mu Omega p (k + 1)}
    {w : Wkp mu Omega ∞ (k + 1)} {z : Wkp mu Omega p (k + 1)}
    (hz : (value (k + 1) z : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value (k + 1) u x * value (k + 1) w x) (v : E) {z₁ z₂ : Wkp mu Omega p k}
    (hz₁ : (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lineDerivL v k u) x * value k (lowerOrder k w) x)
    (hz₂ : (value k z₂ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lowerOrder k u) x * value k (lineDerivL v k w) x) :
    lineDerivL v k z = z₁ + z₂ :=
  lineDerivL_eq_of_hasWeakLineDerivOn
    ((hasWeakLineDerivOn_value_mul_top_of_value_ae_eq u w v hz₁ hz₂).congr_ae hz.symm)

/-- The Leibniz estimate for the top seminorm, by induction on the order. -/
private theorem seminorm_self_le_of_value_ae_eq_mul : ∀ (k : ℕ) {u : Wkp mu Omega p k}
    {w : Wkp mu Omega ∞ k} {z : Wkp mu Omega p k} {A B : ℕ → ℝ},
    (value k z : E → ℝ) =ᵐ[mu.restrict Omega] (fun x => value k u x * value k w x) →
    (∀ i (hi : i ≤ k), seminorm k i hi w ≤ A i) → (∀ j (hj : j ≤ k), seminorm k j hj u ≤ B j) →
    seminorm k k le_rfl z ≤ (Module.finrank ℝ E : ℝ) ^ k *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i)
  | 0, u, w, z, A, B, hz, hA, hB => by
      have hA0 : ‖value 0 w‖ ≤ A 0 := (seminorm_zero_apply 0 le_rfl w).symm.trans_le (hA 0 le_rfl)
      have hB0 : ‖value 0 u‖ ≤ B 0 := (seminorm_zero_apply 0 le_rfl u).symm.trans_le (hB 0 le_rfl)
      rw [seminorm_zero_apply]
      refine ((norm_value_le_of_value_ae_eq_mul hz).trans
        (mul_le_mul hA0 hB0 (norm_nonneg _) ((norm_nonneg _).trans hA0))).trans_eq ?_
      simp
  | k + 1, u, w, z, A, B, hz, hA, hB => by
      set b := stdOrthonormalBasis ℝ E
      set n : ℝ := (Module.finrank ℝ E : ℝ)
      -- Each `∂_{bₗ}(u w)` is `(∂_{bₗ}u) w + u (∂_{bₗ}w)`, and the induction hypothesis bounds the
      -- two products with the bounds shifted by one order on one factor.
      have hl : ∀ l, seminorm k k le_rfl (lineDerivL (b l) k z) ≤
          n ^ k * ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i + 1)) +
            ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A (i + 1) * B (k - i)) := by
        intro l
        obtain ⟨z₁, hz₁⟩ := exists_value_ae_eq_mul_top k (lineDerivL (b l) k u) (lowerOrder k w)
        obtain ⟨z₂, hz₂⟩ := exists_value_ae_eq_mul_top k (lowerOrder k u) (lineDerivL (b l) k w)
        rw [lineDerivL_eq_add_of_value_ae_eq_mul hz (b l) hz₁ hz₂, mul_add]
        refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
        · exact seminorm_self_le_of_value_ae_eq_mul k (A := A) (B := fun j => B (j + 1)) hz₁
            (fun i hi => (seminorm_lowerOrder hi w).trans_le (hA i _)) fun j hj =>
              ((seminorm_lineDerivL_le (b l) hj u).trans_eq (by rw [b.norm_eq_one, one_mul])).trans
                (hB _ _)
        · exact seminorm_self_le_of_value_ae_eq_mul k (A := fun i => A (i + 1)) (B := B) hz₂
            (fun i hi =>
              ((seminorm_lineDerivL_le (b l) hi w).trans_eq (by rw [b.norm_eq_one, one_mul])).trans
                (hA _ _))
            fun j hj => (seminorm_lowerOrder hj u).trans_le (hB j _)
      -- Sum over the basis, then recombine the two sums by Pascal's rule.
      have hpascal := Finset.sum_choose_succ_mul (fun i j => A i * B j) k
      have hshift : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i + 1) =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * B (k + 1 - i)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi
          rw [mul_assoc, Nat.sub_add_comm (Nat.lt_succ_iff.mp hi)]
      refine (seminorm_succ_self_le_sum_seminorm_lineDerivL b k z).trans
        ((Finset.sum_le_sum fun l _ => hl l).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hshift]
      simp only [mul_assoc] at hpascal ⊢
      rw [hpascal, pow_succ]
      ring

/-- *The Leibniz estimate with a factor in $`W^{k,\infty}(\Omega)`.* Let $`u \in W^{k,p}(\Omega)`,
$`w \in W^{k,\infty}(\Omega)`, and let $`z \in W^{k,p}(\Omega)` be their product, that is, have
value $`u w` almost everywhere on $`\Omega` ({name}`TauCeti.Wkp.exists_value_ae_eq_mul_top`). For
$`j \le k`, if the Sobolev seminorms of {lean}`w` and {lean}`u` of every order $`i \le j` are
bounded by $`A(i)` and $`B(i)`, then in dimension $`n`,

$`|u w|_{j,p} \le n^j \sum_{i \le j} \binom{j}{i} A(i) B(j-i)`.

Taking for $`A(i)` and $`B(i)` the seminorms themselves gives
$`|u w|_{j,p} \le n^j \sum_{i \le j} \binom{j}{i} |w|_{i,\infty} |u|_{j-i,p}`. The constant depends
only on $`n` and {lean}`j`, not on $`\Omega`, and each term of the sum has total order {lean}`j`, so
the estimate is invariant under dilations of $`\Omega`. The factor $`n^j` comes from assembling a
derivative from its directional derivatives along an orthonormal basis, one order at a time. -/
theorem seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul {k j : ℕ} (hj : j ≤ k)
    {u : Wkp mu Omega p k} {w : Wkp mu Omega ∞ k} {z : Wkp mu Omega p k} {A B : ℕ → ℝ}
    (hz : (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x)
    (hA : ∀ i (hi : i ≤ j), seminorm k i (hi.trans hj) w ≤ A i)
    (hB : ∀ i (hi : i ≤ j), seminorm k i (hi.trans hj) u ≤ B i) :
    seminorm k j hj z ≤ (Module.finrank ℝ E : ℝ) ^ j *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * B (j - i) := by
  rw [← seminorm_toOrderL le_rfl hj]
  refine seminorm_self_le_of_value_ae_eq_mul j (u := toOrderL hj u) (w := toOrderL hj w) ?_
    (fun i hi => ?_) fun i hi => ?_
  · simpa only [value_toOrderL] using hz
  · rw [seminorm_toOrderL]
    exact hA i hi
  · rw [seminorm_toOrderL]
    exact hB i hi

/-- *The Leibniz estimate with constant bounds.* Let $`z \in W^{k,p}(\Omega)` be the product of
$`u \in W^{k,p}(\Omega)` and $`w \in W^{k,\infty}(\Omega)`. For $`j \le k`, if the seminorms of
{lean}`w` and {lean}`u` of every order $`i \le j` are at most {lean}`X` and $`Y \ge 0`, then in
dimension $`n`, $`|z|_{j,p} \le (n + 1)^k 2^k |X| Y`. -/
theorem seminorm_le_of_value_ae_eq_mul {k j : ℕ} (hj : j ≤ k) {u : Wkp mu Omega p k}
    {w : Wkp mu Omega ∞ k} {z : Wkp mu Omega p k} {X Y : ℝ}
    (hz : (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x)
    (hw : ∀ i (hi : i ≤ j), seminorm k i (hi.trans hj) w ≤ X)
    (hu : ∀ i (hi : i ≤ j), seminorm k i (hi.trans hj) u ≤ Y) (hY : 0 ≤ Y) :
    seminorm k j hj z ≤ ((Module.finrank ℝ E : ℝ) + 1) ^ k * 2 ^ k * |X| * Y :=
  (seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul hj hz (A := fun _ => X)
    (B := fun _ => Y) hw hu).trans (pow_mul_sum_choose_mul_le (j := 0) (Nat.cast_nonneg _) hY hj)

/-! ### Dividing by a factor bounded below -/

/-- At the level of values, dividing by a factor at least $`\lambda > 0` divides the $`L^p` norm by
at most $`\lambda`. -/
private theorem norm_value_le_inv_mul_of_value_ae_eq_mul {i m l : ℕ} {v : Wkp mu Omega p i}
    {w : Wkp mu Omega ∞ m} {z : Wkp mu Omega p l} {lam : ℝ} (hlam : 0 < lam)
    (hz : (value l z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value i v x * value m w x)
    (hw : ∀ᵐ x ∂mu.restrict Omega, lam ≤ value m w x) :
    ‖value i v‖ ≤ lam⁻¹ * ‖value l z‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hz, hw] with x hzx hwx
  rw [hzx, norm_mul, Real.norm_of_nonneg (hlam.le.trans hwx), le_inv_mul_iff₀ hlam, mul_comm lam]
  exact mul_le_mul_of_nonneg_left hwx (norm_nonneg (value i v x))

/-- The step of the division estimate: let $`z = v w` at order $`k + 1`, with the bounds of
{forward}`TauCeti.Wkp.exists_forall_seminorm_le_of_value_ae_eq_mul_of_le`, let the seminorms of
{lean}`v` of order at most {lean}`k` be at most $`C B` with $`C \ge 0`, and let division by
{lean}`w` be controlled at order {lean}`k` with constant {lean}`C`. Then for $`\|d\| \le 1`,
$`\partial_d v` is the quotient of $`\partial_d z - v \partial_d w` by {lean}`w`, and
$`|\partial_d v|_{k,p} \le C B (1 + (n + 1)^k 2^k |M| C)`.
-/
private theorem seminorm_lineDerivL_le_of_value_ae_eq_mul {k : ℕ} {M C lam B : ℝ} (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hlam : 0 < lam) {v z : Wkp mu Omega p (k + 1)} {w : Wkp mu Omega ∞ (k + 1)}
    (hz : (value (k + 1) z : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value (k + 1) v x * value (k + 1) w x)
    (hwM : ∀ i (hi : i ≤ k + 1), 1 ≤ i → seminorm (k + 1) i hi w ≤ M * lam)
    (hzB : ∀ i (hi : i ≤ k + 1), seminorm (k + 1) i hi z ≤ B * lam)
    (hlow : ∀ j (hj : j ≤ k), seminorm k j hj (lowerOrder k v) ≤ C * B)
    (hdiv : ∀ ⦃v' z' : Wkp mu Omega p k⦄ ⦃B₀ : ℝ⦄, (value k z' : E → ℝ) =ᵐ[mu.restrict Omega]
        (fun x => value k v' x * value k (lowerOrder k w) x) →
      (∀ i (hi : i ≤ k), seminorm k i hi z' ≤ B₀ * lam) → seminorm k k le_rfl v' ≤ C * B₀)
    {d : E} (hd : ‖d‖ ≤ 1) :
    seminorm k k le_rfl (lineDerivL d k v) ≤
      C * (B * (1 + ((Module.finrank ℝ E : ℝ) + 1) ^ k * 2 ^ k * |M| * C)) := by
  obtain ⟨z₁, hz₁⟩ := exists_value_ae_eq_mul_top k (lineDerivL d k v) (lowerOrder k w)
  obtain ⟨z₂, hz₂⟩ := exists_value_ae_eq_mul_top k (lowerOrder k v) (lineDerivL d k w)
  have hL := lineDerivL_eq_add_of_value_ae_eq_mul hz d hz₁ hz₂
  refine hdiv hz₁ fun l hl => ?_
  -- `|z₁|_l ≤ |∂_d z|_l + |v ∂_d w|_l`, and the Leibniz estimate bounds the second term.
  have hz₂l := seminorm_le_of_value_ae_eq_mul hl hz₂ (X := M * lam) (Y := C * B)
    (fun s hs => (seminorm_lineDerivL_le d _ w).trans
      ((mul_le_of_le_one_left (apply_nonneg _ _) hd).trans (hwM _ _ (by omega))))
    (fun s hs => hlow s _) (mul_nonneg hC hB)
  rw [abs_mul, abs_of_pos hlam] at hz₂l
  have hz₁l : seminorm k l hl z₁ ≤ seminorm k l hl (lineDerivL d k z) + seminorm k l hl z₂ := by
    rw [show z₁ = lineDerivL d k z - z₂ by rw [hL, add_sub_cancel_right]]
    exact map_sub_le_add _ _ _
  have hdz := (seminorm_lineDerivL_le d hl z).trans
    ((mul_le_of_le_one_left (apply_nonneg _ _) hd).trans (hzB _ _))
  calc seminorm k l hl z₁ ≤ B * lam +
        ((Module.finrank ℝ E : ℝ) + 1) ^ k * 2 ^ k * (|M| * lam) * (C * B) :=
        hz₁l.trans (add_le_add hdz hz₂l)
    _ = B * (1 + ((Module.finrank ℝ E : ℝ) + 1) ^ k * 2 ^ k * |M| * C) * lam := by ring

/-- *Dividing by a factor bounded below, with the Sobolev seminorms.* Fix the order {lean}`k` and a
bound {lean}`M`. There is a constant $`C`, depending only on the dimension $`n`, on {lean}`k` and on
{lean}`M`, with the following property. Let $`v \in W^{k,p}(\Omega)`, let
$`w \in W^{k,\infty}(\Omega)` with $`\lambda \le w` almost everywhere on $`\Omega` for some
$`\lambda > 0`, and let $`z \in W^{k,p}(\Omega)` be their product, with value $`v w`. If
$`|w|_{i,\infty} \le M \lambda` for $`1 \le i \le k` and $`|z|_{i,p} \le B \lambda` for $`i \le k`,
then

$`|v|_{j,p} \le C B` for every $`j \le k`.

The constant does not depend on $`\Omega`, on $`p`, on $`\lambda` or on $`w` beyond these bounds,
and every quantity has the scaling of $`(w, z) \mapsto (w, z) / \lambda`. This is the quantitative
form of the membership $`v \in W^{k,p}(\Omega)` given by
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication")}`TauCeti.Wkp.exists_value_eq_of_value_ae_eq_mul`;
here that membership is assumed. The proof is an induction on {lean}`k`: by the Leibniz rule, each
derivative $`\partial_i v` is again a quotient, of $`\partial_i z - v \partial_i w` by $`w`, one
order lower. -/
theorem exists_forall_seminorm_le_of_value_ae_eq_mul_of_le (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
      [Fact (1 ≤ p)] ⦃v z : Wkp mu Omega p k⦄ ⦃w : Wkp mu Omega ∞ k⦄ ⦃lam B : ℝ⦄, 0 < lam →
      (value k z : E → ℝ) =ᵐ[mu.restrict Omega] (fun x => value k v x * value k w x) →
      (∀ᵐ x ∂mu.restrict Omega, lam ≤ value k w x) →
      (∀ i (hi : i ≤ k), 1 ≤ i → seminorm k i hi w ≤ M * lam) →
      (∀ i (hi : i ≤ k), seminorm k i hi z ≤ B * lam) →
      ∀ j (hj : j ≤ k), seminorm k j hj v ≤ C * B := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun mu _ Omega p _ v z w lam B hlam hz hw _ hzB j hj => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    have hz0 := hzB 0 le_rfl
    rw [seminorm_zero_apply] at hz0 ⊢
    refine (norm_value_le_inv_mul_of_value_ae_eq_mul hlam hz hw).trans ?_
    rw [one_mul, inv_mul_le_iff₀ hlam, mul_comm]
    exact hz0
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    set n : ℝ := (Module.finrank ℝ E : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    set B' : ℝ := 1 + (n + 1) ^ k * 2 ^ k * |M| * C
    have hB' : 0 ≤ B' := add_nonneg zero_le_one (mul_nonneg (by positivity) hC)
    have hnCB' : 0 ≤ n * C * B' := mul_nonneg (mul_nonneg hn hC) hB'
    refine ⟨C + n * C * B', add_nonneg hC hnCB', ?_⟩
    intro mu _ Omega p _ v z w lam B hlam hz hw hwM hzB
    have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((apply_nonneg _ _).trans (hzB 0 (by omega))) hlam
    have hwl : ∀ᵐ x ∂mu.restrict Omega, lam ≤ value k (lowerOrder k w) x := by
      rwa [← value_succ]
    -- The seminorms of order at most `k`, from the induction hypothesis one order lower.
    have hlow : ∀ j (hj : j ≤ k), seminorm k j hj (lowerOrder k v) ≤ C * B :=
      h mu Omega p hlam (by simpa only [← value_succ] using hz) hwl
        (fun i hi hi1 => (seminorm_lowerOrder hi w).trans_le (hwM i _ hi1))
        (fun i hi => (seminorm_lowerOrder hi z).trans_le (hzB i _))
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · rw [← seminorm_lowerOrder (Nat.le_of_lt_succ hjk)]
      exact (hlow j _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnCB') hB)
    obtain rfl : j = k + 1 := le_antisymm hj hjk
    set b := stdOrthonormalBasis ℝ E
    -- Each derivative `∂ᵢv` is the quotient of `∂ᵢz - v ∂ᵢw` by `w`, of order `k`.
    have hd : ∀ i, seminorm k k le_rfl (lineDerivL (b i) k v) ≤ C * (B * B') := fun i =>
      seminorm_lineDerivL_le_of_value_ae_eq_mul hC hB hlam hz hwM hzB hlow
        (fun _ _ _ hz' hzB' => h mu Omega p hlam hz' hwl
          (fun l hl hl1 => (seminorm_lowerOrder hl w).trans_le (hwM l _ hl1)) hzB' k le_rfl)
        (b.norm_eq_one i).le
    calc seminorm (k + 1) (k + 1) hj v ≤ ∑ i, seminorm k k le_rfl (lineDerivL (b i) k v) :=
          seminorm_succ_self_le_sum_seminorm_lineDerivL b k v
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E), C * (B * B') := Finset.sum_le_sum fun i _ => hd i
      _ = n * C * B' * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
          ring
      _ ≤ (C + n * C * B') * B := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hB

/-! ### Multiplication as a bounded bilinear map -/

/-- *Multiplication in $`W^{k,\infty}(\Omega)`*, as a bounded bilinear map: there is a constant
$`C`, the norm of {name}`mulTopL` at order {lean}`k`, with $`\|u w\| \le C \|u\| \|w\|`
({name}`ContinuousLinearMap.le_opNorm₂`). The value of {name}`mulTopL` at order {lean}`k` applied to
$`u` and $`w` is the pointwise product of the values of $`u` and $`w`
({forward}`TauCeti.Wkp.value_mulTopL_ae`), and this determines it
({forward}`TauCeti.Wkp.eq_mulTopL_iff`). -/
def mulTopL (k : ℕ) : Wkp mu Omega ∞ k →L[ℝ] Wkp mu Omega ∞ k →L[ℝ] Wkp mu Omega ∞ k :=
  bilinOfAeMul k (exists_value_ae_eq_mul_top (p := ∞) k)

/-- The value of the product {lean}`mulTopL k u w` is the pointwise product of the values. -/
theorem value_mulTopL_ae (k : ℕ) (u w : Wkp mu Omega ∞ k) :
    (value k (mulTopL k u w) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k u x * value k w x :=
  value_bilinOfAeMul_ae u w

/-- The product {lean}`mulTopL k u w` is the unique element of $`W^{k,\infty}(\Omega)` whose value
is the pointwise product of the values of {lean}`u` and {lean}`w`. -/
theorem eq_mulTopL_iff {k : ℕ} {u w z : Wkp mu Omega ∞ k} :
    z = mulTopL k u w ↔
      (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x :=
  eq_bilinOfAeMul_iff

/-- Multiplication in $`W^{k,\infty}(\Omega)` is commutative. -/
theorem mulTopL_comm (k : ℕ) (u w : Wkp mu Omega ∞ k) : mulTopL k u w = mulTopL k w u :=
  bilinOfAeMul_comm u w

/-- Multiplication in $`W^{k,\infty}(\Omega)` is associative. -/
theorem mulTopL_assoc (k : ℕ) (u w z : Wkp mu Omega ∞ k) :
    mulTopL k (mulTopL k u w) z = mulTopL k u (mulTopL k w z) :=
  bilinOfAeMul_assoc u w z

/-- Forgetting the highest derivative commutes with multiplication. -/
theorem lowerOrder_mulTopL (k : ℕ) (u w : Wkp mu Omega ∞ (k + 1)) :
    lowerOrder k (mulTopL (k + 1) u w) = mulTopL k (lowerOrder k u) (lowerOrder k w) := by
  refine eq_mulTopL_iff.2 ?_
  simpa only [← value_succ] using value_mulTopL_ae (k + 1) u w

/-- *The Leibniz rule for {name}`mulTopL`.* The directional derivative of a product in
$`W^{k+1,\infty}(\Omega)` is $`\partial_v(u w) = (\partial_v u) w + u (\partial_v w)`, computed in
$`W^{k,\infty}(\Omega)`. -/
theorem lineDerivL_mulTopL (v : E) (k : ℕ) (u w : Wkp mu Omega ∞ (k + 1)) :
    lineDerivL v k (mulTopL (k + 1) u w) =
      mulTopL k (lineDerivL v k u) (lowerOrder k w) +
        mulTopL k (lowerOrder k u) (lineDerivL v k w) := by
  refine lineDerivL_eq_of_hasWeakLineDerivOn (((hasWeakLineDerivOn_value_mul_top u w v).congr_ae
    (value_mulTopL_ae (k + 1) u w).symm).congr_ae_deriv ?_)
  filter_upwards [value_add_ae k (mulTopL k (lineDerivL v k u) (lowerOrder k w))
      (mulTopL k (lowerOrder k u) (lineDerivL v k w)),
    value_mulTopL_ae k (lineDerivL v k u) (lowerOrder k w),
    value_mulTopL_ae k (lowerOrder k u) (lineDerivL v k w)] with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, ← value_succ, ← value_succ]

end Wkp

end TauCeti
