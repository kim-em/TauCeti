/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NoncrossingPartition.Mobius
public import TauCeti.Combinatorics.NoncrossingPartition.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Boxed convolution of formal power series

The _boxed convolution_ of two formal power series $`f = \sum f_n z^n` and $`g = \sum g_n z^n` is
the power series whose coefficient of index $`n \ge 1` is the sum over the noncrossing partitions
$`\pi` of $`n` ordered positions

$`\sum_{\pi \in \operatorname{NC}(n)} \left(\prod_{B \in \pi} f_{|B|}\right) \left(\prod_{B \in K(\pi)} g_{|B|}\right)`,

where $`K(\pi)` is the Kreweras complement of $`\pi`, and whose constant coefficient is $`f_0 g_0`.
The sums only involve the coefficients of index at least $`1`; the constant coefficient is chosen so
that $`1 + z` is a two-sided unit on all power series, and the series with constant coefficient $`0`
(Nica and Speicher's convention) and those with constant coefficient $`1` (the convention of free
cumulant series $`1 + z R(z)`) are both closed under it.

In free probability, the free cumulant series of the product $`a b` of two free elements is the
boxed convolution of their free cumulant series, and boxed convolution with $`\sum z^n` turns free
cumulants into moments. This file develops the operation itself:

* it is commutative, because the Kreweras complement is a bijection of $`\operatorname{NC}(n)` whose
  square is a rotation, which preserves the sizes of the parts;
* $`1 + z` is its unit, because $`K(\pi)` is the partition into singletons only for $`\pi = 1_n`;
* if $`C(0) = 1` and $`M(z) = C(z M(z))`, then the boxed convolution of $`C` with the _zeta series_
  $`\sum_{n \ge 0} z^n` is $`M`;
* the boxed convolution of the zeta series with the _Möbius series_
  $`\sum_{n \ge 0} (-1)^{n-1} C_{n-1} z^n` (whose constant coefficient is $`1`) is $`1 + z`: by the
  blockwise formula for the Möbius function $`\mu` of $`\operatorname{NC}(n)`, its coefficient of
  index $`n \ge 1` is
  $`\sum_{\pi \in \operatorname{NC}(n)} \mu(0_n, K(\pi)) = \sum_{\sigma \in \operatorname{NC}(n)} \mu(0_n, \sigma)`,
  which vanishes unless $`n = 1`.

## Main definitions

* {forward}`PowerSeries.boxedConvolution` $`f` $`g` — the boxed convolution of $`f` and $`g`.

## Main results

* {forward}`PowerSeries.coeff_boxedConvolution` and
  {forward}`PowerSeries.constantCoeff_boxedConvolution` — its coefficients, with
  {forward}`PowerSeries.coeff_one_boxedConvolution` for the linear coefficient $`f_1 g_1`.
* {forward}`PowerSeries.boxedConvolution_comm` — commutativity.
* {forward}`PowerSeries.boxedConvolution_one_add_X` and
  {forward}`PowerSeries.one_add_X_boxedConvolution` — $`1 + z` is a two-sided unit, with
  {forward}`PowerSeries.boxedConvolution_X_of_constantCoeff_eq_zero` and
  {forward}`PowerSeries.X_boxedConvolution_of_constantCoeff_eq_zero` showing that $`z` is a
  two-sided unit on series with zero constant coefficient.
* {forward}`PowerSeries.rescale_boxedConvolution` and
  {forward}`PowerSeries.boxedConvolution_rescale` — rescaling either factor rescales the boxed
  convolution.
* {forward}`PowerSeries.boxedConvolution_mk_one_eq_of_subst_eq` — the zeta series turns $`C` into
  the solution $`M` of $`M(z) = C(z M(z))`.
* {forward}`PowerSeries.boxedConvolution_mk_one_mobius` — the zeta series and the Möbius series are
  inverse to each other.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lectures 17 and 18
  (boxed convolution, its unit, and the zeta and Möbius series).
* A. Nica, R. Speicher, *A "Fourier transform" for multiplicative functions on non-crossing
  partitions*, J. Algebraic Combin. 6 (1997), 141–160.
-/

public section

open Finset IncidenceAlgebra TauCeti TauCeti.NoncrossingPartition

namespace PowerSeries

variable {R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The _boxed convolution_ of the power series {lean}`f` and {lean}`g`: its coefficient of index
$`n \ge 1` is
$`\sum_{\pi \in \operatorname{NC}(n)} \left(\prod_{B \in \pi} f_{|B|}\right) \left(\prod_{B \in K(\pi)} g_{|B|}\right)`,
with $`K(\pi)` the Kreweras complement of $`\pi`, and its constant coefficient is $`f_0 g_0`. -/
noncomputable def boxedConvolution (f g : R⟦X⟧) : R⟦X⟧ :=
  mk fun n => if n = 0 then constantCoeff f * constantCoeff g else
    ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
      (∏ B ∈ π.val.parts, coeff #B f) * ∏ B ∈ (kreweras π).val.parts, coeff #B g

/-- The coefficient of index $`n \ge 1` of the boxed convolution of {lean}`f` and {lean}`g` is
$`\sum_{\pi \in \operatorname{NC}(n)} \left(\prod_{B \in \pi} f_{|B|}\right) \left(\prod_{B \in K(\pi)} g_{|B|}\right)`.
-/
theorem coeff_boxedConvolution {n : ℕ} (hn : n ≠ 0) (f g : R⟦X⟧) :
    coeff n (boxedConvolution f g) =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        (∏ B ∈ π.val.parts, coeff #B f) * ∏ B ∈ (kreweras π).val.parts, coeff #B g := by
  rw [boxedConvolution, coeff_mk, ite_eq_right hn]

/-- A positive coefficient of boxed convolution depends only on the positive coefficients
of its inputs. -/
theorem coeff_boxedConvolution_congr {n : ℕ} (hn : n ≠ 0) {f g f' g' : R⟦X⟧}
    (hf : ∀ k, k ≠ 0 → coeff k f = coeff k f')
    (hg : ∀ k, k ≠ 0 → coeff k g = coeff k g') :
    coeff n (f.boxedConvolution g) = coeff n (f'.boxedConvolution g') := by
  rw [coeff_boxedConvolution hn, coeff_boxedConvolution hn]
  refine sum_congr rfl fun π _ => congrArg₂ (· * ·) ?_ ?_
  · exact prod_congr rfl fun B hB => hf #B (π.val.nonempty_of_mem_parts hB).card_pos.ne'
  · exact prod_congr rfl fun B hB => hg #B ((kreweras π).val.nonempty_of_mem_parts hB).card_pos.ne'

/-- The constant coefficient of the boxed convolution of {lean}`f` and {lean}`g` is $`f_0 g_0`. -/
@[simp]
theorem constantCoeff_boxedConvolution (f g : R⟦X⟧) :
    constantCoeff (boxedConvolution f g) = constantCoeff f * constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, boxedConvolution, coeff_mk, ite_eq_left rfl]

/-- Applying a homomorphism to the coefficients commutes with scalar boxed convolution. -/
@[simp]
theorem map_boxedConvolution {S : Type*} [CommSemiring S] (f g : R⟦X⟧) (a : R →+* S) :
    map a (f.boxedConvolution g) = (map a f).boxedConvolution (map a g) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [coeff_map, coeff_zero_eq_constantCoeff_apply, constantCoeff_boxedConvolution,
      map_mul]
    simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map]
  · simp only [coeff_map, coeff_boxedConvolution hn, map_sum, map_mul, map_prod]

/-- The linear coefficient of the boxed convolution of {lean}`f` and {lean}`g` is $`f_1 g_1`. -/
@[simp]
theorem coeff_one_boxedConvolution (f g : R⟦X⟧) :
    coeff 1 (boxedConvolution f g) = coeff 1 f * coeff 1 g := by
  -- `NC(1)` has the single element `⊥ = ⊤`, whose Kreweras complement is `⊤ = ⊥`.
  have hbt : (⊥ : NoncrossingPartition (univ : Finset (Fin 1))) = ⊤ :=
    bot_eq_top_iff_card_le_one.2 (by simp)
  rw [coeff_boxedConvolution one_ne_zero,
    Fintype.sum_eq_single ⊥ fun π hπ => absurd (le_bot_iff.1 (hbt ▸ le_top)) hπ, kreweras_bot,
    ← hbt]
  simp

/-- _Commutativity of boxed convolution_. -/
theorem boxedConvolution_comm (f g : R⟦X⟧) : boxedConvolution f g = boxedConvolution g f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mul_comm]
  rw [coeff_boxedConvolution hn, coeff_boxedConvolution hn]
  -- Reindex the sum by the Kreweras complement.
  exact Fintype.sum_bijective kreweras kreweras_bijective _ _ fun π => by
    rw [prod_parts_kreweras_kreweras π fun k => coeff k f, mul_comm]

/-- The coefficients of $`1 + z` of positive index are $`1` at index $`1` and $`0` elsewhere, so
their products over the parts of a noncrossing partition detect the partition into singletons. -/
private theorem prod_parts_coeff_one_add_X {α : Type*} [LinearOrder α] {s : Finset α}
    (σ : NoncrossingPartition s) :
    ∏ B ∈ σ.val.parts, coeff #B (1 + X : R⟦X⟧) = if σ = ⊥ then 1 else 0 := by
  rw [prod_congr rfl fun B hB => show coeff #B (1 + X : R⟦X⟧) = if #B = 1 then 1 else 0 by
    simp [coeff_one, coeff_X, (σ.val.nonempty_of_mem_parts hB).card_pos.ne'], prod_boole]
  exact if_congr (by rw [← Finpartition.eq_bot_iff_forall_card_eq_one, ← coe_bot, Subtype.coe_inj])
    rfl rfl

/-- $`1 + z` is a right unit for boxed convolution. -/
@[simp]
theorem boxedConvolution_one_add_X (f : R⟦X⟧) : boxedConvolution f (1 + X) = f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hne : (univ : Finset (Fin n)) ≠ ∅ := univ_eq_empty_iff.not.2 (not_isEmpty_of_nonempty
    (Fin n) (h := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩))
  -- Only `π = 1_n`, whose Kreweras complement is the partition into singletons, contributes.
  have hK (π : NoncrossingPartition (univ : Finset (Fin n))) : kreweras π = ⊥ ↔ π = ⊤ := by
    rw [← kreweras_top, kreweras_inj]
  simp only [coeff_boxedConvolution hn, prod_parts_coeff_one_add_X, hK, mul_ite, mul_one,
    mul_zero, Fintype.sum_ite_eq', coe_top, Finpartition.parts_top hne, prod_singleton, card_univ,
    Fintype.card_fin]

/-- $`1 + z` is a left unit for boxed convolution. -/
@[simp]
theorem one_add_X_boxedConvolution (f : R⟦X⟧) : boxedConvolution (1 + X) f = f := by
  rw [boxedConvolution_comm, boxedConvolution_one_add_X]

/-- Rescaling the first factor of a boxed convolution rescales the result:
{lean}`(rescale c f).boxedConvolution g = rescale c (f.boxedConvolution g)`. -/
theorem rescale_boxedConvolution (c : R) (f g : R⟦X⟧) :
    (rescale c f).boxedConvolution g = rescale c (f.boxedConvolution g) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [← coeff_zero_eq_constantCoeff_apply (rescale _ _), coeff_rescale]
  -- For every `π ∈ NC(n)`, the sizes of the parts of `π` sum to `n`.
  rw [coeff_boxedConvolution hn, coeff_rescale, coeff_boxedConvolution hn, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [coeff_rescale, prod_mul_distrib, prod_pow_eq_pow_sum, π.val.sum_card_parts,
    card_univ, Fintype.card_fin, mul_assoc]

/-- Rescaling the second factor of a boxed convolution rescales the result:
{lean}`f.boxedConvolution (rescale c g) = rescale c (f.boxedConvolution g)`. -/
theorem boxedConvolution_rescale (c : R) (f g : R⟦X⟧) :
    f.boxedConvolution (rescale c g) = rescale c (f.boxedConvolution g) := by
  rw [boxedConvolution_comm, rescale_boxedConvolution, boxedConvolution_comm]

/-- On series with zero constant coefficient, {name}`X` is a right identity for boxed convolution.
-/
theorem boxedConvolution_X_of_constantCoeff_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    f.boxedConvolution X = f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf]
  rw [coeff_boxedConvolution_congr hn (fun _ _ => rfl)
    (g' := 1 + X) (fun k hk => by simp [coeff_one, hk]), boxedConvolution_one_add_X]

/-- On series with zero constant coefficient, {name}`X` is a left identity for boxed convolution. -/
theorem X_boxedConvolution_of_constantCoeff_eq_zero {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    X.boxedConvolution f = f := by
  rw [boxedConvolution_comm, boxedConvolution_X_of_constantCoeff_eq_zero hf]

end CommSemiring

section CommRing

variable [CommRing R]

/-- _Boxed convolution with the zeta series_ $`\sum_{n \ge 0} z^n`: if $`C(0) = 1` and
$`M(z) = C(z M(z))`, then the boxed convolution of {name}`C` with the zeta series is {lean}`M`. In
free probability, {name}`C` is the free cumulant series and {lean}`M` the moment series of a
variable. -/
theorem boxedConvolution_mk_one_eq_of_subst_eq {C M : R⟦X⟧} (hC : constantCoeff C = 1)
    (hM : C.subst (X * M) = M) : boxedConvolution C (mk 1) = M := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · -- The constant coefficient of `M` is the weight `1` of the empty partition.
    have h := sum_prod_coeff_eq_coeff_of_subst_eq hC hM (∅ : Finset ℕ)
    rw [Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 rfl, prod_empty, card_empty] at h
    rw [← h]
    simp [hC]
  simp only [coeff_boxedConvolution hn, coeff_mk, Pi.one_apply, prod_const_one, mul_one]
  rw [sum_prod_coeff_eq_coeff_of_subst_eq hC hM, card_univ, Fintype.card_fin]

/-- _The zeta series and the Möbius series are inverse for boxed convolution_: the boxed convolution
of $`\sum_{n \ge 0} z^n` with $`\sum_{n \ge 0} (-1)^{n-1} C_{n-1} z^n` is $`1 + z`. Here $`C_k` is
the $`k`-th Catalan number, and the constant coefficient of the second series is $`(-1)^0 C_0 = 1`,
as $`0 - 1 = 0` in $`\mathbb{N}`. -/
theorem boxedConvolution_mk_one_mobius :
    boxedConvolution (mk 1) (mk fun n => (-1) ^ (n - 1) * (catalan (n - 1) : R)) = 1 + X := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- The `π`-th term is `μ(0_n, K(π))`, and these values sum to `0` over `NC(n)` unless
  -- `0_n = 1_n`, that is, `n = 1`.
  simp only [coeff_boxedConvolution hn, coeff_mk, Pi.one_apply, prod_const_one, one_mul,
    ← mu_bot_eq_prod]
  rw [Fintype.sum_bijective kreweras kreweras_bijective (fun π => mu R ⊥ (kreweras π))
      (mu R ⊥) fun _ => rfl,
    ← Icc_bot_top (α := NoncrossingPartition (univ : Finset (Fin n))), sum_Icc_mu_right]
  simp [coeff_one, coeff_X, hn, bot_eq_top_iff_card_le_one, Nat.le_one_iff_eq_zero_or_eq_one]

end CommRing

end PowerSeries
