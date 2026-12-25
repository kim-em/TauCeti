/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyper-Kloosterman sums

For a finite commutative ring $`R`, an additive character $`\psi : \operatorname{AddChar}(R, K)`
with values in a commutative semiring $`K`, a natural number $`k` and a unit $`r` of $`R`, the (raw,
unnormalized) hyper-Kloosterman sum of rank $`k` is

  $`\operatorname{Kl}_k(\psi, r) = \sum_{x_1 \cdots x_k = r} \psi (x_1 + \cdots + x_k)`,

the sum running over the $`k`-tuples of units of $`R` with product $`r`. For $`k = 2` and
{forward_lean}`R = ZMod p` this is the classical Kloosterman sum $`\sum_{x \ne 0} \psi (x + r / x)`.
The definition is total in the rank: at $`k = 0` the only tuple is empty, with product $`1`. Over a
finite field, for a nontrivial $`\psi` and $`k \ge 1`, Deligne's estimate bounds
$`\|\operatorname{Kl}_k(\psi, r)\|` by $`k \cdot q^{(k - 1) / 2}`; these sums are the finite-field
input of the moment method of Luo, Rudnick and Sarnak for the Selberg eigenvalue conjecture, where
they arise from powers of Gauss sums.

## Main definitions

* {forward}`TauCeti.hyperKloosterman`: the hyper-Kloosterman sum $`\operatorname{Kl}_k(\psi, r)`
  of rank $`k` over $`R`.

## Main statements

* {forward}`TauCeti.hyperKloosterman_eq_sum_prod_eq`: the same sum over all $`k`-tuples of elements
  of $`R` with product $`r`, every such entry being a unit.
* {forward}`TauCeti.sum_add_mul_prod_inv_eq_hyperKloosterman`: eliminating the last variable,
  $`\sum_{x : \operatorname{Fin}(n) \to R^\times} \psi\left(\sum_i x_i + r \left(\prod_i x_i\right)^{-1}\right)`
  is the sum of rank $`n + 1`.
* {forward}`TauCeti.hyperKloosterman_zero`, {forward}`TauCeti.hyperKloosterman_one`: the ranks zero
  and one.
* {forward}`TauCeti.hyperKloosterman_two`: at rank two, the classical Kloosterman sum
  $`\sum_{x \in R^\times} \psi(x + r x^{-1})`.
* {forward}`TauCeti.hyperKloosterman_add`: the sum of rank $`j + k` is the multiplicative
  convolution $`\sum_{u \in R^x} \operatorname{Kl}_j(\psi, u) \operatorname{Kl}_k(\psi, u^{-1} r)`.
* {forward}`TauCeti.sum_hyperKloosterman`, {forward}`TauCeti.sum_hyperKloosterman_eq_neg_one_pow`:
  the sums of rank $`k` over all units $`r` add up to $`(\sum_{x \in R^x} \psi x)^k`, which over a
  finite field is $`(-1)^k` for a nontrivial $`\psi`.
* {forward}`TauCeti.sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one`: over a finite
  field,
  $`\sum_{s \in F^x} \sum_{w \in F} \psi (w + s + r / (s w)) = \operatorname{Kl}_3(\psi, r) - 1` for
  a nontrivial $`\psi`.
* {forward}`TauCeti.hyperKloosterman_mulShift`: replacing $`\psi` by $`x \mapsto \psi(a x)` moves
  the argument from $`r` to $`a^k r`.
* {forward}`TauCeti.hyperKloosterman_ringEquiv`, {forward}`TauCeti.hyperKloosterman_ringHomComp`:
  transport along an isomorphism of the finite ring and along a ring homomorphism of the
  coefficients.
* {forward}`TauCeti.hyperKloosterman_one_addChar_succ`: for the trivial additive character the sum
  of rank $`k + 1` counts the tuples, $`(\# R^\times)^k`.

## References

* N. M. Katz, _Gauss Sums, Kloosterman Sums, and Monodromy Groups_, Annals of Mathematics
  Studies 116, Princeton University Press, 1988, §4.0 and Theorem 4.1.1.
* W. Luo, Z. Rudnick and P. Sarnak, _On Selberg's eigenvalue conjecture_, Geom. Funct. Anal. 5
  (1995), 387–401, equations (3.18)–(3.20).
-/

public section

open Finset

namespace TauCeti

variable (R : Type*) [CommRing R] [Finite R] {K : Type*} [CommSemiring K]

/-- The hyper-Kloosterman sum of rank {lean}`k`: the sum of $`\psi (x_1 + \cdots + x_k)` over the
{lean}`k`-tuples of units of {lean}`R` with product {lean}`r`. -/
noncomputable def hyperKloosterman (k : ℕ) (ψ : AddChar R K) (r : Rˣ) : K := by
  classical
  letI := Fintype.ofFinite R
  exact ∑ x : Fin k → Rˣ with ∏ i, x i = r, ψ (∑ i, (x i : R))

variable {R}

/-- The defining sum of {name}`hyperKloosterman`, for any choice of the {name}`Fintype` and
decidability instances. -/
theorem hyperKloosterman_def [Fintype R] [DecidableEq R] (k : ℕ) (ψ : AddChar R K) (r : Rˣ) :
    hyperKloosterman R k ψ r = ∑ x : Fin k → Rˣ with ∏ i, x i = r, ψ (∑ i, (x i : R)) := by
  unfold hyperKloosterman
  congr!

/-- The hyper-Kloosterman sum, as a sum over all {lean}`k`-tuples of elements of {lean}`R` with
product {lean}`r`: since {lean}`r` is a unit, so is every entry of such a tuple. -/
theorem hyperKloosterman_eq_sum_prod_eq [Fintype R] [DecidableEq R] (k : ℕ) (ψ : AddChar R K)
    (r : Rˣ) :
    hyperKloosterman R k ψ r = ∑ x : Fin k → R with ∏ i, x i = (r : R), ψ (∑ i, x i) := by
  rw [hyperKloosterman_def]
  refine sum_nbij (fun x i ↦ (x i : R)) (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ ?_) (fun y hy ↦ ?_)
    fun _ _ ↦ rfl
  · rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by rw [← hx.2, Units.coe_prod]⟩
  · funext i
    exact Units.ext (congrFun hxy i)
  · rw [mem_coe, mem_filter] at hy
    have hu (i : Fin k) : IsUnit (y i) :=
      isUnit_of_dvd_unit (dvd_prod_of_mem y (mem_univ i)) (hy.2 ▸ r.isUnit)
    refine ⟨fun i ↦ (hu i).unit, ?_, funext fun i ↦ (hu i).unit_spec⟩
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, Units.ext (by simp [Units.coe_prod, hy.2])⟩

/-- *Elimination of the last variable.* The sum over all {lean}`n`-tuples of units of
$`\psi (x_1 + \cdots + x_n + r (x_1 \cdots x_n)^{-1})` is the hyper-Kloosterman sum of rank
$`n + 1`: appending the unit $`r (x_1 \cdots x_n)^{-1}` identifies the {lean}`n`-tuples with the
$`(n + 1)`-tuples of product {lean}`r`. -/
theorem sum_add_mul_prod_inv_eq_hyperKloosterman [Fintype R] [DecidableEq R] (n : ℕ)
    (ψ : AddChar R K) (r : Rˣ) :
    ∑ x : Fin n → Rˣ, ψ (∑ i, (x i : R) + ((r * (∏ i, x i)⁻¹ : Rˣ) : R)) =
      hyperKloosterman R (n + 1) ψ r := by
  rw [hyperKloosterman_def]
  refine sum_nbij' (fun x ↦ Fin.snoc x (r * (∏ i, x i)⁻¹)) Fin.init (fun x _ ↦ ?_)
    (fun _ _ ↦ mem_univ _) (fun x _ ↦ Fin.init_snoc _ _) (fun x hx ↦ ?_) fun x _ ↦ ?_
  · simp [Fin.prod_snoc]
  · rw [mem_filter] at hx
    conv_rhs => rw [← Fin.snoc_init_self x]
    congr 1
    rw [← hx.2, Fin.prod_univ_castSucc]
    simp [Fin.init]
  · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- At rank zero the only tuple is the empty one, whose product is $`1`. -/
@[simp]
theorem hyperKloosterman_zero [DecidableEq R] (ψ : AddChar R K) (r : Rˣ) :
    hyperKloosterman R 0 ψ r = if r = 1 then 1 else 0 := by
  have := Fintype.ofFinite R
  simp only [hyperKloosterman_def, sum_filter, Fintype.sum_unique, univ_eq_empty, prod_empty,
    sum_empty, AddChar.map_zero_eq_one, eq_comm (a := r)]

/-- At rank one the only tuple is $`(r)`. -/
@[simp]
theorem hyperKloosterman_one (ψ : AddChar R K) (r : Rˣ) : hyperKloosterman R 1 ψ r = ψ r := by
  classical
  have := Fintype.ofFinite R
  simp [← sum_add_mul_prod_inv_eq_hyperKloosterman]

/-- At rank two the sum is the classical Kloosterman sum
$`\sum_{x \in R^\times} \psi(x + r x^{-1})`. -/
theorem hyperKloosterman_two [Fintype R] [DecidableEq R] (ψ : AddChar R K) (r : Rˣ) :
    hyperKloosterman R 2 ψ r = ∑ x : Rˣ, ψ (x + ((r * x⁻¹ : Rˣ) : R)) := by
  rw [← sum_add_mul_prod_inv_eq_hyperKloosterman]
  -- A tuple of length one is its only entry.
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Rˣ) _ _ fun x ↦ ?_
  simp

/-- *Summation against a function of the argument.* Summing $`f r \operatorname{Kl}_k(\psi, r)` over
the units $`r` is summing $`f (x_1 \cdots x_k) \psi (x_1 + \cdots + x_k)` over all {lean}`k`-tuples
of units. -/
theorem sum_mul_hyperKloosterman [Fintype R] [DecidableEq R] (k : ℕ) (ψ : AddChar R K)
    (f : Rˣ → K) :
    ∑ r : Rˣ, f r * hyperKloosterman R k ψ r =
      ∑ x : Fin k → Rˣ, f (∏ i, x i) * ψ (∑ i, (x i : R)) := by
  simp only [hyperKloosterman_def, mul_sum]
  rw [← sum_fiberwise univ (fun x : Fin k → Rˣ ↦ ∏ i, x i)]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun x hx ↦ ?_
  rw [(mem_filter.1 hx).2]

/-- The hyper-Kloosterman sums of rank {lean}`k` add up to the {lean}`k`-th power of the sum of
{lean}`ψ` over the units. -/
theorem sum_hyperKloosterman [Fintype R] [DecidableEq R] (k : ℕ) (ψ : AddChar R K) :
    ∑ r : Rˣ, hyperKloosterman R k ψ r = (∑ x : Rˣ, ψ x) ^ k := by
  rw [← Fin.prod_const, Fintype.prod_sum]
  simpa [AddChar.map_sum_eq_prod] using sum_mul_hyperKloosterman k ψ 1

/-- Over a finite field, for a nontrivial {lean}`ψ` with values in a domain, the hyper-Kloosterman
sums of rank {lean}`k` add up to $`(-1)^k`, as {lean}`ψ` sums to $`-1` over the units. -/
theorem sum_hyperKloosterman_eq_neg_one_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K : Type*} [CommRing K] [IsDomain K] {ψ : AddChar F K} (hψ : ψ ≠ 1) (k : ℕ) :
    ∑ r : Fˣ, hyperKloosterman F k ψ r = (-1) ^ k := by
  rw [sum_hyperKloosterman]
  simpa using congrArg (· ^ k) (AddChar.sum_units_mul_eq_neg_one ψ hψ 1)

/-- Over a finite field {lean}`F`, for a nontrivial {lean}`ψ` with values in a domain, the sum
$`\sum_{s \in F^x} \sum_{w \in F} \psi (w + s + r / (s w))`, with $`0^{-1} = 0`, is
$`\operatorname{Kl}_3(\psi, r) - 1`. -/
theorem sum_units_sum_add_add_mul_inv_eq_hyperKloosterman_three_sub_one {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {K : Type*} [CommRing K] [IsDomain K] {ψ : AddChar F K}
    (hψ : ψ ≠ 1) (r : Fˣ) :
    ∑ s : Fˣ, ∑ w : F, ψ (w + s + r * (s * w)⁻¹) = hyperKloosterman F 3 ψ r - 1 := by
  -- the terms with `w = 0` add up to `∑_{s ∈ Fˣ} ψ s = -1`, and the others are the sum of rank
  -- three with the last variable eliminated
  have hu : ∑ x : Fˣ, ψ x = -1 := by simpa using AddChar.sum_units_mul_eq_neg_one ψ hψ 1
  simp only [Fintype.sum_eq_add_sum_units, zero_add, mul_zero, inv_zero, add_zero,
    sum_add_distrib, hu]
  rw [← sum_add_mul_prod_inv_eq_hyperKloosterman 2, ← (finTwoArrowEquiv Fˣ).symm.sum_comp,
    Fintype.sum_prod_type]
  -- a pair `(s, w)` of units is the tuple `![s, w]`
  rw [neg_add_eq_sub]
  congr 1
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun w _ ↦ congrArg ψ ?_
  simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
  ring

/-- *Multiplicative convolution.* The hyper-Kloosterman sum of rank $`j + k` is the convolution over
$`R^x` of those of ranks {lean}`j` and {lean}`k`:
$`\operatorname{Kl}_{j+k}(\psi, r) = \sum_{u \in R^x} \operatorname{Kl}_j(\psi, u) \operatorname{Kl}_k(\psi, u^{-1} r)`.
-/
theorem hyperKloosterman_add [Fintype R] [DecidableEq R] (j k : ℕ) (ψ : AddChar R K) (r : Rˣ) :
    hyperKloosterman R (j + k) ψ r =
      ∑ u : Rˣ, hyperKloosterman R j ψ u * hyperKloosterman R k ψ (u⁻¹ * r) := by
  -- Split a `(j + k)`-tuple into its first `j` and last `k` entries; `u` is the product of the
  -- first part.
  simp_rw [mul_comm (hyperKloosterman R j ψ _), sum_mul_hyperKloosterman, hyperKloosterman_def,
    sum_filter, sum_mul]
  rw [← (Fin.appendEquiv j k).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, AddChar.map_add_eq_mul, eq_inv_mul_iff_mul_eq]
  split_ifs <;> simp [mul_comm]

/-- Replacing {lean}`ψ` by $`x \mapsto \psi(a x)` multiplies the argument by $`a^k`: scaling every
coordinate by {lean}`a` multiplies the product by $`a^k`. -/
theorem hyperKloosterman_mulShift (k : ℕ) (ψ : AddChar R K) (a r : Rˣ) :
    hyperKloosterman R k (ψ.mulShift a) r = hyperKloosterman R k ψ (a ^ k * r) := by
  classical
  have := Fintype.ofFinite R
  simp only [hyperKloosterman_def]
  refine sum_nbij' (fun x i ↦ a * x i) (fun x i ↦ a⁻¹ * x i) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x _ ↦ by simp) (fun x _ ↦ by simp) fun x _ ↦ ?_
  · rw [mem_filter] at hx ⊢
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hx.2]
    exact ⟨mem_univ _, rfl⟩
  · rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hx.2, inv_pow,
      inv_mul_cancel_left]
  · simp [mul_sum]

/-- A ring isomorphism {lean}`e : R ≃+* S` of finite rings transports hyper-Kloosterman sums: the
sum for a character {lean}`ψ` of {lean}`S` at {lean}`e r` is the sum for $`\psi \circ e` at
{lean}`r`. -/
theorem hyperKloosterman_ringEquiv {S : Type*} [CommRing S] [Finite S] (e : R ≃+* S) (k : ℕ)
    (ψ : AddChar S K) (r : Rˣ) :
    hyperKloosterman S k ψ (Units.map e r) =
      hyperKloosterman R k (ψ.compAddMonoidHom e.toAddMonoidHom) r := by
  classical
  have := Fintype.ofFinite R
  have := Fintype.ofFinite S
  simp only [hyperKloosterman_def]
  symm
  refine sum_nbij' (fun x i ↦ Units.map e (x i)) (fun x i ↦ Units.map e.symm (x i))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_) (fun x _ ↦ ?_) fun x _ ↦ ?_
  · rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by rw [← map_prod, hx.2]⟩
  · rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [← map_prod, hx.2]
    ext
    simp
  · ext
    simp
  · ext
    simp
  · simp

/-- A ring homomorphism {lean}`f` of the coefficients carries the hyper-Kloosterman sum of {lean}`ψ`
to that of $`f \circ \psi`. -/
theorem hyperKloosterman_ringHomComp {K' : Type*} [CommSemiring K'] (f : K →+* K') (k : ℕ)
    (ψ : AddChar R K) (r : Rˣ) :
    hyperKloosterman R k (f.toMonoidHom.compAddChar ψ) r = f (hyperKloosterman R k ψ r) := by
  classical
  have := Fintype.ofFinite R
  simp [hyperKloosterman_def, map_sum, MonoidHom.coe_compAddChar]

/-- For the trivial additive character the hyper-Kloosterman sum of rank $`k + 1` counts the
$`(k + 1)`-tuples of units with product {lean}`r`: the first {lean}`k` units are free and determine
the last. Over a finite field $`F` this is {forward_lean}`(#F - 1) ^ k`. -/
@[simp]
theorem hyperKloosterman_one_addChar_succ (k : ℕ) (r : Rˣ) :
    hyperKloosterman R (k + 1) (1 : AddChar R K) r = Nat.card Rˣ ^ k := by
  classical
  have := Fintype.ofFinite R
  rw [← sum_add_mul_prod_inv_eq_hyperKloosterman]
  simp [Nat.card_eq_fintype_card]

end TauCeti
