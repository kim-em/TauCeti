/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Polynomial.Splits
public import TauCeti.LinearAlgebra.Multilinear.Bilinear
public import TauCeti.LinearAlgebra.PiTensorProduct.Divisible
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.MilnorK.Homogeneous
public import TauCeti.RingTheory.Regular.IsSMulRegular
import scripts.DocRoles

set_option doc.verso true

/-!
# Unique divisibility of Milnor K-groups

Let $`R` be a commutative ring and write the unit group additively,
$`U = \operatorname{Additive}(R^\times)`. The degree-two relations of Milnor K-theory are the
_Steinberg tensors_ $`a \otimes b \in U \otimes_{\mathbb{Z}} U` for units $`a, b` with $`a + b = 1`.
This file proves that if $`X^n - a` splits into linear factors over $`R`, the Steinberg tensor
$`a \otimes b` is $`n` times a sum of Steinberg tensors, and deduces that the Milnor K-groups
$`K_n^M(F)` of an algebraically closed field $`F` are uniquely divisible for $`n \ge 2`.

The argument is the root factorization of $`X^n - a`. Write $`X^n - a = \prod (X - c_i)`, with roots
counted with multiplicity. Evaluating at $`1` gives $`b = 1 - a = \prod (1 - c_i)`. Each root is a
unit with $`c_i^n = a`, and each $`1 - c_i` divides the unit $`b`, so it is a unit with
$`c_i + (1 - c_i) = 1`. Hence

$`a \otimes b = \sum_i a \otimes (1 - c_i) = \sum_i c_i^n \otimes (1 - c_i) = n \cdot \sum_i c_i \otimes (1 - c_i)`.

Now let $`m \ne 0` be the multiplier and suppose every $`X^m - a` splits. Placing the identity
above, with $`m` in place of $`n`, in two neighbouring entries of a pure tensor shows that every
Steinberg relation module $`R_n \subseteq U^{\otimes n}` of
{name}`TauCeti.MilnorK.steinbergRelations` is $`m`-divisible. By
{name}`TauCeti.MilnorK.degreeEquiv`, $`K_n^M(R)` is the quotient $`U^{\otimes n} / R_n`. For
$`n \ge 2` the tensor power has at least two $`m`-divisible factors, so multiplication by $`m` is
bijective on it ({module}`TauCeti.LinearAlgebra.PiTensorProduct.Divisible`), and it stays bijective
on the quotient by the $`m`-divisible submodule $`R_n`
({module}`TauCeti.RingTheory.Regular.IsSMulRegular`). Over a field of characteristic $`p` the roots
of $`X^p - a` all coincide, and the argument uses them with their multiplicity. Degree one is
genuinely excluded: $`F^x` is divisible but contains the roots of unity.

More elementarily, a product $`\{b^m\} y` is $`m (\{b\} y)`. So if every element of a set $`S` of
units is an $`m`-th power, the subgroup $`S \cdot K_n^M(R)` spanned by the products $`\{a\} y` with
$`a \in S` lies in $`m K_{n+1}^M(R)`. When $`m` is invertible in the residue field of a henselian
discretely valued field, its principal units are $`m`-th powers, and this gives the rigidity of its
Milnor K-groups modulo $`m`.

## Main results

* {forward}`TauCeti.MilnorK.exists_nsmul_eq_of_mem_span_mul`: if every element of $`S` is an $`m`-th
  power, then $`S \cdot K_n^M(R) \subseteq m K_{n+1}^M(R)`.
* {forward}`TauCeti.exists_ofMul_tmul_ofMul_eq_nsmul_sum`: if $`a + b = 1` and $`X^n - a` splits,
  then $`a \otimes b = n \cdot \sum_i c_i \otimes d_i` for finitely many unit pairs with
  $`c_i + d_i = 1` and $`c_i^n = a`; here $`n` is the multiplier.
* {forward}`TauCeti.MilnorK.steinbergRelations_le_smul`: if every $`X^m - a` splits, the Steinberg
  relation modules $`R_n` are $`m`-divisible.
* {forward}`TauCeti.MilnorK.bijective_nsmul_degree`: if every $`X^m - a` splits, multiplication by
  $`m \ne 0` is bijective on $`K_n^M(R)` for $`n \ge 2`.
* {forward}`TauCeti.MilnorK.bijective_nsmul_degree_of_isAlgClosed`: the Milnor K-groups of an
  algebraically closed field are uniquely divisible in degrees at least two.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Proposition 6.4.1, Example 7.2(b) and Exercise 7.3.
-/

public section

open Polynomial
open scoped TensorProduct Pointwise

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- *Root factorization of a Steinberg tensor.* Let $`a, b` be units of a commutative ring with
$`a + b = 1`, and suppose $`X^n - a` splits for some $`n \ne 0`. Then in
{lean}`Additive Rˣ ⊗[ℤ] Additive Rˣ` the Steinberg tensor $`a \otimes b` is {lean}`n` times a finite
sum of Steinberg tensors $`c \otimes d` of unit pairs with $`c + d = 1` and $`c^n = a`. -/
theorem exists_ofMul_tmul_ofMul_eq_nsmul_sum {n : ℕ} (hn : n ≠ 0) {a b : Rˣ}
    (hab : (a : R) + b = 1) (hsplit : (X ^ n - C (a : R)).Splits) :
    ∃ s : Multiset (Rˣ × Rˣ), (∀ x ∈ s, (x.1 : R) + x.2 = 1 ∧ x.1 ^ n = a) ∧
      Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b =
        n • (s.map fun x ↦ Additive.ofMul x.1 ⊗ₜ[ℤ] Additive.ofMul x.2).sum := by
  classical
  -- A factorization `Xⁿ - a = ∏ (X - c)`, with the roots `c` counted with multiplicity.
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.1 hsplit
  rw [(monic_X_pow_sub_C (a : R) hn).leadingCoeff, C_1, one_mul] at hm
  have heval (x : R) : x ^ n - a = (m.map (x - ·)).prod := by
    simpa [eval_multiset_prod, Multiset.map_map, Function.comp_def] using congrArg (eval x) hm
  have hpow (c : R) (hc : c ∈ m) : c ^ n = a := by
    rw [← sub_eq_zero, heval]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨c, hc, sub_self c⟩)
  -- Evaluating the factorization at `1` gives `b = ∏ (1 - c)`.
  have hprod : (m.map (1 - ·)).prod = (b : R) := by
    rw [← heval, one_pow, ← hab, add_sub_cancel_left]
  -- Every root is a unit, since its `n`th power is the unit `a`.
  lift m to Multiset Rˣ using fun c hc ↦ (isUnit_pow_iff hn).1 (hpow c hc ▸ a.isUnit)
  simp only [Multiset.map_map, Function.comp_def] at hprod
  replace hpow (c : Rˣ) (hc : c ∈ m) : c ^ n = a :=
    Units.ext (by simpa using hpow c (Multiset.mem_map_of_mem _ hc))
  -- Every `1 - c` divides the unit `b`, so it is a unit `d c`.
  have hunit (c : Rˣ) (hc : c ∈ m) : ∃ d : Rˣ, (d : R) = 1 - c :=
    isUnit_of_dvd_unit (Multiset.dvd_prod (Multiset.mem_map_of_mem (fun c : Rˣ ↦ 1 - (c : R)) hc))
      (hprod ▸ b.isUnit)
  choose! d hd using hunit
  have hb : b = (m.map d).prod := Units.ext <| by
    rw [← hprod, ← Units.coeHom_apply, map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun c hc ↦ (hd c hc).symm)
  refine ⟨m.map fun c ↦ (c, d c), ?_, ?_⟩
  · simp only [Multiset.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨by simp [hd c hc], hpow c hc⟩
  · simp only [hb, ofMul_multiset_prod, TensorProduct.tmul_multiset_sum, Multiset.map_map,
      Function.comp_def, ← Multiset.sum_map_nsmul]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun c hc ↦ ?_)
    rw [← hpow c hc, ofMul_pow, TensorProduct.smul_tmul']

namespace MilnorK

open Function

/-- If every element of a set {lean}`S` of units is an {lean}`m`-th power, then
$`S \cdot K_n^M(R) \subseteq m K_{n+1}^M(R)`: every sum of products $`\{a\} y` with $`a \in S` and
$`y \in K_n^M(R)` is {lean}`m` times an element of $`K_{n+1}^M(R)`. -/
theorem exists_nsmul_eq_of_mem_span_mul {S : Set Rˣ} {m : ℕ} (hS : ∀ a ∈ S, ∃ b, b ^ m = a)
    {n : ℕ} {x : MilnorK R} (hx : x ∈ Submodule.span ℤ (ofUnit '' S) * degree R n) :
    ∃ y ∈ degree R (n + 1), m • y = x := by
  refine Submodule.mul_induction_on hx (fun z hz w hw ↦ ?_) fun x x' ⟨y, hy, hyx⟩ ⟨y', hy', hyx'⟩ ↦
    ⟨y + y', add_mem hy hy', by rw [smul_add, hyx, hyx']⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := hS a ha
    refine ⟨ofUnit b * w, ?_, by rw [ofUnit_pow, smul_mul_assoc]⟩
    simpa [add_comm] using SetLike.mul_mem_graded (ofUnit_mem_degree_one b) hw
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add z z' _ _ h h' =>
    obtain ⟨y, hy, hyx⟩ := h
    obtain ⟨y', hy', hyx'⟩ := h'
    exact ⟨y + y', add_mem hy hy', by rw [smul_add, hyx, hyx', add_mul]⟩
  | smul r z _ h =>
    obtain ⟨y, hy, hyx⟩ := h
    exact ⟨r • y, zsmul_mem hy r, by rw [smul_comm, hyx, smul_mul_assoc]⟩

/-- If $`X^m - a` splits for every unit $`a`, the Steinberg relation modules are
{lean}`m`-divisible. -/
theorem steinbergRelations_le_smul {m : ℕ} (hm : m ≠ 0)
    (hsplit : ∀ a : Rˣ, (X ^ m - C (a : R)).Splits) (n : ℕ) :
    steinbergRelations R n ≤ (m : ℤ) • steinbergRelations R n := by
  conv_lhs => rw [steinbergRelations_eq_span]
  rw [Submodule.span_le]
  rintro _ ⟨f, i, hi, h, rfl⟩
  set i' : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  set j' : Fin n := ⟨i + 1, hi⟩
  have hij : i' ≠ j' := by simp [i', j', Fin.ext_iff]
  obtain ⟨s, hs, hsum⟩ := exists_ofMul_tmul_ofMul_eq_nsmul_sum hm h (hsplit _)
  -- Place both sides of `hsum` into the entries `i` and `i + 1` of the pure tensor of `f`.
  have key := congrArg (TensorProduct.lift
    ((PiTensorProduct.tprod ℤ).toLinearMap₂ (fun k ↦ Additive.ofMul (f k)) hij)) hsum
  simp only [TensorProduct.lift.tmul, MultilinearMap.toLinearMap₂_apply, update_eq_self,
    map_nsmul, map_multiset_sum, Multiset.map_map] at key
  rw [key, ← natCast_zsmul]
  refine Submodule.smul_mem_pointwise_smul _ _ _ (multiset_sum_mem _ ?_)
  simp only [Multiset.mem_map, comp_apply, TensorProduct.lift.tmul,
    MultilinearMap.toLinearMap₂_apply]
  rintro _ ⟨x, hx, rfl⟩
  have e : update (update (fun k ↦ Additive.ofMul (f k)) j' (Additive.ofMul x.2)) i'
      (Additive.ofMul x.1) = fun k ↦ Additive.ofMul (update (update f j' x.2) i' x.1 k) :=
    (congrArg (update · i' _) (comp_update Additive.ofMul f j' x.2).symm).trans
      (comp_update Additive.ofMul _ i' x.1).symm
  rw [e]
  exact tprod_mem_steinbergRelations (update (update f j' x.2) i' x.1) i hi (by
    simpa [i', j', update_apply, Fin.ext_iff] using (hs x hx).1)

/-- *Unique divisibility of Milnor K-groups.* If every polynomial $`X^m - a`, $`a` a unit, splits,
then multiplication by $`m \ne 0` is bijective on the Milnor K-group $`K_n^M(R)` of every degree
$`n \ge 2`. -/
theorem bijective_nsmul_degree {m : ℕ} (hm : m ≠ 0)
    (hsplit : ∀ a : Rˣ, (X ^ m - C (a : R)).Splits) {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective fun x : degree R n ↦ m • x := by
  have hU : Function.Surjective fun u : Additive Rˣ ↦ (m : ℤ) • u := fun u ↦ by
    obtain ⟨v, hv : v ^ m = u.toMul⟩ := Units.exists_pow_eq_of_splits hm (hsplit u.toMul)
    exact ⟨Additive.ofMul v, by dsimp only; rw [natCast_zsmul, ← ofMul_pow, hv, ofMul_toMul]⟩
  -- Multiplication by `m` is bijective on `T_n` and `R_n` is `m`-divisible, so it is bijective on
  -- the quotient `T_n / R_n`.
  have hQ : Function.Bijective
      fun q : (⨂[ℤ]^n (Additive Rˣ)) ⧸ steinbergRelations R n ↦ (m : ℤ) • q := by
    refine ⟨(PiTensorProduct.isSMulRegular_of_surjective_smul (i₀ := ⟨0, by omega⟩)
      (i₁ := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) hU hU).quotient_of_le_smul
      (steinbergRelations_le_smul hm hsplit n), fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨y, rfl⟩ := PiTensorProduct.surjective_smul_of_surjective ⟨0, by omega⟩ hU x
    exact ⟨Submodule.Quotient.mk y, (Submodule.Quotient.mk_smul _ _ _).symm⟩
  have h : (fun x : degree R n ↦ m • x) =
      degreeEquiv R n ∘ (fun q ↦ (m : ℤ) • q) ∘ (degreeEquiv R n).symm := by
    ext x
    simp
  rw [h]
  exact (degreeEquiv R n).bijective.comp (hQ.comp (degreeEquiv R n).symm.bijective)

/-- *Milnor K-groups of an algebraically closed field are uniquely divisible* in every degree
$`n \ge 2`: multiplication by every $`m \ne 0` is bijective on $`K_n^M(F)`. -/
theorem bijective_nsmul_degree_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F] {m : ℕ}
    (hm : m ≠ 0) {n : ℕ} (hn : 2 ≤ n) : Function.Bijective fun x : degree F n ↦ m • x :=
  bijective_nsmul_degree hm (fun _ ↦ IsAlgClosed.splits _) hn

end MilnorK

end TauCeti
