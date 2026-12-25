/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CubicAlgebra.Index.Form
public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.Basic
public import TauCeti.RingTheory.IntegralOrder.LocalMaximality
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Davenport–Heilbronn sets and local cubic maximality

The integral sieve $`U_p` ({forward_lean}`TauCeti.Cubic.davenportHeilbronnSet p`) is defined in
{module}`TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.Basic`.

The main result is the *Davenport–Heilbronn criterion*: the cubic ring $`R(f)` of an integral binary
cubic form $`f` is maximal at a prime $`p` exactly when $`f \in U_p`. More generally, a commutative
ring $`A` with a $`\mathbb{Z}`-basis $`\langle1, c 1, c 2\rangle` is maximal at $`p` exactly when
the index form of the basis lies in $`U_p`. Maximality at $`p` is tested on ideals
({name}`TauCeti.IntegralOrder.isMaximalAt_iff_forall_ideal`): $`A` fails to be maximal at $`p`
exactly when an ideal $`J \supsetneq p A` has $`J \cdot J \subseteq p(J)`, that is when $`p^{-1} J`
is an overring. If $`f \notin U_p`, such an ideal is $`(p, \omega, \theta)` when $`p \mid f` and
$`(p, \omega)` in a basis with $`p^2 \mid a` and $`p \mid b`; these give the overrings
$`\mathbb{Z} + \mathbb{Z} (\omega / p) + \mathbb{Z} (\theta / p)` and
$`\mathbb{Z} + \mathbb{Z} (\omega / p) + \mathbb{Z} \theta`. Conversely an element of such a $`J`
outside $`p A` can be moved to the second vector of a basis, and the multiplication table in that
basis puts the index form outside $`U_p`.

## Main results

* {forward}`Module.Basis.isMaximalAt_iff_indexForm_mem_davenportHeilbronnSet`: a ring with a
  $`\mathbb{Z}`-basis $`\langle1, c 1, c 2\rangle` is maximal at $`p` iff the index form of the
  basis lies in $`U_p`.
* {forward}`Cubic.CubicAlgebra.isMaximalAt_iff_mem_davenportHeilbronnSet`: $`R(f)` is maximal at
  $`p` iff $`f \in U_p`.
* {forward}`Module.Basis.exists_basis_indexForm_dvd_of_not_isMaximalAt`: nonmaximal cubic rings have
  small overrings; if $`A` is not maximal at $`p`, some basis $`\langle1, c' 1, c' 2\rangle` has
  index form divisible by $`p`, or with $`p^2 \mid a` and $`p \mid b`.
* {forward}`Cubic.CubicAlgebra.exists_ideal_mul_self_le_span_mul_of_dvd_coeffs`,
  {forward}`Cubic.CubicAlgebra.exists_ideal_mul_self_le_span_mul_of_sq_dvd_a_of_dvd_b`: the ideals
  $`(p, \omega, \theta)` and $`(p, \omega)` of $`R(f)` giving those overrings.

## References

* H. Davenport and H. Heilbronn, _On the density of discriminants of cubic fields. II_, Proc. Roy.
  Soc. London Ser. A *322* (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. *193* (2013), 439–499, §3: Lemma 13 and Theorem 14.
-/
public section

open scoped MatrixGroups Pointwise

open Module TauCeti.Cubic TauCeti.IntegralOrder

namespace Module.Basis

variable {A : Type*} [CommRing A] (c : Basis (Fin 3) ℤ A) {p : ℕ} {J : Ideal A}

/-- If $`J \cdot J \subseteq p(J)`, the product of two elements of {lean}`J` is $`p t`,
coordinatewise. -/
private theorem exists_repr_mul_eq (hmul : J * J ≤ Ideal.span {(p : A)} * J) {x y : A}
    (hx : x ∈ J) (hy : y ∈ J) : ∃ t : A, ∀ i, c.repr (x * y) i = p * c.repr t i := by
  obtain ⟨t, -, ht⟩ := Ideal.mem_span_singleton_mul.1 (hmul (Ideal.mul_mem_mul hx hy))
  exact ⟨t, fun i ↦ by rw [← ht, ← map_natCast (algebraMap ℤ A) p, repr_smul']⟩

variable {c} (hc : c 0 = 1)
include hc

/-- If $`J \cdot J \subseteq p(J)` and {lean}`J` contains {lean}`c 1` and {lean}`c 2`, then
{lean}`p` divides the index form of {lean}`c`: every product of {lean}`c 1` and {lean}`c 2` lies in
$`p A`. -/
private theorem dvd_indexForm_of_mem (hmul : J * J ≤ Ideal.span {(p : A)} * J) (h1 : c 1 ∈ J)
    (h2 : c 2 ∈ J) :
    (p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧ (p : ℤ) ∣ c.indexForm.c ∧
      (p : ℤ) ∣ c.indexForm.d := by
  have key {x y : A} (hx : x ∈ J) (hy : y ∈ J) (i : Fin 3) : (p : ℤ) ∣ c.repr (x * y) i := by
    obtain ⟨t, ht⟩ := exists_repr_mul_eq c hmul hx hy
    exact ⟨_, ht i⟩
  rw [c.indexForm_eq_neg_cubicForm hc]
  simp only [dvd_neg, cubicForm_a, cubicForm_b, cubicForm_c, cubicForm_d]
  exact ⟨key h1 h1 2, (key h1 h1 1).sub ((key h1 h2 2).mul_left 2),
    ((key h1 h2 1).mul_left 2).sub (key h2 h2 2), key h2 h2 1⟩

/-- If $`J \ni p` satisfies $`J \cdot J \subseteq p(J)` and contains {lean}`c 1` and an element
whose coordinate along {lean}`c 2` is prime to {lean}`p`, then {lean}`p` divides the index form of
{lean}`c`. -/
private theorem dvd_indexForm_of_not_dvd (hp : p.Prime) (hpJ : (p : A) ∈ J)
    (hmul : J * J ≤ Ideal.span {(p : A)} * J) (h1 : c 1 ∈ J) {y : A} (hy : y ∈ J)
    (hy2 : ¬ (p : ℤ) ∣ c.repr y 2) :
    (p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧ (p : ℤ) ∣ c.indexForm.c ∧
      (p : ℤ) ∣ c.indexForm.d := by
  obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hy2
  -- `J` contains the translate `c 2 + σ` of `c 2`, for `σ = v y₀`
  have h2 : c 2 + ((v * c.repr y 0 : ℤ) : A) ∈ J := by
    have key : c 2 + ((v * c.repr y 0 : ℤ) : A) =
        v * y - (v * c.repr y 1 : ℤ) * c 1 + u * c 2 * p := by
      linear_combination (norm := (push_cast; ring1))
        (-(v : A)) * c.eq_intCast_add_mul hc y - c 2 * congrArg (Int.cast : ℤ → A) huv
    rw [key]
    exact J.add_mem (J.sub_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ h1))
      (J.mul_mem_left _ hpJ)
  -- translating `c 2` by a scalar does not change the index form
  obtain ⟨c', hc'0, hc'1, hc'2, hI⟩ := c.exists_basis_indexForm_eq_smul hc 1 0 (v * c.repr y 0)
  rw [one_smul] at hI
  rw [← hI]
  refine dvd_indexForm_of_mem hc'0 hmul (by simpa [hc'1] using h1) ?_
  rw [hc'2]
  simpa [add_comm] using h2

/-- If $`J \ni p` satisfies $`J \cdot J \subseteq p(J)` and contains {lean}`c 1`, then either
{lean}`p` divides the index form of {lean}`c`, or $`p^2 \mid a` and $`p \mid b` for its first two
coefficients. -/
private theorem dvd_indexForm_or (hp : p.Prime) (hpJ : (p : A) ∈ J)
    (hmul : J * J ≤ Ideal.span {(p : A)} * J) (h1 : c 1 ∈ J) :
    ((p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧ (p : ℤ) ∣ c.indexForm.c ∧
      (p : ℤ) ∣ c.indexForm.d) ∨ ((p : ℤ) ^ 2 ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b) := by
  -- `c 1 * c 1 = p t` with `t ∈ J`
  obtain ⟨t, ht, htJ⟩ := Ideal.mem_span_singleton_mul.1 (hmul (Ideal.mul_mem_mul h1 h1))
  by_cases ht2 : (p : ℤ) ∣ c.repr t 2
  swap
  · exact .inl (dvd_indexForm_of_not_dvd hc hp hpJ hmul h1 ht ht2)
  have hq : c 1 * c 2 ∈ J := J.mul_mem_right _ h1
  by_cases hq2 : (p : ℤ) ∣ c.repr (c 1 * c 2) 2
  swap
  · exact .inl (dvd_indexForm_of_not_dvd hc hp hpJ hmul h1 hq hq2)
  exact .inr (sq_dvd_indexForm_a_and_dvd_b_of_mul_self_eq hc htJ ht2 hq2)

/-- An ideal $`J \supsetneq p A` with $`J \cdot J \subseteq p(J)` forces the index form of {lean}`c`
out of $`U_p`: a vector of {lean}`J` outside $`p A` becomes the second vector of a new basis, to
which {name}`dvd_indexForm_or` applies. -/
private theorem indexForm_notMem_davenportHeilbronnSet (hp : p.Prime)
    (hJ : Ideal.span {(p : A)} ≤ J) (hmul : J * J ≤ Ideal.span {(p : A)} * J)
    (hne : J ≠ Ideal.span {(p : A)}) : c.indexForm ∉ davenportHeilbronnSet p := by
  obtain ⟨u, huJ, hu⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hJ (Ne.symm hne))
  have hp' : (p : A) ∈ J := hJ (Ideal.mem_span_singleton_self _)
  -- move `u` to the second vector of a new basis
  obtain ⟨g, c', -, hc'0, -, h1, hI⟩ := exists_basis_apply_one_mem hc hp hp' hmul huJ hu
  rw [← smul_mem_davenportHeilbronnSet_iff g, ← hI]
  intro hmem
  rcases dvd_indexForm_or hc'0 hp hp' hmul h1 with h | h
  · exact (mem_davenportHeilbronnSet_iff.1 hmem).1 h
  · exact (mem_davenportHeilbronnSet_iff.1 hmem).2 1 (by simpa using h)

end Module.Basis

namespace Cubic.CubicAlgebra

variable {p : ℕ}

open Module.Basis in
/-- If $`p^2 \mid a` and $`p \mid b`, the ideal $`(p, \omega)` of $`R(f)` lies strictly above
$`p R(f)` and has $`J \cdot J \subseteq p(J)`: the lattice
$`\mathbb{Z} + \mathbb{Z} (\omega / p) + \mathbb{Z} \theta` is an overring. -/
theorem exists_ideal_mul_self_le_span_mul_of_sq_dvd_a_of_dvd_b (Q : Cubic ℤ) (hp : p.Prime)
    (ha : (p : ℤ) ^ 2 ∣ Q.a) (hb : (p : ℤ) ∣ Q.b) :
    ∃ J : Ideal Q.CubicAlgebra, Ideal.span {(p : Q.CubicAlgebra)} ≤ J ∧
      J * J ≤ Ideal.span {(p : Q.CubicAlgebra)} * J ∧ J ≠ Ideal.span {(p : Q.CubicAlgebra)} := by
  obtain ⟨J, -, hJ, hmul, hrel⟩ := exists_ideal_of_sq_dvd_a_of_dvd_b (p := p) (d := basis Q)
    basis_zero (by rw [basis_one, basis_two, omega_mul_theta]) (by rwa [cubicForm_basis])
    (by rwa [cubicForm_basis])
  refine ⟨J, hJ, hmul, fun h ↦ hp.one_lt.ne' ?_⟩
  rw [← hrel, h, AddSubgroup.relIndex_self]

open Module.Basis in
/-- If {lean}`p` divides every coefficient, the ideal $`(p, \omega, \theta)` of $`R(f)` lies
strictly above $`p R(f)` and has $`J \cdot J \subseteq p(J)`: the lattice
$`\mathbb{Z} + \mathbb{Z} (\omega / p) + \mathbb{Z} (\theta / p)` is an overring. -/
theorem exists_ideal_mul_self_le_span_mul_of_dvd_coeffs (Q : Cubic ℤ) (hp : p.Prime)
    (ha : (p : ℤ) ∣ Q.a) (hb : (p : ℤ) ∣ Q.b) (hc : (p : ℤ) ∣ Q.c) (hd : (p : ℤ) ∣ Q.d) :
    ∃ J : Ideal Q.CubicAlgebra, Ideal.span {(p : Q.CubicAlgebra)} ≤ J ∧
      J * J ≤ Ideal.span {(p : Q.CubicAlgebra)} * J ∧ J ≠ Ideal.span {(p : Q.CubicAlgebra)} := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  set J := Ideal.span {(p : Q.CubicAlgebra), ω Q, θ Q}
  have hmem (x y z : Q.CubicAlgebra) : x * p + y * ω Q + z * θ Q ∈ J :=
    J.add_mem (J.add_mem (J.mul_mem_left _ (Ideal.subset_span (by simp)))
      (J.mul_mem_left _ (Ideal.subset_span (by simp))))
      (J.mul_mem_left _ (Ideal.subset_span (by simp)))
  refine ⟨J, Ideal.span_mono (by simp), ?_, fun h ↦ ?_⟩
  · rw [Ideal.span_mul_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    refine Ideal.mem_span_singleton_mul.2 ?_
    -- each product of two generators is `p` times an element of `J`
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> beta_reduce
    · exact ⟨_, hmem 1 0 0, by ring⟩
    · exact ⟨_, hmem 0 1 0, by ring⟩
    · exact ⟨_, hmem 0 0 1, by ring⟩
    · exact ⟨_, hmem 0 1 0, by ring⟩
    · refine ⟨_, hmem (-(a * c : ℤ)) b (-a), ?_⟩
      rw [omega_mul_omega, ha, hb, hc]
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
      push_cast
      ring
    · refine ⟨_, hmem (-(a * d : ℤ)) 0 0, ?_⟩
      rw [omega_mul_theta, ha, hd]
      simp only [algebraMap_int_eq, eq_intCast]
      push_cast
      ring
    · exact ⟨_, hmem 0 0 1, by ring⟩
    · refine ⟨_, hmem (-(a * d : ℤ)) 0 0, ?_⟩
      rw [mul_comm (θ Q), omega_mul_theta, ha, hd]
      simp only [algebraMap_int_eq, eq_intCast]
      push_cast
      ring
    · refine ⟨_, hmem (-(b * d : ℤ)) d (-c), ?_⟩
      rw [theta_mul_theta, hb, hc, hd]
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
      push_cast
      ring
  · refine (basis Q).notMem_span_algebraMap_of_repr_eq_one (Nat.prime_iff_prime_int.1 hp).not_isUnit
      (x := ω Q) (i := 1) (by simp [basis_repr]) ?_
    rw [map_natCast, ← h]
    exact Ideal.subset_span (by simp)

/-- If {lean}`p` divides every coefficient of $`f`, or $`p^2 \mid a` and $`p \mid b`, then $`R(f)`
is not maximal at {lean}`p`. -/
private theorem not_isMaximalAt_of_dvd (Q : Cubic ℤ) (hp : p.Prime)
    (h : ((p : ℤ) ∣ Q.a ∧ (p : ℤ) ∣ Q.b ∧ (p : ℤ) ∣ Q.c ∧ (p : ℤ) ∣ Q.d) ∨
      ((p : ℤ) ^ 2 ∣ Q.a ∧ (p : ℤ) ∣ Q.b)) :
    ¬ IsMaximalAt (p : ℤ) Q.CubicAlgebra := by
  obtain ⟨J, hJ, hmul, hne⟩ := h.elim
    (fun ⟨ha, hb, hc, hd⟩ ↦ exists_ideal_mul_self_le_span_mul_of_dvd_coeffs Q hp ha hb hc hd)
    fun ⟨ha, hb⟩ ↦ exists_ideal_mul_self_le_span_mul_of_sq_dvd_a_of_dvd_b Q hp ha hb
  rw [isMaximalAt_natCast_iff_forall_ideal hp.ne_zero]
  exact fun h ↦ hne (h J hJ hmul)

end Cubic.CubicAlgebra

namespace Module.Basis

variable {A : Type*} [CommRing A] {c : Basis (Fin 3) ℤ A} (hc : c 0 = 1) {p : ℕ}
include hc

/-- If the index form of a basis {lean}`c` with first vector $`1` lies outside
{lean}`davenportHeilbronnSet p`, some basis with first vector $`1` has index form divisible by
{lean}`p`, or with $`p^2 \mid a` and $`p \mid b`: either {lean}`c` itself, or a basis realising a
$`\operatorname{GL}_2(\mathbb{Z})`-translate of its index form. -/
private theorem exists_basis_of_indexForm_notMem (h : c.indexForm ∉ davenportHeilbronnSet p) :
    ∃ c' : Basis (Fin 3) ℤ A, c' 0 = 1 ∧
      (((p : ℤ) ∣ c'.indexForm.a ∧ (p : ℤ) ∣ c'.indexForm.b ∧ (p : ℤ) ∣ c'.indexForm.c ∧
        (p : ℤ) ∣ c'.indexForm.d) ∨
        ((p : ℤ) ^ 2 ∣ c'.indexForm.a ∧ (p : ℤ) ∣ c'.indexForm.b)) := by
  by_cases hall : (p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧
      (p : ℤ) ∣ c.indexForm.c ∧ (p : ℤ) ∣ c.indexForm.d
  · exact ⟨c, hc, .inl hall⟩
  have hg : ¬ ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • c.indexForm).a ∧
      (p : ℤ) ∣ (g • c.indexForm).b) :=
    fun hg ↦ h (mem_davenportHeilbronnSet_iff.2 ⟨hall, hg⟩)
  push Not at hg
  obtain ⟨g, hg⟩ := hg
  obtain ⟨c', hc'0, -, -, hI⟩ := c.exists_basis_indexForm_eq_smul hc g 0 0
  exact ⟨c', hc'0, .inr (hI ▸ hg)⟩

/-- If the index form of a basis with first vector $`1` lies outside
{lean}`davenportHeilbronnSet p`, then {lean}`A` is not maximal at {lean}`p`. -/
private theorem not_isMaximalAt_of_indexForm_notMem (hp : p.Prime)
    (h : c.indexForm ∉ davenportHeilbronnSet p) : ¬ IsMaximalAt (p : ℤ) A := by
  -- a basis `c'` with first vector `1` whose index form has `p ∣ f` or `p ^ 2 ∣ a`, `p ∣ b`
  obtain ⟨c', hc'0, hI⟩ := exists_basis_of_indexForm_notMem hc h
  -- `A` is the cubic algebra of the form read off the normalization of `c'`
  have e := (c'.cubicNormalize hc'0).cubicAlgEquiv (c'.cubicNormalize_zero hc'0)
    (c'.cubicNormalize_one_mul_cubicNormalize_two hc'0)
  rw [← isMaximalAt_congr e]
  refine Cubic.CubicAlgebra.not_isMaximalAt_of_dvd _ hp ?_
  rw [cubicForm_cubicNormalize]
  rw [c'.indexForm_eq_neg_cubicForm hc'0] at hI
  simpa only [dvd_neg] using hI

/-- *The Davenport–Heilbronn criterion.* Let {lean}`A` be a commutative ring with a
$`\mathbb{Z}`-basis {lean}`c` whose first vector is $`1`, and {lean}`p` a prime. Then {lean}`A` is
maximal at {lean}`p` exactly when the index form of {lean}`c` lies in the Davenport–Heilbronn set
$`U_p`: it is nonzero modulo {lean}`p`, and no $`\operatorname{GL}_2(\mathbb{Z})`-translate has
$`p^2 \mid a` and $`p \mid b`. -/
theorem isMaximalAt_iff_indexForm_mem_davenportHeilbronnSet (hp : p.Prime) :
    IsMaximalAt (p : ℤ) A ↔ c.indexForm ∈ davenportHeilbronnSet p := by
  refine ⟨fun h ↦ by_contra fun h' ↦ not_isMaximalAt_of_indexForm_notMem hc hp h' h,
    fun h ↦ ?_⟩
  have := Module.Free.of_basis c
  have := Module.Finite.of_basis c
  rw [isMaximalAt_natCast_iff_forall_ideal hp.ne_zero]
  exact fun J hJ hmul ↦ by_contra fun hne ↦
    indexForm_notMem_davenportHeilbronnSet hc hp hJ hmul hne h

/-- *Nonmaximal cubic rings have small overrings.* Let {lean}`A` be a commutative ring with a
$`\mathbb{Z}`-basis {lean}`c` whose first vector is $`1`, and {lean}`p` a prime. If {lean}`A` is not
maximal at {lean}`p`, then {lean}`A` has a $`\mathbb{Z}`-basis $`\langle1, c' 1, c' 2\rangle` whose
index form either has every coefficient divisible by {lean}`p`, or has $`p^2 \mid a` and
$`p \mid b`. In the cubic ring of that form, the ideals of
{name}`Cubic.CubicAlgebra.exists_ideal_mul_self_le_span_mul_of_dvd_coeffs` and
{name}`Cubic.CubicAlgebra.exists_ideal_mul_self_le_span_mul_of_sq_dvd_a_of_dvd_b` give the overrings
$`\mathbb{Z} + \mathbb{Z} (\omega / p) + \mathbb{Z} (\theta / p)` and
$`\mathbb{Z} + \mathbb{Z} (\omega / p) + \mathbb{Z} \theta`. -/
theorem exists_basis_indexForm_dvd_of_not_isMaximalAt (hp : p.Prime)
    (h : ¬ IsMaximalAt (p : ℤ) A) :
    ∃ c' : Basis (Fin 3) ℤ A, c' 0 = 1 ∧
      (((p : ℤ) ∣ c'.indexForm.a ∧ (p : ℤ) ∣ c'.indexForm.b ∧ (p : ℤ) ∣ c'.indexForm.c ∧
        (p : ℤ) ∣ c'.indexForm.d) ∨
        ((p : ℤ) ^ 2 ∣ c'.indexForm.a ∧ (p : ℤ) ∣ c'.indexForm.b)) :=
  exists_basis_of_indexForm_notMem hc
    (mt (isMaximalAt_iff_indexForm_mem_davenportHeilbronnSet hc hp).2 h)

end Module.Basis

namespace Cubic.CubicAlgebra

/-- *The Davenport–Heilbronn criterion for $`R(f)`.* For an integral binary cubic form $`f` and a
prime {lean}`p`, the cubic ring $`R(f)` is maximal at {lean}`p` exactly when $`f` lies in $`U_p`. -/
theorem isMaximalAt_iff_mem_davenportHeilbronnSet {p : ℕ} (P : Cubic ℤ) (hp : p.Prime) :
    IsMaximalAt (p : ℤ) P.CubicAlgebra ↔ P ∈ davenportHeilbronnSet p := by
  rw [(negBasis P).isMaximalAt_iff_indexForm_mem_davenportHeilbronnSet negBasis_zero hp,
    indexForm_negBasis]

/-- `x³ + 2y³` has discriminant `-108`, not divisible by `25`, so `ℤ[∛2]` is maximal at `5`. -/
example : IsMaximalAt ((5 : ℕ) : ℤ) (⟨1, 0, 0, 2⟩ : Cubic ℤ).CubicAlgebra := by
  rw [isMaximalAt_iff_mem_davenportHeilbronnSet _ (by decide)]
  exact mem_davenportHeilbronnSet_of_not_sq_dvd_discr (by simp [Cubic.discr])

/-- `x³ + y³` fails the test at `3`: after `y ↦ y - x` it becomes `3x²y - 3xy² + y³`. So
`ℤ[x]/(x³ + 1)` is not maximal at `3`. -/
example : ¬ IsMaximalAt ((3 : ℕ) : ℤ) (⟨1, 0, 0, 1⟩ : Cubic ℤ).CubicAlgebra := by
  rw [isMaximalAt_iff_mem_davenportHeilbronnSet _ Nat.prime_three]
  intro h
  refine (mem_davenportHeilbronnSet_iff.1 h).2
    (Matrix.GeneralLinearGroup.mk'' !![1, -1; 0, 1] (by simp [Matrix.det_fin_two])) ?_
  simp [Cubic.smul_a, Cubic.smul_b]

end Cubic.CubicAlgebra
