/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Analysis.Normed.MulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Rescaling power series

This file records general facts about Mathlib's coefficientwise rescaling
{name}`PowerSeries.rescale` of power series.

A series $`f = a X + a_2 X^2 + \cdots` without constant term, rescaled by a multiple $`c` of its
linear coefficient $`a`, is divisible by $`a c`, with a quotient whose linear coefficient is $`1`:

$`f(c X) = a c \cdot g(X)`, $`g(X) = X + a_2 (c / a) X^2 + a_3 (c / a) c X^3 + \cdots`.

Over a complete local ring, $`g` then has a compositional inverse, so the values of $`f` on $`c I`
are exactly $`a c I` for an adic ideal $`I`. This is how multiplication by an integer $`n` on a
formal group is analysed deep inside the maximal ideal of a discrete valuation ring. When left
multiplication by $`u` scales every norm by $`\|u\|` and $`\|u\| s = r`, rescaling by $`u`
transports weighted coefficient norms at radius $`r` to weighted coefficient norms at radius $`s`.

A series $`q` with constant term $`1` that satisfies the functional equation $`q(\omega X) = q(X)^N`
is $`1` as soon as no positive power of $`\omega` equals $`N` and nonzero elements of $`R` cancel:
if $`q \ne 1`, write $`q = 1 + X^n W` with $`n \ge 1` and $`W(0) \ne 0`; the coefficient of $`X^n`
is $`\omega^n W(0)` on the left and $`N W(0)` on the right.

A series $`f` satisfies the eigen-equation $`f(c X) = a f(X)` exactly when $`c^n = a` for each index
$`n` at which $`f` has a nonzero coefficient, provided nonzero elements cancel. The normed-ring
case, $`c \ne 0` and $`\|c\| \ne 1`, is in
{module -checked}`TauCeti.RingTheory.PowerSeries.Rescale.Norm`.

## Main results

* {forward}`PowerSeries.rescale_C`: rescaling the variable fixes constant power series.
* {forward}`PowerSeries.rescale_neg_one_rescale_neg_one`: rescaling the variable by $`-1` is an
  involution.
* {forward}`PowerSeries.constantCoeff_rescale`: rescaling the variable keeps the constant
  coefficient.
* {forward}`PowerSeries.constantCoeff_evalNegHom`: negating the variable keeps the constant
  coefficient.
* {forward}`PowerSeries.rescale_smul`, {forward}`PowerSeries.evalNegHom_smul`: rescaling and
  negating the variable commute with scalar multiplication.
* {forward}`PowerSeries.rescale_subst_eq_subst_rescale`: if $`T(a X) = c \cdot V`, then
  $`F(T(a X)) = F(c X)(V)`.
* {forward}`PowerSeries.exists_rescale_eq_C_mul`: $`f(c X) = a c \cdot g(X)` with
  $`g(X) = X + \cdots` when $`f` has no constant term and its linear coefficient $`a` divides $`c`.
* {forward}`PowerSeries.coeff_multiset_prod_rescale_C_mul_rescale`: replacing $`Q(t)` by $`a Q(b t)`
  multiplies the coefficient of $`t^k` in $`\prod_{x \in s} Q(x t)` by $`a^{|s|} b^k`.
* {forward}`PowerSeries.map_coeff_multiset_prod_rescale`: the coefficients of
  $`\prod_{x \in s} G(x t)` commute with ring homomorphisms.
* {forward}`PowerSeries.norm_coeff_rescale_mul_pow`: rescaling by an element $`u` scaling all norms
  by $`\|u\|`, with $`\|u\| s = r`, identifies
  $`\|\operatorname{coeff}(n, \operatorname{rescale}(u, f))\| s^n` with
  $`\|\operatorname{coeff}(n, f)\| r^n`.
* {forward}`PowerSeries.eq_one_of_rescale_eq_pow`: over a commutative semiring in which nonzero
  elements cancel, a series $`q` with $`q(0) = 1` and $`q(\omega X) = q(X)^N` is $`1` when
  $`\omega^n \ne N` for every $`n \ne 0`.
* {forward}`PowerSeries.rescale_eq_smul_iff`: over a commutative semiring in which nonzero elements
  cancel, $`f(c X) = a \cdot f(X)` if and only if $`c^n = a` whenever
  {forward_lean (ns := PowerSeries)}`coeff n f ≠ 0`.
* {forward}`PowerSeries.rescale_eq_pow_smul_iff_eq_C_mul_X_pow`: over a commutative semiring in
  which nonzero elements cancel, if $`c^n = c^k` holds only for $`n = k`, then
  $`f(c X) = c^k \cdot f(X)` if and only if $`f = \operatorname{coeff}(k, f) X^k`. The case $`k = 1`
  is {forward}`PowerSeries.rescale_eq_smul_iff_eq_C_mul_X`.

## Provenance

Apart from {forward}`PowerSeries.eq_one_of_rescale_eq_pow`, no external source.

{forward}`PowerSeries.eq_one_of_rescale_eq_pow` is the series argument of the source's lemma that
the theta quotient equals one in [src/Lib/CM/ConjugateCurve.lean][ConjugateCurve] of the Lean proof
of the Riemann hypothesis by Levent Alpöge with Claude, as published under Apache 2.0 at
{url}`https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709`. There it is
applied over $`\mathbb{C}` to the quotient of the theta series of two conjugate CM lattices, with
$`\omega` a generator of the ring of integers of $`\mathbb{Q}(\sqrt{-}d)` and $`N` the norm of
$`\omega`, the product of $`\omega` and its complex conjugate; the contradiction with
$`\omega^n = N` is drawn from $`|\omega| > 1` and $`\omega \notin \mathbb{R}`. Here the argument is
separated from that setting: it holds over every commutative semiring in which nonzero elements
cancel ({name}`IsCancelMulZero`), for any $`\omega` and $`N` with $`\omega^n \ne N` for $`n \ne 0`.
It splits off $`X^n` with Mathlib's {name}`PowerSeries.order` and {name}`PowerSeries.divXPowOrder`
instead of a maximal power of $`X` dividing $`q - 1`, and it expands $`q^N` by
{name}`geom_sum_mul_add` instead of {name}`mul_geom_sum`, which needs subtraction.

[ConjugateCurve]: https://github.com/leanprover-community/riemann-hypothesis/blob/3ad0b4b58709ee1275b7020c90ba97eb1eabd6e5/src/Lib/CM/ConjugateCurve.lean
-/

public section

namespace PowerSeries

/-- Rescaling the power-series variable fixes constant power series. -/
@[simp]
theorem rescale_C {R : Type*} [CommSemiring R] (a b : R) :
    rescale a (C b) = C b := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

/-- Rescaling the power-series variable by $`-1` is an involution: $`F(-(-X)) = F(X)`. -/
@[simp]
theorem rescale_neg_one_rescale_neg_one {R : Type*} [CommRing R] (F : R⟦X⟧) :
    rescale (-1) (rescale (-1) F) = F := by
  simp [rescale_rescale]

/-- Rescaling the variable does not change the constant coefficient. -/
@[simp]
theorem constantCoeff_rescale {R : Type*} [CommSemiring R] (a : R) (f : R⟦X⟧) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

/-- Negating the power-series variable does not change the constant coefficient. -/
@[simp]
theorem constantCoeff_evalNegHom {R : Type*} [CommRing R] (f : R⟦X⟧) :
    constantCoeff (evalNegHom f) = constantCoeff f := by
  rw [evalNegHom, constantCoeff_rescale]

/-- Rescaling commutes with scalar multiplication. -/
@[simp]
theorem rescale_smul {R S : Type*} [Semiring R] [CommSemiring S] [Module R S]
    [SMulCommClass R S S] (a : S) (r : R) (f : S⟦X⟧) :
    rescale a (r • f) = r • rescale a f := by
  ext n
  simp [coeff_rescale, mul_smul_comm]

/-- Negating the power-series variable commutes with scalar multiplication. -/
@[simp]
theorem evalNegHom_smul {R S : Type*} [Semiring R] [CommRing S] [Module R S]
    [SMulCommClass R S S] (r : R) (f : S⟦X⟧) :
    evalNegHom (r • f) = r • evalNegHom f :=
  rescale_smul (-1) r f

/-- If $`T(a X) = c \cdot V` for a substitutable series {lean}`V`, then rescaling the composite
$`F(T)` by {lean}`a` gives the composite of $`F(c X)` with {lean}`V`. The coefficients of {lean}`F`
may lie in a base ring. -/
theorem rescale_subst_eq_subst_rescale {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (F : R⟦X⟧) {T V : S⟦X⟧} {a : S} {c : R} (hV : HasSubst V) (h : rescale a T = c • V) :
    rescale a (F.subst T) = (rescale c F).subst V := by
  have hT : HasSubst T := by
    have hs : HasSubst (c • V) := hV.smul' c
    simpa only [← h, HasSubst, ← constantCoeff_eq, constantCoeff_rescale] using hs
  calc
    rescale a (F.subst T) = F.subst (rescale a T) := by
      simp only [rescale_eq_subst, subst_comp_subst_apply hT (HasSubst.smul_X' a)]
    _ = F.subst (c • V) := congrArg (subst · F) h
    _ = (rescale c F).subst V := by
      simp only [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' c) hV,
        subst_smul hV, subst_X hV]

/-- A series without constant term, rescaled by a multiple {lean}`c` of its linear coefficient $`a`,
is $`a c` times a series of the form $`X + \cdots`: $`f(c X) = a c \cdot g(X)`. -/
theorem exists_rescale_eq_C_mul {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {c : R} (hc : coeff 1 f ∣ c) :
    ∃ g : R⟦X⟧, constantCoeff g = 0 ∧ coeff 1 g = 1 ∧
      rescale c f = C (coeff 1 f * c) * g := by
  obtain ⟨d, hd⟩ := hc
  refine ⟨mk fun i ↦ if i = 0 then 0 else if i = 1 then 1 else coeff i f * d * c ^ (i - 2),
    by simp [← coeff_zero_eq_constantCoeff_apply], by simp, ?_⟩
  ext i
  rw [coeff_rescale, coeff_C_mul, coeff_mk]
  rcases i with _ | _ | i
  · simp [hf]
  · simp [mul_comm]
  · simp [hd]
    ring

/-- *Homogeneity of $`\prod Q(x t)`*: replacing $`Q(t)` by $`a Q(b t)` multiplies the coefficient of
$`t^k` in $`\prod_{x \in s} Q(x t)` by $`a^{|s|} b^k`. -/
theorem coeff_multiset_prod_rescale_C_mul_rescale {R : Type*} [CommSemiring R] (a b : R)
    (Q : PowerSeries R) (s : Multiset R) (k : ℕ) :
    coeff k (s.map fun x => rescale x (C a * rescale b Q)).prod =
      a ^ s.card * b ^ k * coeff k (s.map fun x => rescale x Q).prod := by
  have h : (s.map fun x => rescale x (C a * rescale b Q)).prod =
      C (a ^ s.card) * rescale b (s.map fun x => rescale x Q).prod := by
    simp [Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map, rescale_rescale, mul_comm]
  rw [h, coeff_C_mul, coeff_rescale, mul_assoc]

/-- The coefficients of $`\prod_{x \in s} G(x t)` commute with ring homomorphisms. -/
theorem map_coeff_multiset_prod_rescale {R S F : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (G : R⟦X⟧) (s : Multiset R) (k : ℕ) :
    f (coeff k (s.map fun x => rescale x G).prod) =
      coeff k ((s.map f).map fun x => rescale x (G.map (f : R →+* S))).prod := by
  rw [← RingHom.coe_coe f, ← coeff_map, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, ← rescale_map, RingHom.coe_coe]

/-- Rescaling by an element {lean}`u` by which left multiplication scales every norm by $`\|u\|`
(for instance a multiplicative unit,
{name (scope := "TauCeti.Analysis.Normed.Monoid.MulUnit")}`TauCeti.IsNormMulUnit`) preserves
weighted coefficient norms when the weight is changed by $`\|u\|`: if $`\|u\| \cdot s = r`, then
{lean}`‖coeff n (rescale u f)‖ * s ^ n = ‖coeff n f‖ * r ^ n`. -/
theorem norm_coeff_rescale_mul_pow {R : Type*} [CommSemiring R] [Norm R] (f : R⟦X⟧) {u : R}
    (hu : ∀ x : R, ‖u * x‖ = ‖u‖ * ‖x‖) {r s : ℝ} (hrs : ‖u‖ * s = r) (n : ℕ) :
    ‖coeff n (rescale u f)‖ * s ^ n = ‖coeff n f‖ * r ^ n := by
  rw [coeff_rescale]
  simpa only [smul_eq_mul] using
    TauCeti.norm_pow_smul_mul_pow (TauCeti.norm_smul_mul_of_norm_mul hu hrs) n (coeff n f)

/-- Over a commutative semiring in which nonzero elements cancel, a power series {lean}`q` with
constant term $`1` and $`q(\omega X) = q(X)^N` is $`1`, provided no positive power of {lean}`ω`
equals {lean}`N`. -/
theorem eq_one_of_rescale_eq_pow {R : Type*} [CommSemiring R] [IsCancelMulZero R] {ω : R}
    {N : ℕ} (hω : ∀ n ≠ 0, ω ^ n ≠ N) {q : R⟦X⟧} (hq : constantCoeff q = 1)
    (h : rescale ω q = q ^ N) : q = 1 := by
  -- Write `q = f + 1` with `f(0) = 0`, so that `q ^ N = (∑_{i < N} q ^ i) f + 1`.
  set f : R⟦X⟧ := X * mk fun p ↦ coeff (p + 1) q
  have hqf : q = f + 1 := by
    conv_lhs => rw [eq_X_mul_shift_add_const q]
    rw [hq, map_one]
  have hf0 : constantCoeff f = 0 := by simp [f]
  have hgeom : q ^ N = (∑ i ∈ Finset.range N, q ^ i) * f + 1 := by
    rw [hqf]
    exact (geom_sum_mul_add f N).symm
  by_contra hne
  have hf : f ≠ 0 := fun hf ↦ hne (by rw [hqf, hf, zero_add])
  -- Split `f = X ^ n * W` with `n ≠ 0` and `W(0) ≠ 0`.
  obtain ⟨n, W, hn, hW, hfW⟩ :
      ∃ (n : ℕ) (W : R⟦X⟧), n ≠ 0 ∧ constantCoeff W ≠ 0 ∧ f = X ^ n * W := by
    refine ⟨f.order.toNat, divXPowOrder f, ?_, ?_, X_pow_order_mul_divXPowOrder.symm⟩
    · rw [Ne, ENat.toNat_eq_zero, not_or]
      exact ⟨order_ne_zero_iff_constCoeff_eq_zero.2 hf0, order_eq_top.not.2 hf⟩
    · rw [constantCoeff_divXPowOrder]
      exact coeff_order hf
  -- In degree `n`, `q(ω X) = q ^ N` reads `ω ^ n W(0) = N W(0)`.
  have h_coeff := congrArg (coeff n) (h.trans hgeom)
  rw [coeff_rescale, hqf, hfW] at h_coeff
  simp [coeff_X_pow_mul', coeff_one, hn, mul_left_comm] at h_coeff
  exact hω n hn (h_coeff.resolve_right hW)

/-- Over a commutative semiring in which nonzero elements cancel, rescaling the variable of
{lean}`f` by {lean}`c` equals multiplying {lean}`f` by {lean}`a` if and only if $`c^n = a` for each
index $`n` at which the coefficient of {lean}`f` is nonzero. -/
theorem rescale_eq_smul_iff {R : Type*} [CommSemiring R] [IsCancelMulZero R] (f : R⟦X⟧)
    (c a : R) : rescale c f = a • f ↔ ∀ n, coeff n f ≠ 0 → c ^ n = a := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [coeff_rescale, coeff_smul, smul_eq_mul]
  refine ⟨fun h hn ↦ mul_right_cancel₀ hn h, fun h ↦ ?_⟩
  by_cases hn : coeff n f = 0
  · simp [hn]
  · rw [h hn]

/-- Over a commutative semiring in which nonzero elements cancel, if $`c^n = c^k` holds only for
$`n = k`, then rescaling the variable of {lean}`f` by {lean}`c` equals multiplying {lean}`f` by
$`c^k` if and only if {lean}`f` is a multiple $`a X^k` of $`X^k`, namely with $`a` the coefficient
of $`X^k`. -/
theorem rescale_eq_pow_smul_iff_eq_C_mul_X_pow {R : Type*} [CommSemiring R] [IsCancelMulZero R]
    (f : R⟦X⟧) {c : R} {k : ℕ} (hc : ∀ n : ℕ, c ^ n = c ^ k → n = k) :
    rescale c f = c ^ k • f ↔ f = C (coeff k f) * X ^ k := by
  rw [rescale_eq_smul_iff]
  refine ⟨fun h ↦ ?_, fun h n hn ↦ ?_⟩
  · ext n
    rw [coeff_C_mul_X_pow]
    split_ifs with hnk
    · rw [hnk]
    · by_contra hne
      exact hnk (hc n (h n hne))
  · rw [h, coeff_C_mul_X_pow] at hn
    rw [(ite_ne_right_iff.1 hn).1]

/-- Over a commutative semiring in which nonzero elements cancel, if $`c^n = c` holds only for
$`n = 1`, then rescaling the variable of {lean}`f` by {lean}`c` equals multiplying {lean}`f` by
{lean}`c` if and only if {lean}`f` is a multiple $`a X` of {name}`X`, namely with $`a` the
coefficient of {name}`X`. -/
theorem rescale_eq_smul_iff_eq_C_mul_X {R : Type*} [CommSemiring R] [IsCancelMulZero R]
    (f : R⟦X⟧) {c : R} (hc : ∀ n : ℕ, c ^ n = c → n = 1) :
    rescale c f = c • f ↔ f = C (coeff 1 f) * X := by
  simpa only [pow_one] using
    rescale_eq_pow_smul_iff_eq_C_mul_X_pow f (c := c) (k := 1) (by simpa only [pow_one] using hc)

end PowerSeries
