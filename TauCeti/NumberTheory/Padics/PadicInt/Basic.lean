/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TauCeti.Analysis.Normed.Ring.Units
public import TauCeti.RingTheory.ProfiniteRing
public import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import Mathlib.RingTheory.Filtration
import Mathlib.Data.Int.Associated
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-adic integers: units, norms and local-global statements

Complements to Mathlib's {name}`PadicInt` API, chiefly on the units of $`\mathbb{Z}_p`: $`1 + x` is
a unit whenever $`p \mid x`, because $`\mathbb{Z}_p` is a local ring whose maximal ideal is
$`p\mathbb{Z}_p`. This is the criterion that makes $`1 + p^f \mathbb{Z}_p` (for $`f \ge 1`) a
subgroup of $`\mathbb{Z}_p^x`. The file also contains summability and norm lemmas for
$`\mathbb{Z}_p`, local-global statements for the ideals of $`\mathbb{Z}` (through the extensions to
every $`\mathbb{Z}_p`) and valuation lemmas for $`\mathbb{Q}_p`.

The unit group $`\mathbb{Z}_p^x` is a profinite group: it is the closed unit sphere of the compact
totally disconnected space $`\mathbb{Z}_p`, and the topology of the units is the subspace topology
because $`\mathbb{Z}_p` is a complete normed ring. Compactness is Mathlib's instance for the units
of a compact $`T_1` topological monoid, recorded here as a shortcut instance; total disconnectedness
is the general instance {name}`Units.instTotallyDisconnectedSpace` for the units of a totally
disconnected monoid.

Two consequences of the ultrametric divisibility in $`\mathbb{Z}_p` are recorded as well: an element
divides every element of no larger norm, so that a nonempty family of $`p`-adic integers is a common
multiple $`q \cdot w` of a family $`w` with a coordinate equal to $`1`, namely at an index of
maximal norm. This is the shape in which the exponent vector of a relator of a free pro-$`p` group
is read.

The ring $`\mathbb{Z}_p` is also profinite in the sequence-ultralimit sense
({forward}`TauCeti.IsProfiniteRing.padicInt`).

## Main results

* {forward}`PadicInt.norm_p_lt_one`: the uniformizer $`p` of $`\mathbb{Z}_p` has norm less than
  $`1`, so that every series $`\sum_n p^n a_n` converges in $`\mathbb{Z}_p`
  ({forward}`PadicInt.summable_pow_mul`) and the powers $`\|p\|^n` tend to zero along the cofinite
  filter ({forward}`PadicInt.tendsto_norm_p_pow_cofinite`,
  {forward}`PadicInt.tendsto_norm_p_pow_mul_cofinite`).
* {forward}`PadicInt.not_isOpen_singleton_zero`,
  {forward}`PadicInt.not_isOpen_singleton_one_multiplicative`: $`\mathbb{Z}_p` is not discrete, as a
  ring or as the group {name}`Multiplicative` $`\mathbb{Z}_p`.
* {forward}`PadicInt.isUnit_one_add_of_dvd`: $`1 + x` is a unit of $`\mathbb{Z}_p` whenever
  $`p \mid x`.
* {forward}`PadicInt.isUnit_of_dvd_one_sub_sq`: $`d` is a unit of $`\mathbb{Z}_p` whenever
  $`p \mid 1 - d^2`.
* {forward}`PadicInt.isUnit_two`: $`2` is a unit of $`\mathbb{Z}_p` for odd $`p`.
* {forward}`PadicInt.isUnit_natCast_of_coprime`: a natural number prime to $`p` is a unit of
  $`\mathbb{Z}_p`.
* {forward}`PadicInt.isUnit_natCard_of_isPGroup`: the order of a finite $`\mathcal{l}`-group is a
  unit of $`\mathbb{Z}_p` for a prime $`\mathcal{l} \ne p`.
* {forward}`PadicInt.isUnit_natCast_or_isMaximal_span`: a prime is a unit of $`\mathbb{Z}_p` or
  generates a maximal ideal.
* {forward}`PadicInt.pow_p_dvd_natCast_iff`: $`p^n` divides a natural number in $`\mathbb{Z}_p`
  exactly when it does in $`\mathbb{N}`.
* {forward}`PadicInt.dvd_of_norm_le`: in $`\mathbb{Z}_p`, $`y \mid x` whenever $`\|x\| \le \|y\|`.
* {forward}`PadicInt.mem_span_singleton_iff_norm_le`: the $`\mathbb{Z}_p`-line through $`y` in
  $`\mathbb{Q}_p` is the ball $`\|x\| \le \|y\|`, so lines are compared by the norms of their
  generators ({forward}`PadicInt.span_singleton_le_span_singleton_iff_norm_le`,
  {forward}`PadicInt.span_singleton_eq_span_singleton_iff_norm_eq`).
* {forward}`PadicInt.exists_apply_eq_one_and_eq_smul`: a nonempty family in $`\mathbb{Z}_p` is
  $`q \cdot w` with $`w i_0 = 1` at some index $`i_0`.
* {forward}`PadicInt.norm_smul_of_isUnit`: a unit of $`\mathbb{Z}_p` acts isometrically on every
  module with contractive scalar action.
* {forward}`PadicInt.norm_smul_le_norm`: scalars in $`\mathbb{Z}_p` do not increase norms.
* {forward}`PadicInt.norm_algebraMap_le_one`: a $`p`-adic integer has norm at most $`1` in every
  normed field extension of $`\mathbb{Q}_p`.
* {forward}`PadicInt.valuation_eq_zero_of_isUnit`: a unit of $`\mathbb{Z}_p` has valuation $`0`.
* {forward}`PadicInt.not_isUnit_iff_dvd`: the nonunits of $`\mathbb{Z}_p` are the multiples of $`p`;
  in particular an integer is a unit of $`\mathbb{Z}_p` exactly when $`p` does not divide it
  ({forward}`PadicInt.isUnit_intCast_iff`, and {forward}`PadicInt.isUnit_natCast_iff` for natural
  numbers), $`2` is not a unit of {lean}`ℤ_[2]` ({forward}`PadicInt.not_isUnit_two`), $`p^{k + 1}`
  does not divide $`p^k` times a unit ({forward}`PadicInt.not_p_pow_succ_dvd_p_pow_mul`), and $`p`
  is not in $`(p)^2` ({forward}`PadicInt.p_notMem_span_p_sq`).
* {forward}`PadicInt.map_maximalIdeal_eq_span_p`: the maximal ideal of $`\mathbb{Z}_p` extends along
  any ring homomorphism to the principal ideal generated by $`p`.
* {forward}`PadicInt.isAdicComplete_span_p`: $`\mathbb{Z}_p` is complete for the $`p`-adic topology.
* {forward}`PadicInt.isAdicComplete_span_natCast`: $`\mathbb{Z}_p` is complete for the $`p`-adic
  topology as a $`\mathbb{Z}`-module, whose steps $`(p)^n \cdot \mathbb{Z}_p` are the multiples of
  $`p^n` ({name}`Ideal.mem_span_natCast_pow_smul_top_iff`, and
  {forward}`PadicInt.intCast_mem_span_natCast_pow_smul_top_iff` for integers).
* {forward}`PadicInt.intCast_not_surjective`: not every $`p`-adic integer is an integer.
* {forward}`PadicInt.bijective_zsmul_quotient_intCast_range`: multiplication by $`p` is bijective on
  $`\mathbb{Z}_p / \mathbb{Z}`.
* {forward}`PadicInt.inv_eq_inverse`, {forward}`PadicInt.continuous_inverse`: Mathlib's
  {name}`PadicInt.inv` is {name}`Ring.inverse`, the inverse on units extended by $`0`, and it is
  continuous because the nonunits $`p\mathbb{Z}_p` form an open set.
* {forward}`Int.associated_iff_forall_associated_padicInt`: two integers have equal absolute values
  exactly when they are associated in every $`\mathbb{Z}_p`.
* {forward}`Int.ideal_eq_iff_forall_map_padicInt_eq`: two ideals of $`\mathbb{Z}` are equal exactly
  when their extensions to every $`\mathbb{Z}_p` agree.
* {forward}`Padic.norm_mul_zpow_neg_valuation`: $`\|x p^{-v(x)}\| = 1` for nonzero
  $`x : \mathbb{Q}_p`.
* {forward}`Padic.exists_eq_zpow_valuation_mul`: every nonzero $`x : \mathbb{Q}_p` is $`p^v(x)`
  times a unit of $`\mathbb{Z}_p`.
* {forward}`Padic.norm_unitPart`, {forward}`Padic.eq_zpow_valuation_mul_unitPart`: the unit part of
  a nonzero $`x : \mathbb{Q}_p` has norm one, and every $`x` is $`p^v(x)` times its unit part.
* {forward}`Padic.valuation_p_zpow_mul`: multiplying a nonzero $`x : \mathbb{Q}_p` by $`p^{\alpha}`
  adds $`\alpha` to its valuation.
* {forward}`Padic.valuation_p_pow_mul_intCast`: the valuation of $`p^n m`, for an integer $`m` prime
  to $`p`, is $`n`.
* {forward}`Padic.valuation_eq_of_eq_zpow_mul`: the valuation of $`p^k u`, for a unit $`u` of
  $`\mathbb{Z}_p`, is $`k`.
* {forward}`Padic.inv_natCast_le_norm_natCast`: the $`p`-adic norm of a natural number $`m` is at
  least $`1 / m`.
* {forward}`Padic.norm_natCast_eq_zpow`: the $`p`-adic norm of a positive integer $`m` is
  $`p^{-v_p(m)}`. {forward}`Padic.norm_natCast_eq_rpow` expresses the same formula as a real power
  using {name}`Real.rpow_intCast`.
* {forward}`Padic.norm_ratCast_le_zpow_neg_iff`: a rational number $`q` satisfies
  $`\|q\| \le p^{-N}` exactly when $`q = 0` or $`N \le v_p(q)`.
* {forward}`Padic.norm_ratCast_lt_norm_ratCast_iff`: for rational numbers, $`\|q\| < \|r\|` exactly
  when $`r \ne 0` and either $`q = 0` or $`v_p(r) < v_p(q)`.
* {forward}`PadicInt.norm_intCast_le_zpow_neg_iff`,
  {forward}`PadicInt.norm_intCast_lt_norm_intCast_iff`: the same comparisons for integers in
  $`\mathbb{Z}_p`, read off from {name}`padicValInt`.
* {forward}`PadicInt.norm_coe_sub_intCast`: the distance in $`\mathbb{Q}_p` from $`x : \mathbb{Z}_p`
  to an integer is its distance in $`\mathbb{Z}_p`.
* {forward}`PadicInt.aeval_coe_map`: evaluating an integer polynomial, with coefficients cast to
  $`\mathbb{Q}`, at $`x : \mathbb{Z}_p` in $`\mathbb{Q}_p` is the evaluation in $`\mathbb{Z}_p`.
* {forward}`PadicInt.aeval_coe_minpoly_eq_zero_iff`: for $`x` integral over $`\mathbb{Z}`, an
  element of $`\mathbb{Z}_p` is a root of the rational minimal polynomial of $`x` in $`\mathbb{Q}_p`
  exactly when it is a root of the integral one in $`\mathbb{Z}_p`.
* {forward}`Padic.zpow_neg_le_norm_natCast_iff`: $`p^{-k} \le \|m\|` exactly when
  $`p^{k + 1} \nmid m`.
* {forward}`Padic.exists_forall_norm_pow_mul_le_one`: a single power of $`p` carries a finite family
  of $`p`-adic numbers into $`\mathbb{Z}_p`.
* {forward}`PadicInt.compactSpace_units`: $`\mathbb{Z}_p^x` is compact; with the general instance
  {name}`Units.instTotallyDisconnectedSpace` it is a profinite group.

## Main definitions

* {forward}`Padic.unitPart` $`x`: the unit part $`x p^{-v(x)}` of $`x : \mathbb{Q}_p` as a $`p`-adic
  integer, extended by $`0` at $`x = 0`.

* {forward}`PadicInt.unitsPowCharacter` $`p` $`k`: the continuous character $`u \mapsto u^k` of
  $`\mathbb{Z}_p^x`. It is nontrivial for $`k > 0` ({forward}`PadicInt.unitsPowCharacter_ne_one`).
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- The uniformizer {lean}`p` of $`\mathbb{Z}_p` has norm less than $`1`. -/
theorem norm_p_lt_one : ‖(p : ℤ_[p])‖ < 1 :=
  (norm_lt_one_iff_dvd _).mpr dvd_rfl

/-- Scalar multiplication by $`(p : \mathbb{Z}_p)` is injective on every
$`\mathbb{Z}_p`-torsion-free module (in particular on $`\mathbb{Z}_p` itself). -/
theorem isSMulRegular_natCast_p {M : Type*} [AddCommMonoid M] [Module ℤ_[p] M]
    [Module.IsTorsionFree ℤ_[p] M] : IsSMulRegular M (p : ℤ_[p]) :=
  .of_ne_zero (NeZero.ne _)

/-- Scalar multiplication by $`(p : \mathbb{Z}_p)` is injective on every $`\mathbb{Q}_p`-module:
such a module has no {lean}`p`-torsion, whatever its $`\mathbb{Z}_p`-module structure. -/
theorem isSMulRegular_natCast_p_of_module_padic {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module ℚ_[p] M] : IsSMulRegular M (p : ℤ_[p]) := fun x y hxy ↦ by
  have hp0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  simp only [Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p]] at hxy
  rw [← inv_smul_smul₀ hp0 x, hxy, inv_smul_smul₀ hp0 y]

/-- $`(p : \mathbb{Z}_p)` is a nonzerodivisor of $`\mathbb{Z}_p`. -/
theorem isRegular_natCast_p : IsRegular (p : ℤ_[p]) :=
  .of_ne_zero' (NeZero.ne _)

/-- Any power of $`(p : \mathbb{Z}_p)` is left-regular in $`\mathbb{Z}_p`. -/
theorem isLeftRegular_p_pow (i : ℕ) : IsLeftRegular ((p : ℤ_[p]) ^ i) :=
  (isRegular_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i (NeZero.ne _)))).left

/-- Every series $`\sum_n p^n a_n` of {lean}`p`-adic integers converges in $`\mathbb{Z}_p`. -/
theorem summable_pow_mul (a : ℕ → ℤ_[p]) : Summable fun n ↦ (p : ℤ_[p]) ^ n * a n :=
  .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) norm_p_lt_one) fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_le_one _)

/-- The powers $`\|p\|^n` of the norm of the uniformizer tend to zero along the cofinite filter. -/
theorem tendsto_norm_p_pow_cofinite :
    Filter.Tendsto (fun n : ℕ ↦ ‖(p : ℤ_[p])‖ ^ n) Filter.cofinite (nhds 0) := by
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt_one

/-- The singleton {lean}`({0} : Set ℤ_[p])` is not open in $`\mathbb{Z}_p`: the powers of {lean}`p`
are nonzero and tend to $`0`. -/
theorem not_isOpen_singleton_zero : ¬IsOpen ({0} : Set ℤ_[p]) := fun h ↦ by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_p_lt_one).eventually
    (h.mem_nhds rfl)).exists
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hn

/-- The identity is not an isolated point of the additive group of $`\mathbb{Z}_p`, written
multiplicatively as {lean}`Multiplicative ℤ_[p]`. -/
theorem not_isOpen_singleton_one_multiplicative : ¬IsOpen ({1} : Set (Multiplicative ℤ_[p])) :=
  fun h ↦ not_isOpen_singleton_zero <| by
    convert h.preimage continuous_ofAdd
    ext x
    simp

/-- On $`\iota \times \mathbb{N}` with {lean}`ι` finite, the weights $`\|p\|^j \cdot C` tend to zero
along the cofinite filter. -/
theorem tendsto_norm_p_pow_mul_cofinite {ι : Type*} [Finite ι] (C : ℝ) :
    Filter.Tendsto (fun i : ι × ℕ ↦ ‖(p : ℤ_[p])‖ ^ i.2 * C) Filter.cofinite (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ ‖(p : ℤ_[p])‖ ^ n * C) Filter.cofinite (nhds 0) := by
    simpa using (tendsto_norm_p_pow_cofinite (p := p)).mul_const C
  refine hpow.comp <| Filter.Tendsto.cofinite_of_finite_preimage_singleton fun n ↦ ?_
  rw [Set.preimage_snd_singleton_eq_range]
  exact Set.finite_range _

/-- In $`\mathbb{Z}_p`, $`1 + x` is a unit whenever $`p \mid x`. -/
theorem isUnit_one_add_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) : IsUnit (1 + x) :=
  IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ <| by
    rw [sub_add_cancel_left, mem_nonunits, norm_neg]
    exact (norm_lt_one_iff_dvd x).mpr hx

/-- In $`\mathbb{Z}_p`, {lean}`d` is a unit whenever $`p \mid 1 - d^2`. -/
theorem isUnit_of_dvd_one_sub_sq {d : ℤ_[p]} (h : (p : ℤ_[p]) ∣ 1 - d ^ 2) : IsUnit d :=
  (isUnit_pow_iff two_ne_zero).mp (IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _
    (mem_nonunits.mpr ((norm_lt_one_iff_dvd _).mpr h)))

/-- A natural number prime to {lean}`p` is a unit in $`\mathbb{Z}_p`. -/
theorem isUnit_natCast_of_coprime {n : ℕ} (h : p.Coprime n) : IsUnit (n : ℤ_[p]) :=
  isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr h)

/-- The order of a finite {lean}`ℓ`-group is a unit in $`\mathbb{Z}_p` for a prime
$`\mathcal{l} \ne p`. -/
theorem isUnit_natCard_of_isPGroup {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p) {S : Type*} [Group S]
    [Finite S] (hS : IsPGroup ℓ S) : IsUnit (Nat.card S : ℤ_[p]) :=
  hS.isUnit_natCard
    (isUnit_natCast_of_coprime ((Nat.coprime_primes Fact.out Fact.out).mpr (Ne.symm hℓ)))

/-- Every prime number {lean}`ℓ` is a unit in $`\mathbb{Z}_p` or generates a maximal ideal of
$`\mathbb{Z}_p`: it is a unit for $`\mathcal{l} \ne p` and generates the maximal ideal for
$`\mathcal{l} = p`. -/
theorem isUnit_natCast_or_isMaximal_span {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsUnit (ℓ : ℤ_[p]) ∨ (Ideal.span {(ℓ : ℤ_[p])}).IsMaximal := by
  by_cases h : ℓ = p
  · subst h
    exact .inr (maximalIdeal_eq_span_p (p := ℓ) ▸ IsLocalRing.maximalIdeal.isMaximal _)
  · exact .inl (isUnit_natCast_of_coprime ((Nat.coprime_primes Fact.out hℓ).mpr (Ne.symm h)))

/-- $`2` is a unit in $`\mathbb{Z}_p` for every odd prime {lean}`p`. -/
theorem isUnit_two (hp : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  exact_mod_cast isUnit_natCast_of_coprime ((Nat.coprime_primes Fact.out Nat.prime_two).mpr hp)

/-- $`p^n` divides a natural number in $`\mathbb{Z}_p` exactly when it divides it in $`\mathbb{N}`:
the natural number version of {name}`PadicInt.pow_p_dvd_int_iff`. -/
@[simp]
theorem pow_p_dvd_natCast_iff (n a : ℕ) : (p : ℤ_[p]) ^ n ∣ (a : ℤ_[p]) ↔ p ^ n ∣ a := by
  rw [← Int.cast_natCast a, pow_p_dvd_int_iff, ← Nat.cast_pow, Int.natCast_dvd_natCast]

/-- A unit of $`\mathbb{Z}_p` acts isometrically on every module with contractive scalar action. -/
theorem norm_smul_of_isUnit {E : Type*} [SeminormedAddGroup E] [MulActionWithZero ℤ_[p] E]
    [IsBoundedSMul ℤ_[p] E] {u : ℤ_[p]} (hu : IsUnit u) (e : E) : ‖u • e‖ = ‖e‖ := by
  obtain ⟨u, rfl⟩ := hu
  have h1 (v : ℤ_[p]ˣ) : ‖(v : ℤ_[p])‖ = 1 := isUnit_iff.1 v.isUnit
  refine le_antisymm ((norm_smul_le _ _).trans_eq (by rw [h1, one_mul])) ?_
  calc ‖e‖ = ‖((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (u : ℤ_[p]) • e‖ := by
        rw [smul_smul, Units.inv_mul, one_smul]
    _ ≤ ‖(u : ℤ_[p]) • e‖ := (norm_smul_le _ _).trans_eq (by rw [h1, one_mul])

/-- Scalars in $`\mathbb{Z}_p` do not increase norms, since they all have norm at most $`1`. -/
theorem norm_smul_le_norm {E : Type*} [SeminormedAddGroup E] [MulActionWithZero ℤ_[p] E]
    [IsBoundedSMul ℤ_[p] E] (r : ℤ_[p]) (e : E) : ‖r • e‖ ≤ ‖e‖ :=
  (norm_smul_le r e).trans (mul_le_of_le_one_left (norm_nonneg e) (norm_le_one r))

/-- A {lean}`p`-adic integer has norm at most $`1` in every normed field extension of
$`\mathbb{Q}_p`. -/
theorem norm_algebraMap_le_one {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (y : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K y‖ ≤ 1 := by
  rw [norm_algebraMap', ← norm_def]
  exact norm_le_one y

/-- Mathlib's {name}`PadicInt.inv` is the ring inverse: the inverse on units and $`0` on nonunits.
-/
theorem inv_eq_inverse (z : ℤ_[p]) : z.inv = Ring.inverse z := by
  by_cases hz : IsUnit z
  · lift z to ℤ_[p]ˣ using hz
    rw [Ring.inverse_unit]
    exact Units.eq_inv_of_mul_eq_one_left (mul_inv (isUnit_iff.mp z.isUnit))
  · simp [Ring.inverse_non_unit z hz, PadicInt.inv, mt isUnit_iff.mpr hz]

/-- An element of $`\mathbb{Z}_p` is a nonunit exactly when it is divisible by {lean}`p`. -/
theorem not_isUnit_iff_dvd {z : ℤ_[p]} : ¬IsUnit z ↔ (p : ℤ_[p]) ∣ z := by
  rw [not_isUnit_iff, norm_lt_one_iff_dvd]

/-- An integer is a unit in $`\mathbb{Z}_p` exactly when {lean}`p` does not divide it. -/
theorem isUnit_intCast_iff {z : ℤ} : IsUnit (z : ℤ_[p]) ↔ ¬(p : ℤ) ∣ z := by
  rw [← not_iff_not, not_not, not_isUnit_iff, norm_intCast_lt_one_iff]

/-- A natural number is a unit in $`\mathbb{Z}_p` exactly when {lean}`p` does not divide it. -/
theorem isUnit_natCast_iff {n : ℕ} : IsUnit (n : ℤ_[p]) ↔ ¬p ∣ n := by
  rw [← Int.cast_natCast, isUnit_intCast_iff, Int.natCast_dvd_natCast]

/-- Not every {lean}`p`-adic integer is an integer: the inverse in $`\mathbb{Z}_p` of the unit
$`1 + p` is not the image of an integer. -/
theorem intCast_not_surjective : ¬Function.Surjective (Int.cast : ℤ → ℤ_[p]) := fun h ↦ by
  have hp := (Fact.out : p.Prime).two_le
  have hu : IsUnit ((1 + p : ℤ) : ℤ_[p]) := by
    simpa using isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))
  obtain ⟨m, hm⟩ := h ↑hu.unit⁻¹
  have hmul : (1 + p : ℤ) * m = 1 :=
    Int.cast_injective (α := ℤ_[p]) <| by rw [Int.cast_mul, hm, IsUnit.mul_val_inv, Int.cast_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h1 | h1 <;> omega

/-- Multiplication by {lean}`p` is bijective on $`\mathbb{Z}_p / \mathbb{Z}`. -/
theorem bijective_zsmul_quotient_intCast_range :
    Function.Bijective fun x : ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range ↦ (p : ℤ) • x := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(injective_iff_map_eq_zero
    (zsmulAddGroupHom (α := ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) (p : ℤ))).2 fun x h ↦ ?_, ?_⟩
  · induction x using QuotientAddGroup.induction_on with | H y => ?_
    rw [zsmulAddGroupHom_apply, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    replace hm : (m : ℤ_[p]) = p * y := by simpa [zsmul_eq_mul] using hm
    -- `p` divides `m` in `ℤ_[p]`, so `m` is not a unit there, so `p` divides `m` in `ℤ`.
    obtain ⟨k, rfl⟩ : (p : ℤ) ∣ m :=
      not_not.1 (mt isUnit_intCast_iff.2 (not_isUnit_iff_dvd.2 ⟨y, hm⟩))
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨k, mul_left_cancel₀ hp ?_⟩
    simpa [zsmul_eq_mul] using hm
  · intro x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    obtain ⟨n, -, hn⟩ := exists_mem_range x
    rw [maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hn
    obtain ⟨y, hy⟩ := hn
    refine ⟨(y : ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range), ?_⟩
    dsimp only
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨-(n : ℤ), ?_⟩
    simp only [Int.coe_castAddHom, Int.cast_neg, Int.cast_natCast, zsmul_eq_mul]
    rw [mul_comm, hy]
    ring

/-- The unit ball contains a p-adic number outside the rational subfield. -/
theorem exists_coe_notMem_range_algebraMap (p : ℕ) [Fact p.Prime] :
    ∃ a : ℤ_[p], (a : ℚ_[p]) ∉ Set.range (algebraMap ℚ ℚ_[p]) := by
  have hd := (Set.countable_range (algebraMap ℚ ℚ_[p])).dense_compl ℚ_[p]
  obtain ⟨a, hirr, ha⟩ := hd.exists_mem_open (U := Metric.ball (0 : ℚ_[p]) 1)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
  exact ⟨⟨a, le_of_lt (by simpa using ha : ‖a‖ < 1)⟩, hirr⟩

/-- $`2` is not a unit in $`\mathbb{Z}_2`. -/
theorem not_isUnit_two : ¬IsUnit (2 : ℤ_[2]) := by
  exact_mod_cast not_isUnit_iff_dvd.mpr (dvd_refl ((2 : ℕ) : ℤ_[2]))

/-- In $`\mathbb{Z}_p`, $`p^{k + 1}` does not divide $`p^k` times a unit. -/
theorem not_p_pow_succ_dvd_p_pow_mul {a : ℤ_[p]} (ha : IsUnit a) (k : ℕ) :
    ¬(p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * a := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k (NeZero.ne _))]
  exact fun hp ↦ not_isUnit_iff_dvd.mpr dvd_rfl (isUnit_of_dvd_unit hp ha)

/-- In $`\mathbb{Z}_p`, {lean}`p` does not belong to $`(p)^2`. -/
theorem p_notMem_span_p_sq : (p : ℤ_[p]) ∉ (Ideal.span {(p : ℤ_[p])}) ^ 2 := by
  rw [Ideal.span_singleton_pow]
  intro h
  have hval := (mem_span_pow_iff_le_valuation (p : ℤ_[p]) (NeZero.ne _) 2).mp h
  rw [valuation_p] at hval
  omega

/-- The ring inverse of $`\mathbb{Z}_p`, extended by $`0` on the nonunits, is continuous. -/
theorem continuous_inverse : Continuous (Ring.inverse : ℤ_[p] → ℤ_[p]) :=
  IsOpenUnits.continuous_ringInverse_of_isOpen_nonunits (IsLocalRing.isOpen_maximalIdeal ℤ_[p])

/-- Along any ring homomorphism out of $`\mathbb{Z}_p`, the maximal ideal $`(p)` extends to the
principal ideal generated by {lean}`p`. -/
theorem map_maximalIdeal_eq_span_p {S : Type*} [CommRing S] (φ : ℤ_[p] →+* S) :
    (IsLocalRing.maximalIdeal ℤ_[p]).map φ = Ideal.span {(p : S)} := by
  rw [maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]

/-- $`\mathbb{Z}_p` is complete for the {lean}`p`-adic topology: Mathlib's instance for the maximal
ideal, which is generated by {lean}`p`. -/
instance isAdicComplete_span_p : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← maximalIdeal_eq_span_p]
  infer_instance

/-- $`\mathbb{Z}_p` is complete for the {lean}`p`-adic topology as a $`\mathbb{Z}`-module: the ideal
$`(p)` of $`\mathbb{Z}` extends to the ideal $`(p)` of $`\mathbb{Z}_p`. -/
instance isAdicComplete_span_natCast : IsAdicComplete (Ideal.span {(p : ℤ)}) ℤ_[p] :=
  (IsAdicComplete.span_natCast_iff (S := ℤ_[p]) p).mpr inferInstance

/-- An integer lies in the step $`(p)^n \cdot \mathbb{Z}_p` of the {lean}`p`-adic filtration of the
$`\mathbb{Z}`-module $`\mathbb{Z}_p` exactly when $`p^n` divides it in $`\mathbb{Z}`. -/
theorem intCast_mem_span_natCast_pow_smul_top_iff (n : ℕ) (a : ℤ) :
    (a : ℤ_[p]) ∈ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ ℤ_[p]) ↔ (p : ℤ) ^ n ∣ a := by
  rw [Ideal.mem_span_natCast_pow_smul_top_iff, pow_p_dvd_int_iff]

/-- $`\mathbb{Z}_p^x` is compact: Mathlib's {name}`Units.instCompactSpaceOfT1SpaceOfContinuousMul`
for the units of the compact $`T_1` topological monoid $`\mathbb{Z}_p`. It is recorded as a shortcut
instance because the instance term matters for unification: elaborating continuous linear maps on
$`C(\mathbb{Z}_p^x, \mathbb{Z}_p)`
({module -checked}`TauCeti.NumberTheory.Padics.Measure.UnitCoordinates`) identifies the sup-norm
topology with the compact-open topology, which times out at {tactic}`whnf` with Mathlib's applied
instance term. -/
instance compactSpace_units : CompactSpace ℤ_[p]ˣ := inferInstance

variable (p) in
/-- The power character $`u \mapsto u^k` of the unit group $`\mathbb{Z}_p^x`, as a continuous
homomorphism to $`\mathbb{Z}_p`. -/
noncomputable def unitsPowCharacter (k : ℕ) : ℤ_[p]ˣ →ₜ* ℤ_[p] where
  toMonoidHom := (powMonoidHom k).comp (Units.coeHom ℤ_[p])
  continuous_toFun := Units.continuous_val.pow k

@[simp]
theorem unitsPowCharacter_apply (k : ℕ) (u : ℤ_[p]ˣ) :
    unitsPowCharacter p k u = (u : ℤ_[p]) ^ k :=
  (rfl)

/-- For $`k > 0` the power character $`u \mapsto u^k` of $`\mathbb{Z}_p^x` is nontrivial: it does
not send the unit $`1 + p` to $`1`. -/
theorem unitsPowCharacter_ne_one {k : ℕ} (hk : 0 < k) : unitsPowCharacter p k ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))
  have hpow := congrArg (fun κ : ℤ_[p]ˣ →ₜ* ℤ_[p] => κ a) h
  simp only [unitsPowCharacter_apply, ha, FunLike.coe_one, Pi.one_apply] at hpow
  have h1 : (1 + p) ^ k = 1 := by exact_mod_cast hpow
  exact (Nat.one_lt_pow hk.ne' (by have := (Fact.out : p.Prime).pos; omega)).ne' h1

/-- *Divisibility from the norm*: in $`\mathbb{Z}_p`, {lean}`y` divides every {lean}`x` with
$`\|x\| \le \|y\|`, because {lean}`x` then lies in the ideal
$`p^{v_p(y)} \mathbb{Z}_p = y \mathbb{Z}_p` when $`y \ne 0`, and vanishes when $`y = 0`. -/
theorem dvd_of_norm_le {x y : ℤ_[p]} (h : ‖x‖ ≤ ‖y‖) : y ∣ x := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_zero] at h
    rw [norm_le_zero_iff.1 h]
  have hx : x ∈ Ideal.span {(p : ℤ_[p]) ^ y.valuation} :=
    (norm_le_pow_iff_mem_span_pow x y.valuation).1 (h.trans_eq (norm_eq_zpow_neg_valuation hy))
  rw [Ideal.mem_span_singleton] at hx
  have := (Units.mul_left_dvd (u := unitCoeff hy)).2 hx
  rwa [← unitCoeff_spec hy] at this

/-- A {lean}`p`-adic number lies in the $`\mathbb{Z}_p`-line through {lean}`y` exactly when its norm
is at most $`\|y\|`. For $`y = 0` both sides say $`x = 0`. -/
theorem mem_span_singleton_iff_norm_le {x y : ℚ_[p]} : x ∈ ℤ_[p] ∙ y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Algebra.smul_def, algebraMap_apply, norm_mul, ← norm_def]
    exact mul_le_of_le_one_left (norm_nonneg y) (norm_le_one c)
  · intro h
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [norm_zero, norm_le_zero_iff] at h; simp [h]⟩
    · have hxy : ‖x / y‖ ≤ 1 := by
        rw [norm_div]
        exact div_le_one_of_le₀ h (norm_nonneg y)
      obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], (c : ℚ_[p]) = x / y := ⟨⟨x / y, hxy⟩, rfl⟩
      refine ⟨c, ?_⟩
      rw [Algebra.smul_def, algebraMap_apply, hc]
      exact div_mul_cancel₀ x hy

/-- One $`\mathbb{Z}_p`-line of $`\mathbb{Q}_p` is contained in another exactly when its generator
has smaller norm. -/
theorem span_singleton_le_span_singleton_iff_norm_le {x y : ℚ_[p]} :
    ℤ_[p] ∙ x ≤ ℤ_[p] ∙ y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_iff_norm_le]

/-- Two $`\mathbb{Z}_p`-lines of $`\mathbb{Q}_p` agree exactly when their generators have the same
norm. -/
theorem span_singleton_eq_span_singleton_iff_norm_eq {x y : ℚ_[p]} :
    ℤ_[p] ∙ x = ℤ_[p] ∙ y ↔ ‖x‖ = ‖y‖ := by
  rw [le_antisymm_iff, le_antisymm_iff, span_singleton_le_span_singleton_iff_norm_le,
    span_singleton_le_span_singleton_iff_norm_le]

/-- *A nonempty family of {lean}`p`-adic integers is a multiple of a family with a coordinate $`1`*:
for $`v : \iota \to \mathbb{Z}_p` with {lean}`ι` nonempty there are an index $`i_0`, a scalar $`q`
and a family $`w` with $`w i_0 = 1` and $`v = q \cdot w`. -/
theorem exists_apply_eq_one_and_eq_smul {ι : Type*} [Nonempty ι] (v : ι → ℤ_[p]) :
    ∃ (i₀ : ι) (q : ℤ_[p]) (w : ι → ℤ_[p]), w i₀ = 1 ∧ v = q • w := by
  obtain ⟨i₀, hi₀⟩ := ENat.exists_eq_iInf fun i : ι ↦ IsDiscreteValuationRing.addVal ℤ_[p] (v i)
  obtain ⟨w, hw, hv⟩ := TauCeti.exists_eq_smul_of_forall_dvd (v := v) (x₀ := i₀) fun i ↦
    IsDiscreteValuationRing.addVal_le_iff_dvd.mp (hi₀.trans_le (iInf_le _ i))
  exact ⟨i₀, v i₀, w, hw, hv⟩

/-- A unit of $`\mathbb{Z}_p` has valuation $`0`. -/
theorem valuation_eq_zero_of_isUnit {x : ℤ_[p]} (hx : IsUnit x) : x.valuation = 0 := by
  have h := isUnit_iff.1 hx
  rwa [norm_eq_zpow_neg_valuation hx.ne_zero, zpow_eq_one_iff_right₀ (Nat.cast_nonneg p)
    (by exact_mod_cast (Fact.out : p.Prime).ne_one), neg_eq_zero, Nat.cast_eq_zero] at h

/-- The unit of $`\mathbb{Z}_p` built from a {lean}`p`-adic number of norm one maps back to that
number under $`\mathbb{Z}_p \to \mathbb{Q}_p`. -/
@[simp]
theorem units_map_coe_ringHom_mkUnits {a : ℚ_[p]ˣ} (ha : ‖(a : ℚ_[p])‖ = 1) :
    Units.map (Coe.ringHom (p := p) : ℤ_[p] →* ℚ_[p]) (mkUnits ha) = a :=
  Units.ext (mkUnits_eq ha)

end PadicInt

/-- Two integers are associated, that is, have equal absolute values, exactly when their images
are associated in $`\mathbb{Z}_p` for every prime $`p`. -/
theorem Int.associated_iff_forall_associated_padicInt {a b : ℤ} :
    Associated a b ↔ ∀ (p : ℕ) [Fact p.Prime], Associated (a : ℤ_[p]) (b : ℤ_[p]) := by
  refine ⟨fun h p _ ↦ h.map (Int.castRingHom ℤ_[p]), fun h ↦ ?_⟩
  have key (p k : ℕ) (hp : p.Prime) : p ^ k ∣ a.natAbs ↔ p ^ k ∣ b.natAbs := by
    have := Fact.mk hp
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff,
      ← PadicInt.pow_p_dvd_int_iff]
    exact (h p).dvd_iff_dvd_right
  rw [← Int.natAbs_eq_iff_associated]
  exact Nat.dvd_antisymm
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp ↦ (key p k hp).mp)
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp ↦ (key p k hp).mpr)

/-- Two ideals of $`\mathbb{Z}` are equal exactly when their extensions to $`\mathbb{Z}_p` agree for
every prime $`p`. -/
theorem Int.ideal_eq_iff_forall_map_padicInt_eq {I J : Ideal ℤ} :
    I = J ↔ ∀ (p : ℕ) [Fact p.Prime],
      I.map (algebraMap ℤ ℤ_[p]) = J.map (algebraMap ℤ ℤ_[p]) := by
  refine ⟨fun h p _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← Submodule.IsPrincipal.span_singleton_generator I,
    ← Submodule.IsPrincipal.span_singleton_generator J] at h ⊢
  refine Ideal.span_singleton_eq_span_singleton.mpr
    (Int.associated_iff_forall_associated_padicInt.mpr fun p _ ↦ ?_)
  have hp := h p
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Ideal.span_singleton_eq_span_singleton] at hp
  simpa only [algebraMap_int_eq, eq_intCast] using hp

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- Dividing a nonzero {lean}`p`-adic number by $`p^v(x)` gives an element of norm one. -/
theorem norm_mul_zpow_neg_valuation {x : ℚ_[p]} (hx : x ≠ 0) :
    ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, inv_zpow',
    neg_neg, ← zpow_add₀ hp, neg_add_cancel, _root_.zpow_zero]

/-- The unit part $`x p^{-v(x)}` of $`x : \mathbb{Q}_p`, as a {lean}`p`-adic integer, extended by
$`0` at $`x = 0`. On nonzero {lean}`x` it is the unit
{name (scope := "TauCeti.NumberTheory.Padics.UnitsCharacter")}`TauCeti.padicUnitPart` {lean}`p`
{lean}`x` of $`\mathbb{Z}_p`
({name (scope := "TauCeti.NumberTheory.Padics.UnitsCharacter")}`TauCeti.coe_padicUnitPart_eq_unitPart`);
this total version is the one to use when {lean}`x` may vanish. -/
noncomputable def unitPart (x : ℚ_[p]) : ℤ_[p] :=
  ⟨x * (p : ℚ_[p]) ^ (-x.valuation), by
    by_cases hx : x = 0
    · simp [hx]
    · exact (norm_mul_zpow_neg_valuation hx).le⟩

@[simp]
theorem coe_unitPart (x : ℚ_[p]) :
    (unitPart x : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-x.valuation) :=
  (rfl)

@[simp]
theorem unitPart_zero : unitPart (0 : ℚ_[p]) = 0 :=
  PadicInt.ext (by simp)

/-- The unit part of a nonzero {lean}`p`-adic number has norm one. -/
theorem norm_unitPart {x : ℚ_[p]} (hx : x ≠ 0) : ‖unitPart x‖ = 1 := by
  rw [PadicInt.norm_def, coe_unitPart, norm_mul_zpow_neg_valuation hx]

/-- Every {lean}`p`-adic number is $`p^v(x)` times its unit part (both sides vanish at $`x = 0`). -/
theorem eq_zpow_valuation_mul_unitPart (x : ℚ_[p]) :
    x = (p : ℚ_[p]) ^ x.valuation * (unitPart x : ℚ_[p]) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [coe_unitPart, mul_left_comm, ← zpow_add₀ hp, add_neg_cancel, _root_.zpow_zero, mul_one]

/-- Every nonzero {lean}`p`-adic number is $`p^v(x)` times a unit of $`\mathbb{Z}_p`. -/
theorem exists_eq_zpow_valuation_mul {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃ u : ℤ_[p]ˣ, x = (p : ℚ_[p]) ^ x.valuation * u :=
  ⟨PadicInt.mkUnits ((PadicInt.norm_coe _).trans (norm_unitPart hx)),
    eq_zpow_valuation_mul_unitPart x⟩

/-- Multiplying a nonzero $`x : \mathbb{Q}_p` by $`p^{\alpha}` adds {lean}`α` to its valuation. -/
theorem valuation_p_zpow_mul (α : ℤ) {x : ℚ_[p]} (hx : x ≠ 0) :
    ((p : ℚ_[p]) ^ α * x).valuation = α + x.valuation := by
  rw [Padic.valuation_mul (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hx,
    Padic.valuation_zpow, Padic.valuation_p, mul_one]

/-- The valuation of $`p^n m` in $`\mathbb{Q}_p`, for an integer {lean}`m` prime to {lean}`p`, is
{lean}`n`: the case $`v(m) = 0` of {name}`Padic.valuation_p_zpow_mul`. -/
theorem valuation_p_pow_mul_intCast (n : ℕ) {m : ℤ} (hm : ¬(p : ℤ) ∣ m) :
    ((p : ℚ_[p]) ^ n * m).valuation = n := by
  have h := valuation_p_zpow_mul (p := p) n
    (Int.cast_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero _)) : (m : ℚ_[p]) ≠ 0)
  rwa [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hm, Nat.cast_zero, add_zero,
    zpow_natCast] at h

/-- *The valuation of $`p^k u` is {lean}`k`*, for a unit {lean}`u` of $`\mathbb{Z}_p`. -/
theorem valuation_eq_of_eq_zpow_mul {x : ℚ_[p]} {k : ℤ} {u : ℤ_[p]ˣ}
    (hx : x = (p : ℚ_[p]) ^ k * (u : ℤ_[p])) : x.valuation = k := by
  rw [hx, valuation_p_zpow_mul k (by simp), PadicInt.valuation_coe,
    PadicInt.valuation_eq_zero_of_isUnit u.isUnit, Nat.cast_zero, add_zero]

/-- The {lean}`p`-adic norm of a natural number {lean}`m` is at least $`1 / m`. For $`m = 0` both
sides are $`0` by the convention $`0^{-1} = 0`. -/
theorem inv_natCast_le_norm_natCast (m : ℕ) : (m : ℝ)⁻¹ ≤ ‖(m : ℚ_[p])‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm),
    Padic.valuation_natCast, _root_.zpow_neg, zpow_natCast]
  gcongr
  · exact pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_multiplicity_dvd p m)

/-- The {lean}`p`-adic norm of a nonzero natural number {lean}`m` is $`p^{-v_p(m)}`. -/
theorem norm_natCast_eq_zpow {m : ℕ} (hm : m ≠ 0) :
    ‖(m : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p m : ℤ)) := by
  rw [Nat.padicValNat_def, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hm),
    Padic.valuation_natCast]

/-- The {lean}`p`-adic norm of a nonzero natural number {lean}`m` is $`p^{-v_p(m)}` as a real power.
-/
theorem norm_natCast_eq_rpow {m : ℕ} (hm : m ≠ 0) :
    ‖(m : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p m : ℝ)) := by
  rw [norm_natCast_eq_zpow hm, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]

/-- A rational number {lean}`q` lies in the closed ball of radius $`p^{-N}` about $`0` in
$`\mathbb{Q}_p` exactly when $`q = 0` or $`N \le v_p(q)`. The case $`q = 0` is separate because
Mathlib's totalized {lean}`padicValRat p 0` is $`0`. -/
theorem norm_ratCast_le_zpow_neg_iff {q : ℚ} {N : ℤ} :
    ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-N) ↔ q = 0 ∨ N ≤ padicValRat p q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using zpow_nonneg (Nat.cast_nonneg (α := ℝ) p) N
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast,
    zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt), neg_le_neg_iff]
  simp [hq]

/-- For rational numbers {lean}`q` and {lean}`r`, $`\|q\| < \|r\|` in $`\mathbb{Q}_p` exactly when
$`r \ne 0` and either $`q = 0` or $`v_p(r) < v_p(q)`. The case $`q = 0` is separate because
Mathlib's totalized {lean}`padicValRat p 0` is $`0`. -/
theorem norm_ratCast_lt_norm_ratCast_iff {q r : ℚ} :
    ‖(q : ℚ_[p])‖ < ‖(r : ℚ_[p])‖ ↔ r ≠ 0 ∧ (q = 0 ∨ padicValRat p r < padicValRat p q) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using norm_nonneg (q : ℚ_[p])
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [hr] using norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hr : (r : ℚ_[p]) ≠ 0)
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq),
    Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hr), Padic.valuation_ratCast,
    Padic.valuation_ratCast,
    zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt), neg_lt_neg_iff]
  simp [hq, hr]

/-- The {lean}`p`-adic norm of a natural number {lean}`m` is at least $`p^{-k}` exactly when
$`p^{k + 1}` does not divide {lean}`m`. -/
theorem zpow_neg_le_norm_natCast_iff {m k : ℕ} :
    (p : ℝ) ^ (-(k : ℤ)) ≤ ‖(m : ℚ_[p])‖ ↔ ¬p ^ (k + 1) ∣ m := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using pow_pos (zero_lt_one.trans hp) k
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hm), Padic.valuation_natCast,
    zpow_le_zpow_iff_right₀ hp, neg_le_neg_iff, multiplicity_dvd_iff_le hm]
  omega

/-- *Clearing {lean}`p`-adic denominators.* A single power $`p^k` carries every member of a finite
family of {lean}`p`-adic numbers into the unit ball, that is, into $`\mathbb{Z}_p`. -/
theorem exists_forall_norm_pow_mul_le_one {ι : Type*} [Finite ι] (x : ι → ℚ_[p]) :
    ∃ k : ℕ, ∀ i, ‖(p : ℚ_[p]) ^ k * x i‖ ≤ 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i, ‖x i‖)
    (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  refine ⟨k, fun i ↦ ?_⟩
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) k), mul_one]
  exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)).trans hk.le

end Padic

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- An integer {lean}`m` lies in the closed ball of radius $`p^{-N}` about $`0` in $`\mathbb{Z}_p`
exactly when $`m = 0` or $`N \le v_p(m)`. -/
theorem norm_intCast_le_zpow_neg_iff {m N : ℤ} :
    ‖(m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-N) ↔ m = 0 ∨ N ≤ padicValInt p m := by
  rw [norm_intCast_eq_padic_norm, ← Rat.cast_intCast, Padic.norm_ratCast_le_zpow_neg_iff,
    padicValRat.of_int, Int.cast_eq_zero]

/-- For integers {lean}`m` and {lean}`n`, $`\|m\| < \|n\|` in $`\mathbb{Z}_p` exactly when
$`n \ne 0` and either $`m = 0` or $`v_p(n) < v_p(m)`. -/
theorem norm_intCast_lt_norm_intCast_iff {m n : ℤ} :
    ‖(m : ℤ_[p])‖ < ‖(n : ℤ_[p])‖ ↔ n ≠ 0 ∧ (m = 0 ∨ padicValInt p n < padicValInt p m) := by
  rw [norm_intCast_eq_padic_norm, norm_intCast_eq_padic_norm, ← Rat.cast_intCast (n := m),
    ← Rat.cast_intCast (n := n), Padic.norm_ratCast_lt_norm_ratCast_iff]
  simp only [padicValRat.of_int, ne_eq, Int.cast_eq_zero, Nat.cast_lt]

/-- The distance in $`\mathbb{Q}_p` from an element of $`\mathbb{Z}_p` to an integer is its distance
in $`\mathbb{Z}_p`. -/
theorem norm_coe_sub_intCast (x : ℤ_[p]) (a : ℤ) : ‖(x : ℚ_[p]) - a‖ = ‖x - a‖ := by
  rw [← PadicInt.coe_intCast, ← PadicInt.coe_sub, ← PadicInt.norm_def]

open Polynomial in
/-- Evaluating an integer polynomial, with coefficients cast to $`\mathbb{Q}`, at an element of
$`\mathbb{Z}_p` viewed in $`\mathbb{Q}_p` is the evaluation in $`\mathbb{Z}_p` viewed in
$`\mathbb{Q}_p`. -/
theorem aeval_coe_map (F : ℤ[X]) (x : ℤ_[p]) :
    aeval (x : ℚ_[p]) (F.map (algebraMap ℤ ℚ)) = (aeval x F : ℚ_[p]) := by
  rw [aeval_map_algebraMap, ← PadicInt.algebraMap_apply, aeval_algebraMap_apply,
    PadicInt.algebraMap_apply]

open Polynomial in
/-- For {lean}`x` integral over $`\mathbb{Z}` in a $`\mathbb{Q}`-algebra domain, an element of
$`\mathbb{Z}_p` is a root in $`\mathbb{Q}_p` of the rational minimal polynomial of {lean}`x` exactly
when it is a root in $`\mathbb{Z}_p` of the integral one, since the rational minimal polynomial is
the integral one with coefficients cast to $`\mathbb{Q}`. -/
theorem aeval_coe_minpoly_eq_zero_iff {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A] {x : A}
    (hx : IsIntegral ℤ x) (z : ℤ_[p]) :
    aeval (z : ℚ_[p]) (minpoly ℚ x) = 0 ↔ aeval z (minpoly ℤ x) = 0 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, aeval_coe_map, PadicInt.coe_eq_zero]

end PadicInt

namespace TauCeti.IsProfiniteRing

open Filter Topology

/-- The {lean}`p`-adic integers are profinite. -/
instance padicInt (p : ℕ) [Fact p.Prime] : IsProfiniteRing ℤ_[p] := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_span (n : ℕ) : ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) ∈ 𝓝 0 := by
    refine mem_of_superset (Metric.ball_mem_nhds 0 (zpow_pos hp (-n : ℤ))) fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact hy.le
  refine of_compactSpace (fun M hM ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨n, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM p (Fact.out : p.Prime).ne_one
    have h_unit : IsUnit (u : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr hu
    refine Filter.mem_of_superset (h_span n) fun y hy ↦ ?_
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy ⊢
    rw [Nat.cast_mul, Nat.cast_pow]
    exact h_unit.mul_right_dvd.mpr hy
  · have h_mem (n : ℕ) : z ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ n := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simpa using hz (p ^ n) (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
    have := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal ℤ_[p])
      (Ideal.IsPrime.ne_top inferInstance)
    have h_inf := Ideal.mem_iInf.mpr h_mem
    rwa [this, Ideal.mem_bot] at h_inf


end TauCeti.IsProfiniteRing
