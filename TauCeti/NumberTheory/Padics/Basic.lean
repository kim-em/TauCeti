/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Module.Finite.Dual
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic instances for the $`p`-adic numbers

This file provides a direct instance for the nontriviality of $`\mathbb{Q}_p`, already implied by
its field structure, and an instance expressing that $`2` is invertible. These instances support
finite-dimensional constructions and algebraic trace and norm calculations over the $`p`-adic field.

It also records that the scalar action of $`\mathbb{Z}_p` on $`\mathbb{Q}_p` multiplies norms,
$`\|a \cdot x\| = \|a\| \cdot \|x\|`. In particular the action is contractive, so $`\mathbb{Q}_p`
itself is a coefficient ring for Mathlib's Mahler isometry
{name (scope := "Mathlib.NumberTheory.Padics.MahlerBasis")}`PadicInt.mahlerEquiv` and for the Amice
transform of measures on $`\mathbb{Z}_p`.

Finally, it records that the inclusion ring homomorphism {name}`PadicInt.Coe.ringHom` from
$`\mathbb{Z}_p` to $`\mathbb{Q}_p` is the structure map of the $`\mathbb{Z}_p`-algebra
$`\mathbb{Q}_p`, and that it is a topological embedding
({forward}`PadicInt.isEmbedding_algebraMap` for the structure map) of norm at most $`1` whose range
is the closed unit ball ({forward}`TauCeti.range_padicInt_coe_ringHom`). These are the hypotheses
under which $`\mathbb{Q}_p`-valued measures of norm at most $`1` come from $`\mathbb{Z}_p`-valued
measures. It also maps exactly the maximal ideal of $`\mathbb{Z}_p` into the open unit ball
({forward}`PadicInt.norm_coe_ringHom_lt_one_iff`); together with the norm bound, this is the
hypothesis under which formal and normed Weierstrass degrees over $`\mathbb{Z}_p` are compared. A
$`\mathbb{Q}_p`-linear form bounded by $`r` on a set is bounded by $`r` on its $`\mathbb{Z}_p`-span
({forward}`PadicInt.norm_apply_le_of_mem_span_subring`). The image of $`\mathbb{Z}_p` is a
neighbourhood of zero in $`\mathbb{Q}_p` ({forward}`PadicInt.range_algebraMap_mem_nhds_zero`), and
$`0` is a limit of the powers of $`p`
({forward}`PadicInt.zero_mem_closure_algebraMap_image_powers`).

For a $`\mathbb{Q}_p`-algebra $`K`, the composite structure map, the ring homomorphism
{forward}`TauCeti.padicIntAlgebraMap` from $`\mathbb{Z}_p` to $`K`, is injective when
$`K` is nontrivial, and continuous when the structure map $`\mathbb{Q}_p \to K` is; in a
nontrivial $`K` the prime $`p` is nonzero
({forward}`TauCeti.natCast_p_ne_zero`). For a seminormed $`\mathbb{Q}_p`-algebra $`K`, it scales
norms by $`\|(1 : K)\|` ({forward}`TauCeti.norm_padicIntAlgebraMap_eq_mul_norm_one`) and is bounded
({forward}`TauCeti.exists_norm_padicIntAlgebraMap_le`), and when $`\|1\| \le 1` (including the zero
seminorm) it maps $`\mathbb{Z}_p` into the closed unit ball of $`K`; when $`\|1\| = 1` it is an
isometry ({forward}`TauCeti.isometry_padicIntAlgebraMap`; {forward}`PadicInt.norm_algebraMap` for
the structure map of a compatible $`\mathbb{Z}_p`-algebra), the norm of a natural number in $`K` is
its $`p`-adic norm ({forward}`TauCeti.norm_natCast_eq_norm_padic`), so $`p` itself has norm
$`p^{-1}` ({forward}`TauCeti.norm_natCast_p`) and satisfies $`(1 : \mathbb{R}) < p`
({forward}`TauCeti.one_lt_natCast_p`; the powers $`p^{-m}` tend to zero by
{forward}`TauCeti.tendsto_inv_natCast_p_pow`), any element of $`K` is carried into the closed unit
ball by some power of $`p` ({forward}`TauCeti.exists_pow_mul_norm_le_one`), and a nonzero integer
$`n` has norm at least $`1 / |n|` in $`K` ({forward}`TauCeti.inv_abs_le_norm_intCast`; for natural
numbers in a normed division ring, {forward}`TauCeti.norm_inv_natCast_le` states
$`\|1 / n\| \le n`).

In such an algebra a natural number prime to $`p` has norm $`1`
({forward}`TauCeti.norm_natCast_eq_one_of_not_dvd`), and natural numbers congruent modulo $`p^m` are
within $`p^{-m}` ({forward}`Nat.ModEq.norm_natCast_sub_natCast_le`). In a normed division algebra
the same holds for their integer powers when they are prime to $`p`
({forward}`Nat.ModEq.norm_natCast_zpow_sub_natCast_zpow_le`).

On the closed unit ball of an ultrametric seminormed $`\mathbb{Q}_p`-algebra, with no condition on
$`\|(1 : R)\|`, the $`p^m`-th powers of commuting elements $`x` and $`y` satisfy
$`\|x^{p^m} - y^{p^m}\| \le \max (\|x - y\|^2) (p^{-m})`
({forward}`TauCeti.norm_pow_prime_pow_sub_pow_prime_pow_le`).

In any seminormed $`\mathbb{Q}_p`-algebra, $`\|p\|` is a lower bound for the norm of a positive
natural number below $`p^2` ({forward}`TauCeti.norm_natCast_p_le_of_lt_sq`) and for the norm of a
product of positive consecutive natural numbers both below $`p^2`
({forward}`TauCeti.norm_natCast_p_le_norm_natCast_mul_succ_of_lt_sq`).

Two continuous ring homomorphisms from $`\mathbb{Q}_p` to a Hausdorff semiring are equal
({forward}`RingHom.ext_padic_of_continuous`), since they agree on the dense subfield $`\mathbb{Q}`;
for instance a continuous Frobenius lift on a $`p`-adic field fixes $`\mathbb{Q}_p`.
-/

public section

noncomputable section

namespace TauCeti

/-- A direct instance of the existing fact that the {lean}`p`-adic field has distinct zero and one.
-/
-- Avoid backtracking through Henselian-ring instances during rank and freeness synthesis.
instance (p : ℕ) [Fact (Nat.Prime p)] : Nontrivial ℚ_[p] :=
  @DivisionRing.toNontrivial _ (instFieldPadic p).toDivisionRing

/-- Two is invertible in the {lean}`p`-adic field, including when $`p = 2`. -/
instance instInvertibleTwoPadic (p : ℕ) [Fact (Nat.Prime p)] : Invertible (2 : ℚ_[p]) :=
  invertibleOfNonzero two_ne_zero

/-- For a prime {lean}`p`, $`(1 : \mathbb{R}) < (p : \mathbb{R})`. -/
theorem one_lt_natCast_p {p : ℕ} [Fact (Nat.Prime p)] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

/-- For a prime {lean}`p`, $`(0 : \mathbb{R}) < (p : \mathbb{R})`. -/
theorem natCast_p_pos {p : ℕ} [Fact (Nat.Prime p)] : (0 : ℝ) < p :=
  zero_lt_one.trans one_lt_natCast_p

/-- For a prime {lean}`p`, the real numbers $`p^{-m}` tend to zero. -/
theorem tendsto_inv_natCast_p_pow (p : ℕ) [Fact (Nat.Prime p)] :
    Filter.Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr natCast_p_pos.le)
    (inv_lt_one_of_one_lt₀ one_lt_natCast_p)

/-- On the closed unit ball of an ultrametric $`\mathbb{Q}_p`-algebra, the $`p^m`-th powers of
commuting elements {lean}`x` and {lean}`y` differ by at most the larger of $`\|x - y\|^2` and
$`p^{-m}`. -/
theorem norm_pow_prime_pow_sub_pow_prime_pow_le (p : ℕ) [hp : Fact p.Prime] {R : Type*}
    [SeminormedRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] {x y : R} (hxy : Commute x y)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
    ‖x ^ p ^ m - y ^ p ^ m‖ ≤ max (‖x - y‖ ^ 2) (((p : ℝ)⁻¹) ^ m) := by
  have hsub : ‖x - y‖ ≤ 1 := (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hx hy)
  obtain rfl | hm := eq_or_ne m 0
  · rw [pow_zero, pow_one, pow_one, pow_zero]
    exact hsub.trans (le_max_right _ _)
  have hq : 1 < p ^ m := Nat.one_lt_pow hm hp.out.one_lt
  obtain ⟨n, hn⟩ : ∃ n, p ^ m = n + 1 + 1 := ⟨p ^ m - 2, by omega⟩
  -- The first-order term is `p ^ m` times an element of the closed unit ball.
  have hlin : ‖((n + 1 + 1 : ℕ) : R) * y ^ (n + 1) * (x - y)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
    rw [← hn, mul_assoc, Nat.cast_pow, ← map_natCast (algebraMap ℚ_[p] R), ← map_pow,
      ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
    refine mul_le_of_le_one_right (by positivity) ((norm_mul_le _ _).trans ?_)
    exact (mul_le_mul ((norm_pow_le' y n.succ_pos).trans (pow_le_one₀ (norm_nonneg _) hy)) hsub
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [hn, ← sub_add_cancel (x ^ (n + 1 + 1) - y ^ (n + 1 + 1))
    (((n + 1 + 1 : ℕ) : R) * y ^ (n + 1) * (x - y))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_pow_sub_pow_sub_mul_le_sq hxy hx hy (n + 1)) (hn ▸ hlin))

/-- The scalar action of $`\mathbb{Z}_p` on $`\mathbb{Q}_p` is multiplication by the inclusion, so
it multiplies norms. This also provides the contractive action {lean}`IsBoundedSMul ℤ_[p] ℚ_[p]`. -/
instance normSMulClass_padicInt_padic (p : ℕ) [Fact (Nat.Prime p)] :
    NormSMulClass ℤ_[p] ℚ_[p] :=
  ⟨fun a x ↦ by rw [Algebra.smul_def, norm_mul, PadicInt.algebraMap_apply, PadicInt.norm_coe]⟩

end TauCeti

namespace PadicInt

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The structure map of the $`\mathbb{Z}_p`-algebra $`\mathbb{Q}_p` is the inclusion
{name}`PadicInt.Coe.ringHom`. -/
theorem algebraMap_eq_coe_ringHom : algebraMap ℤ_[p] ℚ_[p] = Coe.ringHom :=
  RingHom.ext algebraMap_apply

/-- The inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p` takes values in the closed unit ball. -/
theorem norm_coe_ringHom_le_one (a : ℤ_[p]) : ‖Coe.ringHom a‖ ≤ 1 := by
  simpa using a.norm_le_one

/-- The inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p` maps exactly the maximal ideal of $`\mathbb{Z}_p`
into the open unit ball. -/
theorem norm_coe_ringHom_lt_one_iff {a : ℤ_[p]} :
    ‖Coe.ringHom a‖ < 1 ↔ a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits]
  simp

/-- The inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p` is a topological embedding. -/
theorem isEmbedding_coe_ringHom : Topology.IsEmbedding (Coe.ringHom (p := p)) :=
  isometry_subtypeVal.isEmbedding

/-- The structure map $`\mathbb{Z}_p \to \mathbb{Q}_p` of the $`\mathbb{Z}_p`-algebra
$`\mathbb{Q}_p` is a topological embedding. -/
theorem isEmbedding_algebraMap : Topology.IsEmbedding (algebraMap ℤ_[p] ℚ_[p]) := by
  rw [algebraMap_eq_coe_ringHom]
  exact isEmbedding_coe_ringHom

/-- The image of $`\mathbb{Z}_p` is a neighbourhood of zero in $`\mathbb{Q}_p`. -/
theorem range_algebraMap_mem_nhds_zero :
    Set.range (algebraMap ℤ_[p] ℚ_[p]) ∈ nhds (0 : ℚ_[p]) :=
  isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨0, by simp⟩

/-- $`0` is a limit of powers of {lean}`p` in $`\mathbb{Q}_p`. -/
theorem zero_mem_closure_algebraMap_image_powers :
    (0 : ℚ_[p]) ∈ closure (algebraMap ℤ_[p] ℚ_[p] '' Submonoid.powers (p : ℤ_[p])) :=
  mem_closure_of_tendsto (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
    (Filter.Eventually.of_forall fun n ↦ ⟨(p : ℤ_[p]) ^ n, ⟨n, rfl⟩, by simp⟩)

/-- A $`\mathbb{Q}_p`-linear form whose values on a set {lean}`s` have absolute value at most
{lean}`r` has values of absolute value at most {lean}`r` on the whole $`\mathbb{Z}_p`-span of
{lean}`s`, by the ultrametric inequality. -/
theorem norm_apply_le_of_mem_span_subring {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    {f : V →ₗ[ℚ_[p]] ℚ_[p]} {s : Set V} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ y ∈ s, ‖f y‖ ≤ r) {x : V}
    (hx : x ∈ Submodule.span (subring p) s) : ‖f x‖ ≤ r :=
  (f.restrictScalars (subring p)).norm_apply_le_of_mem_span
    (fun c ↦ (mem_subring_iff p).mp c.property) hr hf hx

end PadicInt

namespace TauCeti

/-- The image of the inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p` is the closed unit ball. -/
@[simp]
theorem range_padicInt_coe_ringHom {p : ℕ} [Fact (Nat.Prime p)] :
    Set.range (PadicInt.Coe.ringHom (p := p)) = Metric.closedBall 0 1 := by
  rw [funext PadicInt.Coe.ringHom_apply]
  exact Subtype.range_coe_subtype.trans (Set.ext fun _ ↦ mem_closedBall_zero_iff.symm)

section Algebra

variable (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Semiring K] [Algebra ℚ_[p] K]

/-- The structure map $`\mathbb{Z}_p \to K` of a $`\mathbb{Q}_p`-algebra {lean}`K`, through
$`\mathbb{Q}_p`. For a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| = 1` it is an isometry
({forward}`TauCeti.isometry_padicIntAlgebraMap`). -/
def padicIntAlgebraMap : ℤ_[p] →+* K :=
  (algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom

variable {p K}

/-- The structure map $`\mathbb{Z}_p \to K` is the composite of the inclusion
$`\mathbb{Z}_p \to \mathbb{Q}_p` with the structure map $`\mathbb{Q}_p \to K`. -/
theorem padicIntAlgebraMap_def :
    padicIntAlgebraMap p K = (algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom :=
  (rfl)

@[simp]
theorem padicIntAlgebraMap_apply (a : ℤ_[p]) :
    padicIntAlgebraMap p K a = algebraMap ℚ_[p] K a := by
  rw [padicIntAlgebraMap_def, RingHom.comp_apply, PadicInt.Coe.ringHom_apply]

/-- The structure map $`\mathbb{Z}_p \to K` is injective when {lean}`K` is nontrivial. -/
theorem padicIntAlgebraMap_injective [Nontrivial K] :
    Function.Injective (padicIntAlgebraMap p K) := by
  rw [padicIntAlgebraMap_def, RingHom.coe_comp]
  exact (algebraMap ℚ_[p] K).injective.comp PadicInt.isEmbedding_coe_ringHom.injective

/-- The structure map $`\mathbb{Z}_p \to K` is continuous when the structure map
$`\mathbb{Q}_p \to K` is. -/
theorem continuous_padicIntAlgebraMap [TopologicalSpace K] (h : Continuous (algebraMap ℚ_[p] K)) :
    Continuous (padicIntAlgebraMap p K) := by
  rw [padicIntAlgebraMap_def, RingHom.coe_comp]
  exact h.comp PadicInt.isEmbedding_coe_ringHom.continuous

/-- In a nontrivial $`\mathbb{Q}_p`-algebra, the prime {lean}`p` is nonzero. -/
theorem natCast_p_ne_zero [Nontrivial K] : (p : K) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ_[p] K)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

end Algebra

section NormedAlgebra

variable {p : ℕ} [Fact (Nat.Prime p)] {K : Type*} [SeminormedRing K] [NormedAlgebra ℚ_[p] K]

/-- In a seminormed $`\mathbb{Q}_p`-algebra, the structure map $`\mathbb{Z}_p \to K` scales norms by
$`\|(1 : K)\|`. -/
theorem norm_padicIntAlgebraMap_eq_mul_norm_one (a : ℤ_[p]) :
    ‖padicIntAlgebraMap p K a‖ = ‖a‖ * ‖(1 : K)‖ := by
  rw [padicIntAlgebraMap_apply, norm_algebraMap, PadicInt.norm_coe]

/-- In a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| = 1`, the structure map
$`\mathbb{Z}_p \to K` preserves norms. -/
theorem norm_padicIntAlgebraMap [NormOneClass K] (a : ℤ_[p]) :
    ‖padicIntAlgebraMap p K a‖ = ‖a‖ := by
  rw [norm_padicIntAlgebraMap_eq_mul_norm_one, norm_one, mul_one]

/-- In a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| = 1`, the structure map
$`\mathbb{Z}_p \to K` of a compatible $`\mathbb{Z}_p`-algebra structure preserves norms. -/
@[simp]
theorem _root_.PadicInt.norm_algebraMap [NormOneClass K] [Algebra ℤ_[p] K]
    [IsScalarTower ℤ_[p] ℚ_[p] K] (a : ℤ_[p]) : ‖algebraMap ℤ_[p] K a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, PadicInt.algebraMap_apply,
    ← padicIntAlgebraMap_apply, norm_padicIntAlgebraMap]

/-- In a seminormed $`\mathbb{Q}_p`-algebra, the structure map $`\mathbb{Z}_p \to K` is bounded:
{lean}`∀ a : ℤ_[p], ‖padicIntAlgebraMap p K a‖ ≤ ‖(1 : K)‖ * ‖a‖`. -/
theorem exists_norm_padicIntAlgebraMap_le :
    ∃ C : ℝ, ∀ a : ℤ_[p], ‖padicIntAlgebraMap p K a‖ ≤ C * ‖a‖ :=
  ⟨‖(1 : K)‖, fun a ↦ ((norm_padicIntAlgebraMap_eq_mul_norm_one a).trans (mul_comm _ _)).le⟩

/-- In a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| = 1`, the structure map
$`\mathbb{Z}_p \to K` is an isometry. -/
theorem isometry_padicIntAlgebraMap [NormOneClass K] : Isometry (padicIntAlgebraMap p K) :=
  AddMonoidHomClass.isometry_of_norm _ norm_padicIntAlgebraMap

/-- In a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| \le 1`, the structure map
$`\mathbb{Z}_p \to K` takes values in the closed unit ball. This includes the zero seminorm, where
$`\|1\| = 0`. -/
theorem norm_padicIntAlgebraMap_le_one (h : ‖(1 : K)‖ ≤ 1) (a : ℤ_[p]) :
    ‖padicIntAlgebraMap p K a‖ ≤ 1 := by
  rw [norm_padicIntAlgebraMap_eq_mul_norm_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.norm_le_one).trans h

/-- The norm of a natural number in a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| = 1` is its
{lean}`p`-adic norm. -/
theorem norm_natCast_eq_norm_padic [NormOneClass K] (m : ℕ) : ‖(m : K)‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']

/-- In a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| = 1`, the prime {lean}`p` has norm
$`p^{-1}`. -/
theorem norm_natCast_p [NormOneClass K] : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [norm_natCast_eq_norm_padic (p := p), Padic.norm_p]

/-- A natural number not divisible by {lean}`p` has norm one in a seminormed $`\mathbb{Q}_p`-algebra
with $`\|1\| = 1`. -/
theorem norm_natCast_eq_one_of_not_dvd [NormOneClass K] {n : ℕ} (hn : ¬ p ∣ n) :
    ‖(n : K)‖ = 1 := by
  rw [norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn

/-- Natural numbers congruent modulo $`p^m` are within $`p^{-m}` in a seminormed
$`\mathbb{Q}_p`-algebra with $`\|1\| = 1`. -/
theorem _root_.Nat.ModEq.norm_natCast_sub_natCast_le [NormOneClass K] {a b m : ℕ}
    (h : a ≡ b [MOD p ^ m]) : ‖(a : K) - (b : K)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ (a : ℤ) - b := Nat.modEq_iff_dvd.mp h.symm
  have hle := (Padic.norm_int_le_pow_iff_dvd (p := p) ((a : ℤ) - b) m).mpr (by exact_mod_cast hdvd)
  rw [← map_natCast (algebraMap ℚ_[p] K) a, ← map_natCast (algebraMap ℚ_[p] K) b, ← map_sub,
    norm_algebraMap']
  simpa using hle

/-- For natural numbers prime to {lean}`p` and congruent modulo $`p^m`, the {lean}`k`-th powers are
within $`p^{-m}` for every integer {lean}`k`. -/
theorem _root_.Nat.ModEq.norm_natCast_zpow_sub_natCast_zpow_le {L : Type*} [NormedDivisionRing L]
    [NormedAlgebra ℚ_[p] L] {a b m : ℕ} (h : a ≡ b [MOD p ^ m]) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (k : ℤ) : ‖(a : L) ^ k - (b : L) ^ k‖ ≤ ((p : ℝ)⁻¹) ^ m :=
  have : IsUltrametricDist L := .of_normedAlgebra ℚ_[p]
  (norm_zpow_sub_zpow_le_norm_sub (norm_natCast_eq_one_of_not_dvd ha)
    (norm_natCast_eq_one_of_not_dvd hb) k).trans h.norm_natCast_sub_natCast_le

/-- Every positive natural number strictly below $`p^2` has norm at least $`\|(p : K)\|` in a
seminormed $`\mathbb{Q}_p`-algebra {lean}`K`. -/
theorem norm_natCast_p_le_of_lt_sq {n : ℕ} (hn : 0 < n) (hlt : n < p ^ 2) :
    ‖(p : K)‖ ≤ ‖(n : K)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, ← map_natCast (algebraMap ℚ_[p] K) n,
    norm_algebraMap, norm_algebraMap]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : p.Prime := Fact.out
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hmp : m < p := by
      rwa [pow_two, Nat.mul_lt_mul_left hp.pos] at hlt
    rw [Nat.cast_mul, norm_mul,
      Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime hm hmp hp), mul_one]
  · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd), Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)

/-- In a seminormed $`\mathbb{Q}_p`-algebra {lean}`K`, the product of two positive consecutive
natural numbers strictly below $`p^2` has norm at least $`\|(p : K)\|`. -/
theorem norm_natCast_p_le_norm_natCast_mul_succ_of_lt_sq {n : ℕ} (hn : 0 < n)
    (hlt : n + 1 < p ^ 2) : ‖(p : K)‖ ≤ ‖((n * (n + 1) : ℕ) : K)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, ← map_natCast (algebraMap ℚ_[p] K) (n * (n + 1)),
    norm_algebraMap, norm_algebraMap]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : p.Prime := Fact.out
  rw [Nat.cast_mul, norm_mul]
  by_cases hd : p ∣ n
  · have hs : ¬ p ∣ n + 1 := fun hs ↦ hp.not_dvd_one ((Nat.dvd_add_right hd).mp hs)
    rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hs), mul_one]
    exact norm_natCast_p_le_of_lt_sq (K := ℚ_[p]) hn (by omega)
  · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd), one_mul]
    exact norm_natCast_p_le_of_lt_sq (K := ℚ_[p]) n.succ_pos hlt

/-- In a seminormed $`\mathbb{Q}_p`-algebra {lean}`K`, multiplying any $`x : K` by a sufficiently
large power of {lean}`p` puts it in the closed unit ball. -/
theorem exists_pow_mul_norm_le_one (x : K) : ∃ m : ℕ, ‖(p : K) ^ m * x‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (‖(1 : K)‖ * ‖x‖) (one_lt_natCast_p (p := p))
  refine ⟨m, ?_⟩
  have hpm : ‖(p : K) ^ m‖ = ((p : ℝ) ^ m)⁻¹ * ‖(1 : K)‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), ← map_pow, norm_algebraMap, norm_pow, Padic.norm_p,
      inv_pow]
  have hle : ‖(p : K) ^ m * x‖ ≤ ((p : ℝ) ^ m)⁻¹ * (‖(1 : K)‖ * ‖x‖) := by
    refine (norm_mul_le _ _).trans ?_
    rw [hpm, mul_assoc]
  exact hle.trans <| (inv_mul_le_iff₀
    (pow_pos (zero_lt_one.trans (one_lt_natCast_p (p := p))) m)).2 (by simpa using hm.le)

/-- In a seminormed $`\mathbb{Q}_p`-algebra with $`\|1\| = 1`, an integer {lean}`n` has norm at
least $`1 / |n|`, because the {lean}`p`-part of {lean}`n` divides {lean}`n`. For $`n = 0` both sides
are $`0` by the convention $`0^{-1} = 0`. -/
theorem inv_abs_le_norm_intCast (p : ℕ) [Fact (Nat.Prime p)] {K : Type*} [SeminormedRing K]
    [NormedAlgebra ℚ_[p] K] [NormOneClass K] (n : ℤ) : (|n| : ℝ)⁻¹ ≤ ‖(n : K)‖ := by
  rw [← norm_natAbs n, norm_natCast_eq_norm_padic (p := p), ← Int.cast_abs, ← Nat.cast_natAbs]
  exact Padic.inv_natCast_le_norm_natCast n.natAbs

/-- In a normed division ring that is a normed $`\mathbb{Q}_p`-algebra, $`\|1 / n\| \le n`: the
inverse form of {name}`Padic.inv_natCast_le_norm_natCast`. For $`n = 0` the left side is $`0`. -/
theorem norm_inv_natCast_le (p : ℕ) [Fact (Nat.Prime p)] {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℚ_[p] K] (n : ℕ) : ‖(n : K)⁻¹‖ ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [norm_inv, norm_natCast_eq_norm_padic (p := p)]
  exact inv_le_of_inv_le₀ (by positivity) (Padic.inv_natCast_le_norm_natCast n)

end NormedAlgebra

/-- In a seminormed ring with $`\|1\| = 1` and a contractive $`\mathbb{Z}_p`-action, a natural
number has norm at most its {lean}`p`-adic norm. -/
theorem norm_natCast_le_norm_natCast_padic {p : ℕ} [Fact (Nat.Prime p)] {K : Type*}
    [SeminormedRing K] [NormOneClass K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] (m : ℕ) :
    ‖(m : K)‖ ≤ ‖(m : ℚ_[p])‖ := by
  simpa [PadicInt.norm_def] using norm_algebraMap_le_of_norm_one_le_one (A := K) norm_one.le
    (m : ℤ_[p])

end TauCeti

namespace RingHom

variable {p : ℕ} [Fact (Nat.Prime p)] {F L : Type*} [Semiring L] [TopologicalSpace L] [T2Space L]
  [FunLike F ℚ_[p] L] [RingHomClass F ℚ_[p] L]

/-- Two continuous ring homomorphisms from $`\mathbb{Q}_p` to a Hausdorff semiring are equal: they
agree on the dense subfield $`\mathbb{Q}`. -/
theorem ext_padic_of_continuous (f g : F) (hf : Continuous f) (hg : Continuous g) : f = g := by
  have hℚ : ∀ r : ℚ, f r = g r := fun r ↦ by
    simpa using DFunLike.congr_fun (RingHom.ext_rat
      ((f : ℚ_[p] →+* L).comp (Rat.castHom ℚ_[p])) ((g : ℚ_[p] →+* L).comp (Rat.castHom ℚ_[p]))) r
  exact DFunLike.coe_injective ((Padic.denseRange_ratCast p).equalizer hf hg (funext hℚ))

end RingHom
