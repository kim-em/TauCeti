/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NoncrossingPartition.PowerSeries
public import TauCeti.Probability.FreeProbability.Cumulant.Free
public import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The moment series and the free cumulant series of one variable

Let $`\varphi : A \to R` be a function on a monoid (in free probability, a linear functional on an
algebra) and let $`a \in A`. The _moment series_ and the _free cumulant series_ of $`a` are the
formal power series

$`M(z) = \sum_{n \ge 0} \varphi (a^n) z^n` and
$`C(z) = 1 + \sum_{n \ge 1} \kappa_n(a, \ldots, a) z^n = 1 + z R(z)`,

where $`R(z) = \sum_{n \ge 0} \kappa_{n+1}(a, \ldots, a) z^n` is the formal _R-series_ of $`a`, the
formal counterpart of Voiculescu's R-transform. For a normalised $`\varphi`, $`\varphi 1 = 1`, they
satisfy the functional equations

$`M(z) = C(z M(z))` and $`M(z) = 1 + z M(z) R(z M(z))`,

proved coefficientwise from the moment–cumulant formula, by the recurrence of noncrossing partitions
by the part containing the first position. Conversely $`C` is the only power series with
$`C(z M(z)) = M(z)`, and it is computed from $`M` as $`C = M \circ (z M)^{-1}`, using Mathlib's
compositional inverse {name}`PowerSeries.substInvOfIsUnit` of $`z M(z)`, whose linear coefficient is
$`\varphi 1 = 1`. These are formal identities: nothing is said about convergence or about the
analytic R-transform of a measure.

The R-series behaves additively: it is additive on elements of freely independent subalgebras,
adding a scalar $`c` to $`a` adds the constant $`c` to it, and rescaling $`a` by $`c` rescales $`M`
and $`C` by $`c`, so that $`R_{c a}(z) = c R_a(c z)`. For normalised functionals, the free cumulant
series and the moment series determine each other.

## Main definitions

* {forward}`TauCeti.momentSeries` of $`\varphi` and $`a` — the moment series
  $`M(z) = \sum_{n \ge 0} \varphi (a^n) z^n`.
* {forward}`TauCeti.freeCumulantSeries` of $`\varphi` and $`a` — the free cumulant series
  $`C(z) = 1 + \sum_{n \ge 1} \kappa_n z^n`.
* {forward}`TauCeti.rSeries` of $`\varphi` and $`a` — the R-series
  $`R(z) = \sum_{n \ge 0} \kappa_{n+1} z^n`, with
  {forward}`TauCeti.freeCumulantSeries_eq_one_add_X_mul_rSeries` stating $`C(z) = 1 + z R(z)`.

## Main results

* {forward}`TauCeti.apply_pow_eq_sum_prod_coeff_freeCumulantSeries` — the moment–cumulant formula
  for a single variable,
  $`\varphi(a^n) = \sum_{\pi \in \operatorname{NC}(n)} \prod_{B \in \pi} \kappa_{|B|}(a, \ldots, a)`.
* {forward}`TauCeti.freeCumulantSeries_subst_X_mul_momentSeries` — the functional equation
  $`C(z M(z)) = M(z)`, and
  {forward}`TauCeti.momentSeries_eq_one_add_X_mul_momentSeries_mul_rSeries_subst` — its R-series
  form $`M(z) = 1 + z M(z) R(z M(z))`.
* {forward}`TauCeti.eq_freeCumulantSeries_of_subst_eq` and
  {forward}`TauCeti.freeCumulantSeries_eq_subst_substInvOfIsUnit` — the free cumulant series is the
  only solution of $`C(z M(z)) = M(z)`, namely $`C = M \circ (z M)^{-1}`.
* {forward}`TauCeti.freeCumulantSeries_congr` — equal moment series give equal free cumulant series,
  and {forward}`TauCeti.freeCumulantSeries_eq_iff_momentSeries_eq` — conversely for normalised
  functionals.
* {forward}`TauCeti.IsFreelyIndependent.rSeries_sum` and
  {forward}`TauCeti.IsFreelyIndependent.rSeries_add` — the R-series is additive on elements of
  freely independent subalgebras, with the element versions
  {forward}`TauCeti.IsFreelyIndependentElements.rSeries_sum` and
  {forward}`TauCeti.IsFreelyIndependentElements.rSeries_add`.
* {forward}`TauCeti.rSeries_add_algebraMap`, {forward}`TauCeti.momentSeries_smul`,
  {forward}`TauCeti.freeCumulantSeries_smul` and {forward}`TauCeti.rSeries_smul` — shifts and
  dilations.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lecture 16 (the
  functional relation between the moment series and the cumulant series of one variable) and
  Lecture 12 (the R-transform and its additivity on free variables, Theorem 12.7).
* D. Voiculescu, _Addition of certain noncommuting random variables_, J. Funct. Anal. 66 (1986),
  323–346.
-/

public section

open Finset PowerSeries

namespace TauCeti

variable {R A : Type*}

section MomentSeries

variable [Semiring R] [Monoid A] (φ : A → R) (a : A)

/-- The _moment series_ $`M(z) = \sum_{n \ge 0} \varphi (a^n) z^n` of {lean}`a` with respect to
{lean}`φ`. Its constant coefficient is {lean}`φ 1`, which is $`1` for a normalised {lean}`φ`. -/
def momentSeries : R⟦X⟧ :=
  PowerSeries.mk fun n => φ (a ^ n)

/-- The coefficients of the moment series are the moments. -/
@[simp]
theorem coeff_momentSeries (n : ℕ) : coeff n (momentSeries φ a) = φ (a ^ n) := by
  rw [momentSeries, coeff_mk]

/-- The constant coefficient of the moment series is {lean}`φ 1`. -/
@[simp]
theorem constantCoeff_momentSeries : constantCoeff (momentSeries φ a) = φ 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_momentSeries, pow_zero]

end MomentSeries

/-- Rescaling {lean}`a` by {lean}`c` rescales its moment series: $`M_{c a}(z) = M_a(c z)`. -/
theorem momentSeries_smul [CommSemiring R] [Semiring A] [Algebra R A] (φ : A →ₗ[R] R) (c : R)
    (a : A) : momentSeries φ (c • a) = rescale c (momentSeries φ a) := by
  ext n
  rw [coeff_momentSeries, coeff_rescale, coeff_momentSeries, smul_pow, map_smul, smul_eq_mul]

variable [CommRing R]

section Monoid

variable [Monoid A] (φ : A → R) (a : A)

/-- The _free cumulant series_ $`C(z) = 1 + \sum_{n \ge 1} \kappa_n(a, \ldots, a) z^n` of {lean}`a`
with respect to {lean}`φ`, whose $`n`-th coefficient is the free cumulant of the constant word of
length $`n`. -/
def freeCumulantSeries : R⟦X⟧ :=
  PowerSeries.mk fun n => freeCumulant φ (fun _ : Fin n => a) univ

/-- The {lean}`n`-th coefficient of the free cumulant series is the free cumulant
$`\kappa_n(a, \ldots, a)`. -/
@[simp]
theorem coeff_freeCumulantSeries (n : ℕ) :
    coeff n (freeCumulantSeries φ a) = freeCumulant φ (fun _ : Fin n => a) univ := by
  rw [freeCumulantSeries, coeff_mk]

/-- The free cumulant of a constant word along any finite set {lean}`s` of positions in a linear
order is the coefficient of the free cumulant series at {lean}`#s`. -/
theorem freeCumulant_const_eq_coeff_freeCumulantSeries {α : Type*} [LinearOrder α]
    (s : Finset α) : freeCumulant φ (fun _ => a) s = coeff #s (freeCumulantSeries φ a) := by
  have h := freeCumulant_comp_of_strictMonoOn (s := univ) φ
    ((s.orderEmbOfFin rfl).strictMono.strictMonoOn _) fun _ => a
  simp only [image_orderEmbOfFin_univ, Function.comp_def] at h
  rw [coeff_freeCumulantSeries, ← h]

/-- The constant coefficient of the free cumulant series is $`1`. -/
@[simp]
theorem constantCoeff_freeCumulantSeries : constantCoeff (freeCumulantSeries φ a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_freeCumulantSeries, univ_eq_empty,
    freeCumulant_empty]

/-- The linear coefficient of the free cumulant series is the mean $`\kappa_1(a) = \varphi a`. -/
theorem coeff_one_freeCumulantSeries : coeff 1 (freeCumulantSeries φ a) = φ a := by
  rw [coeff_freeCumulantSeries, univ_unique, freeCumulant_singleton]

/-- The quadratic coefficient of the free cumulant series is the variance
$`\kappa_2(a, a) = \varphi (a^2) - \varphi a^2`. -/
theorem coeff_two_freeCumulantSeries :
    coeff 2 (freeCumulantSeries φ a) = φ (a ^ 2) - φ a ^ 2 := by
  rw [coeff_freeCumulantSeries, univ_fin2, freeCumulant_pair φ _ Fin.zero_lt_one, sq, sq]

/-- The _R-series_ $`R(z) = \sum_{n \ge 0} \kappa_{n+1}(a, \ldots, a) z^n` of {lean}`a` with respect
to {lean}`φ`, the formal R-transform, so that $`C(z) = 1 + z R(z)`. -/
def rSeries : R⟦X⟧ :=
  PowerSeries.mk fun n => freeCumulant φ (fun _ : Fin (n + 1) => a) univ

/-- The {lean}`n`-th coefficient of the R-series is the free cumulant $`\kappa_{n+1}(a, \ldots, a)`.
-/
@[simp]
theorem coeff_rSeries (n : ℕ) :
    coeff n (rSeries φ a) = freeCumulant φ (fun _ : Fin (n + 1) => a) univ := by
  rw [rSeries, coeff_mk]

/-- The constant coefficient of the R-series is the mean {lean}`φ a`. -/
@[simp]
theorem constantCoeff_rSeries : constantCoeff (rSeries φ a) = φ a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rSeries, Nat.zero_add, univ_unique,
    freeCumulant_singleton]

/-- The free cumulant series is $`C(z) = 1 + z R(z)`. -/
theorem freeCumulantSeries_eq_one_add_X_mul_rSeries :
    freeCumulantSeries φ a = 1 + X * rSeries φ a := by
  ext (_ | n)
  · simp
  · simp [coeff_succ_X_mul]

/-- The coefficient of the free cumulant series at $`n + 1` is the coefficient of the R-series at
{lean}`n`. -/
theorem coeff_succ_freeCumulantSeries (n : ℕ) :
    coeff (n + 1) (freeCumulantSeries φ a) = coeff n (rSeries φ a) := by
  rw [coeff_freeCumulantSeries, coeff_rSeries]

/-- The free cumulant series depends only on the moments of positive degree: if
$`\varphi (a^n) = \psi (b^n)` for every $`n \ne 0`, then {lean}`a` and {lean}`b` have the same free
cumulants, since the blocks of a partition are nonempty. No normalisation is needed. -/
theorem freeCumulantSeries_congr {B : Type*} [Monoid B] {ψ : B → R} {b : B}
    (h : ∀ n, n ≠ 0 → coeff n (momentSeries φ a) = coeff n (momentSeries ψ b)) :
    freeCumulantSeries φ a = freeCumulantSeries ψ b := by
  ext n
  simp_rw [coeff_freeCumulantSeries, freeCumulant_eq_sum_mu_mul_partitionMoment,
    partitionMoment_const, ← coeff_momentSeries]
  exact Finset.sum_congr rfl fun π _ => congrArg _ (Finset.prod_congr rfl fun s hs =>
    h _ (π.val.nonempty_of_mem_parts hs).card_ne_zero)

/-- The R-series depends only on the moments of positive degree. No normalisation is needed. -/
theorem rSeries_congr {B : Type*} [Monoid B] {ψ : B → R} {b : B}
    (h : ∀ n, n ≠ 0 → coeff n (momentSeries φ a) = coeff n (momentSeries ψ b)) :
    rSeries φ a = rSeries ψ b := by
  ext n
  rw [← coeff_succ_freeCumulantSeries, ← coeff_succ_freeCumulantSeries,
    freeCumulantSeries_congr φ a h]

variable {φ}

/-- _The moment–cumulant formula for a single variable_: for a normalised {lean}`φ`, the moment
{lean}`φ (a ^ #s)` is the sum over the noncrossing partitions $`\pi` of a finite set {lean}`s` of
positions of the products $`\prod_{B \in \pi} \kappa_{|B|}(a, \ldots, a)` of the coefficients of the
free cumulant series. -/
theorem apply_pow_eq_sum_prod_coeff_freeCumulantSeries (hφ : φ 1 = 1) {α : Type*}
    [LinearOrder α] (s : Finset α) :
    φ (a ^ #s) =
      ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, coeff #B (freeCumulantSeries φ a) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rw [card_empty, pow_zero, hφ, Fintype.sum_unique,
      Finpartition.parts_eq_empty_iff.2 rfl, prod_empty]
  simp_rw [← freeCumulant_const_eq_coeff_freeCumulantSeries]
  rw [← apply_prod_eq_sum_prod_freeCumulant φ (fun _ => a) hs]
  simp

/-- _The moment–cumulant functional equation_: for a normalised {lean}`φ`, the moment series and the
free cumulant series of {lean}`a` satisfy $`C(z M(z)) = M(z)`. -/
theorem freeCumulantSeries_subst_X_mul_momentSeries (hφ : φ 1 = 1) :
    (freeCumulantSeries φ a).subst (X * momentSeries φ a) = momentSeries φ a :=
  NoncrossingPartition.subst_eq_of_forall_sum_prod_coeff_eq (α := ℕ)
    (constantCoeff_freeCumulantSeries φ a) fun s => by
      rw [coeff_momentSeries, apply_pow_eq_sum_prod_coeff_freeCumulantSeries a hφ]

/-- _The functional equation of the R-series_: for a normalised {lean}`φ`,
$`M(z) = 1 + z M(z) R(z M(z))`. -/
theorem momentSeries_eq_one_add_X_mul_momentSeries_mul_rSeries_subst (hφ : φ 1 = 1) :
    momentSeries φ a =
      1 + X * momentSeries φ a * (rSeries φ a).subst (X * momentSeries φ a) := by
  have hM : HasSubst (X * momentSeries φ a) :=
    .of_constantCoeff_zero' (by simp)
  conv_lhs => rw [← freeCumulantSeries_subst_X_mul_momentSeries a hφ,
    freeCumulantSeries_eq_one_add_X_mul_rSeries]
  rw [subst_add hM, subst_mul hM, subst_one, subst_X hM]

/-- For a normalised {lean}`φ`, the linear coefficient of $`z M(z)` is the unit {lean}`φ 1 = 1`, so
that $`z M(z)` has a compositional inverse. -/
theorem isUnit_coeff_one_X_mul_momentSeries (hφ : φ 1 = 1) :
    IsUnit (coeff 1 (X * momentSeries φ a)) := by
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_momentSeries, hφ]
  exact isUnit_one

/-- _Uniqueness of the free cumulant series_: for a normalised {lean}`φ`, every power series
{name}`C` with $`C(z M(z)) = M(z)` is the free cumulant series. -/
theorem eq_freeCumulantSeries_of_subst_eq (hφ : φ 1 = 1) {C : R⟦X⟧}
    (h : C.subst (X * momentSeries φ a) = momentSeries φ a) : C = freeCumulantSeries φ a := by
  have h0 : constantCoeff (X * momentSeries φ a) = 0 := by simp
  have hu := isUnit_coeff_one_X_mul_momentSeries a hφ
  rw [(subst_eq_iff_eq_subst_substInvOfIsUnit h0 hu).mp h,
    ← (subst_eq_iff_eq_subst_substInvOfIsUnit h0 hu).mp
      (freeCumulantSeries_subst_X_mul_momentSeries a hφ)]

/-- For a normalised {lean}`φ`, the free cumulant series is the moment series composed with the
compositional inverse of $`z M(z)`: $`C = M \circ (z M)^{-1}`. -/
theorem freeCumulantSeries_eq_subst_substInvOfIsUnit (hφ : φ 1 = 1) :
    freeCumulantSeries φ a = (momentSeries φ a).subst
      ((X * momentSeries φ a).substInvOfIsUnit (isUnit_coeff_one_X_mul_momentSeries a hφ)) :=
  (subst_eq_iff_eq_subst_substInvOfIsUnit (by simp) _).mp
    (freeCumulantSeries_subst_X_mul_momentSeries a hφ)

/-- For normalised functionals, two elements have the same moment series exactly when they have the
same free cumulant series. -/
theorem freeCumulantSeries_eq_iff_momentSeries_eq (hφ : φ 1 = 1) {B : Type*} [Monoid B]
    {ψ : B → R} {b : B} (hψ : ψ 1 = 1) :
    freeCumulantSeries φ a = freeCumulantSeries ψ b ↔ momentSeries φ a = momentSeries ψ b := by
  refine ⟨fun h => ?_, fun h => freeCumulantSeries_congr φ a fun n _ => congrArg (coeff n) h⟩
  -- Both moments are the noncrossing-partition sums of the common free cumulants.
  ext n
  have ha := apply_pow_eq_sum_prod_coeff_freeCumulantSeries a hφ (univ : Finset (Fin n))
  have hb := apply_pow_eq_sum_prod_coeff_freeCumulantSeries b hψ (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at ha hb
  rw [coeff_momentSeries, coeff_momentSeries, ha, hb, h]

/-- For a normalised {lean}`φ`, the free cumulant series of $`1` is $`1 + X`. -/
@[simp]
theorem freeCumulantSeries_one (hφ : φ 1 = 1) :
    freeCumulantSeries φ (1 : A) = 1 + X := by
  refine (eq_freeCumulantSeries_of_subst_eq (1 : A) hφ ?_).symm
  have hX : HasSubst (X * momentSeries φ (1 : A)) := .of_constantCoeff_zero' (by simp)
  rw [subst_add hX, subst_one, subst_X hX]
  ext (_ | n) <;> simp [hφ, coeff_succ_X_mul]

end Monoid

section Algebra

variable [Semiring A] [Algebra R A] {φ : A →ₗ[R] R}

/-- Rescaling {lean}`a` by {lean}`c` rescales its free cumulant series: $`C_{c a}(z) = C_a(c z)`,
since $`\kappa_n` is multilinear. -/
theorem freeCumulantSeries_smul (φ : A →ₗ[R] R) (c : R) (a : A) :
    freeCumulantSeries φ (c • a) = rescale c (freeCumulantSeries φ a) := by
  ext n
  have h := (freeCumulantMultilinear (α := Fin n) φ).map_smul_univ (fun _ => c) fun _ => a
  rw [freeCumulantMultilinear_apply, freeCumulantMultilinear_apply, prod_const, card_univ,
    Fintype.card_fin, smul_eq_mul, RingHom.id_apply] at h
  rw [coeff_freeCumulantSeries, coeff_rescale, coeff_freeCumulantSeries, h]

/-- For a normalised {lean}`φ`, adding the scalar {lean}`c` to {lean}`a` adds the constant {lean}`c`
to its R-series: $`R_{a + c}(z) = R_a(z) + c`. Only the mean $`\kappa_1` changes. -/
theorem rSeries_add_algebraMap (hφ : φ 1 = 1) (a : A) (c : R) :
    rSeries φ (a + algebraMap R A c) = rSeries φ a + PowerSeries.C c := by
  ext (_ | n)
  · simp [Algebra.algebraMap_eq_smul_one, hφ]
  · rw [coeff_rSeries, map_add, coeff_rSeries, coeff_succ_C, add_zero]
    exact freeCumulant_add_algebraMap φ (fun _ => a) hφ (fun _ => c)
      (by rw [card_univ, Fintype.card_fin]; omega)

/-- Rescaling {lean}`a` by {lean}`c` transforms its R-series by $`R_{c a}(z) = c R_a(c z)`. -/
theorem rSeries_smul (φ : A →ₗ[R] R) (c : R) (a : A) :
    rSeries φ (c • a) = c • rescale c (rSeries φ a) := by
  ext n
  simp [pow_succ', mul_assoc]

/-- The R-series of $`0` vanishes. -/
@[simp]
theorem rSeries_zero : rSeries φ (0 : A) = 0 := by
  ext n
  rw [coeff_rSeries, ← freeCumulantMultilinear_apply,
    (freeCumulantMultilinear φ).map_coord_zero 0 rfl, map_zero]

/-- For a normalised {lean}`φ`, the R-series of the scalar $`c \cdot 1` is the constant {lean}`c`:
its only nonzero free cumulant is its mean. -/
@[simp]
theorem rSeries_algebraMap (hφ : φ 1 = 1) (c : R) :
    rSeries φ (algebraMap R A c) = PowerSeries.C c := by
  simpa using rSeries_add_algebraMap hφ 0 c

/-- _The R-series is additive on free families_: if each $`a(k)` lies in the subalgebra $`B(k)`,
with {lean}`B` freely independent for a normalised {lean}`φ`, then
$`R_{\sum_{k \in T} a(k)} = \sum_{k \in T} R_{a(k)}`.
-/
theorem IsFreelyIndependent.rSeries_sum {ι : Type*} {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) (hφ : φ 1 = 1) {T : Finset ι} {a : ι → A}
    (ha : ∀ k ∈ T, a k ∈ B k) :
    rSeries φ (∑ k ∈ T, a k) = ∑ k ∈ T, rSeries φ (a k) := by
  ext n
  rw [coeff_rSeries, map_sum, h.freeCumulant_sum hφ (fun k hk _ _ => ha k hk) univ_nonempty]
  simp

/-- _The R-series is additive on two free subalgebras_: if {lean}`a ∈ B i` and {lean}`b ∈ B j` for
$`i \ne j`, with {lean}`B` freely independent for a normalised {lean}`φ`, then
$`R_{a + b} = R_a + R_b`. -/
theorem IsFreelyIndependent.rSeries_add {ι : Type*} {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j) {a b : A}
    (ha : a ∈ B i) (hb : b ∈ B j) :
    rSeries φ (a + b) = rSeries φ a + rSeries φ b := by
  ext n
  rw [coeff_rSeries, map_add, h.freeCumulant_add hφ hij (fun _ _ => ha) (fun _ _ => hb)
    univ_nonempty, coeff_rSeries, coeff_rSeries]

/-- _The R-series is additive on free elements_: if the elements $`c(k)` are freely independent
for a normalised {lean}`φ`, then $`R_{\sum_{k \in T} c(k)} = \sum_{k \in T} R_{c(k)}`. -/
theorem IsFreelyIndependentElements.rSeries_sum {ι : Type*} {c : ι → A}
    (h : IsFreelyIndependentElements φ c) (hφ : φ 1 = 1) (T : Finset ι) :
    rSeries φ (∑ k ∈ T, c k) = ∑ k ∈ T, rSeries φ (c k) :=
  (isFreelyIndependentElements_iff.mp h).rSeries_sum hφ fun k _ =>
    Algebra.self_mem_adjoin_singleton R (c k)

/-- _The R-series is additive on two free elements_: if {lean}`c i` and {lean}`c j`, for $`i \ne j`,
belong to a freely independent family for a normalised {lean}`φ`, then
$`R_{c i + c j} = R_{c i} + R_{c j}`. -/
theorem IsFreelyIndependentElements.rSeries_add {ι : Type*} {c : ι → A}
    (h : IsFreelyIndependentElements φ c) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j) :
    rSeries φ (c i + c j) = rSeries φ (c i) + rSeries φ (c j) :=
  (isFreelyIndependentElements_iff.mp h).rSeries_add hφ hij (Algebra.self_mem_adjoin_singleton R _)
    (Algebra.self_mem_adjoin_singleton R _)

end Algebra

end TauCeti
