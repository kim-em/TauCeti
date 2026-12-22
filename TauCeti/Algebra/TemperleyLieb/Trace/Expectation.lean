/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Dimension
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
public import TauCeti.Algebra.TemperleyLieb.Trace.Star
public import TauCeti.RingTheory.Ideal.Quotient.Star
public import TauCeti.RingTheory.TraceFunctional.Expectation
import scripts.DocRoles

set_option doc.verso true

/-!
# Conditional expectations in the Jones quotient tower

Fix a Markov trace $`\operatorname{tr}` on the Temperley–Lieb tower over a field $`K`, and write
$`Q_n = TL_n / R_n` for the quotient of the algebra on $`n` strands by the trace radical $`R_n`.
The quotients are finite-dimensional, their induced traces have nondegenerate multiplication
pairings, and strand inclusion induces maps $`\iota : Q_n \to Q_{n+1}` along which the
unnormalized traces pick up a factor $`\delta`.

This file constructs the conditional expectations $`E : Q_{n+1} \to Q_n` of this tower,
{forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation`. The expectation $`E(a)` is the
unique element with $`tr(E(a) \cdot y) = \delta^{-1} \cdot tr(a \cdot \iota(y))` for all $`y`, so
for $`\delta \ne 0` it preserves the normalized traces $`\delta^{-n} tr`. It is a $`Q_n`-bimodule
map, and for $`\delta \ne 0` it retracts the strand inclusion. On the tower normal form at $`n + 2`
strands it is the scaled closure of the last strand:

$`E(\iota(a) \cdot e \cdot \iota(b)) = \delta^{-1} \cdot (a \cdot b)`, and for $`\delta \ne 0` also
$`E(\iota(a)) = a`,

where $`e` is the last generator, and for $`\delta \ne 0` these two identities determine $`E`. In
particular $`E (\delta^{-1} \cdot e) = \delta^{-2} \cdot 1`, Jones's relation for the projection of
the basic construction. For $`\delta \ne 0` the expectation also computes the sandwich of the tower
normal form at every $`n \ge 0`:
$`e \cdot \iota(x) \cdot e = \delta \cdot \iota(\iota(E(x))) \cdot e`, the relation
$`p x p = \iota(\iota(E(x))) p` of the basic construction for the Jones projection
$`p = \delta^{-1} \cdot e`. At a self-adjoint loop parameter, the expectations commute with the
analytic adjoint. No positivity is assumed; at the admissible loop parameters these are the
expectations of the positive Jones quotients.

The first-strand shift commutes with the quotient expectation
({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation_quotientShift)}`quotientExpectation_quotientShift`).
For $`\delta \ne 0` this compatibility makes the shifted and ordinary rows form commuting squares
for the normalized trace.

## Main definitions

* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation`: the conditional expectation
  from the quotient on $`n + 1` strands to the quotient on $`n` strands.

## Main results

* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientTrace_quotientExpectation_mul`: the defining
  trace identity.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation_mul_quotientStrandIncl`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation_quotientStrandIncl_mul`: the
  bimodule identities.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.eq_quotientExpectation_of_quotientStrandIncl_mul`:
  uniqueness among left {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientStrandIncl`-module
  maps compatible with the quotient trace.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation_quotientStrandIncl`: for
  $`\delta \ne 0`, the expectation retracts the strand inclusion.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation_mk_strandIncl_mul_e_last_mul`:
  the expectation closes the last strand, with the factor $`\delta^{-1}`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.eq_quotientExpectation`: for $`\delta \ne 0`, the
  closure identities on the tower normal form determine the expectation.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.mk_e_last_mul_quotientStrandIncl_mul_mk_e_last`: for
  $`\delta \ne 0`, the basic construction relation
  $`e \cdot \iota(x) \cdot e = \delta \cdot \iota(\iota(E(x))) \cdot e`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientExpectation_star`: the expectations commute
  with the analytic adjoint.

## References

* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25, §§3–4.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, _Coxeter graphs and towers of algebras_,
  MSRI Publications 14, Springer, 1989, §2.8.
* D. Penneys, _Unitary Quantum Symmetries Lite_, Chapter 4, Sections 4.4–4.5.
-/

public section

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {K : Type*} [Field K] {δ : K} {tr : ∀ n : ℕ, TemperleyLieb K δ n →ₗ[K] K}
  (htr : IsMarkovTrace K δ tr)

/-- The conditional expectation of the Jones quotient tower from $`n + 1` to {lean}`n` strands: the
element $`E(a)` is determined by $`tr(E(a) \cdot y) = \delta^{-1} \cdot tr(a \cdot \iota(y))` for
all $`y`, where $`\iota` is the strand map of the quotients. -/
noncomputable def quotientExpectation (n : ℕ) :
    htr.Quotient (n + 1) →ₗ[K] htr.Quotient n :=
  ((tr n).quotientTrace (htr.map_mul_comm n)).traceExpectation
    ((tr n).quotientTrace_nondegenerate (htr.map_mul_comm n))
    (δ⁻¹ • (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1))) (htr.quotientStrandIncl n)

/-- The defining trace identity of the conditional expectation. -/
@[simp]
theorem quotientTrace_quotientExpectation_mul (n : ℕ)
    (a : htr.Quotient (n + 1)) (y : htr.Quotient n) :
    (tr n).quotientTrace (htr.map_mul_comm n) (htr.quotientExpectation n a * y) =
      δ⁻¹ * (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1))
        (a * htr.quotientStrandIncl n y) := by
  simp [quotientExpectation]

/-- The defining trace identity characterizes the value of the conditional expectation. -/
theorem quotientExpectation_eq_iff {n : ℕ}
    {a : htr.Quotient (n + 1)} {b : htr.Quotient n} :
    htr.quotientExpectation n a = b ↔
      ∀ y, (tr n).quotientTrace (htr.map_mul_comm n) (b * y) =
        δ⁻¹ * (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1))
          (a * htr.quotientStrandIncl n y) := by
  simp [quotientExpectation, LinearMap.traceExpectation_eq_iff]

/-- The conditional expectation scales the quotient traces by $`\delta^{-1}`; equivalently, it
preserves the normalized traces $`\delta^{-n} tr`. -/
@[simp]
theorem quotientTrace_quotientExpectation (n : ℕ) (a : htr.Quotient (n + 1)) :
    (tr n).quotientTrace (htr.map_mul_comm n) (htr.quotientExpectation n a) =
      δ⁻¹ * (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1)) a := by
  simp [quotientExpectation]

/-- Expectation onto the ordinary copy of the previous stage for the normalized trace
is the quotient expectation followed by reinclusion. -/
@[simp]
theorem traceExpectation_range_quotientStrandIncl_of_ne_zero (hδ : δ ≠ 0) (n : ℕ)
    (x : htr.Quotient (n + 1)) :
    (htr.quotientStrandIncl n).range.traceExpectation
        ((δ ^ (n + 1))⁻¹ • (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1))) x =
      htr.quotientStrandIncl n (htr.quotientExpectation n x) := by
  have h := htr.smul_quotientTrace_nondegenerate_range_quotientStrandIncl
    (isUnit_iff_ne_zero.mpr hδ) n
  simp only [Ring.inverse_eq_inv] at h
  refine (Subalgebra.traceExpectation_eq_iff h
    ((htr.quotientStrandIncl n).mem_range_self _)).mpr ?_
  intro z hz
  obtain ⟨y, rfl⟩ := (htr.quotientStrandIncl n).mem_range.mp hz
  rw [← map_mul]
  simp only [LinearMap.smul_apply, quotientTrace_quotientStrandIncl,
    quotientTrace_quotientExpectation_mul, mul_inv_cancel_left₀ hδ]

/-- The conditional expectation is right linear over the smaller quotient. -/
@[simp]
theorem quotientExpectation_mul_quotientStrandIncl (n : ℕ)
    (a : htr.Quotient (n + 1)) (y : htr.Quotient n) :
    htr.quotientExpectation n (a * htr.quotientStrandIncl n y) =
      htr.quotientExpectation n a * y :=
  LinearMap.traceExpectation_mul_algHom _ _ _ _ a y

/-- The scaled quotient trace $`\delta^{-1} tr` on $`n + 1` strands is tracial. -/
private theorem smul_quotientTrace_mul_comm (n : ℕ)
    (a b : htr.Quotient (n + 1)) :
    (δ⁻¹ • (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1))) (a * b) =
      (δ⁻¹ • (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1))) (b * a) := by
  simp [LinearMap.quotientTrace_mul_comm _ (htr.map_mul_comm (n + 1)) a b]

/-- The conditional expectation is left linear over the smaller quotient. -/
@[simp]
theorem quotientExpectation_quotientStrandIncl_mul (n : ℕ)
    (x : htr.Quotient n) (a : htr.Quotient (n + 1)) :
    htr.quotientExpectation n (htr.quotientStrandIncl n x * a) =
      x * htr.quotientExpectation n a :=
  LinearMap.traceExpectation_algHom_mul _
    (LinearMap.quotientTrace_mul_comm _ (htr.map_mul_comm n))
    (htr.smul_quotientTrace_mul_comm n) x a

/-- Uniqueness of {name}`quotientExpectation`: any left {name}`quotientStrandIncl`-linear map
scaling the quotient trace by $`\delta^{-1}` equals {name}`quotientExpectation`. -/
theorem eq_quotientExpectation_of_quotientStrandIncl_mul {n : ℕ}
    (g : htr.Quotient (n + 1) →ₗ[K] htr.Quotient n)
    (hmul : ∀ x y, g (htr.quotientStrandIncl n x * y) = x * g y)
    (htrace : ∀ y, (tr n).quotientTrace (htr.map_mul_comm n) (g y) =
      δ⁻¹ * (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1)) y) :
    g = htr.quotientExpectation n := by
  ext a
  refine (htr.quotientExpectation_eq_iff.mpr fun y ↦ ?_).symm
  rw [LinearMap.quotientTrace_mul_comm _ (htr.map_mul_comm n), ← hmul, htrace,
    LinearMap.quotientTrace_mul_comm _ (htr.map_mul_comm (n + 1))]

/-- For $`\delta \ne 0`, the strand map carries the scaled trace $`\delta^{-1} tr` back to
{lean}`tr`. -/
private theorem comp_quotientStrandIncl (hδ : δ ≠ 0) (n : ℕ) :
    (δ⁻¹ • (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1))) ∘ₗ
        (htr.quotientStrandIncl n).toLinearMap =
      (tr n).quotientTrace (htr.map_mul_comm n) := by
  ext x
  simp [inv_mul_cancel_left₀ hδ]

/-- For $`\delta \ne 0`, the conditional expectation is unital. -/
@[simp]
theorem quotientExpectation_one (hδ : δ ≠ 0) (n : ℕ) : htr.quotientExpectation n 1 = 1 :=
  LinearMap.traceExpectation_one _ (htr.comp_quotientStrandIncl hδ n)

/-- For $`\delta \ne 0`, the conditional expectation retracts the strand map of the quotients. -/
@[simp]
theorem quotientExpectation_quotientStrandIncl (hδ : δ ≠ 0) (n : ℕ) (x : htr.Quotient n) :
    htr.quotientExpectation n (htr.quotientStrandIncl n x) = x :=
  LinearMap.traceExpectation_algHom _ (htr.comp_quotientStrandIncl hδ n) x

/-- For $`\delta \ne 0`, the conditional expectation of an element with no cap on the last strand is
that element on one strand fewer. -/
@[simp]
theorem quotientExpectation_mk_strandIncl (hδ : δ ≠ 0) (n : ℕ) (a : TemperleyLieb K δ (n + 1)) :
    htr.quotientExpectation (n + 1) (Ideal.Quotient.mk (htr.traceRadical (n + 2)) (strandIncl a)) =
      Ideal.Quotient.mk (htr.traceRadical (n + 1)) a := by
  rw [← strandInclAll_succ, ← htr.quotientStrandIncl_mk,
    quotientExpectation_quotientStrandIncl _ hδ]

/-- The last generator has conditional expectation $`\delta^{-1} \cdot 1`: closing its last strand
leaves the identity. Thus the Jones projection $`\delta^{-1} \cdot e` has conditional expectation
$`\delta^{-2} \cdot 1`. -/
@[simp]
theorem quotientExpectation_mk_e_last (n : ℕ) :
    htr.quotientExpectation (n + 1)
        (Ideal.Quotient.mk (htr.traceRadical (n + 2)) (e δ (Fin.last n))) = δ⁻¹ • 1 := by
  refine htr.quotientExpectation_eq_iff.mpr fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [quotientStrandIncl_mk, strandInclAll_succ, ← map_mul, LinearMap.quotientTrace_mk]
  rw [htr.map_mul_comm, htr.map_strandIncl_mul_e_last]
  simp

/-- The conditional expectation closes the last strand with the factor $`\delta^{-1}`: on the capped
part $`\iota(a) \cdot e \cdot \iota(b)` of the tower normal form it gives
$`\delta^{-1} \cdot (a \cdot b)`. -/
theorem quotientExpectation_mk_strandIncl_mul_e_last_mul (n : ℕ)
    (a b : TemperleyLieb K δ (n + 1)) :
    htr.quotientExpectation (n + 1)
        (Ideal.Quotient.mk (htr.traceRadical (n + 2))
          (strandIncl a * e δ (Fin.last n) * strandIncl b)) =
      δ⁻¹ • Ideal.Quotient.mk (htr.traceRadical (n + 1)) (a * b) := by
  rw [map_mul (Ideal.Quotient.mk _), map_mul (Ideal.Quotient.mk _)]
  simp_rw [← strandInclAll_succ, ← htr.quotientStrandIncl_mk]
  simp only [quotientExpectation_mul_quotientStrandIncl, quotientExpectation_quotientStrandIncl_mul,
    quotientExpectation_mk_e_last]
  simp

/-- The conditional expectation is the scaled closure of the last strand: for $`\delta \ne 0`, a
linear map agreeing with it on the tower normal form, sending $`\iota a` to $`a` and
$`\iota(a) \cdot e \cdot \iota(b)` to $`\delta^{-1} \cdot (a \cdot b)`, is the conditional
expectation. -/
theorem eq_quotientExpectation (hδ : δ ≠ 0) (n : ℕ)
    (g : htr.Quotient (n + 2) →ₗ[K] htr.Quotient (n + 1))
    (h₁ : ∀ a, g (Ideal.Quotient.mk _ (strandIncl a)) = Ideal.Quotient.mk _ a)
    (h₂ : ∀ a b, g (Ideal.Quotient.mk _ (strandIncl a * e δ (Fin.last n) * strandIncl b)) =
      δ⁻¹ • Ideal.Quotient.mk _ (a * b)) :
    g = htr.quotientExpectation (n + 1) := by
  refine quotient_linearMap_ext (fun a ↦ ?_) (fun a b ↦ ?_)
  · rw [h₁, htr.quotientExpectation_mk_strandIncl hδ]
  · rw [h₂, quotientExpectation_mk_strandIncl_mul_e_last_mul]

/-- Adding a first strand commutes with the quotient expectation, which for $`\delta \ne 0`
is last-strand closure scaled by $`\delta^{-1}`. For $`\delta = 0` both sides vanish. -/
@[simp↓]
theorem quotientExpectation_quotientShift (n : ℕ) (x : htr.Quotient (n + 1)) :
    htr.quotientExpectation (n + 1) (htr.quotientShift (n + 1) x) =
      htr.quotientShift n (htr.quotientExpectation n x) := by
  by_cases hδ : δ = 0
  · have hz (m : ℕ) (y : htr.Quotient (m + 1)) : htr.quotientExpectation m y = 0 :=
      htr.quotientExpectation_eq_iff.mpr fun z ↦ by simp [hδ]
    rw [hz, hz, map_zero]
  cases n with
  | zero =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [eq_algebraMap_aug_of_le_one le_rfl a, Ideal.Quotient.mk_algebraMap,
      Algebra.algebraMap_eq_smul_one]
    simp [htr.quotientExpectation_one hδ]
  | succ n =>
    -- Use the same normal form characterization as in eq_quotientExpectation.
    suffices htr.quotientExpectation (n + 2) ∘ₗ (htr.quotientShift (n + 2)).toLinearMap =
        (htr.quotientShift (n + 1)).toLinearMap ∘ₗ htr.quotientExpectation (n + 1) by
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] using LinearMap.congr_fun this x
    refine quotient_linearMap_ext (fun a ↦ ?_) (fun a b ↦ ?_)
    · simp [htr.quotientExpectation_mk_strandIncl hδ]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, quotientShift_mk,
        map_mul (strandShift _), strandShift_strandIncl, strandShift_e, Fin.succ_last,
        quotientExpectation_mk_strandIncl_mul_e_last_mul, map_smul]

include htr in
/-- Pairing the sandwich $`e \cdot \iota(x) \cdot e` on $`n + 3` strands with $`\iota(\iota(z))`
closes it to $`\delta \cdot tr(x \cdot \iota(z))`. -/
private theorem map_e_last_mul_strandIncl_mul_e_last_mul (n : ℕ)
    (x : TemperleyLieb K δ (n + 2)) (z : TemperleyLieb K δ (n + 1)) :
    tr (n + 3) (e δ (Fin.last (n + 1)) * strandIncl x * e δ (Fin.last (n + 1)) *
      strandIncl (strandIncl z)) = δ * tr (n + 2) (x * strandIncl z) := by
  have hz := (commute_e_last_strandIncl_strandIncl (δ := δ) z).eq
  calc tr (n + 3) (e δ (Fin.last (n + 1)) * strandIncl x * e δ (Fin.last (n + 1)) *
        strandIncl (strandIncl z))
      = tr (n + 3) (e δ (Fin.last (n + 1)) * (strandIncl x * e δ (Fin.last (n + 1)) *
          strandIncl (strandIncl z))) := by simp only [mul_assoc]
    _ = tr (n + 3) (strandIncl x * e δ (Fin.last (n + 1)) * strandIncl (strandIncl z) *
          e δ (Fin.last (n + 1))) := htr.map_mul_comm _ _ _
    _ = tr (n + 3) (strandIncl (x * strandIncl z) *
          (e δ (Fin.last (n + 1)) * e δ (Fin.last (n + 1)))) := by
        rw [mul_assoc (strandIncl x), hz, map_mul strandIncl]
        simp only [mul_assoc]
    _ = δ * tr (n + 2) (x * strandIncl z) := by
        rw [e_mul_self, mul_smul_comm, map_smul, htr.map_strandIncl_mul_e_last, smul_eq_mul]

/-- For $`\delta \ne 0`, the element {lean}`y` of the sandwich identity
$`e \cdot \iota(x) \cdot e = \iota(\iota(y)) \cdot e` is {lean}`δ` times the conditional expectation
of {lean}`x`. -/
private theorem quotientExpectation_mk_of_sandwich (hδ : δ ≠ 0) {n : ℕ}
    {x : TemperleyLieb K δ (n + 2)} {y : TemperleyLieb K δ (n + 1)}
    (hy : e δ (Fin.last (n + 1)) * strandIncl x * e δ (Fin.last (n + 1)) =
      strandIncl (strandIncl y) * e δ (Fin.last (n + 1))) :
    htr.quotientExpectation (n + 1) (Ideal.Quotient.mk (htr.traceRadical (n + 2)) x) =
      δ⁻¹ • Ideal.Quotient.mk (htr.traceRadical (n + 1)) y := by
  refine htr.quotientExpectation_eq_iff.mpr fun z ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hyz : δ * tr (n + 1) (y * z) = δ * tr (n + 2) (x * strandIncl z) := by
    rw [← map_e_last_mul_strandIncl_mul_e_last_mul htr, hy, htr.map_strandIncl_mul_e_last_mul,
      ← map_mul strandIncl, htr.map_strandIncl]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul, quotientStrandIncl_mk, strandInclAll_succ,
    ← map_mul, LinearMap.quotientTrace_mk, mul_left_cancel₀ hδ hyz]

/-- *The basic construction relation.* For $`\delta \ne 0`, sandwiching $`\iota x` between two
copies of the last generator {name}`e` gives $`\delta \cdot \iota(\iota(E(x))) \cdot e` at every
$`n \ge 0`. In terms of the Jones projection $`p = \delta^{-1} \cdot e`, this is
$`p \cdot \iota(x) \cdot p = \iota(\iota(E(x))) \cdot p`. -/
theorem mk_e_last_mul_quotientStrandIncl_mul_mk_e_last (hδ : δ ≠ 0) (n : ℕ)
    (x : htr.Quotient (n + 1)) :
    Ideal.Quotient.mk (htr.traceRadical (n + 2)) (e δ (Fin.last n)) *
        htr.quotientStrandIncl (n + 1) x *
        Ideal.Quotient.mk (htr.traceRadical (n + 2)) (e δ (Fin.last n)) =
      δ • htr.quotientStrandIncl (n + 1)
          (htr.quotientStrandIncl n (htr.quotientExpectation n x)) *
        Ideal.Quotient.mk (htr.traceRadical (n + 2)) (e δ (Fin.last n)) := by
  cases n with
  | zero =>
    obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [eq_algebraMap_aug_of_le_one le_rfl x₀, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, quotientExpectation_one _ hδ,
      _root_.map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_mul, e_mul_self, map_smul]
    simp [smul_comm (aug x₀) δ]
  | succ m =>
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := exists_e_last_mul_strandIncl_mul_e_last_eq x
    rw [htr.quotientExpectation_mk_of_sandwich hδ hy]
    simp only [map_smul, smul_smul, mul_inv_cancel₀ hδ, one_smul, quotientStrandIncl_mk,
      strandInclAll_succ, ← map_mul, hy]

section Star

variable [StarRing K] [Fact (IsSelfAdjoint δ)]

/-- At a self-adjoint loop parameter, the conditional expectations commute with the analytic
adjoint. The star-stability instances of the two trace radicals are supplied by
{name}`TauCeti.TemperleyLieb.IsMarkovTrace.isStar_traceRadical`. -/
theorem quotientExpectation_star (n : ℕ)
    [(htr.traceRadical n).IsStar] [(htr.traceRadical (n + 1)).IsStar]
    (a : htr.Quotient (n + 1)) :
    htr.quotientExpectation n (star a) = star (htr.quotientExpectation n a) := by
  refine LinearMap.traceExpectation_star _
    (LinearMap.quotientTrace_mul_comm _ (htr.map_mul_comm n))
    (htr.smul_quotientTrace_mul_comm n) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) a
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [htr.map_star]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [htr.map_star, star_inv₀, (Fact.out : IsSelfAdjoint δ).star_eq]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp

end Star

end TauCeti.TemperleyLieb.IsMarkovTrace
