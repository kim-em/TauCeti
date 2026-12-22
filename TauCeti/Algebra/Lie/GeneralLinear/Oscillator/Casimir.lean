/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Casimir operators of the dual pair $`(U(p, q), U(r, s))` on its Fock module

On the Fock module $`\operatorname{MvPolynomial}(I \times I', K)` of
{module}`TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair`, with $`n` rows and $`n'` columns,
the trace-form Casimir elements {name}`TauCeti.glCasimir` of $`\operatorname{gl}(I)` and of
$`\operatorname{gl}(I')` act through the row action {name}`TauCeti.fockRowHom` and the column action
{name}`TauCeti.fockColHom`. Both images are, after normal ordering,

$`D_4 + (n + n') D_2 + c`, with $`D_4 = \sum R(a, c) R(b, c') L(b, c) L(a, c')` and
$`D_2 = \sum R(a, c) L(a, c)`,

with the constants $`c = n n'^2 / 4` for the rows and $`c = n^2 n' / 4` for the columns. So the two
Casimir operators differ by a scalar ({forward}`TauCeti.lift_fockColHom_glCasimir`):

$`\Omega' = \Omega + n n' (n - n') / 4`.

On a common eigenvector the two Casimir eigenvalues therefore differ by $`n n' (n - n') / 4`. This
matches the parameters: if $`\lambda'` is $`\lambda` with the string
$`\sigma_t = ((t - 1) / 2, \ldots, -(t - 1) / 2)` inserted, then
$`|\lambda'|^2 - |\rho_{n'}|^2 = |\lambda|^2 - |\rho_n|^2 - n n' (n' - n) / 4`
({name}`TauCeti.sum_sq_sub_eq_of_equiv_sum` in
{module}`TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic`), and $`|\lambda|^2 - |\rho|^2` is the
eigenvalue of {name}`TauCeti.glCasimir` on a highest weight vector of weight $`\lambda - \rho`
({name}`TauCeti.glCasimir_eigenvalue_eq_sum_sq_sub`).

## Main results

* {forward}`TauCeti.sum_mul_eq_normal_order`: normal ordering of a Casimir sum of elements
  $`\sum_c x(a, c) d(b, c)` under the canonical commutation relations.
* {forward}`TauCeti.lift_fockRowHom_glCasimir`, {forward}`TauCeti.lift_fockColHom_glCasimir`: the
  Casimir operators on the Fock module, and their difference.
* {forward}`TauCeti.casimir_eigenvalue_fockCol_eq`: on a common eigenvector the eigenvalues differ
  by $`n n' (n - n') / 4`.

## References

* A. Paul, _First occurrence for the dual pairs $`(U(p, q), U(r, s))`_, Canad. J. Math. 51
  (1999), 636--657, Theorem 2.11.
* The normal ordering argument is adapted from the source's lemma on the centred Casimir of the
  oscillator rows, the source's lemma comparing the swapped centred Casimir with it and the source's
  normal ordering lemma in the file src/Lib/DiscreteSeries/Theta/CasimirComparison.lean of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The parameter
  identity {name}`TauCeti.sum_sq_sub_eq_of_equiv_sum` is credited in its own file.
-/

public section

namespace TauCeti

open MvPolynomial Finset Matrix

open Fintype (card)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Normal ordering -/

section NormalOrder

variable {K A R C : Type*} [CommRing K] [Ring A] [Algebra K A] [Fintype R] [DecidableEq R]
  [Fintype C] [DecidableEq C]

/-- Adding a scalar {lean}`t` to the diagonal of a square array {lean}`F` adds
$`2 t \sum_a F(a, a) + n t^2` to the sum $`\sum F(a, b) F(b, a)`, where $`n` is the size of the
array. -/
theorem sum_add_scalar_mul_add_scalar (F : R → R → A) (t : K) :
    ∑ a, ∑ b, (F a b + if a = b then t • 1 else 0) * (F b a + if b = a then t • 1 else 0) =
      ∑ a, ∑ b, F a b * F b a + (2 * t) • ∑ a, F a a + (card R * t ^ 2) • (1 : A) := by
  have h_term (a b : R) :
      (F a b + if a = b then t • 1 else 0) * (F b a + if b = a then t • 1 else 0) =
        F a b * F b a + if a = b then (2 * t) • F a a + t ^ 2 • (1 : A) else 0 := by
    obtain rfl | hab := eq_or_ne a b
    · simp only [ite_true, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      module
    · simp [hab, hab.symm]
  simp only [h_term, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← smul_sum, sum_const,
    card_univ, ← Nat.cast_smul_eq_nsmul K]
  module

/-- *Normal ordering.* Let {lean}`x`, {lean}`d` be arrays in an algebra with
$`d r c x r c' = x r c' d r c + \delta c c'`. Then the Casimir sum of the elements
$`\sum_c x(a, c) d(b, c) + t \delta(a, b)` is $`D_4 + (n + 2 t) D_2 + n t^2`, where
$`D_4 = \sum x(a, c) x(b, c') d(b, c) d(a, c')`, $`D_2 = \sum x(r, c) d(r, c)`, and $`n` is the
number of rows. -/
theorem sum_mul_eq_normal_order (x d : R → C → A) (t : K)
    (h_comm : ∀ (r : R) (c c' : C), d r c * x r c' = x r c' * d r c + if c = c' then 1 else 0) :
    ∑ a, ∑ b, (∑ c, x a c * d b c + if a = b then t • 1 else 0) *
        (∑ c, x b c * d a c + if b = a then t • 1 else 0) =
      ∑ a, ∑ b, ∑ c, ∑ c', x a c * x b c' * d b c * d a c' +
        (card R + 2 * t) • ∑ r, ∑ c, x r c * d r c + (card R * t ^ 2) • (1 : A) := by
  have h_move (a b : R) (c c' : C) : x a c * d b c * (x b c' * d a c') =
      x a c * x b c' * d b c * d a c' + if c = c' then x a c * d a c' else 0 := by
    rw [mul_assoc, ← mul_assoc (d b c), h_comm]
    split_ifs <;> noncomm_ring
  have h_quartic : ∑ a, ∑ b, (∑ c, x a c * d b c) * ∑ c, x b c * d a c =
      ∑ a, ∑ b, ∑ c, ∑ c', x a c * x b c' * d b c * d a c' +
        (card R : K) • ∑ r, ∑ c, x r c * d r c := by
    simp only [sum_mul_sum, h_move, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
      card_univ, Nat.cast_smul_eq_nsmul, smul_sum]
  rw [sum_add_scalar_mul_add_scalar (fun a b ↦ ∑ c, x a c * d b c), h_quartic]
  module

end NormalOrder

/-! ### The two Casimir operators -/

variable {K : Type*} [Field K] {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] {ε : I → Bool} {ε' : I' → Bool}

/-- *The Casimir operator of $`\operatorname{gl}(I)` on the Fock module*, in normal order: with $`n`
rows and $`n'` columns it is $`D_4 + (n + n') D_2 + n n'^2 / 4`, where
$`D_4 = \sum R(a, c) R(b, c') L(b, c) L(a, c')` and $`D_2 = \sum R(a, c) L(a, c)`. -/
theorem lift_fockRowHom_glCasimir [NeZero (2 : K)] :
    UniversalEnvelopingAlgebra.lift K (fockRowHom K ε ε') (glCasimir K I) =
      (∑ a : I, ∑ b : I, ∑ c : I', ∑ c' : I',
        oscRaise K (IsEvenPair ε ε') (a, c) * oscRaise K (IsEvenPair ε ε') (b, c') *
          oscLower K (IsEvenPair ε ε') (b, c) * oscLower K (IsEvenPair ε ε') (a, c')) +
        (card I + card I' : K) • (∑ a : I, ∑ c : I',
          oscRaise K (IsEvenPair ε ε') (a, c) * oscLower K (IsEvenPair ε ε') (a, c)) +
        (card I * card I' ^ 2 / 4 : K) • 1 := by
  rw [lift_glCasimir]
  simp only [fockRowHom_single]
  rw [sum_mul_eq_normal_order (fun a c ↦ oscRaise K (IsEvenPair ε ε') (a, c))
    (fun b c ↦ oscLower K (IsEvenPair ε ε') (b, c)) _
    fun r c c' ↦ by simp [oscLower_mul_oscRaise], mul_div_cancel₀ _ two_ne_zero]
  congr 2
  rw [div_pow]
  norm_num
  ring

/-- The Casimir operator of $`\operatorname{gl}(I')` on the Fock module, in the normal order of
{name}`TauCeti.lift_fockRowHom_glCasimir`: $`D_4 + (n + n') D_2 + n^2 n' / 4`. -/
private theorem lift_fockColHom_glCasimir_eq [NeZero (2 : K)] :
    UniversalEnvelopingAlgebra.lift K (fockColHom K ε ε') (glCasimir K I') =
      (∑ a : I, ∑ b : I, ∑ c : I', ∑ c' : I',
        oscRaise K (IsEvenPair ε ε') (a, c) * oscRaise K (IsEvenPair ε ε') (b, c') *
          oscLower K (IsEvenPair ε ε') (b, c) * oscLower K (IsEvenPair ε ε') (a, c')) +
        (card I + card I' : K) • (∑ a : I, ∑ c : I',
          oscRaise K (IsEvenPair ε ε') (a, c) * oscLower K (IsEvenPair ε ε') (a, c)) +
        (card I ^ 2 * card I' / 4 : K) • 1 := by
  rw [lift_glCasimir]
  simp only [fockColHom_single]
  rw [sum_mul_eq_normal_order (fun c a ↦ oscRaise K (IsEvenPair ε ε') (a, c))
    (fun d a ↦ oscLower K (IsEvenPair ε ε') (a, d)) _
    fun r c c' ↦ by simp [oscLower_mul_oscRaise]]
  -- The quartic terms agree after reordering the sums and exchanging the commuting `L`s.
  have h_quartic : ∑ c : I', ∑ d : I', ∑ a : I, ∑ b : I,
      oscRaise K (IsEvenPair ε ε') (a, c) * oscRaise K (IsEvenPair ε ε') (b, d) *
        oscLower K (IsEvenPair ε ε') (a, d) * oscLower K (IsEvenPair ε ε') (b, c) =
      ∑ a : I, ∑ b : I, ∑ c : I', ∑ c' : I',
        oscRaise K (IsEvenPair ε ε') (a, c) * oscRaise K (IsEvenPair ε ε') (b, c') *
          oscLower K (IsEvenPair ε ε') (b, c) * oscLower K (IsEvenPair ε ε') (a, c') := by
    have h := sum_comm (s := (univ : Finset (I' × I'))) (t := (univ : Finset (I × I)))
      (f := fun x y ↦ oscRaise K (IsEvenPair ε ε') (y.1, x.1) *
        oscRaise K (IsEvenPair ε ε') (y.2, x.2) * oscLower K (IsEvenPair ε ε') (y.1, x.2) *
          oscLower K (IsEvenPair ε ε') (y.2, x.1))
    simp only [Fintype.sum_prod_type] at h
    rw [h]
    simp only [mul_assoc, (commute_oscLower (_, _) (_, _)).eq]
  rw [h_quartic, sum_comm (s := univ (α := I')), mul_div_cancel₀ _ two_ne_zero]
  congr 2
  · rw [add_comm (card I' : K)]
  · rw [div_pow]
    norm_num
    ring

/-- *The comparison of the Casimir operators on the Fock module.* With $`n` rows and $`n'` columns,
the Casimir operator of $`\operatorname{gl}(I')` is that of $`\operatorname{gl}(I)` plus the scalar
$`n n' (n - n') / 4`. -/
theorem lift_fockColHom_glCasimir [NeZero (2 : K)] :
    UniversalEnvelopingAlgebra.lift K (fockColHom K ε ε') (glCasimir K I') =
      UniversalEnvelopingAlgebra.lift K (fockRowHom K ε ε') (glCasimir K I) +
        (card I * card I' * (card I - card I') / 4 : K) • 1 := by
  rw [lift_fockColHom_glCasimir_eq, lift_fockRowHom_glCasimir]
  module

/-- On a nonzero vector of the Fock module on which the Casimir operators of $`\operatorname{gl}(I)`
and $`\operatorname{gl}(I')` act by scalars {lean}`κ` and {lean}`κ'`, these satisfy
$`\kappa' = \kappa + n n' (n - n') / 4`. -/
theorem casimir_eigenvalue_fockCol_eq [NeZero (2 : K)] {v : MvPolynomial (I × I') K} (hv : v ≠ 0)
    {κ κ' : K} (h : UniversalEnvelopingAlgebra.lift K (fockRowHom K ε ε') (glCasimir K I) v = κ • v)
    (h' : UniversalEnvelopingAlgebra.lift K (fockColHom K ε ε') (glCasimir K I') v = κ' • v) :
    κ' = κ + card I * card I' * (card I - card I') / 4 := by
  rw [lift_fockColHom_glCasimir, LinearMap.add_apply, h, LinearMap.smul_apply,
    one_apply_eq_self, ← add_smul] at h'
  exact smul_left_injective K hv h'.symm

end TauCeti
