/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Plethysm of symmetric functions with power sums

Let $`A` be a commutative ring with a pre-λ structure. The ring $`\Lambda_A` of symmetric functions
over $`A` carries the λ-operations {name}`TauCeti.PreLambdaStructure.symmetricFunction`, so the
plethysm $`f[g]` of two symmetric functions over $`A` is defined: $`f \mapsto f[g]` is the
$`A`-algebra homomorphism sending $`e_n` to $`\lambda^n(g)`. This file computes it on the power sums
and proves that over $`\mathbb{Z}` these values characterize it. Write $`\psi_n` for the operation
$`x_i \mapsto x_i^n`.

* $`\psi_n(f[g]) = f[\psi_n g]` for $`n \ge 1`, since $`\psi_n` commutes with the λ-operations.
* If $`1` is a line element of $`A`, then $`f[p_1] = f`, since $`p_1 = e_1` and
  $`\lambda^n(e_1) = e_n`; hence $`f[p_n] = \psi_n(f)` for $`n \ge 1`, since $`p_n = \psi_n(p_1)`.
  Moreover $`p_n[p_m] = p_{nm}`.
* Over $`\mathbb{Z}`, with the binomial structure, also $`p_n[g] = \psi_n(g)`, because the Adams
  operations of $`\Lambda_{\mathbb{Z}}` are the $`\psi_n`. Over a general $`A` the operation
  $`g \mapsto p_n[g]` acts on the coefficients too.
* Over $`\mathbb{Z}`, plethysm is the only operation $`P` on $`\Lambda_{\mathbb{Z}}` such that
  $`f \mapsto P(f, g)` is a ring homomorphism for every $`g`, $`g \mapsto P(p_n, g)` is a ring
  homomorphism for every $`n \ge 1`, and $`P(p_n, p_m) = p_{nm}`. The power sums do not generate
  $`\Lambda_{\mathbb{Z}}`, but ring homomorphisms out of $`\Lambda_{\mathbb{Z}}` into the
  torsion-free ring $`\Lambda_{\mathbb{Z}}` are still determined by their values on them, by
  Newton's identities.
* If $`1` is a line element of $`A`, then $`f[-X] = S f = (-1)^n \omega f` for $`f` of degree $`n`,
  where $`X = p_1` and $`S` is the antipode of the Hopf algebra $`\Lambda_A`, since
  $`f[-g] = (S f)[g]`; so $`\omega f = (-1)^n f[-X]`. In particular $`h_n[-X] = (-1)^n e_n` for all
  $`n`, including $`n = 0`, and $`p_n[-X] = -p_n` for $`n \ge 1`, which {tactic}`simp` proves from
  the antipode rules {name}`TauCeti.SymmetricFunction.antipode_of_stableHsymm` and
  {name}`TauCeti.SymmetricFunction.antipode_of_stablePsum`.

Here the Lean application of $`P` to $`g` and then to $`f` stands for $`P(f, g)`, as
{name}`TauCeti.SymmetricFunction.plethysm` applied to $`A`, $`\Lambda`, $`g` and $`f` stands
for $`f[g]`.

## Main results

* {forward}`TauCeti.SymmetricFunction.plethysm_stablePsum_one`: $`f[p_1] = f`.
* {forward}`TauCeti.SymmetricFunction.adams_plethysm`: $`\psi_n(f[g]) = f[\psi_n g]`.
* {forward}`TauCeti.SymmetricFunction.plethysm_stablePsum`: $`f[p_n] = \psi_n(f)`.
* {forward}`TauCeti.SymmetricFunction.plethysm_symmetricFunction_of_stablePsum`:
  $`p_n[g] = \psi_n(g)` over $`\mathbb{Z}`.
* {forward}`TauCeti.SymmetricFunction.plethysm_stablePsum_of_stablePsum`: $`p_n[p_m] = p_{nm}`.
* {forward}`TauCeti.SymmetricFunction.eq_plethysm`: uniqueness of plethysm over $`\mathbb{Z}`.
* {forward}`TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one`: $`f[-X] = S f`.
* {forward}`TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one_of`: $`f[-X] = (-1)^n \omega f`
  for $`f` of degree $`n`.
* {forward}`TauCeti.SymmetricFunction.omega_of_eq_smul_plethysm_neg_stablePsum_one`:
  $`\omega f = (-1)^n f[-X]` for $`f` of degree $`n`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

namespace TauCeti

open _root_.DirectSum PreLambdaStructure

namespace SymmetricFunction

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- *Plethysm with $`p_1` is the identity*: $`f[p_1] = f`, if $`1` is a line element of the
coefficients. -/
theorem plethysm_stablePsum_one (h : Λ.IsLine 1) :
    plethysm A (symmetricFunction Λ) (of _ 1 (stablePsum A one_ne_zero)) = AlgHom.id A _ :=
  algHom_ext fun r => by
    rw [stablePsum_one_eq_stableEsymm, plethysm_of_stableEsymm,
      symmetricFunction_lambda_of_stableEsymm_one h, AlgHom.id_apply]

/-- *The operation $`\psi_n` commutes with plethysm*: $`\psi_n(f[g]) = f[\psi_n g]`. -/
theorem adams_plethysm (n : ℕ) [NeZero n] (f g : SymmetricFunction A) :
    adams A n (plethysm A (symmetricFunction Λ) g f) =
      plethysm A (symmetricFunction Λ) (adams A n g) f := by
  have h := (symmetricFunctionAdams Λ n).map_plethysm
    (fun r => by rw [coe_symmetricFunctionAdams, AlgHom.commutes]) g f
  rwa [coe_symmetricFunctionAdams] at h

/-- *Plethysm with $`p_n` is $`\psi_n`*: $`f[p_n] = \psi_n(f)` for $`n \ge 1`, if $`1` is a line
element of the coefficients. -/
@[simp]
theorem plethysm_stablePsum (h : Λ.IsLine 1) (n : ℕ) [NeZero n] :
    plethysm A (symmetricFunction Λ) (of _ n (stablePsum A (NeZero.ne n))) = adams A n := by
  refine AlgHom.ext fun f => ?_
  rw [← adams_of_stablePsum_one, ← adams_plethysm, plethysm_stablePsum_one h, AlgHom.id_apply]

/-- *The plethysm $`p_n[g]` is $`\psi_n(g)`* for {lean}`g` over $`\mathbb{Z}` and $`n \ge 1`. -/
theorem plethysm_symmetricFunction_of_stablePsum (n : ℕ) [NeZero n] (g : SymmetricFunction ℤ) :
    plethysm ℤ (symmetricFunction (binomial ℤ)) g (of _ n (stablePsum ℤ (NeZero.ne n))) =
      adams ℤ n g := by
  rw [plethysm_of_stablePsum, symmetricFunction_binomial_int_adams_apply]

/-- *$`p_n[p_m] = p_{nm}`* for $`n, m \ge 1`, if $`1` is a line element of the coefficients. -/
theorem plethysm_stablePsum_of_stablePsum (h : Λ.IsLine 1) (n : ℕ) [NeZero n] {m : ℕ}
    (hm : m ≠ 0) :
    plethysm A (symmetricFunction Λ) (of _ m (stablePsum A hm))
        (of _ n (stablePsum A (NeZero.ne n))) =
      of _ (n * m) (stablePsum A (mul_ne_zero (NeZero.ne n) hm)) := by
  simpa [h.adams_eq_pow (NeZero.ne n)] using
    symmetricFunction_adams_smul_of_stablePsum (Λ := Λ) n 1 hm

/-- *Uniqueness of plethysm*: let the Lean application of $`P` to $`g` and then to $`f` be an
operation on the symmetric functions over $`\mathbb{Z}`, read as $`P(f, g)`, such that
$`f \mapsto P(f, g)` is a ring homomorphism for every $`g`, $`g \mapsto P(p_n, g)` is a ring
homomorphism for every $`n \ge 1`, and $`P(p_n, p_m) = p_{nm}`. Then $`P(f, g) = f[g]`. -/
theorem eq_plethysm (P : SymmetricFunction ℤ → SymmetricFunction ℤ →+* SymmetricFunction ℤ)
    (hP : ∀ {n : ℕ} (hn : n ≠ 0), ∃ φ : SymmetricFunction ℤ →+* SymmetricFunction ℤ,
      ∀ g, P g (of _ n (stablePsum ℤ hn)) = φ g)
    (hpp : ∀ {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0),
      P (of _ m (stablePsum ℤ hm)) (of _ n (stablePsum ℤ hn)) =
        of _ (n * m) (stablePsum ℤ (mul_ne_zero hn hm))) :
    P = fun g => (plethysm ℤ (symmetricFunction (binomial ℤ)) g).toRingHom := by
  -- `g ↦ P(pₙ, g)` is a ring homomorphism agreeing with `ψ_n` on the power sums, so it is `ψ_n`
  have hψ (n : ℕ) [NeZero n] (g : SymmetricFunction ℤ) :
      P g (of _ n (stablePsum ℤ (NeZero.ne n))) = adams ℤ n g := by
    obtain ⟨φ, hφ⟩ := hP (NeZero.ne n)
    have h : φ = (adams ℤ n).toRingHom := ringHom_ext_of_stablePsum fun r => by
      rw [← hφ, hpp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, adams_of_stablePsum]
    rw [hφ, h, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  funext g
  refine ringHom_ext_of_stablePsum fun r => ?_
  rw [hψ (r + 1), AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    plethysm_symmetricFunction_of_stablePsum]

/-! ### The negative alphabet -/

/-- *Plethysm with the negative alphabet is the antipode*: $`f[-X] = S f`, for $`X = p_1`, if $`1`
is a line element of the coefficients. Its priority lets {tactic}`simp` apply it before the generic
rules for the plethysm of $`h_n` and $`p_n`, and then finish with the antipode rules:
$`h_n[-X] = (-1)^n e_n` for every $`n`, including $`n = 0`, and $`p_n[-X] = -p_n` for $`n \ge 1`. -/
@[simp high]
theorem plethysm_neg_stablePsum_one (h : Λ.IsLine 1) (f : SymmetricFunction A) :
    plethysm A (symmetricFunction Λ) (-of _ 1 (stablePsum A one_ne_zero)) f =
      HopfAlgebraStruct.antipode A f := by
  rw [plethysm_neg_apply, plethysm_stablePsum_one h, AlgHom.id_apply]

/-- *The negative alphabet and $`\omega`*: $`f[-X] = (-1)^n \omega f` for {lean}`f` of degree
{lean}`n`, with $`X = p_1`, if $`1` is a line element of the coefficients. -/
theorem plethysm_neg_stablePsum_one_of (h : Λ.IsLine 1) {n : ℕ}
    (f : stableSymmetricSubmodule A n) :
    plethysm A (symmetricFunction Λ) (-of _ 1 (stablePsum A one_ne_zero)) (of _ n f) =
      (-1 : A) ^ n • omega A (of _ n f) := by
  rw [plethysm_neg_stablePsum_one h, antipode_of]

/-- *$`\omega` through the negative alphabet*: $`\omega f = (-1)^n f[-X]` for {lean}`f` of degree
{lean}`n`, with $`X = p_1`, if $`1` is a line element of the coefficients. -/
theorem omega_of_eq_smul_plethysm_neg_stablePsum_one (h : Λ.IsLine 1) {n : ℕ}
    (f : stableSymmetricSubmodule A n) :
    omega A (of _ n f) = (-1 : A) ^ n •
      plethysm A (symmetricFunction Λ) (-of _ 1 (stablePsum A one_ne_zero)) (of _ n f) := by
  rw [plethysm_neg_stablePsum_one h, antipode_of, neg_one_pow_smul_neg_one_pow_smul]

end SymmetricFunction

end TauCeti
