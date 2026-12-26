/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.CharP.LinearMaps
public import TauCeti.Algebra.Lie.AdjointAction.Frobenius
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Restricted.Basic
public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.BaseChange
public import TauCeti.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Kaehler.DualDerivation
-- Non-public: `TauCeti.Algebra.CharP.Lemmas`, `TauCeti.Algebra.Polynomial.Derivative`, and
-- `TauCeti.RingTheory.Derivation.MapCoeffs` support Hochschild's formula; `FirstOrder` supports
-- unit conjugation.
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Derivation.FirstOrder
import TauCeti.RingTheory.Derivation.MapCoeffs
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-th power of a derivation

Let $`A` be a commutative $`R`-algebra of exponential characteristic $`p`. The $`p`-th iterate
$`D^p` of an $`R`-derivation $`D` of $`A` is again a derivation: by the general Leibniz rule,
$`D^p(a \cdot b)` is the sum of $`\binom{p}{i} \cdot D^i(a) \cdot D^{p-i}(b)`, and every binomial
coefficient with $`0 < i < p` vanishes in $`A`. This file packages $`D^p` as the derivation
{forward}`Derivation.pPow` applied to $`D` and $`p`. It is not a power in {name}`Derivation` $`R`
$`A` $`A`, which carries no multiplication, but its underlying endomorphism is the power $`D^p`,
with $`D` viewed in {name}`Module.End` $`R` $`A`.

In characteristic $`0` the iterate is not a derivation: on $`\mathbb{Q}[x]`,
$`\left(\frac{d}{dx}\right)^{2}(x \cdot x) = 2`, while the Leibniz rule would give $`0`.
(Exponential characteristic $`1` is characteristic $`0`, where $`\operatorname{pPow}(D, 1) = D`.) On
$`\mathbb{F}_p[x]` the operation is not $`A`-linear in $`D`: it kills $`d/dx` but fixes
$`x \cdot d/dx` ({forward (full := Derivation.pPow_derivative')}`pPow_derivative'` and
{forward (full := Derivation.pPow_X_smul_derivative')}`pPow_X_smul_derivative'`). More generally, in
prime characteristic $`p` over any commutative semiring $`A` (no additive inverses are needed),
multiplication by $`a : A` satisfies *Hochschild's formula* ({forward}`Derivation.pPow_smul`):
$`(a \cdot D)^p = a^p \cdot D^p + (a \cdot D)^{p-1}(a) \cdot D`, which follows from the vanishing of
the middle coefficients $`\operatorname{smulIterCoeff}(D, a, p, k)`, $`2 \le k < p`, of the
expansion $`(a \cdot D)^p = \sum_k \operatorname{smulIterCoeff}(D, a, p, k) \cdot D^k`
({forward (full := Derivation.smulIterCoeff_eq_zero_of_mem_Ico)}`smulIterCoeff_eq_zero_of_mem_Ico`).
The same expansion holds for every operator $`X` on an $`A`-module with the Leibniz rule along $`D`,
and gives Deligne's identity $`(a \cdot X)^p = a^p \cdot X^p + (a \cdot D)^{p-1}(a) \cdot X`
({forward}`Derivation.smul_pow_char_of_leibniz`); Hochschild's formula is its case $`X = D`, and for
the covariant derivatives of a connection it makes the $`p`-curvature $`p`-linear in $`D`. For
$`p = 1`, the scaling identity
$`\operatorname{pPow}(a \cdot D, 1) = a^1 \cdot \operatorname{pPow}(D, 1)` holds directly from
$`\operatorname{pPow}(D, 1) = D`; for any exponential characteristic $`p`,
{forward}`Derivation.pPow_smul_of_apply_eq_zero` gives $`(a \cdot D)^p = a^p \cdot D^p` whenever
$`D(a) = 0`.

Over any commutative semiring $`R` and commutative $`R`-semiring $`A` of exponential characteristic
$`p`, this file proves homogeneity for scalars of $`R` ({forward}`Derivation.pPow_const_smul`),
compatibility with scalar extension ({forward}`Derivation.pPow_baseChange`), Hochschild's formula
for scalars of $`A` in prime characteristic $`p` ({forward}`Derivation.pPow_smul`), and the
$`D(a) = 0` scaling identity ({forward}`Derivation.pPow_smul_of_apply_eq_zero`).

Over commutative rings $`R` and $`A`, the $`p`-th power is the $`p`-map making {name}`Derivation`
$`R` $`A` $`A` a restricted Lie algebra in the sense of Jacobson
({forward}`Derivation.instRestrictedLieAlgebra`), and it is the correction term in the
$`p`-curvature $`(\nabla_D)^p - \nabla_{D^p}` of a connection (Katz). This file proves
$`ad (D^p) = (ad D)^p` ({forward}`Derivation.ad_pPow`) and Jacobson's formula
$`(D + E)^p = D^p + E^p + \Lambda_p(D, E)` ({forward}`Derivation.pPow_add`), shows that the
inclusion into {name}`Module.End` $`R` $`A` is a restricted morphism
({forward}`Derivation.toLinearMapRestrictedLieHom`), and proves compatibility with localization
({forward}`Derivation.pPow_extendOfIsLocalization`). For a commutative semiring $`R` and commutative
ring $`A` of exponential characteristic $`p`, it proves compatibility with conjugation by a unit
$`u` ({forward}`Derivation.sub_mulLeft_inv_mul_pow_expChar`): the $`p`-th power of
$`D - u^{-1} D(u)` is $`D^p - u^{-1} D^p(u)` (so the rank-one connection $`d - du/u` with horizontal
section $`u` has vanishing $`p`-curvature). Finally, over commutative rings in prime characteristic
$`p` ({name}`Fact` ({name}`Nat.Prime` $`p`) and {name}`CharP` $`A` $`p`), the $`p`-th power vanishes
on the derivations dual to a basis $`b` of $`\Omega_{A/R}` consisting of exact Kähler differentials
{name}`KaehlerDifferential.D` $`R` $`A` applied to $`s(i)` equal to $`b(i)`
({forward}`Derivation.pPow_dualDerivation_eq_zero`).

## Main declarations

* {forward}`Derivation.iterate_leibniz`: in exponential characteristic $`p`, the $`p`-th iterate of
  a derivation satisfies the Leibniz rule.
* {forward}`Derivation.iterate_leibniz_of_natCast_eq_zero`: the same when a prime $`p` vanishes in
  $`A`, which need not have characteristic $`p` (it may be the zero ring).
* {forward}`Derivation.pPow`: the $`p`-th power of a derivation, as a derivation.
* {forward}`Derivation.pPow_one`: in exponential characteristic $`1`,
  $`\operatorname{pPow}(D, 1) = D`.
* {forward}`Derivation.pPow_const_smul`: $`(c \cdot D)^p = c^p \cdot D^p` for $`c : R`.
* {forward}`Derivation.smulIterCoeff_eq_zero_of_mem_Ico`: the middle coefficients of the expansion
  of $`(a \cdot D)^p` vanish in prime characteristic $`p` over any commutative semiring $`A`.
* {forward}`Derivation.smul_pow_char_of_leibniz`: Deligne's identity
  $`(a \cdot X)^p = a^p \cdot X^p + (a \cdot D)^{p-1}(a) \cdot X` for an operator $`X` on an
  $`A`-module with the Leibniz rule along $`D`, such as a covariant derivative.
* {forward}`Derivation.pPow_smul`: Hochschild's formula for $`(a \cdot D)^p`, $`a : A`.
* {forward}`Derivation.pPow_smul_of_apply_eq_zero`: $`(a \cdot D)^p = a^p \cdot D^p` when
  $`D(a) = 0`.
* {forward}`Derivation.ad_pPow`: $`ad (D^p) = (ad D)^p` in the Lie algebra of
  {name}`Derivation`s $`A \to A` over $`R` (for commutative rings $`R` and $`A`).
* {forward}`Derivation.pPow_add`: Jacobson's formula $`(D + E)^p = D^p + E^p + \Lambda_p(D, E)` (for
  commutative rings $`R` and $`A`).
* {forward}`Derivation.instRestrictedLieAlgebra`: the {name}`Derivation`s $`A \to A` over $`R`
  form a restricted Lie algebra under {forward (full := Derivation.pPow)}`pPow` (for commutative
  rings $`R` and $`A`).
* {forward}`Derivation.toLinearMapRestrictedLieHom`: the inclusion into {name}`Module.End` of
  $`A` over $`R`, with its restricted structure $`f \mapsto f^p`, is a restricted morphism (for
  commutative rings $`R` and $`A`).
* {forward}`Derivation.pPow_baseChange`: {forward (full := Derivation.pPow)}`pPow` commutes with
  scalar extension $`S \otimes_{R} -`.
* {forward}`Derivation.pPow_extendOfIsLocalization`: {forward (full := Derivation.pPow)}`pPow`
  commutes with extension to a localization (for commutative rings).
* {forward}`Derivation.pPow_dualDerivation_eq_zero`: over commutative rings in prime characteristic
  $`p`, the $`p`-th powers of the derivations dual to a basis $`b` of $`\Omega_{A/R}` of exact
  differentials {name}`KaehlerDifferential.D` $`R` $`A` applied to $`s(i)` equal to $`b(i)` vanish.
* {forward}`Derivation.sub_mulLeft_inv_mul_pow_expChar`:
  $`(D - u^{-1} D(u))^p = D^p - u^{-1} D^p(u)` in {name}`Module.End` of $`A` over $`R`, for a unit
  $`u` (for a commutative ring $`A`).

## Implementation notes

Expanding $`(a \cdot D)^p = \sum_{k \le p} \operatorname{smulIterCoeff}(D, a, p, k) \cdot D^k`,
Hochschild's formula says that the coefficients for $`2 \le k < p` vanish. These coefficients are
natural along ring homomorphisms intertwining the derivations
({name (full := Derivation.map_smulIterCoeff)}`map_smulIterCoeff`), so it suffices to prove their
vanishing after lifting $`D` to {name}`Derivation.mapCoeffsToPolynomial` of $`D` plus $`d/dX` on
$`A[X]`. There $`(C a \cdot D')^p` is a derivation, so its constant term at $`X^k` ($`2 \le k < p`)
vanishes by the Leibniz rule, while the expansion gives
$`\operatorname{smulIterCoeff}(D, a, p, k) \cdot k!`, and $`k!` is a unit in $`A` for $`k < p`.

## References

* G. Hochschild, _Simple algebras with purely inseparable splitting fields of exponent 1_,
  Trans. Amer. Math. Soc. *79* (1955), 477--489.
* N. Jacobson, _Abstract derivation and Lie algebras_, Trans. Amer. Math. Soc. *42* (1937),
  206--224.
* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS *39* (1970), 175--232, §5.0 and Proposition 5.3.
-/

public section

open TensorProduct

namespace Derivation

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- *The Leibniz rule for the {lean}`p`-th iterate.* In exponential characteristic {lean}`p`, the
{lean}`p`-th iterate of a derivation {lean}`D` satisfies
{lean}`D^[p] (a * b) = a * D^[p] b + b * D^[p] a`. -/
theorem iterate_leibniz (p : ℕ) [hp : ExpChar A p] (D : Derivation R A A) (a b : A) :
    D^[p] (a * b) = a * D^[p] b + b * D^[p] a := by
  obtain _ | ⟨hp⟩ := hp
  · simp [leibniz]
  rw [iterate_apply_mul, Finset.sum_eq_add (0, p) (p, 0) (by simp [hp.ne_zero])]
  · simp [mul_comm, add_comm]
  · rintro ⟨i, j⟩ hij ⟨h0, hp'⟩
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by rintro rfl; simp_all
    have hi' : i < p := by
      refine lt_of_le_of_ne (by omega) ?_
      rintro rfl
      exact hp' (by simp_all)
    simp [nsmul_eq_mul, (CharP.cast_eq_zero_iff A p _).mpr
      (Nat.Prime.dvd_choose_self hp hi hi')]
  · simp
  · simp

/-- *The Leibniz rule for the {lean}`p`-th iterate when a prime {lean}`p` vanishes.* If {lean}`p` is
prime and $`(p : A) = 0`, the {lean}`p`-th iterate of a derivation {lean}`D` of {lean}`A` satisfies
{lean}`D^[p] (a * b) = a * D^[p] b + b * D^[p] a`. Unlike in {name}`iterate_leibniz`, {lean}`A` need
not have characteristic {lean}`p`: it may be the zero ring. -/
theorem iterate_leibniz_of_natCast_eq_zero (p : ℕ) [hp : Fact p.Prime] (hA : (p : A) = 0)
    (D : Derivation R A A) (a b : A) : D^[p] (a * b) = a * D^[p] b + b * D^[p] a := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hA
  exact iterate_leibniz p D a b

variable (p : ℕ) [ExpChar A p]

/-- *The {lean}`p`-th power of a derivation.* In exponential characteristic {lean}`p`, the
{lean}`p`-th iterate $`D^p` of a derivation {lean}`D` is a derivation ({name}`iterate_leibniz`). Its
underlying endomorphism is {lean}`(D : Module.End R A) ^ p` ({forward}`toLinearMap_pPow`). -/
def pPow (D : Derivation R A A) : Derivation R A A where
  toLinearMap := (D : Module.End R A) ^ p
  map_one_eq_zero' :=
    Module.End.pow_map_zero_of_le (Nat.one_le_iff_ne_zero.mpr (expChar_ne_zero A p)) (by simp)
  leibniz' a b := by
    simpa [pow_apply_eq_iterate, smul_eq_mul] using iterate_leibniz p D a b

/-- The {lean}`p`-th power of {lean}`D` evaluates as the {lean}`p`-th iterate of {lean}`D`. -/
@[simp]
theorem pPow_apply (D : Derivation R A A) (a : A) : D.pPow p a = D^[p] a := by
  simp [pPow, pow_apply_eq_iterate]

/-- In exponential characteristic $`1`, the $`1`-st power of {lean}`D` is {lean}`D`. -/
@[simp]
theorem pPow_one [ExpChar A 1] (D : Derivation R A A) : D.pPow 1 = D := by
  ext a
  simp [pPow_apply]

/-- The underlying endomorphism of the {lean}`p`-th power of {lean}`D` is the {lean}`p`-th power of
that of {lean}`D`. -/
@[simp]
theorem toLinearMap_pPow (D : Derivation R A A) :
    (D.pPow p : Module.End R A) = (D : Module.End R A) ^ p :=
  LinearMap.ext fun a ↦ by simp [pow_apply_eq_iterate]

/-- An element killed by {lean}`D` is killed by the {lean}`p`-th power of {lean}`D`. -/
theorem pPow_apply_eq_zero_of_apply_eq_zero (D : Derivation R A A) {a : A} (h : D a = 0) :
    D.pPow p a = 0 :=
  Module.End.pow_map_zero_of_le (Nat.one_le_iff_ne_zero.mpr (expChar_ne_zero A p)) (by simpa)

/-- If $`p \ne 1`, so that {lean}`p` is a prime, an element killed by $`D \circ D` is killed by the
{lean}`p`-th power of {lean}`D`. -/
theorem pPow_apply_eq_zero_of_apply_apply_eq_zero (hp : p ≠ 1) (D : Derivation R A A) {a : A}
    (h : D (D a) = 0) : D.pPow p a = 0 :=
  Module.End.pow_map_zero_of_le (k := 2) (by have := expChar_ne_zero A p; omega)
    (by simpa [sq] using h)

/-- The {lean}`p`-th power of the zero derivation is zero. -/
@[simp]
theorem pPow_zero : (0 : Derivation R A A).pPow p = 0 := by
  ext a
  exact pPow_apply_eq_zero_of_apply_eq_zero p 0 (zero_apply a)

/-- *Homogeneity of the {lean}`p`-th power for constant scalars.* For $`c : R`,
$`(c \cdot D)^p = c^p \cdot D^p`. -/
theorem pPow_const_smul (c : R) (D : Derivation R A A) :
    (c • D).pPow p = c ^ p • D.pPow p := by
  ext a
  rw [pPow_apply, iterate_smul_apply, smul_apply, pPow_apply]

/-- *The {lean}`p`-th power commutes with scalar extension.* Extending $`D^p` from {lean}`A` to
$`S \otimes_{R} A` gives the {lean}`p`-th power of the extension of {lean}`D`. -/
theorem pPow_baseChange (S : Type*) [CommSemiring S] [Algebra R S] [ExpChar (S ⊗[R] A) p]
    (D : Derivation R A A) : (D.baseChange S).pPow p = (D.pPow p).baseChange S := by
  ext a
  have h : Function.Semiconj (fun x : A ↦ (1 : S) ⊗ₜ[R] x) D (D.baseChange S) :=
    fun x ↦ (baseChange_tmul D 1 x).symm
  simp [(h.iterate_right p a).symm]

section Hochschild

open Polynomial
open scoped Nat

/-- In prime characteristic {lean}`p`, the middle coefficients {lean}`smulIterCoeff D b p k`
($`2 \le k < p`) of the expansion
$`(b \cdot D)^p = \sum_{k \le p} \operatorname{smulIterCoeff}(D, b, p, k) \cdot D^k` vanish, over
any commutative semiring {lean}`A`. -/
theorem smulIterCoeff_eq_zero_of_mem_Ico (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (b : A) {k : ℕ} (hk : k ∈ Finset.Ico 2 p) :
    smulIterCoeff D b p k = 0 := by
  -- Lift `D` to `D' = D.mapCoeffsToPolynomial + d/dX` on `A[X]`, and compute the constant
  -- coefficient of `((C b • D').pPow p) (X ^ k)` in two ways: by the Leibniz rule it vanishes
  -- (since `2 ≤ k`), while `iterate_smul_apply_eq_sum` and `map_smulIterCoeff` isolate
  -- `smulIterCoeff D b p k * k!`; finally cancel the unit `k!`.
  let D' : Derivation R A[X] A[X] :=
    D.mapCoeffsToPolynomial + (Polynomial.derivative' (R := A)).restrictScalars R
  have hD'C (x : A) : D' (Polynomial.C x) = Polynomial.C (D x) := by
    simp [D']
  have hD'X_eval : D' (Polynomial.X : A[X]) = 1 := by
    simp [D']
  let E : Derivation R A[X] A[X] := (Polynomial.C b • D').pPow p
  have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
  have hkp : k < p := (Finset.mem_Ico.mp hk).2
  have hlhs : (E (Polynomial.X ^ k : A[X])).coeff 0 = 0 := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [E.leibniz_pow, hk1, pow_succ']
    simp [mul_assoc, Polynomial.mul_coeff_zero]
  have hrhs : (E (Polynomial.X ^ k : A[X])).coeff 0 = smulIterCoeff D b p k * (k ! : A) := by
    dsimp only [E]
    rw [pPow_apply, iterate_smul_apply_eq_sum D' (Polynomial.C b) (Polynomial.X ^ k) p,
      Polynomial.finsetSum_coeff]
    have hD'X (j : ℕ) : (⇑D')^[j] (Polynomial.X ^ k : A[X]) =
        Polynomial.derivative^[j] (Polynomial.X ^ k : A[X]) := by
      rw [iterate_apply_pow_of_apply_eq_one D' hD'X_eval k j,
        Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.C_eq_natCast]
    have hcoeff (j : ℕ) :
        smulIterCoeff D' (Polynomial.C b) p j = Polynomial.C (smulIterCoeff D b p j) :=
      (map_smulIterCoeff Polynomial.C D D' (fun x ↦ (hD'C x).symm) b p j).symm
    simp [hD'X, hcoeff, coeff_zero_iterate_derivative_X_pow,
      Finset.mem_range.mpr (Nat.lt_succ_of_lt hkp)]
  exact (TauCeti.isUnit_natCast_factorial_of_lt p hkp).mul_left_inj.mp
    (by rw [hrhs.symm.trans hlhs, zero_mul])

/-- *Deligne's identity* (Katz, Proposition 5.3): in prime characteristic {lean}`p`, if an operator
{name}`X` on an {lean}`A`-module satisfies the Leibniz rule
$`X (c \cdot m) = c \cdot X m + D c \cdot m` along a derivation {lean}`D`, then
{lean}`(a • X) ^ p = a ^ p • X ^ p + ((a • D)^[p - 1] a) • X`. The middle coefficients
$`\operatorname{smulIterCoeff}(D, a, p, k)`, $`2 \le k < p`, of the expansion of $`(a \cdot X)^p`
vanish. -/
theorem smul_pow_char_of_leibniz {M : Type*} [AddCommMonoid M] [Module A M] [Module R M]
    [SMulCommClass R A M] (D : Derivation R A A) (p : ℕ) [Fact p.Prime] [CharP A p]
    {X : Module.End R M} (hX : ∀ (c : A) (m : M), X (c • m) = c • X m + D c • m) (a : A) :
    (a • X) ^ p = a ^ p • X ^ p + ((a • D)^[p - 1] a) • X := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne_zero
  rw [D.smul_pow_eq_sum_of_leibniz hX, Finset.sum_eq_add_of_mem (q + 1) 1 (by simp) (by simp)
    (by have := hp.two_le; omega), smulIterCoeff_self, smulIterCoeff_succ_one, pow_one,
    Nat.add_sub_cancel]
  intro k hk hk'
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 0 := by omega
    simp
  · rw [smulIterCoeff_eq_zero_of_mem_Ico (q + 1) D a
      (Finset.mem_Ico.mpr ⟨h, by simp at hk; omega⟩), zero_smul]

/-- *Hochschild's formula* (Hochschild 1955; Katz, Proposition 5.3, due to Deligne): for an algebra
element $`a : A` and a derivation {lean}`D : Derivation R A A` in prime characteristic {lean}`p`
over any commutative semiring {lean}`A`,
{lean}`(a • D).pPow p = a ^ p • D.pPow p + ((a • D)^[p - 1] a) • D`. This is
{name}`Derivation.smul_pow_char_of_leibniz` for the operator {lean}`D` on {lean}`A`. -/
theorem pPow_smul (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) (D : Derivation R A A) :
    (a • D).pPow p = a ^ p • D.pPow p + ((a • D)^[p - 1] a) • D := by
  ext y
  simpa [_root_.pow_apply_eq_iterate, coe_smul_linearMap, pPow_apply] using LinearMap.congr_fun
    (D.smul_pow_char_of_leibniz p (X := D.toLinearMap) (fun c m ↦ by simp [mul_comm]) a) y

/-- In exponential characteristic {lean}`p`, if {lean}`D a = 0`, then
{lean}`(a • D).pPow p = a ^ p • D.pPow p`: in prime characteristic {lean}`p`, Hochschild's
correction term vanishes; at $`p = 1`, this follows from $`\operatorname{pPow}(D, 1) = D`. -/
theorem pPow_smul_of_apply_eq_zero (D : Derivation R A A) (p : ℕ) [hp : ExpChar A p]
    {a : A} (ha : D a = 0) :
    (a • D).pPow p = a ^ p • D.pPow p := by
  obtain _ | ⟨hp'⟩ := hp
  · ext b
    simp
  · have : Fact p.Prime := ⟨hp'⟩
    have hcorr : (⇑(a • D))^[p - 1] a = 0 := by
      have h1 : p - 1 = (p - 2) + 1 := by
        have := hp'.two_le
        omega
      rw [h1, Function.iterate_succ_apply, smul_apply, ha, smul_zero,
        Function.iterate_fixed (map_zero (a • D))]
    rw [pPow_smul p a D, hcorr, zero_smul, add_zero]

end Hochschild

end CommSemiring

section CommRing

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : ℕ) [ExpChar A p]

/-- *The {lean}`p`-th power and the adjoint action.* In the Lie algebra of derivations,
$`ad (D^p) = (ad D)^p`, that is, $`[D^p, E]` is the {lean}`p`-fold iterated bracket of {lean}`D`
with $`E`. -/
theorem ad_pPow (D : Derivation R A A) :
    LieAlgebra.ad R (Derivation R A A) (D.pPow p) = LieAlgebra.ad R (Derivation R A A) D ^ p := by
  ext E : 1
  apply toLinearMapLieHom_injective
  simpa [LieHom.map_ad_pow] using
    congr($(TauCeti.LieAlgebra.ad_pow_expChar_pow (R := R) p (toLinearMapLieHom R A D) 1)
      (toLinearMapLieHom R A E))

/-- *Jacobson's formula for derivations.* $`(D + E)^p = D^p + E^p + \Lambda_p(D, E)`, where
$`\Lambda_p` is Jacobson's Lie polynomial evaluated in the Lie algebra of derivations. -/
theorem pPow_add (D E : Derivation R A A) :
    (D + E).pPow p = D.pPow p + E.pPow p + TauCeti.LieAlgebra.jacobson p D E := by
  let := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Module.End R A) p
  apply toLinearMapLieHom_injective
  rw [map_add, map_add, LieHom.map_jacobson]
  simpa using TauCeti.RestrictedLieAlgebra.pMap_add (R := R) (p := p) (D : Module.End R A) E

/-- *Derivations form a restricted Lie algebra* (Jacobson; Katz 1970, (5.0)): the {lean}`p`-map is
the {lean}`p`-th power $`D \mapsto D^p`. -/
instance instRestrictedLieAlgebra : TauCeti.RestrictedLieAlgebra R (Derivation R A A) p where
  pMap D := D.pPow p
  pMap_smul := pPow_const_smul p
  ad_pMap := ad_pPow p
  pMap_add := pPow_add p

/-- The {lean}`p`-map of {lean}`Derivation R A A` is {name}`pPow`. -/
@[simp]
theorem pMap_eq_pPow (D : Derivation R A A) :
    TauCeti.RestrictedLieAlgebra.pMap R p D = D.pPow p :=
  (rfl)

variable (R A) in
/-- The inclusion of derivations into {lean}`Module.End R A` is a morphism of restricted Lie
algebras, for the restricted structure $`f \mapsto f^p` of the associative algebra
{lean}`Module.End R A`. -/
def toLinearMapRestrictedLieHom :
    letI := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Module.End R A) p
    TauCeti.RestrictedLieHom R (Derivation R A A) (Module.End R A) p :=
  letI := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Module.End R A) p
  { toLinearMapLieHom R A with map_pMap' D := by simp }

@[simp]
theorem toLinearMapRestrictedLieHom_apply (D : Derivation R A A) :
    letI := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Module.End R A) p
    toLinearMapRestrictedLieHom R A p D = (D : Module.End R A) :=
  toLinearMapLieHom_apply D

@[simp]
theorem toLieHom_toLinearMapRestrictedLieHom :
    letI := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Module.End R A) p
    (toLinearMapRestrictedLieHom R A p).toLieHom = toLinearMapLieHom R A :=
  (rfl)

theorem toLinearMapRestrictedLieHom_injective :
    letI := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Module.End R A) p
    Function.Injective (toLinearMapRestrictedLieHom R A p) :=
  toLinearMapLieHom_injective

/-- *The {lean}`p`-th power commutes with localization.* If {lean}`T` is a localization of
{lean}`A`, extending $`D^p` from {lean}`A` to {lean}`T` gives the {lean}`p`-th power of the
extension of {lean}`D`. -/
theorem pPow_extendOfIsLocalization {T : Type*} [CommRing T] [Algebra R T] [Algebra A T]
    [IsScalarTower R A T] [ExpChar T p] (S : Submonoid A) [IsLocalization S T]
    (D : Derivation R A A) :
    (((Algebra.linearMap A T).compDer D).extendOfIsLocalization S).pPow p =
      ((Algebra.linearMap A T).compDer (D.pPow p)).extendOfIsLocalization S := by
  set E : Derivation R T T := ((Algebra.linearMap A T).compDer D).extendOfIsLocalization S
  have h : Function.Semiconj (algebraMap A T) D E := fun a ↦ by
    simp [E, extendOfIsLocalization_algebraMap]
  refine coe_injective (IsLocalization.eq_of_leibniz S (fun x y ↦ leibniz _ x y)
    (fun x y ↦ leibniz _ x y) fun a ↦ ?_)
  simp [extendOfIsLocalization_algebraMap, (h.iterate_right p a).symm, pow_apply_eq_iterate]

end CommRing

/-! # Conjugation by a unit -/

section Conjugation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (p : ℕ) [ExpChar A p]

/-- *The {lean}`p`-th power of $`D - u^{-1} D(u)`.* For a unit {lean}`u`, the {lean}`p`-th power of
the operator $`D - u^{-1} D(u)` on {lean}`A` is the operator $`D^p - u^{-1} D^p(u)` built in the
same way from the derivation $`D^p`. Equivalently, the rank-one connection $`d - du/u`, whose
horizontal section is {lean}`u`, has vanishing {lean}`p`-curvature $`(\nabla_D)^p - \nabla_{D^p}`.
-/
theorem sub_mulLeft_inv_mul_pow_expChar (D : Derivation R A A) (u : Aˣ) :
    (D.toLinearMap - LinearMap.mulLeft R (↑u⁻¹ * D u)) ^ p =
      (D.pPow p).toLinearMap - LinearMap.mulLeft R (↑u⁻¹ * D.pPow p u) := by
  rw [sub_mulLeft_inv_mul_pow, ← toLinearMap_pPow, mulLeft_mul_mul_mulLeft_inv]

end Conjugation

/-! # Derivations dual to a basis of exact differentials -/

section Basis

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- *Coordinate derivations have vanishing {lean}`p`-th power.* If {lean}`b` is the basis $`ds_i` of
exact differentials of {lean}`Ω[A⁄R]` and {lean}`A` has prime characteristic {lean}`p`, the
derivation $`\partial_i` dual to $`ds_i` satisfies $`\partial_i^p = 0`. -/
theorem pPow_dualDerivation_eq_zero {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A}
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (p : ℕ) [Fact p.Prime] [CharP A p] (i : ι) :
    (b.dualDerivation i).pPow p = 0 :=
  ext_of_kaehlerD_eq_basis hs fun k ↦ pPow_apply_eq_zero_of_apply_apply_eq_zero p
    (Fact.out : p.Prime).ne_one _
    (Module.Basis.dualDerivation_apply_dualDerivation_apply_of_kaehlerD_eq hs i i k)

end Basis

/-! # The derivative of polynomials -/

section Polynomial

open Polynomial

variable {R : Type*} [CommSemiring R] (p : ℕ)

/-- In characteristic {lean}`p`, the {lean}`p`-th power of $`d/dx` on $`R[X]` vanishes. -/
@[simp]
theorem pPow_derivative' [Fact p.Prime] [CharP R p] :
    (derivative' : Derivation R R[X] R[X]).pPow p = 0 := by
  ext : 1
  exact pPow_apply_eq_zero_of_apply_apply_eq_zero p (Fact.out : p.Prime).ne_one _ (by simp)

/-- In exponential characteristic {lean}`p`, the derivation $`x \cdot d/dx` of $`R[X]` is its own
{lean}`p`-th power, since it fixes {name}`X`. With {name}`pPow_derivative'`, this shows that in
prime characteristic {name}`pPow` is not linear for the scalars of $`R[X]`. -/
@[simp]
theorem pPow_X_smul_derivative' [ExpChar R p] :
    ((X : R[X]) • (derivative' : Derivation R R[X] R[X])).pPow p =
      (X : R[X]) • (derivative' : Derivation R R[X] R[X]) := by
  have hX : ((X : R[X]) • (derivative' : Derivation R R[X] R[X])) X = X := by simp
  ext
  rw [pPow_apply, Function.iterate_fixed hX, hX]

end Polynomial

end Derivation

section Examples

open Polynomial

-- Witness: on `R[X]` in prime characteristic `p`, Hochschild's formula gives
-- `(X • d/dX).pPow p = X • d/dX` (confirming the `+` sign in `Derivation.pPow_smul`).
example (R : Type*) [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    ((Polynomial.X : R[X]) • Polynomial.derivative' (R := R)).pPow p =
      (Polynomial.X : R[X]) • Polynomial.derivative' (R := R) := by
  have hX : ((Polynomial.X : R[X]) • Polynomial.derivative' (R := R)) Polynomial.X =
      Polynomial.X := by
    simp
  rw [Derivation.pPow_smul, Derivation.pPow_derivative', smul_zero, zero_add,
    Function.iterate_fixed hX]

-- Witness: characteristic `0` counterexample on `ℚ[X]` showing `(d/dX)^[2]` fails the Leibniz
-- rule without `[ExpChar A p]`.
example :
    (Polynomial.derivative' (R := ℚ))^[2] ((Polynomial.X : ℚ[X]) * Polynomial.X) ≠
      (Polynomial.X : ℚ[X]) * (Polynomial.derivative' (R := ℚ))^[2] Polynomial.X +
        (Polynomial.X : ℚ[X]) * (Polynomial.derivative' (R := ℚ))^[2] Polynomial.X := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp [Polynomial.coe_derivative', Function.iterate_succ_apply'] at h0

-- Witness: `Derivation.pPow_add` also holds in exponential characteristic `1` (characteristic `0`).
example (D E : Derivation ℚ ℚ[X] ℚ[X]) :
    (D + E).pPow 1 = D.pPow 1 + E.pPow 1 := by
  rw [Derivation.pPow_add, TauCeti.LieAlgebra.jacobson_one, add_zero]

end Examples
