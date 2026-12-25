/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.HeckeEigensequence
public import TauCeti.RingTheory.PowerSeries.Cartier
import TauCeti.RingTheory.PowerSeries.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal Hecke operator on $`q`-expansions

Let $`A` be a commutative semiring, $`\mathcal{l}` a natural number and $`e \in A`. The formal Hecke
operator $`T_{\mathcal{l}, e}` acts on $`A[\![X]\!]` by

$`\operatorname{coeff}(n, T_{\mathcal{l}, e} f) = \operatorname{coeff}(\mathcal{l} n, f) + e \cdot \operatorname{coeff}(n / \mathcal{l}, f)`
if $`\mathcal{l} \mid n`, and $`\operatorname{coeff}(\mathcal{l} n, f)` otherwise.

For a prime $`\mathcal{l}` and the $`q`-expansion $`f` of a modular form of weight $`k` and
nebentypus $`\chi`, with $`e = \chi \mathcal{l} \cdot \mathcal{l}^{k - 1}` and $`\chi` extended by
zero to the primes dividing the level, this is the $`q`-expansion of $`T_{\mathcal{l}} f`, or of
$`U_{\mathcal{l}} f` when $`\mathcal{l}` divides the level. Defined on arbitrary series with
coefficients in any commutative ring, it is the coefficient model against which Hecke operators on
modular forms with coefficients in a residue ring, possibly with nilpotents, are compared. The
operator makes no claim that it preserves any space of modular forms.

Over a commutative ring and for $`\mathcal{l} \ne 0`, the operator is
$`U_{\mathcal{l}} + e \cdot V_{\mathcal{l}}`, where $`U_{\mathcal{l}}` selects the coefficients at
the multiples of $`\mathcal{l}` ({name}`PowerSeries.cartier` with step $`\mathcal{l}` and offset
$`0`) and $`V_{\mathcal{l}}` is the expansion $`X \mapsto X^{\mathcal{l}}`
({name}`PowerSeries.expand`); $`U_{\mathcal{l}}` is a left inverse of $`V_{\mathcal{l}}`. With the
Euler operator $`\Theta = X \cdot \frac{d}{dX}`, which acts on $`q`-expansions as $`q \frac{d}{dq}`,
the operator satisfies the weight-shifted relation
$`T_{\mathcal{l}, \mathcal{l}^2 e} (\Theta f) = \mathcal{l} \cdot \Theta (T_{\mathcal{l}, e} f)`
over every commutative semiring, torsion coefficients included. A pair of sequences $`(e, a)` is a
normalized Hecke eigensequence exactly when $`a(1) = 1` and the series with coefficients $`a` is an
eigenvector of $`T_{\mathcal{l}, e \mathcal{l}}` with eigenvalue $`a \mathcal{l}` at every prime
$`\mathcal{l}`.

## Main definitions

* {forward}`PowerSeries.heckeOperator` ℓ e: the formal Hecke operator $`T_{\mathcal{l}, e}` on
  $`A[\![X]\!]`.

## Main results

* {forward}`PowerSeries.coeff_heckeOperator`: its coefficient formula.
* {forward}`PowerSeries.map_heckeOperator`: compatibility with every ring homomorphism on
  coefficients.
* {forward}`PowerSeries.heckeOperator_zero`: with $`e = 0` it is the operator $`U_{\mathcal{l}}`.
* {forward}`PowerSeries.heckeOperator_apply_eq_cartier_add_smul_expand`:
  $`T_{\mathcal{l}, e} = U_{\mathcal{l}} + e \cdot V_{\mathcal{l}}`.
* {forward}`PowerSeries.heckeOperator_X_mul_derivative`:
  $`T_{\mathcal{l}, \mathcal{l}^2 e} (\Theta f) = \mathcal{l} \cdot \Theta (T_{\mathcal{l}, e} f)`.
* {forward}`TauCeti.isHeckeEigensequence_iff_heckeOperator_eq_smul`: normalized Hecke eigensequences
  are the normalized simultaneous eigenvectors of the formal Hecke operators at the primes.

## References

* N. M. Katz, _p-adic properties of modular schemes and modular forms_, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), Formula 1.11.1.
* N. M. Katz, _A result on modular forms in characteristic p_, Modular functions of one
  variable V, Lecture Notes in Math. 601 (1977), §II.
* B. Edixhoven, _The weight in Serre's conjectures on modular forms_, Invent. Math. 109 (1992),
  §3.1.
-/

public section

namespace PowerSeries

section CommSemiring

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- The *formal Hecke operator* $`T_{\mathcal{l}, e}` on power series: the $`n`-th coefficient of
$`T_{\mathcal{l}, e} f` is
$`\operatorname{coeff}(\mathcal{l} n, f) + e \cdot \operatorname{coeff}(n / \mathcal{l}, f)` when
$`\mathcal{l} \mid n`, and $`\operatorname{coeff}(\mathcal{l} n, f)` otherwise. For a prime
{lean}`ℓ` not dividing the level and $`e = \chi \mathcal{l} \cdot \mathcal{l}^{k - 1}` it is the
action of the Hecke operator $`T_{\mathcal{l}}` on the $`q`-expansions of modular forms of weight
$`k` and nebentypus $`\chi`. -/
noncomputable def heckeOperator (ℓ : ℕ) (e : A) : A⟦X⟧ →ₗ[A] A⟦X⟧ where
  toFun f := mk fun n ↦ coeff (ℓ * n) f + if ℓ ∣ n then e * coeff (n / ℓ) f else 0
  map_add' f g := by
    ext n
    simp only [coeff_mk, map_add]
    split_ifs <;> ring
  map_smul' c f := by
    ext n
    simp only [coeff_mk, coeff_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The coefficient formula of the formal Hecke operator. -/
@[simp]
theorem coeff_heckeOperator (ℓ : ℕ) (e : A) (f : A⟦X⟧) (n : ℕ) :
    coeff n (heckeOperator ℓ e f) =
      coeff (ℓ * n) f + if ℓ ∣ n then e * coeff (n / ℓ) f else 0 := by
  simp [heckeOperator]

/-- Away from the multiples of {lean}`ℓ`, the formal Hecke operator only selects coefficients. -/
theorem coeff_heckeOperator_of_not_dvd {ℓ n : ℕ} (hn : ¬ ℓ ∣ n) (e : A) (f : A⟦X⟧) :
    coeff n (heckeOperator ℓ e f) = coeff (ℓ * n) f := by
  simp [hn]

/-- At a multiple $`\mathcal{l} m` of $`\mathcal{l} \ne 0`, the coefficient of
$`T_{\mathcal{l}, e} f` is
$`\operatorname{coeff}(\mathcal{l}^2 m, f) + e \cdot \operatorname{coeff}(m, f)`. -/
theorem coeff_heckeOperator_mul {ℓ : ℕ} (hℓ : ℓ ≠ 0) (e : A) (f : A⟦X⟧) (m : ℕ) :
    coeff (ℓ * m) (heckeOperator ℓ e f) = coeff (ℓ * (ℓ * m)) f + e * coeff m f := by
  simp [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hℓ)]

/-- With vanishing second Euler coefficient, the formal Hecke operator is $`U_{\mathcal{l}}`, which
selects the coefficients at the multiples of {lean}`ℓ`. This is the case of a prime dividing the
level. -/
@[simp]
theorem heckeOperator_zero (ℓ : ℕ) : heckeOperator ℓ (0 : A) = cartier A ℓ 0 := by
  ext f n
  simp

/-- The formal Hecke operator commutes with every ring homomorphism on coefficients, applied to
the series and to the scalar {lean}`e`. -/
theorem map_heckeOperator (φ : A →+* B) (ℓ : ℕ) (e : A) (f : A⟦X⟧) :
    map φ (heckeOperator ℓ e f) = heckeOperator ℓ (φ e) (map φ f) := by
  ext n
  simp [apply_ite φ]

/-- *Theta and the formal Hecke operator.* For the Euler operator $`\Theta = X \cdot \frac{d}{dX}`,
acting on $`q`-expansions as $`q \frac{d}{dq}`,
$`T_{\mathcal{l}, \mathcal{l}^2 e} (\Theta f) = \mathcal{l} \cdot \Theta (T_{\mathcal{l}, e} f)`.
For $`e = \chi \mathcal{l} \cdot \mathcal{l}^{k - 1}` this says that $`\Theta` intertwines
$`\mathcal{l} \cdot T_{\mathcal{l}}` in weight $`k` with $`T_{\mathcal{l}}` in weight $`k + 2`. It
holds over every commutative semiring, including torsion coefficients. -/
theorem heckeOperator_X_mul_derivative (ℓ : ℕ) (e : A) (f : A⟦X⟧) :
    heckeOperator ℓ ((ℓ : A) ^ 2 * e) (X * d⁄dX f) =
      (ℓ : A⟦X⟧) * (X * d⁄dX (heckeOperator ℓ e f)) := by
  ext n
  rw [← map_natCast (C (R := A)) ℓ, coeff_C_mul, coeff_X_mul_derivative, coeff_heckeOperator,
    coeff_heckeOperator, coeff_X_mul_derivative]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hℓ), coeff_X_mul_derivative]
    push_cast
    ring
  · push_cast
    ring

end CommSemiring

section CommRing

variable {A : Type*} [CommRing A]

/-- For $`\mathcal{l} \ne 0` the formal Hecke operator is
$`U_{\mathcal{l}} + e \cdot V_{\mathcal{l}}`: the residue-zero Cartier operator, which selects the
coefficients at the multiples of {lean}`ℓ`, plus {lean}`e` times the expansion
$`X \mapsto X^{\mathcal{l}}`. -/
theorem heckeOperator_apply_eq_cartier_add_smul_expand {ℓ : ℕ} (hℓ : ℓ ≠ 0) (e : A)
    (f : A⟦X⟧) : heckeOperator ℓ e f = cartier A ℓ 0 f + e • expand ℓ hℓ f := by
  ext n
  rw [coeff_heckeOperator, map_add, coeff_cartier, add_zero, coeff_smul, coeff_expand, smul_eq_mul]
  split_ifs <;> simp

end CommRing

end PowerSeries

namespace TauCeti

open PowerSeries

/-- *Hecke eigensequences are eigenvectors of the formal Hecke operators.* A pair of sequences
$`(e, a)` is a normalized Hecke eigensequence exactly when {lean}`a 1 = 1` and, at every prime
$`\mathcal{l}`, the series with coefficients {lean}`a` is an eigenvector of
$`T_{\mathcal{l}, e \mathcal{l}}` with eigenvalue $`a \mathcal{l}`. -/
theorem isHeckeEigensequence_iff_heckeOperator_eq_smul {A : Type*} [CommSemiring A]
    {e a : ℕ → A} :
    IsHeckeEigensequence e a ↔
      a 1 = 1 ∧ ∀ ℓ : ℕ, ℓ.Prime → heckeOperator ℓ (e ℓ) (mk a) = a ℓ • mk a := by
  refine ⟨fun h ↦ ⟨h.apply_one, fun ℓ hℓ ↦ ?_⟩, fun ⟨h1, h⟩ ↦ ⟨h1, fun ℓ hℓ n ↦ ?_⟩⟩
  · ext n
    simpa using h.apply_prime_mul_add ℓ hℓ n
  · simpa using congrArg (coeff n) (h ℓ hℓ)

end TauCeti

/-! The checks below evaluate the operators on small series. -/

namespace PowerSeries

/-- For `f = q`, `ℓ = 2` and `e = d`, coefficient two of `T_{2, d} q` is `d`: only the second
summand contributes. -/
example (d : ℤ) : coeff 2 (heckeOperator 2 d (X : ℤ⟦X⟧)) = d := by
  simp [coeff_X]

/-- With `ℓ = 2` and `e = 1`, both sides of the theta relation on `q ^ 2` are `2 q + 8 q ^ 4`. -/
example : heckeOperator 2 ((2 : ℤ) ^ 2 * 1) (X * d⁄dX (X ^ 2 : ℤ⟦X⟧)) = 2 * X + 8 * X ^ 4 ∧
    (2 : ℤ⟦X⟧) * (X * d⁄dX (heckeOperator 2 (1 : ℤ) (X ^ 2))) = 2 * X + 8 * X ^ 4 := by
  have hT (e : ℤ) : heckeOperator 2 e (X ^ 2 : ℤ⟦X⟧) = X + e • X ^ 4 := by
    rw [heckeOperator_apply_eq_cartier_add_smul_expand two_ne_zero,
      map_pow (expand 2 two_ne_zero), expand_X, ← pow_mul]
    congr 1
    ext n
    simp [coeff_X_pow, coeff_X]
  have hΘ : X * d⁄dX (X ^ 2 : ℤ⟦X⟧) = 2 * X ^ 2 := by
    rw [derivative_X_pow, Nat.cast_ofNat, map_ofNat]
    ring
  have h : heckeOperator 2 ((2 : ℤ) ^ 2 * 1) (X * d⁄dX (X ^ 2 : ℤ⟦X⟧)) = 2 * X + 8 * X ^ 4 := by
    rw [hΘ, two_mul, map_add, hT, zsmul_eq_mul]
    push_cast
    ring
  refine ⟨h, ?_⟩
  have key := heckeOperator_X_mul_derivative 2 (1 : ℤ) (X ^ 2)
  push_cast at key
  rw [← key]
  simpa using h

/-- In characteristic `5` the Euler operator kills `q ^ 5`, although `q ^ 5 ≠ 0`. -/
example : X * d⁄dX ((X : (ZMod 5)⟦X⟧) ^ 5) = 0 := by
  rw [derivative_pow_char 5, mul_zero]

/-- `U_2` undoes `V_2`, but `U_2 q = 0`, so `U_2` is not injective. -/
example : cartier ℤ 2 0 (expand 2 two_ne_zero (X : ℤ⟦X⟧)) = X ∧ cartier ℤ 2 0 (X : ℤ⟦X⟧) = 0 := by
  refine ⟨cartier_expand 2 two_ne_zero X, ?_⟩
  ext n
  simp [coeff_X]

/-- Unlike in characteristic `p`, `Θ ∘ V_p` need not vanish over torsion coefficients: over
`ℤ / 9`, `Θ (V_3 q) = 3 q ^ 3` is nonzero. -/
example : X * d⁄dX (expand 3 three_ne_zero (X : (ZMod 9)⟦X⟧)) ≠ 0 := by
  intro h
  have h3 := congrArg (coeff 3) h
  rw [coeff_X_mul_derivative, expand_X, coeff_X_pow_self, map_zero] at h3
  revert h3
  decide

end PowerSeries
