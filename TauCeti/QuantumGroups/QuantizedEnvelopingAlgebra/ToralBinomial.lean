/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Toral binomials of the quantized enveloping algebra

For a parameter $`u` in a field $`K`, an integer $`c` and $`m : \mathbb{N}`, the toral binomial
$`[K_y; c \text{ choose } m]_u` of Lusztig's integral form is

$`[K_y; c \text{ choose } m]_u = \prod_{s=1}^m (K_y u^{c-s+1} - K_y^{-1} u^{-c+s-1}) / (u^s - u^{-s})`.

This file defines it in {name}`TauCeti.QuantizedEnvelopingAlgebra` applied to $`D` and $`q` as the
value at the unit $`K_y` of the Laurent polynomial {name}`TauCeti.toralBinomialPolynomial` applied
to $`u`, $`c`, $`m` in $`K[T;T^{-1}]` given by the same product with $`T` in place of $`K_y`,
defined in {module}`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial.Polynomial`. Two
families enter the integral form: the simple-coroot binomials $`[K_i; 0 \text{ choose } m]` in the
parameter $`q_i = q^{d_i}`, with $`K_i = K_{d_ih_i}`
({forward (full := TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial)}`simpleToralBinomial`),
and the full-lattice binomials $`[K_y; c \text{ choose } m]` in the parameter $`q` itself, for every
$`y \in Y` and $`c \in \mathbb{Z}` ({forward}`TauCeti.QuantizedEnvelopingAlgebra.toralBinomial`
applied to $`D, q, q, y, c, m`).

## Main definitions

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.toralBinomial` applied to $`D, q, u, y, c, m`: its
  value at $`T = K_y`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial` applied to $`D, q, i, m`:
  $`[K_i; 0 \text{ choose } m]` in $`q_i`.

## Main results

* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_succ)}`toralBinomial_succ`: the
  product formula, one factor at a time.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial_one)}`simpleToralBinomial_one`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial)}`e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial`:
  $`[K_i; 0 \text{ choose } 1] = (K_i - K_i^{-1})/(q_i - q_i^{-1}) = E_iF_i - F_iE_i`.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_add_one)}`toralBinomial_add_one`:
  the shift
  $`[K; c+1 \text{ choose } t+1] = u^{t+1} [K; c \text{ choose } t+1] + u^{t-c} K^{-1} [K; c \text{ choose } t]`.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_neg)}`toralBinomial_neg`:
  $`[K^{-1}; c \text{ choose } m] = (-1)^m [K; m-1-c \text{ choose } m]`.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.antipodeLinearEquiv_toralBinomial)}`antipodeLinearEquiv_toralBinomial`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.chevalleyInvolution_toralBinomial)}`chevalleyInvolution_toralBinomial`:
  both send $`[K_y; c \text{ choose } m]` to $`[K_{-y}; c \text{ choose } m]`.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.counitAlgHom_toralBinomial)}`counitAlgHom_toralBinomial`:
  the counit value $`\prod_{s=1}^m (u^{c-s+1} - u^{-c+s-1})/(u^s - u^{-s})`.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_smul_of_k_smul)}`toralBinomial_smul_of_k_smul`:
  on a vector on which $`K_y` acts by a unit $`a`, the binomial acts by the value of
  $`\operatorname{toralBinomialPolynomial}(u, c, m)` at $`a`.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_smul_of_k_smul_zpow)}`toralBinomial_smul_of_k_smul_zpow`:
  for $`a = v^N`, $`[K_y; c \text{ choose } m]` acts by the signed Gaussian
  $`[N + c \text{ choose } m]_v`.

## References

* G. Lusztig, _Quantum groups at roots of 1_, Geom. Dedicata 35 (1990), 89--113, §2.3.
* S. Lentner, _A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity_,
  Commun. Contemp. Math. 18 (2016), Definition 3.6.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-- The toral binomial
$`[K_y; c \text{ choose } m]_u = \prod_{s=1}^m (K_y u^{c-s+1} - K_y^{-1} u^{-c+s-1}) / (u^s - u^{-s})`
in {lean}`QuantizedEnvelopingAlgebra D q`, the value of {lean}`toralBinomialPolynomial u c m` at the
unit $`K_y`. Lusztig's full-lattice binomials are the case $`u = q`; the simple-coroot binomials
{forward}`simpleToralBinomial` use $`u = q_i`. -/
noncomputable def toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) : QuantizedEnvelopingAlgebra D q :=
  laurentEval (kUnitsHom D q (.ofAdd y)) (toralBinomialPolynomial u c m)

theorem toralBinomial_def (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c m =
      laurentEval (kUnitsHom D q (.ofAdd y)) (toralBinomialPolynomial u c m) := (rfl)

/-- The simple-coroot toral binomial
$`[K_i; 0 \text{ choose } m] = \prod_{s=1}^m (K_i q_i^{-s+1} - K_i^{-1} q_i^{s-1}) / (q_i^s - q_i^{-s})`,
with $`q_i = q^{d_i}` and $`K_i = K_{d_ih_i}`. -/
noncomputable def simpleToralBinomial (i : ι) (m : ℕ) : QuantizedEnvelopingAlgebra D q :=
  toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) 0 m

theorem simpleToralBinomial_def (i : ι) (m : ℕ) :
    simpleToralBinomial D q i m = toralBinomial D q (q ^ D.symmetrizer i) (D.simpleTorus i) 0 m :=
  (rfl)

@[simp] theorem toralBinomial_zero (u : K) (y : Y) (c : ℤ) : toralBinomial D q u y c 0 = 1 := by
  simp [toralBinomial]

@[simp] theorem simpleToralBinomial_zero (i : ι) : simpleToralBinomial D q i 0 = 1 :=
  toralBinomial_zero D q _ _ _

/-- The product formula for $`[K_y; c \text{ choose } m]_u`, one factor at a time. -/
theorem toralBinomial_succ (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c (m + 1) = toralBinomial D q u y c m *
      ((u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ •
        (u ^ (c - m) • k D q y - u ^ ((m : ℤ) - c) • k D q (-y))) := by
  simpa [← toralBinomial_def] using
    laurentEval_toralBinomialPolynomial_succ u c m (kUnitsHom D q (.ofAdd y))

theorem toralBinomial_one (u : K) (y : Y) (c : ℤ) :
    toralBinomial D q u y c 1 = (u - u⁻¹)⁻¹ • (u ^ c • k D q y - u ^ (-c) • k D q (-y)) := by
  simp [toralBinomial_succ]

/-- $`[K_i; 0 \text{ choose } 1] = (K_i - K_i^{-1})/(q_i - q_i^{-1})`. -/
theorem simpleToralBinomial_one (i : ι) :
    simpleToralBinomial D q i 1 =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ • (simpleK D q i - simpleKInv D q i) := by
  simp [simpleToralBinomial_def, toralBinomial_one, simpleK_def, simpleKInv_def]

/-- The commutator $`E_iF_i - F_iE_i` is the simple-coroot binomial $`[K_i; 0 \text{ choose } 1]`.
-/
theorem e_mul_f_sub_f_mul_e_self_eq_simpleToralBinomial (i : ι) :
    e D q i * f D q i - f D q i * e D q i = simpleToralBinomial D q i 1 := by
  rw [e_mul_f_sub_f_mul_e_self, simpleToralBinomial_one]

/-- The toral binomial vanishes as soon as one of its denominators does. -/
theorem toralBinomial_eq_zero_of_lt {u : K} {s m : ℕ} (hs : s < m)
    (h : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) = 0) (y : Y) (c : ℤ) :
    toralBinomial D q u y c m = 0 := by
  rw [toralBinomial_def, toralBinomialPolynomial_eq_zero_of_lt hs h, map_zero]

/-- The values of Laurent polynomials at toral units commute. -/
theorem commute_laurentEval_kUnitsHom (y z : Y) (p p' : K[T;T⁻¹]) :
    Commute (laurentEval (kUnitsHom D q (.ofAdd y)) p)
      (laurentEval (kUnitsHom D q (.ofAdd z)) p') := by
  have key (n m : ℤ) (a b : K) : Commute (laurentEval (kUnitsHom D q (.ofAdd y)) (C a * T n))
      (laurentEval (kUnitsHom D q (.ofAdd z)) (C b * T m)) := by
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, kUnitsHom_zpow,
      val_kUnitsHom]
    exact (Algebra.commute_algebraMap_left a _).mul_left
      ((Algebra.commute_algebraMap_left b _).symm.mul_right (commute_k_k D q _ _))
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | C_mul_T n a =>
    induction p' using LaurentPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | C_mul_T m b => exact key n m a b

theorem commute_k_toralBinomial (z : Y) (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    Commute (k D q z) (toralBinomial D q u y c m) := by
  simpa [toralBinomial] using commute_laurentEval_kUnitsHom D q z y (T 1) _

theorem commute_toralBinomial_toralBinomial (u u' : K) (y y' : Y) (c c' : ℤ) (m m' : ℕ) :
    Commute (toralBinomial D q u y c m) (toralBinomial D q u' y' c' m') :=
  commute_laurentEval_kUnitsHom D q y y' _ _

/-- $`[K_y; c+1 \text{ choose } t+1]_u = u^{t+1} [K_y; c \text{ choose } t+1]_u
  + u^{t-c} K_{-y} [K_y; c \text{ choose } t]_u`,
provided $`u^{t+1} \ne u^{-(t+1)}`. -/
theorem toralBinomial_add_one {u : K} {t : ℕ}
    (ht : u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)) ≠ 0) (y : Y) (c : ℤ) :
    toralBinomial D q u y (c + 1) (t + 1) =
      u ^ ((t : ℤ) + 1) • toralBinomial D q u y c (t + 1) +
        u ^ ((t : ℤ) - c) • (k D q (-y) * toralBinomial D q u y c t) := by
  rw [toralBinomial_def, toralBinomialPolynomial_add_one ht]
  simp only [map_add, map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, zpow_neg_one,
    val_inv_kUnitsHom, Algebra.smul_def, mul_assoc, ← toralBinomial_def]

/-- $`[K_{-y}; c \text{ choose } m]_u = (-1)^m [K_y; m-1-c \text{ choose } m]_u`. -/
theorem toralBinomial_neg (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u (-y) c m = (-1) ^ m * toralBinomial D q u y (m - 1 - c) m := by
  have hx : kUnitsHom D q (.ofAdd (-y)) = (kUnitsHom D q (.ofAdd y))⁻¹ := by
    rw [ofAdd_neg, map_inv]
  rw [toralBinomial_def, hx, ← laurentEval_invert, invert_toralBinomialPolynomial, map_mul,
    ← toralBinomial_def]
  simp

/-- The Chevalley involution sends $`[K_y; c \text{ choose } m]_u` to
$`[K_{-y}; c \text{ choose } m]_u`. -/
@[simp] theorem chevalleyInvolution_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    chevalleyInvolution D q (toralBinomial D q u y c m) = toralBinomial D q u (-y) c m := by
  have hu : Units.map ((chevalleyInvolution D q).toAlgHom : _ →* _) (kUnitsHom D q (.ofAdd y)) =
      kUnitsHom D q (.ofAdd (-y)) := Units.ext (by simp)
  rw [toralBinomial_def, toralBinomial_def, ← hu, ← comp_laurentEval, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]

/-- The antipode sends $`[K_y; c \text{ choose } m]_u` to $`[K_{-y}; c \text{ choose } m]_u`. -/
@[simp] theorem antipodeLinearEquiv_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    antipodeLinearEquiv D q (toralBinomial D q u y c m) = toralBinomial D q u (-y) c m := by
  have h : (antipodeOp D q).comp (laurentEval (kUnitsHom D q (.ofAdd y))) =
      (laurentEval (kUnitsHom D q (.ofAdd (-y)))).toOpposite
        (commute_laurentEval_kUnitsHom D q _ _) := by
    rw [comp_laurentEval]
    exact (laurentEval_unique _ _ (by simp)).symm
  rw [antipodeLinearEquiv_apply, toralBinomial_def, ← AlgHom.comp_apply, h,
    AlgHom.toOpposite_apply, Function.comp_apply, MulOpposite.unop_op, toralBinomial_def]

/-- The counit of $`[K_y; c \text{ choose } m]_u` is
$`\prod_{s=1}^m (u^{c-s+1} - u^{-c+s-1}) / (u^s - u^{-s})`. -/
@[simp] theorem counitAlgHom_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    counitAlgHom D q (toralBinomial D q u y c m) =
      ∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
        (u ^ (c - s) - u ^ ((s : ℤ) - c)) := by
  have hu : Units.map ((counitAlgHom D q : _ →ₐ[K] K) : _ →* K) (kUnitsHom D q (.ofAdd y)) = 1 :=
    Units.ext (by simp)
  rw [toralBinomial_def, ← AlgHom.comp_apply, comp_laurentEval, hu,
    laurentEval_toralBinomialPolynomial]
  simp

/-- On a vector {lean}`w` of a module on which $`K_y` acts by a unit {lean}`a`, the toral binomial
$`[K_y; c \text{ choose } m]_u` acts by the value of {lean}`toralBinomialPolynomial u c m` at
{lean}`a`. -/
theorem toralBinomial_smul_of_k_smul {M : Type*} [AddCommMonoid M] [Module K M]
    [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
    {y : Y} {a : Kˣ} {w : M} (hw : k D q y • w = (a : K) • w) (u : K) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c m • w = laurentEval a (toralBinomialPolynomial u c m) • w := by
  have hneg : k D q (-y) • w = ((a⁻¹ : Kˣ) : K) • w := by
    have h : (a : K) • (k D q (-y) • w) = w := by
      rw [smul_comm, ← hw, smul_smul, k_neg_mul_k, one_smul]
    rw [← h, smul_smul, Units.inv_mul, one_smul, h]
  have hpow (n : ℤ) : k D q (n • y) • w = ((a ^ n : Kˣ) : K) • w := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_smul, one_smul, k_add, mul_smul, hw, smul_comm, ih, smul_smul,
        ← Units.val_mul, mul_comm, ← zpow_add_one]
    | pred n ih => rw [sub_smul, one_smul, sub_eq_neg_add, k_add, mul_smul, ih, smul_comm, hneg,
        smul_smul, ← Units.val_mul, zpow_sub_one, mul_comm]
  rw [toralBinomial_def]
  induction toralBinomialPolynomial u c m using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, add_smul, add_smul, hp, hr]
  | C_mul_T n b =>
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, kUnitsHom_zpow,
      val_kUnitsHom, Algebra.algebraMap_self_apply, mul_smul, algebraMap_smul, hpow]

variable [Algebra ℤ[T;T⁻¹] K] in
/-- On a vector {lean}`w` on which $`K_y` acts by $`v^N`, $`v = \operatorname{laurentParameter}(K)`,
the full-lattice binomial $`[K_y; c \text{ choose } m]` acts by the signed Gaussian
$`[N + c \text{ choose } m]_v`, provided $`[m]_v! \ne 0`. On a vector of weight $`\lambda` this is
$`[\langle \lambda, y \rangle + c \text{ choose } m]_v`. -/
theorem toralBinomial_smul_of_k_smul_zpow {M : Type*} [AddCommMonoid M] [Module K M]
    [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M] {y : Y} {N : ℤ}
    {w : M} (hw : k D (laurentParameter K) y • w = laurentParameter K ^ N • w) (c : ℤ) {m : ℕ}
    (hm : quantumFactorial (laurentParameter K) m ≠ 0) :
    toralBinomial D (laurentParameter K) (laurentParameter K) y c m • w =
      algebraMap ℤ[T;T⁻¹] K (signedLaurentQuantumBinomial (N + c) m) • w := by
  have hw' : k D (laurentParameter K) y • w =
      (((Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K) ^ N : Kˣ)) : K) • w := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, hw]
  rw [toralBinomial_smul_of_k_smul D _ hw',
    laurentEval_zpow_toralBinomialPolynomial_laurentParameter N c hm]

end QuantizedEnvelopingAlgebra

end TauCeti
