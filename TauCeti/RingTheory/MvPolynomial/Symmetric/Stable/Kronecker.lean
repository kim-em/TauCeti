/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.SelfDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The internal product of the symmetric functions and the Kronecker coefficients

The *internal product* $`f * g` of symmetric functions over a commutative ring $`R` is dual to the
internal coproduct $`\delta` ({name}`TauCeti.SymmetricFunction.internalComul`) for the Hall inner
product:

$`\langle f * g, h\rangle = \langle f \otimes g, \delta h\rangle`,

the form on $`\Lambda_R \otimes \Lambda_R` being the tensor square of the Hall inner product. Since
$`\delta` carries the symmetric functions of degree $`n` to $`\Lambda^n \otimes \Lambda^n`, the
internal product of symmetric functions of different degrees is $`0`, and in degree $`n` it is a
product on $`\Lambda^n` ({forward}`TauCeti.stableInternalMul`). It is commutative, as $`\delta` is
cocommutative, associative, as $`\delta` is coassociative, and $`\omega (f * g) = (\omega f) * g`,
as $`(id \otimes \omega) \circ \delta = \delta \circ \omega`. Changing the coefficients commutes
with the internal product.

The *Kronecker coefficients* are the integers
$`g(\mu, \nu, \rho) = \langle s_{\mu} * s_{\nu}, s_{\rho}\rangle` for partitions of the same $`n`
({forward}`Nat.Partition.kroneckerCoeff`), the structure constants of the internal product in the
Schur basis. They are symmetric in their first two arguments and
$`g(\mu^t, \nu^t, \rho) = g(\mu, \nu, \rho)`. The results that rest on the orthogonality of the
power sums, among them the symmetry of $`\langle f * g, h\rangle` in its three arguments, the unit
$`h_n` and the values of the Kronecker coefficients, are in
{module -checked}`TauCeti.RepresentationTheory.Symmetric.Stable.Kronecker`.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.internalMul` over $`R`: the internal product $`f * g`, a
  bilinear map.
* {forward}`TauCeti.stableInternalMul` over $`R` in degree $`n`: the internal product on the
  symmetric functions of degree $`n`.
* {forward_lean}`Nat.Partition.kroneckerCoeff μ ν ρ`: the Kronecker coefficient
  $`\langle s_{\mu} * s_{\nu}, s_{\rho}\rangle`, an integer.

## Main results

* {forward}`TauCeti.SymmetricFunction.hallInner_internalMul`:
  $`\langle f * g, h\rangle = \langle f \otimes g, \delta h\rangle`, and
  {forward}`TauCeti.SymmetricFunction.eq_internalMul_iff`: this characterizes $`f * g`.
* {forward}`TauCeti.SymmetricFunction.internalMul_comm`: $`f * g = g * f`.
* {forward}`TauCeti.SymmetricFunction.internalMul_assoc`: $`(f * g) * h = f * (g * h)`.
* {forward}`TauCeti.SymmetricFunction.internalMul_of_of_of_ne`: the internal product of symmetric
  functions of different degrees is $`0`; {forward}`TauCeti.SymmetricFunction.of_stableInternalMul`:
  in degree $`n` it is the internal product on $`\Lambda^n`.
* {forward}`TauCeti.SymmetricFunction.omega_internalMul`: $`\omega (f * g) = (\omega f) * g`, and
  {forward}`TauCeti.SymmetricFunction.omega_internalMul_right`: $`\omega (f * g) = f * (\omega g)`.
* {forward}`TauCeti.SymmetricFunction.map_internalMul`: the internal product commutes with changing
  the coefficients.
* {forward}`TauCeti.SymmetricFunction.hallInner_internalMul_of_stableSchur`:
  $`\langle s_{\mu} * s_{\nu}, s_{\rho}\rangle = g(\mu, \nu, \rho)` over every commutative ring, and
  {forward}`TauCeti.SymmetricFunction.internalMul_of_stableSchur_of_stableSchur`:
  $`s_{\mu} * s_{\nu} = \sum_{\rho} g(\mu, \nu, \rho) s_{\rho}`.
* {forward}`Nat.Partition.kroneckerCoeff_comm`: $`g(\mu, \nu, \rho) = g(\nu, \mu, \rho)`;
  {forward}`Nat.Partition.kroneckerCoeff_conjugate_conjugate`:
  $`g(\mu^t, \nu^t, \rho) = g(\mu, \nu, \rho)`.

## Implementation notes

The internal product is defined on the Schur basis, with the structure constants
$`\langle s_{\mu} \otimes s_{\nu}, \delta s_{\rho}\rangle`, and characterized by the duality above.
Changing the coefficients commutes with the internal product because $`\delta` is computed by
evaluation at the products $`x_i y_j` of two alphabets, which commutes with changing coefficients,
and pairing with $`h_a \otimes h_b` reads off the coefficient of $`x^a y^b`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 7: the internal product (7.12) and the Kronecker coefficients; Example 7.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Exercise 2.9.4 and Remark 2.9.5.
-/

public section

open DirectSum TensorProduct

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- *$`\delta(f)` pairs only with tensors of its own degree*: pairing $`\delta(f)` for {lean}`f` of
degree {lean}`n` with a pure tensor of homogeneous symmetric functions of degrees {lean}`m` and
{lean}`k` gives $`0` unless $`m = k = n`. -/
theorem tmul_hallInner_internalComul_eq_zero {m k n : ℕ} (h : m ≠ n ∨ k ≠ n)
    (a : stableSymmetricSubmodule R m) (b : stableSymmetricSubmodule R k)
    (f : stableSymmetricSubmodule R n) :
    (hallInner R).tmul (hallInner R) (of _ m a ⊗ₜ of _ k b) (internalComul R (of _ n f)) = 0 := by
  obtain ⟨t, ht⟩ := internalComul_of_mem_range_map_lof n f
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul u v => rcases h with h | h <;> simp [lof_eq_of, h]
  | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

variable (R) in
/-- *The internal product* $`f * g` of symmetric functions, the bilinear map dual to the internal
coproduct $`\delta` for the Hall inner product:
$`\langle f * g, h\rangle = \langle f \otimes g, \delta h\rangle`
({forward}`TauCeti.SymmetricFunction.hallInner_internalMul`). On the Schur functions it is
$`s_{\mu} * s_{\nu} = \sum_{\rho} \langle s_{\mu} \otimes s_{\nu}, \delta s_{\rho}\rangle s_{\rho}`,
the sum over the partitions $`\rho` of the degree of $`\mu`. -/
noncomputable def internalMul :
    SymmetricFunction R →ₗ[R] SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  (schurBasis R).constr R fun μ => (schurBasis R).constr R fun ν =>
    ∑ ρ : μ.1.Partition, (hallInner R).tmul (hallInner R) (schurBasis R μ ⊗ₜ schurBasis R ν)
      (internalComul R (of _ μ.1 (stableSchur R ρ))) • of _ μ.1 (stableSchur R ρ)

/-- The internal product of two Schur functions, by definition. -/
private theorem internalMul_schurBasis (μ ν : Σ n : ℕ, n.Partition) :
    internalMul R (schurBasis R μ) (schurBasis R ν) =
      ∑ ρ : μ.1.Partition, (hallInner R).tmul (hallInner R) (schurBasis R μ ⊗ₜ schurBasis R ν)
        (internalComul R (of _ μ.1 (stableSchur R ρ))) • of _ μ.1 (stableSchur R ρ) := by
  rw [internalMul, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- *The internal product is dual to the internal coproduct*:
$`\langle f * g, h\rangle = \langle f \otimes g, \delta h\rangle`, the form on
$`\Lambda_R \otimes \Lambda_R` being the tensor square of the Hall inner product. -/
theorem hallInner_internalMul (x y z : SymmetricFunction R) :
    hallInner R (internalMul R x y) z =
      (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (internalComul R z) := by
  have h : (internalMul R).compr₂ (hallInner R) = (TensorProduct.mk R _ _).compr₂
      (((hallInner R).tmul (hallInner R)).compl₂ (internalComul R).toLinearMap) := by
    refine (schurBasis R).ext fun μ => (schurBasis R).ext fun ν => (schurBasis R).ext fun σ => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, internalMul_schurBasis]
    obtain ⟨n, μ⟩ := μ
    obtain ⟨k, σ⟩ := σ
    simp only [LinearMap.compl₂_apply, TensorProduct.mk_apply, AlgHom.toLinearMap_apply,
      schurBasis_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hallInner_of_left, smul_eq_mul]
    by_cases hnk : n = k
    · subst hnk
      simp [Finsupp.single_apply]
    · obtain ⟨m, ν⟩ := ν
      rw [of_eq_of_ne _ _ _ hnk]
      simp [tmul_hallInner_internalComul_eq_zero (Or.inl hnk)]
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ h x y) z

/-- *The internal product is characterized by its duality with the internal coproduct*: {lean}`w` is
$`f * g` exactly when $`\langle w, h\rangle = \langle f \otimes g, \delta h\rangle` for every $`h`.
-/
theorem eq_internalMul_iff {w x y : SymmetricFunction R} :
    w = internalMul R x y ↔
      ∀ z, hallInner R w z = (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (internalComul R z) := by
  refine ⟨fun h z => h ▸ hallInner_internalMul x y z, fun h => hallInner_injective ?_⟩
  exact LinearMap.ext fun z => by rw [h, hallInner_internalMul]

/-- *The internal product is commutative*: $`f * g = g * f`, since the internal coproduct is
cocommutative. -/
theorem internalMul_comm (x y : SymmetricFunction R) :
    internalMul R x y = internalMul R y x :=
  eq_internalMul_iff.2 fun z => by
    rw [hallInner_internalMul, ← tmul_hallInner_comm, comm_internalComul]

/-- Pairing $`(f * g) \otimes h` with a tensor {lean}`t` is pairing $`f \otimes (g \otimes h)` with
$`(\delta \otimes id) t`, reassociated. -/
private theorem tmul_hallInner_internalMul_tmul (x y z : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (internalMul R x y ⊗ₜ z) t =
      (hallInner R).tmul ((hallInner R).tmul (hallInner R)) (x ⊗ₜ (y ⊗ₜ z))
        (TensorProduct.assoc R _ _ _ ((internalComul R).toLinearMap.rTensor _ t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.BilinForm.tensorDistrib_tmul, hallInner_internalMul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply]
    generalize internalComul R a = s
    induction s using TensorProduct.inductionOn with
    | tmul u v => simp [mul_assoc]
    | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, smul_add, hs, hs']
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- Pairing $`f \otimes (g * h)` with a tensor {lean}`t` is pairing $`f \otimes (g \otimes h)` with
$`(id \otimes \delta) t`. -/
private theorem tmul_hallInner_tmul_internalMul (x y z : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ internalMul R y z) t =
      (hallInner R).tmul ((hallInner R).tmul (hallInner R)) (x ⊗ₜ (y ⊗ₜ z))
        ((internalComul R).toLinearMap.lTensor _ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [hallInner_internalMul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- *The internal product is associative*: $`(f * g) * h = f * (g * h)`, since the internal
coproduct is coassociative. -/
theorem internalMul_assoc (x y z : SymmetricFunction R) :
    internalMul R (internalMul R x y) z = internalMul R x (internalMul R y z) :=
  eq_internalMul_iff.2 fun w => by
    rw [hallInner_internalMul, tmul_hallInner_internalMul_tmul,
      assoc_rTensor_internalComul_internalComul, tmul_hallInner_tmul_internalMul]

/-- *The internal product of symmetric functions of different degrees is $`0`.* -/
@[simp]
theorem internalMul_of_of_of_ne {m n : ℕ} (h : m ≠ n) (f : stableSymmetricSubmodule R m)
    (g : stableSymmetricSubmodule R n) : internalMul R (of _ m f) (of _ n g) = 0 := by
  refine (eq_internalMul_iff.2 fun z => ?_).symm
  rw [map_zero, LinearMap.zero_apply]
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k c =>
    by_cases hk : m = k
    · subst hk
      exact (tmul_hallInner_internalComul_eq_zero (Or.inr (Ne.symm h)) f g c).symm
    · exact (tmul_hallInner_internalComul_eq_zero (Or.inl hk) f g c).symm
  | add z z' hz hz' => rw [map_add, map_add, ← hz, ← hz', add_zero]

/-- *The internal product of two symmetric functions of degree {lean}`n` has degree {lean}`n`*: its
components of every other degree vanish. -/
theorem internalMul_of_of_apply_of_ne {n k : ℕ} (h : k ≠ n) (f g : stableSymmetricSubmodule R n) :
    internalMul R (of _ n f) (of _ n g) k = 0 :=
  (stableSchurBasis R k).ext_elem fun ρ => by
    rw [← hallInner_of_stableSchur_right, hallInner_internalMul,
      tmul_hallInner_internalComul_eq_zero (Or.inl h.symm), map_zero, _root_.zero_apply]

/-- *$`\omega` passes into the second factor of the internal product*:
$`\omega (f * g) = f * \omega g`. -/
theorem omega_internalMul_right (x y : SymmetricFunction R) :
    omega R (internalMul R x y) = internalMul R x (omega R y) :=
  eq_internalMul_iff.2 fun z => by
    rw [hallInner_omega_left, hallInner_internalMul, ← map_omega_internalComul,
      tmul_hallInner_map_omega]

/-- *$`\omega` passes into the first factor of the internal product*:
$`\omega (f * g) = (\omega f) * g`. -/
theorem omega_internalMul (x y : SymmetricFunction R) :
    omega R (internalMul R x y) = internalMul R (omega R x) y := by
  rw [internalMul_comm, omega_internalMul_right, internalMul_comm]

/-- *The internal product is invariant under applying $`\omega` to both factors*:
$`(\omega f) * (\omega g) = f * g`. -/
@[simp]
theorem internalMul_omega_omega (x y : SymmetricFunction R) :
    internalMul R (omega R x) (omega R y) = internalMul R x y := by
  rw [← omega_internalMul, ← omega_internalMul_right, omega_omega]

/-! ### Changing the coefficients -/

/-- *Changing the coefficients commutes with pairing against the internal coproduct.* On the
products $`h_a \otimes h_b` the pairing reads off the coefficient of $`x^a y^b` in the evaluation of
a symmetric function at the products $`x_i y_j`, which commutes with changing the coefficients. -/
private theorem tmul_hallInner_map_internalComul {S : Type*} [CommRing S] (f : R →+* S)
    (x y z : SymmetricFunction R) :
    (hallInner S).tmul (hallInner S) (map f x ⊗ₜ map f y) (internalComul S (map f z)) =
      f ((hallInner R).tmul (hallInner R) (x ⊗ₜ y) (internalComul R z)) := by
  have hbasis (μ ν : Σ n : ℕ, n.Partition) :
      (hallInner S).tmul (hallInner S) (map f (hsymmPartBasis R μ) ⊗ₜ map f (hsymmPartBasis R ν))
          (internalComul S (map f z)) =
        f ((hallInner R).tmul (hallInner R) (hsymmPartBasis R μ ⊗ₜ hsymmPartBasis R ν)
          (internalComul R z)) := by
    simp only [hsymmPartBasis_eq_prod, map_prod, map_of, stableSymmetricMap_stableHsymm]
    rw [tmul_hallInner_prod_of_stableHsymm_tmul, tmul_hallInner_prod_of_stableHsymm_tmul,
      splitSpecialization_internalComul, splitSpecialization_internalComul, specialization_map,
      ← MvPolynomial.map_rename, ← MvPolynomial.coeff_map, MvPolynomial.map_aeval_eq_aeval_map_map]
    simp only [map_mul, MvPolynomial.map_X]
  induction (hsymmPartBasis R).mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, rfl⟩ := hx
    induction (hsymmPartBasis R).mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ν, rfl⟩ := hy
      exact hbasis μ ν
    | zero => simp
    | add y y' _ _ hy hy' => simp only [map_add, tmul_add, LinearMap.add_apply, hy, hy']
    | smul r y _ hy =>
      simp only [SymmetricFunction.map_smul, tmul_smul, map_smul, LinearMap.smul_apply, hy,
        smul_eq_mul, map_mul]
  | zero => simp
  | add x x' _ _ hx hx' => simp only [map_add, add_tmul, LinearMap.add_apply, hx, hx']
  | smul r x _ hx =>
    simp only [SymmetricFunction.map_smul, ← smul_tmul', map_smul, LinearMap.smul_apply, hx,
      smul_eq_mul, map_mul]

/-- *Changing the coefficients commutes with the internal product*:
$`f_*(x * y) = f_*(x) * f_*(y)` for a ring homomorphism {lean}`f : R →+* S`. -/
@[simp]
theorem map_internalMul {S : Type*} [CommRing S] (f : R →+* S) (x y : SymmetricFunction R) :
    map f (internalMul R x y) = internalMul S (map f x) (map f y) := by
  refine (schurBasis S).ext_elem fun μ => ?_
  rw [schurBasis_repr_apply, schurBasis_repr_apply, ← hallInner_of_stableSchur_right,
    ← hallInner_of_stableSchur_right, ← stableSymmetricMap_stableSchur f, ← map_of, hallInner_map,
    hallInner_internalMul, hallInner_internalMul, tmul_hallInner_map_internalComul]

end SymmetricFunction

open SymmetricFunction

variable (R : Type*) [CommRing R]

/-- *The internal product on the symmetric functions of degree {lean}`n`*, the bilinear product on
$`\Lambda^n` given by $`\langle f * g, h\rangle = \langle f \otimes g, \delta h\rangle`: the
component of degree {lean}`n` of the internal product of $`\Lambda_R`, which is the whole of it
({forward}`TauCeti.SymmetricFunction.of_stableInternalMul`). -/
noncomputable def stableInternalMul (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n →ₗ[R]
      stableSymmetricSubmodule R n :=
  ((internalMul R).compl₁₂ (lof R ℕ _ n) (lof R ℕ _ n)).compr₂ (component R ℕ _ n)

variable {R}

/-- *The internal product of two symmetric functions of degree {lean}`n` is their internal product
in $`\Lambda^n`.* -/
theorem SymmetricFunction.of_stableInternalMul {n : ℕ} (f g : stableSymmetricSubmodule R n) :
    of _ n (stableInternalMul R n f g) = internalMul R (of _ n f) (of _ n g) := by
  refine DFinsupp.ext fun k => ?_
  by_cases hk : k = n
  · subst hk
    simp [stableInternalMul, lof_eq_of, ← apply_eq_component]
  · rw [of_eq_of_ne _ _ _ hk, internalMul_of_of_apply_of_ne hk]

end TauCeti

/-! ### Kronecker coefficients -/

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction

/-- *The Kronecker coefficient* $`g(\mu, \nu, \rho) = \langle s_{\mu} * s_{\nu}, s_{\rho}\rangle` of
three partitions of {lean}`n`, the coefficient of $`s_{\rho}` in the internal product
$`s_{\mu} * s_{\nu}` over $`\mathbb{Z}`
({forward}`TauCeti.SymmetricFunction.internalMul_of_stableSchur_of_stableSchur`). It is symmetric in
its three arguments ({forward}`Nat.Partition.kroneckerCoeff_comm` and
{name (scope := "TauCeti.RepresentationTheory.Symmetric.Stable.Kronecker")}`Nat.Partition.kroneckerCoeff_rotate`).
-/
noncomputable def kroneckerCoeff {n : ℕ} (μ ν ρ : n.Partition) : ℤ :=
  hallInner ℤ (internalMul ℤ (of _ n (stableSchur ℤ μ)) (of _ n (stableSchur ℤ ν)))
    (of _ n (stableSchur ℤ ρ))

/-- The Kronecker coefficient is the pairing $`\langle s_{\mu} * s_{\nu}, s_{\rho}\rangle` over
$`\mathbb{Z}`, by definition. -/
theorem kroneckerCoeff_def {n : ℕ} (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ =
      hallInner ℤ (internalMul ℤ (of _ n (stableSchur ℤ μ)) (of _ n (stableSchur ℤ ν)))
        (of _ n (stableSchur ℤ ρ)) :=
  (rfl)

end Nat.Partition

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- *The Kronecker coefficients over every commutative ring*:
$`\langle s_{\mu} * s_{\nu}, s_{\rho}\rangle = g(\mu, \nu, \rho)`. -/
theorem hallInner_internalMul_of_stableSchur {n : ℕ} (μ ν ρ : n.Partition) :
    hallInner R (internalMul R (of _ n (stableSchur R μ)) (of _ n (stableSchur R ν)))
      (of _ n (stableSchur R ρ)) = μ.kroneckerCoeff ν ρ := by
  have hs (κ : n.Partition) : of _ n (stableSchur R κ) =
      map (Int.castRingHom R) (of _ n (stableSchur ℤ κ)) := by
    simp
  rw [hs, hs, hs, ← map_internalMul, hallInner_map, Nat.Partition.kroneckerCoeff_def, eq_intCast]

/-- *The Schur expansion of the internal product of two Schur functions*:
$`s_{\mu} * s_{\nu} = \sum_{\rho} g(\mu, \nu, \rho) s_{\rho}`. -/
theorem internalMul_of_stableSchur_of_stableSchur {n : ℕ} (μ ν : n.Partition) :
    internalMul R (of _ n (stableSchur R μ)) (of _ n (stableSchur R ν)) =
      ∑ ρ : n.Partition, (μ.kroneckerCoeff ν ρ : R) • of _ n (stableSchur R ρ) := by
  simpa only [schurBasis_apply, ← hallInner_internalMul, hallInner_internalMul_of_stableSchur]
    using internalMul_schurBasis (R := R) ⟨n, μ⟩ ⟨n, ν⟩

end SymmetricFunction

end TauCeti

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction

variable {n : ℕ}

/-- *The Kronecker coefficients are symmetric in their first two arguments*:
$`g(\mu, \nu, \rho) = g(\nu, \mu, \rho)`. -/
theorem kroneckerCoeff_comm (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ = ν.kroneckerCoeff μ ρ := by
  rw [kroneckerCoeff_def, kroneckerCoeff_def, internalMul_comm]

/-- *Transposing two arguments of a Kronecker coefficient does not change it*:
$`g(\mu^t, \nu^t, \rho) = g(\mu, \nu, \rho)`, since $`(\omega f) * (\omega g) = f * g`. -/
@[simp]
theorem kroneckerCoeff_conjugate_conjugate (μ ν ρ : n.Partition) :
    μ.conjugate.kroneckerCoeff ν.conjugate ρ = μ.kroneckerCoeff ν ρ := by
  rw [kroneckerCoeff_def, kroneckerCoeff_def, ← omega_of_stableSchur, ← omega_of_stableSchur,
    internalMul_omega_omega]

end Nat.Partition
