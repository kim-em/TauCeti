/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradient of a symmetric tensor as a polynomial on the dual module

Let $`M` be a module over a commutative semiring $`R`. Every element $`p` in
{name}`SymmetricAlgebra` $`R` $`M` defines a polynomial function on the dual module
{name}`Module.Dual` $`R` $`M` via $`\xi \mapsto \operatorname{lift}(\xi)(p)`, using
{name}`SymmetricAlgebra.lift`. Pulling back the $`R`-module structure on $`M` along
{name}`SymmetricAlgebra.lift` $`\xi` equips $`M` with a {name}`SymmetricAlgebra` $`R`
$`M`-module structure, and extending the identity {name}`LinearMap.id` of $`M`, as an $`R`-linear
map, via {name}`SymmetricAlgebra.mkDerivation` produces a derivation
$`\operatorname{SymmetricAlgebra}(R, M) \to M`, giving the *gradient*
$`\operatorname{gradient}(\xi, p)`, bundled as the $`R`-linear map
{forward}`SymmetricAlgebra.gradient` $`\xi` from $`\operatorname{SymmetricAlgebra}(R, M)` to $`M`.

From the derivation structure follow $`R`-linearity in $`p`, vanishing on scalars,
$`\operatorname{gradient}(\xi, \iota(R, M, x)) = x` on generators, the Leibniz product rule, and the
power rule. Pairing $`\operatorname{gradient}(\xi, p)` with any linear form $`\eta` in
{name}`Module.Dual` $`R` $`M` recovers the directional derivative
$`\operatorname{lift}(\xi)(\operatorname{pderiv}(\eta, p))`. In the coordinates of a finite basis
$`b`, $`\operatorname{gradient}(\xi, p)` agrees with the partial-derivative coordinate sum
$`\sum_i (\partial_i P)(\xi(b_1), \ldots, \xi(b_n)) \bullet b_i`
({forward}`SymmetricAlgebra.gradient_eq_sum`).

## Main definitions

* {forward}`SymmetricAlgebra.gradient`: the gradient at $`\xi` in {name}`Module.Dual` $`R` $`M`,
  bundled as an $`R`-linear map from $`\operatorname{SymmetricAlgebra}(R, M)` to $`M`;
  $`\operatorname{gradient}(\xi, p)` is the gradient vector in $`M` of $`p` in
  {name}`SymmetricAlgebra` $`R` $`M` at $`\xi`.

## Main results

* {forward}`SymmetricAlgebra.apply_gradient`: for every $`\eta` in {name}`Module.Dual` $`R` $`M`,
  $`\eta(\operatorname{gradient}(\xi, p)) = \operatorname{lift}(\xi)(\operatorname{pderiv}(\eta, p))`.
* {forward}`SymmetricAlgebra.apply_gradient_self_of_mem_homogeneousSubmodule`: Euler's identity
  $`\xi(\operatorname{gradient}(\xi, p)) = n \bullet \operatorname{lift}(\xi)(p)` for homogeneous
  $`p` of degree $`n`.
* {forward}`SymmetricAlgebra.gradient_eq_sum`: coordinate expansion of
  $`\operatorname{gradient}(\xi, p)` in a finite basis.
* {forward}`SymmetricAlgebra.gradient_ι`, {forward}`SymmetricAlgebra.gradient_algebraMap`,
  {forward}`SymmetricAlgebra.gradient_mul`, {forward}`SymmetricAlgebra.gradient_pow`: generator,
  scalar, product, and power rules.
* {forward}`SymmetricAlgebra.gradient_map`: naturality of gradients along linear maps.

## References

* N. Bourbaki, _Algebra_, Chapters 1–3, Springer (1989), Chapter III, §6 (symmetric algebras and
  polynomial functions on the dual).
* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Springer
  (1999), §10.1 (functional derivatives of polynomial functions on $`\mathfrak{g}^*`).
-/

public section

namespace SymmetricAlgebra

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private noncomputable abbrev gradientModule (ξ : Module.Dual R M) :
    Module (SymmetricAlgebra R M) M :=
  Module.compHom M (lift ξ).toRingHom

private theorem gradientScalarTower (ξ : Module.Dual R M) :
    letI := gradientModule ξ
    IsScalarTower R (SymmetricAlgebra R M) M :=
  letI := gradientModule ξ
  IsScalarTower.of_algebraMap_smul fun r m ↦ by
    simp [MulAction.compHom_smul_def, (lift ξ).commutes]

private noncomputable def gradientDerivation (ξ : Module.Dual R M) :
    letI := gradientModule ξ
    Derivation R (SymmetricAlgebra R M) M :=
  letI := gradientModule ξ
  letI := gradientScalarTower ξ
  mkDerivation (LinearMap.id : M →ₗ[R] M)

/-- The gradient at $`\xi \in M^*` of symmetric tensors read as polynomial functions on $`M^*`,
bundled as an {lean}`R`-linear map {lean}`SymmetricAlgebra R M →ₗ[R] M`: the unique
{lean}`R`-derivation {lean}`SymmetricAlgebra R M → M` (with {lean}`SymmetricAlgebra R M` acting on
{lean}`M` via {lean}`SymmetricAlgebra.lift ξ`) sending each generator $`\iota R M x` to $`x`. -/
noncomputable def gradient (ξ : Module.Dual R M) : SymmetricAlgebra R M →ₗ[R] M :=
  letI := gradientModule ξ
  (gradientDerivation ξ).toLinearMap

/-- Every scalar in {lean}`SymmetricAlgebra R M` has zero gradient. -/
@[simp]
theorem gradient_algebraMap (r : R) (ξ : Module.Dual R M) :
    gradient ξ (algebraMap R (SymmetricAlgebra R M) r) = 0 :=
  letI := gradientModule ξ
  Derivation.map_algebraMap (gradientDerivation ξ) r

@[simp]
theorem gradient_one (ξ : Module.Dual R M) :
    gradient ξ (1 : SymmetricAlgebra R M) = 0 :=
  letI := gradientModule ξ
  (gradientDerivation ξ).map_one_eq_zero

@[simp]
theorem gradient_natCast (n : ℕ) (ξ : Module.Dual R M) :
    gradient ξ (n : SymmetricAlgebra R M) = 0 := by
  simpa using gradient_algebraMap (R := R) (M := M) (n : R) ξ

@[simp]
theorem gradient_ofNat (n : ℕ) [n.AtLeastTwo] (ξ : Module.Dual R M) :
    gradient ξ (ofNat(n) : SymmetricAlgebra R M) = 0 :=
  gradient_natCast n ξ

/-- The gradient of a symmetric generator $`\iota x` is {lean}`x` at every {lean}`ξ`. -/
@[simp]
theorem gradient_ι (x : M) (ξ : Module.Dual R M) :
    gradient ξ (ι R M x) = x :=
  letI := gradientModule ξ
  letI := gradientScalarTower ξ
  mkDerivation_ι (LinearMap.id : M →ₗ[R] M) x

/-- *Product rule for {name}`gradient`.* -/
@[simp]
theorem gradient_mul (p q : SymmetricAlgebra R M) (ξ : Module.Dual R M) :
    gradient ξ (p * q) = lift ξ p • gradient ξ q + lift ξ q • gradient ξ p :=
  letI := gradientModule ξ
  (gradientDerivation ξ).leibniz p q

/-- *Power rule for {name}`gradient`.* -/
@[simp]
theorem gradient_pow (p : SymmetricAlgebra R M) (n : ℕ) (ξ : Module.Dual R M) :
    gradient ξ (p ^ n) = (n • lift ξ p ^ (n - 1)) • gradient ξ p := by
  let := gradientModule ξ
  have h : gradient ξ (p ^ n) = n • (lift ξ (p ^ (n - 1)) • gradient ξ p) :=
    (gradientDerivation ξ).leibniz_pow p n
  rw [h, map_pow, ← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_eq_mul]

/-- *Coordinate-free pairing formula.* Every linear form {lean}`η : Module.Dual R M` pairs with
{lean}`gradient ξ p` to give the directional derivative {lean}`SymmetricAlgebra.pderiv η p`
evaluated at {lean}`ξ`. -/
theorem apply_gradient (p : SymmetricAlgebra R M) (ξ η : Module.Dual R M) :
    η (gradient ξ p) = lift ξ (pderiv η p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp
  | mul a b ha hb => simp [Derivation.leibniz, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- *Euler's homogeneous identity for {name}`gradient`.* Pairing the gradient at {lean}`ξ` of a
homogeneous symmetric tensor of degree {lean}`n` with {lean}`ξ` itself recovers
{lean}`n • SymmetricAlgebra.lift ξ p`. -/
theorem apply_gradient_self_of_mem_homogeneousSubmodule
    {n : ℕ} {p : SymmetricAlgebra R M}
    (hp : p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) (ξ : Module.Dual R M) :
    ξ (gradient ξ p) = n • lift ξ p := by
  simpa [nsmul_eq_mul] using
    (ξ.comp (gradient ξ)).apply_eq_mul_of_mem_homogeneousSubmodule (lift ξ)
      (by simp) (fun a b ↦ by simp [smul_eq_mul]) (c := 1) (fun x ↦ by simp) hp

/-- *Naturality (chain rule) of {name}`gradient` along a linear map.* -/
theorem gradient_map {N : Type*} [AddCommMonoid N] [Module R N] (g : M →ₗ[R] N)
    (p : SymmetricAlgebra R M) (ξ : Module.Dual R N) :
    gradient ξ (map R g p) = g (gradient (ξ ∘ₗ g) p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The {lean}`i`-th coordinate of {lean}`gradient ξ p` is the partial derivative along
{lean}`b.coord i` evaluated at {lean}`ξ`. -/
@[simp]
theorem _root_.Module.Basis.repr_gradient {ι : Type*} (b : Module.Basis ι R M)
    (p : SymmetricAlgebra R M) (ξ : Module.Dual R M) (i : ι) :
    b.repr (gradient ξ p) i = lift ξ (pderiv (b.coord i) p) :=
  apply_gradient p ξ (b.coord i)

/-- *Coordinate expansion of {name}`gradient`.* In a finite basis {lean}`b`, {lean}`gradient ξ p` is
the partial-derivative sum $`\sum_i (\partial_i P)(\xi(b_1), \ldots, \xi(b_n)) \bullet b_i`. -/
theorem gradient_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (p : SymmetricAlgebra R M) (ξ : Module.Dual R M) :
    gradient ξ p =
      ∑ i, MvPolynomial.eval (fun j ↦ ξ (b j))
          (MvPolynomial.pderiv i (equivMvPolynomial b p)) • b i := by
  classical
  refine b.ext_elem fun i ↦ ?_
  simp [← equivMvPolynomial_pderiv_coord, ← b.lift_apply_eq_eval_equivMvPolynomial,
    Finsupp.single_apply]

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

@[simp]
theorem gradient_intCast (z : ℤ) (ξ : Module.Dual R M) :
    gradient ξ (z : SymmetricAlgebra R M) = 0 := by
  simpa using gradient_algebraMap (R := R) (M := M) (z : R) ξ

end CommRing

end SymmetricAlgebra
