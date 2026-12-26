/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
import TauCeti.RingTheory.MvPolynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric functions as a self-dual Hopf algebra

The Hall inner product makes the Hopf algebra $`\Lambda_R` of symmetric functions self-dual: the
comultiplication is adjoint to the multiplication, the counit to the unit and the antipode to
itself, that is, $`\langle f g, h\rangle = \langle f \otimes g, \Delta h\rangle`,
$`\langle1, f\rangle = \varepsilon(f)` and $`\langle S f, g\rangle = \langle f, S g\rangle`. On
$`\Lambda_R \otimes \Lambda_R` the form is the tensor square
$`\langle a \otimes b, c \otimes d\rangle = \langle a, c\rangle \langle b, d\rangle` of the Hall
inner product, {name}`LinearMap.BilinForm.tmul`.

The proof reads both sides as coefficients. For an exponent vector $`a` on the alphabet
{forward_lean}`Fin d` put $`h_a = \prod_i h_{a_i}`, a product of complete homogeneous symmetric
functions. Pairing with $`h_a` reads off the coefficient of $`x^a` in the specialization to
{forward_lean}`Fin d` ({name}`TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm`), because
$`h_a` is the product $`h_{\mu}` over the partition $`\mu` of the exponents of $`a`, and the
$`h_{\mu}` are dual to the monomial symmetric functions. In the same way, pairing an element of
$`\Lambda_R \otimes \Lambda_R` with $`h_a \otimes h_b` reads off the coefficient of $`x^a y^b` in
its specialization to the two alphabets {forward_lean}`Fin d` and {forward_lean}`Fin e`. The
comultiplication splits the alphabet ({name}`TauCeti.SymmetricFunction.splitSpecialization_comul`).
So for the element $`\Delta x` this is the coefficient, in the specialization of $`x` to
{forward_lean}`Fin (d + e)`, of the monomial whose exponent vector is $`a` followed by $`b`, which
is $`\langle h_a h_b, x\rangle`. The $`h_a` contain the basis $`(h_{\mu})`, which gives the identity
for all $`f` and $`g`. The case of the empty alphabet is $`\langle1, x\rangle = \varepsilon(x)`.

The antipode is $`S f = (-1)^n \omega f` in degree $`n`
({name}`TauCeti.SymmetricFunction.antipode_of`), and $`\omega` is an isometry preserving degrees, so
$`S` is self-adjoint.

## Main results

* {forward}`TauCeti.SymmetricFunction.hallInner_one_left`,
  {forward}`TauCeti.SymmetricFunction.hallInner_one_right`:
  $`\langle1, x\rangle = \langle x, 1\rangle = \varepsilon(x)`.
* {forward}`TauCeti.SymmetricFunction.tmul_hallInner_prod_of_stableHsymm_tmul`: pairing with
  $`h_a \otimes h_b` reads off the coefficient of $`x^a y^b` in the split specialization.
* {forward}`TauCeti.SymmetricFunction.hallInner_mul`:
  $`\langle f g, h\rangle = \langle f \otimes g, \Delta h\rangle`.
* {forward}`TauCeti.SymmetricFunction.hallInner_antipode`:
  $`\langle S f, g\rangle = \langle f, S g\rangle`.
* {forward}`TauCeti.SymmetricFunction.tmul_hallInner_comm`,
  {forward}`TauCeti.SymmetricFunction.tmul_hallInner_map_omega`: the swap of the tensor factors and
  $`id \otimes \omega` are self-adjoint for the tensor square of the Hall inner product.
* {forward}`TauCeti.SymmetricFunction.tensorProduct_schurBasis_repr`: the coordinates of
  $`\Lambda_R \otimes \Lambda_R` in the basis $`(s_{\alpha} \otimes s_{\beta})` are the pairings
  with $`s_{\alpha} \otimes s_{\beta}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Example 25: the Hopf algebra $`\Lambda` is self-dual for the Hall inner product.
* D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_, Section 2.5: the self-duality of
  $`\Lambda` for the Hall inner product.
-/

public section

open DirectSum MvPolynomial TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

namespace SymmetricFunction

/-- *The unit is adjoint to the counit*: $`\langle1, x\rangle = \varepsilon(x)`. It is the
coefficient of the empty monomial in the specialization to the empty alphabet. -/
@[simp]
theorem hallInner_one_left (x : SymmetricFunction R) :
    hallInner R 1 x = Coalgebra.counit (R := R) x := by
  have h := hallInner_prod_of_stableHsymm (0 : Fin 0 →₀ ℕ) x
  rw [Finset.univ_eq_empty, Finset.prod_empty] at h
  rw [h, ← C_counit, coeff_zero_C]

/-- *The unit is adjoint to the counit*, on the right: $`\langle x, 1\rangle = \varepsilon(x)`. -/
@[simp]
theorem hallInner_one_right (x : SymmetricFunction R) :
    hallInner R x 1 = Coalgebra.counit (R := R) x := by
  rw [hallInner_comm, hallInner_one_left]

/-- *Pairing with $`h_a \otimes h_b` reads off a coefficient of the split specialization*: for
exponent vectors {lean}`a` on {lean}`Fin d` and {lean}`b` on {lean}`Fin e`, the pairing of
$`\prod_i h_{a_i} \otimes \prod_j h_{b_j}` with an element of $`\Lambda_R \otimes \Lambda_R` is the
coefficient of $`x^a y^b` in its specialization to the alphabets {lean}`Fin d` and {lean}`Fin e`. -/
theorem tmul_hallInner_prod_of_stableHsymm_tmul {d e : ℕ} (a : Fin d →₀ ℕ) (b : Fin e →₀ ℕ)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R)
        ((∏ i, of _ (a i) (stableHsymm R (a i))) ⊗ₜ ∏ j, of _ (b j) (stableHsymm R (b j))) t =
      (splitSpecialization R d e t).coeff (a.sumElim b) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp [hallInner_prod_of_stableHsymm, coeff_sumElim_rename_inl_mul_rename_inr, mul_comm]
  | add t t' ht ht' =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, ht, ht']

/-- $`\langle h_a h_b, x\rangle = \langle h_a \otimes h_b, \Delta x\rangle`: both sides are the
coefficient of {lean}`x` at the concatenation of {lean}`a` and {lean}`b`. -/
private theorem hallInner_prod_mul_prod {d e : ℕ} (a : Fin d →₀ ℕ) (b : Fin e →₀ ℕ)
    (x : SymmetricFunction R) :
    hallInner R ((∏ i, of _ (a i) (stableHsymm R (a i))) *
        ∏ j, (of _ (b j) (stableHsymm R (b j)) : SymmetricFunction R)) x =
      (hallInner R).tmul (hallInner R)
        ((∏ i, of _ (a i) (stableHsymm R (a i))) ⊗ₜ ∏ j, of _ (b j) (stableHsymm R (b j)))
        (Coalgebra.comul x) := by
  -- the concatenation of `a` and `b`, on the alphabet `Fin (d + e)`
  set c : Fin (d + e) →₀ ℕ := (a.sumElim b).mapDomain finSumFinEquiv
  have hc : a.sumElim b = c.mapDomain finSumFinEquiv.symm := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  have hprod (g : ℕ → SymmetricFunction R) : ∏ i, g (c i) = (∏ i, g (a i)) * ∏ j, g (b j) := by
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    simp only [c, Finsupp.mapDomain_apply_of_injective finSumFinEquiv.injective,
      Finsupp.sumElim_inl, Finsupp.sumElim_inr]
  rw [tmul_hallInner_prod_of_stableHsymm_tmul, splitSpecialization_comul, hc,
    coeff_rename_mapDomain _ finSumFinEquiv.symm.injective, ← hallInner_prod_of_stableHsymm]
  exact congrArg (hallInner R · x) (hprod fun k => of _ k (stableHsymm R k)).symm

/-- *The comultiplication is adjoint to the multiplication*:
$`\langle f g, h\rangle = \langle f \otimes g, \Delta h\rangle`, the form on
$`\Lambda_R \otimes \Lambda_R` being the tensor square of the Hall inner product. -/
theorem hallInner_mul (f g x : SymmetricFunction R) :
    hallInner R (f * g) x =
      (hallInner R).tmul (hallInner R) (f ⊗ₜ g) (Coalgebra.comul x) := by
  have h : (LinearMap.mul R (SymmetricFunction R)).compr₂ ((hallInner R).flip x) =
      (TensorProduct.mk R _ _).compr₂
        (((hallInner R).tmul (hallInner R)).flip (Coalgebra.comul x)) :=
    LinearMap.ext_basis (hsymmPartBasis R) (hsymmPartBasis R) fun μ ν => by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
        TensorProduct.mk_apply, hsymmPartBasis_eq_prod]
      exact hallInner_prod_mul_prod _ _ x
  exact LinearMap.congr_fun₂ h f g

/-- *The antipode is self-adjoint*: $`\langle S f, g\rangle = \langle f, S g\rangle`. In degree $`n`
the antipode is $`(-1)^n \omega`, and $`\omega` is an isometric involution preserving degrees. -/
theorem hallInner_antipode (x y : SymmetricFunction R) :
    hallInner R (HopfAlgebraStruct.antipode R x) y =
      hallInner R x (HopfAlgebraStruct.antipode R y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | of m f =>
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
  | of k g =>
  simp only [antipode_of, omega_of, map_smul, LinearMap.smul_apply]
  by_cases h : m = k
  · subst h
    rw [hallInner_of_of, hallInner_of_of, ← stableHallInner_stableOmega (f := stableOmega R m f),
      stableOmega_stableOmega]
  · simp [h]

/-- *Swapping the tensor factors is self-adjoint for the tensor square of the Hall inner product*:
swapping the factors of an element of $`\Lambda_R \otimes \Lambda_R` swaps the factors of the pure
tensors it is paired with. -/
theorem tmul_hallInner_comm (x y : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ y) (Algebra.TensorProduct.comm R _ _ t) =
      (hallInner R).tmul (hallInner R) (y ⊗ₜ x) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [mul_comm]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- *$`id \otimes \omega` is self-adjoint for the tensor square of the Hall inner product*: applying
it to an element of $`\Lambda_R \otimes \Lambda_R` applies $`\omega` to the second factor of the
pure tensors it is paired with. -/
theorem tmul_hallInner_map_omega (x y : SymmetricFunction R)
    (t : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    (hallInner R).tmul (hallInner R) (x ⊗ₜ y)
        (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom t) =
      (hallInner R).tmul (hallInner R) (x ⊗ₜ omega R y) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [hallInner_omega_left]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- *The coordinates in the basis of tensor products of Schur functions are pairings*: the
coordinate of an element of $`\Lambda_R \otimes \Lambda_R` at $`s_{\alpha} \otimes s_{\beta}` is its
pairing with $`s_{\alpha} \otimes s_{\beta}` for the tensor square of the Hall inner product. -/
theorem tensorProduct_schurBasis_repr (t : SymmetricFunction R ⊗[R] SymmetricFunction R)
    (α β : Σ n : ℕ, n.Partition) :
    ((schurBasis R).tensorProduct (schurBasis R)).repr t (α, β) =
      (hallInner R).tmul (hallInner R) (schurBasis R α ⊗ₜ schurBasis R β) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, LinearMap.BilinForm.tensorDistrib_tmul,
      hallInner_def, Module.Basis.toDual_apply_right, Module.Basis.toDual_apply_right, smul_eq_mul,
      mul_comm]
  | add s t hs ht => rw [map_add, map_add, _root_.add_apply, hs, ht]

end SymmetricFunction

end TauCeti
