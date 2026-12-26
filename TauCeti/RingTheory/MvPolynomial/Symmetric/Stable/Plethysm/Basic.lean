/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Special
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import Mathlib.RingTheory.MvPolynomial.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Plethysm of symmetric functions into λ-rings

Let $`R` be a commutative ring and $`B` a commutative $`R`-algebra with a pre-λ structure
$`\Lambda`. The *plethysm* $`f[g]` of a symmetric function $`f \in \Lambda_R` with an element
$`g \in B` is the value at $`g` of the specialization (an $`R`-algebra homomorphism from
$`\Lambda_R` to $`B`) sending the elementary symmetric function $`e_n` to $`\lambda^n(g)`. For
$`R = \mathbb{Z}` this is the ring homomorphism $`ev_g : \Lambda_{\mathbb{Z}} \to B` with
$`ev_g(e_1) = g` and $`ev_g(e_n) = \lambda^n(g)`, the evaluation that the universal property of
$`\Lambda_{\mathbb{Z}}` among special λ-rings singles out. For general $`R` the coefficients of $`f`
pass through the bracket: $`f \mapsto f[g]` is the $`R`-linear extension of $`ev_g`. On the
generators,

$`e_n[g] = \lambda^n(g)`, $`h_n[g] = (-1)^n \lambda^n(-g)`, $`p_n[g] = \psi^n(g)` for $`n \ne 0`,

where $`\psi^n` is the Adams operation of $`\Lambda`. The plethysm is natural under morphisms of
pre-λ structures that are $`R`-linear, in particular under all morphisms when $`R = \mathbb{Z}`.

Since the total operation $`\lambda_t` turns sums into products, $`g \mapsto (f \mapsto f[g])` is a
homomorphism from the additive group of $`B` to the convolution group of specializations the
$`R`-algebra homomorphisms from $`\Lambda_R` to $`B` with the convolution product
({name}`WithConv`). Written with the comultiplication $`\Delta f = \sum f_1 \otimes f_2`, the counit
$`\varepsilon` and the antipode $`S` of $`\Lambda_R`, this says

$`f[g + h] = \sum f_1[g] f_2[h]`, $`f[0] = \varepsilon(f)`, $`f[-g] = (S f)[g]`.

A line element $`l` of $`B`, one with $`\lambda^n(l) = 0` for $`n \ge 2`, behaves as a single
variable: $`f[l]` is the value of $`f` at $`l`, and more generally $`f[l_0 + \cdots + l_{d-1}]` is
the evaluation of $`f` at the family $`(l_0, \ldots, l_{d-1})` of line elements. For example, in
$`\mathbb{Z}` with the binomial structure, where $`1` is a line element, $`f[d]` for a natural
number $`d` is the value of $`f` at $`d` variables equal to $`1`.

None of this needs the pre-λ structure to be special. Specialness enters with the scaling rule
$`f[t g] = t^n f[g]` for $`f` of degree $`n` and a line element $`t`: in a special λ-ring
$`\lambda^r(t g) = t^r \lambda^r(g)`, and $`f` is a polynomial of weighted degree $`n` in the
$`e_r`.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.plethysm`, applied to $`R`, $`\Lambda` and $`g`: the
  plethysm $`f \mapsto f[g]`, as a specialization (an $`R`-algebra homomorphism from $`\Lambda_R`
  to $`B`).

## Main results

* {forward}`TauCeti.SymmetricFunction.plethysm_of_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.plethysm_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.plethysm_of_stablePsum`: $`e_n[g] = \lambda^n(g)`,
  $`h_n[g] = (-1)^n \lambda^n(-g)` and $`p_n[g] = \psi^n(g)`.
* {forward}`TauCeti.SymmetricFunction.plethysm_map_algebraMap`: the coefficients of the outer
  function pass through the bracket.
* {forward}`TauCeti.PreLambdaHom.map_plethysm`, {forward}`TauCeti.PreLambdaHom.map_plethysm_int`:
  naturality.
* {forward}`TauCeti.SymmetricFunction.toConv_plethysm_add`,
  {forward}`TauCeti.SymmetricFunction.plethysm_zero_apply`,
  {forward}`TauCeti.SymmetricFunction.plethysm_neg_apply`: $`f[g + h] = \sum f_1[g] f_2[h]`,
  $`f[0] = \varepsilon(f)` and $`f[-g] = (S f)[g]`; in particular
  {forward}`TauCeti.SymmetricFunction.plethysm_add_of_stableHsymm`,
  $`h_n[g + h] = \Sigma_{i + j = n} h_i[g] h_j[h]`.
* {forward}`TauCeti.SymmetricFunction.toConv_plethysm_sum`: plethysm turns finite sums into
  convolution products.
* {forward}`TauCeti.SymmetricFunction.plethysm_sum_of_isLine`: plethysm with a sum of line elements
  is the evaluation at those elements;
  {forward}`TauCeti.SymmetricFunction.plethysm_sum_of_stableHsymm_of_isLine` computes
  $`h_n[\sum_i l_i]` for a family of line elements indexed by any finite type.
* {forward}`TauCeti.SymmetricFunction.plethysm_mul_of_isLine`: $`f[t g] = t^n f[g]` for $`f` of
  degree $`n` and a line element $`t` of a special λ-ring, in particular
  {forward}`TauCeti.SymmetricFunction.plethysm_mul_of_stablePsum_of_isLine`,
  $`p_n[t g] = t^n p_n[g]`.
* {forward}`TauCeti.SymmetricFunction.plethysm_zsmul_of_stablePsum`: $`p_n[c g] = c p_n[g]` for an
  integer $`c`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
* D. Knutson, _λ-rings and the representation theory of the symmetric group_, Chapter I.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

open Finset MvPolynomial WithConv

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
  {Λ : PreLambdaStructure B}

variable (R Λ) in
/-- *The plethysm* $`f \mapsto f[g]` of the symmetric functions over {lean}`R` with an element
{lean}`g` of an {lean}`R`-algebra {lean}`B` with a pre-λ structure {lean}`Λ`: the specialization
sending $`e_n` to $`\lambda^n(g)`. -/
noncomputable def plethysm (g : B) : SymmetricFunction R →ₐ[R] B :=
  liftEsymm R fun r => Λ.lambda (r + 1) g

/-- *The plethysm of $`e_n` is the λ-operation*: $`e_n[g] = \lambda^n(g)`. -/
@[simp]
theorem plethysm_of_stableEsymm (g : B) (n : ℕ) :
    plethysm R Λ g (DirectSum.of _ n (stableEsymm R n)) = Λ.lambda n g := by
  cases n with
  | zero => rw [of_stableEsymm_zero, map_one, Λ.lambda_zero]
  | succ n => exact liftEsymm_apply_of_stableEsymm _ n

/-- The plethysm of a polynomial in the elementary symmetric functions is the same polynomial in
the λ-operations. -/
@[simp]
theorem plethysm_esymmAlgHom (g : B) (p : MvPolynomial ℕ R) :
    plethysm R Λ g (esymmAlgHom R p) = aeval (fun r => Λ.lambda (r + 1) g) p := by
  have h : (plethysm R Λ g).comp (esymmAlgHom R) = aeval fun r => Λ.lambda (r + 1) g :=
    MvPolynomial.algHom_ext fun r => by simp
  exact DFunLike.congr_fun h p

/-- *The coefficients of the outer function pass through the bracket*: for a tower
$`R \to R' \to B`, the plethysm over {lean}`R'` of a symmetric function with coefficients from
{lean}`R` is its plethysm over {lean}`R`. -/
@[simp]
theorem plethysm_map_algebraMap {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' B]
    [IsScalarTower R R' B] (g : B) (x : SymmetricFunction R) :
    plethysm R' Λ g (map (algebraMap R R') x) = plethysm R Λ g x := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective R x
  rw [map_esymmAlgHom, plethysm_esymmAlgHom, plethysm_esymmAlgHom, aeval_map_algebraMap]

/-- *The plethysm of $`p_n` is the Adams operation*: $`p_n[g] = \psi^n(g)` for $`n \ne 0`. -/
@[simp]
theorem plethysm_of_stablePsum (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) = Λ.adams n g := by
  -- `pₙ` is the universal Adams polynomial in the `eᵢ`, over `ℤ` and hence over `R`
  have h : plethysm ℤ Λ g (DirectSum.of _ n (stablePsum ℤ hn)) = Λ.adams n g := by
    rw [← esymmAlgHom_lambdaAdamsPoly hn, plethysm_esymmAlgHom, Λ.adams_eq_aeval_lambdaAdamsPoly]
  rw [← h, ← plethysm_map_algebraMap (R := ℤ) (R' := R), map_of, stableSymmetricMap_stablePsum]

/-! ### Naturality -/

/-- *The plethysm is natural* under morphisms of pre-λ structures that are {lean}`R`-linear. -/
theorem _root_.TauCeti.PreLambdaHom.map_plethysm {B' : Type*} [CommRing B'] [Algebra R B']
    {Λ' : PreLambdaStructure B'} (φ : PreLambdaHom Λ Λ')
    (hφ : ∀ r : R, φ (algebraMap R B r) = algebraMap R B' r) (g : B) (x : SymmetricFunction R) :
    φ (plethysm R Λ g x) = plethysm R Λ' (φ g) x := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective R x
  let φ' : B →ₐ[R] B' := { φ.toRingHom with commutes' := hφ }
  have hcoe : ⇑φ' = φ := by rw [AlgHom.coe_mk, φ.coe_toRingHom]
  rw [plethysm_esymmAlgHom, plethysm_esymmAlgHom, ← hcoe, comp_aeval_apply]
  simp only [hcoe, φ.map_lambda]

/-- *The evaluation $`ev_g : \Lambda_{\mathbb{Z}} \to B` is natural* under every morphism of pre-λ
structures. -/
theorem _root_.TauCeti.PreLambdaHom.map_plethysm_int {B' : Type*} [CommRing B']
    {Λ' : PreLambdaStructure B'} (φ : PreLambdaHom Λ Λ') (g : B) (x : SymmetricFunction ℤ) :
    φ (plethysm ℤ Λ g x) = plethysm ℤ Λ' (φ g) x :=
  φ.map_plethysm (fun r => by rw [eq_intCast, eq_intCast, map_intCast]) g x

/-! ### Plethysm with sums, zero and negatives -/

/-- *Plethysm turns sums into convolution products*: $`f[g + h] = \sum f_1[g] f_2[h]` for
$`\Delta f = \sum f_1 \otimes f_2`. -/
theorem toConv_plethysm_add (g h : B) :
    toConv (plethysm R Λ (g + h)) = toConv (plethysm R Λ g) * toConv (plethysm R Λ h) := by
  refine WithConv.ext <| algHom_ext fun r => ?_
  rw [ofConv_toConv, plethysm_of_stableEsymm, Λ.lambda_add, convMul_apply_of_stableEsymm]
  simp only [plethysm_of_stableEsymm]

/-- *The plethysm of $`h_n` with a sum*: $`h_n[g + h] = \Sigma_{i + j = n} h_i[g] h_j[h]`. -/
theorem plethysm_add_of_stableHsymm (g h : B) (n : ℕ) :
    plethysm R Λ (g + h) (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ antidiagonal n, plethysm R Λ g (DirectSum.of _ p.1 (stableHsymm R p.1)) *
        plethysm R Λ h (DirectSum.of _ p.2 (stableHsymm R p.2)) := by
  rw [← ofConv_toConv (plethysm R Λ (g + h)), toConv_plethysm_add, convMul_apply_of_stableHsymm]

/-- The plethysm with $`0` is the identity of the convolution group. -/
@[simp]
theorem toConv_plethysm_zero : toConv (plethysm R Λ 0) = 1 := by
  have h := toConv_plethysm_add (R := R) (Λ := Λ) 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- *Plethysm turns finite sums into convolution products*. -/
theorem toConv_plethysm_sum {ι : Type*} (s : Finset ι) (g : ι → B) :
    toConv (plethysm R Λ (∑ i ∈ s, g i)) = ∏ i ∈ s, toConv (plethysm R Λ (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, toConv_plethysm_zero, prod_empty]
  | insert i s hi ih => rw [sum_insert hi, toConv_plethysm_add, ih, prod_insert hi]

/-- *The plethysm with $`0` is the counit*: $`f[0] = \varepsilon(f)`. -/
@[simp]
theorem plethysm_zero_apply (x : SymmetricFunction R) :
    plethysm R Λ 0 x = algebraMap R B (Coalgebra.counit x) := by
  rw [← ofConv_toConv (plethysm R Λ 0), toConv_plethysm_zero, AlgHom.convOne_apply]

/-- The plethysm with $`-g` is the convolution inverse of the plethysm with {lean}`g`. -/
@[simp]
theorem toConv_plethysm_neg (g : B) :
    toConv (plethysm R Λ (-g)) = (toConv (plethysm R Λ g))⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← toConv_plethysm_add, neg_add_cancel, toConv_plethysm_zero]

/-- *The plethysm with $`-g` is the plethysm with {lean}`g` after the antipode*:
$`f[-g] = (S f)[g]`.
-/
theorem plethysm_neg_apply (g : B) (x : SymmetricFunction R) :
    plethysm R Λ (-g) x = plethysm R Λ g (HopfAlgebra.antipode R x) := by
  rw [← ofConv_toConv (plethysm R Λ (-g)), toConv_plethysm_neg, WithConv.algHom_inv_apply,
    ofConv_toConv]

/-- *The plethysm of $`h_n`*: $`h_n[g] = (-1)^n \lambda^n(-g)`. -/
@[simp]
theorem plethysm_of_stableHsymm (g : B) (n : ℕ) :
    plethysm R Λ g (DirectSum.of _ n (stableHsymm R n)) = (-1) ^ n * Λ.lambda n (-g) := by
  have h := convInv_apply_of_stableEsymm (toConv (plethysm R Λ g)) n
  rw [← toConv_plethysm_neg] at h
  simp only [plethysm_of_stableEsymm, Algebra.smul_def, map_pow, map_neg, map_one] at h
  simp [h, ← mul_assoc, ← mul_pow]

/-! ### Line elements -/

/-- *Plethysm with a line element is evaluation at one variable*: $`f[l] = f(l)`. -/
theorem plethysm_of_isLine {l : B} (hl : Λ.IsLine l) : plethysm R Λ l = eval R ![l] := by
  refine algHom_ext fun r => ?_
  rw [plethysm_of_stableEsymm]
  rcases r with _ | r
  · simp [esymm_one]
  · rw [hl.lambda_eq_zero (by omega), eval_of_stableEsymm_of_lt _ (by omega)]

/-- *Plethysm with a sum of line elements is evaluation*: $`f[l_0 + \cdots + l_{d-1}]` is the value
of $`f` at $`(l_0, \ldots, l_{d-1})`. -/
theorem plethysm_sum_of_isLine {d : ℕ} (l : Fin d → B) (hl : ∀ i, Λ.IsLine (l i)) :
    plethysm R Λ (∑ i, l i) = eval R l :=
  toConv_injective <| by
    rw [toConv_eval_eq_prod, toConv_plethysm_sum]
    exact prod_congr rfl fun i _ => by rw [plethysm_of_isLine (hl i)]

/-- *Plethysm of $`h_n` with a sum of line elements*: for a family {lean}`l` of line elements
indexed by a finite type {lean}`ι`, $`h_n[\sum_i l_i]` is the complete homogeneous symmetric
polynomial $`h_n` in the variables {lean}`ι`, evaluated at {lean}`l`. -/
theorem plethysm_sum_of_stableHsymm_of_isLine {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι → B)
    (hl : ∀ i, Λ.IsLine (l i)) (n : ℕ) :
    plethysm R Λ (∑ i, l i) (DirectSum.of _ n (stableHsymm R n)) = aeval l (hsymm ι R n) := by
  let e := Fintype.equivFin ι
  rw [← e.symm.sum_comp, plethysm_sum_of_isLine _ fun i => hl _, eval_apply, specialization_of,
    coe_stableSymmetricProj_stableHsymm, ← rename_hsymm (R := R) (n := n) (e := e.symm),
    aeval_rename, Function.comp_def]

/-! ### Adams operations and scaling -/

/-- $`p_n[c g] = c p_n[g]` for an integer {lean}`c`. -/
theorem plethysm_zsmul_of_stablePsum (c : ℤ) (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ (c • g) (DirectSum.of _ n (stablePsum R hn)) =
      c • plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) := by
  rw [plethysm_of_stablePsum, plethysm_of_stablePsum, map_zsmul]

/-- *Scaling by a line element*: $`f[t g] = t^n f[g]` for a symmetric function {lean}`f` of degree
{lean}`n` and a line element {lean}`t` of a special λ-ring. Each
$`\lambda^r(t g) = t^r \lambda^r(g)` carries the factor $`t^r`, and {lean}`f` is a polynomial of
weighted degree {lean}`n` in the $`e_r`. -/
theorem plethysm_mul_of_isLine (hΛ : Λ.IsSpecial) {t : B} (ht : Λ.IsLine t) (g : B) {n : ℕ}
    (f : stableSymmetricSubmodule R n) :
    plethysm R Λ (t * g) (DirectSum.of _ n f) = t ^ n * plethysm R Λ g (DirectSum.of _ n f) :=
  apply_eq_pow_mul_apply_of_stableEsymm (fun r => by
    rw [plethysm_of_stableEsymm, plethysm_of_stableEsymm, mul_comm t,
      hΛ.lambda_mul_of_isLine ht, mul_comm]) f

/-- $`p_n[t g] = t^n p_n[g]` for a line element {lean}`t` of a special λ-ring. -/
theorem plethysm_mul_of_stablePsum_of_isLine (hΛ : Λ.IsSpecial) {t : B} (ht : Λ.IsLine t)
    (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ (t * g) (DirectSum.of _ n (stablePsum R hn)) =
      t ^ n * plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) :=
  plethysm_mul_of_isLine hΛ ht g (stablePsum R hn)

end SymmetricFunction

end TauCeti
