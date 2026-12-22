/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Comap
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomials composed with affine maps

For a finite type $`\sigma` and a commutative ring $`R`, an affine functional $`\ell`, an affine map
from $`\sigma \to R` to $`R`, is a polynomial function of degree at most one;
{forward}`AffineMap.toMvPolynomial` of $`ℓ` is that polynomial,
$`\sum_j \ell_{\mathrm{lin}}(e_j) X_j + \ell(0)` with $`e_j` the $`j`-th basis vector and
$`\ell_{\mathrm{lin}}` the linear part of $`\ell`, built from Mathlib's
{name}`Matrix.toMvPolynomial` of the linear part. Its polynomials are exactly the polynomials of
total degree at most one
({forward}`AffineMap.range_toMvPolynomial`). In particular every affine map out of $`\sigma \to R`
is given coordinatewise by polynomials ({forward}`AffineMap.exists_mvPolynomial_eval_eq`).
Precomposition with an affine map $`g` from $`\sigma \to R` to $`\tau \to R` is then the algebra map
{forward}`AffineMap.compMvPolynomial` of $`g` from $`\operatorname{MvPolynomial}(\tau, R)` to
$`\operatorname{MvPolynomial}(\sigma, R)` substituting for $`X_i` the polynomial of the $`i`-th
coordinate of $`g`, so that
$`\operatorname{eval}(x, \operatorname{compMvPolynomial}(g)(p)) = \operatorname{eval}(g(x), p)`. It
is contravariantly functorial and Mathlib's {name}`MvPolynomial.comap` recovers $`g` from it.

The affine group of $`\sigma \to R` therefore acts on $`\operatorname{MvPolynomial}(\sigma, R)` by
ring automorphisms, with the inverse in the action so that it is a left action:
$`\operatorname{eval}(x, e \cdot p) = \operatorname{eval}(e^{-1}(x), p)`. In particular a
translation by $`t` acts as $`p \mapsto p (\cdot - t)`, the translation convention of the difference
operators of Beuzart-Plessis, Liu, Zhang and Zhu.

If $`g x = x - \mathcal{l} x \cdot v` for an affine functional $`\mathcal{l}` and a vector $`v`, as
for an affine reflection with equation $`\mathcal{l}`, then
$`p - \operatorname{compMvPolynomial}(g)(p)` is divisible by the polynomial of $`\mathcal{l}` for
every $`p` ({forward}`AffineMap.toMvPolynomial_dvd_sub_compMvPolynomial`). This is what makes the
divided-difference operators $`(1 - s) / \mathcal{l}` preserve polynomials.

## Main definitions

* {forward}`AffineMap.toMvPolynomial`: the polynomial of an affine functional on $`\sigma \to R`.
* {forward}`AffineMap.compMvPolynomial`: precomposition of polynomials with an affine map.
* {forward}`MvPolynomial.instMulSemiringActionAffineEquiv`: the affine group of $`\sigma \to R` acts
  on $`\operatorname{MvPolynomial}(\sigma, R)` by $`e \cdot p = p \circ e^{-1}`.

## Main results

* {forward}`AffineMap.eval_toMvPolynomial`, {forward}`AffineMap.eval_compMvPolynomial`: the
  evaluation characterizations.
* {forward}`AffineMap.range_toMvPolynomial`: the polynomials of affine functionals are exactly the
  polynomials of total degree at most one.
* {forward}`AffineMap.exists_mvPolynomial_eval_eq`: every affine map out of a finite-dimensional
  coordinate space $`\sigma \to R` is given coordinatewise by evaluation of polynomials.
* {forward}`AffineMap.compMvPolynomial_comp`: contravariant functoriality.
* {forward}`AffineMap.toMvPolynomial_dvd_sub_compMvPolynomial`: divisibility of $`p - p \circ g` by
  $`\mathcal{l}` when $`g` moves every point $`x` by a multiple $`\mathcal{l} x` of a fixed vector.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) *194* (2021), §2.4, the notation
  before Lemma 2.20.
-/

public section

open MvPolynomial

namespace AffineMap

variable {R σ τ υ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The polynomial of an affine functional {lean}`ℓ` on $`\sigma \to R`: the linear form
{lean}`(∑ j, ℓ.linear (Pi.single j 1) • X j : MvPolynomial σ R)`
({forward}`AffineMap.toMvPolynomial_eq_sum`), which is Mathlib's {name}`Matrix.toMvPolynomial` of
the linear part, plus the constant {lean}`ℓ 0`. It evaluates to {lean}`ℓ`
({forward}`AffineMap.eval_toMvPolynomial`). -/
noncomputable def toMvPolynomial (ℓ : (σ → R) →ᵃ[R] R) : MvPolynomial σ R :=
  (LinearMap.toMatrix' (LinearMap.pi fun _ : Unit ↦ ℓ.linear)).toMvPolynomial () + C (ℓ 0)

/-- The polynomial of an affine functional, written in the variables. -/
theorem toMvPolynomial_eq_sum (ℓ : (σ → R) →ᵃ[R] R) :
    ℓ.toMvPolynomial = ∑ j, C (ℓ.linear (Pi.single j 1)) * X j + C (ℓ 0) := by
  simp [toMvPolynomial, Matrix.toMvPolynomial, LinearMap.toMatrix'_apply, C_mul_X_eq_monomial]

/-- The polynomial of an affine functional evaluates to the functional. -/
@[simp]
theorem eval_toMvPolynomial (ℓ : (σ → R) →ᵃ[R] R) (x : σ → R) :
    eval x ℓ.toMvPolynomial = ℓ x := by
  rw [toMvPolynomial, map_add, Matrix.toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec,
    eval_C, LinearMap.pi_apply, ← ℓ.apply_eq_linear_add_apply_zero]

/-- The polynomial of a constant functional is the constant polynomial. -/
@[simp]
theorem toMvPolynomial_const (c : R) :
    (AffineMap.const R (σ → R) c).toMvPolynomial = C c := by
  simp [toMvPolynomial_eq_sum]

/-- The polynomial of the {lean}`i`-th coordinate functional is the variable $`X_i`. -/
@[simp]
theorem toMvPolynomial_proj (i : σ) :
    (AffineMap.proj i : (σ → R) →ᵃ[R] R).toMvPolynomial = X i := by
  simp [toMvPolynomial_eq_sum, Pi.single_apply]

/-- The polynomial of a sum of affine functionals is the sum of their polynomials. -/
@[simp]
theorem toMvPolynomial_add (ℓ ℓ' : (σ → R) →ᵃ[R] R) :
    (ℓ + ℓ').toMvPolynomial = ℓ.toMvPolynomial + ℓ'.toMvPolynomial := by
  simp only [toMvPolynomial_eq_sum, add_linear, LinearMap.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, FunLike.coe_add, Pi.add_apply]
  ring

/-- The polynomial of $`c \cdot \mathcal{l}` is {lean}`C c` times the polynomial of {lean}`ℓ`. -/
@[simp]
theorem toMvPolynomial_smul (c : R) (ℓ : (σ → R) →ᵃ[R] R) :
    (c • ℓ).toMvPolynomial = C c * ℓ.toMvPolynomial := by
  simp [toMvPolynomial_eq_sum, mul_add, Finset.mul_sum, mul_assoc]

/-- The polynomial of $`-\mathcal{l}` is minus the polynomial of {lean}`ℓ`. -/
@[simp]
theorem toMvPolynomial_neg (ℓ : (σ → R) →ᵃ[R] R) :
    (-ℓ).toMvPolynomial = -ℓ.toMvPolynomial := by
  rw [← neg_one_smul R ℓ, toMvPolynomial_smul, map_neg, map_one, neg_one_mul]

/-- The polynomial of a difference of affine functionals is the difference of their
polynomials. -/
@[simp]
theorem toMvPolynomial_sub (ℓ ℓ' : (σ → R) →ᵃ[R] R) :
    (ℓ - ℓ').toMvPolynomial = ℓ.toMvPolynomial - ℓ'.toMvPolynomial := by
  rw [sub_eq_add_neg, toMvPolynomial_add, toMvPolynomial_neg, sub_eq_add_neg]

/-- The polynomial of a finite sum of affine functionals is the sum of their polynomials. -/
@[simp]
theorem toMvPolynomial_sum {ι : Type*} (s : Finset ι) (ℓ : ι → (σ → R) →ᵃ[R] R) :
    (∑ i ∈ s, ℓ i).toMvPolynomial = ∑ i ∈ s, (ℓ i).toMvPolynomial :=
  map_sum (AddMonoidHom.mk' (toMvPolynomial (σ := σ) (R := R)) toMvPolynomial_add) ℓ s

/-- Distinct affine functionals have distinct polynomials. -/
theorem toMvPolynomial_injective :
    Function.Injective (toMvPolynomial : ((σ → R) →ᵃ[R] R) → MvPolynomial σ R) :=
  fun _ _ h ↦ AffineMap.ext fun x ↦ by rw [← eval_toMvPolynomial, h, eval_toMvPolynomial]

/-- The polynomial of an affine functional has total degree at most one. -/
theorem totalDegree_toMvPolynomial_le (ℓ : (σ → R) →ᵃ[R] R) :
    ℓ.toMvPolynomial.totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (Matrix.toMvPolynomial_totalDegree_le _ _) (by simp))

/-- Every polynomial of total degree at most one is the polynomial of an affine functional. -/
theorem exists_toMvPolynomial_eq_of_totalDegree_le_one {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ 1) : ∃ ℓ : (σ → R) →ᵃ[R] R, ℓ.toMvPolynomial = p := by
  refine ⟨∑ j, p.coeff (Finsupp.single j 1) • AffineMap.proj j +
    AffineMap.const R (σ → R) (p.coeff 0), ?_⟩
  ext m
  simp only [toMvPolynomial_add, toMvPolynomial_sum, toMvPolynomial_smul, toMvPolynomial_proj,
    toMvPolynomial_const, AddMonoidAlgebra.coeff_add, add_apply, coeff_sum, coeff_C_mul,
    coeff_X, coeff_C, mul_ite, mul_one, mul_zero]
  by_cases hdeg : m.degree ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
    · rw [(Finsupp.degree_eq_zero_iff m).mp h0]
      simp [eq_comm (a := (0 : σ →₀ ℕ))]
    · obtain ⟨k, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp h1
      simp [Finsupp.single_left_inj one_ne_zero]
  · have hm0 : m ≠ 0 := by rintro rfl; simp at hdeg
    have hmj (j : σ) : m ≠ Finsupp.single j 1 := by rintro rfl; simp at hdeg
    rw [coeff_eq_zero_of_totalDegree_lt (hp.trans_lt (not_le.mp hdeg))]
    simp [hmj, hm0]

/-- The polynomials of affine functionals are exactly the polynomials of total degree at most
one. -/
theorem range_toMvPolynomial :
    Set.range (toMvPolynomial : ((σ → R) →ᵃ[R] R) → MvPolynomial σ R) =
      {p | p.totalDegree ≤ 1} :=
  Set.ext fun _ ↦ ⟨by rintro ⟨ℓ, rfl⟩; exact totalDegree_toMvPolynomial_le ℓ,
    exists_toMvPolynomial_eq_of_totalDegree_le_one⟩

/-- *Precomposition of polynomials with an affine map* {lean}`g : (σ → R) →ᵃ[R] (τ → R)`: the
algebra map {lean}`MvPolynomial τ R → MvPolynomial σ R` sending $`X_i` to the polynomial of the
$`i`-th coordinate of {lean}`g`. It is characterized by
$`\operatorname{eval}(x, \operatorname{compMvPolynomial}(g)(p)) = \operatorname{eval}(g(x), p)`
({forward}`AffineMap.eval_compMvPolynomial`). -/
noncomputable def compMvPolynomial (g : (σ → R) →ᵃ[R] (τ → R)) :
    MvPolynomial τ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ ((AffineMap.proj i : (τ → R) →ᵃ[R] R).comp g).toMvPolynomial

/-- Precomposition with {lean}`g` sends $`X_i` to the polynomial of the {lean}`i`-th coordinate of
{lean}`g`. -/
@[simp]
theorem compMvPolynomial_X (g : (σ → R) →ᵃ[R] (τ → R)) (i : τ) :
    g.compMvPolynomial (X i) = ((AffineMap.proj i : (τ → R) →ᵃ[R] R).comp g).toMvPolynomial :=
  aeval_X _ _

/-- Evaluating $`p \circ g` at {lean}`x` is evaluating {lean}`p` at {lean}`g x`. -/
@[simp]
theorem eval_compMvPolynomial (g : (σ → R) →ᵃ[R] (τ → R)) (p : MvPolynomial τ R) (x : σ → R) :
    eval x (g.compMvPolynomial p) = eval (g x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [compMvPolynomial]
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all

/-- Mathlib's {name}`MvPolynomial.comap` of the precomposition with {lean}`g` is {lean}`g`. -/
@[simp]
theorem comap_compMvPolynomial (g : (σ → R) →ᵃ[R] (τ → R)) :
    MvPolynomial.comap g.compMvPolynomial = g := by
  ext x i
  simp [MvPolynomial.comap_apply]

/-- Precomposing the polynomial of an affine functional {lean}`ℓ` with {lean}`g` gives the
polynomial of {lean}`ℓ.comp g`. -/
@[simp]
theorem compMvPolynomial_toMvPolynomial [Fintype τ] [DecidableEq τ]
    (g : (σ → R) →ᵃ[R] (τ → R)) (ℓ : (τ → R) →ᵃ[R] R) :
    g.compMvPolynomial ℓ.toMvPolynomial = (ℓ.comp g).toMvPolynomial := by
  have hcomp : ℓ.comp g = ∑ j, ℓ.linear (Pi.single j 1) •
      (AffineMap.proj j : (τ → R) →ᵃ[R] R).comp g + AffineMap.const R (σ → R) (ℓ 0) := by
    ext x
    rw [coe_comp, Function.comp_apply, ← eval_toMvPolynomial ℓ (g x)]
    simp [toMvPolynomial_eq_sum, mul_comm]
  rw [hcomp, toMvPolynomial_add, toMvPolynomial_const, toMvPolynomial_sum]
  simp [toMvPolynomial_eq_sum ℓ]

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem compMvPolynomial_id :
    (AffineMap.id R (σ → R)).compMvPolynomial = AlgHom.id R (MvPolynomial σ R) := by
  ext i
  simp

/-- Precomposition is contravariantly functorial. -/
theorem compMvPolynomial_comp [Fintype τ] [DecidableEq τ] (g : (τ → R) →ᵃ[R] (υ → R))
    (h : (σ → R) →ᵃ[R] (τ → R)) :
    (g.comp h).compMvPolynomial = h.compMvPolynomial.comp g.compMvPolynomial := by
  ext i
  simp [AffineMap.comp_assoc]

/-- Precomposition with {lean}`g.comp h` is precomposition with {lean}`g` followed by precomposition
with {lean}`h`. -/
theorem compMvPolynomial_comp_apply [Fintype τ] [DecidableEq τ] (g : (τ → R) →ᵃ[R] (υ → R))
    (h : (σ → R) →ᵃ[R] (τ → R)) (p : MvPolynomial υ R) :
    (g.comp h).compMvPolynomial p = h.compMvPolynomial (g.compMvPolynomial p) := by
  rw [compMvPolynomial_comp, AlgHom.comp_apply]

/-- If {lean}`g` moves each point $`x` by $`-\mathcal{l} x \cdot v`, then {lean}`g` substitutes
$`X i - v i \mathcal{l}` for $`X_i`. -/
theorem compMvPolynomial_eq_aeval_of_apply_eq (ℓ : (σ → R) →ᵃ[R] R) (v : σ → R)
    {g : (σ → R) →ᵃ[R] (σ → R)} (hg : ∀ x, g x = x - ℓ x • v) :
    g.compMvPolynomial = aeval fun i ↦ X i - C (v i) * ℓ.toMvPolynomial := by
  ext i
  have : (AffineMap.proj i : (σ → R) →ᵃ[R] R).comp g = AffineMap.proj i - v i • ℓ := by
    ext x
    simp [hg, mul_comm]
  simp [this]

/-- If {lean}`g` moves each point $`x` by $`-\mathcal{l} x \cdot v`, as an affine reflection with
equation {lean}`ℓ` does, then the polynomial of {lean}`ℓ` divides $`p - p \circ g` for every
polynomial {lean}`p`. -/
theorem toMvPolynomial_dvd_sub_compMvPolynomial (ℓ : (σ → R) →ᵃ[R] R) (v : σ → R)
    {g : (σ → R) →ᵃ[R] (σ → R)} (hg : ∀ x, g x = x - ℓ x • v) (p : MvPolynomial σ R) :
    ℓ.toMvPolynomial ∣ p - g.compMvPolynomial p := by
  rw [← Ideal.mem_span_singleton, compMvPolynomial_eq_aeval_of_apply_eq ℓ v hg]
  have h := aeval_sub_aeval_mem (R := R) p (I := Ideal.span {ℓ.toMvPolynomial}) (x := X)
    (t := fun i ↦ X i - C (v i) * ℓ.toMvPolynomial) fun i ↦ by
      simpa using Ideal.mul_mem_left _ (C (v i)) (Ideal.mem_span_singleton_self _)
  rwa [aeval_X_left_apply] at h

end AffineMap

/-- Every affine map out of a finite-dimensional coordinate space $`\sigma \to R` is given
coordinatewise by evaluation of polynomials. -/
theorem AffineMap.exists_mvPolynomial_eval_eq {σ τ R : Type*} [CommRing R] [Finite σ]
    (A : (σ → R) →ᵃ[R] (τ → R)) :
    ∃ p : τ → MvPolynomial σ R, ∀ x, A x = fun i => MvPolynomial.eval x (p i) := by
  classical
  cases nonempty_fintype σ
  exact ⟨fun i ↦ ((AffineMap.proj i : (τ → R) →ᵃ[R] R).comp A).toMvPolynomial,
    fun x ↦ funext fun i ↦ by simp⟩

namespace MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The affine group of $`\sigma \to R` acts on polynomials by precomposition with the inverse:
$`\operatorname{eval}(x, e \cdot p) = \operatorname{eval}(e^{-1}(x), p)`. -/
noncomputable instance instMulSemiringActionAffineEquiv :
    MulSemiringAction ((σ → R) ≃ᵃ[R] (σ → R)) (MvPolynomial σ R) where
  smul e p := e.symm.toAffineMap.compMvPolynomial p
  -- In the two fields below `•` is the `smul` field just given; `change` unfolds it, using that
  -- the inverse of `1` and of `e * e'` are, as affine maps, `id` and `e'⁻¹.comp e⁻¹`.
  one_smul p := by
    change (AffineMap.id R (σ → R)).compMvPolynomial p = p
    simp
  mul_smul e e' p := by
    change ((e'.symm.toAffineMap).comp e.symm.toAffineMap).compMvPolynomial p = _
    exact AffineMap.compMvPolynomial_comp_apply _ _ p
  smul_zero e := map_zero _
  smul_add e := map_add _
  smul_one e := map_one _
  smul_mul e := map_mul _

/-- An affine equivalence {lean}`e` acts on polynomials by precomposition with {lean}`e.symm`. -/
theorem affineEquiv_smul_def (e : (σ → R) ≃ᵃ[R] (σ → R)) (p : MvPolynomial σ R) :
    e • p = e.symm.toAffineMap.compMvPolynomial p :=
  rfl

/-- An affine equivalence {lean}`e` sends $`X_i` to the polynomial of the {lean}`i`-th coordinate of
{lean}`e.symm`. -/
@[simp]
theorem affineEquiv_smul_X (e : (σ → R) ≃ᵃ[R] (σ → R)) (i : σ) :
    e • (X i : MvPolynomial σ R) =
      ((AffineMap.proj i : (σ → R) →ᵃ[R] R).comp e.symm.toAffineMap).toMvPolynomial :=
  AffineMap.compMvPolynomial_X _ i

/-- An affine equivalence fixes the constant polynomials. -/
@[simp]
theorem affineEquiv_smul_C (e : (σ → R) ≃ᵃ[R] (σ → R)) (c : R) :
    e • (C c : MvPolynomial σ R) = C c :=
  (e.symm.toAffineMap.compMvPolynomial).commutes c

/-- Evaluating $`e \cdot p` at {lean}`x` is evaluating {lean}`p` at {lean}`e.symm x`. -/
@[simp]
theorem eval_affineEquiv_smul (e : (σ → R) ≃ᵃ[R] (σ → R)) (p : MvPolynomial σ R) (x : σ → R) :
    eval x (e • p) = eval (e.symm x) p := by
  simp [affineEquiv_smul_def]

instance : SMulCommClass ((σ → R) ≃ᵃ[R] (σ → R)) R (MvPolynomial σ R) where
  smul_comm e c p := by simp only [affineEquiv_smul_def, map_smul]

/-- A translation by {lean}`t` acts as $`p \mapsto p (\cdot - t)`. -/
theorem eval_constVAdd_smul (t x : σ → R) (p : MvPolynomial σ R) :
    eval x (AffineEquiv.constVAdd R (σ → R) t • p) = eval (x - t) p := by
  simp [sub_eq_neg_add]

-- Higher priority than the general `MvPolynomial.affineEquiv_smul_X`, whose right side `simp`
-- does not reduce further for a translation.
/-- A translation by {lean}`t` substitutes {lean}`X i - C (t i)` for $`X_i`. -/
@[simp high]
theorem constVAdd_smul_X (t : σ → R) (i : σ) :
    AffineEquiv.constVAdd R (σ → R) t • (X i : MvPolynomial σ R) = X i - C (t i) := by
  have : (AffineMap.proj i : (σ → R) →ᵃ[R] R).comp (AffineEquiv.constVAdd R (σ → R) (-t)) =
      AffineMap.proj i - AffineMap.const R (σ → R) (t i) := by
    ext x
    simp [sub_eq_neg_add]
  simp [this]

end MvPolynomial
