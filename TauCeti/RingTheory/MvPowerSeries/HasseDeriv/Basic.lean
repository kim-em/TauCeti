/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hasse derivatives of multivariate power series

For a multi-index {forward_lean}`(d : σ →₀ ℕ)`, the $`d`-th Hasse derivative of a multivariate power
series $`f = \sum_m a_m X^m` is

```
∂^d f = ∑ₘ (∏ⱼ (mⱼ + dⱼ choose dⱼ)) • aₘ₊d Xᵐ.
```

It is defined coefficientwise over any semiring: only natural-number multiples of coefficients
occur, so the coefficients need not commute. Unlike $`(\partial/\partial X)^d / d!`, it needs no
division by factorials, so it keeps its meaning in positive characteristic; in a single variable
$`X_i`, $`k! \cdot \partial^{k e_i}` is the $`k`-th iterated partial derivative, and in general
$`(\prod_j d_j!) \cdot \partial^d` is the composite of the iterated partial derivatives
$`(\partial/\partial X_j)^d_j`. The coefficient formula, the values on monomials, the composition
rule and commutation hold over any semiring.

On polynomials, $`\partial^d` is {name}`MvPolynomial.hasseDeriv`, whose values are the Taylor
coefficients of a polynomial ({name}`MvPolynomial.coeff_taylor_X_map_C`). Since a coefficient of
$`\partial^d f` only sees finitely many coefficients of $`f`, the Leibniz rule is deduced from the
polynomial Leibniz rule {name}`MvPolynomial.hasseDeriv_mul`; like the comparison with polynomials
and with partial derivatives, it is stated over commutative semirings, where {name}`MvPolynomial`
and {name}`MvPowerSeries.pderiv` live. The definitions and lemmas parallel the one-variable
{name}`PowerSeries.hasseDeriv` and the polynomial {name}`MvPolynomial.hasseDeriv`. Hasse derivatives
act on restricted power series at every positive polyradius
({module -checked}`TauCeti.RingTheory.MvPowerSeries.HasseDeriv.GaussNorm`).

## Main definitions

* {forward}`MvPowerSeries.hasseDeriv` $`d`: the $`d`-th Hasse derivative, an $`R`-linear
  endomorphism of {forward_lean}`MvPowerSeries σ R`.

## Main results

* {forward}`MvPowerSeries.coeff_hasseDeriv`:
  $`[X^m]\, \partial^d f = \left(\prod_j \binom{m_j + d_j}{d_j}\right) [X^{m+d}]\, f`.
* {forward}`MvPowerSeries.hasseDeriv_monomial`, {forward}`MvPowerSeries.hasseDeriv_C`: values on
  monomials and constants.
* {forward}`MvPowerSeries.hasseDeriv_map`: Hasse derivatives commute with coefficient maps.
* {forward}`MvPowerSeries.hasseDeriv_comp`:
  $`\partial^a \circ \partial^b = \left(\prod_j \binom{a_j + b_j}{a_j}\right) \cdot \partial^{a+b}`,
  and {forward}`MvPowerSeries.hasseDeriv_comm`: Hasse derivatives commute with each other.
* {forward}`MvPowerSeries.hasseDeriv_coe` and {forward}`MvPowerSeries.trunc'_hasseDeriv`: comparison
  with {name}`MvPolynomial.hasseDeriv` on polynomials and on truncations.
* {forward}`MvPowerSeries.hasseDeriv_mul`: the Leibniz rule
  $`\partial^d (f g) = \sum_{a + b = d} \partial^a f \cdot \partial^b g`.
* {forward}`MvPowerSeries.factorial_smul_hasseDeriv_single`:
  $`k! \cdot \partial^{k e_i} f = (\partial/\partial X_i)^{[k]} f`.
* {forward}`MvPowerSeries.prod_factorial_smul_hasseDeriv_add`: with $`d! = \prod_j d_j!`,
  $`(a + b)! \cdot \partial^{a+b} = (a! \cdot \partial^a) \circ (b! \cdot \partial^b)`.
* {forward}`MvPowerSeries.pderiv_comm`: partial derivatives commute.
* {forward}`MvPowerSeries.prod_factorial_smul_hasseDeriv_eq_noncommProd`:
  $`(\prod_j d_j!) \cdot \partial^d` is the composite of the iterated partial derivatives
  $`(\partial/\partial X_j)^d_j`.
* {forward}`PowerSeries.hasseDeriv_eq_mvPowerSeries_hasseDeriv`: on
  $`R⟦X⟧ = \operatorname{MvPowerSeries}(\mathrm{Unit}, R)`, {name}`PowerSeries.hasseDeriv` $`k` is
  {forward}`MvPowerSeries.hasseDeriv` applied to {forward_lean}`Finsupp.single () k`.

## References

* H. Hasse, *Theorie der höheren Differentiale in einem algebraischen Funktionenkörper mit
  vollkommenem Konstantenkörper bei beliebiger Charakteristik*, J. Reine Angew. Math. 175 (1936).
-/

public section

noncomputable section

namespace MvPowerSeries

open Finsupp

variable {σ R : Type*}

section Semiring

variable [Semiring R]

/-- The {lean}`d`-th Hasse derivative $`\partial^d` of a multivariate power series, the
{lean}`R`-linear map with
$`[X^m]\, \partial^d f = \left(\prod_j \binom{m_j + d_j}{d_j}\right) [X^{m+d}]\, f`. Over a
commutative semiring, in a single variable $`X_i`, $`k! \cdot \partial^{k e_i}` is the $`k`-th
iterated partial derivative ({forward}`MvPowerSeries.factorial_smul_hasseDeriv_single`). -/
def hasseDeriv (d : σ →₀ ℕ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f m := ((d.prod fun j k ↦ (m j + k).choose k : ℕ) : R) * coeff (m + d) f
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' a _ := funext fun _ ↦ (Nat.cast_commute _ a).left_comm _

/-- The coefficients of a Hasse derivative:
$`[X^m]\, \partial^d f = \left(\prod_j \binom{m_j + d_j}{d_j}\right) [X^{m+d}]\, f`. -/
@[simp]
theorem coeff_hasseDeriv (d m : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff m (hasseDeriv d f) =
      ((d.prod fun j k ↦ (m j + k).choose k : ℕ) : R) * coeff (m + d) f :=
  (rfl)

/-- The $`0`-th Hasse derivative is the identity. -/
@[simp]
theorem hasseDeriv_zero : hasseDeriv (0 : σ →₀ ℕ) = (LinearMap.id : MvPowerSeries σ R →ₗ[R] _) := by
  ext f m
  simp

/-- The Hasse derivative of a monomial:
$`\partial^d (a X^m) = \left(\prod_j \binom{m_j}{d_j}\right) a X^{m-d}`. The coefficient vanishes
unless $`d \le m`. -/
@[simp]
theorem hasseDeriv_monomial (d m : σ →₀ ℕ) (a : R) :
    hasseDeriv d (monomial m a) =
      monomial (m - d) (((d.prod fun j k ↦ (m j).choose k : ℕ) : R) * a) := by
  classical
  ext n
  rw [coeff_hasseDeriv, coeff_monomial, coeff_monomial]
  by_cases h : n + d = m
  · subst h
    simp only [↓reduceIte, add_tsub_cancel_right]
    rw [Finsupp.prod_congr (g2 := fun j k ↦ ((n + d) j).choose k) fun j _ ↦ by
      rw [add_apply]]
  · rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h, mul_zero, eq_comm, ite_eq_right_iff]
    intro hn
    by_cases hdm : d ≤ m
    · exact absurd ((tsub_eq_iff_eq_add_of_le hdm).1 hn.symm).symm h
    · simp [prod_choose_eq_zero_iff.2 hdm]

/-- Every Hasse derivative of positive order kills constants. -/
@[simp]
theorem hasseDeriv_C {d : σ →₀ ℕ} (hd : d ≠ 0) (a : R) : hasseDeriv d (C a) = 0 := by
  rw [← monomial_zero_eq_C_apply, hasseDeriv_monomial,
    prod_choose_eq_zero_iff.2 (by simpa [nonpos_iff_eq_zero] using hd)]
  simp

/-- Every Hasse derivative of positive order kills the constant series $`1`. -/
@[simp]
theorem hasseDeriv_one {d : σ →₀ ℕ} (hd : d ≠ 0) :
    hasseDeriv d (1 : MvPowerSeries σ R) = 0 := by
  simpa only [map_one] using hasseDeriv_C (R := R) hd 1

/-- Hasse derivatives commute with coefficient maps. -/
@[simp]
theorem hasseDeriv_map {S : Type*} [Semiring S] (φ : R →+* S) (d : σ →₀ ℕ)
    (f : MvPowerSeries σ R) : hasseDeriv d (map φ f) = map φ (hasseDeriv d f) := by
  ext m
  simp

/-- The composition rule
$`\partial^a \circ \partial^b = \left(\prod_j \binom{a_j + b_j}{a_j}\right) \cdot \partial^{a+b}`.
-/
theorem hasseDeriv_comp (a b : σ →₀ ℕ) :
    (hasseDeriv a).comp (hasseDeriv b) =
      (a.prod fun j k ↦ (k + b j).choose k) •
        (hasseDeriv (a + b) : MvPowerSeries σ R →ₗ[R] _) := by
  classical
  ext f m
  -- The binomial identity behind the composition rule is the same as for polynomials, so it is
  -- read off from `MvPolynomial.hasseDeriv_comp` over `ℕ`, applied to the monomial `X^(m + a + b)`.
  have key := congrArg (fun p : MvPolynomial σ ℕ ↦ p.coeff m) <| LinearMap.congr_fun
    (MvPolynomial.hasseDeriv_comp (R := ℕ) a b) (MvPolynomial.monomial (m + a + b) 1)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, MvPolynomial.hasseDeriv_coeff,
    AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial, Nat.cast_id, add_assoc,
    ite_true, mul_one, smul_eq_mul] at key
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, coeff_hasseDeriv]
  rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, add_assoc]
  exact_mod_cast congrArg (fun c : ℕ ↦ (c : R) * coeff (m + (a + b)) f) key

/-- Hasse derivatives commute: $`\partial^a \circ \partial^b = \partial^b \circ \partial^a`. In
particular Hasse derivatives in different variables commute. -/
theorem hasseDeriv_comm (a b : σ →₀ ℕ) :
    (hasseDeriv a).comp (hasseDeriv b) =
      ((hasseDeriv b).comp (hasseDeriv a) : MvPowerSeries σ R →ₗ[R] _) := by
  rw [hasseDeriv_comp, hasseDeriv_comp, prod_choose_add_comm, add_comm]

/-- Hasse derivatives weighted by the multi-index factorial $`d! = \prod_j d_j!` compose additively:
$`(a + b)! \cdot \partial^{a+b} = (a! \cdot \partial^a) \circ (b! \cdot \partial^b)`. -/
theorem prod_factorial_smul_hasseDeriv_add (a b : σ →₀ ℕ) :
    ((a + b).prod fun _ k ↦ k.factorial) • (hasseDeriv (a + b) : MvPowerSeries σ R →ₗ[R] _) =
      ((a.prod fun _ k ↦ k.factorial) • hasseDeriv a).comp
        ((b.prod fun _ k ↦ k.factorial) • hasseDeriv b) := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hasseDeriv_comp, smul_smul, smul_smul,
    prod_factorial_add]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- On polynomials, the Hasse derivative of power series is {name}`MvPolynomial.hasseDeriv`. -/
@[simp]
theorem hasseDeriv_coe (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv d (P : MvPowerSeries σ R) = (MvPolynomial.hasseDeriv d P : MvPowerSeries σ R) := by
  ext m
  simp [MvPolynomial.hasseDeriv_coeff]

/-- The coefficients of $`\partial^d f` of exponent at most {lean}`n` only depend on the
coefficients of {lean}`f` of exponent at most $`n + d`. -/
theorem trunc'_hasseDeriv [DecidableEq σ] (n d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    trunc' R n (hasseDeriv d f) = MvPolynomial.hasseDeriv d (trunc' R (n + d) f) := by
  ext m
  simp only [coeff_trunc', MvPolynomial.hasseDeriv_coeff, coeff_hasseDeriv, add_le_add_iff_right]
  split_ifs <;> simp

/-- The *Leibniz rule* for Hasse derivatives:
$`\partial^d (f g) = \sum_{a + b = d} \partial^a f \cdot \partial^b g`. -/
theorem hasseDeriv_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : MvPowerSeries σ R) :
    hasseDeriv d (f * g) =
      ∑ x ∈ Finset.antidiagonal d, hasseDeriv x.1 f * hasseDeriv x.2 g := by
  ext m
  -- Both sides only see the coefficients of `f` and `g` of exponent at most `N = m + d`, so `f`
  -- and `g` may be replaced by their truncations, to which the polynomial Leibniz rule applies.
  set N := m + d
  have htrunc (h : MvPowerSeries σ R) {e u : σ →₀ ℕ} (he : e ≤ d) (hu : u ≤ m) :
      coeff u (hasseDeriv e (trunc' R N h : MvPowerSeries σ R)) = coeff u (hasseDeriv e h) := by
    rw [coeff_hasseDeriv, coeff_hasseDeriv, MvPolynomial.coeff_coe, coeff_trunc',
      ite_eq_left_iff.2 fun h' ↦ absurd (add_le_add hu he) h']
  have hterm (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (hx : x ∈ Finset.antidiagonal d) :
      coeff m (hasseDeriv x.1 (trunc' R N f : MvPowerSeries σ R) *
          hasseDeriv x.2 (trunc' R N g : MvPowerSeries σ R)) =
        coeff m (hasseDeriv x.1 f * hasseDeriv x.2 g) := by
    rw [Finset.mem_antidiagonal] at hx
    simp only [coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [htrunc f (hx ▸ le_self_add) (huv ▸ le_self_add),
      htrunc g (hx ▸ le_add_self) (huv ▸ le_add_self)]
  rw [map_sum, ← Finset.sum_congr rfl hterm, coeff_hasseDeriv,
    ← coeff_trunc'_mul_trunc'_eq_coeff_mul N f g le_rfl, ← MvPolynomial.hasseDeriv_coeff,
    MvPolynomial.hasseDeriv_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hasseDeriv_coe, hasseDeriv_coe, ← MvPolynomial.coe_mul, MvPolynomial.coeff_coe]

/-- Differentiating $`\partial^{k e_i} f` in $`X_i` gives $`(k + 1)\, \partial^{(k+1) e_i} f`. -/
@[simp]
theorem pderiv_hasseDeriv_single (i : σ) (k : ℕ) (f : MvPowerSeries σ R) :
    pderiv i (hasseDeriv (single i k) f) = (k + 1) • hasseDeriv (single i (k + 1)) f := by
  ext n
  have hidx : n + single i 1 + single i k = n + single i (k + 1) := by
    rw [add_assoc, ← single_add, add_comm 1 k]
  -- `(nᵢ + 1 + k choose k) (nᵢ + 1) = (k + 1) (nᵢ + (k + 1) choose (k + 1))`: both sides are
  -- `(nᵢ + k + 1) (nᵢ + k choose k)`.
  have hchoose : (n i + 1 + k).choose k * (n i + 1) = (k + 1) * (n i + (k + 1)).choose (k + 1) := by
    have h₁ := Nat.choose_mul_succ_eq (n i + k) k
    have h₂ := Nat.add_one_mul_choose_eq (n i + k) k
    rw [show n i + k + 1 - k = n i + 1 by omega] at h₁
    rw [show n i + 1 + k = n i + k + 1 by omega, show n i + (k + 1) = n i + k + 1 by omega]
    linarith
  rw [map_nsmul, coeff_pderiv, coeff_hasseDeriv, coeff_hasseDeriv, hidx, nsmul_eq_mul]
  simp only [prod_single_index, Nat.choose_zero_right, add_apply, single_eq_same]
  rw [mul_right_comm, ← mul_assoc]
  congr 1
  exact_mod_cast congrArg (Nat.cast : ℕ → R) hchoose

/-- The Hasse derivative $`\partial^{k e_i}` is the {lean}`k`-th partial derivative in $`X_i`
divided by $`k!`: $`k! \cdot \partial^{k e_i} f = (\partial/\partial X_i)^{[k]} f`. -/
theorem factorial_smul_hasseDeriv_single (i : σ) (k : ℕ) (f : MvPowerSeries σ R) :
    k.factorial • hasseDeriv (single i k) f = (pderiv i)^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, map_nsmul, pderiv_hasseDeriv_single, smul_smul,
      Nat.factorial_succ, mul_comm]

/-- The first Hasse derivative in $`X_i` is the partial derivative in $`X_i`. -/
@[simp]
theorem hasseDeriv_single_one (i : σ) (f : MvPowerSeries σ R) :
    hasseDeriv (single i 1) f = pderiv i f := by
  simpa using factorial_smul_hasseDeriv_single i 1 f

/-- Partial derivatives of multivariate power series commute:
$`\partial/\partial X_i (\partial/\partial X_j f) = \partial/\partial X_j (\partial/\partial X_i f)`.
-/
theorem pderiv_comm (i j : σ) (f : MvPowerSeries σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  simpa only [LinearMap.comp_apply, hasseDeriv_single_one] using
    LinearMap.congr_fun (hasseDeriv_comm (R := R) (single i 1) (single j 1)) f

/-- Partial derivatives of multivariate power series commute as linear endomorphisms. -/
theorem commute_pderiv (i j : σ) :
    Commute (pderiv (R := R) i : Module.End R (MvPowerSeries σ R)) (pderiv (R := R) j) :=
  LinearMap.ext (pderiv_comm i j)

/-- *Hasse derivatives as composites of partial derivatives.* For a finite set {lean}`s` of
variables containing the support of {lean}`d`, $`(\prod_j d_j!) \cdot \partial^d` is the composite
over $`j \in s` of the iterated partial derivatives $`(\partial/\partial X_j)^d_j`. Partial
derivatives commute ({name}`MvPowerSeries.commute_pderiv`), so the composite does not depend on the
order of the variables. -/
theorem prod_factorial_smul_hasseDeriv_eq_noncommProd {d : σ →₀ ℕ} {s : Finset σ}
    (hs : d.support ⊆ s) :
    (d.prod fun _ k ↦ k.factorial) • (hasseDeriv d : Module.End R (MvPowerSeries σ R)) =
      s.noncommProd (fun j ↦ (pderiv (R := R) j : Module.End R (MvPowerSeries σ R)) ^ d j)
        fun i _ j _ _ ↦ (commute_pderiv i j).pow_pow _ _ := by
  induction s using Finset.cons_induction generalizing d with
  | empty =>
    obtain rfl : d = 0 := support_eq_empty.mp (Finset.subset_empty.mp hs)
    simp [Module.End.one_eq_id]
  | cons a s ha ih =>
    classical
    -- Split off the variable `a`: `d = dₐ eₐ + d'` with `d'` supported in `s`.
    have hs' : (d.erase a).support ⊆ s := fun j hj ↦ by
      rw [support_erase, Finset.mem_erase] at hj
      exact (Finset.mem_cons.mp (hs hj.2)).resolve_left hj.1
    have hsingle : ((single a (d a)).prod fun _ k ↦ k.factorial) •
        (hasseDeriv (single a (d a)) : Module.End R (MvPowerSeries σ R)) =
          (pderiv (R := R) a : Module.End R (MvPowerSeries σ R)) ^ d a := by
      ext1 f
      rw [prod_single_index Nat.factorial_zero, LinearMap.smul_apply,
        factorial_smul_hasseDeriv_single, pow_apply_eq_iterate, Derivation.coeFn_coe]
    -- `noncommProd` carries a commutation proof in its type, so the steps are chained by
    -- `trans` rather than by rewriting.
    refine Eq.trans ?_ (Finset.noncommProd_cons _ _ _ ha _).symm
    refine Eq.trans ?_ (congrArg _ (Finset.noncommProd_congr rfl
      (f := fun j ↦ (pderiv (R := R) j : Module.End R (MvPowerSeries σ R)) ^ d.erase a j)
      (fun j hj ↦ by rw [erase_ne (ne_of_mem_of_not_mem hj ha)])
      fun i _ j _ _ ↦ (commute_pderiv i j).pow_pow _ _))
    refine Eq.trans ?_ (congrArg₂ (· * ·) hsingle (ih hs'))
    rw [Module.End.mul_eq_comp, ← prod_factorial_smul_hasseDeriv_add, single_add_erase]

end CommSemiring

end MvPowerSeries

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- On {lean}`R⟦X⟧ = MvPowerSeries Unit R`, the {lean}`k`-th Hasse derivative of power series is the
multivariate Hasse derivative of multi-index {lean}`Finsupp.single () k`. -/
theorem hasseDeriv_eq_mvPowerSeries_hasseDeriv (k : ℕ) (f : R⟦X⟧) :
    hasseDeriv k f = MvPowerSeries.hasseDeriv (Finsupp.single () k) f := by
  ext n
  rw [coeff_hasseDeriv]
  simp [coeff, MvPowerSeries.coeff_hasseDeriv, Finsupp.prod_single_index, ← Finsupp.single_add]

end PowerSeries
