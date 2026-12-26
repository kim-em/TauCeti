/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.RepresentationTheory.Character.Pow
import TauCeti.LinearAlgebra.Charpoly.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters determine characteristic polynomials

For a finite-dimensional representation $`\rho` of a monoid and an element $`g`, the traces of the
powers of $`\rho g` are character values: $`tr(\rho(g)^j) = \chi_{\rho}(g^j)`. Newton's identities
for the traces of the powers of an endomorphism therefore express the coefficients of
$`\det(1 - X(\rho, g))` through the character values $`\chi_{\rho} (g), \chi_{\rho} (g^2), \ldots`.
When $`d!` is nonzero in $`k`, for $`d` the dimension of $`\rho` (in characteristic zero, or in
characteristic $`p > d`), the recurrence can be solved, so the dimension of $`\rho` together with
the values $`\chi_{\rho} (g^j)` for $`0 < j \le \dim \rho` determines the characteristic polynomial
of $`\rho g`.

## Main results

* {forward}`Representation.mul_coeff_reverse_charpoly_eq_neg_sum`: *Newton's identities* in
  character form, $`r c_r = -(c_{r-1} \chi(g) + c_{r-2} \chi(g^2) + \cdots + c_0 \chi(g^r))` for the
  coefficients $`c_r` of $`\det(1 - X(\rho, g))`, in every characteristic.
* {forward}`Representation.charpoly_eq_of_character_pow_eq`,
  {forward}`Representation.charpoly_eq_iff_character_pow_eq`: in characteristic zero, the dimension
  and the character values on $`g, g^2, \ldots, g^d` determine the characteristic polynomial of
  $`\rho g`. The two representations may be of different monoids.
* {forward}`Representation.charpoly_eq_of_character_pow_eq_of_factorial_ne_zero`: the same in any
  characteristic when $`d!` is nonzero in $`k`, for $`d` the dimension, as in characteristic
  $`p > d`.
* {forward}`Representation.det_eq_det_pow_of_character_eq`: in characteristic zero, if
  $`\chi_{\rho'}(y) = \chi_{\rho}(y^j)` on the powers $`y` of $`x`, then
  $`\det \rho'(x) = (\det \rho(x))^j`.
* {forward}`Representation.charpoly_apply_eq_of_sq_eq_one`: in characteristic zero, if $`g^2 = 1`,
  then $`\operatorname{charpoly}(\rho(g)) = (X - 1)^a (X + 1)^b` whenever $`a + b = \dim \rho` and
  $`a - b = \chi_{\rho} (g)`.
* {forward}`Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum`: over an additively
  torsion-free commutative ring, subtracting a finite sum of scalar characters from the trace of
  $`\rho` factors $`\operatorname{charpoly}(\rho(g))`.

## Provenance

{forward}`Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum` is adapted and generalized from
[New.charpoly\_eq\_mul\_of\_trace\_pow\_add][Eigenvalues-77]
([grh/src/Lib/General/LinearAlgebra/Eigenvalues.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/Eigenvalues.lean))
in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Oxford (1995), Ch. I,
  §2, (2.11′).

[Eigenvalues-77]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/Eigenvalues.lean#L77
-/

public section

open Finset Module Polynomial

namespace Representation

variable {k G H V W : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
  {ρ : Representation k G V} {σ : Representation k H W}

variable (ρ) in
/-- *Newton's identities* in character form: the coefficients $`c_r` of $`\det(1 - X(\rho, g))`, the
reverse of the characteristic polynomial of {lean}`ρ g`, satisfy
$`r c_r = -(c_{r-1} \chi(g) + c_{r-2} \chi(g^2) + \cdots + c_0 \chi(g^r))`, in every characteristic.
-/
theorem mul_coeff_reverse_charpoly_eq_neg_sum (g : G) (r : ℕ) :
    (r : k) * (ρ g).charpoly.reverse.coeff r =
      -∑ j ∈ range r, (ρ g).charpoly.reverse.coeff (r - (j + 1)) * ρ.character (g ^ (j + 1)) := by
  simp only [← trace_pow_eq_character_pow]
  exact (ρ g).mul_coeff_reverse_charpoly_eq_neg_sum r

/-- In every characteristic, the characteristic polynomial of {lean}`ρ g` determines the character
values at all powers of {lean}`g`. -/
theorem character_pow_eq_of_charpoly_eq {g : G} {h : H} (hgh : (ρ g).charpoly = (σ h).charpoly)
    (j : ℕ) : ρ.character (g ^ j) = σ.character (h ^ j) := by
  rw [← trace_pow_eq_character_pow, ← trace_pow_eq_character_pow,
    LinearMap.trace_pow_eq_of_charpoly_eq hgh j]

/-- When $`d!` is nonzero in {lean}`k`, for $`d` the dimension of {lean}`ρ`, the character values
$`\chi_{\rho} (g^j)` for $`0 < j \le d` determine the characteristic polynomial of {lean}`ρ g`. In
characteristic $`p` this asks for $`p > d`. The two representations may be of different monoids. -/
theorem charpoly_eq_of_character_pow_eq_of_factorial_ne_zero {g : G} {h : H}
    (hVW : finrank k V = finrank k W) (hd : ((finrank k V).factorial : k) ≠ 0)
    (hgh : ∀ j, 0 < j → j ≤ finrank k V → ρ.character (g ^ j) = σ.character (h ^ j)) :
    (ρ g).charpoly = (σ h).charpoly :=
  LinearMap.charpoly_eq_of_trace_pow_eq_of_isRegular hVW (isRegular_iff_ne_zero.2 hd)
    fun j hj hjV ↦ by rw [trace_pow_eq_character_pow, trace_pow_eq_character_pow, hgh j hj hjV]

variable [CharZero k]

/-- In characteristic zero, the dimension of {lean}`ρ` and the character values $`\chi_{\rho} (g^j)`
for $`0 < j \le \dim \rho` determine the characteristic polynomial of {lean}`ρ g`. The two
representations may be of different monoids. -/
theorem charpoly_eq_of_character_pow_eq {g : G} {h : H} (hVW : finrank k V = finrank k W)
    (hgh : ∀ j, 0 < j → j ≤ finrank k V → ρ.character (g ^ j) = σ.character (h ^ j)) :
    (ρ g).charpoly = (σ h).charpoly :=
  charpoly_eq_of_character_pow_eq_of_factorial_ne_zero hVW
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hgh

/-- In characteristic zero, for representations of the same dimension, {lean}`ρ g` and {lean}`σ h`
have the same characteristic polynomial if and only if $`\chi_{\rho} (g^j) = \chi_{\sigma} (h^j)`
for every $`j > 0`. -/
theorem charpoly_eq_iff_character_pow_eq {g : G} {h : H} (hVW : finrank k V = finrank k W) :
    (ρ g).charpoly = (σ h).charpoly ↔ ∀ j, 0 < j → ρ.character (g ^ j) = σ.character (h ^ j) :=
  ⟨fun hgh j _ ↦ character_pow_eq_of_charpoly_eq hgh j, fun hgh ↦
    charpoly_eq_of_character_pow_eq hVW fun j hj _ ↦ hgh j hj⟩

variable (ρ) in
/-- *Determinants of power-map twists.* In characteristic zero, if the character of {lean}`ρ'` at
every power $`y` of {lean}`x` is the character of {lean}`ρ` at $`y^j`, then
$`\det \rho'(x) = (\det \rho(x))^j`. -/
theorem det_eq_det_pow_of_character_eq (ρ' : Representation k G W) {x : G} {j : ℕ}
    (h : ∀ y ∈ Submonoid.powers x, ρ'.character y = ρ.character (y ^ j)) :
    (ρ' x).det = (ρ x).det ^ j := by
  have hdim : finrank k W = finrank k V := by
    have h1 := h 1 (one_mem _)
    rw [one_pow, char_one, char_one] at h1
    exact_mod_cast h1
  have hcp : (ρ' x).charpoly = (ρ (x ^ j)).charpoly :=
    charpoly_eq_of_character_pow_eq hdim fun i _ _ ↦ by
      rw [h _ (pow_mem (Submonoid.mem_powers x) i), ← pow_mul, ← pow_mul, mul_comm]
  rw [LinearMap.det_eq_of_charpoly_eq hcp, map_pow, map_pow]

/-- In characteristic zero, if $`g^2 = 1`, then the characteristic polynomial of {lean}`ρ g` is
$`(X - 1)^a \cdot (X + 1)^b` for any {lean}`a` and {lean}`b` with $`a + b = \dim \rho` and
$`a - b = \chi_{\rho} (g)`. -/
theorem charpoly_apply_eq_of_sq_eq_one {g : G} (hg : g ^ 2 = 1) {a b : ℕ}
    (hab : a + b = finrank k V) (hχ : (a : k) - b = ρ.character g) :
    (ρ g).charpoly = (X - 1) ^ a * (X + 1) ^ b :=
  LinearMap.charpoly_eq_of_sq_eq_one (by rw [← map_pow, hg, map_one]) hab hχ

end Representation

namespace Representation

/-- Over an additively torsion-free commutative ring, subtracting a finite sum of scalar characters
from the trace of a finite free representation factors its characteristic polynomial. -/
theorem charpoly_eq_mul_prod_of_trace_eq_sub_sum {k G V W T : Type*}
    [CommRing k] [HasUniqueDiv k] [Monoid G] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Free k W]
    [Module.Finite k W] [Fintype T] {ρ : Representation k G V} {σ : Representation k G W}
    {ψ : T → G →* k}
    (htrace : ∀ g : G, LinearMap.trace k W (σ g) = LinearMap.trace k V (ρ g) - ∑ l : T, ψ l g)
    (g : G) :
    (ρ g).charpoly = (σ g).charpoly * ∏ l : T, (X - C (ψ l g)) := by
  classical
  rcases subsingleton_or_nontrivial k with _ | _
  · exact Subsingleton.elim _ _
  have : CharZero k := CharZero.of_hasUniqueDiv k k
  let D := (σ g).prodMap (Matrix.diagonal fun l : T ↦ ψ l g).mulVecLin
  have hdim : finrank k V = finrank k (W × (T → k)) := by
    have h1 := eq_sub_iff_add_eq.mp (htrace 1)
    simp only [map_one, LinearMap.trace_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h1
    rw [Module.finrank_prod, Module.finrank_pi]
    exact_mod_cast h1.symm
  have hDpow (m : ℕ) :
      D ^ m = (σ g ^ m).prodMap (Matrix.diagonal fun l ↦ ψ l g ^ m).mulVecLin := by
    simpa [D, ← Matrix.mulVecLin_pow, Matrix.diagonal_pow, Pi.pow_def] using
      (map_pow (LinearMap.prodMapRingHom k W (T → k))
        (σ g, (Matrix.diagonal fun l : T ↦ ψ l g).mulVecLin) m).symm
  have hpow : ∀ m, 0 < m → m ≤ finrank k V →
      LinearMap.trace k V (ρ g ^ m) = LinearMap.trace k (W × (T → k)) (D ^ m) := fun m _ _ ↦ by
    have hm := eq_sub_iff_add_eq.mp (htrace (g ^ m))
    simp only [map_pow] at hm
    rw [← hm, hDpow, LinearMap.trace_prodMap', LinearMap.trace_eq_matrix_trace k (Pi.basisFun k T)]
    simp [Matrix.trace]
  rw [LinearMap.charpoly_eq_of_trace_pow_eq hdim hpow, LinearMap.charpoly_prodMap,
    Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal]

end Representation
