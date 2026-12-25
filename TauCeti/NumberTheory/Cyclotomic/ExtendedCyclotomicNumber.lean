/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.Cyclotomic.CompatibleTower

import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.NumberTheory.Cyclotomic.NormRelation
import TauCeti.RingTheory.Norm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-extended cyclotomic numbers

Fix a compatible cyclotomic tower $`(\zeta_m)_m` in a field $`\Omega`, a subfield $`K` of $`\Omega`
and a positive integer $`p` (a prime in the applications). For $`m \ge 1` the *$`p`-extended
cyclotomic number* is the relative norm
$`c_m = N_{K(\zeta_{mp})/K(\zeta_m)}(1 - \zeta_{mp}) \in K(\zeta_m)`, which Rubin writes with a
tilde. Over $`K = \mathbb{Q}` these are the numbers from which Rubin builds the Euler system of
cyclotomic units: the extra norm from level $`mp` makes the family norm-compatible in the
$`p`-direction. In Rubin's $`\zeta - 1` normalization the same norm is
$`(-1)^{[K(\zeta_{mp}) : K(\zeta_m)]} \cdot c_m`.

When $`\Phi_{mp}` is irreducible over $`K` (for instance $`K = \mathbb{Q}`), the distribution
relation for $`1 - \zeta` computes $`c_m` at each level:

* if $`p \mid m`, then $`c_m = 1 - \zeta_m`;
* if $`p` is a prime not dividing $`m` and {forward_lean}`p * p' ≡ 1 [MOD m]`, then
  $`c_m \cdot (1 - \zeta_m^{p'}) = 1 - \zeta_m`, so for $`m > 1` the number $`c_m` is
  $`(1 - \zeta_m)^{1 - \sigma_p^{-1}}`; this is how the extra norm loses information when
  $`p \nmid m`, and it can make an individual $`c_m` a root of unity;
* $`c_1 = p` for $`p` prime.

The numbers $`c_m` satisfy the norm relations of an Euler system, again when the relevant cyclotomic
polynomial is irreducible over $`K`:

* if $`\mathcal{l} \mid mp`, then $`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) = c_m`; for
  $`\mathcal{l} = p` this is the tower relation $`N_{K(\zeta_{mp})/K(\zeta_m)}(c_{mp}) = c_m`;
* if $`\mathcal{l}` is a prime not dividing $`mp`, then
  $`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) \cdot \sigma_\ell^{-1}(c_m) = c_m`, where
  $`\sigma_{\mathcal{l}} \in \operatorname{Gal}(K(\zeta_m)/K)` is the arithmetic Frobenius
  $`\zeta_m \mapsto \zeta_m^{\mathcal{l}}`. Multiplicatively the norm is
  $`c_m^{1 - \sigma_{\mathcal{l}}^{-1}}`, with Euler polynomial $`1 - X`, and there is no exception
  at $`m = 1`.

Under the same irreducibility, the norm of $`c_m` down to $`K` is $`\Phi_{mp}(1)`. In particular
$`N_{K(\zeta_{p^k})/K}(c_{p^k}) = p` for every $`k`, so when $`K` has characteristic zero none of
the numbers $`c_{p^k}` is a root of unity: unlike the torsion numbers
$`(\zeta^{-1} - 1) / (\zeta - 1) = -\zeta^{-1}`, the family $`c` is not torsion.

## Main definitions

* {forward}`TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber`: the number
  $`c_m \in K(\zeta_m)`.

## Main results

* {forward}`TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_of_dvd`: $`c_m = 1 - \zeta_m`
  if $`p \mid m`.
* {forward}`TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd`:
  $`c_m \cdot (1 - \zeta_m^{p'}) = 1 - \zeta_m` if $`p` is a prime not dividing $`m`.
* {forward}`TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_one`: $`c_1 = p`.
* {forward}`TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber_ne_zero`: $`c_m \ne 0` unless
  $`m = p = 1`.
* {forward}`TauCeti.CompatibleCyclotomicTower.norm_zeta_mul_sub_one`: Rubin's normalization
  $`N(\zeta_{mp} - 1) = (-1)^{[K(\zeta_{mp}) : K(\zeta_m)]} \cdot c_m`.
* {forward}`TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_of_dvd`:
  $`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) = c_m` if $`\mathcal{l} \mid mp`.
* {forward}`TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_self`: the tower
  relation $`N_{K(\zeta_{mp})/K(\zeta_m)}(c_{mp}) = c_m`.
* {forward (full := TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply)}`norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply`
  and its quotient form
  {forward (full := TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply)}`norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply`
  (in the namespace {name}`TauCeti.CompatibleCyclotomicTower`): the auxiliary-prime relation
  $`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) = c_m^{1 - \sigma_\ell^{-1}}` for a prime
  $`\mathcal{l} \nmid mp`.
* {forward}`TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber`:
  $`N_{K(\zeta_m)/K}(c_m) = \Phi_{mp}(1)`.
* {forward}`TauCeti.CompatibleCyclotomicTower.not_isOfFinOrder_extendedCyclotomicNumber_pow`:
  $`c_{p^k}` is not a root of unity.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Chapter III, §2.1 and Remark 2.1.
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_,
  arXiv:2309.15692v2, §10.5.
-/

public section

noncomputable section

open IntermediateField Polynomial

namespace TauCeti.CompatibleCyclotomicTower

variable {Ω : Type*} [Field Ω] (T : CompatibleCyclotomicTower Ω)
variable (K : Type*) [Field K] [Algebra K Ω] (p : ℕ) [NeZero p]

/-- The *{lean}`p`-extended cyclotomic number* $`c_m = N_{K(\zeta_{mp})/K(\zeta_m)}(1 - \zeta_{mp})`
of a compatible cyclotomic tower, an element of $`K(\zeta_m)`. Here $`K(\zeta_{mp})` is a
$`K(\zeta_m)`-algebra through the inclusion of fields of the tower. -/
def extendedCyclotomicNumber (m : ℕ) [NeZero m] : T.field K m :=
  letI := T.fieldAlgebra K (dvd_mul_right m p)
  Algebra.norm (T.field K m) (1 - T.zeta K (m * p))

variable (m : ℕ) [NeZero m]

theorem extendedCyclotomicNumber_def :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    T.extendedCyclotomicNumber K p m = Algebra.norm (T.field K m) (1 - T.zeta K (m * p)) :=
  (rfl)

/-- $`c_m` is nonzero unless $`m = p = 1`, in which case it is $`1 - \zeta_1 = 0`. -/
theorem extendedCyclotomicNumber_ne_zero (h : m * p ≠ 1) :
    T.extendedCyclotomicNumber K p m ≠ 0 := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.finite_fieldAlgebra K (dvd_mul_right m p)
  rw [extendedCyclotomicNumber_def, ne_eq, Algebra.norm_eq_zero_iff, sub_eq_zero]
  refine fun h1 ↦ (T.isPrimitiveRoot_zeta K (m * p)).ne_one ?_ h1.symm
  have := NeZero.ne (m * p)
  omega

/-- *Rubin's normalization.* The relative norm of $`\zeta_{mp} - 1` is $`c_m` up to the sign
$`(-1)^{[K(\zeta_{mp}) : K(\zeta_m)]}`. -/
theorem norm_zeta_mul_sub_one :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    Algebra.norm (T.field K m) (T.zeta K (m * p) - 1) =
      (-1) ^ Module.finrank (T.field K m) (T.field K (m * p)) *
        T.extendedCyclotomicNumber K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  rw [← neg_sub, Algebra.norm_neg, extendedCyclotomicNumber_def]

variable {p}

/-- *$`c_m` when $`p \mid m`*: if {lean}`p` divides {lean}`m`, then $`c_m = 1 - \zeta_m`, provided
$`\Phi_{mp}` is irreducible over {lean}`K`. -/
theorem extendedCyclotomicNumber_of_dvd (hirr : Irreducible (cyclotomic (m * p) K)) (h : p ∣ m) :
    T.extendedCyclotomicNumber K p m = 1 - T.zeta K m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  exact (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_of_dvd hirr
    (by rw [T.algebraMap_zeta K, Nat.mul_div_cancel_left p (NeZero.pos m)]) h

/-- *$`c_m` when $`p \nmid m`*: if the prime {lean}`p` does not divide {lean}`m` and
{lean}`p * p' ≡ 1 [MOD m]`, then $`c_m \cdot (1 - \zeta_m^{p'}) = 1 - \zeta_m`, provided
$`\Phi_{mp}` is irreducible over {lean}`K`. Here $`\zeta_m^{p'}` is the image of $`\zeta_m` under
the inverse of the arithmetic Frobenius at {lean}`p`, so for $`m > 1` this says
$`c_m = (1 - \zeta_m)^{1 - \sigma_p^{-1}}`. -/
theorem extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd [Fact p.Prime]
    (hirr : Irreducible (cyclotomic (m * p) K)) (h : ¬p ∣ m) {p' : ℕ} (hp' : p * p' ≡ 1 [MOD m]) :
    T.extendedCyclotomicNumber K p m * (1 - T.zeta K m ^ p') = 1 - T.zeta K m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  exact (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_mul_one_sub_pow_of_not_dvd hirr
    (by rw [T.algebraMap_zeta K, Nat.mul_div_cancel_left p (NeZero.pos m)]) h hp'

/-! ### Norm relations

Along the square $`K(\zeta_m) \subseteq K(\zeta_{mp})`,
$`K(\zeta_{m\ell}) \subseteq K(\zeta_{m\ell p})`, the norm relations for $`1 - \zeta`
({name}`IsPrimitiveRoot.norm_norm_one_sub_of_dvd` and
{name}`IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply`) become norm relations
between the numbers $`c_{m\ell}` and $`c_m`. These are the norm relations of the Euler system of
cyclotomic units, with Euler polynomial $`1 - X` at every prime $`\mathcal{l} \nmid mp`. -/

/-! The square has top field $`K(\zeta_{m\ell p})`, which
{name}`IsPrimitiveRoot.norm_norm_one_sub_of_dvd` and
{name}`IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply` see as the $`mp\ell`-th
cyclotomic extension of $`K` over $`K(\zeta_{mp})`. The following private facts do this reindexing.
-/

section Reindex

variable (p)

/-- $`K(\zeta_{m\ell p})` is the $`mp\ell`-th cyclotomic extension of {lean}`K`. -/
private theorem isCyclotomicExtension_mul_mul_comm (ℓ : ℕ) [NeZero ℓ] :
    IsCyclotomicExtension {m * p * ℓ} K (T.field K (m * ℓ * p)) :=
  mul_right_comm m ℓ p ▸ inferInstance

/-- $`\zeta_{m\ell p}` is a primitive $`mp\ell`-th root of unity. -/
private theorem isPrimitiveRoot_zeta_mul_mul_comm (ℓ : ℕ) [NeZero ℓ] :
    IsPrimitiveRoot (T.zeta K (m * ℓ * p)) (m * p * ℓ) :=
  mul_right_comm m ℓ p ▸ T.isPrimitiveRoot_zeta K _

/-- The inclusion $`K(\zeta_{mp}) \to K(\zeta_{m\ell p})` sends $`\zeta_{mp}` to
$`\zeta_{m\ell p}^{\ell}`. -/
private theorem algebraMap_zeta_mul_mul_comm (ℓ : ℕ) [NeZero ℓ] :
    letI := T.fieldAlgebra K (mul_dvd_mul_right (dvd_mul_right m ℓ) p)
    algebraMap (T.field K (m * p)) (T.field K (m * ℓ * p)) (T.zeta K (m * p)) =
      T.zeta K (m * ℓ * p) ^ ℓ := by
  rw [T.algebraMap_zeta K]
  congr 1
  rw [mul_right_comm, Nat.mul_div_cancel_left ℓ (NeZero.pos (m * p))]

end Reindex

/-- *The norm relation when $`\mathcal{l} \mid mp`*: if {lean}`ℓ` divides $`m \cdot p`, then
$`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) = c_m`, provided $`\Phi_{m\ell p}` is irreducible over
{lean}`K`. This covers every prime $`\mathcal{l} \mid m` and, for $`\mathcal{l} = p`, the tower
relation {forward}`TauCeti.CompatibleCyclotomicTower.norm_extendedCyclotomicNumber_mul_self`. -/
theorem norm_extendedCyclotomicNumber_mul_of_dvd {ℓ : ℕ} [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) =
      T.extendedCyclotomicNumber K p m := by
  -- Apply the norm relation for `1 - ζ_{mℓp}` with `M = K(ζ_{mp})`, `N = K(ζ_{mℓp})` and the
  -- intermediate field `K(ζ_{mℓ})` of `N / K(ζ_m)`.
  have hmp : m * p ∣ m * ℓ * p := mul_dvd_mul_right (dvd_mul_right m ℓ) p
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  let _ := T.fieldAlgebra K (dvd_mul_right (m * ℓ) p)
  let _ := T.fieldAlgebra K hmp
  let _ := T.fieldAlgebra K ((dvd_mul_right m p).trans hmp)
  have := T.isScalarTower_fieldAlgebra K hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m p) hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m ℓ) (dvd_mul_right (m * ℓ) p)
  have := T.isCyclotomicExtension_mul_mul_comm K p m ℓ
  rw [extendedCyclotomicNumber_def, extendedCyclotomicNumber_def]
  exact (T.isPrimitiveRoot_zeta_mul_mul_comm K p m ℓ).norm_norm_one_sub_of_dvd
    (mul_right_comm m ℓ p ▸ hirr) (T.algebraMap_zeta_mul_mul_comm K p m ℓ) h

/-- *The tower relation* $`N_{K(\zeta_{mp})/K(\zeta_m)}(c_{mp}) = c_m`, provided $`\Phi_{mp^2}` is
irreducible over {lean}`K`. This is the norm compatibility of the family $`c` in the
{lean}`p`-direction; no Euler factor appears. -/
theorem norm_extendedCyclotomicNumber_mul_self (hirr : Irreducible (cyclotomic (m * p * p) K)) :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * p)) =
      T.extendedCyclotomicNumber K p m :=
  T.norm_extendedCyclotomicNumber_mul_of_dvd K m hirr (dvd_mul_left p m)

/-- *The auxiliary-prime relation with the arithmetic Frobenius*: for a prime {lean}`ℓ` coprime to
{lean}`m` and to {lean}`p`,
$`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) \cdot \sigma_\ell^{-1}(c_m) = c_m`, provided
$`\Phi_{m\ell p}` is irreducible over {lean}`K`. Here
$`\sigma_{\mathcal{l}} \in \operatorname{Gal}(K(\zeta_m)/K)` is the arithmetic Frobenius
$`\zeta_m \mapsto \zeta_m^{\mathcal{l}}`, whose inverse is the image of
$`\ell^{-1} \in (\operatorname{ZMod}(m))^\times` under the inverse (symm) of
{name}`IsCyclotomicExtension.autEquivPow` applied to {lean}`h`. Multiplicatively,
$`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) = c_m^{1 - \sigma_\ell^{-1}}`. The case $`m = 1` is
included: then $`\sigma_{\mathcal{l}} = 1`, so $`c_{\mathcal{l}}` has norm $`1` down to
$`K(\zeta_1) = K` whenever $`c_1 \ne 0`. -/
theorem norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply {ℓ : ℕ} [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : Irreducible (cyclotomic m K))
    (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) *
        (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
          (T.extendedCyclotomicNumber K p m) =
      T.extendedCyclotomicNumber K p m := by
  -- The same square as in `norm_extendedCyclotomicNumber_mul_of_dvd`.
  have hmp : m * p ∣ m * ℓ * p := mul_dvd_mul_right (dvd_mul_right m ℓ) p
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  let _ := T.fieldAlgebra K (dvd_mul_right (m * ℓ) p)
  let _ := T.fieldAlgebra K hmp
  let _ := T.fieldAlgebra K ((dvd_mul_right m p).trans hmp)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m p) hmp
  have := T.isScalarTower_fieldAlgebra_fieldAlgebra K (dvd_mul_right m ℓ) (dvd_mul_right (m * ℓ) p)
  have := T.isCyclotomicExtension_mul_mul_comm K p m ℓ
  rw [extendedCyclotomicNumber_def, extendedCyclotomicNumber_def]
  exact IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply
    (mul_right_comm m ℓ p ▸ hirr) (T.isPrimitiveRoot_zeta_mul_mul_comm K p m ℓ)
    (T.algebraMap_zeta_mul_mul_comm K p m ℓ) h (dvd_mul_right m p) (Nat.Coprime.mul_right hcop hp)

/-- *The auxiliary-prime relation as a quotient*: in the setting of
{name}`norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply`,
$`N_{K(\zeta_{m\ell})/K(\zeta_m)}(c_{m\ell}) = c_m / \sigma_\ell^{-1}(c_m)` whenever
$`m \cdot p \ne 1`. -/
theorem norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply {ℓ : ℕ}
    [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (h : Irreducible (cyclotomic m K)) (hcop : ℓ.Coprime m) (hp : ℓ.Coprime p) (hmp : m * p ≠ 1) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    Algebra.norm (T.field K m) (T.extendedCyclotomicNumber K p (m * ℓ)) =
      T.extendedCyclotomicNumber K p m /
        (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
          (T.extendedCyclotomicNumber K p m) :=
  eq_div_of_mul_eq (by simpa using T.extendedCyclotomicNumber_ne_zero K p m hmp)
    (T.norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply K m hirr h hcop hp)

/-- *The norm of $`c_m` down to {lean}`K` is $`\Phi_{mp}(1)`*, when $`\Phi_{mp}` is irreducible over
{lean}`K`. -/
theorem norm_extendedCyclotomicNumber (hirr : Irreducible (cyclotomic (m * p) K)) :
    Algebra.norm K (T.extendedCyclotomicNumber K p m) = (cyclotomic (m * p) K).eval 1 := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have := T.isScalarTower_fieldAlgebra K (dvd_mul_right m p)
  rw [extendedCyclotomicNumber_def, Algebra.norm_norm,
    (T.isPrimitiveRoot_zeta K (m * p)).norm_one_sub_eq_eval_cyclotomic hirr]

/-- *The conductor-one value* $`c_1 = p`, for a prime {lean}`p` with $`\Phi_p` irreducible over
{lean}`K`. -/
theorem extendedCyclotomicNumber_one [Fact p.Prime] (hirr : Irreducible (cyclotomic p K)) :
    T.extendedCyclotomicNumber K p 1 = p := by
  -- `K(ζ_1) = K`, so `c_1` is the image of its own norm down to `K`, which is `Φ_p(1) = p`.
  obtain ⟨a, ha⟩ : (T.extendedCyclotomicNumber K p 1 : Ω) ∈ (⊥ : IntermediateField K Ω) :=
    T.field_one K ▸ (T.extendedCyclotomicNumber K p 1).property
  have hx : T.extendedCyclotomicNumber K p 1 = algebraMap K (T.field K 1) a := Subtype.ext ha.symm
  have hnorm := T.norm_extendedCyclotomicNumber K 1 (by rwa [one_mul])
  rw [one_mul, eval_one_cyclotomic_prime, hx, Algebra.norm_algebraMap,
    finrank_eq_one_iff.2 (T.field_one K), pow_one] at hnorm
  rw [hx, hnorm, map_natCast]

/-- *The {lean}`p`-power cyclotomic numbers have norm {lean}`p`*:
$`N_{K(\zeta_{p^k})/K}(c_{p^k}) = p` for every {lean}`k`, for a prime {lean}`p` with
$`\Phi_{p^{k+1}}` irreducible over {lean}`K`. -/
theorem norm_extendedCyclotomicNumber_pow [Fact p.Prime] (k : ℕ)
    (hirr : Irreducible (cyclotomic (p ^ (k + 1)) K)) :
    Algebra.norm K (T.extendedCyclotomicNumber K p (p ^ k)) = p := by
  rw [T.norm_extendedCyclotomicNumber K _ (by rwa [← pow_succ]), ← pow_succ,
    eval_one_cyclotomic_prime_pow]

/-- *The cyclotomic family is not torsion*: when {lean}`K` has characteristic zero, no $`c_{p^k}` is
a root of unity, since its norm down to {lean}`K` is {lean}`p`. In contrast, an individual $`c_m`
with $`p \nmid m` can be a root of unity. -/
theorem not_isOfFinOrder_extendedCyclotomicNumber_pow [CharZero K] [Fact p.Prime] (k : ℕ)
    (hirr : Irreducible (cyclotomic (p ^ (k + 1)) K)) :
    ¬IsOfFinOrder (T.extendedCyclotomicNumber K p (p ^ k)) := by
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have := congrArg (Algebra.norm K) hpow
  rw [map_pow, map_one, T.norm_extendedCyclotomicNumber_pow K k hirr, ← Nat.cast_pow,
    Nat.cast_eq_one, Nat.pow_eq_one] at this
  have := (Fact.out : p.Prime).one_lt
  omega

end TauCeti.CompatibleCyclotomicTower

/-! For $`p = 3`, $`c_1 = 3`; for $`p = 5`, $`c_5 = 1 - \zeta_5` and $`c_3 = -\zeta_3`, a root of
unity. -/

section Examples

variable {Ω : Type*} [Field Ω] [CharZero Ω] (T : TauCeti.CompatibleCyclotomicTower Ω)

example : T.extendedCyclotomicNumber ℚ 3 1 = 3 :=
  T.extendedCyclotomicNumber_one ℚ (cyclotomic.irreducible_rat (by norm_num))

example : T.extendedCyclotomicNumber ℚ 5 5 = 1 - T.zeta ℚ 5 :=
  T.extendedCyclotomicNumber_of_dvd ℚ 5 (cyclotomic.irreducible_rat (by norm_num)) dvd_rfl

example : T.extendedCyclotomicNumber ℚ 5 3 = -T.zeta ℚ 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := T.extendedCyclotomicNumber_mul_one_sub_pow_of_not_dvd ℚ (p := 5) 3
    (cyclotomic.irreducible_rat (by norm_num)) (by norm_num) (p' := 2) (by decide)
  have hζ := T.isPrimitiveRoot_zeta ℚ 3
  have hne : 1 - T.zeta ℚ 3 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (by norm_num)).symm
  apply mul_right_cancel₀ hne
  -- Multiply `c_3 * (1 - ζ_3 ^ 2) = 1 - ζ_3` by `-ζ_3` and use `ζ_3 ^ 3 = 1`.
  linear_combination (-T.zeta ℚ 3) * h - T.extendedCyclotomicNumber ℚ 5 3 * hζ.pow_eq_one

/-! For $`p = 5`, $`m = 1` and $`\mathcal{l} = 2`, the Frobenius $`\sigma_2` of
$`K(\zeta_1) = \mathbb{Q}` is trivial, so the auxiliary-prime relation says that $`c_2` has norm
$`1`. -/

example :
    letI := T.fieldAlgebra ℚ (dvd_mul_right 1 2)
    Algebra.norm (T.field ℚ 1) (T.extendedCyclotomicNumber ℚ 5 (1 * 2)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne := T.extendedCyclotomicNumber_ne_zero ℚ 5 1 (by norm_num)
  rw [T.norm_extendedCyclotomicNumber_mul_eq_div_autEquivPow_symm_inv_apply ℚ 1
      (cyclotomic.irreducible_rat (by norm_num)) (cyclotomic.irreducible_rat one_pos)
      (Nat.coprime_one_right 2) (by norm_num) (by norm_num),
    Subsingleton.elim (ZMod.unitOfCoprime 2 _)⁻¹ 1, map_one, AlgEquiv.one_apply, div_self hne]

end Examples
