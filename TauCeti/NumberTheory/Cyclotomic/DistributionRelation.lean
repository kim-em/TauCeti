/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.Data.ZMod.Units
import TauCeti.FieldTheory.Minpoly
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.RingTheory.Adjoin.Pow
import TauCeti.RingTheory.Norm.Basic
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# The distribution relation for $`1 - \zeta`

Let $`K = F(\mu_m) \subseteq L = F(\mu_{m\ell})` be cyclotomic extensions of a field $`F` over which
$`\Phi_{m\ell}` is irreducible (for instance $`F = \mathbb{Q}`). Let $`\zeta \in L` be a primitive
$`m\ell`-th root of unity and $`\eta \in K` with $`\eta = \zeta^{\mathcal{l}}`, a primitive $`m`-th
root of unity. This file computes the minimal polynomial of $`\zeta` over $`K` and the relative norm
of $`1 - \zeta`:

* if $`\mathcal{l} \mid m` (for any $`\mathcal{l}`, not necessarily prime), then
  $`[L : K] = \mathcal{l}`, the minimal polynomial is $`X^{\mathcal{l}} - \eta`, and
  $`N_{L/K}(1 - \zeta) = 1 - \eta`. More generally, for every $`b` prime to $`\mathcal{l}` the power
  $`\zeta^b` generates $`L` over $`K`, its minimal polynomial is $`X^{\mathcal{l}} - \eta^b`, and
  $`N_{L/K}(1 - \zeta^b) = 1 - \eta^b`; finally
  $`N_{L/K}(\zeta) = (-1)^{\mathcal{l} + 1} \cdot \eta`;
* if $`\mathcal{l}` is prime, $`\mathcal{l} \nmid m` and {forward_lean}`ℓ * ℓ' ≡ 1 [MOD m]`, then
  $`[L : K] = \mathcal{l} - 1`, the minimal polynomial times $`X - \eta^{\ell'}` is
  $`X^{\mathcal{l}} - \eta`, and $`N_{L/K}(1 - \zeta) \cdot (1 - \eta^{\ell'}) = 1 - \eta`. Here
  $`\eta^{\ell'}` is the image of $`\eta` under the inverse of the arithmetic Frobenius
  $`\sigma_{\mathcal{l}} : \eta \mapsto \eta^{\mathcal{l}}`, so the relation reads
  $`N_{L/K}(1 - \zeta) = (1 - \eta)^{1 - \sigma_{\mathcal{l}}^{-1}}` for $`m > 1`.

These are the norm relations satisfied by the cyclotomic numbers $`1 - \zeta_n`, the starting point
of the Euler system of cyclotomic units. The relations hold for every prime $`\mathcal{l}`,
including $`\mathcal{l} = 2`, in the $`1 - \zeta` normalization. In the normalization $`\zeta - 1`
they acquire the sign $`(-1)^{[L : K]}`, recorded in {forward}`IsPrimitiveRoot.norm_sub_one_of_dvd`
and {forward}`IsPrimitiveRoot.norm_sub_one_mul_pow_sub_one_of_not_dvd`. Finally, the norm of
$`1 - \zeta` for a primitive $`n`-th root of unity over a field where $`\Phi_n` is irreducible is
$`\Phi_n(1)`, and equals $`\mathcal{l}` when $`n = \mathcal{l}` is prime; unlike the $`\zeta - 1`
form, this needs no exception at $`\mathcal{l} = 2`.

## Main results

* {forward}`IsPrimitiveRoot.norm_one_sub_eq_eval_minpoly`: $`N(1 - \zeta)` is the value at $`1` of
  the minimal polynomial of $`\zeta`, for any cyclotomic extension.
* {forward}`IsPrimitiveRoot.norm_one_sub_eq_eval_cyclotomic`,
  {forward}`IsPrimitiveRoot.norm_one_sub_of_prime`: $`N(1 - \zeta_n) = \Phi_n(1)`, and
  $`N(1 - \zeta_{\mathcal{l}}) = \mathcal{l}` for every prime $`\mathcal{l}`.
* {forward}`IsPrimitiveRoot.minpoly_eq_X_pow_sub_C_of_dvd`,
  {forward}`IsPrimitiveRoot.minpoly_mul_X_sub_C_of_not_dvd`: the minimal polynomial of
  $`\zeta_{m\ell}` over $`F(\mu_m)`.
* {forward}`IsCyclotomicExtension.finrank_eq_of_dvd`,
  {forward}`IsCyclotomicExtension.finrank_eq_of_prime_not_dvd`: $`[F(\mu_{m\ell}) : F(\mu_m)]`.
* {forward}`TauCeti.irreducible_cyclotomic_of_dvd`: if $`\Phi_n` is irreducible over $`F` with
  $`n \ne 0` in $`F`, then so is $`\Phi_m` for every $`m \mid n`.
* {forward}`IsPrimitiveRoot.norm_one_sub_of_dvd`,
  {forward}`IsPrimitiveRoot.norm_one_sub_mul_one_sub_pow_of_not_dvd` and
  {forward}`IsPrimitiveRoot.norm_one_sub_eq_div_of_not_dvd`: the distribution relation.
* {forward}`IsPrimitiveRoot.adjoin_pow_eq_top_of_coprime`,
  {forward}`IsPrimitiveRoot.minpoly_pow_eq_X_pow_sub_C_of_dvd`,
  {forward}`IsPrimitiveRoot.norm_algebraMap_sub_pow_of_dvd` and
  {forward}`IsPrimitiveRoot.norm_one_sub_pow_of_dvd`: the powers $`\zeta^b` with $`b` prime to
  $`\mathcal{l}` when $`\mathcal{l} \mid m`, and {forward}`IsPrimitiveRoot.norm_of_dvd`, the norm of
  $`\zeta` itself, with {forward}`IsPrimitiveRoot.norm_of_dvd_of_odd` for odd $`\mathcal{l}`.
* {forward}`IsPrimitiveRoot.norm_one_sub_mul_autEquivPow_symm_inv_apply`: the same relation with the
  inverse arithmetic Frobenius given by {name}`IsCyclotomicExtension.autEquivPow`.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Chapter III, §2.1, display (2).
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_,
  arXiv:2309.15692v2, §10.2, proof of Lemma 10.3.
-/

public section

open Polynomial

namespace IsPrimitiveRoot

section Conductor

variable {K L : Type*} [Field K] [CommRing L] [IsDomain L] [Algebra K L] {n : ℕ} [NeZero n]
  {ζ : L}

/-- The norm of $`1 - \zeta` for a primitive {lean}`n`-th root of unity {lean}`ζ` generating
$`L / K` is the value at $`1` of the minimal polynomial of {lean}`ζ`. No irreducibility of $`\Phi_n`
over {lean}`K` is needed. -/
theorem norm_one_sub_eq_eval_minpoly [IsCyclotomicExtension {n} K L]
    (hζ : IsPrimitiveRoot ζ n) : Algebra.norm K (1 - ζ) = (minpoly K ζ).eval 1 := by
  have h := (hζ.powerBasis K).norm_algebraMap_sub_gen 1
  rwa [map_one, powerBasis_gen] at h

/-- The norm of $`1 - \zeta` for a primitive {lean}`n`-th root of unity {lean}`ζ` generating
$`L / K` is $`\Phi_n(1)`, when $`\Phi_n` is irreducible over {lean}`K`. Unlike Mathlib's
{name}`IsPrimitiveRoot.sub_one_norm_eq_eval_cyclotomic` for $`\zeta - 1`, no condition $`2 < n` is
needed. -/
theorem norm_one_sub_eq_eval_cyclotomic [IsCyclotomicExtension {n} K L]
    (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    Algebra.norm K (1 - ζ) = (cyclotomic n K).eval 1 := by
  have := IsCyclotomicExtension.neZero' n K L
  rw [hζ.norm_one_sub_eq_eval_minpoly, ← hζ.minpoly_eq_cyclotomic_of_irreducible hirr]

/-- *The norm of $`1 - \zeta_{\mathcal{l}}` is {lean}`ℓ`* for every prime {lean}`ℓ`, including
$`\mathcal{l} = 2`, when $`\Phi_{\mathcal{l}}` is irreducible over {lean}`K`. -/
theorem norm_one_sub_of_prime {ℓ : ℕ} [Fact ℓ.Prime] [IsCyclotomicExtension {ℓ} K L]
    (hζ : IsPrimitiveRoot ζ ℓ) (hirr : Irreducible (cyclotomic ℓ K)) :
    Algebra.norm K (1 - ζ) = ℓ := by
  rw [hζ.norm_one_sub_eq_eval_cyclotomic hirr, eval_one_cyclotomic_prime]

/-- The norm of $`\zeta_{\mathcal{l}} - 1` is $`(-1)^{\mathcal{l} - 1} \cdot \mathcal{l}` for every
prime {lean}`ℓ`, when $`\Phi_{\mathcal{l}}` is irreducible over {lean}`K`. For odd {lean}`ℓ` the
sign is $`1`, as in Mathlib's {name}`IsPrimitiveRoot.norm_sub_one_of_prime_ne_two'`; for
$`\mathcal{l} = 2` it is $`-1`. -/
theorem norm_sub_one_of_prime {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [IsCyclotomicExtension {ℓ} K L]
    (hζ : IsPrimitiveRoot ζ ℓ) (hirr : Irreducible (cyclotomic ℓ K)) :
    Algebra.norm K (ζ - 1) = (-1) ^ (ℓ - 1) * ℓ := by
  rw [← neg_sub, Algebra.norm_neg, hζ.norm_one_sub_of_prime hirr,
    IsCyclotomicExtension.finrank L hirr, Nat.totient_prime hℓ.out]

end Conductor

end IsPrimitiveRoot

variable {F K L : Type*} [Field F] [Field K] [CommRing L] [IsDomain L] [Algebra F K] [Algebra F L]
  [Algebra K L] [IsScalarTower F K L] {m ℓ : ℕ} [NeZero m]
  [IsCyclotomicExtension {m} F K] [IsCyclotomicExtension {m * ℓ} F L]

namespace IsCyclotomicExtension

/-- The degree bound $`\varphi(m\ell) \le \varphi(m) [L : K]`, from $`[L : F] = \varphi(m\ell)` and
$`[K : F] \le \varphi(m)`.
-/
private theorem totient_mul_le_totient_mul_finrank [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ) F)) :
    (m * ℓ).totient ≤ m.totient * Module.finrank K L := by
  have : IsCyclotomicExtension {m * ℓ} K L := tower_top F K L
  have := finiteDimensional {m} F K
  have := finiteDimensional {m * ℓ} K L
  rw [← finrank L hirr, ← Module.finrank_mul_finrank F K L]
  exact Nat.mul_le_mul_right _ (finrank_le_totient F K)

include F in
omit [IsScalarTower F K L] in
/-- A primitive $`m \cdot \mathcal{l}`-th root of unity of {lean}`L` whose {lean}`ℓ`-th power comes
from {lean}`K`. -/
private theorem exists_isPrimitiveRoot_algebraMap_eq_pow [NeZero ℓ] :
    ∃ ζ : L, ∃ η : K, IsPrimitiveRoot ζ (m * ℓ) ∧ algebraMap K L η = ζ ^ ℓ := by
  have hζ := zeta_spec (m * ℓ) F L
  have hz := (zeta_spec m F K).map_of_injective (algebraMap K L).injective
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := zeta (m * ℓ) F L ^ ℓ)
    (by rw [← pow_mul, mul_comm ℓ, hζ.pow_eq_one])
  exact ⟨_, _, hζ, by rw [map_pow, hi]⟩

end IsCyclotomicExtension

namespace IsPrimitiveRoot

variable {ζ : L} {η : K}

/-- *The minimal polynomial of a cyclotomic step when $`\mathcal{l} \mid m`.* If {lean}`ℓ` divides
{lean}`m`, then the minimal polynomial of $`\zeta = \zeta_{m\ell}` over $`K = F(\mu_m)` is
$`X^{\mathcal{l}} - \eta`, where $`\eta = \zeta^{\mathcal{l}}`. -/
theorem minpoly_eq_X_pow_sub_C_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) :
    minpoly K ζ = X ^ ℓ - C η := by
  have hℓ : 0 < ℓ := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos m)
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  refine TauCeti.Algebra.minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq hℓ.ne' hη.symm
    (le_antisymm ?_ ?_)
  · -- `ζ` is a root of `X ^ ℓ - η`.
    simpa using natDegree_le_of_dvd (minpoly.dvd K ζ (by simp [hη])) (X_pow_sub_C_ne_zero hℓ η)
  · -- The degree count `φ(mℓ) = ℓ φ(m) ≤ φ(m) [L : K]` gives `ℓ ≤ [L : K] = deg (minpoly K ζ)`.
    have h := IsCyclotomicExtension.totient_mul_le_totient_mul_finrank (K := K) (L := L) hirr
    rw [mul_comm m ℓ, Nat.totient_mul_of_dvd hdvd, mul_comm ℓ,
      hζ.finrank_eq_natDegree_minpoly] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.totient_pos.2 (NeZero.pos m))

section Prime

variable [hℓ : Fact ℓ.Prime]

/-- *The minimal polynomial of a cyclotomic step when $`\mathcal{l} \nmid m`.* If the prime
{lean}`ℓ` does not divide {lean}`m` and {lean}`ℓ * ℓ' ≡ 1 [MOD m]`, then {lean}`η ^ ℓ'` is the
{lean}`ℓ`-th root of $`\eta = \zeta^{\mathcal{l}}` of order dividing {lean}`m`, and the minimal
polynomial of $`\zeta = \zeta_{m\ell}` over $`K = F(\mu_m)` is the quotient of
$`X^{\mathcal{l}} - \eta` by $`X - \eta^{\ell'}`. For $`m = 1` it is
$`\Phi_{\mathcal{l}} = (X^{\mathcal{l}} - 1) / (X - 1)`. -/
theorem minpoly_mul_X_sub_C_of_not_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ¬ℓ ∣ m) {ℓ' : ℕ}
    (hℓ' : ℓ * ℓ' ≡ 1 [MOD m]) :
    minpoly K ζ * (X - C (η ^ ℓ')) = X ^ ℓ - C η := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have hηm := (of_algebraMap_eq_pow hζ hη).pow_eq_one
  -- `η ^ ℓ'` is a root of `X ^ ℓ - η`, which therefore factors as `(X - η ^ ℓ') * g`.
  have hroot : (X ^ ℓ - C η).IsRoot (η ^ ℓ') := by
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, ← pow_mul, mul_comm ℓ',
      pow_eq_pow_of_modEq hℓ' hηm, pow_one, sub_self]
  set g := (X ^ ℓ - C η) /ₘ (X - C (η ^ ℓ'))
  have hg : (X - C (η ^ ℓ')) * g = X ^ ℓ - C η := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hgmon : g.Monic :=
    (monic_X_sub_C _).of_mul_monic_left (hg ▸ monic_X_pow_sub_C η hℓ.out.ne_zero)
  -- `ζ` is not `η ^ ℓ'`, whose `m`-th power is `1`, so `ζ` is a root of `g`.
  have hgζ : aeval ζ g = 0 := by
    have h0 : aeval ζ (X ^ ℓ - C η) = 0 := by simp [hη]
    rw [← hg, map_mul] at h0
    refine (mul_eq_zero.1 h0).resolve_left ?_
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero]
    intro h
    refine hζ.pow_ne_one_of_pos_of_lt (NeZero.ne m)
      (lt_mul_of_one_lt_right (NeZero.pos m) hℓ.out.one_lt) ?_
    rw [h, ← map_pow, ← pow_mul, mul_comm, pow_mul, hηm, one_pow, map_one]
  -- The degree count `φ(mℓ) = φ(m) (ℓ - 1) ≤ φ(m) [L : K]` forces `minpoly K ζ = g`.
  have hdeg : g.natDegree ≤ (minpoly K ζ).natDegree := by
    have h := IsCyclotomicExtension.totient_mul_le_totient_mul_finrank (K := K) (L := L) hirr
    rw [Nat.totient_mul ((hℓ.out.coprime_iff_not_dvd.2 hdvd).symm), Nat.totient_prime hℓ.out,
      hζ.finrank_eq_natDegree_minpoly] at h
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_pow_sub_C, natDegree_X_sub_C]
    exact Nat.le_of_mul_le_mul_left h (Nat.totient_pos.2 (NeZero.pos m))
  rw [← eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (hζ.isIntegral (A := K) (NeZero.pos _))) hgmon (minpoly.dvd K ζ hgζ) hdeg,
    mul_comm, hg]

end Prime

end IsPrimitiveRoot

namespace IsCyclotomicExtension

variable (K L)

/-- *The degree of a cyclotomic step when $`\mathcal{l} \mid m`*:
$`[F(\mu_{m\ell}) : F(\mu_m)] = \ell` for every {lean}`ℓ` dividing {lean}`m`, when $`\Phi_{m\ell}`
is irreducible over {lean}`F`. -/
theorem finrank_eq_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F)) (hdvd : ℓ ∣ m) :
    Module.finrank K L = ℓ := by
  have : NeZero ℓ := ⟨(Nat.pos_of_dvd_of_pos hdvd (NeZero.pos m)).ne'⟩
  have : IsCyclotomicExtension {m * ℓ} K L := tower_top F K L
  obtain ⟨ζ, η, hζ, hη⟩ :=
    exists_isPrimitiveRoot_algebraMap_eq_pow (F := F) (K := K) (L := L) (m := m) (ℓ := ℓ)
  rw [hζ.finrank_eq_natDegree_minpoly, hζ.minpoly_eq_X_pow_sub_C_of_dvd hirr hη hdvd,
    natDegree_X_pow_sub_C]

section Prime

variable [hℓ : Fact ℓ.Prime]

/-- *The degree of a cyclotomic step when $`\mathcal{l} \nmid m`*:
$`[F(\mu_{m\ell}) : F(\mu_m)] = \ell - 1` for a prime {lean}`ℓ` not dividing {lean}`m`, when
$`\Phi_{m\ell}` is irreducible over {lean}`F`. -/
theorem finrank_eq_of_prime_not_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hdvd : ¬ℓ ∣ m) : Module.finrank K L = ℓ - 1 := by
  have : IsCyclotomicExtension {m * ℓ} K L := tower_top F K L
  obtain ⟨ζ, η, hζ, hη⟩ :=
    exists_isPrimitiveRoot_algebraMap_eq_pow (F := F) (K := K) (L := L) (m := m) (ℓ := ℓ)
  have h := congrArg natDegree (hζ.minpoly_mul_X_sub_C_of_not_dvd hirr hη hdvd
    (ZMod.mul_val_inv_modEq_one (hℓ.out.coprime_iff_not_dvd.2 hdvd)))
  rw [natDegree_mul (minpoly.ne_zero (hζ.isIntegral (A := K) (NeZero.pos _)))
    (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_pow_sub_C] at h
  rw [hζ.finrank_eq_natDegree_minpoly]
  omega

end Prime

end IsCyclotomicExtension

namespace TauCeti

/-- The prime step of {forward}`TauCeti.irreducible_cyclotomic_of_dvd`: if $`\Phi_{m\ell}` is
irreducible over {lean}`F` for a prime {lean}`ℓ` with $`m\ell \ne 0` in {lean}`F`, then so is
$`\Phi_m`. -/
private theorem irreducible_cyclotomic_of_mul_prime [hℓ : Fact ℓ.Prime]
    [NeZero ((m * ℓ : ℕ) : F)] (hirr : Irreducible (cyclotomic (m * ℓ) F)) :
    Irreducible (cyclotomic m F) := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  -- Realise `F(μ_m) ⊆ F(μ_{mℓ})` as `F(ζ ^ ℓ) ⊆ CyclotomicField (m * ℓ) F`.
  let N := CyclotomicField (m * ℓ) F
  let ζ := IsCyclotomicExtension.zeta (m * ℓ) F N
  let M := IntermediateField.adjoin F {ζ ^ ℓ}
  have : IsCyclotomicExtension {m} F M :=
    ((IsCyclotomicExtension.zeta_spec (m * ℓ) F N).pow (NeZero.pos _)
      (mul_comm m ℓ)).intermediateField_adjoin_isCyclotomicExtension F
  have := IsCyclotomicExtension.finiteDimensional {m} F M
  have : IsCyclotomicExtension {m * ℓ} M N := IsCyclotomicExtension.tower_top F M N
  have := IsCyclotomicExtension.finiteDimensional {m * ℓ} M N
  -- The degrees `[F(μ_{mℓ}) : F] = φ(mℓ)` and `[F(μ_{mℓ}) : F(μ_m)]`, which is `ℓ` if `ℓ ∣ m`
  -- and `ℓ - 1` otherwise, force `[F(μ_m) : F] = φ(m)`.
  refine IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank F M ?_
  have h := IsCyclotomicExtension.finrank N hirr
  rw [← Module.finrank_mul_finrank F M N] at h
  by_cases hdvd : ℓ ∣ m
  · have hφ : (m * ℓ).totient = m.totient * ℓ := by
      rw [mul_comm m ℓ, Nat.totient_mul_of_dvd hdvd, mul_comm]
    rw [IsCyclotomicExtension.finrank_eq_of_dvd M N hirr hdvd, hφ] at h
    exact (Nat.eq_of_mul_eq_mul_right hℓ.out.pos h).ge
  · rw [IsCyclotomicExtension.finrank_eq_of_prime_not_dvd M N hirr hdvd,
      Nat.totient_mul ((hℓ.out.coprime_iff_not_dvd.2 hdvd).symm), Nat.totient_prime hℓ.out] at h
    exact (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hℓ.out.one_lt) h).ge

/-- *Irreducibility of $`\Phi_m` from that of $`\Phi_n`.* If $`\Phi_n` is irreducible over {lean}`F`
with $`n \ne 0` in {lean}`F`, then so is $`\Phi_m` for every $`m \mid n`. -/
theorem irreducible_cyclotomic_of_dvd {m n : ℕ} [hn : NeZero (n : F)]
    (hirr : Irreducible (cyclotomic n F)) (hmn : m ∣ n) : Irreducible (cyclotomic m F) := by
  obtain ⟨k, rfl⟩ := hmn
  -- Peel the prime factors of `k` off one at a time.
  induction k using induction_on_primes generalizing m with
  | zero => exact absurd (by simp) hn.out
  | one => simpa using hirr
  | prime_mul p a hp ih =>
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (((m * a) * p : ℕ) : F) := by rwa [mul_assoc, mul_comm a p]
    have : NeZero ((m * a : ℕ) : F) :=
      ⟨left_ne_zero_of_mul (b := (p : F)) (by exact_mod_cast NeZero.ne (((m * a) * p : ℕ) : F))⟩
    have : NeZero (m * a) := ⟨fun h ↦ NeZero.ne ((m * a : ℕ) : F) (by simp [h])⟩
    exact ih (irreducible_cyclotomic_of_mul_prime (by rwa [mul_assoc, mul_comm a p]))

end TauCeti

namespace IsPrimitiveRoot

variable {ζ : L} {η : K}

include F in
omit [IsCyclotomicExtension {m} F K] in
/-- *The powers of $`\zeta_{m\ell}` prime to {lean}`ℓ` generate $`F(\mu_{m\ell})` over $`F(\mu_m)`.*
If $`\zeta \in L = F(\mu_{m\ell})` is a primitive $`m\ell`-th root of unity with
$`\zeta^{\mathcal{l}}` in {lean}`K` and {lean}`b` is prime to {lean}`ℓ`, then $`\zeta^b` generates
{lean}`L` as a {lean}`K`-algebra. -/
theorem adjoin_pow_eq_top_of_coprime (hζ : IsPrimitiveRoot ζ (m * ℓ))
    (hη : algebraMap K L η = ζ ^ ℓ) {b : ℕ} (hb : b.Coprime ℓ) :
    Algebra.adjoin K {ζ ^ b} = ⊤ := by
  have hcyc : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · -- For `ℓ = 0` the extension is trivial.
    rw [mul_zero, IsCyclotomicExtension.isCyclotomicExtension_zero_iff] at hcyc
    refine Algebra.eq_top_iff.2 fun x ↦ ?_
    obtain ⟨k, rfl⟩ := hcyc x
    exact Subalgebra.algebraMap_mem _ k
  have : NeZero (m * ℓ) := ⟨mul_ne_zero (NeZero.ne m) hℓ⟩
  rw [Algebra.adjoin_singleton_pow_eq_of_coprime (NeZero.ne (m * ℓ)) hζ.pow_eq_one ⟨η, hη⟩ hb,
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]

/-- *The minimal polynomial of a power of $`\zeta_{m\ell}` over $`F(\mu_m)` when
$`\mathcal{l} \mid m`.* If {lean}`ℓ` divides {lean}`m` and {lean}`b` is prime to {lean}`ℓ`, the
minimal polynomial of $`\zeta^b` over $`K = F(\mu_m)` is $`X^{\mathcal{l}} - \eta^b`, where
$`\eta = \zeta^{\mathcal{l}}`. For $`b = 1` this is {name}`minpoly_eq_X_pow_sub_C_of_dvd`. -/
theorem minpoly_pow_eq_X_pow_sub_C_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) {b : ℕ}
    (hb : b.Coprime ℓ) : minpoly K (ζ ^ b) = X ^ ℓ - C (η ^ b) := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have : Algebra.IsIntegral K L := IsCyclotomicExtension.integral {m * ℓ} K L
  have htop := hζ.adjoin_pow_eq_top_of_coprime (F := F) hη hb
  have hint : IsIntegral K (ζ ^ b) := Algebra.IsIntegral.isIntegral _
  refine TauCeti.Algebra.minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq
    (Nat.pos_of_dvd_of_pos hdvd (NeZero.pos m)).ne' ?_ ?_
  · rw [map_pow, hη, ← pow_mul, ← pow_mul, mul_comm]
  · rw [← PowerBasis.ofAdjoinEqTop_dim hint htop, ← PowerBasis.finrank,
      IsCyclotomicExtension.finrank_eq_of_dvd K L hirr hdvd]

/-- *The norm of $`r - \zeta_{m\ell}^b` when $`\mathcal{l} \mid m`.* If {lean}`ℓ` divides {lean}`m`
and {lean}`b` is prime to {lean}`ℓ`, then $`N_{L/K}(r - \zeta^b) = r^{\mathcal{l}} - \eta^b` for
every $`r \in K = F(\mu_m)`, where $`\eta = \zeta^{\mathcal{l}}`. -/
theorem norm_algebraMap_sub_pow_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) {b : ℕ}
    (hb : b.Coprime ℓ) (r : K) : Algebra.norm K (algebraMap K L r - ζ ^ b) = r ^ ℓ - η ^ b := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have : Algebra.IsIntegral K L := IsCyclotomicExtension.integral {m * ℓ} K L
  have h := (PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (ζ ^ b))
    (hζ.adjoin_pow_eq_top_of_coprime (F := F) hη hb)).norm_algebraMap_sub_gen r
  rw [PowerBasis.ofAdjoinEqTop_gen, hζ.minpoly_pow_eq_X_pow_sub_C_of_dvd hirr hη hdvd hb] at h
  simpa using h

/-- *The distribution relation for powers when $`\mathcal{l} \mid m`*:
$`N_{L/K}(1 - \zeta_{m\ell}^b) = 1 - \zeta_m^b` for every {lean}`b` prime to {lean}`ℓ`, where
$`\zeta_m = \zeta_{m\ell}^{\ell}`. The exponent {lean}`b` need not be prime to {lean}`m`. -/
theorem norm_one_sub_pow_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) {b : ℕ}
    (hb : b.Coprime ℓ) : Algebra.norm K (1 - ζ ^ b) = 1 - η ^ b := by
  simpa using hζ.norm_algebraMap_sub_pow_of_dvd hirr hη hdvd hb 1

/-- *The norm of $`\zeta_{m\ell}` when $`\mathcal{l} \mid m`*:
$`N_{L/K}(\zeta_{m\ell}) = (-1)^{\ell + 1} \cdot \zeta_m`, where $`\zeta_m = \zeta_{m\ell}^{\ell}`.
For odd {lean}`ℓ` the sign is $`1`. -/
theorem norm_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) :
    Algebra.norm K ζ = (-1) ^ (ℓ + 1) * η := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {m * ℓ} K L
  -- `N(-ζ) = -η`, and `N(-ζ) = (-1) ^ ℓ * N(ζ)` with `((-1) ^ ℓ) ^ 2 = 1`.
  have h := hζ.norm_algebraMap_sub_pow_of_dvd hirr hη hdvd (Nat.coprime_one_left ℓ) 0
  simp only [map_zero, zero_sub, pow_one, Algebra.norm_neg,
    IsCyclotomicExtension.finrank_eq_of_dvd K L hirr hdvd,
    zero_pow (Nat.pos_of_dvd_of_pos hdvd (NeZero.pos m)).ne'] at h
  have hsq : ((-1 : K) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  linear_combination (-1 : K) ^ ℓ * h - Algebra.norm K ζ * hsq

/-- *The norm of $`\zeta_{m\ell}` for odd $`\mathcal{l} \mid m`*:
$`N_{L/K}(\zeta_{m\ell}) = \zeta_m`, where $`\zeta_m = \zeta_{m\ell}^{\ell}`. -/
theorem norm_of_dvd_of_odd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m)
    (hodd : Odd ℓ) : Algebra.norm K ζ = η := by
  rw [hζ.norm_of_dvd hirr hη hdvd, hodd.add_one.neg_one_pow, one_mul]

/-- *The distribution relation when $`\mathcal{l} \mid m`*:
$`N_{L/K}(1 - \zeta_{m\ell}) = 1 - \zeta_m`. -/
theorem norm_one_sub_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) :
    Algebra.norm K (1 - ζ) = 1 - η := by
  simpa using hζ.norm_one_sub_pow_of_dvd hirr hη hdvd (Nat.coprime_one_left ℓ)

/-- *The distribution relation for $`\zeta - 1` when $`\mathcal{l} \mid m`*:
$`N_{L/K}(\zeta_{m\ell} - 1) = (-1)^{\ell + 1} \cdot (\zeta_m - 1)`. For odd {lean}`ℓ` this is
$`\zeta_m - 1`; for even {lean}`ℓ` the sign is $`-1`. -/
theorem norm_sub_one_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) :
    Algebra.norm K (ζ - 1) = (-1) ^ (ℓ + 1) * (η - 1) := by
  have : NeZero ℓ := ⟨(Nat.pos_of_dvd_of_pos hdvd (NeZero.pos m)).ne'⟩
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {m * ℓ} K L
  rw [← neg_sub, Algebra.norm_neg, IsCyclotomicExtension.finrank_eq_of_dvd K L hirr hdvd,
    hζ.norm_one_sub_of_dvd hirr hη hdvd]
  ring

section Prime

variable [hℓ : Fact ℓ.Prime]

/-- *The distribution relation when $`\mathcal{l} \nmid m`*:
$`N_{L/K}(1 - \zeta_{m\ell}) \cdot (1 - \zeta_m^{\ell'}) = 1 - \zeta_m` when
{lean}`ℓ * ℓ' ≡ 1 [MOD m]`. For $`m = 1` both sides vanish. -/
theorem norm_one_sub_mul_one_sub_pow_of_not_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ¬ℓ ∣ m) {ℓ' : ℕ}
    (hℓ' : ℓ * ℓ' ≡ 1 [MOD m]) :
    Algebra.norm K (1 - ζ) * (1 - η ^ ℓ') = 1 - η := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have h := congrArg (eval 1) (hζ.minpoly_mul_X_sub_C_of_not_dvd hirr hη hdvd hℓ')
  rw [eval_mul, ← hζ.norm_one_sub_eq_eval_minpoly] at h
  simpa using h

/-- *The distribution relation when $`\mathcal{l} \nmid m`, as a quotient*: for $`m > 1`,
$`N_{L/K}(1 - \zeta_{m\ell}) = (1 - \zeta_m) / (1 - \zeta_m^{\ell'})` when
{lean}`ℓ * ℓ' ≡ 1 [MOD m]`. -/
theorem norm_one_sub_eq_div_of_not_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ¬ℓ ∣ m) {ℓ' : ℕ}
    (hℓ' : ℓ * ℓ' ≡ 1 [MOD m]) (hm : 1 < m) :
    Algebra.norm K (1 - ζ) = (1 - η) / (1 - η ^ ℓ') := by
  have hη' := (of_algebraMap_eq_pow hζ hη).pow_of_coprime ℓ'
    (Nat.coprime_of_mul_modEq_one ℓ (by rwa [mul_comm]))
  exact eq_div_of_mul_eq (sub_ne_zero.2 (hη'.ne_one hm).symm)
    (hζ.norm_one_sub_mul_one_sub_pow_of_not_dvd hirr hη hdvd hℓ')

/-- *The distribution relation with the arithmetic Frobenius*: for a prime {lean}`ℓ` coprime to
{lean}`m`, $`N_{L/K}(1 - \zeta_{m\ell}) \cdot \sigma_{\ell}^{-1}(1 - \zeta_m) = 1 - \zeta_m`, where
$`\sigma_{\mathcal{l}} \in \operatorname{Gal}(F(\mu_m)/F)` is the arithmetic Frobenius
$`\zeta_m \mapsto \zeta_m^{\mathcal{l}}`, whose inverse is the image of
$`\ell^{-1} \in (\mathbb{Z}/m\mathbb{Z})^\times` under
{lean}`(IsCyclotomicExtension.autEquivPow K h).symm`. Multiplicatively,
$`N_{L/K}(1 - \zeta_{m\ell}) = (1 - \zeta_m)^{1 - \sigma_{\ell}^{-1}}`. -/
theorem norm_one_sub_mul_autEquivPow_symm_inv_apply
    (hirr : Irreducible (cyclotomic (m * ℓ) F)) (hζ : IsPrimitiveRoot ζ (m * ℓ))
    (hη : algebraMap K L η = ζ ^ ℓ) (h : Irreducible (cyclotomic m F)) (hcop : ℓ.Coprime m) :
    Algebra.norm K (1 - ζ) *
        (IsCyclotomicExtension.autEquivPow K h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹ (1 - η) =
      1 - η := by
  simp only [map_sub, map_one]
  rw [IsCyclotomicExtension.autEquivPow_symm_inv_unitOfCoprime_apply F K h hcop
    (of_algebraMap_eq_pow hζ hη).pow_eq_one]
  exact hζ.norm_one_sub_mul_one_sub_pow_of_not_dvd hirr hη (hℓ.out.coprime_iff_not_dvd.1 hcop)
    (ZMod.mul_val_inv_modEq_one hcop)

/-- *The distribution relation for $`\zeta - 1` when $`\mathcal{l} \nmid m`*:
$`N_{L/K}(\zeta_{m\ell} - 1) \cdot (\zeta_m^{\ell'} - 1) = (-1)^{\ell - 1} \cdot (\zeta_m - 1)` when
{lean}`ℓ * ℓ' ≡ 1 [MOD m]`.
-/
theorem norm_sub_one_mul_pow_sub_one_of_not_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ¬ℓ ∣ m) {ℓ' : ℕ}
    (hℓ' : ℓ * ℓ' ≡ 1 [MOD m]) :
    Algebra.norm K (ζ - 1) * (η ^ ℓ' - 1) = (-1) ^ (ℓ - 1) * (η - 1) := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {m * ℓ} K L
  rw [← neg_sub, Algebra.norm_neg,
    IsCyclotomicExtension.finrank_eq_of_prime_not_dvd K L hirr hdvd]
  linear_combination (-(-1) ^ (ℓ - 1) : K) *
    hζ.norm_one_sub_mul_one_sub_pow_of_not_dvd hirr hη hdvd hℓ'

end Prime

end IsPrimitiveRoot

/-! The case $`m = \mathcal{l} = 2` over $`\mathbb{Q}`: the minimal polynomial of $`\zeta_4 = i`
over $`\mathbb{Q}(\mu_2)` is $`X^2 - \zeta_2 = X^2 + 1`. -/
example {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
    [IsCyclotomicExtension {2} ℚ K] [IsCyclotomicExtension {2 * 2} ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (2 * 2)) : minpoly K ζ = X ^ 2 + 1 := by
  have hη : algebraMap K L (-1) = ζ ^ 2 := by
    rw [map_neg, map_one, (hζ.pow (by norm_num) (mul_comm 2 2)).eq_neg_one_of_two_right]
  rw [hζ.minpoly_eq_X_pow_sub_C_of_dvd (cyclotomic.irreducible_rat (by norm_num)) hη dvd_rfl,
    C_neg, C_1, sub_neg_eq_add]
