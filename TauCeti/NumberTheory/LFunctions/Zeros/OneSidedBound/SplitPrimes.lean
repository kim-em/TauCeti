/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.NumberField.Cyclotomic.SubfieldSplitting
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.InfinitePlace
import scripts.DocRoles

set_option doc.verso true

/-!
# Complete splitting of primes congruent to one modulo $`q_1(s) d`

A prime $`p \equiv 1 \pmod{q_1(s) d}` splits completely in any field embedded in the cyclotomic
field of order $`q_1(s) d`, in particular in the host $`E = K(\zeta)`. The level primes are chosen
in the class $`1` modulo $`q_2(s)^2`, and $`q_1(s) d` divides $`q_2(s)`, so they split completely.

For such $`p` this gives the decomposition of $`p` in the host: the arithmetic Frobenius is trivial
({name}`IsArithFrobAt.eq_one_of_ncard_primesOver_eq_finrank` with the splitting theorem), no
automorphism $`\tau` of $`E` over $`K` sends a prime $`Q` above $`p` to its complex conjugate, and
$`\tau \mapsto \tau \cdot Q` meets each conjugate pair at most once. If
$`a \cdot \operatorname{conj}(a) = p \cdot c` with $`c` prime to $`p`, the primes above $`p`
containing $`a` are in bijection with the infinite places
({forward (full := TauCeti.OneSidedBound.Parameters.infinitePlaceEquivPrimesOverMem)}`infinitePlaceEquivPrimesOverMem`,
from {name}`NumberField.InfinitePlace.equivPrimesOverMemOfMulConj`), sending $`g \cdot w` to
$`g \cdot Q` whenever $`g \cdot Q` contains $`a`.

These are the facts of [New.Parameters.q\_eq\_of\_modEq\_one][WeilData-66], the source's lemma that
the Frobenius element is trivial, the source's lemma that no automorphism sends a prime to its
conjugate, the source's lemma that an automorphism is determined by its action on a prime up to
conjugation and [New.Parameters.nonempty\_infinitePlace\_equiv\_finPlace][WeilData-126] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
[72fead1](https://github.com/lsernau/grh-lean/commit/72fead1), the file
grh/src/New/Derivatives/Field/PrimeDecomposition.lean and the file WeilData.lean).

[WeilData-66]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/WeilData.lean#L66
[WeilData-126]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/WeilData.lean#L126
-/

public section

open NumberField NumberField.IsCMField Ideal Module IntermediateField Pointwise

namespace TauCeti.OneSidedBound.Parameters

/-- A prime congruent to one modulo $`q_1(s) d` has as many primes above it in the cyclotomic
host as the absolute degree of the host. -/
theorem ncard_primesOver_hostField_eq_finrank_of_modEq_one (P : Parameters) (s : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₁ s * P.d]) :
    ((span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))).ncard = finrank ℚ (P.hostField s) := by
  let n := P.q₁ s * P.d
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hξ : IsPrimitiveRoot ξ n :=
    Complex.isPrimitiveRoot_exp n (Nat.mul_ne_zero (P.q₁_pos s).ne' P.prime_d.ne_zero)
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ξ⟯ := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact (IntermediateField.inclusion (P.hostField_le_cyclotomic s hξ)
    ).ncard_primesOver_eq_finrank_of_modEq_one_cyclotomic hp

/-- A prime congruent to one modulo $`q_2(s)` has as many primes above it in the cyclotomic
host as the absolute degree of the host. -/
theorem ncard_primesOver_hostField_eq_finrank (P : Parameters) (s : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₂ s]) :
    ((span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))).ncard = finrank ℚ (P.hostField s) :=
  P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s (hp.of_dvd (P.q₁_mul_d_dvd_q₂ s))

/-- Let $`p \equiv 1 \pmod{q_1(s) d}` be prime and {lean}`Q` a prime of the host above {lean}`p`. No
automorphism {lean}`τ` of the host over $`K` sends {lean}`Q` to its complex conjugate. -/
theorem smul_ne_complexConj_smul_of_modEq_one (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : p ≡ 1 [MOD P.q₁ s * P.d]) (τ : P.hostField s ≃ₐ[P.baseField] P.hostField s)
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) :
    τ.restrictScalars ℚ • Q ≠ (complexConj (P.hostField s)).restrictScalars ℚ • Q := fun h ↦
  P.ne_complexConj_of_apply_baseRoot s (by simp) ((smul_eq_smul_iff_of_ncard_primesOver_eq_finrank
    _ Q (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hp)).1 h)

/-- Let $`p \equiv 1 \pmod{q_1(s) d}` be prime, {lean}`Q` a prime of the host above {lean}`p`, and
{lean}`u`, {lean}`v` automorphisms of the host over $`K`. If $`v \cdot Q` is $`u \cdot Q` or its
complex conjugate, then $`u = v`. -/
theorem eq_of_smul_eq_or_eq_complexConj_smul_of_modEq_one (P : Parameters) (s : ℕ) {p : ℕ}
    [Fact p.Prime] (hp : p ≡ 1 [MOD P.q₁ s * P.d])
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s)))
    {u v : P.hostField s ≃ₐ[P.baseField] P.hostField s}
    (h : v.restrictScalars ℚ • Q = u.restrictScalars ℚ • Q ∨ v.restrictScalars ℚ • Q =
      (complexConj (P.hostField s)).restrictScalars ℚ • u.restrictScalars ℚ • Q) : u = v := by
  have hsplit := P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hp
  rcases h with h | h
  · exact (AlgEquiv.restrictScalars_injective ℚ
      ((smul_eq_smul_iff_of_ncard_primesOver_eq_finrank _ Q hsplit).1 h)).symm
  · refine (P.smul_ne_complexConj_smul_of_modEq_one s hp (v * u⁻¹)
      (u.restrictScalars ℚ • Q) ?_).elim
    have e : (v * u⁻¹).restrictScalars ℚ * u.restrictScalars ℚ = v.restrictScalars ℚ := by
      simpa using (map_mul (AlgEquiv.restrictScalarsHom ℚ) (v * u⁻¹) u).symm
    rw [smul_smul, e, h]

/-- Let $`p \equiv 1 \pmod{q_1(s) d}` be prime and let $`a \cdot \operatorname{conj}(a) = p \cdot c`
in the host, with {lean}`c` prime to {lean}`p`. Given an infinite place {lean}`w` and a prime
{lean}`Q` above {lean}`p`, this is the bijection of the infinite places of the host with the primes
above {lean}`p` that contain {lean}`a`, sending $`g \cdot w` to $`g \cdot Q` whenever $`g \cdot Q`
contains {lean}`a`. -/
noncomputable def infinitePlaceEquivPrimesOverMem (P : Parameters) (s : ℕ) {p c : ℕ}
    [hp : Fact p.Prime] (hmod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.hostField s)} (ha : a * ringOfIntegersComplexConj _ a = p * c)
    (hc : p.Coprime c) (w : InfinitePlace (P.hostField s))
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) :
    InfinitePlace (P.hostField s) ≃
      {R : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s)) | a ∈ R.val} :=
  w.equivPrimesOverMemOfMulConj (c := c) Q
    (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hmod)
    (by exact_mod_cast hp.out.coprime_iff_not_dvd.1 hc) (by exact_mod_cast ha)

-- Evaluate before simp rewrites the place `g • w`, for instance when `w` is `mk φ`.
/-- If the translate $`g \cdot Q` contains {lean}`a`, the bijection sends $`g \cdot w` to
$`g \cdot Q`. -/
@[simp↓]
theorem infinitePlaceEquivPrimesOverMem_apply_smul (P : Parameters) (s : ℕ) {p c : ℕ}
    [hp : Fact p.Prime] (hmod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.hostField s)} (ha : a * ringOfIntegersComplexConj _ a = p * c)
    (hc : p.Coprime c) (w : InfinitePlace (P.hostField s))
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) (g : Gal(P.hostField s/ℚ))
    (hg : a ∈ g • Q.val) :
    P.infinitePlaceEquivPrimesOverMem s hmod ha hc w Q (g • w) = ⟨g • Q, by simpa using hg⟩ := by
  simpa only [infinitePlaceEquivPrimesOverMem] using
    w.equivPrimesOverMemOfMulConj_apply_smul (c := c) Q
      (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hmod)
      (by exact_mod_cast hp.out.coprime_iff_not_dvd.1 hc) (by exact_mod_cast ha) g hg

-- Evaluate before simp normalizes the action inside the subtype argument.
/-- If the translate $`g \cdot Q` contains {lean}`a`, the inverse bijection sends $`g \cdot Q` to
$`g \cdot w`. -/
@[simp↓]
theorem infinitePlaceEquivPrimesOverMem_symm_apply (P : Parameters) (s : ℕ) {p c : ℕ}
    [hp : Fact p.Prime] (hmod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.hostField s)} (ha : a * ringOfIntegersComplexConj _ a = p * c)
    (hc : p.Coprime c) (w : InfinitePlace (P.hostField s))
    (Q : (span {(p : ℤ)}).primesOver (𝓞 (P.hostField s))) (g : Gal(P.hostField s/ℚ))
    (hg : a ∈ (g • Q).val) :
    (P.infinitePlaceEquivPrimesOverMem s hmod ha hc w Q).symm ⟨g • Q, hg⟩ = g • w := by
  simpa only [infinitePlaceEquivPrimesOverMem] using
    w.equivPrimesOverMemOfMulConj_symm_apply (c := c) Q
      (P.ncard_primesOver_hostField_eq_finrank_of_modEq_one s hmod)
      (by exact_mod_cast hp.out.coprime_iff_not_dvd.1 hc) (by exact_mod_cast ha) g hg

end TauCeti.OneSidedBound.Parameters
