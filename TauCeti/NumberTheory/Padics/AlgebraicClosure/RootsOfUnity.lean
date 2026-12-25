/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.Topology.Algebra.Valued.RootsOfUnity
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import TauCeti.FieldTheory.Minpoly.MultisetProd
import TauCeti.Algebra.Group.Pow
import TauCeti.Data.Nat.GCD
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.Topology.Algebra.Valued.Integer
import scripts.DocRoles

set_option doc.verso true

/-!
# Roots of unity of prime-to-$`p` order in the algebraic closure of $`\mathbb{Q}_p`

Let $`O` = {forward_lean}`𝒪[PadicAlgCl p]` be the valuation ring of the algebraic closure
$`\operatorname{PadicAlgCl}(p)` of $`\mathbb{Q}_p` and $`\kappa` = {forward_lean}`𝓀[PadicAlgCl p]`
its residue field. For $`m` prime to $`p`, reduction modulo the maximal ideal identifies the $`m`-th
roots of unity of $`\operatorname{PadicAlgCl}(p)` with those of $`\kappa`:

$`\mu_m(\operatorname{PadicAlgCl}(p)) \simeq_{*} \mu_m(\kappa)`.

This is the general {name}`Valued.rootsOfUnityResidueEquiv`: $`O` is henselian
({name}`PadicAlgCl.instHenselianLocalRingInteger`), and $`m` is a unit of $`O` because $`\kappa` has
characteristic $`p` ({name}`IsLocalRing.isUnit_natCast_iff_not_dvd`).

Specializing the general local-field unramified-extension results in
{module}`TauCeti.NumberTheory.LocalField.Unramified.Existence` to $`K = \mathbb{Q}_p` (where
$`\#\,𝓀[\mathbb{Q}_p] = p`):

* For $`k \ne 0`, every $`\mathbb{Q}_p`-automorphism $`\sigma` of $`\operatorname{PadicAlgCl}(p)`
  admits a single exponent $`j < k` such that $`\sigma \zeta = \zeta^{p^j}` for all $`(p^k - 1)`-th
  roots of unity $`\zeta`
  ({forward (full := TauCeti.PadicAlgCl.exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one)}`exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one`).
* For any $`m` not divisible by $`p`, every $`\mathbb{Q}_p`-automorphism $`\sigma` of
  $`\operatorname{PadicAlgCl}(p)` admits a single exponent $`j : \mathbb{N}` such that
  $`\sigma \zeta = \zeta^{p^j}` for all $`m`-th roots of unity $`\zeta`
  ({forward (full := TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one)}`exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`).
* For any $`k : \mathbb{N}` and any $`\zeta \in \operatorname{PadicAlgCl}(p)` with
  $`\zeta^{p^k - 1} = 1`, the degree of $`\zeta` over $`\mathbb{Q}_p` divides $`k`
  ({forward (full := TauCeti.PadicAlgCl.natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one)}`natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`),
  and $`\zeta` is integral over $`\mathbb{Z}_p` (for $`k \ne 0`) with
  $`\deg(\operatorname{minpoly}_{\mathbb{Z}_p}(\zeta)) \mid k`.
* For $`f \ne 0`, every $`x \in \operatorname{PadicAlgCl}(p)` with $`\|x\| = 1` lies within distance
  $`< 1` of a $`((p^f)^m - 1)`-th root of unity $`\zeta` with $`\|\zeta\| = 1`
  ({forward (full := TauCeti.PadicAlgCl.exists_rootOfUnity_norm_sub_lt_one)}`exists_rootOfUnity_norm_sub_lt_one`).

## Main definitions and results

* {forward}`TauCeti.PadicAlgCl.rootsOfUnityResidueEquiv`: reduction
  $`\mu_m(\operatorname{PadicAlgCl}(p)) \simeq_{*} \mu_m(\kappa)` for $`m` prime to $`p`.
* {forward}`TauCeti.PadicAlgCl.exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one`: for
  $`k \ne 0`, every $`\sigma \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)`
  acts on all $`(p^k - 1)`-th roots of unity as $`\zeta \mapsto \zeta^{p^j}` for a single $`j < k`.
* {forward}`TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`: for
  $`\neg p \mid m`, every
  $`\sigma \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` acts on all $`m`-th
  roots of unity as $`\zeta \mapsto \zeta^{p^j}` for a single $`j : \mathbb{N}`.
* {forward}`TauCeti.PadicAlgCl.natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`: if
  $`\zeta^{p^k - 1} = 1`, then $`\deg(\operatorname{minpoly}_{\mathbb{Q}_p}(\zeta)) \mid k`.
* {forward}`TauCeti.PadicAlgCl.isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one` and
  {forward}`TauCeti.PadicAlgCl.natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one`: if
  $`\zeta^{p^k - 1} = 1`, then $`\zeta` is integral over $`\mathbb{Z}_p` (for $`k \ne 0`) and
  $`\deg(\operatorname{minpoly}_{\mathbb{Z}_p}(\zeta)) \mid k`.
* {forward (full := TauCeti.PadicAlgCl.exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one)}`PadicAlgCl.exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one`:
  any finite set $`S` of elements of $`\operatorname{PadicAlgCl}(p)` each satisfying
  $`y^{p^a - 1} = 1` for some $`1 \le a \le r` is annihilated by a monic polynomial over
  $`\mathbb{Z}_p` of degree at most $`\#S \cdot r`.
* {forward}`TauCeti.PadicAlgCl.exists_rootOfUnity_norm_sub_lt_one`: for $`f \ne 0`, every $`x` with
  $`\|x\| = 1` lies within distance $`< 1` of a $`((p^f)^m - 1)`-th root of unity $`\zeta` with
  $`\|\zeta\| = 1`.

## Provenance

The Frobenius-action and degree-divisibility statements are adapted from the source's
Frobenius-action lemma in [grh/src/Lib/ClassField/Places/TameInertia.lean][TameInertia] and the
source's degree bound for minimal polynomials of roots of unity in
[grh/src/Lib/General/NumberTheory/LargeResidueField.lean][LargeResidueField] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), proved here via the general local-field unramified-extension API and
{name}`minpoly.isIntegrallyClosed_eq_field_fractions'`.

[TameInertia]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/TameInertia.lean
[LargeResidueField]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/LargeResidueField.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open IsLocalRing Valued

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- *Roots of unity of prime-to-{lean}`p` order reduce isomorphically*: for {lean}`m` prime to
{lean}`p`, reduction modulo the maximal ideal of {lean}`𝒪[PadicAlgCl p]` is an isomorphism from the
{lean}`m`-th roots of unity of {lean}`PadicAlgCl p` onto those of its residue field. It unfolds to
{name}`Valued.rootsOfUnityResidueEquiv`, whose evaluation lemmas apply to it. -/
abbrev rootsOfUnityResidueEquiv (hm : ¬ p ∣ m) :
    rootsOfUnity m (PadicAlgCl p) ≃* rootsOfUnity m 𝓀[PadicAlgCl p] :=
  Valued.rootsOfUnityResidueEquiv
    (isUnit_natCast_iff_not_dvd.mpr (by rwa [ringChar.eq 𝓀[PadicAlgCl p] p]))

private theorem pow_prime_pow_eq_self {k : ℕ} {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) :
    ζ ^ Nat.card (ResidueField (ValuativeRel.valuation ℚ_[p]).integer) ^ k = ζ := by
  rw [Padic.natCard_residueField]
  exact pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero k (Fact.out : p.Prime).ne_zero) hζ

/-- Every $`\mathbb{Q}_p`-automorphism of {lean}`PadicAlgCl p` acts on all $`(p^k - 1)`-th roots of
unity ($`k \ne 0`) as $`\zeta \mapsto \zeta^{p^j}` for a single $`j < k`. -/
theorem exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one {k : ℕ} (hk : k ≠ 0)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j < k, ∀ ζ : PadicAlgCl p, ζ ^ (p ^ k - 1) = 1 → σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hj, hact⟩ :=
    exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self (K := ℚ_[p]) hk σ
  exact ⟨j, hj, fun ζ hζ ↦ by
    simpa only [Padic.natCard_residueField] using hact ζ (pow_prime_pow_eq_self hζ)⟩

/-- Every $`\mathbb{Q}_p`-automorphism of {lean}`PadicAlgCl p` acts on all {lean}`m`-th roots of
unity ($`\neg p \mid m`) as $`\zeta \mapsto \zeta^{p^j}` for a single $`j : \mathbb{N}`. -/
theorem exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one (hm : ¬ p ∣ m)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j : ℕ, ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hact⟩ := exists_forall_apply_eq_pow_natCard_pow_of_pow_eq_one (K := ℚ_[p])
    (by rw [Padic.natCard_residueField]; exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm) σ
  exact ⟨j, fun ζ hζ ↦ by simpa only [Padic.natCard_residueField] using hact ζ hζ⟩

/-- An element {lean}`ζ` of {lean}`PadicAlgCl p` with $`\zeta^{p^k - 1} = 1` has minimal polynomial
over $`\mathbb{Q}_p` of degree dividing {lean}`k`. -/
theorem natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one {k : ℕ} {ζ : PadicAlgCl p}
    (hζ : ζ ^ (p ^ k - 1) = 1) : (minpoly ℚ_[p] ζ).natDegree ∣ k :=
  natDegree_minpoly_dvd_of_pow_natCard_pow_eq_self (K := ℚ_[p]) (pow_prime_pow_eq_self hζ)

section IntegralMinpoly

open scoped Polynomial

/-- An element {lean}`ζ : PadicAlgCl p` with $`\zeta^{p^k - 1} = 1` ($`k \ne 0`) is integral over
$`\mathbb{Z}_p`. -/
theorem isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one {k : ℕ} (hk : k ≠ 0)
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) : IsIntegral ℤ_[p] ζ :=
  IsIntegral.of_pow (Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hk))
    (hζ ▸ isIntegral_one)

/-- An element {lean}`ζ : PadicAlgCl p` with $`\zeta^{p^k - 1} = 1` has minimal polynomial over
$`\mathbb{Z}_p` of degree dividing {lean}`k`. -/
theorem natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one {k : ℕ}
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) :
    (minpoly ℤ_[p] ζ).natDegree ∣ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hint := isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one hk hζ
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hint
  have hdeg : (minpoly ℤ_[p] ζ).natDegree = (minpoly ℚ_[p] ζ).natDegree := by
    rw [hmap, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])]
  rw [hdeg]
  exact natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one hζ

/-- *Integral annihilating polynomial of bounded degree for roots of unity.* Any finite set
{lean}`S` of elements of {lean}`PadicAlgCl p`, each satisfying $`y^{p^a - 1} = 1` for some
$`1 \le a \le r`, is annihilated by a monic polynomial $`q \in \mathbb{Z}_p[X]` of degree at most
{lean}`S.card * r`. -/
theorem exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one {r : ℕ}
    (S : Finset (PadicAlgCl p))
    (hS : ∀ y ∈ S, ∃ a ∈ Finset.Icc 1 r, y ^ (p ^ a - 1) = 1) :
    ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ S.card * r ∧
      ∀ y ∈ S, Polynomial.aeval y q = 0 := by
  refine minpoly.exists_monic_natDegree_le_mul_aeval_eq_zero (M := S.val) le_rfl
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;> obtain ⟨a, ha, hy_pow⟩ := hS y hy <;>
    have ha_mem := Finset.mem_Icc.mp ha
  · exact isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one (by omega) hy_pow
  · exact (Nat.le_of_dvd (by omega)
      (natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one hy_pow)).trans ha_mem.2

end IntegralMinpoly

section Teichmuller

/-- *Teichmüller approximation in {lean}`PadicAlgCl p`.* Every unit {lean}`x : PadicAlgCl p`
($`\|x\| = 1`) is strictly within distance $`1` of a $`((p^f)^m - 1)`-th root of unity $`\zeta`
($`m \ne 0`, $`\|\zeta\| = 1`). -/
theorem exists_rootOfUnity_norm_sub_lt_one {f : ℕ} (hf : f ≠ 0) {x : PadicAlgCl p} (hx : ‖x‖ = 1) :
    ∃ (m : ℕ) (ζ : PadicAlgCl p),
      m ≠ 0 ∧ ζ ^ ((p ^ f) ^ m - 1) = 1 ∧ ‖ζ‖ = 1 ∧ ‖x - ζ‖ < 1 := by
  let x₀ : Valued.integer (PadicAlgCl p) := ⟨x, Valued.integer.mem_iff.mpr hx.le⟩
  set y : 𝓀[PadicAlgCl p] := residue _ x₀
  have hy : y ≠ 0 := fun hy0 ↦
    hx.not_lt (Valued.integer.residue_eq_zero_iff_norm_lt_one.mp hy0)
  obtain ⟨m, hm, hym⟩ := TauCeti.exists_mem_frobeniusFixedSubfield 𝓀[PadicAlgCl p] p y
  have hym_eq : y ^ p ^ m = y := mem_frobeniusFixedSubfield.mp hym
  have hne0 : (p ^ f) ^ m - 1 ≠ 0 := by
    rw [← pow_mul]
    exact Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (mul_ne_zero hf hm) (Fact.out : p.Prime).one_lt)
  have hy_root : y ^ ((p ^ f) ^ m - 1) = 1 := mul_right_cancel₀ hy <| by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (pow_pos (Fact.out : p.Prime).pos _)),
      one_mul, ← pow_mul, mul_comm, pow_mul]
    exact pow_pow_eq_self hym_eq f
  have hdiv : ¬p ∣ ((p ^ f) ^ m - 1) := by
    rw [← pow_mul]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (Nat.coprime_pow_sub_one (Fact.out : p.Prime).ne_zero (mul_ne_zero hf hm))
  let ζu : rootsOfUnity ((p ^ f) ^ m - 1) 𝓀[PadicAlgCl p] :=
    ⟨Units.mk0 y hy, by ext; simpa using hy_root⟩
  let ζ : PadicAlgCl p :=
    (((rootsOfUnityResidueEquiv hdiv).symm ζu : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  have hζ_one : ζ ^ ((p ^ f) ^ m - 1) = 1 := by
    have hmem := ((rootsOfUnityResidueEquiv hdiv).symm ζu).property
    rw [mem_rootsOfUnity] at hmem
    simpa only [ζ, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : (PadicAlgCl p)ˣ ↦ (u : PadicAlgCl p)) hmem
  have hζ_norm : ‖ζ‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hne0, hζ_one⟩).norm_eq_one
  let ζ₀ : Valued.integer (PadicAlgCl p) := ⟨ζ, Valued.integer.mem_iff.mpr hζ_norm.le⟩
  have hres_eq : residue _ ζ₀ = y := by
    have : NeZero ((p ^ f) ^ m - 1) := ⟨hne0⟩
    have hval := congrArg (fun u : rootsOfUnity ((p ^ f) ^ m - 1) 𝓀[PadicAlgCl p] ↦
        ((u : (𝓀[PadicAlgCl p])ˣ) : 𝓀[PadicAlgCl p]))
      ((rootsOfUnityResidueEquiv hdiv).apply_symm_apply ζu)
    exact (Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq
      (IsLocalRing.isUnit_natCast_iff_not_dvd.mpr
        (by rwa [ringChar.eq 𝓀[PadicAlgCl p] p]))
      ((rootsOfUnityResidueEquiv hdiv).symm ζu) (x := ζ₀) rfl).symm.trans hval
  exact ⟨m, ζ, hm, hζ_one, hζ_norm,
    Valued.integer.residue_eq_zero_iff_norm_lt_one (x := x₀ - ζ₀) |>.mp
      (by rw [map_sub, hres_eq, sub_self])⟩

end Teichmuller

end TauCeti.PadicAlgCl
