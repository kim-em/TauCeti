/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Group.Conj
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Crossing.CompositumFrobenius
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius fibres with a prescribed norm residue

Let $`L / K` be a finite Galois extension of number fields, let
$`\sigma \in \operatorname{Gal}(L/K)`, let $`m` be a positive integer and $`\tau` a unit modulo
$`m`. This file computes the Dirichlet density of the primes $`\mathfrak{p}` of $`\mathcal{O} K`
whose Artin class in $`L` is that of $`\sigma` and whose absolute norm is congruent to $`\tau`
modulo $`m`.

The proof crosses with $`M = L(\mu_m)`. Away from the primes dividing $`m` and those ramified in
$`M`, the Artin class of $`\mathfrak{p}` in $`M` is read off from two coordinates, its restriction
to $`L` and the cyclotomic character $`\mathfrak{N}\mathfrak{p} \bmod m`
({name}`NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow`). So the set
above is, up to finitely many primes, the set of primes whose Frobenius in $`M` lies in the
conjugation-stable set of automorphisms $`\rho` of $`M` with $`\rho|_L` conjugate to $`\sigma` and
cyclotomic character $`\tau`, and the Chebotarev density theorem over $`M` gives its density: the
proportion of such $`\rho` in $`\operatorname{Gal}(M/K)`.

No disjointness of $`L` from $`K(\mu_m)` is assumed. The density is then positive exactly when some
such $`\rho` exists, and that can fail: for $`L = \mathbb{Q}(i)`, $`m = 4` and $`\sigma = 1`, every
prime splitting in $`\mathbb{Q}(i)` is $`\equiv 1 (\operatorname{mod}(4))`, so no prime
$`\equiv 3 (\operatorname{mod}(4))` has trivial Frobenius in $`L`. When $`\Phi_m` is irreducible
over $`K`, a sufficient condition is that $`\sigma` lie in the commutator subgroup and $`\tau` be an
$`n`-th power, for an $`n` whose powers in $`\operatorname{Gal}(L/K)` lie in the commutator
subgroup: then $`\sigma` and the restriction to $`L` of an automorphism with cyclotomic character
$`\tau` agree modulo commutators, so they agree on the part of $`L` abelian over $`K`, which
contains $`L \cap K(\mu_m)`
({name}`IsCyclotomicExtension.exists_restrictNormal_eq_and_autToPow_eq`). This is how the Chebotarev
choice of auxiliary primes for a mod $`p` representation with non-solvable projective image goes,
where the projective field may meet the cyclotomic field in a quadratic field and $`n = 2`.

When $`m` is coprime to the discriminant of $`L`, restriction and the cyclotomic character identify
$`\operatorname{Gal}(M/K)` with $`\operatorname{Gal}(L/K) \times (\mathbb{Z}/m\mathbb{Z})^\times`
({name}`IsCyclotomicExtension.galEquivProd`), and the density is
$`\#[\sigma] / (\#\operatorname{Gal}(L/K) \cdot \varphi(m))`; in particular there are infinitely
many such primes. So the Frobenius class in $`L` and the norm residue modulo $`m` are independent.

Over $`\mathbb{Q}` the norm of a prime is the rational prime below it, and the statement becomes one
about rational primes $`r \equiv a(\operatorname{mod}(m))`: infinitely many of them have every
arithmetic Frobenius, at every prime of $`\mathcal{O} L` above $`r`, conjugate to $`\sigma`. With
$`m = p` a prime unramified in $`L` and $`\sigma = 1`, this is how one chooses an auxiliary prime
$`r` for a mod $`p` Galois representation $`\rho` cutting out $`L` and unramified at $`p`:
$`\rho(\operatorname{Frob}_r) = 1`, while $`r` lies in a prescribed class $`a` modulo $`p`. Taking
$`a \ne 1` makes the eigenvalue ratio $`1` of $`\rho(\operatorname{Frob}_r)` differ from $`r` and
$`r^{-1}` modulo $`p`, as in the choice of auxiliary level in Calegari–Geraghty, §3.

## Main results

* {forward (full := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq)}`hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq`:
  for any $`M = L(\mu_m)`, the primes with Artin class $`[\sigma]` in $`L` and norm
  $`\equiv \tau(\operatorname{mod}(m))` have Dirichlet density the proportion of
  $`\rho \in \operatorname{Gal}(M/K)` with $`\rho|_L` conjugate to $`\sigma` and cyclotomic
  character $`\tau`.
* {forward (full := NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_one)}`infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_one`:
  if $`\zeta + \zeta^{-1} \in K` and $`\zeta \notin L` for a primitive $`m`-th root of unity
  $`\zeta \in M`, infinitely many primes have Artin class $`[\sigma]` in $`L` and norm
  $`\equiv 1 (\operatorname{mod}(m))`, for every $`\sigma`.
* {forward (full := NumberField.Chebotarev.exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow)}`exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow`:
  when $`\Phi_m` is irreducible over $`K`, $`\sigma` lies in the commutator subgroup and the residue
  is an $`n`-th power as above, that density is positive.
* {forward (full := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime)}`hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime`:
  when $`m` is coprime to the discriminant of $`L`, the density is
  $`\#[\sigma] / (\#\operatorname{Gal}(L/K) \cdot \varphi(m))`.
* {forward (full := NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime)}`infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime`:
  there are then infinitely many such primes.
* {forward (full := NumberField.Chebotarev.infinite_setOf_prime_natCast_eq_forall_isArithFrobAt_isConj)}`infinite_setOf_prime_natCast_eq_forall_isArithFrobAt_isConj`:
  over $`\mathbb{Q}`, infinitely many rational primes $`r \equiv a(\operatorname{mod}(m))` have all
  their arithmetic Frobenius elements in $`L` conjugate to $`\sigma`.

All of these are in the namespace NumberField.Chebotarev, as their full names above show.

## References

* R. Sharifi, _Algebraic Number Theory_, Proposition 7.2.1 and the proof of Theorem 7.2.2, for
  Frobenius elements in a cyclotomic compositum.
* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), 297–433, §3, for the choice of the auxiliary prime.
* C. Khare and J.-P. Wintenberger, _Serre's modularity conjecture (I)_, Invent. Math. 178 (2009),
  485–504, proof of Lemma 8.2, for the commutator criterion in a non-disjoint compositum.
-/

public section

open scoped NumberField symmDiff

open IsCyclotomicExtension (galEquivProd)

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {m : ℕ} [NeZero m]

section Compositum

variable {M : Type*} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [IsCyclotomicExtension {m} L M]

/-- Away from the primes dividing {lean}`m` and those ramified in $`M = L(\mu_m)`, a prime has Artin
class $`[\sigma]` in {lean}`L` and norm $`\equiv \tau(\operatorname{mod}(m))` exactly when its
Frobenius in {lean}`M` lies in the set {lean}`X` of automorphisms restricting into $`[\sigma]` with
cyclotomic character {lean}`τ`. So the two sets differ in finitely many primes. -/
private theorem finite_symmDiff_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_biUnion
    [IsGalois K M] {ζ : M} (hζ : IsPrimitiveRoot ζ m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ)
    {X : Set Gal(M/K)}
    (hX : ∀ ρ, ρ ∈ X ↔ IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ)
    (hXc : ∀ ρ ∈ X, ∀ ρ', IsConj ρ ρ' → ρ' ∈ X) :
    ((frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ}) ∆
      ⋃ ρ ∈ X, frobeniusPrimeSet K M (ConjClasses.mk ρ)).Finite := by
  refine ((TauCeti.finite_setOf_mem_asIdeal (NeZero.ne (m : 𝓞 K))).union
    (ramifiedPrimes K M).finite_toSet).subset fun 𝔭 h𝔭 ↦ ?_
  rw [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
  by_contra! h
  have hur := not_not.mp ((mem_ramifiedPrimes_iff 𝔭).not.mp h.2)
  -- `𝔭` has a Frobenius class `[ρ]` in `M`; both sets contain `𝔭` exactly when `ρ ∈ X`.
  obtain ⟨C, hC, hCu⟩ := existsUnique_mem_frobeniusPrimeSet h.2
  obtain ⟨ρ, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨hL, hτ⟩ :=
    (mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow (L := L) h.1 hur hζ ρ).mp hC
  have hS : 𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ} ↔ ρ ∈ X := by
    rw [hX, Set.mem_inter_iff, ← ConjClasses.mk_eq_mk_iff_isConj]
    refine and_congr ⟨fun hσ ↦ ?_, fun h ↦ h ▸ hL⟩
      ⟨fun h ↦ Units.ext (hτ.trans h), fun h ↦ hτ.symm.trans (congrArg Units.val h)⟩
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hL hσ
  have hT : 𝔭 ∈ ⋃ ρ ∈ X, frobeniusPrimeSet K M (ConjClasses.mk ρ) ↔ ρ ∈ X := by
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨ρ', hρ', h'⟩ ↦ ?_, fun h ↦ ⟨ρ, h, hC⟩⟩
    exact hXc ρ' hρ' ρ (ConjClasses.mk_eq_mk_iff_isConj.mp ((hCu _ h').trans (hCu _ hC).symm))
  rw [Set.mem_symmDiff, hS, hT] at h𝔭
  tauto

/-- *Chebotarev density with a norm congruence, in any cyclotomic compositum.* Let $`L / K` be a
finite Galois extension of number fields, $`M = L(\mu_m)`, and $`\zeta \in M` a primitive
{lean}`m`-th root of unity. For $`\sigma \in \operatorname{Gal}(L/K)` and a unit {lean}`τ` modulo
{lean}`m`, the primes of {lean}`𝓞 K` with Artin class $`[\sigma]` in {lean}`L` and absolute norm
congruent to {lean}`τ` modulo {lean}`m` have Dirichlet density the proportion of automorphisms
$`\rho` of {lean}`M` over {lean}`K` whose restriction to {lean}`L` is conjugate to {lean}`σ` and
whose cyclotomic character is {lean}`τ`.

No disjointness of {lean}`L` and $`K(\mu_m)` is assumed; the density is then zero exactly when no
such $`\rho` exists. -/
theorem hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    NumberField.Set.HasDirichletDensity
      (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ})
      ((Nat.card {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ} : ℝ) /
        (Nat.card Gal(M/K) : ℝ)) := by
  have := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  -- The set of such `ρ` is closed under conjugation: restriction is a homomorphism, and the
  -- cyclotomic character lands in a commutative group.
  have hXc : ∀ ρ ∈ {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ},
      ∀ ρ', IsConj ρ ρ' → IsConj (ρ'.restrictNormal L) σ ∧ hζ.autToPow K ρ' = τ := by
    intro ρ hρ ρ' hc
    refine ⟨((AlgEquiv.restrictNormalHom L).map_isConj hc).symm.trans ?_, ?_⟩
    · rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M]
      exact hρ.1
    · rw [← isConj_iff_eq.mp ((hζ.autToPow K).map_isConj hc), hρ.2]
  exact (hasDirichletDensity_biUnion_frobeniusPrimeSet_mk hXc).of_finite_symmDiff
    (finite_symmDiff_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_biUnion hζ σ τ
      (fun _ ↦ .rfl) hXc)

/-- *Norm one modulo {lean}`m` is compatible with every Frobenius class over a real cyclotomic
base.* Let $`M = L(\mu_m)` and let $`\zeta \in M` be a primitive {lean}`m`-th root of unity with
$`\zeta + \zeta^{-1}` in {lean}`K` and $`\zeta \notin L`. Then for every
$`\sigma \in \operatorname{Gal}(L/K)` there are infinitely many primes of {lean}`𝓞 K` with Artin
class $`[\sigma]` in {lean}`L` and absolute norm $`\equiv 1 (\operatorname{mod}(m))`. -/
theorem infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_one {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) {a : K} (ha : algebraMap K M a = ζ + ζ⁻¹)
    (hζL : ζ ∉ Set.range (algebraMap L M)) (σ : Gal(L/K)) :
    (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = 1}).Infinite := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  have : IsGalois L M := IsCyclotomicExtension.isGalois {m} L M
  have := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  -- Every automorphism of `M / K` fixes `ζ + ζ⁻¹`, so it sends `ζ` to `ζ` or `ζ⁻¹`.
  have hfix (ρ : Gal(M/K)) : ρ ζ = ζ ∨ ρ ζ = ζ⁻¹ := by
    refine (TauCeti.add_inv_eq_add_inv_iff hζ0 ((map_ne_zero ρ).mpr hζ0)).mp ?_
    rw [← map_inv₀, ← map_add, ← ha, AlgEquiv.commutes]
  -- As `ζ ∉ L`, some automorphism of `M / L` moves `ζ`, hence inverts it.
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(M/L), τ ζ ≠ ζ := by
    by_contra! h
    exact hζL (IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (F := L) ζ).mpr h))
  -- Correcting a lift of `σ` by `τ` gives an automorphism restricting to `σ` and fixing `ζ`.
  obtain ⟨ρ, hρL, hρζ⟩ : ∃ ρ : Gal(M/K), ρ.restrictNormal L = σ ∧ ρ ζ = ζ := by
    obtain ⟨ρ₀, hρ₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M σ
    rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] at hρ₀
    rcases hfix ρ₀ with h | h
    · exact ⟨ρ₀, hρ₀, h⟩
    · refine ⟨ρ₀ * τ.restrictScalars K, ?_, ?_⟩
      · simpa only [AlgEquiv.restrictNormal_mul_restrictScalars] using hρ₀
      · rw [AlgEquiv.mul_apply, (hfix _).resolve_left hτ, map_inv₀, h, inv_inv]
  -- `ρ` fixes `ζ`, so its cyclotomic character is trivial.
  have : Nonempty {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = 1} :=
    ⟨⟨ρ, hρL ▸ IsConj.refl _, (hζ.autToPow_eq_one_iff ρ).mpr hρζ⟩⟩
  simpa using (hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hζ σ 1).infinite
    (div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

end Compositum

variable (K L) in
/-- *Positive density for a commutator Frobenius and an {lean}`n`-th power residue.* Let $`L / K` be
a finite Galois extension of number fields and let {lean}`m` be a positive integer with $`\Phi_m`
irreducible over {lean}`K`, for instance any {lean}`m` when $`K = \mathbb{Q}`. Let {lean}`σ` lie in
the commutator subgroup of $`\operatorname{Gal}(L/K)`, and let {lean}`n` be such that every
{lean}`n`-th power in $`\operatorname{Gal}(L/K)` lies in the commutator subgroup. Then for every
unit {lean}`b` modulo {lean}`m` the primes of {lean}`𝓞 K` with Artin class $`[\sigma]` in {lean}`L`
and absolute norm congruent to $`b^n` modulo {lean}`m` have positive Dirichlet density.

{lean}`L` need not be disjoint from $`K(\mu_m)`: {lean}`σ` and every {lean}`n`-th power in
$`\operatorname{Gal}(L/K)` act trivially on the part of {lean}`L` abelian over {lean}`K`, which
contains $`L \cap K(\mu_m)`, so the two conditions are compatible there. -/
theorem exists_pos_hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_pow
    (hirr : Irreducible (Polynomial.cyclotomic m K)) {σ : Gal(L/K)}
    (hσ : σ ∈ commutator Gal(L/K)) {n : ℕ} (hn : ∀ g : Gal(L/K), g ^ n ∈ commutator Gal(L/K))
    (b : (ZMod m)ˣ) :
    ∃ δ : ℝ, 0 < δ ∧ NumberField.Set.HasDirichletDensity
      (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
        {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = b ^ n}) δ := by
  let M := CyclotomicField m L
  have hζ := IsCyclotomicExtension.zeta_spec m L M
  have := IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  -- Realise `b` as a cyclotomic character of some `ρ₀`; the restriction of `ρ₀ ^ n` to `L` lies
  -- in the commutator subgroup, as `σ` does, so `(σ, b ^ n)` are the coordinates of some `ρ`.
  obtain ⟨ρ₀, rfl⟩ := hζ.autToPow_surjective hirr b
  have hσ' : σ * ((ρ₀ ^ n).restrictNormal L)⁻¹ ∈ commutator Gal(L/K) := by
    have hpow : (ρ₀ ^ n).restrictNormal L = ρ₀.restrictNormal L ^ n := by
      rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M, map_pow,
        AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
    rw [hpow]
    exact mul_mem hσ (inv_mem (hn _))
  obtain ⟨ρ, hρL, hρ⟩ :=
    IsCyclotomicExtension.exists_restrictNormal_eq_and_autToPow_eq K L M m hζ (ρ₀ ^ n) hσ'
  refine ⟨_, ?_, hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hζ σ
    (hζ.autToPow K ρ₀ ^ n)⟩
  have : Nonempty
      {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = hζ.autToPow K ρ₀ ^ n} :=
    ⟨⟨ρ, hρL ▸ IsConj.refl _, hρ.trans (map_pow _ _ _)⟩⟩
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

variable (K L) in
/-- *Chebotarev density with a norm congruence.* Let $`L / K` be a finite Galois extension of number
fields and {lean}`m` a positive integer coprime to the discriminant of {lean}`L`. For
$`\sigma \in \operatorname{Gal}(L/K)` and a unit {lean}`τ` modulo {lean}`m`, the primes of
{lean}`𝓞 K` with Artin class $`[\sigma]` in {lean}`L` and absolute norm congruent to {lean}`τ`
modulo {lean}`m` have Dirichlet density
$`\#[\sigma] / (\#\operatorname{Gal}(L/K) \cdot \varphi(m))`. -/
theorem hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    NumberField.Set.HasDirichletDensity
      (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩ {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ})
      ((Nat.card (ConjClasses.mk σ).carrier : ℝ) /
        ((Nat.card Gal(L/K) : ℝ) * (Nat.totient m : ℝ))) := by
  let M := CyclotomicField m L
  have hζ := IsCyclotomicExtension.zeta_spec m L M
  set e := galEquivProd K L M m hcop hζ
  -- Through `e`, the automorphisms counted by the general density are the pairs `(x, τ)` with `x`
  -- in the class of `σ`.
  have hX : {ρ : Gal(M/K) | IsConj (ρ.restrictNormal L) σ ∧ hζ.autToPow K ρ = τ} ≃
      (ConjClasses.mk σ).carrier :=
    { toFun ρ := ⟨ρ.val.restrictNormal L,
        ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr ρ.property.1)⟩
      invFun x := ⟨e.symm (x.val, τ), by
        rw [Set.mem_ofPred_eq, IsCyclotomicExtension.restrictNormal_galEquivProd_symm,
          IsCyclotomicExtension.autToPow_galEquivProd_symm]
        exact ⟨ConjClasses.mk_eq_mk_iff_isConj.mp
          (ConjClasses.mem_carrier_iff_mk_eq.mp x.property), rfl⟩⟩
      left_inv ρ := Subtype.ext <| e.symm_apply_eq.mpr <| by
        rw [IsCyclotomicExtension.galEquivProd_apply, ρ.property.2]
      right_inv x := Subtype.ext <| IsCyclotomicExtension.restrictNormal_galEquivProd_symm .. }
  have hcard : Nat.card Gal(M/K) = Nat.card Gal(L/K) * Nat.totient m := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
      ZMod.card_units_eq_totient]
  have h := hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq hζ σ τ
  rwa [Nat.card_congr hX, hcard, Nat.cast_mul] at h

variable (K L) in
/-- *Infinitely many primes with a prescribed Frobenius class and norm residue.* Under the
hypotheses of
{name}`hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime`, infinitely
many primes of {lean}`𝓞 K` have Artin class $`[\sigma]` in {lean}`L` and absolute norm congruent to
{lean}`τ` modulo {lean}`m`. -/
theorem infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    (frobeniusPrimeSet K L (ConjClasses.mk σ) ∩
      {𝔭 | (Ideal.absNorm 𝔭.asIdeal : ZMod m) = τ}).Infinite := by
  have hG : (Nat.card Gal(L/K) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hφ : (Nat.totient m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  exact (hasDirichletDensity_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime K L hcop
    σ τ).infinite
      (div_ne_zero ((ConjClasses.mk σ).card_carrier_cast_ne_zero hG) (mul_ne_zero hG hφ))

variable (L) in
/-- *Rational primes in a residue class with prescribed Frobenius.* Let $`L / \mathbb{Q}` be a
finite Galois extension, {lean}`m` a positive integer coprime to the discriminant of {lean}`L`,
$`\sigma \in \operatorname{Gal}(L/\mathbb{Q})` and {lean}`a` a unit modulo {lean}`m`. Infinitely
many rational primes $`r \equiv a(\operatorname{mod}(m))` have every arithmetic Frobenius at every
prime of {lean}`𝓞 L` above $`r` conjugate to {lean}`σ`.

For $`\sigma = 1` the conclusion says that every such Frobenius is trivial
({name}`isConj_one_left`), so $`r` splits completely in {lean}`L`. Coprimality to the discriminant
for a prime $`m = p` is unramifiedness of $`p` in {lean}`L`, by
{name}`NumberField.coprime_natAbs_discr_iff_isUnramifiedIn`. -/
theorem infinite_setOf_prime_natCast_eq_forall_isArithFrobAt_isConj [IsGalois ℚ L]
    (hcop : (discr L).natAbs.Coprime m) (σ : Gal(L/ℚ)) (a : (ZMod m)ˣ) :
    {r : ℕ | r.Prime ∧ (r : ZMod m) = a ∧
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(r : ℤ)})] (g : Gal(L/ℚ)),
        IsArithFrobAt ℤ g Q → IsConj g σ}.Infinite := by
  refine ((infinite_frobeniusPrimeSet_inter_setOf_natCast_absNorm_eq_of_coprime ℚ L hcop σ
    a).image Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).mono ?_
  rintro _ ⟨𝔭, ⟨h𝔭, hnorm⟩, rfl⟩
  refine ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal 𝔭, hnorm, fun Q _ _ g hg ↦ ?_⟩
  have := Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm 𝔭 Q
  -- `g` is a Frobenius at an unramified prime above `𝔭`, so `𝔭` lies in the fibre of `[g]`; the
  -- fibres of distinct classes are disjoint.
  have hg𝔭 : 𝔭 ∈ frobeniusPrimeSet ℚ L (ConjClasses.mk g) :=
    mem_frobeniusPrimeSet_mk_of_isArithFrobAt
      (fun Q' _ _ ↦ isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 Q') Q
      ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff g Q).mpr hg)
  by_contra hne
  exact Set.disjoint_left.mp
    (disjoint_frobeniusPrimeSet (mt ConjClasses.mk_eq_mk_iff_isConj.mp hne)) hg𝔭 h𝔭

end NumberField.Chebotarev
