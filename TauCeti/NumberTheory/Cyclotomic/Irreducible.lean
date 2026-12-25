/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import scripts.DocRoles

set_option doc.verso true

/-!
# Irreducibility of the cyclotomic polynomial from the degree of a cyclotomic extension

Mathlib proves $`[L : K] = \varphi n` for an $`n`-th cyclotomic extension $`L / K` once $`\Phi_n` is
known to be irreducible over $`K` ({name}`IsCyclotomicExtension.finrank`). This file records the
converse: the degree of $`L / K` is always at most $`\varphi n`, and as soon as it is at least
$`\varphi n` the polynomial $`\Phi_n` is irreducible over $`K`. That converse and Mathlib's forward
direction give the equivalence
{forward}`IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient`.

## Main results

* {forward}`IsPrimitiveRoot.finrank_eq_natDegree_minpoly`: $`[L : K]` is the degree of the minimal
  polynomial of any primitive $`n`-th root of unity of $`L`.
* {forward}`IsPrimitiveRoot.adjoinRootCyclotomicEquiv`: if $`\Phi_n` is irreducible over $`K`, then
  $`K[X] / (\Phi_n)` is isomorphic to $`L`, the adjoined root going to a chosen primitive root.
* {forward}`IsCyclotomicExtension.finrank_le_totient`: $`[L : K] \le \varphi n`.
* {forward}`IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank`: if
  $`\varphi n \le [L : K]` then $`\Phi_n` is irreducible over $`K`.
* {forward}`IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient`: $`\Phi_n` is
  irreducible over $`K` if and only if $`[L : K] = \varphi n`.
* {forward (full := TauCeti.irreducible_cyclotomic_of_coprime_finrank)}`irreducible_cyclotomic_of_coprime_finrank`:
  irreducibility is preserved by a base change whose {name}`Module.finrank` is coprime to
  $`\varphi n`.
* {forward}`Polynomial.irreducible_cyclotomic_prime_pow_of_prime`: every $`p`-power cyclotomic
  polynomial is irreducible over the fraction field of an integrally closed domain in which $`p` is
  prime.
* {forward (full := TauCeti.irreducible_cyclotomic_prime_pow_ratPadic)}`irreducible_cyclotomic_prime_pow_ratPadic`:
  every $`p`-power cyclotomic polynomial is irreducible over $`\mathbb{Q}_p`.

## References

This is the degree bookkeeping of Milne, _Algebraic Number Theory_, proof of Proposition 6.2, and
of Sharifi, _Algebraic Number Theory_, proof of Lemma 3.1.13, where the base field is $`\mathbb{Q}`.
For local cyclotomic irreducibility, see Serre, _Local Fields_, Chapter IV, §4; the proof uses
the Eisenstein irreducibility of $`\Phi_{p^n}(X + 1)` over $`\mathbb{Z}_p`,
{name}`Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`.
-/

public section

open Polynomial

/-- *The degree of a cyclotomic extension is that of a primitive root.* For an {lean}`n`-th
cyclotomic extension $`L / K` and any primitive {lean}`n`-th root of unity $`\zeta \in L`,
$`[L : K]` is the degree of the minimal polynomial of {lean}`ζ` over {lean}`K`: $`L = K(\zeta)` has
the power basis $`1, \zeta, \ldots`.

Source: Mathlib, proof of {name}`IsCyclotomicExtension.finrank`. -/
theorem IsPrimitiveRoot.finrank_eq_natDegree_minpoly {n : ℕ} [NeZero n] {K L : Type*} [Field K]
    [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) : Module.finrank K L = (minpoly K ζ).natDegree := by
  rw [(hζ.powerBasis K).finrank, IsPrimitiveRoot.powerBasis_dim]

/-- *$`K[X] / (\Phi_n)` is the {lean}`n`-th cyclotomic extension when $`\Phi_n` is irreducible.* For
an {lean}`n`-th cyclotomic extension $`L / K` with $`\Phi_n` irreducible over {lean}`K` and a
primitive {lean}`n`-th root of unity $`\zeta \in L`, the {lean}`K`-algebra map
$`K[X] / (\Phi_n) \to L` sending the adjoined root to {lean}`ζ` is an isomorphism: $`\Phi_n` is the
minimal polynomial of the generator {lean}`ζ` of {lean}`L`. -/
noncomputable def IsPrimitiveRoot.adjoinRootCyclotomicEquiv {n : ℕ} [NeZero n] {K L : Type*}
    [Field K] [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    AdjoinRoot (cyclotomic n K) ≃ₐ[K] L :=
  have := IsCyclotomicExtension.neZero' n K L
  AdjoinRoot.equiv' _ (hζ.powerBasis K)
    (by
      rw [IsPrimitiveRoot.powerBasis_gen, ← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by
      rw [IsPrimitiveRoot.powerBasis_gen, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hζ.isRoot_cyclotomic (NeZero.pos n))

/-- The isomorphism $`K[X] / (\Phi_n) \simeq L` of $`K`-algebras sends the adjoined root to
{lean}`ζ`. -/
@[simp]
theorem IsPrimitiveRoot.adjoinRootCyclotomicEquiv_root {n : ℕ} [NeZero n] {K L : Type*}
    [Field K] [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    hζ.adjoinRootCyclotomicEquiv hirr (AdjoinRoot.root (cyclotomic n K)) = ζ := by
  simp [adjoinRootCyclotomicEquiv, AdjoinRoot.equiv'_apply]

/-- The inverse isomorphism $`L \simeq K[X] / (\Phi_n)` of $`K`-algebras sends {lean}`ζ` to the
adjoined root. -/
@[simp]
theorem IsPrimitiveRoot.adjoinRootCyclotomicEquiv_symm_self {n : ℕ} [NeZero n] {K L : Type*}
    [Field K] [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    (hζ.adjoinRootCyclotomicEquiv hirr).symm ζ = AdjoinRoot.root (cyclotomic n K) := by
  rw [AlgEquiv.symm_apply_eq, adjoinRootCyclotomicEquiv_root]

namespace IsCyclotomicExtension

variable {n : ℕ} [NeZero n] (K : Type*) [Field K] (L : Type*) [CommRing L] [IsDomain L]
  [Algebra K L] [IsCyclotomicExtension {n} K L]

private theorem minpoly_zeta_dvd_cyclotomic : minpoly K (zeta n K L) ∣ cyclotomic n K :=
  -- A primitive `n`-th root of unity is a root of `Φ_n`.
  -- Mathlib's `IsPrimitiveRoot.minpoly_dvd_cyclotomic` does not apply here: it is stated over
  -- `ℤ`, needs the root to lie in `K` itself, and assumes `[CharZero K]`.
  have : NeZero (n : L) := IsCyclotomicExtension.neZero n K L
  minpoly.dvd K _ (aeval_zeta n K L)

/-- *The degree of a cyclotomic extension is at most $`\varphi n`.*

The bound is unconditional: nothing is assumed about {lean}`cyclotomic n K`. That is what separates
it from Mathlib's {name}`IsCyclotomicExtension.finrank`, which gives the sharper
$`[L : K] = \varphi n` but only under {lean}`Irreducible (cyclotomic n K)`. Reach for this one when
that irreducibility is unknown, or is itself what is being proved.

Source: Milne, _Algebraic Number Theory_, proof of Prop. 6.2 ("we know
$`[\mathbb{Q}[\zeta] : \mathbb{Q}] \le \varphi(p^r)`"); Sharifi, _Algebraic Number Theory_, proof of
Lemma 3.1.13 ("$`[\mathbb{Q}(\mu_{p^r}) : \mathbb{Q}] \le \deg \Phi_{p^r}`"). -/
theorem finrank_le_totient : Module.finrank K L ≤ n.totient :=
  calc
    Module.finrank K L = (minpoly K (zeta n K L)).natDegree :=
      (zeta_spec n K L).finrank_eq_natDegree_minpoly
    _ ≤ (cyclotomic n K).natDegree :=
      natDegree_le_of_dvd (minpoly_zeta_dvd_cyclotomic K L) (cyclotomic_ne_zero n K)
    _ = n.totient := natDegree_cyclotomic n K

/-- *A cyclotomic extension of full degree has irreducible cyclotomic polynomial.* This is the
converse of Mathlib's {name}`IsCyclotomicExtension.finrank`, and with it gives the equivalence
{forward}`irreducible_cyclotomic_iff_finrank_eq_totient`.

Source: Milne, _Algebraic Number Theory_, proof of Prop. 6.2 ("(3.34) implies
$`[\mathbb{Q}[\zeta] : \mathbb{Q}] \ge \varphi(p^r)`. This proves (a)"); Sharifi, proof of Lemma
3.1.13 ("which forces $`[\mathbb{Q}(\mu_{p^r}) : \mathbb{Q}] = p^{r-1}(p - 1)`"). -/
theorem irreducible_cyclotomic_of_totient_le_finrank (h : n.totient ≤ Module.finrank K L) :
    Irreducible (cyclotomic n K) := by
  have hint : IsIntegral K (zeta n K L) := (integral {n} K L).isIntegral _
  have hdeg : (cyclotomic n K).natDegree ≤ (minpoly K (zeta n K L)).natDegree := by
    rwa [natDegree_cyclotomic, ← (zeta_spec n K L).finrank_eq_natDegree_minpoly]
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (cyclotomic.monic n K)
    (minpoly_zeta_dvd_cyclotomic K L) hdeg]
  exact minpoly.irreducible hint

/-- *$`\Phi_n` is irreducible over {lean}`K` exactly when the cyclotomic extension has degree
$`\varphi n`.* The forward direction is Mathlib's {name}`IsCyclotomicExtension.finrank`; the
converse is {name}`irreducible_cyclotomic_of_totient_le_finrank`.

Source: as for the two lemmas it combines. -/
theorem irreducible_cyclotomic_iff_finrank_eq_totient :
    Irreducible (cyclotomic n K) ↔ Module.finrank K L = n.totient :=
  ⟨IsCyclotomicExtension.finrank L, fun h ↦ irreducible_cyclotomic_of_totient_le_finrank K L h.ge⟩

end IsCyclotomicExtension

/-- *Prime-power cyclotomic polynomials are irreducible over the fraction field of a ring in which
{lean}`p` is prime.* Let {lean}`R` be an integrally closed domain with fraction field {lean}`K`, in
which the rational prime {lean}`p` is a prime element (for instance $`\mathbb{Z}`, $`\mathbb{Z}_p`,
or the integers of a finite unramified extension of $`\mathbb{Q}_p`). Then $`\Phi_{p^n}` is
irreducible over {lean}`K`.

Source: Serre, _Local Fields_, Chapter IV, §4; $`\Phi_{p^n}(X + 1)` is Eisenstein at $`(p)` over
{lean}`R` ({name}`Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`), and Gauss's lemma
({name}`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`) passes to {lean}`K`. -/
theorem Polynomial.irreducible_cyclotomic_prime_pow_of_prime {p : ℕ} [Fact p.Prime] {R : Type*}
    (K : Type*) [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hpR : Prime (p : R)) (n : ℕ) : Irreducible (cyclotomic (p ^ n) K) := by
  have := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  -- `Φ_{p^n}(X + 1)` is irreducible over `R`, hence over its fraction field `K`; shift back.
  have h := (monic_cyclotomic_comp_X_add_one (R := R) _)
    |>.irreducible_iff_irreducible_map_fraction_map (K := K) |>.mp
      (irreducible_cyclotomic_prime_pow_comp_X_add_one p hpR n)
  rw [map_comp, map_cyclotomic] at h
  simpa [Polynomial.algEquivAevalXAddC, ← comp_eq_aeval, comp_assoc] using
    h.map (Polynomial.algEquivAevalXAddC (-(1 : K)))

namespace TauCeti

/-- The $`p^n`-th cyclotomic polynomial is irreducible over $`\mathbb{Q}_p`. In particular, the
local cyclotomic extension generated by a primitive $`p^n`-th root has degree $`\varphi(p^n)`. -/
theorem irreducible_cyclotomic_prime_pow_ratPadic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (cyclotomic (p ^ n) ℚ_[p]) :=
  irreducible_cyclotomic_prime_pow_of_prime ℚ_[p] PadicInt.prime_p n

section BaseChange

variable {n : ℕ} {F : Type*} [Field F]
  {K : Type*} [Field K] [Algebra F K]

/-- Irreducibility of $`\Phi_n` is preserved by a base change whose {name}`Module.finrank` is
coprime to $`\varphi(n)`. This is useful for transporting cyclotomic irreducibility through
extensions whose degrees have no common factor with the cyclotomic degree. No assumption on the
characteristic is needed: the proof only uses that $`\Phi_n` is monic of degree $`\varphi(n)`. No
finite-dimensionality assumption on $`K / F` is needed. If the extension is infinite-dimensional,
its {name}`Module.finrank` is zero, so the coprimality assumption forces $`\varphi(n) = 1`.

Source: the linear-disjointness theory in Lang, _Algebra_, revised third edition, Chapter VIII,
§3. -/
theorem irreducible_cyclotomic_of_coprime_finrank
    (hirr : Irreducible (cyclotomic n F))
    (hcop : n.totient.Coprime (Module.finrank F K)) :
    Irreducible (cyclotomic n K) := by
  -- Adjoin a root `α` of `Φ_n` to `F` and to `K` inside an algebraic closure of `K`.
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (cyclotomic n F)
    (degree_pos_of_irreducible hirr).ne'
  have hαK : aeval α (cyclotomic n K) = 0 := by
    rwa [← map_cyclotomic n (algebraMap F K), aeval_map_algebraMap]
  have hintF : IsIntegral F α := ⟨_, cyclotomic.monic n F, hα⟩
  have hintK : IsIntegral K α := ⟨_, cyclotomic.monic n K, hαK⟩
  let M := IntermediateField.adjoin F ({α} : Set (AlgebraicClosure K))
  let L := IntermediateField.adjoin K ({α} : Set (AlgebraicClosure K))
  have hMfin : Module.finrank F M = n.totient := by
    rw [IntermediateField.adjoin.finrank hintF,
      ← minpoly.eq_of_irreducible_of_monic hirr hα (cyclotomic.monic n F), natDegree_cyclotomic]
  -- `F(α)` has degree `φ(n)`, coprime to `[K : F]`, so it is linearly disjoint from `K` and
  -- `K(α)` still has degree `φ(n)` over `K`.
  have hdis : M.LinearDisjoint K :=
    IntermediateField.LinearDisjoint.of_finrank_coprime (hMfin ▸ hcop)
  have hMle : M ≤ L.restrictScalars F := by
    dsimp only [M, L]
    rw [IntermediateField.adjoin_le_iff]
    exact fun _ hx ↦ IntermediateField.subset_adjoin K _ hx
  have hadj : IntermediateField.adjoin K (M : Set (AlgebraicClosure K)) = L := by
    dsimp only [L]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      exact fun x hx ↦ hMle hx
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply IntermediateField.subset_adjoin K (M : Set (AlgebraicClosure K))
      dsimp only [M]
      exact IntermediateField.subset_adjoin F _ (Set.mem_singleton x)
  have : FiniteDimensional F M := IntermediateField.adjoin.finiteDimensional hintF
  have hrank := hdis.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hintK
  rw [hadj, ← Module.finrank_eq_rank' K L, ← Module.finrank_eq_rank' F M] at hrank
  have hLfin : Module.finrank K L = n.totient := by
    rw [← hMfin]
    exact_mod_cast hrank
  -- Hence the minimal polynomial of `α` over `K` is a monic factor of `Φ_n` of full degree.
  have hdeg : (cyclotomic n K).natDegree ≤ (minpoly K α).natDegree := by
    rw [natDegree_cyclotomic, ← hLfin, IntermediateField.adjoin.finrank hintK]
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintK) (cyclotomic.monic n K)
    (minpoly.dvd K α hαK) hdeg]
  exact minpoly.irreducible hintK

end BaseChange

end TauCeti
