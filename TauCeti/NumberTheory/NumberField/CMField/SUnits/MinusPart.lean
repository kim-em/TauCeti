/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsValuation
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.Flat.Stability
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.End.AntiInvariant
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The valuation of S-units of a CM field on minus parts

Let $`L/K` be an extension of number fields with $`L` a CM field, $`S` a finite set of primes of
$`K`, $`U` the $`S`-units of $`L` (the units at every prime of $`L` not above $`S`) and $`X` the
free abelian group on the primes of $`L` above $`S`. The valuation map $`o : U \to X`,
{name}`TauCeti.ClassFieldTheory.sUnitsValuation`, records the valuations of an $`S`-unit at the
primes above $`S`; it is equivariant for $`\operatorname{Aut}(L/K)`. Suppose that some
$`c \in \operatorname{Aut}(L/K)` acts on $`L` as its complex conjugation, as it does when $`K` is
totally real.

The main result is that after tensoring with any $`\mathbb{Q}`-algebra $`R` (such as $`\mathbb{Q}`
itself, or a $`p`-adic field containing the values of a character), $`o` restricts to an isomorphism
between the minus parts, the $`-1`-eigenspaces of $`c`:

$`(R \otimes U)^- \simeq (R \otimes X)^-`.

This is the valuation isomorphism $`U^- \otimes \mathbb{Q} \cong X^- \otimes \mathbb{Q}` that makes
Gross's $`p`-adic regulator well defined: it identifies the $`\chi`-components of the $`p`-units and
of the divisors above $`p` for a totally odd character $`\chi`. The proof has three inputs:

* $`o` has finite cokernel, because the class number of $`L` kills the class group
  ({name (scope := "TauCeti.RingTheory.DedekindDomain.SInteger.Rank")}`TauCeti.finiteIndex_range_unitValuation`),
  so $`R \otimes o` is surjective
  ({name}`TauCeti.ClassFieldTheory.baseChange_sUnitsValuation_surjective`);
* the kernel of $`o` is the group of units of $`\mathcal{O} L` ({name}`Set.unitValuation_ker`), and
  a unit $`u` of a CM field satisfies $`u / c(u) \in \mu(L)` (Mathlib's
  {name (full := NumberField.IsCMField.unitsMulComplexConjInv)}`IsCMField.unitsMulComplexConjInv`),
  so after tensoring with $`R`, which is flat over $`\mathbb{Z}`, the kernel of $`R \otimes o` is
  fixed by $`c`;
* a surjection, intertwining an involution, whose kernel lies in the plus part restricts to an
  isomorphism of minus parts when $`2` is invertible
  ({name}`TauCeti.End.bijective_restrict_ker_one_add`).

## Main definitions and results

* {forward}`TauCeti.ClassFieldTheory.exists_smul_pow_eq_pow_of_mem_unit_empty`: an $`S`-unit which
  is a unit of $`\mathcal{O} L` has a nonzero power fixed by the complex conjugation.
* {forward}`TauCeti.ClassFieldTheory.ker_baseChange_sUnitsValuation_le`: the kernel of
  $`R \otimes o` is fixed by the complex conjugation.
* {forward}`TauCeti.ClassFieldTheory.sUnitsValuationMinusEquiv`: the isomorphism
  $`(R \otimes U)^- \simeq (R \otimes X)^-` induced by $`R \otimes o`.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, _On the Gross–Stark conjecture_, Ann. of Math. 188
  (2018), 833–870, §1, (5)–(6), and §1.1.
* B. H. Gross, _p-adic L-series at s = 0_, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField LinearMap
open scoped NumberField TensorProduct

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

variable (R : Type*) [CommRing R] [Algebra ℚ R] [IsCMField L] {c : L ≃ₐ[K] L}

omit [NumberField K] in
/-- *The complex conjugation fixes the units modulo torsion*: if {lean}`c` acts on the CM field
{lean}`L` as its complex conjugation, then an {lean}`S`-unit {lean}`u` which is a unit at every
prime of {lean}`L` has a nonzero power fixed by {lean}`c`. Indeed $`u / c(u)` is a root of unity. -/
theorem exists_smul_pow_eq_pow_of_mem_unit_empty (hc : ∀ x, c x = IsCMField.complexConj L x)
    {u : (primesAbove (𝓞 K) (𝓞 L) ↑S).unit L}
    (hu : (u : Lˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L) :
    ∃ n : ℕ, 0 < n ∧ (c • u) ^ n = u ^ n := by
  obtain ⟨e, he⟩ := (Set.mem_unit_empty_iff L).1 hu
  obtain ⟨n, hn, hpow⟩ :=
    (isOfFinOrder_of_finite (IsCMField.unitsMulComplexConjInv L e)).exists_pow_eq_one
  have hpow : (IsCMField.unitsComplexConj L e) ^ n = e ^ n := by
    have := congrArg Subtype.val hpow
    simp only [IsCMField.unitsMulComplexConjInv_apply, mul_pow, inv_pow, SubmonoidClass.coe_pow,
      OneMemClass.coe_one, mul_inv_eq_one] at this
    exact this.symm
  refine ⟨n, hn, Subtype.ext (Units.ext ?_)⟩
  have hval := congrArg (fun z : (𝓞 L)ˣ ↦ algebraMap (𝓞 L) L (z : 𝓞 L)) hpow
  simp only [Units.val_pow_eq_pow_val, map_pow] at hval
  simpa [AlgEquiv.smul_units_def, hc, ← he] using hval

/-- After tensoring with a $`\mathbb{Q}`-algebra {lean}`R`, the complex conjugation fixes every
vector killed by the valuation of {lean}`S`-units. -/
theorem ker_baseChange_sUnitsValuation_le (hc : ∀ x, c x = IsCMField.complexConj L x) :
    ker ((sUnitsValuation (L := L) S).hom.toLinearMap.baseChange R) ≤
      ker (1 - ((sUnitsRep (K := K) L ↑S).ρ c).baseChange R) := by
  have : Module.Flat ℤ R := Module.Flat.trans ℤ ℚ R
  rw [← baseChange_one, ← baseChange_sub]
  refine ker_baseChange_le_ker_baseChange _ (S := nonZeroDivisors ℤ)
    (fun s hs ↦ TauCeti.isUnit_algebraMap_int_of_mem_nonZeroDivisors hs) fun u hu ↦ ?_
  obtain ⟨n, hn, hpow⟩ :=
    exists_smul_pow_eq_pow_of_mem_unit_empty S hc ((sUnitsValuation_hom_apply_eq_zero_iff S u).1 hu)
  refine ⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne'), ?_⟩
  have hpow := congrArg Additive.ofMul hpow.symm
  rw [ofMul_pow, ofMul_pow] at hpow
  have hρ : (sUnitsRep L ↑S).ρ c u =
      Additive.ofMul (c • Additive.toMul (α := (primesAbove (𝓞 K) (𝓞 L) ↑S).unit L) u) :=
    Rep.ofMulDistribMulAction_ρ_apply_apply (G := (primesAbove (𝓞 K) (𝓞 L) ↑S).unit L) c u
  rw [LinearMap.sub_apply, one_apply_eq_self, smul_sub, sub_eq_zero, hρ]
  exact_mod_cast hpow

/-- *The valuation isomorphism on minus parts.* Let {lean}`L` be a CM field and
$`c \in \operatorname{Aut}(L/K)` its complex conjugation. After tensoring with a
$`\mathbb{Q}`-algebra {lean}`R`, the valuation of {lean}`S`-units restricts to an isomorphism from
the $`-1`-eigenspace of {lean}`c` on $`R \otimes U` onto the $`-1`-eigenspace of {lean}`c` on the
free {lean}`R`-module $`R \otimes X` on the primes of {lean}`L` above {lean}`S`. It is the
restriction of the $`\operatorname{Aut}(L/K)`-equivariant map $`R \otimes o`
({forward}`TauCeti.ClassFieldTheory.coe_sUnitsValuationMinusEquiv_apply`).
-/
def sUnitsValuationMinusEquiv (hc : ∀ x, c x = IsCMField.complexConj L x) :
    ker (1 + ((sUnitsRep (K := K) L ↑S).ρ c).baseChange R) ≃ₗ[R]
      ker (1 + ((Rep.ofMulAction ℤ (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S)).ρ c).baseChange R) :=
  letI : Invertible (2 : R) := (Invertible.map (algebraMap ℚ R) 2).copy 2 (map_ofNat _ 2).symm
  LinearEquiv.ofBijective _ <| TauCeti.End.bijective_restrict_ker_one_add
    (f := (sUnitsValuation S).hom.toLinearMap.baseChange R)
    (by
      rw [← baseChange_pow, ← map_pow, sq, IsCMField.mul_self_eq_one_of_forall_eq_complexConj hc]
      simp)
    (by rw [← baseChange_comp, ← baseChange_comp, (sUnitsValuation S).hom.isIntertwining' c])
    (baseChange_sUnitsValuation_surjective S R) (ker_baseChange_sUnitsValuation_le S R hc)

/-- The isomorphism of minus parts is the restriction of the rationalized valuation map. -/
@[simp]
theorem coe_sUnitsValuationMinusEquiv_apply (hc : ∀ x, c x = IsCMField.complexConj L x)
    (x : ker (1 + ((sUnitsRep (K := K) L ↑S).ρ c).baseChange R)) :
    (sUnitsValuationMinusEquiv S R hc x : R ⊗[ℤ] MonoidAlgebra ℤ (primesAbove (𝓞 K) (𝓞 L) ↑S)) =
      (sUnitsValuation S).hom.toLinearMap.baseChange R x :=
  (rfl)

end TauCeti.ClassFieldTheory
