/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Injective
import TauCeti.FieldTheory.Minpoly.Dvd
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation uniqueness at selected roots

Habiro's evaluation uniqueness theorem ({name}`TauCeti.CycloCompletion.universalValues_injective`)
determines an element of $`R[q]^S` by its universal values, its residues in the residue algebras
$`R[q]/(\Phi_m)`. This file evaluates at one selected root $`\zeta_m` of each $`\Phi_m` instead.

Let $`\zeta` be a root of $`\Phi_n` in a nontrivial algebra $`K` over a field $`F` containing $`R`.
If $`\Phi_n` is irreducible over $`F`, it divides every polynomial over $`R` vanishing at $`\zeta`
({name}`Polynomial.Monic.dvd_of_aeval_eq_zero`), so evaluation at $`\zeta` is injective on
$`R[q]/(\Phi_n)` ({forward}`TauCeti.CycloCompletion.evalRoot_eq_zero_iff`). Hence the values at
selected roots determine the universal values, and *Habiro's Theorem 6.2* follows: over a ring
algebraic over $`\mathbb{Z}`, with $`S` connected, if infinitely many orders $`m` of
$`T \subseteq S` are adjacent to one order of $`S` and every $`\Phi_m`, $`m \in T`, is irreducible
over $`F`, the values at the selected roots determine the elements of $`R[q]^S`
({forward}`TauCeti.CycloCompletion.pi_evalRoot_injective`). Over $`\mathbb{Z}` every $`\Phi_m` is
irreducible over $`\mathbb{Q}`, so the values at infinitely many roots of prime order determine an
element of the Habiro ring.

The irreducibility cannot be dropped from {forward}`TauCeti.CycloCompletion.evalRoot_eq_zero_iff`:
over $`\mathbb{C}`, where $`\Phi_4 = (q - i)(q + i)`, evaluation at $`i` kills the class of $`q - i`
modulo $`\Phi_4`, which is not zero.

## Main results

* {forward}`TauCeti.CycloCompletion.evalRoot_eq_zero_iff`: at a root of $`\Phi_n`, if $`\Phi_n` is
  irreducible over a field containing $`R`, a completed element vanishes exactly when its residue
  modulo $`\Phi_n` does.
* {forward}`TauCeti.CycloCompletion.pi_evalRoot_injective`: *Habiro's Theorem 6.2*, evaluation
  uniqueness at selected roots.

## References

* K. Habiro, _Cyclotomic completions of polynomial rings_, Publ. Res. Inst. Math. Sci. *40*
  (2004), 1127–1146, Theorem 6.2 and its proof, pp. 1140–1141.
-/

public section

open Polynomial

namespace TauCeti

open PolyFamilyLimit

namespace CycloCompletion

variable {R : Type*} [CommRing R] {S T : Set ℕ}

/-- Let {lean}`ζ` be a root of $`\Phi_n` in a nontrivial algebra {lean}`K` over a field {lean}`F`
containing {lean}`R`. If $`\Phi_n` is irreducible over {lean}`F`, a completed element vanishes at
{lean}`ζ` exactly when its residue modulo $`\Phi_n` vanishes. -/
theorem evalRoot_eq_zero_iff {F K : Type*} [Field F] [Algebra R F] [FaithfulSMul R F]
    [Ring K] [Nontrivial K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] {n : ℕ}
    (hn : n ∈ S) {ζ : K} (hζ : aeval ζ (cyclotomic n R) = 0) (hirr : Irreducible (cyclotomic n F))
    {x : CycloCompletion R S} :
    evalRoot hn ζ hζ x = 0 ↔
      proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x = 0 := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn ζ hζ dvd_rfl hp.symm, ← hp, AdjoinRoot.mk_eq_zero]
  exact ⟨(cyclotomic.monic n R).dvd_of_aeval_eq_zero (F := F) (by rwa [map_cyclotomic]) hζ,
    fun ⟨q, hq⟩ ↦ by rw [hq, map_mul, hζ, zero_mul]⟩

/-- *Habiro's Theorem 6.2.* Let {lean}`R` be algebraic over $`\mathbb{Z}`, let {lean}`S` be
connected over {lean}`R`, and let $`T \subseteq S` contain infinitely many orders adjacent to one
order $`n \in S`. Select a root $`\zeta_m` of $`\Phi_m` for each $`m \in T` in a nontrivial algebra
{lean}`K` over a field {lean}`F` containing {lean}`R`. If every $`\Phi_m`, $`m \in T`, is
irreducible over {lean}`F`, the values at the selected roots determine the elements of $`R[q]^S`. -/
theorem pi_evalRoot_injective [Algebra.IsAlgebraic ℤ R] {F K : Type*} [Field F] [Algebra R F]
    [FaithfulSMul R F] [Ring K] [Nontrivial K] [Algebra R K] [Algebra F K]
    [IsScalarTower R F K] (hS : IsCycloAdjConnected R S) (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S)
    (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) (ζ : T → K)
    (hζ : ∀ m : T, aeval (ζ m) (cyclotomic (m : ℕ) R) = 0)
    (hirr : ∀ m : T, Irreducible (cyclotomic (m : ℕ) F)) :
    Function.Injective (AlgHom.pi fun m : T ↦ evalRoot (hTS m.property) (ζ m) (hζ m)) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R F).isDomain (algebraMap R F)
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦
    (injective_iff_map_eq_zero _).1 (universalValues_injective hS hTS hn hadj) x (funext fun m ↦ ?_)
  rw [universalValues_apply, Pi.zero_apply,
    ← evalRoot_eq_zero_iff (hTS m.property) (hζ m) (hirr m)]
  exact congrFun hx m

end CycloCompletion

end TauCeti
