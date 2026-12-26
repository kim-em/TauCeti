/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import TauCeti.RingTheory.Iwasawa.PseudoIsomorphism

import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# The structure theorem for Iwasawa modules

Let $`O` be a discrete valuation ring with uniformiser $`\varpi`, complete for its maximal ideal,
and let $`\Lambda = O[[X]]` be the Iwasawa algebra over $`O`. An _elementary_ $`\Lambda`-module is a
module $`\Lambda^r \times \prod_i \Lambda/(\varpi^{m_i}) \times \prod_j \Lambda/(F_j^{n_j})` with
each $`F_j` an irreducible distinguished polynomial. Every finitely generated $`\Lambda`-module
admits a pseudo-isomorphism, that is a map with finite kernel and cokernel when the residue field of
$`O` is finite, onto an elementary module. The vertical factors are powers of the uniformiser
$`\varpi`, not of $`p`, which matters when $`O` is ramified over $`\mathbb{Z}_p`.

This specialises the structure theorem over a regular local ring of dimension two
({name}`TauCeti.Iwasawa.exists_isPseudoIsomorphism_prod_pi_quotient_pow`) to $`\Lambda`, whose
height-one primes are $`(\varpi)` and the ideals $`(F)` with $`F` irreducible and distinguished
({name}`PowerSeries.height_eq_one_iff_of_isDiscreteValuationRing`). In terms of the elementary
module, the Iwasawa invariants of a torsion module are $`\mu = \Sigma m_i` and
$`\lambda = \Sigma n_j \deg F_j`, and its characteristic polynomial is $`\prod F_j^{n_j}`.

## Main definitions

* {forward}`TauCeti.Iwasawa.Elementary` of $`O`, $`\varpi`, $`r`, $`m`, $`F`, $`n`: the elementary
  module
  $`O[[X]]^r \times \prod_i O[[X]]/(\varpi^{m_i}) \times \prod_j O[[X]]/(F_j^{n_j})`.

## Main results

* {forward}`TauCeti.Iwasawa.isTorsion_elementary_iff`: over a domain $`O` with $`\varpi \ne 0` and
  nonzero $`F_j`, an elementary module
  {forward}`TauCeti.Iwasawa.Elementary` of $`O`, $`\varpi`, $`r`, $`m`, $`F`, $`n` is torsion over
  $`O[[X]]` iff $`r = 0`.
* {forward}`TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary`: every finitely generated
  $`O[[X]]`-module admits a pseudo-isomorphism onto an elementary module, with every exponent
  positive and every $`F_j` irreducible and distinguished.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, Theorem (5.3.8).
* L. Washington, _Introduction to Cyclotomic Fields_, second edition, GTM 83, Theorem 13.12.
-/

public section

open IsLocalRing PowerSeries
open scoped Polynomial PowerSeries

namespace TauCeti.Iwasawa

/-- The elementary {lean}`O⟦X⟧`-module
$`O[[X]]^r \times \prod_i O[[X]]/(\varpi^{m_i}) \times \prod_j O[[X]]/(F_j^{n_j})`, with vertical
factors indexed by {lean}`Fin a` and horizontal factors indexed by {lean}`Fin b`. -/
abbrev Elementary (O : Type*) [CommRing O] (ϖ : O) (r : ℕ) {a b : ℕ} (m : Fin a → ℕ)
    (F : Fin b → O[X]) (n : Fin b → ℕ) : Type _ :=
  (Fin r → O⟦X⟧) × (∀ i, O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) ×
    ∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}

section Torsion

/-- If an elementary module {lean}`Elementary O ϖ r m F n` over a nontrivial commutative ring
{lean}`O` is torsion, its free rank {lean}`r` vanishes. -/
theorem eq_zero_of_isTorsion_elementary {O : Type*} [CommRing O] [Nontrivial O] {ϖ : O}
    {r a b : ℕ} {m : Fin a → ℕ} {F : Fin b → O[X]} {n : Fin b → ℕ}
    (hE : Module.IsTorsion O⟦X⟧ (Elementary O ϖ r m F n)) : r = 0 :=
  Fin.isEmpty_iff.mp <| isTorsion_pi_self_iff.mp <|
    hE.of_injective (f := LinearMap.inl _ _ _) LinearMap.inl_injective

/-- A rank-zero elementary module {lean}`Elementary O ϖ 0 m F n` over a domain {lean}`O` with
$`\varpi \ne 0` and nonzero horizontal factors is torsion over {lean}`O⟦X⟧`. -/
theorem isTorsion_elementary {O : Type*} [CommRing O] [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0)
    {a b : ℕ} (m : Fin a → ℕ) {F : Fin b → O[X]} (hF : ∀ j, F j ≠ 0) (n : Fin b → ℕ) :
    Module.IsTorsion O⟦X⟧ (Elementary O ϖ 0 m F n) := by
  have hvert (i : Fin a) : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero
        (by rw [map_pow]; exact pow_ne_zero _ (by simpa using C_injective.ne hϖ)))
  have hhor (j : Fin b) : Module.IsTorsion O⟦X⟧
      (O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero
        ((Polynomial.coe_eq_zero_iff).not.mpr (pow_ne_zero _ (hF j))))
  exact (Module.IsTorsion.pi Fin.elim0).prod
    ((Module.IsTorsion.pi hvert).prod (Module.IsTorsion.pi hhor))

/-- Over a domain {lean}`O` with $`\varpi \ne 0` and nonzero horizontal factors $`F_j`, an
elementary module {lean}`Elementary O ϖ r m F n` is torsion over {lean}`O⟦X⟧` if and only if
$`r = 0`. -/
theorem isTorsion_elementary_iff {O : Type*} [CommRing O] [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0)
    {r a b : ℕ} {m : Fin a → ℕ} {F : Fin b → O[X]} (hF : ∀ j, F j ≠ 0) {n : Fin b → ℕ} :
    Module.IsTorsion O⟦X⟧ (Elementary O ϖ r m F n) ↔ r = 0 :=
  ⟨eq_zero_of_isTorsion_elementary, fun hr ↦ hr ▸ isTorsion_elementary hϖ m hF n⟩

end Torsion

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {ϖ : O} {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]

/-- *The structure theorem for Iwasawa modules.* Let {lean}`O` be a discrete valuation ring with
uniformiser {lean}`ϖ`, complete for its maximal ideal. Every finitely generated {lean}`O⟦X⟧`-module
admits a pseudo-isomorphism onto an elementary module
$`O[[X]]^r \times \prod_i O[[X]]/(\varpi^{m_i}) \times \prod_j O[[X]]/(F_j^{n_j})` with every $`m_i`
and $`n_j` positive and every $`F_j` irreducible and distinguished. Neukirch–Schmidt–Wingberg,
Theorem (5.3.8). -/
theorem exists_isPseudoIsomorphism_elementary (hϖ : Irreducible ϖ) [Module.Finite O⟦X⟧ M] :
    ∃ (r a b : ℕ) (m : Fin a → ℕ) (F : Fin b → O[X]) (n : Fin b → ℕ), (∀ i, m i ≠ 0) ∧
      (∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ n j ≠ 0) ∧
        ∃ f : M →ₗ[O⟦X⟧] Elementary O ϖ r m F n, IsPseudoIsomorphism f := by
  classical
  obtain ⟨r, ι, _, 𝔭, n, h𝔭n, f, hf⟩ := exists_isPseudoIsomorphism_prod_pi_quotient_pow
    (A := O⟦X⟧) (M := M) (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).le
  -- Each height-one prime is `(ϖ)` or is generated by an irreducible distinguished polynomial.
  let p (i : ι) : Prop := (𝔭 i).asIdeal = Ideal.span {C ϖ}
  choose G hG using fun i : {i // ¬ p i} ↦
    ((height_eq_one_iff_of_isDiscreteValuationRing hϖ (𝔭 i).asIdeal).mp (h𝔭n i).1).resolve_left
      i.property
  let eV := Fintype.equivFin {i // p i}
  let eH := Fintype.equivFin {i // ¬ p i}
  refine ⟨r, _, _, fun k ↦ n (eV.symm k), fun k ↦ G (eH.symm k), fun k ↦ n (eH.symm k),
    fun k ↦ (h𝔭n _).2, fun k ↦ ⟨(hG _).1, (hG _).2.1, (h𝔭n _).2⟩, ?_⟩
  -- Split the product over `ι` into its vertical and horizontal factors, and reindex both.
  let split : (∀ i, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) ≃ₗ[O⟦X⟧]
      (∀ i : {i // p i}, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) ×
        ∀ i : {i // ¬ p i}, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i :=
    { Equiv.piEquivPiSubtypeProd p _ with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eVert := LinearEquiv.piCongrLeft' O⟦X⟧ (fun i : {i // p i} ↦ O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i)
      eV ≪≫ₗ LinearEquiv.piCongrRight fun k ↦ Submodule.quotEquivOfEq _
        (Ideal.span {C (ϖ ^ n (eV.symm k))})
        (by rw [(eV.symm k).property, Ideal.span_singleton_pow, map_pow])
  let eHor := LinearEquiv.piCongrLeft' O⟦X⟧ (fun i : {i // ¬ p i} ↦ O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i)
      eH ≪≫ₗ LinearEquiv.piCongrRight fun k ↦ Submodule.quotEquivOfEq _
        (Ideal.span {((G (eH.symm k) ^ n (eH.symm k) : O[X]) : O⟦X⟧)})
        (by rw [(hG _).2.2, Ideal.span_singleton_pow, Polynomial.coe_pow])
  exact ⟨((LinearEquiv.refl _ _).prodCongr (split ≪≫ₗ eVert.prodCongr eHor)).toLinearMap ∘ₗ f,
    (IsPseudoIsomorphism.of_bijective (LinearEquiv.bijective _)).comp hf⟩

end TauCeti.Iwasawa
