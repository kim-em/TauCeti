/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois

import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius and inertia compatibility for $`p`-adic decomposition groups

Let $`K` be a field, $`\Omega` an algebraically closed normal extension of $`K`, $`e`, a ring
homomorphism from $`\Omega` to {name}`PadicAlgCl` $`p` an embedding, and
$`A = e^{-1}(\mathcal{O}_{\mathbb{Q}_p^{alg}})` the place of $`\Omega` it induces. The topological
group isomorphism {name}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` applied to $`K` and $`e`
identifies the decomposition group of $`A` in $`\operatorname{Gal}(\Omega/K)` with the subgroup of
$`\operatorname{Gal}(\mathbb{Q}_p^{alg}/\mathbb{Q}_p)` fixing $`e(K)`, via $`j(g)(e(x)) = e(g(x))`.

Using the closedness of $`\{x \mid \|x\| \le 1 \to \|\sigma(x) - x^q\| < 1\}` in ultrametric normed
groups ({name}`IsUltrametricDist.isClosed_setOf_norm_le_imp_norm_lt`) and density of $`e(\Omega)` in
$`\mathbb{Q}_p^{alg}`, $`j(g)` is a $`q`-Frobenius element ({name}`ValuationSubring.IsFrob`) for
$`\mathcal{O}_{\mathbb{Q}_p^{alg}}` iff $`g` acts as $`x \mapsto x^q` on the residue field of $`A`
({forward}`TauCeti.PadicAlgCl.isFrob_decompositionSubgroupEquiv_iff`). Taking $`q = 1` gives inertia
compatibility ({forward}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff`).

## Main results

* {forward}`TauCeti.PadicAlgCl.residue_smul_eq_pow_iff_norm_lt_one`: the $`q`-Frobenius residue
  congruence for $`g` on $`e^{-1}(\mathcal{O}_{\mathbb{Q}_p^{alg}})` equals
  $`\|j(g)(e x) - (e x)^q\| < 1`.
* {forward}`TauCeti.PadicAlgCl.isFrob_decompositionSubgroupEquiv_iff`: $`j(g)` is a $`q`-Frobenius
  element ({name}`ValuationSubring.IsFrob`) for {name}`PadicAlgCl.integerValuationSubring` iff $`g`
  acts as $`x \mapsto x^q` on the residue field of $`A`.
* {forward}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff`: $`j(g)` lies in the
  inertia group of $`\mathcal{O}_{\mathbb{Q}_p^{alg}}` iff $`g` lies in the inertia group of $`A`.

## Provenance

Adapted and generalized from the source's Frobenius criterion for its $`p`-adic place embedding and
the source's criterion for Weil pairs with exponent zero in
[src/Lib/GaloisRep/Main/LocalConditions.lean][LocalConditions] of the grh-lean repository
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), stated for an arbitrary field $`K` and algebraically closed normal extension $`\Omega` via
{name}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv`, {name}`ValuationSubring.IsFrob`, and
{name}`ValuationSubring.inertiaGroup`.

[LocalConditions]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/LocalConditions.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open PadicAlgCl ValuationSubring

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime]
variable (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

/-- On an integral element $`x \in e^{-1}(\mathcal{O}_{\mathbb{Q}_p^{alg}})`, the residue congruence
$`g \cdot x \equiv x^q` is equivalent to $`\|j(g)(e x) - (e x)^q\| < 1`. -/
theorem residue_smul_eq_pow_iff_norm_lt_one
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K)
    (x : (integerValuationSubring p).comap e) (q : ℕ) :
    IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q ↔
      ‖(decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x.val) -
        e x.val ^ q‖ < 1 := by
  rw [residue_smul_eq_pow_iff, AlgEquiv.smul_def, ValuationSubring.mem_nonunits_comap,
    mem_nonunits_integerValuationSubring, map_sub, map_pow,
    ← decompositionSubgroupEquiv_apply_apply K e g x.val]

/-- {lean}`decompositionSubgroupEquiv K e g` is a {lean}`q`-Frobenius element
({name}`ValuationSubring.IsFrob`) for {lean}`PadicAlgCl.integerValuationSubring p` if and only if
{lean}`g` acts as the {lean}`q`-th power map on the residue field of
$`e^{-1}(\mathcal{O}_{\mathbb{Q}_p^{alg}})`. -/
theorem isFrob_decompositionSubgroupEquiv_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) (q : ℕ) :
    (integerValuationSubring p).IsFrob (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) q
        (decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ↔
      ∀ x : (integerValuationSubring p).comap e,
        IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q := by
  let σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := decompositionSubgroupEquiv K e g
  have hclosed : IsClosed {x : PadicAlgCl p | ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1} :=
    IsUltrametricDist.isClosed_setOf_norm_le_imp_norm_lt
      ((AlgEquiv.continuous_padicAlgCl σ).sub (continuous_pow q)) one_ne_zero 1
  simp only [TauCeti.PadicAlgCl.isFrob_iff, AlgEquiv.smul_def]
  calc
    (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1)
      ↔ ∀ x : Ω, ‖e x‖ ≤ 1 → ‖σ (e x) - e x ^ q‖ < 1 :=
        ⟨fun h x ↦ h (e x), fun h ↦ isClosed_property (RingHom.denseRange_padicAlgCl e) hclosed h⟩
    _ ↔ ∀ x : (integerValuationSubring p).comap e,
          IsLocalRing.residue _ (g • x) = IsLocalRing.residue _ x ^ q :=
        ⟨fun h x ↦ (residue_smul_eq_pow_iff_norm_lt_one K e g x q).mpr
            (h x.val (mem_integerValuationSubring.mp x.property)),
          fun h x hx ↦ (residue_smul_eq_pow_iff_norm_lt_one K e g
            ⟨x, mem_integerValuationSubring.mpr hx⟩ q).mp
            (h ⟨x, mem_integerValuationSubring.mpr hx⟩)⟩

/-- {lean}`decompositionSubgroupEquiv K e` preserves and reflects membership in the inertia group.
-/
theorem decompositionSubgroupEquiv_mem_inertiaGroup_iff
    (g : ((integerValuationSubring p).comap e).decompositionSubgroup K) :
    (decompositionSubgroupEquiv K e g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ∈
      (integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ↔
      g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K := by
  simpa [ValuationSubring.mem_inertiaGroup_iff, mem_inertiaSubgroup_iff] using
    isFrob_decompositionSubgroupEquiv_iff K e g 1

end TauCeti.PadicAlgCl
