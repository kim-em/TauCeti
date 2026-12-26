/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet
import scripts.DocRoles

set_option doc.verso true

/-!
# Tied rows on the block

This file proves the block step of Ribet's method to first order: some square matrix of tied rows
has, on the block, a determinant whose valuation is at most the length of a module of Ribet
cocycles.

Let $`O` be a discrete valuation ring with fraction field $`K`, $`R_J = O[X_j : j \in J]`, $`G` a
monoid and $`u x : R_J[G] \to A` ($`x \in Y`) a family of representations. Let $`\mathfrak{a}` be
the tie ideal $`\operatorname{tieIdeal}(u, p, \kappa, \tau, \varphi, \varepsilon, \rho_0)` of the
tied normalizer $`\rho_0` of $`(\gamma, a, c_1)` ({name}`TauCeti.tiedNormalizer`), and let the rows
$`z(h)` be coordinates of every $`h - 1` in the $`\operatorname{gen}(i) - 1` modulo $`\mathfrak{a}`;
the _tied rows_ are the rows tied modulo $`\mathfrak{a}` ({name}`TauCeti.MonoidAlgebra.tiedRows`).
Let $`f : R_J[G] \to M_r(O)` be a surjective $`O`-algebra map that kills the tied variables
$`X(\kappa(k))`, such as a block of the representations read at $`X_j = 0`, under which $`\gamma`
acts as a scalar $`y` with $`c_1 (y - 1) = 1`. The main theorem
{forward}`TauCeti.exists_tiedRows_addVal_det_le_length_ribetCocycles` gives a square matrix $`B` of
tied rows with

$`v(\det f(B)) \le \operatorname{length}_O Z`,

where $`f(B)` is the block matrix with blocks $`f(B(r, q))` and $`Z` is the module of Ribet cocycles
$`G \to (K / O)^r` for $`g \mapsto f(g)`, relative to the family $`(u x g - 1)_x`, that vanish at
the $`\tau k` and at $`\gamma` ({name}`TauCeti.ribetCocycles`).

Some square matrix of tied rows has $`v(\det f(B))` equal to the length of the solution module of
the tied rows through $`f` with values in $`K / O`
({name}`TauCeti.exists_addVal_det_eq_length_blockSolutions`), and that solution module is no longer
than the Ribet cocycles vanishing at the points $`t` for which some tied row has, through $`f`, the
image of $`z(t)` ({name}`TauCeti.length_blockSolutions_tiedRows_le_length_ribetCocycles`). The tie
row $`z(\tau(k)) - X(\kappa(k))\,\varepsilon(\kappa(k))(\varphi(k))\,z(\varphi(k))` has the image of
$`z(\tau(k))` because $`f` kills $`X(\kappa(k))`, and $`(\gamma - 1)` times the row of the tied
normalizer has the image of $`z \gamma` because $`c_1 (\gamma - 1)` acts as $`1` through $`f`.

## Main results

* {forward}`TauCeti.exists_tiedRows_addVal_det_le_length_ribetCocycles`: the tied rows on the block.

## Provenance

The statement and the structure of the proof follow grh-lean (https://github.com/lsernau/grh-lean,
at commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC): the source's main theorem on tied rows and the determinant valuation in
[src/New/Congruences/FirstOrder/RibetMatrices.lean][RibetMatrices], which takes for $`f` the
representation $`\rho` at $`X_j = 0` with spanning image, and bounds the determinant by a natural
number $`b_0` bounding the length. Its general step (the source's block-rows lemma) is credited in
the API file ({name}`TauCeti.length_blockSolutions_tiedRows_le_length_ribetCocycles`). Here the
representations enter only through their extensions to the group algebra, the coordinates are taken
modulo the tie ideal, and the block is any surjective algebra map killing the tied variables.

## References

* J. Bellaïche and G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque 324 (2009), for Ribet's method.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[RibetMatrices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetMatrices.lean
-/

public section

open MonoidAlgebra
open scoped Matrix.Module

namespace TauCeti

section BlockRows

variable {O G J I Y A ι r : Type*} [CommRing O] [Monoid G] [Ring A]
  [Algebra (MvPolynomial J O) A] [Module O A] [IsScalarTower O (MvPolynomial J O) A]
  [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]
  {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {κ : I → J} {τ φ : I → G}
  {ε : J → Polynomial O} {gen : ι → G} {z : G → ι → (MvPolynomial J O)[G]} {γ a : G} {c₁ : O}

/-- *Tied rows on the block.* Let {lean}`O` be a discrete valuation ring with fraction field
{lean}`K`, $`R_J = O[X_j]`, and $`u x : R_J[G] \to A` ($`x \in Y`) a family of representations. Let
the rows $`z(h)` be coordinates of every $`h - 1` in the $`\operatorname{gen}(i) - 1` modulo the tie
ideal of the tied normalizer of $`(\gamma, a, c_1)`. Let $`f : R_J[G] \to M_r(O)` be a surjective
{lean}`O`-algebra map that kills the tied variables $`X(\kappa(k))`, under which {lean}`γ` acts as a
scalar {lean}`y` with $`c_1 (y - 1) = 1`. Then some square matrix $`B` of tied rows has
$`v(\det f(B)) \le \operatorname{length}_O Z`, where $`f(B)` is the block matrix with blocks
$`f(B(r, q))` and $`Z` is the module of Ribet cocycles $`G \to (K / O)^r` for $`g \mapsto f(g)`,
relative to the family $`(u x g - 1)_x`, that vanish at the $`\tau k` and at {lean}`γ`. -/
theorem exists_tiedRows_addVal_det_le_length_ribetCocycles [IsDomain O]
    [IsDiscreteValuationRing O] {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    (hz : ∀ h, ∑ i, z h i * (single (gen i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))
    (f : (MvPolynomial J O)[G] →ₐ[O] Matrix r r O) (hf : Function.Surjective f)
    (hX : ∀ k, f (single 1 (MvPolynomial.X (κ k))) = 0) {y : O}
    (hγ : f (single γ 1) = y • 1) (hc₁ : c₁ * (y - 1) = 1) :
    ∃ B : Matrix ι ι (MvPolynomial J O)[G],
      (∀ i, B i ∈ MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))) ∧
      IsDiscreteValuationRing.addVal O (Matrix.comp ι ι r r O (B.map f)).det ≤
        Module.length O (ribetCocycles O (r → K ⧸ LinearMap.range (Algebra.linearMap O K))
          (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 : G → Y → A)
          (fun g ↦ f (single g 1)) (insert γ (Set.range τ))) := by
  obtain ⟨B, hB, hdet⟩ := exists_addVal_det_eq_length_blockSolutions (K := K) f
    (MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))) hf
  refine ⟨B, hB, hdet ▸ length_blockSolutions_tiedRows_le_length_ribetCocycles f hz
    (fun _ hθ ↦ linearCombination_mem_tieIdeal hθ) ?_⟩
  rintro t (rfl | ⟨k, rfl⟩)
  · -- `(γ - 1)` times the normalizer row is tied, with the images of the entries of `z γ`.
    have hn : f (c₁ • (single t 1 - 1)) = 1 :=
      f.map_smul_single_sub_one_of_eq_algebraMap (by rw [hγ, Algebra.algebraMap_eq_smul_one]) hc₁
    exact ⟨_, smul_tiedNormalizerRow_mem_tiedRows_tieIdeal (hz t) (hz a) (r := single t 1 - 1)
      (by simp), fun i ↦ f.map_sub_one_mul_tiedNormalizerRow hn a i⟩
  · -- The tie row of `k` has the images of the entries of `z (τ k)`, as `f` kills `X (κ k)`.
    refine ⟨_, sub_X_smul_mem_tiedRows_tieIdeal (k := k) (hz _) (hz _), fun i ↦ ?_⟩
    simp [Algebra.smul_def, hX]

end BlockRows

end TauCeti
