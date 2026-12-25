/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.EmbeddedIndex
public import TauCeti.LowDimTopology.Bordered.Grading.Refined
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Opposite.RefinedGrading
import TauCeti.Algebra.Group.Subgroup.Pointwise
import scripts.DocRoles

set_option doc.verso true

/-!
# The type $`D` gradings of domains and generators of a bordered Heegaard diagram

A bordered Heegaard diagram $`H` with boundary the pointed matched circle $`Z` has a type $`A`
module over $`A(Z)` and a type $`D` structure over $`A(-Z)`. The gradings of the type $`A` module
come from the grading $`g'(B)` of domains
({name}`TauCeti.BorderedHeegaardRegionSystem.domainGrading`) and its refinement
$`g(B) = \psi(o(x)) g'(B) \psi(o(y))^{-1}`
({name}`TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading`). Lipshitz, Ozsváth and Thurston
grade the type $`D` structure by the same domains read in the grading group of $`-Z`, through the
anti-isomorphism $`R` induced by the identity map $`r : Z \to -Z`, which keeps the Maslov component
and the boundary of a class as a $`0`-chain ({name}`TauCeti.StrandGradingGroup.revChain`). This file
develops that grading.

* *Domains.* The type $`D` grading of a domain $`B` from $`x` to $`y` is $`R(g'(B))`
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.typeDDomainGrading`). Since $`R` reverses
  products, it is anti-multiplicative under juxtaposition. It is related to the embedded index by
  Lipshitz, Ozsváth and Thurston's Lemma 10.20: for a compatible chord sequence
  $`\rho = (\rho_1, \ldots, \rho_k)`, the gradings of the reversed chords $`-\rho_i` in $`A(-Z)`
  multiply with $`R(g'(B))` to
  $`gr'(-\rho_1) \cdots gr'(-\rho_k) R(g'(B)) = \left(\sum_i (2 \iota(\rho_i) + 1) - \operatorname{ind}(B, \rho), 0\right)`,
  that is to $`\lambda^{-\operatorname{ind}(B, \rho)}` when each $`\rho_i` is a single chord. This
  identity in the grading group is the index input for the grading law
  $`gr(a) gr(y) = \lambda^{-1} gr(x)` of the structure map $`\delta^1` of the type $`D` structure
  ({module -checked}`TauCeti.LowDimTopology.Bordered.Grading.TypeDCoefficient`). The boundary of
  $`gr'(-\rho_i)` cancels that of $`R(gr'(\rho_i))`: this is why $`R` keeps the boundary, unlike the
  rotation of diagrams {name}`TauCeti.StrandGradingGroup.rev`.
* *Refined gradings.* With grading refinement data $`\psi` for $`Z`, the type $`D` structure is
  graded by the reverse refinement data $`\psi_{-Z}(s) = R(\psi(s^c))^{-1}` for $`-Z`, with base set
  $`s_0^c` ({name}`TauCeti.MatchedGradingRefinement.shift_compl_rev`, the data
  {name}`TauCeti.MatchedGradingRefinement.compl` of {name}`TauCeti.MatchedGradingRefinement.rev` of
  ψ), which sit at the complementary occupancies $`I_D(x) = I(o(x)^c)` of the generators. The
  refined type $`D` grading of a domain is $`R(g(B))`
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading`), and Lipshitz, Ozsváth
  and Thurston's equation (10.36) identifies it with
  $`\psi_{-Z}(o(y)^c) R(g'(B)) \psi_{-Z}(o(x)^c)^{-1}`. It lies in the group
  $`G(-Z) = G' \sqcap \operatorname{matchedSubgroup}(M \circ \operatorname{rev})` of the reversed
  matched circle.
* *Generators.* The refined type $`D` gradings of the periodic domains at $`x` form the subgroup
  $`R(P(x))` of $`G(-Z)`
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDPeriodicGradings`), and the refined
  type $`D` grading of a generator $`x` in the $`\varepsilon`-class of a base generator $`x_0` is
  the left coset $`R(g(B)) R(P(x_0))` for any domain $`B` from $`x_0` to $`x` with basepoint
  multiplicity zero ({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDGeneratorGrading`).
  The cosets are taken in the ambient grading group; when $`\#o(x_0) = \#s_0` their representatives
  $`R(g(B))` lie in $`G(-Z)`, so they give elements of the left $`G(-Z)`-set $`G(-Z)/R(P(x_0))`, as
  the gradings of type $`D` structures do. A domain $`B` from $`x` to $`y` acts on it by
  $`gr(y) = R(g(B)) \cdot gr(x)`.
* *Changing the refinement data.* For $`\xi(s) = \psi'(s) \psi(s)^{-1}`, the refined type $`D`
  gradings change by $`R(g_{\psi}'(B)) = R(\xi(o(y)))^{-1} R(g_{\psi}(B)) R(\xi(o(x)))` and the
  subgroups $`R(P(x))` and the gradings of generators change accordingly.

## Main definitions

* {forward}`TauCeti.BorderedHeegaardRegionSystem.typeDDomainGrading`: the type $`D` grading
  $`R(g'(B))`.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading`: the refined type $`D`
  grading $`R(g(B))`.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDPeriodicGradings`: the subgroup
  $`R(P(x))`.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDGeneratorGrading`: the refined type
  $`D` grading $`R(g(B)) R(P(x_0))` of a generator.

## Main results

In the namespace {name}`TauCeti.BorderedHeegaardRegionSystem`:

* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.typeDDomainGrading_add)}`IsDomainBetween.typeDDomainGrading_add`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedTypeDDomainGrading_add)}`IsDomainBetween.refinedTypeDDomainGrading_add`:
  the type $`D` gradings reverse juxtaposition, $`R(g(D + E)) = R(g(E)) R(g(D))`.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.prod_grading_rev_mul_typeDDomainGrading)}`prod_grading_rev_mul_typeDDomainGrading`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow)}`prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow`:
  Lemma 10.20 of Lipshitz, Ozsváth and Thurston, relating the type $`D` grading of a domain to the
  reversed chords and the embedded index.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading_eq)}`refinedTypeDDomainGrading_eq`:
  equation (10.36), the refined type $`D` grading through the reverse refinement data at the
  complementary occupancies.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.shift_mul_prod_grading_rev_mul_inv_mul_refinedTypeDDomainGrading_eq_lambda_zpow)}`shift_mul_prod_grading_rev_mul_inv_mul_refinedTypeDDomainGrading_eq_lambda_zpow`:
  Lemma 10.20 for the refined gradings.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedTypeDDomainGrading_mem_gPrime_inf_matchedSubgroup)}`IsDomainBetween.refinedTypeDDomainGrading_mem_gPrime_inf_matchedSubgroup`:
  the refined type $`D` grading lies in $`G(-Z)`.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedTypeDPeriodicGradings_le_gPrime_inf_matchedSubgroup)}`refinedTypeDPeriodicGradings_le_gPrime_inf_matchedSubgroup`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedTypeDPeriodicGradings_eq)}`IsDomainBetween.refinedTypeDPeriodicGradings_eq`:
  $`R(P(x))` is a subgroup of $`G(-Z)`, conjugated by $`R(g(D))` along a domain $`D`.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedTypeDGeneratorGrading_eq)}`IsDomainBetween.refinedTypeDGeneratorGrading_eq`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedTypeDGeneratorGrading_eq_smul)}`IsDomainBetween.refinedTypeDGeneratorGrading_eq_smul`:
  the grading of a generator does not depend on the domain computing it, and
  $`gr(y) = R(g(B)) \cdot gr(x)`.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading_eq_inv_mul_refinedTypeDDomainGrading_mul)}`refinedTypeDDomainGrading_eq_inv_mul_refinedTypeDDomainGrading_mul`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedTypeDPeriodicGradings_eq_smul_refinedTypeDPeriodicGradings)}`refinedTypeDPeriodicGradings_eq_smul_refinedTypeDPeriodicGradings`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedTypeDGeneratorGrading_eq_mk_of_refinedTypeDGeneratorGrading_eq_mk)}`refinedTypeDGeneratorGrading_eq_mk_of_refinedTypeDGeneratorGrading_eq_mk`:
  changing the grading refinement data.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §10.4 (the
  anti-homomorphism $`R` (10.19), Lemma 10.20 and the grading of $`CFD`) and §10.5 (the reverse of
  grading refinement data, equation (10.36) and Definition 10.37 of the refined grading of $`CFD`).
-/

public section

open Finset MulOpposite

open scoped Pointwise

namespace TauCeti

open StrandGradingGroup

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
  [Fintype Point] [DecidableEq Region] [Fintype Region]

/-! ### The type $`D` grading of domains -/

section TypeD

variable (χ : Region → ℤ)

/-- The *type {lean}`D` grading* $`R(g'(D))` of a domain {lean}`D` from the generator {lean}`x` to
the generator {lean}`y`: the grading $`g'(D)` of the domain read in the grading group of the
reversed matched circle through the reversal $`R` keeping classes as chains, for the Euler
characteristics {lean}`χ` of the regions. -/
def typeDDomainGrading (x y : H.Generator) (D : Region → ℤ) : StrandGradingGroup (Fin n) :=
  (revChain n (H.domainGrading χ x y D)).unop

theorem typeDDomainGrading_def (x y : H.Generator) (D : Region → ℤ) :
    H.typeDDomainGrading χ x y D = (revChain n (H.domainGrading χ x y D)).unop :=
  (rfl)

@[simp]
theorem typeDDomainGrading_maslov (x y : H.Generator) (D : Region → ℤ) :
    (H.typeDDomainGrading χ x y D).maslov =
      -(H.eulerMeasure χ D + H.generatorPointMeasure x D + H.generatorPointMeasure y D) := by
  simp [typeDDomainGrading_def]

@[simp]
theorem typeDDomainGrading_boundary (x y : H.Generator) (D : Region → ℤ) (i : Fin n) :
    (H.typeDDomainGrading χ x y D).boundary i = H.borderClass D i.rev := by
  simp [typeDDomainGrading_def]

/-- The zero domain has type $`D` grading $`1`. -/
@[simp]
theorem typeDDomainGrading_zero (x : H.Generator) : H.typeDDomainGrading χ x x 0 = 1 := by
  simp [typeDDomainGrading_def]

/-- Reversing a domain inverts its type {lean}`D` grading. -/
theorem typeDDomainGrading_neg (x y : H.Generator) (D : Region → ℤ) :
    H.typeDDomainGrading χ y x (-D) = (H.typeDDomainGrading χ x y D)⁻¹ := by
  rw [typeDDomainGrading_def, typeDDomainGrading_def, domainGrading_neg, map_inv, unop_inv]

/-- *The type $`D` grading through a chord sequence* (Lipshitz, Ozsváth and Thurston, Lemma 10.20).
If the border class of {lean}`B` is the sum of the classes of the chord sets
$`\rho = (\rho_1, \ldots, \rho_k)`, the gradings of the reversed chord sets $`-\rho_i` in the
strands algebra of the reversed matched circle (the diagrams rotated by half a turn and relabelled
along {name}`Fin.rev`) multiply with the type $`D` grading of {lean}`B` to an element of class zero:
$`gr'(-\rho_1) \cdots gr'(-\rho_k) R(g'(B)) = \left(\sum_i (2 \iota(\rho_i) + 1) - \operatorname{ind}(B, \rho), 0\right)`,
where $`\iota(\rho_i)` is the Maslov component of the grading of $`\rho_i`. -/
theorem prod_grading_rev_mul_typeDDomainGrading (x y : H.Generator) {B : Region → ℤ}
    {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum) :
    (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod * H.typeDDomainGrading χ x y B =
      StrandGradingGroup.mk
        ((ρ.map fun φ ↦ 2 * φ.grading.maslov + 1).sum - H.embeddedIndex χ x y B ρ) 0 := by
  -- The reversed chords are graded by `rev`, and `R = negBoundary ∘ rev` sends the product of
  -- the `gr'(ρᵢ)` to the negated reversed product, so the product telescopes.
  have hgr (φ : StrandDiagram (Fin n)) :
      (φ.reverse.map Fin.revOrderIso).grading = (rev n φ.grading).unop := by
    rw [StrandDiagram.grading_map, StrandDiagram.grading_reverse, unop_rev_apply]
  -- The class of `R(gr'(ρᵢ))` sums to zero, so the term `(∑ ∂βᵢ)² / 2` of each `gᵢ N(gᵢ)` vanishes.
  have hsum (φ : StrandDiagram (Fin n)) : ∑ i : Fin n, (φ.boundary i.rev : ℚ) = 0 := by
    have h := (mem_gPrime.1 (unop_rev_mem_gPrime_iff.2 φ.grading_mem_gPrime)).2
    simp only [rev_boundary, StrandDiagram.grading_boundary, sum_neg_distrib, neg_eq_zero] at h
    exact_mod_cast h
  have hrev : (revChain n (ρ.map StrandDiagram.grading).prod).unop =
      negBoundary ((ρ.map fun φ ↦ (rev n φ.grading).unop).reverse.prod) := by
    rw [unop_revChain_apply, unop_map_list_prod, List.map_map]
    simp only [Function.comp_def]
  rw [typeDDomainGrading_def, domainGrading_eq_mk_mul_prod χ x y hρ, map_mul, unop_mul, hrev,
    ← mul_assoc, List.map_congr_left fun φ _ ↦ hgr φ, list_prod_mul_negBoundary_reverse_prod]
  ext
  · simp [hsum, List.sum_map_add, Function.comp_def]
    ring
  · simp

/-- *The type $`D` grading through single chords* (Lipshitz, Ozsváth and Thurston, Lemma 10.20). If
moreover each $`\rho_i` has grading of Maslov component $`-1/2`, as a single Reeb chord does, and
$`\operatorname{ind}(B, \rho) = k`, then
$`gr'(-\rho_1) \cdots gr'(-\rho_k) R(g'(B)) = \lambda^{-k}`. For $`k = 1` this is the index input
for the grading law $`gr(a) gr(y) = \lambda^{-1} gr(x)` of the structure map $`\delta^1` of the type
$`D` structure
({name (scope := "TauCeti.LowDimTopology.Bordered.Grading.TypeDCoefficient")}`TauCeti.BorderedHeegaardRegionSystem.mem_homogeneousMatrices_of_forall_mem_typeDCoefficients`).
-/
theorem prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow (x y : H.Generator)
    {B : Region → ℤ} {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) {k : ℤ} (hk : H.embeddedIndex χ x y B ρ = k) :
    (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod * H.typeDDomainGrading χ x y B =
      lambda ^ (-k) := by
  have h : (ρ.map fun φ ↦ 2 * φ.grading.maslov + 1).sum = 0 :=
    List.sum_eq_zero fun a ha ↦ by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 ha
      rw [hρ₁ φ hφ]
      norm_num
  rw [H.prod_grading_rev_mul_typeDDomainGrading χ x y hρ, h, hk, lambda_zpow, Int.cast_neg,
    zero_sub]

variable {H} {x y w : H.Generator} {D E : Region → ℤ}

/-- *The type {lean}`D` grading of domains reverses juxtaposition.* If {lean}`D` connects {lean}`x`
to {lean}`y` and {lean}`E` connects {lean}`y` to {lean}`w`, then
$`R(g'(D + E)) = R(g'(E)) R(g'(D))`, since $`R` reverses products. -/
theorem IsDomainBetween.typeDDomainGrading_add (hD : H.IsDomainBetween x y D)
    (hE : H.IsDomainBetween y w E) :
    H.typeDDomainGrading χ x w (D + E) =
      H.typeDDomainGrading χ y w E * H.typeDDomainGrading χ x y D := by
  rw [typeDDomainGrading_def, hD.domainGrading_add χ hE, map_mul, unop_mul, typeDDomainGrading_def,
    typeDDomainGrading_def]

/-- The type {lean}`D` grading of a domain lies in $`G'(n)`. -/
theorem IsDomainBetween.typeDDomainGrading_mem_gPrime (hD : H.IsDomainBetween x y D) :
    H.typeDDomainGrading χ x y D ∈ gPrime :=
  unop_revChain_mem_gPrime_iff.2 (hD.domainGrading_mem_gPrime χ)

/-- The boundary of the type {lean}`D` grading of a domain {lean}`D` from {lean}`x` to {lean}`y`
adds up over each matched pair of the reversed matched circle to $`o(y) - o(x)`, which is
$`o(x)^c - o(y)^c`: the difference of the type {lean}`D` idempotents at the two ends. -/
theorem IsDomainBetween.pushBoundary_boundary_typeDDomainGrading [DecidableEq Arc]
    (hD : H.IsDomainBetween x y D) :
    pushBoundary (H.matching ∘ Fin.rev) (H.typeDDomainGrading χ x y D).boundary =
      fun a ↦ (if a ∈ H.occupied y then 1 else 0) - if a ∈ H.occupied x then 1 else 0 := by
  rw [typeDDomainGrading_def, pushBoundary_boundary_revChain, domainGrading_boundary,
    hD.pushBoundary_borderClass]

end TypeD

/-! ### The refined type $`D` grading of domains -/

section Refined

variable [DecidableEq Arc] {s₀ : Finset Arc} (ψ ψ' : MatchedGradingRefinement H.matching s₀)
  (χ : Region → ℤ)

/-- The *refined type {lean}`D` grading* $`R(g(D))` of a domain {lean}`D` from the generator
{lean}`x` to the generator {lean}`y`, for grading refinement data {lean}`ψ` of the matching of the
diagram: the refined grading $`g(D) = \psi(o(x)) g'(D) \psi(o(y))^{-1}` read in the grading group of
the reversed matched circle. It is $`\psi_{-Z}(o(y)^c) R(g'(D)) \psi_{-Z}(o(x)^c)^{-1}` for the
reverse refinement data
({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedTypeDDomainGrading_eq`). -/
def refinedTypeDDomainGrading (x y : H.Generator) (D : Region → ℤ) : StrandGradingGroup (Fin n) :=
  (revChain n (H.refinedDomainGrading ψ χ x y D)).unop

theorem refinedTypeDDomainGrading_def (x y : H.Generator) (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ χ x y D = (revChain n (H.refinedDomainGrading ψ χ x y D)).unop :=
  (rfl)

/-- *The refined type {lean}`D` grading through the reverse refinement data* (Lipshitz, Ozsváth and
Thurston, (10.36)): $`R(g(D)) = \psi_{-Z}(o(y)^c) R(g'(D)) \psi_{-Z}(o(x)^c)^{-1}`, where
$`\psi_{-Z}(s) = R(\psi(s^c))^{-1}` are the refinement data {lean}`ψ.rev.compl` for the reversed
matched circle and $`o(x)^c` is the set of arcs of the type {lean}`D` idempotent of {lean}`x`. -/
theorem refinedTypeDDomainGrading_eq [Fintype Arc] (x y : H.Generator) (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ χ x y D =
      ψ.rev.compl.shift (H.occupied y)ᶜ * H.typeDDomainGrading χ x y D *
        (ψ.rev.compl.shift (H.occupied x)ᶜ)⁻¹ := by
  simp only [refinedTypeDDomainGrading_def, refinedDomainGrading_def, typeDDomainGrading_def,
    MatchedGradingRefinement.shift_compl_rev, compl_compl, map_mul, map_inv, unop_mul, unop_inv,
    inv_inv, mul_assoc]

/-- *The refined type $`D` grading through single chords* (Lipshitz, Ozsváth and Thurston, Lemma
10.20, refined as in §10.5). Under the hypotheses of
{name}`prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow`, the refined grading
$`\psi_{-Z}(o(x)^c) gr'(-\rho_1) \cdots gr'(-\rho_k) \psi_{-Z}(o(y)^c)^{-1}` of the algebra elements
$`I_D(x) a(-\rho_1) \cdots a(-\rho_k) I_D(y)` multiplies with the refined type $`D` grading
$`R(g(B))` to $`\lambda^{-k}`. -/
theorem shift_mul_prod_grading_rev_mul_inv_mul_refinedTypeDDomainGrading_eq_lambda_zpow
    [Fintype Arc] (x y : H.Generator) {B : Region → ℤ} {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum)
    (hρ₁ : ∀ φ ∈ ρ, φ.grading.maslov = -1 / 2) {k : ℤ} (hk : H.embeddedIndex χ x y B ρ = k) :
    ψ.rev.compl.shift (H.occupied x)ᶜ *
          (ρ.map fun φ ↦ (φ.reverse.map Fin.revOrderIso).grading).prod *
        (ψ.rev.compl.shift (H.occupied y)ᶜ)⁻¹ * H.refinedTypeDDomainGrading ψ χ x y B =
      lambda ^ (-k) := by
  -- The refinement data at `o(y)ᶜ` cancel, and those at `o(x)ᶜ` conjugate the central `λ^(-k)`.
  rw [refinedTypeDDomainGrading_eq]
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc _ (H.typeDDomainGrading χ x y B),
    H.prod_grading_rev_mul_typeDDomainGrading_eq_lambda_zpow χ x y hρ hρ₁ hk,
    ((commute_lambda _).zpow_left (-k)).eq, mul_inv_cancel_left]

/-- The zero domain has refined type $`D` grading $`1`. -/
@[simp]
theorem refinedTypeDDomainGrading_zero (x : H.Generator) :
    H.refinedTypeDDomainGrading ψ χ x x 0 = 1 := by
  simp [refinedTypeDDomainGrading_def]

/-- Reversing a domain inverts its refined type {lean}`D` grading. -/
theorem refinedTypeDDomainGrading_neg (x y : H.Generator) (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ χ y x (-D) = (H.refinedTypeDDomainGrading ψ χ x y D)⁻¹ := by
  rw [refinedTypeDDomainGrading_def, refinedTypeDDomainGrading_def, refinedDomainGrading_neg,
    map_inv, unop_inv]

/-- *Changing the grading refinement data.* With $`\xi(s) = \psi'(s) \psi(s)^{-1}`, the refined type
{lean}`D` gradings of a domain {lean}`D` from {lean}`x` to {lean}`y` satisfy
$`R(g_{\psi}'(D)) = R(\xi(o(y)))^{-1} R(g_{\psi}(D)) R(\xi(o(x)))`. -/
theorem refinedTypeDDomainGrading_eq_inv_mul_refinedTypeDDomainGrading_mul (x y : H.Generator)
    (D : Region → ℤ) :
    H.refinedTypeDDomainGrading ψ' χ x y D =
      (revChain n (ψ'.shift (H.occupied y) * (ψ.shift (H.occupied y))⁻¹)).unop⁻¹ *
        H.refinedTypeDDomainGrading ψ χ x y D *
          (revChain n (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹)).unop := by
  rw [refinedTypeDDomainGrading_def, refinedTypeDDomainGrading_def,
    H.refinedDomainGrading_eq_mul_refinedDomainGrading_mul_inv ψ ψ' χ]
  simp only [map_mul, map_inv, unop_mul, unop_inv, mul_assoc]

variable {H ψ χ} {x y w : H.Generator} {D E : Region → ℤ}

/-- *The refined type {lean}`D` grading reverses juxtaposition.* If {lean}`D` connects {lean}`x` to
{lean}`y` and {lean}`E` connects {lean}`y` to {lean}`w`, then $`R(g(D + E)) = R(g(E)) R(g(D))`. -/
theorem IsDomainBetween.refinedTypeDDomainGrading_add (hD : H.IsDomainBetween x y D)
    (hE : H.IsDomainBetween y w E) :
    H.refinedTypeDDomainGrading ψ χ x w (D + E) =
      H.refinedTypeDDomainGrading ψ χ y w E * H.refinedTypeDDomainGrading ψ χ x y D := by
  rw [refinedTypeDDomainGrading_def, hD.refinedDomainGrading_add hE, map_mul, unop_mul,
    refinedTypeDDomainGrading_def, refinedTypeDDomainGrading_def]

/-- *The refined type {lean}`D` grading of a domain lies in $`G(-Z)`.* If the occupancies have the
size of the base set {lean}`s₀`, the refined type {lean}`D` grading of a domain lies in
$`G' \sqcap \operatorname{matchedSubgroup}(M \circ \operatorname{rev})`, the group $`G(-Z)` of the
reversed matched circle. -/
theorem IsDomainBetween.refinedTypeDDomainGrading_mem_gPrime_inf_matchedSubgroup
    [Finite AlphaCircle] (hD : H.IsDomainBetween x y D) (hx : #(H.occupied x) = #s₀) :
    H.refinedTypeDDomainGrading ψ χ x y D ∈
      gPrime ⊓ matchedSubgroup (H.matching ∘ Fin.rev) := by
  rw [refinedTypeDDomainGrading_def, unop_revChain_mem_gPrime_inf_matchedSubgroup_iff]
  exact hD.refinedDomainGrading_mem_gPrime_inf_matchedSubgroup hx

/-! ### The refined type $`D` gradings of periodic domains -/

variable (H ψ χ) in
/-- The subgroup $`R(P_{\psi}(x))` of the refined type $`D` gradings of the periodic domains at the
generator {lean}`x` ({forward}`mem_refinedTypeDPeriodicGradings_iff`): the image of the subgroup
$`P_{\psi}(x)` of refined gradings under the anti-isomorphism $`R`. -/
def refinedTypeDPeriodicGradings (x : H.Generator) : Subgroup (StrandGradingGroup (Fin n)) :=
  ((H.refinedPeriodicGradings ψ χ x).map (revChain n).toMonoidHom).unop

/-- An element lies in $`R(P_{\psi}(x))` exactly when its preimage under $`R` lies in
$`P_{\psi}(x)`. -/
theorem mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem
    {a : StrandGradingGroup (Fin n)} :
    a ∈ H.refinedTypeDPeriodicGradings ψ χ x ↔
      (revChain n).symm (op a) ∈ H.refinedPeriodicGradings ψ χ x := by
  rw [refinedTypeDPeriodicGradings, Subgroup.mem_unop, Subgroup.mem_map_equiv]

theorem mem_refinedTypeDPeriodicGradings_iff {a : StrandGradingGroup (Fin n)} :
    a ∈ H.refinedTypeDPeriodicGradings ψ χ x ↔
      ∃ P ∈ H.periodicDomains, H.refinedTypeDDomainGrading ψ χ x x P = a := by
  rw [mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem, mem_refinedPeriodicGradings_iff]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  rw [refinedTypeDDomainGrading_def, MulEquiv.eq_symm_apply]
  exact ⟨fun h ↦ by rw [h, unop_op], fun h ↦ by rw [← h, op_unop]⟩

/-- *The refined type $`D` periodic gradings lie in $`G(-Z)`.* -/
theorem refinedTypeDPeriodicGradings_le_gPrime_inf_matchedSubgroup (x : H.Generator) :
    H.refinedTypeDPeriodicGradings ψ χ x ≤ gPrime ⊓ matchedSubgroup (H.matching ∘ Fin.rev) := by
  intro a ha
  rw [← unop_op a, ← MulEquiv.apply_symm_apply (revChain n) (op a),
    unop_revChain_mem_gPrime_inf_matchedSubgroup_iff]
  exact refinedPeriodicGradings_le_gPrime_inf_matchedSubgroup x
    (mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem.1 ha)

/-- *Changing the generator conjugates the refined type {lean}`D` periodic gradings.* For a domain
{lean}`D` from {lean}`x` to {lean}`y`, $`R(P_{\psi}(y)) = R(g(D)) R(P_{\psi}(x)) R(g(D))^{-1}`. -/
theorem IsDomainBetween.refinedTypeDPeriodicGradings_eq (hD : H.IsDomainBetween x y D) :
    H.refinedTypeDPeriodicGradings ψ χ y =
      MulAut.conj (H.refinedTypeDDomainGrading ψ χ x y D) •
        H.refinedTypeDPeriodicGradings ψ χ x := by
  rw [refinedTypeDPeriodicGradings, hD.refinedPeriodicGradings_eq, unop_map_revChain_conj_smul,
    map_inv (revChain n), unop_inv, inv_inv, refinedTypeDDomainGrading_def,
    refinedTypeDPeriodicGradings]

variable (ψ) in
/-- *Changing the grading refinement data conjugates the refined type $`D` periodic gradings*:
$`R(P_{\psi}'(x)) = R(\xi(o(x)))^{-1} R(P_{\psi}(x)) R(\xi(o(x)))` with
$`\xi(s) = \psi'(s) \psi(s)^{-1}`. -/
theorem refinedTypeDPeriodicGradings_eq_smul_refinedTypeDPeriodicGradings (x : H.Generator) :
    H.refinedTypeDPeriodicGradings ψ' χ x =
      MulAut.conj (revChain n (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹)).unop⁻¹ •
        H.refinedTypeDPeriodicGradings ψ χ x := by
  rw [refinedTypeDPeriodicGradings, refinedPeriodicGradings_eq_smul_refinedPeriodicGradings ψ,
    unop_map_revChain_conj_smul, refinedTypeDPeriodicGradings]

/-- *The refined type {lean}`D` relative grading is well defined.* Two domains from {lean}`x` to
{lean}`y` with the same basepoint multiplicity have refined type {lean}`D` gradings in the same left
coset of $`R(P_{\psi}(x))`. -/
theorem IsDomainBetween.mk_refinedTypeDDomainGrading_eq {D' : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hD' : H.IsDomainBetween x y D')
    (h₀ : D' (H.borderRegion 0) = D (H.borderRegion 0)) :
    (H.refinedTypeDDomainGrading ψ χ x y D :
        StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ χ x) =
      H.refinedTypeDDomainGrading ψ χ x y D' := by
  have h := QuotientGroup.rightRel_apply.1
    (hD.rightRel_refinedDomainGrading (ψ := ψ) (χ := χ) hD' h₀)
  refine QuotientGroup.eq.2 (mem_refinedTypeDPeriodicGradings_iff_revChain_symm_mem.2 ?_)
  simpa only [refinedTypeDDomainGrading_def, op_mul, op_inv, op_unop, map_mul, map_inv,
    MulEquiv.symm_apply_apply] using h

/-! ### The refined type $`D` gradings of generators -/

variable (H ψ χ) in
/-- The *refined type $`D` grading of a generator* {lean}`x` in the $`\varepsilon`-class of the base
generator {lean}`x₀` (Lipshitz, Ozsváth and Thurston, Definition 10.37): the left coset
$`R(g(B)) R(P_{\psi}(x_0))` of the refined type $`D` grading of a domain $`B` from {lean}`x₀` to
{lean}`x` with basepoint multiplicity zero, taken in the ambient grading group modulo
$`R(P_{\psi}(x_0))`. When $`\#o(x_0) = \#s_0` the representatives $`R(g(B))` lie in $`G(-Z)`
({name}`IsDomainBetween.refinedTypeDDomainGrading_mem_gPrime_inf_matchedSubgroup`), so this gives an
element of the left $`G(-Z)`-set $`G(-Z)/R(P_{\psi}(x_0))`. By
{forward}`IsDomainBetween.refinedTypeDGeneratorGrading_eq` every such domain gives the same coset.
-/
noncomputable def refinedTypeDGeneratorGrading (x₀ x : H.Generator) (h : H.epsilon x₀ x = 0) :
    StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ χ x₀ :=
  H.refinedTypeDDomainGrading ψ χ x₀ x ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose

/-- *The refined type {lean}`D` grading of a generator is the class of the refined type {lean}`D`
grading of any domain* from the base generator to it with basepoint multiplicity zero. -/
theorem IsDomainBetween.refinedTypeDGeneratorGrading_eq (hD : H.IsDomainBetween x y D)
    (h₀ : D (H.borderRegion 0) = 0) (h : H.epsilon x y = 0) :
    H.refinedTypeDGeneratorGrading ψ χ x y h = H.refinedTypeDDomainGrading ψ χ x y D := by
  have hB := ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose_spec
  exact hB.1.mk_refinedTypeDDomainGrading_eq hD (h₀.trans hB.2.symm)

/-- The base generator has the refined type $`D` grading of the trivial coset. -/
@[simp]
theorem refinedTypeDGeneratorGrading_self (x : H.Generator) (h : H.epsilon x x = 0) :
    H.refinedTypeDGeneratorGrading ψ χ x x h = ((1 : StrandGradingGroup (Fin n)) : _ ⧸ _) := by
  rw [(isDomainBetween_zero x).refinedTypeDGeneratorGrading_eq rfl,
    refinedTypeDDomainGrading_zero]

/-- *A domain acts on the refined type {lean}`D` grading by its refined type {lean}`D` grading*
(Lipshitz, Ozsváth and Thurston, (10.24)). If $`B` connects {lean}`x` to {lean}`y` with basepoint
multiplicity zero, then $`gr(y) = R(g(B)) \cdot gr(x)` for the refined type {lean}`D` gradings
relative to any base generator {lean}`x₀` in their $`\varepsilon`-class. -/
theorem IsDomainBetween.refinedTypeDGeneratorGrading_eq_smul {x₀ : H.Generator}
    (hB : H.IsDomainBetween x y D) (h₀ : D (H.borderRegion 0) = 0) (hx : H.epsilon x₀ x = 0)
    (hy : H.epsilon x₀ y = 0) :
    H.refinedTypeDGeneratorGrading ψ χ x₀ y hy =
      H.refinedTypeDDomainGrading ψ χ x y D • H.refinedTypeDGeneratorGrading ψ χ x₀ x hx := by
  obtain ⟨E, hE, hE₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp hx
  rw [hE.refinedTypeDGeneratorGrading_eq hE₀, MulAction.Quotient.smul_mk,
    (hE.add hB).refinedTypeDGeneratorGrading_eq (by simp [hE₀, h₀]),
    hE.refinedTypeDDomainGrading_add hB, smul_eq_mul]

variable (ψ) in
/-- *Changing the grading refinement data on the refined type $`D` gradings of generators.* If the
generator {lean}`x` has refined type $`D` grading $`a R(P_{\psi}(x_0))` for the data {lean}`ψ`, it
has refined type $`D` grading $`R(\xi(o(x)))^{-1} a R(\xi(o(x_0))) R(P_{\psi}'(x_0))` for the data
{lean}`ψ'`, where $`\xi(s) = \psi'(s) \psi(s)^{-1}`. -/
theorem refinedTypeDGeneratorGrading_eq_mk_of_refinedTypeDGeneratorGrading_eq_mk
    {x₀ : H.Generator} {h : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.refinedTypeDGeneratorGrading ψ χ x₀ x h =
      (a : StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ χ x₀)) :
    H.refinedTypeDGeneratorGrading ψ' χ x₀ x h =
      ((revChain n (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹)).unop⁻¹ * a *
          (revChain n (ψ'.shift (H.occupied x₀) * (ψ.shift (H.occupied x₀))⁻¹)).unop :
        StrandGradingGroup (Fin n) ⧸ H.refinedTypeDPeriodicGradings ψ' χ x₀) := by
  obtain ⟨D, hD, hD₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h
  rw [hD.refinedTypeDGeneratorGrading_eq hD₀] at ha
  rw [hD.refinedTypeDGeneratorGrading_eq hD₀, QuotientGroup.eq,
    refinedTypeDPeriodicGradings_eq_smul_refinedTypeDPeriodicGradings ψ, mem_conj_smul,
    H.refinedTypeDDomainGrading_eq_inv_mul_refinedTypeDDomainGrading_mul ψ ψ' χ]
  simpa [mul_assoc] using QuotientGroup.eq.1 ha

end Refined

end BorderedHeegaardRegionSystem

end TauCeti
