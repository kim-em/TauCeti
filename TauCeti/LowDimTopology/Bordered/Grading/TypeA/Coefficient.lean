/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.EmbeddedIndex
public import TauCeti.LowDimTopology.Bordered.Grading.Refined
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.BoundaryMonotone
import TauCeti.Algebra.BigOperators.Group.List
import scripts.DocRoles

set_option doc.verso true

/-!
# The grading law of the type $`A` module of a bordered Heegaard diagram

A bordered Heegaard diagram $`H` with boundary the pointed matched circle $`Z` has a type $`A`
module $`\operatorname{CFA}(H)` over the algebra $`A(Z)`, a right $`A_\infty` module on the
generators of $`H`. Its operations are

$`m_{m+1}(x, a(\rho_1), \ldots, a(\rho_m)) = \sum_y \#\mathcal{M}(x, y; \rho)\, y`,

where $`\#\mathcal{M}(x, y; \rho)` counts holomorphic curves from $`x` to $`y` in the classes
$`(B, \rho)` of embedded index one: $`B` is a domain from $`x` to $`y` with multiplicity zero at the
basepoint region, and $`\rho = (\rho_1, \ldots, \rho_m)` is a sequence of sets of Reeb chords whose
classes add up to the part of the boundary of $`B` along $`\partial\Sigma`. The generator $`x`
satisfies $`x I_A(x) = x` with $`I_A(x) = I(o(x))`, the idempotent of the arcs occupied by $`x`, so
the inputs that contribute are of the form $`a_i = I(s_{i-1}) a(\rho_i) I(s_i)` for sets of arcs
$`o(x) = s_0, s_1, \ldots, s_m = o(y)`.

This file proves the grading law of these operations, whatever the counts are (Lipshitz, Ozsváth and
Thurston, §10.3–10.5). Fix grading refinement data $`\psi` for $`Z`, grade $`A(Z)` by its refined
grading ({name}`TauCeti.MatchedGradingRefinement.gradedPart`), and grade the generators in the
$`\varepsilon`-class of a base generator $`x_0` by their refined gradings
({name}`TauCeti.BorderedHeegaardRegionSystem.refinedGeneratorGrading`), in the right cosets
$`P_\psi(x_0) \backslash G`. If $`(B, \rho)` has embedded index $`k` and the inputs $`a_i` are
nonzero of degrees $`c_i`, then
$`\operatorname{gr}(y) = \operatorname{gr}(x) \lambda^{m - k} c_1 \cdots c_m`
({forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod)}`IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod`
in the namespace {name}`TauCeti.BorderedHeegaardRegionSystem`). For $`k = 1` this is the degree
$`\lambda^{m - 1}` that a graded $`A_\infty` module asks of $`m_{m+1}`
({name (scope := "TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic")}`TauCeti.UngradedAInfinityRightModule.IsGraded`),
matching the degree $`\lambda^{-1}` of the differential $`m_1`. The law is stated for the inputs
separately, not for their product in $`A(Z)`: an operation $`m_{m+1}(x, a_1, \ldots, a_m)` of an
$`A_\infty` module can be nonzero when $`a_1 \cdots a_m = 0`.

The proof has three steps.

* *The degrees of the inputs.* The input $`I(s_{i-1}) a(\rho_i) I(s_i)` has refined grading
  $`\psi(s_{i-1}) gr'(\rho_i) \psi(s_i)^{-1}`
  ({name}`TauCeti.StrandsAlgebra.chordElement_mem_gradedPart`,
  {name}`TauCeti.MatchedGradingRefinement.matchedIdem_mul_mul_matchedIdem_mem_gradedPart`), and
  being nonzero it has no other degree, since the graded parts are independent
  ({name}`TauCeti.StrandsAlgebra.iSupIndep_gradedPartBy`).
* *Telescoping.* The product of these degrees is
  $`\psi(o(x)) gr'(\rho_1) \cdots gr'(\rho_m) \psi(o(y))^{-1}`: the intermediate refinement data
  cancel ({name}`List.prod_ofFn_mul_mul_inv`).
* *The refined grading of the domain.* For a compatible class,
  $`g'(B) = \lambda^{m - \operatorname{ind}(B, \rho)} gr'(\rho_1) \cdots gr'(\rho_m)`
  ({name}`TauCeti.BorderedHeegaardRegionSystem.domainGrading_eq_lambda_zpow_mul_prod`), so,
  $`\lambda` being central, the refined grading of $`B` is
  $`\lambda^{m - \operatorname{ind}(B, \rho)}` times the product of the degrees of the inputs
  ({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading_eq_lambda_zpow_mul`), while
  $`\operatorname{gr}(y) = \operatorname{gr}(x) g(B)`
  ({name}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedGeneratorGrading_eq_mk_mul`).

The type $`D` structure of the diagram obeys the parallel law over $`A(-Z)`, proved in
{module -checked}`TauCeti.LowDimTopology.Bordered.Grading.TypeDCoefficient`.

## Main results

In the namespace {name}`TauCeti.BorderedHeegaardRegionSystem`:

* {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading_eq_lambda_zpow_mul)}`refinedDomainGrading_eq_lambda_zpow_mul`:
  the refined grading of a domain through a compatible chord sequence.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod_shift)}`IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod_shift`:
  the grading law
  $`\operatorname{gr}(y) = \operatorname{gr}(x) \lambda^{m - k} \prod_i \psi(s_{i-1}) gr'(\rho_i) \psi(s_i)^{-1}`,
  for any intermediate sets of arcs.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod)}`IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod`:
  the grading law $`\operatorname{gr}(y) = \operatorname{gr}(x) \lambda^{m - k} c_1 \cdots c_m` for
  nonzero inputs of degrees $`c_i`.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math. Soc.
  *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Definition 7.3 (the
  operations of $`\operatorname{CFA}`), Lemma 10.4 and §10.3–10.5 (the grading of
  $`\operatorname{CFA}` and its refinement).
-/

public section

noncomputable section

namespace TauCeti

open StrandsAlgebra StrandGradingGroup

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region) [DecidableEq Arc]
  [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {s₀ : Finset Arc} (ψ : MatchedGradingRefinement H.matching s₀) (χ : Region → ℤ)

/-! ### The refined grading of a domain through a chord sequence -/

variable {H} in
/-- *The refined grading of a domain through a chord sequence* (Lipshitz, Ozsváth and Thurston,
Lemma 10.4, refined as in §10.5). If the border class of {lean}`B` is the sum of the classes of the
chord sets of $`\rho = (\rho_1, \ldots, \rho_m)` and $`\operatorname{ind}(B, \rho) = k`, then the
refined grading of {lean}`B` is
$`\lambda^{m - k} \psi(o(x)) gr'(\rho_1) \cdots gr'(\rho_m) \psi(o(y))^{-1}`. -/
theorem refinedDomainGrading_eq_lambda_zpow_mul (x y : H.Generator) {B : Region → ℤ}
    {ρ : List (StrandDiagram (Fin n))}
    (hρ : H.borderClass B = (ρ.map StrandDiagram.boundary).sum) {k : ℤ}
    (hk : H.embeddedIndex χ x y B ρ = k) :
    H.refinedDomainGrading ψ χ x y B =
      lambda ^ ((ρ.length : ℤ) - k) *
        (ψ.shift (H.occupied x) * (ρ.map StrandDiagram.grading).prod *
          (ψ.shift (H.occupied y))⁻¹) := by
  -- The central factor `λ^(m - k)` moves past the refinement datum at `o(x)`.
  rw [refinedDomainGrading_def, domainGrading_eq_lambda_zpow_mul_prod χ x y hρ hk,
    ← mul_assoc (ψ.shift _),
    ← ((commute_lambda (ψ.shift (H.occupied x))).zpow_left ((ρ.length : ℤ) - k)).eq]
  simp only [mul_assoc]

/-! ### The grading law of the operations -/

variable {H ψ χ} {x₀ x y : H.Generator} {B : Region → ℤ} {m : ℕ}
  {ρ : Fin m → StrandDiagram (Fin n)} {k : ℤ} {s : Fin (m + 1) → Finset Arc}

/-- *The grading law of the type $`A` operations, through the idempotents.* Let {lean}`B` be a
domain from {lean}`x` to {lean}`y` with basepoint multiplicity zero and
$`\rho = (\rho_1, \ldots, \rho_m)` a sequence of chord sets compatible with {lean}`B` with embedded
index {lean}`k`, and let $`o(x) = s_0, s_1, \ldots, s_m = o(y)` be sets of arcs. The input
$`I(s_{i-1}) a(\rho_i) I(s_i)` has refined grading $`\psi(s_{i-1}) gr'(\rho_i) \psi(s_i)^{-1}`
({name}`TauCeti.MatchedGradingRefinement.matchedIdem_mul_mul_matchedIdem_mem_gradedPart`), and if
the refined grading of {lean}`x` is the coset of {lean}`a`, that of {lean}`y` is the coset of
$`a \lambda^{m - k}` times the product of these gradings: the intermediate refinement data cancel.
-/
theorem IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod_shift
    (hB : H.IsDomainBetween x y B) (h₀ : B (H.borderRegion 0) = 0)
    (hρ : H.borderClass B = ((List.ofFn ρ).map StrandDiagram.boundary).sum)
    (hk : H.embeddedIndex χ x y B (List.ofFn ρ) = k) (hs₀ : s 0 = H.occupied x)
    (hsm : s (Fin.last m) = H.occupied y) {hx : H.epsilon x₀ x = 0}
    {a : StrandGradingGroup (Fin n)} (ha : H.refinedGeneratorGrading ψ χ x₀ x hx = Quotient.mk _ a)
    (hy : H.epsilon x₀ y = 0) :
    H.refinedGeneratorGrading ψ χ x₀ y hy =
      Quotient.mk _ (a * lambda ^ ((m : ℤ) - k) *
        (List.ofFn fun i ↦
          ψ.shift (s i.castSucc) * (ρ i).grading * (ψ.shift (s i.succ))⁻¹).prod) := by
  rw [hB.refinedGeneratorGrading_eq_mk_mul h₀ ha hy,
    refinedDomainGrading_eq_lambda_zpow_mul ψ χ x y hρ hk,
    List.prod_ofFn_mul_mul_inv (fun j ↦ ψ.shift (s j)) fun i ↦ (ρ i).grading, hs₀, hsm,
    List.length_ofFn, List.map_ofFn, Function.comp_def, ← mul_assoc a]

/-- *The grading law of the type $`A` operations* (Lipshitz, Ozsváth and Thurston, §10.3–10.5). Let
{lean}`B` be a domain from {lean}`x` to {lean}`y` with basepoint multiplicity zero and
$`\rho = (\rho_1, \ldots, \rho_m)` a sequence of chord sets compatible with {lean}`B` with embedded
index {lean}`k`, and let $`o(x) = s_0, s_1, \ldots, s_m = o(y)` be sets of arcs such that each input
$`a_i = I(s_{i-1}) a(\rho_i) I(s_i)` is nonzero and homogeneous of degree $`c_i` for the refined
grading of {lean}`ψ`. If the refined grading of {lean}`x` is the coset of {lean}`a`, then that of
{lean}`y` is the coset of $`a \lambda^{m - k} c_1 \cdots c_m`. For $`k = 1` this is the degree
$`\lambda^{m - 1}` that a graded $`A_\infty` module asks of $`m_{m+1}`
({name (scope := "TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic")}`TauCeti.UngradedAInfinityRightModule.IsGraded`):
the generator {lean}`y` of $`m_{m+1}(x, a_1, \ldots, a_m)` in the type $`A` module of the diagram
has the degree of {lean}`x` multiplied by $`\lambda^{m - 1} c_1 \cdots c_m`. -/
theorem IsDomainBetween.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod
    [Fintype Arc] {R : Type*} [CommSemiring R] (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0)
    (hρ : H.borderClass B = ((List.ofFn ρ).map StrandDiagram.boundary).sum)
    (hk : H.embeddedIndex χ x y B (List.ofFn ρ) = k) (hs₀ : s 0 = H.occupied x)
    (hsm : s (Fin.last m) = H.occupied y) {c : Fin m → StrandGradingGroup (Fin n)}
    (hne : ∀ i, matchedIdem R H.matching (s i.castSucc) * chordElement R H.matching (ρ i) *
      matchedIdem R H.matching (s i.succ) ≠ 0)
    (hc : ∀ i, matchedIdem R H.matching (s i.castSucc) * chordElement R H.matching (ρ i) *
      matchedIdem R H.matching (s i.succ) ∈ ψ.gradedPart R (c i))
    {hx : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.refinedGeneratorGrading ψ χ x₀ x hx = Quotient.mk _ a) (hy : H.epsilon x₀ y = 0) :
    H.refinedGeneratorGrading ψ χ x₀ y hy =
      Quotient.mk _ (a * lambda ^ ((m : ℤ) - k) * (List.ofFn c).prod) := by
  -- A nonzero homogeneous input has only one degree, `ψ(sᵢ₋₁) gr'(ρᵢ) ψ(sᵢ)⁻¹`.
  have hc' : c = fun i ↦ ψ.shift (s i.castSucc) * (ρ i).grading * (ψ.shift (s i.succ))⁻¹ := by
    funext i
    by_contra hne'
    refine hne i (Submodule.disjoint_def.1
      ((iSupIndep_gradedPartBy (R := R) ψ.grading).pairwiseDisjoint hne') _ ?_ ?_)
    · rw [← ψ.gradedPart_eq_gradedPartBy]
      exact hc i
    · rw [← ψ.gradedPart_eq_gradedPartBy]
      exact ψ.matchedIdem_mul_mul_matchedIdem_mem_gradedPart (chordElement_mem_gradedPart _) _ _
  rw [hc']
  exact hB.refinedGeneratorGrading_eq_mk_mul_lambda_zpow_mul_prod_shift h₀ hρ hk hs₀ hsm ha hy

end BorderedHeegaardRegionSystem

end TauCeti
