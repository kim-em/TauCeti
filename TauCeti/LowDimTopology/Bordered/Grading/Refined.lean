/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.Generator
import TauCeti.GroupTheory.QuotientGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The refined gradings of domains and generators of a bordered Heegaard diagram

The grading $`g'(B) = (-e(B) - n_x(B) - n_y(B), \partial^{\partial} B)` of a domain $`B` from the
generator $`x` to the generator $`y` of a bordered Heegaard diagram
({name}`TauCeti.BorderedHeegaardRegionSystem.domainGrading`) lies in the group $`G'(n)` of the
strands algebra, but not in the smaller group $`G(Z)` of the pointed matched circle $`Z` of the
boundary: added up over the two ends of each $`\alpha`-arc, its border class is $`o(y) - o(x)`, the
difference of the occupancies of the two generators
({name}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.pushBoundary_borderClass`), whereas the
elements of $`G(Z)` have border classes cancelling along every matched pair. Lipshitz, Ozsváth and
Thurston correct this as for the strands algebra itself, by grading refinement data $`\psi` for the
matching $`M` of the diagram ({name}`TauCeti.MatchedGradingRefinement`): elements $`\psi(s)` of
$`G'(n)` with $`M_*(\partial\psi(s)) = s - s_0`. The *refined grading* of $`B` is

  $`g(B) = \psi(o(x)) g'(B) \psi(o(y))^{-1}`

({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading`). The boundary of the
correction cancels that of $`g'(B)` along every matched pair, so $`g(B)` lies in
$`G(Z) = G'(n) \sqcap \operatorname{matchedSubgroup}(M)` as soon as the occupancies have the size of
the base set $`s_0`
({forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedDomainGrading_mem_gPrime_inf_matchedSubgroup)}`IsDomainBetween.refinedDomainGrading_mem_gPrime_inf_matchedSubgroup`,
in the namespace {name}`TauCeti.BorderedHeegaardRegionSystem`). Grading refinement data exist for
every base set ({name}`TauCeti.MatchedGradingRefinement.nonempty`, since the matching is surjective,
{name}`TauCeti.BorderedHeegaardRegionSystem.matching_surjective`).

The corrections telescope along juxtapositions, so the refined grading is multiplicative and the
construction of the grading sets carries over. The refined gradings of the periodic domains at a
generator $`x` form the subgroup $`P_{\psi}(x) = \psi(o(x)) P(x) \psi(o(x))^{-1}` of $`G(Z)`
({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedPeriodicGradings`,
{forward}`TauCeti.BorderedHeegaardRegionSystem.refinedPeriodicGradings_le_gPrime_inf_matchedSubgroup`),
whatever the size of the occupancies, since a periodic domain has a border class cancelling along
every matched pair. The refined grading of a generator $`x` in the $`\varepsilon`-class of a base
generator $`x_0` is the right coset $`P_{\psi}(x_0) g(B)` for any domain $`B` from $`x_0` to $`x`
with basepoint multiplicity zero
({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedGeneratorGrading`). The cosets are taken in
the ambient grading group; when $`\#o(x_0) = \#s_0` their representatives $`g(B)` lie in $`G(Z)`, so
they are the elements of the refined grading set $`P_{\psi}(x_0) \backslash G(Z)` of the type $`A`
module of the diagram, the grading compatible with gluing bordered Heegaard diagrams. It is
determined by the unrefined grading: if $`x` has unrefined grading $`P(x_0) a`, its refined grading
is $`P_{\psi}(x_0) \psi(o(x_0)) a \psi(o(x))^{-1}`
({forward}`TauCeti.BorderedHeegaardRegionSystem.refinedGeneratorGrading_eq_mk_of_generatorGrading_eq_mk`).

Two choices $`\psi`, $`\psi'` of grading refinement data with the same base set differ by the
elements $`\xi(s) = \psi'(s) \psi(s)^{-1}` of $`\operatorname{matchedSubgroup}(M)`
({name}`TauCeti.MatchedGradingRefinement.shift_mul_inv_shift_mem_matchedSubgroup`), and changing the
data multiplies the refined gradings by them:
$`g_{\psi}'(B) = \xi(o(x)) g_{\psi}(B) \xi(o(y))^{-1}`,
$`P_{\psi}'(x) = \xi(o(x)) P_{\psi}(x) \xi(o(x))^{-1}`, and the refined gradings of generators
change accordingly.

## Main definitions

* {forward}`TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading`: the refined grading
  $`g(B) = \psi(o(x)) g'(B) \psi(o(y))^{-1}` of a domain.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.refinedPeriodicGradings`: the subgroup
  $`P_{\psi}(x)` of refined gradings of periodic domains at a generator.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.refinedGeneratorGrading`: the refined grading
  $`P_{\psi}(x_0) g(B)` of a generator in the $`\varepsilon`-class of $`x_0`.

## Main results

In the namespace {name}`TauCeti.BorderedHeegaardRegionSystem`:

* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedDomainGrading_add)}`IsDomainBetween.refinedDomainGrading_add`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading_neg)}`refinedDomainGrading_neg`:
  the refined grading is multiplicative under juxtaposition and inverted by reversal.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedDomainGrading_mem_gPrime_inf_matchedSubgroup)}`IsDomainBetween.refinedDomainGrading_mem_gPrime_inf_matchedSubgroup`:
  the refined grading of a domain lies in $`G(Z)`.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedPeriodicGradings_le_gPrime_inf_matchedSubgroup)}`refinedPeriodicGradings_le_gPrime_inf_matchedSubgroup`:
  $`P_{\psi}(x)` is a subgroup of $`G(Z)`, and
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedPeriodicGradings_eq)}`IsDomainBetween.refinedPeriodicGradings_eq`:
  a domain $`D` from $`x` to $`y` conjugates $`P_{\psi}(x)` into
  $`P_{\psi}(y) = g(D)^{-1} P_{\psi}(x) g(D)`.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.rightRel_refinedDomainGrading)}`IsDomainBetween.rightRel_refinedDomainGrading`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedGeneratorGrading_eq)}`IsDomainBetween.refinedGeneratorGrading_eq`:
  the refined grading of a generator does not depend on the domain used to compute it, and
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.refinedGeneratorGrading_eq_mk_mul)}`IsDomainBetween.refinedGeneratorGrading_eq_mk_mul`:
  $`\operatorname{gr}(y) = \operatorname{gr}(x) g(B)`.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedGeneratorGrading_eq_mk_of_generatorGrading_eq_mk)}`refinedGeneratorGrading_eq_mk_of_generatorGrading_eq_mk`:
  the refined grading of a generator in terms of its unrefined grading.
* {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedDomainGrading_eq_mul_refinedDomainGrading_mul_inv)}`refinedDomainGrading_eq_mul_refinedDomainGrading_mul_inv`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedPeriodicGradings_eq_smul_refinedPeriodicGradings)}`refinedPeriodicGradings_eq_smul_refinedPeriodicGradings`,
  {forward (full := TauCeti.BorderedHeegaardRegionSystem.refinedGeneratorGrading_eq_mk_of_refinedGeneratorGrading_eq_mk)}`refinedGeneratorGrading_eq_mk_of_refinedGeneratorGrading_eq_mk`:
  changing the grading refinement data.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.3.2 (the
  group $`G(Z)` and the grading refinement data (3.44)) and Chapter 10 (the refined gradings of
  domains and the refined grading sets of the bordered invariants).
-/

public section

open Finset

open scoped Pointwise

namespace TauCeti

open StrandGradingGroup

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
  [Fintype Point] [DecidableEq Region] [Fintype Region] [DecidableEq Arc] {s₀ : Finset Arc}
  (ψ ψ' : MatchedGradingRefinement H.matching s₀) (χ : Region → ℤ)

/-! ### The refined grading of domains -/

/-- The *refined grading* $`g(D) = \psi(o(x)) g'(D) \psi(o(y))^{-1}` of a domain {lean}`D` from the
generator {lean}`x` to the generator {lean}`y`, for grading refinement data {lean}`ψ` of the
matching of the diagram and the Euler characteristics {lean}`χ` of the regions. Here $`o(x)` is the
set of $`\alpha`-arcs occupied by {lean}`x`. -/
def refinedDomainGrading (x y : H.Generator) (D : Region → ℤ) : StrandGradingGroup (Fin n) :=
  ψ.shift (H.occupied x) * H.domainGrading χ x y D * (ψ.shift (H.occupied y))⁻¹

theorem refinedDomainGrading_def (x y : H.Generator) (D : Region → ℤ) :
    H.refinedDomainGrading ψ χ x y D =
      ψ.shift (H.occupied x) * H.domainGrading χ x y D * (ψ.shift (H.occupied y))⁻¹ :=
  (rfl)

/-- The zero domain has refined grading $`1`. -/
@[simp]
theorem refinedDomainGrading_zero (x : H.Generator) : H.refinedDomainGrading ψ χ x x 0 = 1 := by
  simp [refinedDomainGrading_def]

/-- Reversing a domain inverts its refined grading. -/
theorem refinedDomainGrading_neg (x y : H.Generator) (D : Region → ℤ) :
    H.refinedDomainGrading ψ χ y x (-D) = (H.refinedDomainGrading ψ χ x y D)⁻¹ := by
  rw [refinedDomainGrading_def, refinedDomainGrading_def, domainGrading_neg]
  group

/-- *Changing the grading refinement data.* With $`\xi(s) = \psi'(s) \psi(s)^{-1}`, which lies in
$`\operatorname{matchedSubgroup}(M)`
({name}`TauCeti.MatchedGradingRefinement.shift_mul_inv_shift_mem_matchedSubgroup`), the refined
gradings of a domain {lean}`D` from {lean}`x` to {lean}`y` satisfy
$`g_{\psi}'(D) = \xi(o(x)) g_{\psi}(D) \xi(o(y))^{-1}`. -/
theorem refinedDomainGrading_eq_mul_refinedDomainGrading_mul_inv (x y : H.Generator)
    (D : Region → ℤ) :
    H.refinedDomainGrading ψ' χ x y D =
      ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹ * H.refinedDomainGrading ψ χ x y D *
        (ψ'.shift (H.occupied y) * (ψ.shift (H.occupied y))⁻¹)⁻¹ := by
  simp only [refinedDomainGrading_def]
  group

/-- $`M_*` sends the boundary of the refined grading of a domain {lean}`D` from {lean}`x` to
{lean}`y` to $`M_*(\partial\psi(o(x))) + M_*(\partial^{\partial} D) - M_*(\partial\psi(o(y)))`. -/
theorem pushBoundary_boundary_refinedDomainGrading (x y : H.Generator) (D : Region → ℤ) :
    pushBoundary H.matching (H.refinedDomainGrading ψ χ x y D).boundary =
      pushBoundary H.matching (ψ.shift (H.occupied x)).boundary +
        pushBoundary H.matching (H.borderClass D) -
          pushBoundary H.matching (ψ.shift (H.occupied y)).boundary := by
  rw [refinedDomainGrading_def, mul_boundary, mul_boundary, inv_boundary, domainGrading_boundary,
    map_add, map_add, map_neg, sub_eq_add_neg]

variable {H ψ χ} {x y w : H.Generator} {D E : Region → ℤ}

/-- *The refined grading of domains is multiplicative.* If {lean}`D` connects {lean}`x` to {lean}`y`
and {lean}`E` connects {lean}`y` to {lean}`w`, then $`g(D + E) = g(D) g(E)`: the corrections
$`\psi(o(y))` cancel. -/
theorem IsDomainBetween.refinedDomainGrading_add (hD : H.IsDomainBetween x y D)
    (hE : H.IsDomainBetween y w E) :
    H.refinedDomainGrading ψ χ x w (D + E) =
      H.refinedDomainGrading ψ χ x y D * H.refinedDomainGrading ψ χ y w E := by
  simp only [refinedDomainGrading_def, hD.domainGrading_add χ hE]
  group

/-- The refined grading of a domain lies in $`G'(n)`. -/
theorem IsDomainBetween.refinedDomainGrading_mem_gPrime (hD : H.IsDomainBetween x y D) :
    H.refinedDomainGrading ψ χ x y D ∈ gPrime :=
  mul_mem (mul_mem (ψ.shift_mem_gPrime _) (hD.domainGrading_mem_gPrime χ))
    (inv_mem (ψ.shift_mem_gPrime _))

/-- *The refined grading of a domain lies in $`G(Z)`.* If the occupancies have the size of the
base set {lean}`s₀`, the refined grading of a domain {lean}`D` from {lean}`x` to {lean}`y` lies in
$`G'(n) \sqcap \operatorname{matchedSubgroup}(M)`: $`M_*` sends its boundary to
$`(o(x) - s_0) + (o(y) - o(x)) - (o(y) - s_0) = 0`. All occupancies have the same size when there
are finitely many $`\alpha`-circles, so it suffices to ask this of $`o(x)`. -/
theorem IsDomainBetween.refinedDomainGrading_mem_gPrime_inf_matchedSubgroup
    [Finite AlphaCircle] (hD : H.IsDomainBetween x y D) (hx : #(H.occupied x) = #s₀) :
    H.refinedDomainGrading ψ χ x y D ∈ gPrime ⊓ matchedSubgroup H.matching := by
  have := Fintype.ofFinite AlphaCircle
  have hy : #(H.occupied y) = #s₀ := by
    have := H.card_occupied_add_card x
    have := H.card_occupied_add_card y
    omega
  refine ⟨hD.refinedDomainGrading_mem_gPrime, mem_matchedSubgroup.2 ?_⟩
  rw [pushBoundary_boundary_refinedDomainGrading, ψ.pushBoundary_boundary_shift hx,
    ψ.pushBoundary_boundary_shift hy, hD.pushBoundary_borderClass]
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  ring

/-! ### The refined gradings of periodic domains -/

variable (H ψ χ) in
/-- The subgroup $`P_{\psi}(x) = \psi(o(x)) P(x) \psi(o(x))^{-1}` of the refined gradings of the
periodic domains at the generator {lean}`x` ({forward}`mem_refinedPeriodicGradings_iff`). -/
def refinedPeriodicGradings (x : H.Generator) : Subgroup (StrandGradingGroup (Fin n)) :=
  MulAut.conj (ψ.shift (H.occupied x)) • H.periodicGradings χ x

theorem refinedPeriodicGradings_def (x : H.Generator) :
    H.refinedPeriodicGradings ψ χ x =
      MulAut.conj (ψ.shift (H.occupied x)) • H.periodicGradings χ x :=
  (rfl)

theorem mem_refinedPeriodicGradings_iff {a : StrandGradingGroup (Fin n)} :
    a ∈ H.refinedPeriodicGradings ψ χ x ↔
      ∃ P ∈ H.periodicDomains, H.refinedDomainGrading ψ χ x x P = a := by
  rw [refinedPeriodicGradings_def, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, mem_periodicGradings_iff]
  simp only [refinedDomainGrading_def]
  constructor
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, by rw [h]; group⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, by group⟩

/-- *The refined periodic gradings lie in $`G(Z)`.* The refined gradings $`P_{\psi}(x)` of the
periodic domains at a generator {lean}`x` form a subgroup of
$`G'(n) \sqcap \operatorname{matchedSubgroup}(M)`, whatever the size of $`o(x)`: the border class of
a periodic domain cancels along every matched pair, and conjugation does not change the boundary. -/
theorem refinedPeriodicGradings_le_gPrime_inf_matchedSubgroup (x : H.Generator) :
    H.refinedPeriodicGradings ψ χ x ≤ gPrime ⊓ matchedSubgroup H.matching := by
  intro _ h
  obtain ⟨P, hP, rfl⟩ := mem_refinedPeriodicGradings_iff.1 h
  refine ⟨(isDomainBetween_self_iff.mpr hP).1.refinedDomainGrading_mem_gPrime,
    mem_matchedSubgroup.2 ?_⟩
  rw [pushBoundary_boundary_refinedDomainGrading,
    H.pushBoundary_borderClass_of_mem_periodicDomains hP, add_zero, sub_self]

/-- *Changing the generator conjugates the refined periodic gradings.* For a domain {lean}`D` from
{lean}`x` to {lean}`y`, $`P_{\psi}(y) = g(D)^{-1} P_{\psi}(x) g(D)`. -/
theorem IsDomainBetween.refinedPeriodicGradings_eq (hD : H.IsDomainBetween x y D) :
    H.refinedPeriodicGradings ψ χ y =
      MulAut.conj (H.refinedDomainGrading ψ χ x y D)⁻¹ • H.refinedPeriodicGradings ψ χ x := by
  rw [refinedPeriodicGradings_def, refinedPeriodicGradings_def, hD.periodicGradings_eq χ,
    smul_smul, smul_smul, ← map_mul, ← map_mul, refinedDomainGrading_def]
  congr 2
  group

variable (ψ) in
/-- *Changing the grading refinement data conjugates the refined periodic gradings*:
$`P_{\psi}'(x) = \xi(o(x)) P_{\psi}(x) \xi(o(x))^{-1}` with $`\xi(s) = \psi'(s) \psi(s)^{-1}`. -/
theorem refinedPeriodicGradings_eq_smul_refinedPeriodicGradings (x : H.Generator) :
    H.refinedPeriodicGradings ψ' χ x =
      MulAut.conj (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹) •
        H.refinedPeriodicGradings ψ χ x := by
  rw [refinedPeriodicGradings_def, refinedPeriodicGradings_def, smul_smul, ← map_mul,
    inv_mul_cancel_right]

/-- *The refined relative grading is well defined.* Two domains from {lean}`x` to {lean}`y` with the
same basepoint multiplicity have refined gradings in the same right coset of $`P_{\psi}(x)`. -/
theorem IsDomainBetween.rightRel_refinedDomainGrading {D' : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hD' : H.IsDomainBetween x y D')
    (h₀ : D' (H.borderRegion 0) = D (H.borderRegion 0)) :
    QuotientGroup.rightRel (H.refinedPeriodicGradings ψ χ x) (H.refinedDomainGrading ψ χ x y D)
      (H.refinedDomainGrading ψ χ x y D') := by
  rw [refinedPeriodicGradings_def, refinedDomainGrading_def, refinedDomainGrading_def]
  exact QuotientGroup.rightRel_conj_smul_mul_mul_iff.2 (hD.rightRel_domainGrading χ hD' h₀)

/-! ### The refined gradings of generators -/

variable (H ψ χ) in
/-- The *refined grading of a generator* {lean}`x` in the $`\varepsilon`-class of the base generator
{lean}`x₀`: the right coset $`P_{\psi}(x_0) g(B)` of the refined grading of a domain $`B` from
{lean}`x₀` to {lean}`x` with basepoint multiplicity zero, modulo the refined gradings
$`P_{\psi}(x_0)` of the periodic domains at {lean}`x₀`. By
{forward}`IsDomainBetween.refinedGeneratorGrading_eq` every such domain gives the same coset. -/
noncomputable def refinedGeneratorGrading (x₀ x : H.Generator) (h : H.epsilon x₀ x = 0) :
    Quotient (QuotientGroup.rightRel (H.refinedPeriodicGradings ψ χ x₀)) :=
  Quotient.mk _ (H.refinedDomainGrading ψ χ x₀ x
    ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose)

/-- *The refined grading of a generator is the class of the refined grading of any domain*
from the base generator to it with basepoint multiplicity zero. -/
theorem IsDomainBetween.refinedGeneratorGrading_eq (hD : H.IsDomainBetween x y D)
    (h₀ : D (H.borderRegion 0) = 0) (h : H.epsilon x y = 0) :
    H.refinedGeneratorGrading ψ χ x y h = Quotient.mk _ (H.refinedDomainGrading ψ χ x y D) := by
  have hB := ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose_spec
  exact Quotient.sound (hB.1.rightRel_refinedDomainGrading hD (h₀.trans hB.2.symm))

/-- The base generator has the refined grading of the trivial coset. -/
@[simp]
theorem refinedGeneratorGrading_self (x : H.Generator) (h : H.epsilon x x = 0) :
    H.refinedGeneratorGrading ψ χ x x h = Quotient.mk _ 1 := by
  rw [(isDomainBetween_zero x).refinedGeneratorGrading_eq rfl, refinedDomainGrading_zero]

/-- *A domain multiplies the refined grading by its own refined grading.* If $`B` connects {lean}`x`
to {lean}`y` with basepoint multiplicity zero, then
$`\operatorname{gr}(y) = \operatorname{gr}(x) g(B)` for the refined gradings relative to any base
generator {lean}`x₀` in their $`\varepsilon`-class. -/
theorem IsDomainBetween.refinedGeneratorGrading_eq_mk_mul {x₀ : H.Generator}
    (hB : H.IsDomainBetween x y D) (h₀ : D (H.borderRegion 0) = 0) {hx : H.epsilon x₀ x = 0}
    {a : StrandGradingGroup (Fin n)} (ha : H.refinedGeneratorGrading ψ χ x₀ x hx = Quotient.mk _ a)
    (hy : H.epsilon x₀ y = 0) :
    H.refinedGeneratorGrading ψ χ x₀ y hy =
      Quotient.mk _ (a * H.refinedDomainGrading ψ χ x y D) := by
  obtain ⟨E, hE, hE₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp hx
  rw [hE.refinedGeneratorGrading_eq hE₀] at ha
  have hrel : QuotientGroup.rightRel _ _ _ := Quotient.exact ha
  rw [(hE.add hB).refinedGeneratorGrading_eq (by simp [hE₀, h₀]), hE.refinedDomainGrading_add hB]
  exact Quotient.sound <| QuotientGroup.rightRel_apply.mpr <| by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hrel

/-- *The refined grading of a generator from its unrefined grading.* If the generator {lean}`x` has
unrefined grading $`P(x_0) a`, its refined grading is
$`P_{\psi}(x_0) \psi(o(x_0)) a \psi(o(x))^{-1}`. -/
theorem refinedGeneratorGrading_eq_mk_of_generatorGrading_eq_mk {x₀ : H.Generator}
    {h : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.generatorGrading χ x₀ x h = Quotient.mk _ a) :
    H.refinedGeneratorGrading ψ χ x₀ x h =
      Quotient.mk _ (ψ.shift (H.occupied x₀) * a * (ψ.shift (H.occupied x))⁻¹) := by
  obtain ⟨D, hD, hD₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h
  rw [hD.generatorGrading_eq χ hD₀] at ha
  rw [hD.refinedGeneratorGrading_eq hD₀]
  refine Quotient.sound ?_
  rw [refinedPeriodicGradings_def, refinedDomainGrading_def]
  exact QuotientGroup.rightRel_conj_smul_mul_mul_iff.2 (Quotient.exact ha)

variable (ψ) in
/-- *Changing the grading refinement data on the refined gradings of generators.* If the generator
{lean}`x` has refined grading $`P_{\psi}(x_0) a` for the data {lean}`ψ`, it has refined grading
$`P_{\psi}'(x_0) \xi(o(x_0)) a \xi(o(x))^{-1}` for the data {lean}`ψ'`, where
$`\xi(s) = \psi'(s) \psi(s)^{-1}`. -/
theorem refinedGeneratorGrading_eq_mk_of_refinedGeneratorGrading_eq_mk {x₀ : H.Generator}
    {h : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.refinedGeneratorGrading ψ χ x₀ x h = Quotient.mk _ a) :
    H.refinedGeneratorGrading ψ' χ x₀ x h =
      Quotient.mk _ (ψ'.shift (H.occupied x₀) * (ψ.shift (H.occupied x₀))⁻¹ * a *
        (ψ'.shift (H.occupied x) * (ψ.shift (H.occupied x))⁻¹)⁻¹) := by
  obtain ⟨D, hD, hD₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h
  rw [hD.refinedGeneratorGrading_eq hD₀] at ha
  rw [hD.refinedGeneratorGrading_eq hD₀]
  refine Quotient.sound ?_
  rw [refinedPeriodicGradings_eq_smul_refinedPeriodicGradings ψ,
    H.refinedDomainGrading_eq_mul_refinedDomainGrading_mul_inv ψ ψ' χ]
  exact QuotientGroup.rightRel_conj_smul_mul_mul_iff.2 (Quotient.exact ha)

end BorderedHeegaardRegionSystem

end TauCeti
