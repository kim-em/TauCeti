/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.RepresentationTheory.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Factoring period-admissible representations through a quotient homomorphism

If a subgroup $`H \le \Gamma` acts trivially on a nontrivial period ring $`B` over a field $`F`, and
a representation $`\rho : \operatorname{Representation}(F, \Gamma, V)` is admissible along a filter
$`l` on $`\Gamma` with $`\mathcal{P}(H) \le l` (for example, the pullback of $`\mathcal{N} 1` along
$`j : \Gamma \to G_p` for a group over $`G_p` with $`H = \ker j`), then $`H \le \ker \rho`
({forward}`Representation.subgroup_le_ker_of_periodComparisonFilter_surjective`).

Consequently, when $`j : \Gamma \to G` (a monoid homomorphism) is a surjective group homomorphism
compatible with the action on $`B` and $`\mathcal{P}(\ker j) \le l`, $`\rho` factors through $`j` as
$`\rho' \circ j` (uniquely by {name}`MonoidHom.existsUnique_comp_eq_iff_ker_le`) with $`\rho'`
admissible along $`\operatorname{map}(j, l)`. The same holds globally ($`l = \top`) for
{forward_lean (ns := Representation)}`periodComparison`.

## Main results

* {forward}`Representation.subgroup_le_ker_of_periodComparisonFilter_surjective`: filter
  admissibility along $`l \ge \mathcal{P}(H)` forces $`H \le \ker \rho` when $`H` acts trivially on
  $`B`.
* {forward}`Representation.subgroup_le_ker_of_periodComparison_surjective`: global
  ({forward_lean (ns := Representation)}`periodComparison`) specialization.
* {forward}`Representation.exists_comp_eq_and_periodComparisonFilter_surjective`: factorization
  $`\rho = \rho' \circ j` through a surjective $`j : \Gamma \to G` (a monoid homomorphism) together
  with admissibility of $`\rho'` along $`\operatorname{map}(j, l)`.
* {forward}`Representation.exists_comp_eq_and_periodComparison_surjective`: global
  ({forward_lean (ns := Representation)}`periodComparison`) factorization together with surjectivity
  of $`\operatorname{periodComparison}(\rho', B, E)`.

## Provenance

Original formalization with no external formal source; formalizes the kernel-vanishing and
factorization step for admissible representations of a group over $`G_p` in the
{name}`Representation.periodComparisonFilter` and {name}`Representation.periodComparison` framework.

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5.
* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994), Exp. III.
-/

public section

open Filter Module TensorProduct
open scoped Filter TensorProduct

namespace Representation

variable {F Γ V : Type*} [Field F] [Group Γ] [AddCommGroup V] [Module F V]
  (B E : Type*) [CommRing B] [Algebra F B] [Nontrivial B] [MulSemiringAction Γ B]
  [SMulCommClass Γ F B] [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]

/-- If {lean}`H : Subgroup Γ` acts trivially on a nontrivial period ring {lean}`B`,
{lean}`𝓟 (H : Set Γ) ≤ l`, and {lean}`ρ` is admissible along {lean}`l`, then {lean}`H ≤ ρ.ker`. -/
theorem subgroup_le_ker_of_periodComparisonFilter_surjective (ρ : Representation F Γ V)
    (H : Subgroup Γ) (hB : ∀ g ∈ H, ∀ b : B, g • b = b) {l : Filter Γ}
    (hl : 𝓟 (H : Set Γ) ≤ l) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    H ≤ ρ.ker := fun g hg ↦
  (Representation.ker_baseChange B ρ).le <| by
    rw [MonoidHom.mem_ker, Representation.baseChange_apply]
    exact baseChange_eq_id_of_periodAction_eq_on_spanning ρ (hB g hg)
      ((periodComparisonFilter_surjective_iff_span_eq_top ρ l).mp hsurj)
      (fun _ hx ↦ (mem_periodInvariantsFilter_iff ρ l).mp hx |>.filter_mono hl hg)

/-- Global ({name}`periodComparison`) specialization of
{name}`subgroup_le_ker_of_periodComparisonFilter_surjective`: if {lean}`H : Subgroup Γ` acts
trivially on {lean}`B` and {lean}`ρ.periodComparison B E` is surjective, then {lean}`H ≤ ρ.ker`. -/
theorem subgroup_le_ker_of_periodComparison_surjective (ρ : Representation F Γ V)
    (H : Subgroup Γ) (hB : ∀ g ∈ H, ∀ b : B, g • b = b)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    H ≤ ρ.ker :=
  subgroup_le_ker_of_periodComparisonFilter_surjective B E ρ H hB le_top
    ((periodComparisonFilter_surjective_top_iff ρ).mpr hsurj)

section Factor

variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]

/-- Under a surjective {lean}`j : Γ →* G` compatible with the action on a nontrivial period ring
{lean}`B`, a representation {lean}`ρ` admissible along {lean}`l ≥ 𝓟 (j.ker)` factors as
$`\rho' \circ j` with $`\rho'` admissible along {lean}`l.map j`. -/
theorem exists_comp_eq_and_periodComparisonFilter_surjective (ρ : Representation F Γ V)
    (j : Γ →* G) (hj_surj : Function.Surjective j) (hj_smul : ∀ (γ : Γ) (b : B), γ • b = j γ • b)
    {l : Filter Γ} (hl : 𝓟 (j.ker : Set Γ) ≤ l)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∃ ρ' : Representation F G V,
      ρ'.comp j = ρ ∧ Function.Surjective (ρ'.periodComparisonFilter B E (l.map j)) := by
  have hB : ∀ g ∈ j.ker, ∀ b : B, g • b = b := fun g hg b ↦ by
    rw [hj_smul, hg, one_smul]
  have hker : j.ker ≤ ρ.ker :=
    subgroup_le_ker_of_periodComparisonFilter_surjective B E ρ j.ker hB hl hsurj
  obtain ⟨ρ', hρ', -⟩ := (MonoidHom.existsUnique_comp_eq_iff_ker_le ρ j hj_surj).mpr hker
  refine ⟨ρ', hρ', (periodComparisonFilter_surjective_comp_iff ρ' j hj_smul l).mp ?_⟩
  rwa [hρ']

/-- Global ({name}`periodComparison`) specialization of
{name}`exists_comp_eq_and_periodComparisonFilter_surjective`: {lean}`ρ` factors as $`\rho' \circ j`
with $`\operatorname{periodComparison}(\rho', B, E)` surjective. -/
theorem exists_comp_eq_and_periodComparison_surjective (ρ : Representation F Γ V) (j : Γ →* G)
    (hj_surj : Function.Surjective j) (hj_smul : ∀ (γ : Γ) (b : B), γ • b = j γ • b)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    ∃ ρ' : Representation F G V,
      ρ'.comp j = ρ ∧ Function.Surjective (ρ'.periodComparison B E) := by
  obtain ⟨ρ', hρ', hsurj'⟩ := exists_comp_eq_and_periodComparisonFilter_surjective B E ρ j hj_surj
    hj_smul le_top ((periodComparisonFilter_surjective_top_iff ρ).mpr hsurj)
  rw [Filter.map_top, hj_surj.range_eq, Filter.principal_univ,
    periodComparisonFilter_surjective_top_iff] at hsurj'
  exact ⟨ρ', hρ', hsurj'⟩

end Factor

end Representation
