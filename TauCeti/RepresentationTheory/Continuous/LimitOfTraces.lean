/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.Character.OfGL
public import TauCeti.Topology.Algebra.ApproximatingMonoid
import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.RepresentationTheory.Character.TraceIdentities
import TauCeti.RepresentationTheory.Continuous.FromCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of traces along an approximating monoid

Let $`K` be an algebraically closed topological field of characteristic zero with a compatible
uniform structure, $`G` a group with continuous right translations, and $`N` an approximating
submonoid of $`K \times ((\Sigma \eta, \iota \eta) \to K)` along a nontrivial filter $`l` with
coefficients $`c \eta i`. Given a family of $`n`-dimensional representations $`r(x)` of $`G` with
continuous characters and, for each $`g : G`, a nontrivial filter $`F(g)` eventually supported in
$`N` whose first component eventually lies in a complete subset $`L \subseteq K` and whose $`x`-th
coordinate tends to the character of $`r(x)` at $`g`, the first components converge to a continuous
function $`T : G \to K` satisfying every polynomial trace identity of $`\operatorname{GL}_n(K)`.
Realization from trace identities and continuity from characters then produce a continuous
semisimple representation $`R` whose character pairs with the characters of $`r(x)` inside $`N` at
every $`g : G`.

## Main results

* {forward}`TauCeti.exists_continuous_isSemisimpleRepresentation_of_tendsto_character`: native
  representation form of the limit-of-traces theorem.
* {forward}`TauCeti.exists_continuous_gl_of_tendsto_trace`: matrix ($`\operatorname{GL}(n, K)`) form
  of the limit-of-traces theorem.

## Provenance

Adapted and generalized (from normed fields, {lean}`Set.Ioi (0 : ℝ)` with {name}`Filter.atBot`,
{name}`IsTopologicalGroup`, and full continuity of $`r(x)` to arbitrary uniform topological
rings/fields, general filters $`l`,
{lean}`∀ (G : Type) [Group G] [TopologicalSpace G], ContinuousConstSMul Gᵐᵒᵖ G`, and continuity of
characters) from the source's theorem on continuous trace-nondegenerate limits of traces in
[src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean][Pseudorepresentations] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

## References

* R. Taylor, _Galois representations associated to Siegel modular forms of low weight_,
  Duke Math. J. 63 (1991), 281–332.

[Pseudorepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Filter Topology

namespace TauCeti

variable {K G n Λ : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)]
  [Field K] [UniformSpace K] [IsUniformAddGroup K] [IsTopologicalRing K] [T2Space K]
  [IsAlgClosed K] [CharZero K]
  [Group G] [TopologicalSpace G]

/-- *Limits of traces (representation form).* Let {lean}`N` be an approximating monoid along a
nontrivial filter {lean}`l`, and let $`r(x)` be representations of {lean}`G` on $`n \to K` with
continuous characters. Suppose that for each $`g : G` there is a nontrivial filter $`F(g)`
eventually in {lean}`N` whose first component eventually lies in a complete set $`L \subseteq K` and
whose $`x`-th coordinate tends to {name}`Representation.character` of $`r(x)` at $`g`. Then there
exists a semisimple representation $`\rho` of {lean}`G` on $`n \to K` acting jointly continuously on
$`G \times (n \to K)` such that
$`(\operatorname{character}(\rho)(g), x \mapsto \operatorname{character}(r(x))(g)) \in N` for every
$`g : G`. -/
theorem exists_continuous_isSemisimpleRepresentation_of_tendsto_character
    [Finite n] [ContinuousConstSMul Gᵐᵒᵖ G]
    {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} [l.NeBot] {c : ∀ η, ι η → K}
    (hN : N.IsApproximating l c) (F : G → Filter (K × ((Σ η, ι η) → K))) [∀ g, (F g).NeBot]
    (hFN : ∀ g, ∀ᶠ p in F g, p ∈ N) {L : Set K} (hL : IsComplete L)
    (hFL : ∀ g, ∀ᶠ p in F g, p.fst ∈ L)
    {r : (Σ η, ι η) → Representation K G (n → K)}
    (hr_cont : ∀ x, Continuous (r x).character)
    (h_tendsto : ∀ g x, Tendsto (fun p ↦ p.snd x) (F g) (nhds ((r x).character g))) :
    ∃ ρ : Representation K G (n → K),
      ρ.IsSemisimpleRepresentation ∧
      Continuous (fun p : G × (n → K) ↦ ρ p.fst p.snd) ∧
      ∀ g, (ρ.character g, fun x ↦ (r x).character g) ∈ N := by
  classical
  have := Fintype.ofFinite n
  have hlim (g : G) := hN.exists_tendsto_fst_and_mem (hFN g) hL (hFL g) (h_tendsto g)
  choose T _ _ hmem using hlim
  have hT_cont : Continuous T := hN.continuous_fst_comp hmem hr_cont
  have hT_id (B : MvPolynomial G K)
      (hB : ∀ x : G →* Matrix.GeneralLinearGroup n K,
        MvPolynomial.eval (fun g ↦ (x g).val.trace) B = 0) :
      MvPolynomial.eval T B = 0 :=
    hN.eval_eq_zero_of_forall_eval_eq_zero hmem B fun x ↦ by
      simpa only [Representation.trace_toLin_symm_asGroupHom] using
        hB (Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp (r x).asGroupHom)
  obtain ⟨ρ, hρ_ss, hρ_char⟩ :=
    exists_isSemisimpleRepresentation_character_eq_of_trace_identities hT_id
  refine ⟨ρ, hρ_ss, ?_, fun g ↦ by simpa only [hρ_char] using hmem g⟩
  exact ρ.continuous_action_of_continuous_character (hρ_char.symm ▸ hT_cont)

/-- *Limits of traces (matrix form).* Under the hypotheses of
{name}`exists_continuous_isSemisimpleRepresentation_of_tendsto_character` for a family of matrix
representations $`r(x)`, monoid homomorphisms from $`G` to $`\operatorname{GL}_n(K)`, whose traces
are continuous (with continuous inversion on {lean}`G`), there exists a continuous homomorphism
$`R : G \to \operatorname{GL}_n(K)` whose associated representation on $`n \to K` is semisimple
and satisfies $`(\operatorname{trace}(R(g)), x \mapsto \operatorname{trace}(r(x)(g))) \in N`
for every $`g : G`.
-/
theorem exists_continuous_gl_of_tendsto_trace
    [Fintype n] [DecidableEq n] [ContinuousConstSMul Gᵐᵒᵖ G] [ContinuousInv G]
    {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} [l.NeBot] {c : ∀ η, ι η → K}
    (hN : N.IsApproximating l c) (F : G → Filter (K × ((Σ η, ι η) → K))) [∀ g, (F g).NeBot]
    (hFN : ∀ g, ∀ᶠ p in F g, p ∈ N) {L : Set K} (hL : IsComplete L)
    (hFL : ∀ g, ∀ᶠ p in F g, p.fst ∈ L)
    {r : (Σ η, ι η) → G →* Matrix.GeneralLinearGroup n K}
    (hr_cont : ∀ x, Continuous fun g ↦ (r x g).val.trace)
    (h_tendsto : ∀ g x, Tendsto (fun p ↦ p.snd x) (F g) (nhds (r x g).val.trace)) :
    ∃ R : G →* Matrix.GeneralLinearGroup n K,
      Continuous R ∧
      (Representation.ofGL R).IsSemisimpleRepresentation ∧
      ∀ g, ((R g).val.trace, fun x ↦ (r x g).val.trace) ∈ N := by
  obtain ⟨ρ, hρ_ss, _, hmem⟩ := exists_continuous_isSemisimpleRepresentation_of_tendsto_character
    hN F hFN hL hFL (r := fun x ↦ Representation.ofGL (r x))
    (fun x ↦ (hr_cont x).congr fun g ↦ (Representation.character_ofGL_apply (r x) g).symm)
    (fun g x ↦ by simpa only [Representation.character_ofGL_apply] using h_tendsto g x)
  let R : G →* Matrix.GeneralLinearGroup n K :=
    Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp ρ.asGroupHom
  -- Instance needed by `MonoidHom.continuous_of_continuous_trace`.
  have : Representation.IsSemisimpleRepresentation
      ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp R) :
        Representation K G (n → K)) :=
    (Representation.coeHom_comp_toLin_eq_ofGL R).trans ρ.ofGL_mapEquiv_toMatrix_asGroupHom ▸ hρ_ss
  have hR_mem (g : G) : ((R g).val.trace, fun x ↦ (r x g).val.trace) ∈ N := by
    simpa only [R, Representation.trace_toLin_symm_asGroupHom,
      Representation.character_ofGL_apply] using hmem g
  exact ⟨R, R.continuous_of_continuous_trace (hN.continuous_fst_comp hR_mem hr_cont),
    ρ.ofGL_mapEquiv_toMatrix_asGroupHom ▸ hρ_ss, hR_mem⟩

end TauCeti
