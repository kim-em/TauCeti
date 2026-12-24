/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Deformation
public import TauCeti.Geometry.Manifold.Morse.RelCWComplex
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.Homotopy.DeformationRetract
import scripts.DocRoles

set_option doc.verso true

/-!
# Morse deformations of a space with an open manifold part

Let $`X` be a topological space, $`F : X \to \mathbb{R}` a continuous function, and $`j : M \to X`
an open embedding of a manifold whose complement $`A = X \setminus \operatorname{range}(j)` lies
where $`F` is small. Then the deformations of the sublevels of $`F \circ j` on $`M` given by Morse
theory extend by the identity over $`A` to deformations of the sublevels of $`F` on $`X`. The point
is that near $`A` the deformations fixing a lower sublevel $`\{F \circ j \le a\}` of $`M` are
already the identity: the set $`\{F < a\}` is an open neighbourhood of $`A` in $`X` on which the
transported deformation is the identity
({name}`Topology.IsOpenEmbedding.exists_deformation_of_preimage`).

No property of $`X` beyond its topology is used: $`X` may be singular along $`A`. The typical
example is a compact pair $`(X, A)` whose complement $`X \setminus A` is a manifold, with a
continuous function $`F` vanishing on $`A` whose positive superlevel sets are compact subsets of
$`X \setminus A`. Then for $`0 < a` the sublevels $`\{F \le a\}` of $`X` are neighbourhoods of $`A`
and every band $`F^{-1}[a, b]` is compact. The theorems below then describe, one band at a time, how
a sublevel of $`F` is obtained from a lower one, up to a deformation fixing the lower sublevel and
hence $`A`: nothing changes across a band without critical points of $`F \circ j`, and across a
critical level one cell is attached at each critical point on the level.

## Main results

* {forward}`TauCeti.exists_sublevelDeformation_of_isOpenEmbedding`: across a compact band without
  critical points, $`\{F \le b\}` strong deformation retracts onto $`\{F \le a\}`.
* {forward}`TauCeti.IsMorse.exists_relCWComplex_sublevel_deformation_of_isOpenEmbedding`: across a
  critical level $`c`, $`\{F \le c + \varepsilon\}` strong deformation retracts onto
  $`\{F \le c - \varepsilon\}` together with the image of a finite relative CW complex over
  $`\{F \circ j \le c - \varepsilon\}` with one cell for each critical point on the level, of
  dimension its Morse index.
* {forward}`TauCeti.IsMorse.exists_relCWComplex_sublevel_of_isOpenEmbedding`: when $`M` and $`X` lie
  in a common universe, $`\{F \le c - \varepsilon\} \cup j(C)` is itself a finite CW complex in $`X`
  relative to $`\{F \le c - \varepsilon\}`, onto which $`\{F \le c + \varepsilon\}` strong
  deformation retracts.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorems 3.1 and 3.2, and Section 7.
-/

public section

open Function Set Topology Topology.RelCWComplex
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {X : Type*} [TopologicalSpace X] {j : M → X} {F : X → ℝ}

/-- *Deformation across a band without critical points, extended over the complement of an open
manifold part.* Let $`j : M \to X` be an open embedding of a manifold into a space {lean}`X`, and
$`F : X \to \mathbb{R}` a continuous function, smooth on {lean}`M`, with $`F < a` off the range of
{lean}`j`. If the band $`F^{-1}[a, b]` is compact and $`F \circ j` has no critical point there, then
the sublevel $`\{F \le b\}` strong deformation retracts onto $`\{F \le a\}`. -/
theorem exists_sublevelDeformation_of_isOpenEmbedding (hj : IsOpenEmbedding j) (hF : Continuous F)
    (hFj : ContMDiff I 𝓘(ℝ) ∞ (F ∘ j)) {a b : ℝ} (hab : a ≤ b)
    (hcompact : IsCompact (F ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ F (j x) → F (j x) ≤ b → mfderiv I 𝓘(ℝ) (F ∘ j) x ≠ 0)
    (hA : ∀ x ∉ range j, F x < a) :
    ∃ r : C({x | F x ≤ b}, {x | F x ≤ a}), (∀ x, r (sublevelInclusion F a b hab x) = x) ∧
      Nonempty (ContinuousMap.HomotopyRel ((sublevelInclusion F a b hab).comp r)
        (ContinuousMap.id _) {x | F x ≤ a}) := by
  obtain ⟨r, -, ⟨G⟩⟩ :=
    exists_sublevelDeformation hFj hab (hj.isInducing.isCompact_comp_preimage_Icc hA hcompact) hreg
  -- Both sublevel inclusions are inclusions of sets.
  rw [sublevelInclusion_eq_inclusion] at G ⊢
  exact hj.exists_deformation_of_preimage _ _ rfl rfl (isOpen_lt hF continuous_const)
    (fun x hx ↦ hA x hx.2) (inter_subset_right.trans (ofPred_subset_ofPred.2 fun _ hx ↦ hx.le)) r G

/-- *Milnor's cell attachment across a critical level, extended over the complement of an open
manifold part.* Let $`j : M \to X` be an open embedding of a manifold into a space {lean}`X`, and
$`F : X \to \mathbb{R}` a continuous function with $`F \circ j` Morse and $`F < c - \delta` off the
range of {lean}`j`. If the band $`F^{-1}[c - \delta, c + \delta]` is compact, then for some
$`0 < \varepsilon \le \delta` the sublevel $`\{F \le c + \varepsilon\}` strong deformation retracts
onto $`\{F \le c - \varepsilon\} \cup j(C)`, where $`C \subseteq \{F \circ j \le c + \varepsilon\}`
is a finite CW complex relative to $`\{F \circ j \le c - \varepsilon\}` whose $`m`-cells correspond
to the critical points of index $`m` of $`F \circ j` on the level {lean}`c`. The deformation fixes
every point outside the range of {lean}`j`. -/
theorem IsMorse.exists_relCWComplex_sublevel_deformation_of_isOpenEmbedding
    (hj : IsOpenEmbedding j) (hF : Continuous F) (hf : IsMorse I (F ∘ j)) {c δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (F ⁻¹' Icc (c - δ) (c + δ))) (hA : ∀ x ∉ range j, F x < c - δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ (C : Set M) (_ : RelCWComplex C {x | (F ∘ j) x ≤ c - ε})
      (_ : RelCWComplex.Finite C) (_ : C ⊆ {x | (F ∘ j) x ≤ c + ε}),
      (∀ m, Nonempty (cell C m ≃
        {p : ↥(criticalPoints I (F ∘ j) ∩ (F ∘ j) ⁻¹' {c}) //
          manifoldMorseIndex I (F ∘ j) p = m})) ∧
      ∃ r : C({x | F x ≤ c + ε}, ↥({x | F x ≤ c + ε} ∩ ({x | F x ≤ c - ε} ∪ j '' C))),
        (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
        Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
          (ContinuousMap.id _) {x | (x : X) ∈ {x | F x ≤ c - ε} ∪ j '' C}) := by
  obtain ⟨ε, hε, hεδ, C, _, hfin, hC, hcell, -, r, -, ⟨G⟩⟩ :=
    hf.exists_relCWComplex_sublevel_deformation hδ
      (hj.isInducing.isCompact_comp_preimage_Icc hA hcompact)
  -- The lower sublevel of `F ∘ j` is the base of `C ⊆ {F ∘ j ≤ c + ε}`, so `C` is the preimage of
  -- the target.
  have hpre : j ⁻¹' ({x | F x ≤ c + ε} ∩ ({x | F x ≤ c - ε} ∪ j '' C)) = C := by
    rw [preimage_inter, preimage_union, hj.injective.preimage_image,
      union_eq_right.2 RelCWComplex.base_subset_complex]
    exact inter_eq_right.2 hC
  obtain ⟨r', hr', H'⟩ := hj.exists_deformation_of_preimage (V := {x | F x < c - ε})
    inter_subset_left hC rfl hpre (isOpen_lt hF continuous_const)
    (fun x hx ↦ (hA x hx.2).trans_le (by linarith))
    (fun _ hx ↦ ⟨hx.1,
      .inl (inter_subset_right.trans (ofPred_subset_ofPred.2 fun _ hx ↦ hx.le) hx)⟩) r G
  refine ⟨ε, hε, hεδ, C, inferInstance, hfin, hC, fun m ↦ ⟨(hcell m).choose⟩, r', hr', ?_⟩
  -- Points of `{F ≤ c + ε}` lie in the target exactly when they lie in its second factor.
  convert H' using 3
  exact funext fun x ↦ propext (and_iff_right x.property).symm

/-- *Milnor's cell attachment across a critical level, as a relative CW complex in the ambient
space.* When {lean}`M` and {lean}`X` lie in a common universe, $`\{F \le c + \varepsilon\}` strong
deformation retracts onto a finite CW complex $`C' \subseteq \{F \le c + \varepsilon\}` in {lean}`X`
relative to $`\{F \le c - \varepsilon\}`, whose $`m`-cells correspond to the critical points of
index $`m` of $`F \circ j` on the level {lean}`c`.
-/
theorem IsMorse.exists_relCWComplex_sublevel_of_isOpenEmbedding {X : Type u} [TopologicalSpace X]
    {j : M → X} {F : X → ℝ} (hj : IsOpenEmbedding j) (hF : Continuous F) (hf : IsMorse I (F ∘ j))
    {c δ : ℝ} (hδ : 0 < δ) (hcompact : IsCompact (F ⁻¹' Icc (c - δ) (c + δ)))
    (hA : ∀ x ∉ range j, F x < c - δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ (C' : Set X) (_ : RelCWComplex C' {x | F x ≤ c - ε})
      (_ : RelCWComplex.Finite C') (hC' : C' ⊆ {x | F x ≤ c + ε}),
      (∀ m, Nonempty (cell C' m ≃
        {p : ↥(criticalPoints I (F ∘ j) ∩ (F ∘ j) ⁻¹' {c}) //
          manifoldMorseIndex I (F ∘ j) p = m})) ∧
      ∃ r : C({x | F x ≤ c + ε}, C'),
        (∀ x, r (ContinuousMap.inclusion hC' x) = x) ∧
        Nonempty (((ContinuousMap.inclusion hC').comp r).HomotopyRel
          (ContinuousMap.id _) {x | (x : X) ∈ C'}) := by
  obtain ⟨ε, hε, hεδ, C, _, _, hC, hcell, r, hr, ⟨G⟩⟩ :=
    hf.exists_relCWComplex_sublevel_deformation_of_isOpenEmbedding hj hF hδ hcompact hA
  let C' : Set X := {x | F x ≤ c - ε} ∪ j '' C
  have hC' : C' ⊆ {x | F x ≤ c + ε} := union_subset
    (fun _ hx ↦ le_trans hx.out (by linarith))
    (by rintro _ ⟨x, hx, rfl⟩; exact hC hx)
  have hD' : IsClosed {x | F x ≤ c - ε} := isClosed_le hF continuous_const
  have hpre : j ⁻¹' {x | F x ≤ c - ε} ∩ C = {x | (F ∘ j) x ≤ c - ε} :=
    inter_eq_left.2 RelCWComplex.base_subset_complex
  -- The cells of `C` off its base lie in `{c - ε ≤ F}`, which misses the complement of `range j`.
  have hcl : closure (j '' (C \ {x | (F ∘ j) x ≤ c - ε})) ⊆ j '' univ := fun y hy ↦ by
    rw [image_univ]
    by_contra hyj
    have hy' : c - ε ≤ F y := closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact (not_le.1 hx.2).le)
      (isClosed_le continuous_const hF) hy
    linarith [hA y hyj]
  have hjS : IsEmbedding (univ.domRestrict j) := hj.isEmbedding.comp .subtypeVal
  let instCW : RelCWComplex C' {x | F x ≤ c - ε} :=
    hjS.relCWComplex isClosed_univ (subset_univ C) hD' hpre hcl rfl
  let instFin : @RelCWComplex.Finite X _ C' {x | F x ≤ c - ε} instCW :=
    hjS.finite_relCWComplex isClosed_univ (subset_univ C) hD' hpre hcl rfl
  let r' : C({x | F x ≤ c + ε}, C') := (ContinuousMap.inclusion inter_subset_right).comp r
  have hcomp : (ContinuousMap.inclusion hC').comp r' =
      (ContinuousMap.inclusion inter_subset_left).comp r :=
    ContinuousMap.ext fun _ ↦ rfl
  refine ⟨ε, hε, hεδ, C', instCW, instFin, hC',
    fun m ↦ ⟨(hjS.relCWComplexCellEquiv isClosed_univ (subset_univ C) hD' hpre hcl rfl m).trans
      (hcell m).some⟩,
    r', fun x ↦ ?_, ⟨hcomp.symm ▸ G⟩⟩
  have hx := congrArg Subtype.val (hr ⟨x.val, hC' x.property, x.property⟩)
  exact Subtype.ext hx

end TauCeti
