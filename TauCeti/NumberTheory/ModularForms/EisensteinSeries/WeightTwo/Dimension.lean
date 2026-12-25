/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Congruence
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Subspace
import TauCeti.NumberTheory.ModularForms.CharacterDecomp
import TauCeti.NumberTheory.ModularForms.Cusps.Weight.Two
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Raising
import TauCeti.NumberTheory.ModularForms.SturmBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight-two cusp–Eisenstein decomposition with nebentypus

In weight two, the Eisenstein series of the indices $`(\psi, \varphi, t)` of
{forward_lean}`TauCeti.EisensteinSeries.CharIndex N 2`
({name}`TauCeti.EisensteinSeries.CharIndex.weightTwoForm`: the normalized raised series
$`E_2^{\psi,\varphi,t}` for a pair other than the trivial one, and the corrected series
$`E_2(z) - t E_2(t z)` for the trivial pair) span the weight-two Eisenstein subspace
{name}`TauCeti.EisensteinSeries.congruenceG2Subspace` of $`M_2(\Gamma_1(N))`, the complement of the
cusp forms (Diamond–Shurman, Theorem 4.6.2). At every level $`N` this gives

$`\dim M_2(\Gamma_1(N)) = \dim S_2(\Gamma_1(N)) + \varepsilon_\infty(\Gamma_1(N)) - 1`,

where $`\varepsilon_\infty(\Gamma_1(N))` is the number of cusps of $`\Gamma_1(N)`. Restricted to a
nebentypus $`\chi`, the span $`E_2(N, \chi)` ({name}`TauCeti.weightTwoEisensteinSubspace` applied
to $`\chi`) of the series of nebentypus $`\chi` is a complement of the image of $`S_2(N, \chi)`
in $`M_2(N, \chi)`: this is the decomposition $`M_2(N, \chi) = S_2(N, \chi) \oplus E_2(N, \chi)`.

The proof compares dimensions, as in weight $`k \ge 3`
({name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension")}`TauCeti.EisensteinSeries.span_range_form_eq_congruenceEisensteinSubspace`).
Each series is, as a function, a weighted series $`G_2^W` of a level dividing $`N`
({name}`TauCeti.EisensteinSeries.coe_charG2MFRaise`,
{name}`TauCeti.EisensteinSeries.coe_correctedE2_eq_smul_weightedG2`), so it lies in the Eisenstein
subspace ({name}`TauCeti.EisensteinSeries.mem_congruenceG2Subspace_of_coe_eq_weightedG2`). The
nonzero series, those of the indices other than $`(1, 1, 1)`, are linearly independent
({name}`TauCeti.EisensteinSeries.CharIndex.linearIndepOn_weightTwoForm`). Conversely, the constant
terms embed the Eisenstein subspace into the functions on the cusps, and the weight-two residue
relation cuts the image by one dimension
({name}`TauCeti.ModularForm.finrank_le_natCard_sub_one_of_disjoint`). The indices are as many as the
cusps: through the cusp count at $`N \notin \{1, 2, 4\}`
({name}`TauCeti.EisensteinSeries.CharIndex.card_eq_card_cuspOrbit_Gamma1`), and through explicit
cusp representatives at the levels $`1`, $`2` and $`4`.

## Main results

* {forward}`TauCeti.EisensteinSeries.CharIndex.weightTwoForm_mem_congruenceG2Subspace`: the
  weight-two series of every index lies in the weight-two Eisenstein subspace.
* {forward}`TauCeti.EisensteinSeries.span_range_weightTwoForm_eq_congruenceG2Subspace`: the series
  span the weight-two Eisenstein subspace of $`M_2(\Gamma_1(N))`.
* {forward}`TauCeti.EisensteinSeries.finrank_congruenceG2Subspace`: its dimension is the number of
  indices minus one.
* {forward}`TauCeti.finrank_weight_two_modularForm_Gamma1_eq_finrank_cuspForm_add_card_cuspOrbit_sub_one`:
  $`\dim M_2(\Gamma_1(N)) = \dim S_2(\Gamma_1(N)) + \varepsilon_\infty(\Gamma_1(N)) - 1`.
* {forward}`TauCeti.weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace`: the series of
  nebentypus $`\chi` span the Eisenstein part of $`M_2(N, \chi)`.
* {forward}`TauCeti.isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace`: the
  weight-two cusp–Eisenstein decomposition $`M_2(N, \chi) = S_2(N, \chi) \oplus E_2(N, \chi)`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.6,
  Theorem 4.6.2, and §3.8 for the cusps of $`\Gamma_1(N)`.
-/

public section

open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.EisensteinSeries

variable {N : ℕ} [NeZero N]

/-- *The weight-two Eisenstein series are Eisenstein*: the weight-two series of every index
lies in the weight-two Eisenstein subspace of $`M_2(\Gamma_1(N))`. -/
theorem CharIndex.weightTwoForm_mem_congruenceG2Subspace (a : CharIndex N 2) :
    a.weightTwoForm ∈ congruenceG2Subspace (Gamma_le_Gamma1 N) := by
  have : NeZero a.t := NeZero.of_dvd a.t_dvd
  by_cases h : a.psi = 1 ∧ a.phi = 1
  · rw [CharIndex.weightTwoForm_of_eq_one a h]
    refine mem_congruenceG2Subspace_of_coe_eq_weightedG2 (M := a.t * 1) (by simpa using a.t_dvd) _
      (W := (-(a.t : ℂ) / (2 * riemannZeta 2)) • raisedWeight a.t 1) ?_
    rw [ModularForm.coe_restrict, ModularForm.coe_restrict, coe_correctedE2_eq_smul_weightedG2,
      weightedG2_smul]
  · have h' := not_and_or.mp h
    have : NeZero (a.u * a.v) := NeZero.of_dvd (dvd_of_mul_left_dvd a.level_dvd)
    rw [CharIndex.weightTwoForm_of_ne_one a h', normalizedCharG2MFRaise_eq_smul]
    exact Submodule.smul_mem _ _ (mem_congruenceG2Subspace_of_coe_eq_weightedG2 a.level_dvd _
      (coe_charG2MFRaise _ _ a.level_dvd h'))

/-- At the levels $`1`, $`2` and $`4`, the cusps $`\infty`, $`0` and $`1/2` give as many cusp
representatives of $`\Gamma_1(N)` as there are weight-two Eisenstein indices. -/
private theorem exists_cuspOrbitOfSL2Z_Gamma1_reps (hN : ¬(2 < N ∧ N ≠ 4)) :
    ∃ r : Fin (Nat.card (CharIndex N 2)) → SL(2, ℤ),
      ∀ γ : SL(2, ℤ), ∃ i, (Gamma1 N).cuspOrbitOfSL2Z (r i) = (Gamma1 N).cuspOrbitOfSL2Z γ := by
  obtain rfl | rfl | rfl : N = 1 ∨ N = 2 ∨ N = 4 := by have := NeZero.ne N; omega
  · rw [CharIndex.card_one, ite_eq_left even_two]
    exact ⟨fun _ ↦ 1, fun γ ↦ ⟨0, cuspOrbitOfSL2Z_Gamma1_one γ⟩⟩
  · rw [CharIndex.card_two, ite_eq_left even_two]
    exact ⟨![1, ModularGroup.S],
      fun γ ↦ (cuspOrbitOfSL2Z_Gamma1_two γ).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩⟩
  · rw [CharIndex.card_four, ite_eq_left even_two]
    exact ⟨_, fun γ ↦ γ.exists_cuspOrbitOfSL2Z_Gamma1_four_eq⟩

/-- $`\Gamma_1(N)` has at most as many cusps as there are weight-two Eisenstein indices. -/
private theorem card_cuspOrbit_Gamma1_le_card_charIndex :
    Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit ≤ Nat.card (CharIndex N 2) := by
  by_cases hN : 2 < N ∧ N ≠ 4
  · exact (CharIndex.card_eq_card_cuspOrbit_Gamma1 hN.1 hN.2).ge
  obtain ⟨r, hr⟩ := exists_cuspOrbitOfSL2Z_Gamma1_reps hN
  refine (Nat.card_le_card_of_surjective (fun i ↦ (Gamma1 N).cuspOrbitOfSL2Z (r i))
    fun C ↦ ?_).trans_eq (Nat.card_eq_fintype_card.trans (Fintype.card_fin _))
  obtain ⟨γ, rfl⟩ := (Gamma1 N).cuspOrbitOfSL2Z_surjective C
  exact hr γ

/-- The weight-two Eisenstein subspace of $`M_2(\Gamma_1(N))` has dimension at most the number of
indices minus one. Away from the levels $`1`, $`2` and $`4` the indices are as many as the cusps;
at those levels the constant terms are read at explicit cusp representatives. -/
private theorem finrank_congruenceG2Subspace_le :
    Module.finrank ℂ (congruenceG2Subspace (Gamma_le_Gamma1 N)) ≤
      Nat.card (CharIndex N 2) - 1 := by
  have hV := (isCompl_congruenceG2Subspace_cuspFormSubmodule (Gamma_le_Gamma1 N)).disjoint
  by_cases hN : 2 < N ∧ N ≠ 4
  · rw [CharIndex.card_eq_card_cuspOrbit_Gamma1 hN.1 hN.2]
    exact ModularForm.finrank_le_card_cuspOrbit_sub_one_of_disjoint (Gamma1 N) hV
  obtain ⟨r, hr⟩ := exists_cuspOrbitOfSL2Z_Gamma1_reps hN
  simpa using ModularForm.finrank_le_natCard_sub_one_of_disjoint (Gamma1 N) r hr hV

/-- The span of the weight-two series has dimension the number of indices minus one: only the
series of $`(1, 1, 1)` vanishes, and the others are linearly independent. -/
private theorem finrank_span_range_weightTwoForm :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (CharIndex.weightTwoForm (N := N)))) =
      Nat.card (CharIndex N 2) - 1 := by
  classical
  let _ : Fintype (CharIndex N 2) := Fintype.ofFinite _
  let one : CharIndex N 2 := CharIndex.one even_two
  have hne (a : CharIndex N 2) : a.weightTwoForm ≠ 0 ↔ a ≠ one :=
    (CharIndex.weightTwoForm_eq_zero_iff_eq_one a).not
  let g (a : {a : CharIndex N 2 // a ≠ one}) : {a : CharIndex N 2 | a.weightTwoForm ≠ 0} :=
    ⟨a.val, (hne a.val).mpr a.property⟩
  have hg : Function.Injective g := fun a b hab ↦
    Subtype.ext (by simpa [g] using congrArg Subtype.val hab)
  have hli : LinearIndependent ℂ fun a : {a : CharIndex N 2 // a ≠ one} ↦ a.val.weightTwoForm :=
    CharIndex.linearIndepOn_weightTwoForm.comp g hg
  have hspan : Submodule.span ℂ (Set.range (CharIndex.weightTwoForm (N := N))) =
      Submodule.span ℂ (Set.range fun a : {a : CharIndex N 2 // a ≠ one} ↦ a.val.weightTwoForm)
          := by
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a ↦ ?_))
      (Submodule.span_mono (Set.range_subset_iff.mpr fun a ↦ ⟨a.val, rfl⟩))
    by_cases ha : a = one
    · rw [(CharIndex.weightTwoForm_eq_zero_iff_eq_one a).mpr ha]
      exact zero_mem _
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype_compl]

/-- *The weight-two Eisenstein series span the Eisenstein space* (Diamond–Shurman, Theorem 4.6.2):
the series $`E_2^{\psi,\varphi,t}` and $`E_2(z) - t E_2(t z)` span the weight-two Eisenstein
subspace of $`M_2(\Gamma_1(N))`, the complement of the cusp forms. -/
theorem span_range_weightTwoForm_eq_congruenceG2Subspace :
    Submodule.span ℂ (Set.range (CharIndex.weightTwoForm (N := N))) =
      congruenceG2Subspace (Gamma_le_Gamma1 N) :=
  Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr
      CharIndex.weightTwoForm_mem_congruenceG2Subspace))
    (finrank_span_range_weightTwoForm (N := N) ▸ finrank_congruenceG2Subspace_le)

/-- The weight-two Eisenstein subspace of $`M_2(\Gamma_1(N))` has dimension the number of Eisenstein
indices minus one. -/
theorem finrank_congruenceG2Subspace :
    Module.finrank ℂ (congruenceG2Subspace (Gamma_le_Gamma1 N)) =
      Nat.card (CharIndex N 2) - 1 := by
  rw [← span_range_weightTwoForm_eq_congruenceG2Subspace (N := N), finrank_span_range_weightTwoForm]

end TauCeti.EisensteinSeries

namespace TauCeti

open TauCeti.EisensteinSeries

variable {N : ℕ} [NeZero N]

/-- *The Eisenstein part of the dimension of $`M_2(\Gamma_1(N))`*: the weight-two modular forms on
$`\Gamma_1(N)` have dimension $`\varepsilon_\infty(\Gamma_1(N)) - 1` more than the cusp forms, where
$`\varepsilon_\infty(\Gamma_1(N))` is the number of cusps of $`\Gamma_1(N)`. -/
theorem finrank_weight_two_modularForm_Gamma1_eq_finrank_cuspForm_add_card_cuspOrbit_sub_one :
    Module.finrank ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) 2) =
      Module.finrank ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) +
        (Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit - 1) := by
  refine le_antisymm
    (ModularForm.finrank_weight_two_le_finrank_cuspForm_add_card_cuspOrbit_sub_one (Gamma1 N)) ?_
  rw [(_root_.ModularForm.CuspForm.equivCuspFormSubmodule _ _).finrank_eq,
    ← Submodule.finrank_add_eq_of_isCompl
      (isCompl_congruenceG2Subspace_cuspFormSubmodule (Gamma_le_Gamma1 N)),
    finrank_congruenceG2Subspace]
  have := card_cuspOrbit_Gamma1_le_card_charIndex (N := N)
  omega

/-- *The weight-two Eisenstein series of nebentypus {lean}`χ` span the Eisenstein part of
$`M_2(N, \chi)`*: a form of nebentypus {lean}`χ` lies in the weight-two Eisenstein subspace of
$`M_2(\Gamma_1(N))` exactly when it is a linear combination of the series $`E_2^{\psi,\varphi,t}`
and $`E_2(z) - t E_2(t z)` of nebentypus {lean}`χ`. -/
theorem weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace (χ : (ZMod N)ˣ →* ℂˣ) :
    weightTwoEisensteinSubspace χ =
      (congruenceG2Subspace (Gamma_le_Gamma1 N)).comap (modFormCharSpace 2 χ).subtype := by
  refine le_antisymm (weightTwoEisensteinSubspace_le χ fun a _ ↦ Submodule.mem_comap.mpr ?_)
    fun f hf ↦ ?_
  · rw [Submodule.subtype_apply, CharIndex.coe_weightTwoInCharSpace]
    exact a.weightTwoForm_mem_congruenceG2Subspace
  have hcut := span_range_inf_modFormCharSpace CharIndex.weightTwoForm CharIndex.nebentypus
    CharIndex.weightTwoForm_mem_modFormCharSpace χ
  rw [span_range_weightTwoForm_eq_congruenceG2Subspace] at hcut
  have hrange : Set.range ((modFormCharSpace 2 χ).subtype ∘
      fun a : {a : CharIndex N 2 // a.nebentypus = χ} ↦ a.val.weightTwoInCharSpace a.property) =
        CharIndex.weightTwoForm '' {a | a.nebentypus = χ} := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, a.property, by simp⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, by simp⟩
  have hfχ : (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2) ∈
      (weightTwoEisensteinSubspace χ).map (modFormCharSpace 2 χ).subtype := by
    rw [weightTwoEisensteinSubspace_def, Submodule.map_span, ← Set.range_comp, hrange, ← hcut]
    exact Submodule.mem_inf.mpr ⟨Submodule.mem_comap.mp hf, f.property⟩
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp hfχ
  rwa [← Subtype.ext hgf]

/-- *The weight-two cusp–Eisenstein decomposition of $`M_2(N, \chi)`*: the span of the weight-two
Eisenstein series of nebentypus {lean}`χ` is a complement of the image of $`S_2(N, \chi)` in
$`M_2(N, \chi)`. -/
theorem isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace
    (χ : (ZMod N)ˣ →* ℂˣ) :
    IsCompl (weightTwoEisensteinSubspace χ) (LinearMap.range (cuspToModFormCharSpace 2 χ)) := by
  rw [weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace χ]
  exact isCompl_congruenceG2Subspace_charSpace_range_cuspToModFormCharSpace χ

end TauCeti
