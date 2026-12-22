/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.ComplexShape.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology sequence of a mapping cone

For a morphism $`\varphi : F \longrightarrow G` of homological complexes in an abelian category, the
mapping cone $`\operatorname{homotopyCofiber}(\varphi)` sits in the long exact sequence

$`\cdots \longrightarrow H_i(F) \longrightarrow H_i(G) \longrightarrow H_i(\operatorname{cone}(\varphi)) \longrightarrow H_j(F) \longrightarrow H_j(G) \longrightarrow \cdots`,
for {name}`ComplexShape.Rel` of $`c` holding at $`i` and $`j`,

whose maps are $`\operatorname{homologyMap}(\varphi)`, the map
{name}`HomologicalComplex.homologyMap` of {name}`HomologicalComplex.homotopyCofiber.inr` applied to
φ induced by the inclusion of $`G` into the cone, and the connecting map
{forward}`HomologicalComplex.homotopyCofiber.homologyδ` applied to φ, hc, $`i`, $`j` and hij. For
chain complexes indexed by $`\mathbb{N}` this is the sequence
$`H_m(F) \longrightarrow H_m(G) \longrightarrow H_m(\operatorname{cone}(\varphi)) \longrightarrow H_{m-1}(F) \longrightarrow H_{m-1}(G)`,
ending with the surjection $`H_0(G) \longrightarrow H_0(\operatorname{cone}(\varphi))`. It is how
relative homology, the homology of a mapping cone, compares the homologies of $`F` and of $`G`: the
cone is acyclic in a range of degrees exactly when $`\varphi` is an isomorphism on homology in the
corresponding range.

The sequence is the homology sequence of the degreewise split short exact sequence
$`G \longrightarrow \operatorname{homotopyCofiber}(\varphi) \longrightarrow \operatorname{homotopyCofiber}(F \longrightarrow 0)`
({name (full := HomologicalComplex.homotopyCofiber.coneShortComplex)}`homotopyCofiber.coneShortComplex`).
The cone of $`F \longrightarrow 0` is $`F` shifted by one degree with negated differential, so that
its homology in degree $`i` is that of $`F` in degree $`j`
({forward (full := HomologicalComplex.homotopyCofiber.homologyZeroIso)}`homotopyCofiber.homologyZeroIso`).
Under this identification the connecting map of the short exact sequence is
$`\operatorname{homologyMap}(\varphi)`
({forward (full := HomologicalComplex.homotopyCofiber.δ_coneShortComplex_eq)}`homotopyCofiber.δ_coneShortComplex_eq`).

As for
{name (full := HomologicalComplex.homotopyCofiber.coneShortComplex)}`homotopyCofiber.coneShortComplex`,
every index of the complex shape is assumed to be the target of some relation; this holds for
{lean}`ComplexShape.down ℕ`, {lean}`ComplexShape.up ℤ` and {lean}`ComplexShape.down ℤ`.

## Main definitions

* {forward}`HomologicalComplex.homotopyCofiber.zeroXIso`: the term of the cone of
  $`F \longrightarrow 0` in degree $`i` is the term of $`F` in degree $`j`, for
  {name}`ComplexShape.Rel` of $`c` holding at $`i` and $`j`.
* {forward}`HomologicalComplex.homotopyCofiber.homologyZeroIso`: the homology of the cone of
  $`F \longrightarrow 0` in degree $`i` is the homology of $`F` in degree $`j`, for
  {name}`ComplexShape.Rel` of $`c` holding at $`i` and $`j`.
* {forward}`HomologicalComplex.homotopyCofiber.homologyδ`: the connecting map
  $`H_i(\operatorname{cone}(\varphi)) \longrightarrow H_j(F)` of the homology sequence of a mapping
  cone.

## Main results

* {forward}`HomologicalComplex.homotopyCofiber.δ_coneShortComplex_eq`: the connecting map of the
  short exact sequence
  $`G \longrightarrow \operatorname{cone}(\varphi) \longrightarrow \operatorname{cone}(F \longrightarrow 0)`
  is $`\operatorname{homologyMap}(\varphi)`.
* {forward}`HomologicalComplex.homotopyCofiber.homologyπ_homologyδ`: the connecting map sends the
  class of a cycle $`(x, y)` of the cone to the class of $`x`.
* {forward}`HomologicalComplex.homotopyCofiber.exact_homologyMap_homologyMap_inr`,
  {forward}`HomologicalComplex.homotopyCofiber.exact_homologyMap_inr_homologyδ`,
  {forward}`HomologicalComplex.homotopyCofiber.exact_homologyδ_homologyMap`: exactness of the
  homology sequence of a mapping cone at $`H_i(G)`, at $`H_i(\operatorname{cone}(\varphi))` and at
  $`H_j(F)`.
* {forward}`HomologicalComplex.homotopyCofiber.epi_homologyMap_inr`: in a degree with no successor,
  such as degree $`0` of a chain complex,
  $`H_i(G) \longrightarrow H_i(\operatorname{cone}(\varphi))` is onto.
* {forward}`HomologicalComplex.homotopyCofiber.mono_homologyMap_of_isZero`,
  {forward}`HomologicalComplex.homotopyCofiber.epi_homologyMap_of_isZero`,
  {forward}`HomologicalComplex.homotopyCofiber.isZero_homology_of_epi_of_mono`: vanishing of the
  homology of the cone against injectivity and surjectivity of
  $`\operatorname{homologyMap}(\varphi)`.

## References

* C. A. Weibel, _An introduction to homological algebra_, Section 1.5.
-/

public section

open CategoryTheory Category Limits ZeroObject

namespace HomologicalComplex.homotopyCofiber

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} [DecidableRel c.Rel]

/-- The {lean}`F`-component $`\operatorname{fstX}(x)` of a cycle $`x` of the mapping cone of
$`\varphi : F \longrightarrow G` in degree {lean}`i`, read in degree {lean}`j` for
{lean}`c.Rel i j`, is a cycle of {lean}`F`. -/
@[reassoc (attr := simp)]
lemma iCycles_fstX_d {F G : HomologicalComplex C c} (φ : F ⟶ G) (i j k : ι) (hij : c.Rel i j) :
    (homotopyCofiber φ).iCycles i ≫ fstX φ i j hij ≫ F.d j k = 0 := by
  by_cases hjk : c.Rel j k
  · have h := (homotopyCofiber φ).iCycles_d i j =≫ fstX φ j k hjk
    simpa [d_fstX φ i j k hij hjk] using h
  · simp [F.shape _ _ hjk]

/-! ### The homology of the cone of $`F \longrightarrow 0` -/

section Zero

variable (F : HomologicalComplex C c) (hc : ∀ j, ∃ i, c.Rel i j)

/-- In the mapping cone of $`F \longrightarrow 0`, the term in degree {lean}`i` is the term of
{lean}`F` in degree {lean}`j`, for {lean}`c.Rel i j`, through the projection {name}`fstX` and the
inclusion {name}`inlX`. -/
noncomputable def zeroXIso (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).X i ≅ F.X j where
  hom := fstX (0 : F ⟶ 0) i j hij
  inv := inlX (0 : F ⟶ 0) j i hij
  hom_inv_id := fstX_inlX_zero (F := F) i j hij
  inv_hom_id := inlX_fstX _ _ _ hij

@[simp]
lemma zeroXIso_hom (i j : ι) (hij : c.Rel i j) :
    (zeroXIso F i j hij).hom = fstX (0 : F ⟶ 0) i j hij := (rfl)

@[simp]
lemma zeroXIso_inv (i j : ι) (hij : c.Rel i j) :
    (zeroXIso F i j hij).inv = inlX (0 : F ⟶ 0) j i hij := (rfl)

/-- In a degree {lean}`i` with no successor, such as degree $`0` of a chain complex, the term of the
cone of $`F \longrightarrow 0` vanishes. -/
lemma isZero_X_zero_of_not_rel (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    IsZero ((homotopyCofiber (0 : F ⟶ 0)).X i) :=
  isZero_X (0 : F ⟶ 0) i ((eval C c i).map_isZero (Limits.isZero_zero _))
    fun _ hij => absurd (c.next_eq' hij ▸ hij) hi

/-- The morphism from the short complex of the mapping cone of $`F \longrightarrow 0` in degree
{lean}`i` to that of {lean}`F` in degree {lean}`j`, for {lean}`c.Rel i j`, given by the negative of
{name}`fstX`, {name}`fstX` and the negative of {name}`fstX`, written through the isomorphisms
{name}`zeroXIso`. -/
private noncomputable def zeroScHom (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).sc' (c.prev i) i j ⟶ F.sc' i j (c.next j) where
  τ₁ := -(zeroXIso F (c.prev i) i (c.rel_prev_of_forall_exists_rel hc i)).hom
  τ₂ := (zeroXIso F i j hij).hom
  τ₃ := if hj : c.Rel j (c.next j) then -(zeroXIso F j (c.next j) hj).hom else 0
  comm₁₂ := by
    simp [d_fstX (0 : F ⟶ 0) _ _ _ (c.rel_prev_of_forall_exists_rel hc i) hij]
  comm₂₃ := by
    split_ifs with hj
    · simp [d_fstX (0 : F ⟶ 0) _ _ _ hij hj]
    · simp [F.shape _ _ hj]

private lemma isIso_homologyMap_zeroScHom (i j : ι) (hij : c.Rel i j) :
    IsIso (ShortComplex.homologyMap (zeroScHom F hc i j hij)) := by
  refine ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' _ ?_ ?_ ?_ <;>
    dsimp only [zeroScHom]
  · infer_instance
  · infer_instance
  · split_ifs with hj
    · infer_instance
    · exact ⟨fun _ _ _ => (isZero_X_zero_of_not_rel F j hj).eq_of_tgt _ _⟩

/-- *The homology of the cone of $`F \longrightarrow 0`.* In degree {lean}`i`, it is the homology of
{lean}`F` in degree {lean}`j`, for {lean}`c.Rel i j`: the cone of $`F \longrightarrow 0` is
{lean}`F` shifted by one degree, with negated differential. -/
noncomputable def homologyZeroIso (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).homology i ≅ F.homology j :=
  (homotopyCofiber (0 : F ⟶ 0)).homologyIsoSc' (c.prev i) i j rfl (c.next_eq' hij) ≪≫
    @asIso _ _ _ _ (ShortComplex.homologyMap (zeroScHom F hc i j hij))
      (isIso_homologyMap_zeroScHom F hc i j hij) ≪≫
    (F.homologyIsoSc' i j (c.next j) (c.prev_eq' hij) rfl).symm

/-- The isomorphism {name}`homologyZeroIso` sends the class of a cycle $`x` of the cone of
$`F \longrightarrow 0` in degree {lean}`i` to the class of the cycle $`\operatorname{fstX}(x)` of
{lean}`F` in degree {lean}`j`. -/
@[reassoc]
lemma homologyπ_homologyZeroIso_hom (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).homologyπ i ≫ (homologyZeroIso F hc i j hij).hom =
      F.liftCycles ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫ fstX (0 : F ⟶ 0) i j hij)
        (c.next j) rfl (by simp) ≫ F.homologyπ j := by
  rw [← cancel_mono (F.homologyIsoSc' i j (c.next j) (c.prev_eq' hij) rfl).hom]
  simp only [homologyZeroIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, assoc,
    Iso.inv_hom_id, comp_id, π_homologyIsoSc'_hom_assoc, π_homologyIsoSc'_hom,
    ShortComplex.homologyπ_naturality]
  rw [← assoc, ← assoc]
  congr 1
  rw [← cancel_mono (F.sc' i j (c.next j)).iCycles]
  simp [zeroScHom]

end Zero

/-! ### The homology sequence of a mapping cone -/

section Cone

variable {F G : HomologicalComplex C c} (φ : F ⟶ G) (hc : ∀ j, ∃ i, c.Rel i j)

/-- *The connecting map of a mapping cone.* The connecting map of the short exact sequence
$`G \longrightarrow \operatorname{cone}(\varphi) \longrightarrow \operatorname{cone}(F \longrightarrow 0)`,
under the identification of the homology of the cone of $`F \longrightarrow 0` in degree {lean}`i`
with the homology of {lean}`F` in degree {lean}`j`, is {lean}`homologyMap φ`. -/
theorem δ_coneShortComplex_eq (i j : ι) (hij : c.Rel i j) :
    (coneShortComplex_shortExact φ hc).δ i j hij =
      (homologyZeroIso F hc i j hij).hom ≫ homologyMap φ j := by
  rw [← cancel_epi ((homotopyCofiber (0 : F ⟶ 0)).homologyπ i),
    homologyπ_homologyZeroIso_hom_assoc, homologyπ_naturality, liftCycles_comp_cyclesMap_assoc]
  -- Lift a cycle `x` of the cone of `F ⟶ 0` to the cone of `φ` by `inlX`: its boundary there is
  -- the image of the cycle `φ x` of `G`.
  have h := (coneShortComplex_shortExact φ hc).δ_eq i j hij
    ((homotopyCofiber (0 : F ⟶ 0)).iCycles i) ((homotopyCofiber (0 : F ⟶ 0)).iCycles_d i j)
    ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫ fstX (0 : F ⟶ 0) i j hij ≫ inlX φ j i hij)
    (by
      simpa using ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫=
        fstX_inlX_zero (F := F) i j hij).trans (comp_id _))
    ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫ fstX (0 : F ⟶ 0) i j hij ≫ φ.f j)
    (by
      by_cases hj : c.Rel j (c.next j)
      · simp [inlX_d φ i j _ hij hj, iCycles_fstX_d_assoc]
      · simp [inlX_d' φ i j hij hj])
    (c.next j) rfl
  have hK : (homotopyCofiber (0 : F ⟶ 0)).liftCycles ((homotopyCofiber (0 : F ⟶ 0)).iCycles i) j
      (c.next_eq' hij) ((homotopyCofiber (0 : F ⟶ 0)).iCycles_d i j) = 𝟙 _ := by
    rw [← cancel_mono ((homotopyCofiber (0 : F ⟶ 0)).iCycles i)]
    simp
  dsimp only at h
  rw [hK, id_comp] at h
  simpa using h

/-- *The connecting map of the homology sequence of a mapping cone*,
$`H_i(\operatorname{cone}(\varphi)) \longrightarrow H_j(F)` for {lean}`c.Rel i j`. On the class of a
cycle $`(x, y)` of the cone, $`x` in {lean}`F` and $`y` in {lean}`G`, it is the class of the cycle
$`x` of {lean}`F`. -/
noncomputable def homologyδ (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber φ).homology i ⟶ F.homology j :=
  homologyMap (coneShortComplex φ hc).g i ≫ (homologyZeroIso F hc i j hij).hom

/-- The connecting map {name}`homologyδ` sends the class of a cycle $`(x, y)` of the cone of
{lean}`φ` in degree {lean}`i`, $`x` in {lean}`F` and $`y` in {lean}`G`, to the class of the cycle
$`x` of {lean}`F` in degree {lean}`j`. -/
@[reassoc]
lemma homologyπ_homologyδ (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber φ).homologyπ i ≫ homologyδ φ hc i j hij =
      F.liftCycles ((homotopyCofiber φ).iCycles i ≫ fstX φ i j hij) (c.next j) rfl (by simp) ≫
        F.homologyπ j := by
  rw [homologyδ, homologyπ_naturality_assoc, homologyπ_homologyZeroIso_hom, comp_liftCycles_assoc]
  congr 2
  simp

include hc in
@[reassoc (attr := simp)]
lemma homologyMap_comp_homologyMap_inr (j : ι) :
    homologyMap φ j ≫ homologyMap (inr φ) j = 0 := by
  rw [← homologyMap_comp, (inrCompHomotopy φ hc).homologyMap_eq, homologyMap_zero]

@[reassoc (attr := simp)]
lemma homologyMap_inr_comp_homologyδ (i j : ι) (hij : c.Rel i j) :
    homologyMap (inr φ) i ≫ homologyδ φ hc i j hij = 0 := by
  rw [homologyδ, ← assoc, ← homologyMap_comp]
  simp

@[reassoc (attr := simp)]
lemma homologyδ_comp_homologyMap (i j : ι) (hij : c.Rel i j) :
    homologyδ φ hc i j hij ≫ homologyMap φ j = 0 := by
  rw [homologyδ, assoc, ← δ_coneShortComplex_eq]
  exact (coneShortComplex_shortExact φ hc).comp_δ i j hij

/-- Exactness of $`H_j(F) \longrightarrow H_j(G) \longrightarrow H_j(\operatorname{cone}(\varphi))`.
-/
theorem exact_homologyMap_homologyMap_inr (j : ι) :
    (ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ hc j)).Exact := by
  obtain ⟨i, hij⟩ := hc j
  have hS := coneShortComplex_shortExact φ hc
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk _ _ (hS.δ_comp i j hij))
    (S₂ := ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ hc j))
    { τ₁ := (homologyZeroIso F hc i j hij).hom
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [δ_coneShortComplex_eq] }).1 (hS.homology_exact₁ i j hij)

/-- Exactness of $`H_i(G) \longrightarrow H_i(\operatorname{cone}(\varphi)) \longrightarrow H_j(F)`,
for {lean}`c.Rel i j`. -/
theorem exact_homologyMap_inr_homologyδ (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (homologyMap_inr_comp_homologyδ φ hc i j hij)).Exact := by
  have hS := coneShortComplex_shortExact φ hc
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk (homologyMap (inr φ) i) (homologyMap (coneShortComplex φ hc).g i)
      (by rw [← homologyMap_comp, (coneShortComplex φ hc).zero, homologyMap_zero]))
    (S₂ := ShortComplex.mk _ _ (homologyMap_inr_comp_homologyδ φ hc i j hij))
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := (homologyZeroIso F hc i j hij).hom
      comm₂₃ := by simp [homologyδ] }).1 (hS.homology_exact₂ i)

/-- Exactness of $`H_i(\operatorname{cone}(\varphi)) \longrightarrow H_j(F) \longrightarrow H_j(G)`,
for {lean}`c.Rel i j`. -/
theorem exact_homologyδ_homologyMap (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (homologyδ_comp_homologyMap φ hc i j hij)).Exact := by
  have hS := coneShortComplex_shortExact φ hc
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk _ _ (hS.comp_δ i j hij))
    (S₂ := ShortComplex.mk _ _ (homologyδ_comp_homologyMap φ hc i j hij))
    { τ₁ := 𝟙 _
      τ₂ := (homologyZeroIso F hc i j hij).hom
      τ₃ := 𝟙 _
      comm₁₂ := by simp [homologyδ]
      comm₂₃ := by simp [δ_coneShortComplex_eq] }).1 (hS.homology_exact₃ i j hij)

include hc in
/-- In a degree {lean}`i` with no successor, such as degree $`0` of a chain complex, the map
$`H_i(G) \longrightarrow H_i(\operatorname{cone}(\varphi))` is onto. -/
theorem epi_homologyMap_inr (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    Epi (homologyMap (inr φ) i) := by
  have hz : IsZero ((homotopyCofiber (0 : F ⟶ 0)).homology i) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_X_zero_of_not_rel F i hi)
  exact ((coneShortComplex_shortExact φ hc).homology_exact₂ i).epi_f (hz.eq_of_tgt _ _)

include hc in
/-- If the homology of the cone of {lean}`φ` vanishes in degree {lean}`j`, then
{lean}`homologyMap φ j` is onto. -/
theorem epi_homologyMap_of_isZero (j : ι) (h : IsZero ((homotopyCofiber φ).homology j)) :
    Epi (homologyMap φ j) :=
  (exact_homologyMap_homologyMap_inr φ hc j).epi_f (h.eq_of_tgt _ _)

include hc in
/-- If the homology of the cone of {lean}`φ` vanishes in degree {lean}`i`, then
{lean}`homologyMap φ j` is injective, for {lean}`c.Rel i j`. -/
theorem mono_homologyMap_of_isZero (i j : ι) (hij : c.Rel i j)
    (h : IsZero ((homotopyCofiber φ).homology i)) : Mono (homologyMap φ j) :=
  (exact_homologyδ_homologyMap φ hc i j hij).mono_g (h.eq_of_src _ _)

include hc in
/-- If {lean}`homologyMap φ i` is onto, then
$`H_i(G) \longrightarrow H_i(\operatorname{cone}(\varphi))` is zero. -/
lemma homologyMap_inr_eq_zero_of_epi (i : ι) [Epi (homologyMap φ i)] :
    homologyMap (inr φ) i = 0 := by
  rw [← cancel_epi (homologyMap φ i)]
  simp [homologyMap_comp_homologyMap_inr φ hc]

include hc in
/-- If {lean}`homologyMap φ i` is onto and {lean}`homologyMap φ j` is injective, for
{lean}`c.Rel i j`, then the homology of the cone of {lean}`φ` vanishes in degree {lean}`i`. -/
theorem isZero_homology_of_epi_of_mono (i j : ι) (hij : c.Rel i j) [Epi (homologyMap φ i)]
    [Mono (homologyMap φ j)] : IsZero ((homotopyCofiber φ).homology i) :=
  (exact_homologyMap_inr_homologyδ φ hc i j hij).isZero_X₂
    (homologyMap_inr_eq_zero_of_epi φ hc i)
    (by rw [← cancel_mono (homologyMap φ j)]; simp)

include hc in
/-- In a degree {lean}`i` with no successor, such as degree $`0` of a chain complex, the homology of
the cone of {lean}`φ` vanishes when {lean}`homologyMap φ i` is onto. -/
theorem isZero_homology_of_epi (i : ι) (hi : ¬ c.Rel i (c.next i)) [Epi (homologyMap φ i)] :
    IsZero ((homotopyCofiber φ).homology i) := by
  have := epi_homologyMap_inr φ hc i hi
  exact IsZero.of_epi_eq_zero _ (homologyMap_inr_eq_zero_of_epi φ hc i)

end Cone

end HomologicalComplex.homotopyCofiber
