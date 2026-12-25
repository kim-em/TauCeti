/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.KnotTheory.Grid.Filtered.Complex
public import TauCeti.LowDimTopology.Heegaard.Grid.Grading
public import TauCeti.LowDimTopology.Heegaard.Grid.Minus.Grading
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The filtered complex of the Heegaard diagram of a grid diagram

Let $`G` be an $`n \times n` grid diagram and $`H` its multi-pointed genus-one Heegaard diagram
({name}`TauCeti.GridDiagram.heegaardRegionSystem`), with the $`n` markings $`O` as $`w`-basepoints
and the $`n` markings $`X` as $`z`-basepoints. Setting the variables of the $`X`-markings to $`1` in
its full differential gives the filtered grid differential, which counts every empty rectangle,
through the $`X`-markings too
({name}`TauCeti.GridDiagram.aevalFullDifferential_sumElim_X_one_comp_domLCongr`).

This file identifies that specialization with the full complex of the Heegaard diagram $`H_O`
obtained from $`H` by forgetting the $`X`-markings, and its gradings and filtration with those of
the filtered grid complex, as chain complexes and on homology.

* *Forgetting the $`X`-markings.* Setting a variable to $`1` forgets its basepoint
  ({name}`TauCeti.HeegaardRegionSystem.aevalFullDifferential_sumElim_X_one`), so the filtered grid
  differential is the full differential of $`H_O`, with one variable $`V_c` for each $`O`-marking
  ({forward}`TauCeti.GridDiagram.fullDifferential_withBasepoints_comp_domLCongr`), and it squares to
  zero.
* *The Maslov grading.* The $`O`-Maslov grading $`M_O` is a Maslov grading of $`H_O`
  ({name}`TauCeti.GridDiagram.isMaslovGrading_maslovO`), so $`H_O` has a Maslov-graded full complex
  ({name}`TauCeti.HeegaardRegionSystem.fullGradedComplex`), in which $`V^e \cdot x` has degree
  $`M_O(x) - 2 |e|`. It is isomorphic to the Maslov-graded filtered grid complex
  {name}`TauCeti.GridDiagram.gradedFilteredComplex`
  ({forward}`TauCeti.GridDiagram.fullGradedComplexIsoGradedFilteredComplex`).
* *The Alexander filtration.* For a grid diagram with an odd number of components, the full
  differential of $`H_O` preserves each level $`F_a` of the Alexander filtration
  ({name}`TauCeti.OddComponentGridDiagram.minusChainAlexanderFiltration`), which therefore cuts out
  a subcomplex of the Maslov-graded full complex
  ({forward}`TauCeti.OddComponentGridDiagram.heegaardAlexanderFiltrationComplex`). It is isomorphic
  to the level $`a` of the filtered grid complex,
  {name}`TauCeti.OddComponentGridDiagram.alexanderFiltrationComplex`
  ({forward}`TauCeti.OddComponentGridDiagram.heegaardAlexanderFiltrationComplexIso`), and these
  isomorphisms commute with the inclusions of the levels in each other and in the whole complex, so
  also with the maps they induce on homology. So the Maslov-graded, Alexander-filtered complex of
  $`H_O` is the filtered grid complex, and the homology of each level, with the maps induced by the
  inclusions, is that of the corresponding level of the filtered grid complex.

The comparison is combinatorial: the full differential counts domains, and that each empty
rectangle carries exactly one holomorphic disk modulo translation is analytic and is not
formalized here.

## Main results

In the namespace {name}`TauCeti.GridDiagram`:

* {forward (full := TauCeti.GridDiagram.fullDifferential_withBasepoints_comp_domLCongr)}`fullDifferential_withBasepoints_comp_domLCongr`:
  the filtered grid differential is the full differential of the Heegaard diagram pointed at the
  $`O`-markings.
* {forward (full := TauCeti.GridDiagram.fullGradedComplexIsoGradedFilteredComplex)}`fullGradedComplexIsoGradedFilteredComplex`:
  the Maslov-graded full complex of that diagram is the Maslov-graded filtered grid complex.

In the namespace {name}`TauCeti.OddComponentGridDiagram`:

* {forward (full := TauCeti.OddComponentGridDiagram.heegaardAlexanderFiltrationComplexIso)}`heegaardAlexanderFiltrationComplexIso`:
  the level $`a` of the Alexander filtration of that complex is the level $`a` of the filtered grid
  complex.
* {forward (full := TauCeti.OddComponentGridDiagram.fullGradedSubcomplexMap_comp_heegaardAlexanderFiltrationComplexIso_hom)}`fullGradedSubcomplexMap_comp_heegaardAlexanderFiltrationComplexIso_hom`
  and
  {forward (full := TauCeti.OddComponentGridDiagram.fullGradedSubcomplexι_comp_fullGradedComplexIsoGradedFilteredComplex_hom)}`fullGradedSubcomplexι_comp_fullGradedComplexIsoGradedFilteredComplex_hom`:
  these isomorphisms commute with the inclusions of the levels in each other and in the whole
  complex.
* {forward (full := TauCeti.OddComponentGridDiagram.homologyMap_heegaardAlexanderFiltrationComplexIso_hom_naturality)}`homologyMap_heegaardAlexanderFiltrationComplexIso_hom_naturality`
  and
  {forward (full := TauCeti.OddComponentGridDiagram.homologyMap_fullGradedComplexIsoGradedFilteredComplex_hom_naturality)}`homologyMap_fullGradedComplexIsoGradedFilteredComplex_hom_naturality`:
  the same on homology.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, _A combinatorial description of knot Floer homology_,
  Ann. of Math. *169* (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2,
  where the filtered knot Floer complex of the Heegaard diagram of a grid diagram, with its Maslov
  grading and Alexander filtration, is identified with the grid complex.
* P. Ozsváth, A. Stipsicz and Z. Szabó, _Grid Homology for Knots and Links_, Mathematical Surveys
  and Monographs *208*, AMS, 2015, Chapter 13, for the filtered grid complex.
-/

public section

open CategoryTheory

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} [NeZero n] (G : GridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over `𝔽₂[V]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G)

/-- The Heegaard diagram of the grid diagram pointed at its `O`-markings alone. -/
local notation "H_O" =>
  HeegaardRegionSystem.withBasepoints (heegaardRegionSystem G)
    fun c => HeegaardRegionSystem.basepoint (heegaardRegionSystem G) (Sum.inl c)

/-- The `O`-Maslov grading of the generators of the Heegaard diagram. -/
local notation "grO" => fun g => maslovO G (Equiv.symm (gridStateEquivGenerator G) g)

/-! ### The full differential of the diagram pointed at the {name}`O`-markings -/

/-- *The filtered grid differential is the full differential of the Heegaard diagram pointed at the
{name}`O`-markings.* Under the identification of grid states with generators, the full differential
of the Heegaard diagram of a grid diagram with its {name}`X`-markings forgotten, with one variable
for each {name}`O`-marking, is the filtered grid differential, which counts every empty rectangle.
-/
theorem fullDifferential_withBasepoints_comp_domLCongr :
    (H_O).fullDifferential 1 ∘ₗ (ι).toLinearMap = (ι).toLinearMap ∘ₗ G.filteredDifferential 𝔽 := by
  rw [← HeegaardRegionSystem.aevalFullDifferential_sumElim_X_one]
  exact G.aevalFullDifferential_sumElim_X_one_comp_domLCongr

/-- The full differential of the Heegaard diagram pointed at the {name}`O`-markings, applied to the
chain of generators of a chain of grid states {lean}`c`, is the chain of generators of the filtered
grid differential of {lean}`c`. -/
theorem fullDifferential_withBasepoints_domLCongr (c : GridChainMinus 𝔽 n) :
    (H_O).fullDifferential 1 (ι c) = ι (G.filteredDifferential 𝔽 c) :=
  LinearMap.congr_fun G.fullDifferential_withBasepoints_comp_domLCongr c

/-- *The full differential of the Heegaard diagram pointed at the {name}`O`-markings squares to
zero*, by the filtered grid complex
({name}`TauCeti.GridDiagram.filteredDifferential_comp_self_eq_zero`). -/
theorem fullDifferential_withBasepoints_comp_self_eq_zero :
    (H_O).fullDifferential 1 ∘ₗ (H_O).fullDifferential 1 = 0 := by
  rw [← HeegaardRegionSystem.aevalFullDifferential_sumElim_X_one]
  exact G.aevalFullDifferential_sumElim_X_one_comp_self_eq_zero

/-! ### The Maslov-graded complex -/

/-- The chain of generators of a chain of grid states has degree {lean}`m` for the {name}`O`-Maslov
grading of the Heegaard diagram exactly when the chain of grid states is Maslov-homogeneous of
degree {lean}`m`. -/
theorem domLCongr_mem_fullGradedPiece_iff {m : ℤ} {c : GridChainMinus 𝔽 n} :
    ι c ∈ (H_O).fullGradedPiece 𝔽 grO (m : ℚ) ↔ c ∈ G.maslovChainMinusPiece 𝔽 m := by
  rw [HeegaardRegionSystem.mem_fullGradedPiece_iff,
    mem_maslovChainMinusPiece_iff_forall_mem_support]
  simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    G.gridStateEquivGenerator.forall_congr_left, maslovO_eq_intCast,
    MvPolynomial.mem_support_iff]
  refine forall_congr' fun x => forall_congr' fun e => imp_congr_right fun _ => ?_
  norm_cast

/-- The identification of grid states with generators carries the Maslov-homogeneous chains of
degree {lean}`m` onto the piece of degree {lean}`m` of the full complex of the Heegaard diagram
pointed at the {name}`O`-markings. -/
theorem map_domLCongr_maslovChainMinusPiece (m : ℤ) :
    (G.maslovChainMinusPiece 𝔽 m).map ((ι).restrictScalars 𝔽).toLinearMap =
      (H_O).fullGradedPiece 𝔽 grO (m : ℚ) := by
  ext c
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [Submodule.mem_map_equiv, ← G.domLCongr_mem_fullGradedPiece_iff]
  simp

/-- The *degree-{lean}`m` identification*: the Maslov-homogeneous chains of grid states of degree
{lean}`m` are the chains of degree {lean}`m` of the full complex of the Heegaard diagram pointed at
the {name}`O`-markings. -/
noncomputable def maslovChainMinusPieceEquivFullGradedPiece (m : ℤ) :
    G.maslovChainMinusPiece 𝔽 m ≃ₗ[𝔽] (H_O).fullGradedPiece 𝔽 grO (m : ℚ) :=
  ((ι).restrictScalars 𝔽).ofSubmodules _ _ (G.map_domLCongr_maslovChainMinusPiece m)

/-- The degree-{lean}`m` identification sends a chain of grid states to its chain of generators. -/
@[simp]
theorem coe_maslovChainMinusPieceEquivFullGradedPiece_apply (m : ℤ)
    (c : G.maslovChainMinusPiece 𝔽 m) :
    (G.maslovChainMinusPieceEquivFullGradedPiece m c : (H_O).Generator →₀ A) = ι c :=
  (rfl)

/-- The inverse degree-{lean}`m` identification sends a chain of generators to its chain of grid
states. -/
@[simp]
theorem coe_maslovChainMinusPieceEquivFullGradedPiece_symm_apply (m : ℤ)
    (c : (H_O).fullGradedPiece 𝔽 grO (m : ℚ)) :
    ((G.maslovChainMinusPieceEquivFullGradedPiece m).symm c : GridChainMinus 𝔽 n) = (ι).symm c :=
  (rfl)

/-- *The Maslov-graded complex of the Heegaard diagram of a grid diagram is the filtered grid
complex.* The Maslov-graded full complex of the Heegaard diagram of a grid diagram pointed at its
{name}`O`-markings, graded by the {name}`O`-Maslov grading, is isomorphic to the Maslov-graded
filtered grid complex, which counts every empty rectangle, by the identification of grid states with
generators. -/
noncomputable def fullGradedComplexIsoGradedFilteredComplex :
    HeegaardRegionSystem.fullGradedComplex G.isMaslovGrading_maslovO
        G.fullDifferential_withBasepoints_comp_self_eq_zero ≅
      G.gradedFilteredComplex 𝔽 :=
  HeegaardRegionSystem.fullGradedComplexIsoOfLinearEquiv _ _ (G.gradedFilteredComplex_X 𝔽)
    (G.gradedFilteredComplex_d 𝔽) (fun m => (G.maslovChainMinusPieceEquivFullGradedPiece m).symm)
    fun m ⟨c, _⟩ => Subtype.ext <| by
      -- Both routes send a chain of generators to the filtered differential of its grid states.
      obtain ⟨c, rfl⟩ := (ι).surjective c
      simp only [coe_maslovChainMinusPieceEquivFullGradedPiece_symm_apply,
        coe_gradedFilteredDifferential, HeegaardRegionSystem.coe_fullGradedDifferential,
        fullDifferential_withBasepoints_domLCongr, LinearEquiv.symm_apply_apply]

/-- The isomorphism of the Maslov-graded complex of the Heegaard diagram with the filtered grid
complex is, in degree {lean}`m`, the inverse degree-{lean}`m` identification. -/
@[simp]
theorem fullGradedComplexIsoGradedFilteredComplex_hom_f (m : ℤ) :
    G.fullGradedComplexIsoGradedFilteredComplex.hom.f m =
      eqToHom (HeegaardRegionSystem.fullGradedComplex_X G.isMaslovGrading_maslovO
          G.fullDifferential_withBasepoints_comp_self_eq_zero m) ≫
        ModuleCat.ofHom (G.maslovChainMinusPieceEquivFullGradedPiece m).symm.toLinearMap ≫
          eqToHom (G.gradedFilteredComplex_X 𝔽 m).symm :=
  HeegaardRegionSystem.fullGradedComplexIsoOfLinearEquiv_hom_f _ _ _ _ _ _ m

/-- The inverse isomorphism of the filtered grid complex with the Maslov-graded complex of the
Heegaard diagram is, in degree {lean}`m`, the degree-{lean}`m` identification. -/
@[simp]
theorem fullGradedComplexIsoGradedFilteredComplex_inv_f (m : ℤ) :
    G.fullGradedComplexIsoGradedFilteredComplex.inv.f m =
      eqToHom (G.gradedFilteredComplex_X 𝔽 m) ≫
        ModuleCat.ofHom (G.maslovChainMinusPieceEquivFullGradedPiece m).toLinearMap ≫
          eqToHom (HeegaardRegionSystem.fullGradedComplex_X G.isMaslovGrading_maslovO
            G.fullDifferential_withBasepoints_comp_self_eq_zero m).symm :=
  HeegaardRegionSystem.fullGradedComplexIsoOfLinearEquiv_inv_f _ _ _ _ _ _ m

end GridDiagram

namespace OddComponentGridDiagram

open GridDiagram

variable {n : ℕ} [NeZero n] (G : OddComponentGridDiagram n)

local notation "𝔽" => ZMod 2

local notation "A" => MvPolynomial (Fin n) (ZMod 2)

/-- The identification of chains of grid states with chains of generators, over `𝔽₂[V]`. -/
local notation "ι" => Finsupp.domLCongr (M := A) (R := A) (gridStateEquivGenerator G.val)

/-- The Heegaard diagram of the grid diagram pointed at its `O`-markings alone. -/
local notation "H_O" =>
  HeegaardRegionSystem.withBasepoints (heegaardRegionSystem G.val)
    fun c => HeegaardRegionSystem.basepoint (heegaardRegionSystem G.val) (Sum.inl c)

/-- The `O`-Maslov grading of the generators of the Heegaard diagram. -/
local notation "grO" => fun g => maslovO G.val (Equiv.symm (gridStateEquivGenerator G.val) g)

/-! ### The Alexander filtration -/

/-- *The full differential of the Heegaard diagram pointed at the {name}`O`-markings preserves the
Alexander filtration*: it maps each level $`F_a` into itself. -/
theorem fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration (a : ℤ) :
    ∀ c ∈ (G.minusChainAlexanderFiltration a).restrictScalars 𝔽,
      (H_O).fullDifferential 1 c ∈ (G.minusChainAlexanderFiltration a).restrictScalars 𝔽 := by
  intro c hc
  rw [← HeegaardRegionSystem.aevalFullDifferential_sumElim_X_one]
  exact G.aevalFullDifferential_mem_minusChainAlexanderFiltration hc

/-- The *level {lean}`a` of the filtered Maslov-graded complex* of the Heegaard diagram of a grid
diagram pointed at its {name}`O`-markings: the subcomplex of its Maslov-graded full complex cut out
by the level $`F_a` of the Alexander filtration. -/
noncomputable abbrev heegaardAlexanderFiltrationComplex (a : ℤ) :
    ChainComplex (ModuleCat 𝔽) ℤ :=
  HeegaardRegionSystem.fullGradedSubcomplex G.val.isMaslovGrading_maslovO
    G.val.fullDifferential_withBasepoints_comp_self_eq_zero
    (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration a)

/-- The identification of grid states with generators carries the Maslov-homogeneous chains of
degree {lean}`m` in the level {lean}`a` of the Alexander filtration of the grid complex onto the
chains of degree {lean}`m` in the level {lean}`a` of the Alexander filtration of the Heegaard
diagram. -/
theorem map_domLCongr_alexanderFilteredChainPiece (a m : ℤ) :
    (G.alexanderFilteredChainPiece 𝔽 a m).map ((ι).restrictScalars 𝔽).toLinearMap =
      (H_O).fullGradedPiece 𝔽 grO (m : ℚ) ⊓
        (G.minusChainAlexanderFiltration a).restrictScalars 𝔽 := by
  ext c
  obtain ⟨c, rfl⟩ := (ι).surjective c
  rw [Submodule.mem_map_equiv, Submodule.mem_inf, Submodule.restrictScalars_mem,
    G.val.domLCongr_mem_fullGradedPiece_iff, domLCongr_mem_minusChainAlexanderFiltration_iff]
  simp

/-- The *degree-{lean}`m` identification in the level {lean}`a`* of the Alexander filtrations of the
grid complex and of the Heegaard diagram pointed at the {name}`O`-markings. -/
noncomputable def alexanderFilteredChainPieceEquiv (a m : ℤ) :
    G.alexanderFilteredChainPiece 𝔽 a m ≃ₗ[𝔽]
      ↥((H_O).fullGradedPiece 𝔽 grO (m : ℚ) ⊓
        (G.minusChainAlexanderFiltration a).restrictScalars 𝔽) :=
  ((ι).restrictScalars 𝔽).ofSubmodules _ _ (G.map_domLCongr_alexanderFilteredChainPiece a m)

/-- The identification in the level {lean}`a` sends a chain of grid states to its chain of
generators. -/
@[simp]
theorem coe_alexanderFilteredChainPieceEquiv_apply (a m : ℤ)
    (c : G.alexanderFilteredChainPiece 𝔽 a m) :
    (G.alexanderFilteredChainPieceEquiv a m c : (H_O).Generator →₀ A) = ι c :=
  (rfl)

/-- The inverse identification in the level {lean}`a` sends a chain of generators to its chain of
grid states. -/
@[simp]
theorem coe_alexanderFilteredChainPieceEquiv_symm_apply (a m : ℤ)
    (c : ↥((H_O).fullGradedPiece 𝔽 grO (m : ℚ) ⊓
      (G.minusChainAlexanderFiltration a).restrictScalars 𝔽)) :
    ((G.alexanderFilteredChainPieceEquiv a m).symm c : GridChainMinus 𝔽 n) = (ι).symm c :=
  (rfl)

/-- *The filtration levels of the Heegaard diagram of a grid diagram are those of the filtered grid
complex.* The level {lean}`a` of the Alexander filtration of the Maslov-graded full complex of the
Heegaard diagram of a grid diagram pointed at its {name}`O`-markings is isomorphic to the level
{lean}`a` of the filtered grid complex, by the identification of grid states with generators. -/
noncomputable def heegaardAlexanderFiltrationComplexIso (a : ℤ) :
    G.heegaardAlexanderFiltrationComplex a ≅ G.alexanderFiltrationComplex 𝔽 a :=
  HeegaardRegionSystem.fullGradedSubcomplexIsoOfLinearEquiv _ _
    (G.alexanderFiltrationComplex_X 𝔽 a) (G.alexanderFiltrationComplex_d 𝔽 a) _
    (fun m => (G.alexanderFilteredChainPieceEquiv a m).symm) fun m ⟨c, _⟩ => Subtype.ext <| by
      -- Both routes send a chain of generators to the filtered differential of its grid states.
      obtain ⟨c, rfl⟩ := (ι).surjective c
      simp only [coe_alexanderFilteredChainPieceEquiv_symm_apply,
        coe_alexanderFilteredDifferential,
        HeegaardRegionSystem.coe_fullGradedSubcomplexDifferential,
        fullDifferential_withBasepoints_domLCongr, LinearEquiv.symm_apply_apply]

/-- The isomorphism of the level {lean}`a` of the Heegaard complex with the grid level {lean}`a` is,
in degree {lean}`m`, the inverse identification in the level {lean}`a`. -/
@[simp]
theorem heegaardAlexanderFiltrationComplexIso_hom_f (a m : ℤ) :
    (G.heegaardAlexanderFiltrationComplexIso a).hom.f m =
      eqToHom (HeegaardRegionSystem.fullGradedSubcomplex_X G.val.isMaslovGrading_maslovO
          G.val.fullDifferential_withBasepoints_comp_self_eq_zero
          (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration a) m) ≫
        ModuleCat.ofHom (G.alexanderFilteredChainPieceEquiv a m).symm.toLinearMap ≫
          eqToHom (G.alexanderFiltrationComplex_X 𝔽 a m).symm :=
  HeegaardRegionSystem.fullGradedSubcomplexIsoOfLinearEquiv_hom_f _ _ _ _ _ _ _ m

/-- The inverse isomorphism of the grid level {lean}`a` with the level {lean}`a` of the Heegaard
complex is, in degree {lean}`m`, the identification in the level {lean}`a`. -/
@[simp]
theorem heegaardAlexanderFiltrationComplexIso_inv_f (a m : ℤ) :
    (G.heegaardAlexanderFiltrationComplexIso a).inv.f m =
      eqToHom (G.alexanderFiltrationComplex_X 𝔽 a m) ≫
        ModuleCat.ofHom (G.alexanderFilteredChainPieceEquiv a m).toLinearMap ≫
          eqToHom (HeegaardRegionSystem.fullGradedSubcomplex_X G.val.isMaslovGrading_maslovO
            G.val.fullDifferential_withBasepoints_comp_self_eq_zero
            (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration a) m).symm :=
  HeegaardRegionSystem.fullGradedSubcomplexIsoOfLinearEquiv_inv_f _ _ _ _ _ _ _ m

/-- *The identifications of the levels commute with the inclusions of the levels*: including the
level {lean}`a` of the Heegaard complex in its level $`b \ge a` and identifying it with the grid
level {lean}`b` is identifying it with the grid level {lean}`a` and including that in the grid level
{lean}`b`. -/
@[reassoc]
theorem fullGradedSubcomplexMap_comp_heegaardAlexanderFiltrationComplexIso_hom {a b : ℤ}
    (hab : a ≤ b) :
    HeegaardRegionSystem.fullGradedSubcomplexMap _ _
        (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration a)
        (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration b)
        (Submodule.restrictScalars_mono _ (G.minusChainAlexanderFiltration_mono hab)) ≫
      (G.heegaardAlexanderFiltrationComplexIso b).hom =
    (G.heegaardAlexanderFiltrationComplexIso a).hom ≫
      G.alexanderFiltrationComplexMap 𝔽 hab := by
  ext m : 1
  simp only [HomologicalComplex.comp_f, HeegaardRegionSystem.fullGradedSubcomplexMap_f,
    heegaardAlexanderFiltrationComplexIso_hom_f, alexanderFiltrationComplexMap_f, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
  -- Both routes send a chain of generators to its chain of grid states.
  ext ⟨c, hc⟩ : 3
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion,
    coe_alexanderFilteredChainPieceEquiv_symm_apply]

/-- *The identifications of the levels commute with the inclusions in the whole complex*: including
the level {lean}`a` of the Heegaard complex in the Maslov-graded full complex and identifying that
with the filtered grid complex is identifying the level with the grid level {lean}`a` and including
that in the filtered grid complex. -/
@[reassoc]
theorem fullGradedSubcomplexι_comp_fullGradedComplexIsoGradedFilteredComplex_hom (a : ℤ) :
    HeegaardRegionSystem.fullGradedSubcomplexι _ _
        (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration a) ≫
      G.val.fullGradedComplexIsoGradedFilteredComplex.hom =
    (G.heegaardAlexanderFiltrationComplexIso a).hom ≫ G.alexanderFiltrationComplexι 𝔽 a := by
  ext m : 1
  simp only [HomologicalComplex.comp_f, HeegaardRegionSystem.fullGradedSubcomplexι_f,
    heegaardAlexanderFiltrationComplexIso_hom_f,
    GridDiagram.fullGradedComplexIsoGradedFilteredComplex_hom_f,
    alexanderFiltrationComplexι_f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
  -- Both routes send a chain of generators to its chain of grid states.
  ext ⟨c, hc⟩ : 3
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion,
    coe_alexanderFilteredChainPieceEquiv_symm_apply,
    coe_maslovChainMinusPieceEquivFullGradedPiece_symm_apply]

/-- *On homology, the identifications of the levels commute with the maps induced by the inclusions
of the levels*: the homology of the levels of the Alexander filtration of the Heegaard diagram of a
grid diagram pointed at its {name}`O`-markings, with the maps induced by their inclusions, is that
of the filtered grid complex. -/
theorem homologyMap_heegaardAlexanderFiltrationComplexIso_hom_naturality {a b : ℤ} (hab : a ≤ b)
    (m : ℤ) :
    HomologicalComplex.homologyMap
        (HeegaardRegionSystem.fullGradedSubcomplexMap _ _
          (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration a)
          (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration b)
          (Submodule.restrictScalars_mono _ (G.minusChainAlexanderFiltration_mono hab))) m ≫
      HomologicalComplex.homologyMap (G.heegaardAlexanderFiltrationComplexIso b).hom m =
    HomologicalComplex.homologyMap (G.heegaardAlexanderFiltrationComplexIso a).hom m ≫
      HomologicalComplex.homologyMap (G.alexanderFiltrationComplexMap 𝔽 hab) m := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    fullGradedSubcomplexMap_comp_heegaardAlexanderFiltrationComplexIso_hom]

/-- *On homology, the identifications of the levels commute with the maps induced by the
inclusions in the whole complex*, the Maslov-graded full complex of the Heegaard diagram pointed
at the {name}`O`-markings and the Maslov-graded filtered grid complex. -/
theorem homologyMap_fullGradedComplexIsoGradedFilteredComplex_hom_naturality (a m : ℤ) :
    HomologicalComplex.homologyMap
        (HeegaardRegionSystem.fullGradedSubcomplexι _ _
          (G.fullDifferential_withBasepoints_mem_minusChainAlexanderFiltration a)) m ≫
      HomologicalComplex.homologyMap G.val.fullGradedComplexIsoGradedFilteredComplex.hom m =
    HomologicalComplex.homologyMap (G.heegaardAlexanderFiltrationComplexIso a).hom m ≫
      HomologicalComplex.homologyMap (G.alexanderFiltrationComplexι 𝔽 a) m := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    fullGradedSubcomplexι_comp_fullGradedComplexIsoGradedFilteredComplex_hom]

end OddComponentGridDiagram

end TauCeti
