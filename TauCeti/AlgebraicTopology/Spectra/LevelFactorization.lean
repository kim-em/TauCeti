/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.Spectra.Colimits
public import TauCeti.AlgebraicTopology.Spectra.Limits
public import TauCeti.AlgebraicTopology.Spectra.Suspension
public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.LiftingProperties.Over
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import scripts.DocRoles

set_option doc.verso true

/-!
# The level projective weak factorization systems of symmetric spectra

A map of symmetric spectra is a _level fibration_ when its underlying map of simplicial sets in
every level is a Kan fibration, and a _level trivial fibration_ when every level has the right
lifting property against all monomorphisms. The _projective cofibrations_ are the maps with the
left lifting property against the level trivial fibrations.

Both right classes are detected by free cells. Write $`F_n` for the free symmetric spectrum on a
pointed simplicial set in level $`n` and $`K_+` for $`K` with a disjoint basepoint. The functor
$`K \mapsto F_n (K_+)` is left adjoint to the underlying simplicial set of level $`n`, so a map has
the right lifting property against $`F_n (i_+)` exactly when its level $`n` has the right lifting
property against $`i`
({forward (full := TauCeti.SymmetricSpectrum.rlp_freeCells)}`SymmetricSpectrum.rlp_freeCells`).
Taking for $`i` the boundary inclusions $`\partial\Delta[m] \longrightarrow \Delta[m]`, respectively
the horn inclusions $`\Lambda[m, k] \longrightarrow \Delta[m]`, recovers the level trivial
fibrations, respectively the level fibrations. The domains of these free cells are finitely
presentable, since $`F_n (K_+)` is the image of a finite simplicial set under a left adjoint whose
right adjoint preserves filtered colimits, so both families admit the small object argument. This
gives the two weak factorization systems of the level projective model structure of Hovey, Shipley
and Smith:

* projective cofibrations and level trivial fibrations;
* the maps lifting against level fibrations, and level fibrations.

The left classes are retracts of relative cell complexes built from free cells. Every level
trivial fibration is a level fibration and a _level equivalence_, a map whose levels are weak
equivalences of simplicial sets. The converse, and the identification of the second left class
with the projective cofibrations that are level equivalences, rest on the Kan–Quillen model
structure on simplicial sets and are not proved here.

The constructions reuse Mathlib's small object argument by Joël Riou, together with its
transfer of presentability along adjunctions, and follow the corresponding weak factorization
systems on simplicial sets.

## Main definitions

* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.levelwise W`: the maps whose
  underlying levels lie in $`W`.
* {forward_lean (ns := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum.freeCells T`: the free cells
  $`F_n (i_+)` on the maps $`i` of $`T`.
* {forward (full := TauCeti.SymmetricSpectrum.levelFibrations)}`SymmetricSpectrum.levelFibrations`,
  {forward (full := TauCeti.SymmetricSpectrum.levelTrivialFibrations)}`SymmetricSpectrum.levelTrivialFibrations`,
  {forward (full := TauCeti.SymmetricSpectrum.levelEquivalences)}`SymmetricSpectrum.levelEquivalences`
  and
  {forward (full := TauCeti.SymmetricSpectrum.projectiveCofibrations)}`SymmetricSpectrum.projectiveCofibrations`.

## Main statements

* {forward (full := TauCeti.SymmetricSpectrum.rlp_freeCells)}`SymmetricSpectrum.rlp_freeCells`:
  lifting against free cells is detected levelwise.
* {forward (full := TauCeti.SymmetricSpectrum.isWeakFactorizationSystem_projectiveCofibrations)}`SymmetricSpectrum.isWeakFactorizationSystem_projectiveCofibrations`
  and
  {forward (full := TauCeti.SymmetricSpectrum.isWeakFactorizationSystem_levelFibrations)}`SymmetricSpectrum.isWeakFactorizationSystem_levelFibrations`:
  the two weak factorization systems, with functorial factorizations.
* {forward (full := TauCeti.SymmetricSpectrum.levelTrivialFibrations_le_levelFibrations)}`SymmetricSpectrum.levelTrivialFibrations_le_levelFibrations`
  and
  {forward (full := TauCeti.SymmetricSpectrum.levelTrivialFibrations_le_levelEquivalences)}`SymmetricSpectrum.levelTrivialFibrations_le_levelEquivalences`:
  level trivial fibrations are level fibrations and level equivalences.
* {forward (full := TauCeti.SymmetricSpectrum.levelFibrations_terminal_from_iff)}`SymmetricSpectrum.levelFibrations_terminal_from_iff`
  and
  {forward (full := TauCeti.SymmetricSpectrum.levelFibrations_terminal_from)}`SymmetricSpectrum.levelFibrations_terminal_from`:
  $`E \longrightarrow \top` is a level fibration precisely when every level of $`E` is a Kan
  complex.
* {forward (full := TauCeti.SymmetricSpectrum.free_map_mem_projectiveCofibrations)}`SymmetricSpectrum.free_map_mem_projectiveCofibrations`,
  {forward (full := TauCeti.SymmetricSpectrum.free_map_mem_llp_levelFibrations)}`SymmetricSpectrum.free_map_mem_llp_levelFibrations`,
  {forward (full := TauCeti.SymmetricSpectrum.projectiveCofibrations_initial_to_free)}`SymmetricSpectrum.projectiveCofibrations_initial_to_free`,
  and
  {forward (full := TauCeti.SymmetricSpectrum.projectiveCofibrations_initial_to_unit)}`SymmetricSpectrum.projectiveCofibrations_initial_to_unit`:
  free maps on based monomorphisms and anodyne maps, and projective cofibrancy of all free spectra
  $`F_n K` and the sphere spectrum.

## References

* M. Hovey, B. Shipley and J. Smith, _Symmetric spectra_, J. Amer. Math. Soc. 13 (2000),
  Section 5.1.
* M. Hovey, _Model categories_, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 2.1.
-/

public section

open CategoryTheory MonoidalCategory MorphismProperty HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen
open scoped Simplicial

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-- The maps of symmetric spectra whose underlying map of simplicial sets lies in {lean}`W` in every
level. -/
def levelwise (W : MorphismProperty SSet.{0}) : MorphismProperty SymmetricSpectrum :=
  ⨅ n, W.inverseImage (evaluation n ⋙ forgetBasepoint)

@[simp]
lemma levelwise_iff (W : MorphismProperty SSet.{0}) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelwise W f ↔ ∀ n, W ((evaluation n).map f).right := by
  simp [levelwise]

/-- {name}`levelwise` is monotone in the class of maps of simplicial sets. -/
lemma levelwise_monotone : Monotone levelwise :=
  fun _ _ h _ _ f hf ↦ (levelwise_iff _ f).2 fun n ↦ h _ ((levelwise_iff _ f).1 hf n)

instance (W : MorphismProperty SSet.{0}) [W.RespectsIso] : (levelwise W).RespectsIso := by
  rw [levelwise]
  infer_instance

instance (W : MorphismProperty SSet.{0}) [W.IsMultiplicative] :
    (levelwise W).IsMultiplicative := by
  rw [levelwise]
  infer_instance

instance (W : MorphismProperty SSet.{0}) [W.HasTwoOutOfThreeProperty] :
    (levelwise W).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    simp only [levelwise, iInf_iff] at hf hg ⊢
    exact fun n ↦ (W.inverseImage _).comp_mem f g (hf n) (hg n)
  of_postcomp f g hg hfg := by
    simp only [levelwise, iInf_iff] at hg hfg ⊢
    exact fun n ↦ (W.inverseImage _).of_postcomp f g (hg n) (hfg n)
  of_precomp f g hf hfg := by
    simp only [levelwise, iInf_iff] at hf hfg ⊢
    exact fun n ↦ (W.inverseImage _).of_precomp f g (hf n) (hfg n)

instance (W : MorphismProperty SSet.{0}) [W.IsStableUnderRetracts] :
    (levelwise W).IsStableUnderRetracts where
  of_retract h hg := by
    simp only [levelwise, iInf_iff] at hg ⊢
    exact fun n ↦ (W.inverseImage _).of_retract h (hg n)

/-- The free cells $`F_n (i_+) : F_n (A_+) \longrightarrow F_n (B_+)` on the maps
$`i : A \longrightarrow B` of {lean}`T`, in all levels $`n`. -/
def freeCells (T : MorphismProperty SSet.{0}) : MorphismProperty SymmetricSpectrum :=
  ⨆ n, T.strictMap (addBasepoint ⋙ free n)

/-- A map is a free cell on {lean}`T` exactly when it is the image of a map of {lean}`T` under
$`K \mapsto F_n (K_+)` for some level $`n`. -/
lemma freeCells_iff {T : MorphismProperty SSet.{0}} {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    freeCells T f ↔ ∃ n, T.strictMap (addBasepoint ⋙ free n) f := by
  simp only [freeCells, iSup_iff]

/-- The free cell $`F_n (i_+)` on a map {lean}`i` of {lean}`T`. -/
lemma map_mem_freeCells {T : MorphismProperty SSet.{0}} {A B : SSet.{0}} {i : A ⟶ B} (hi : T i)
    (n : ℕ) : freeCells T ((free n).map (addBasepoint.map i)) :=
  (freeCells_iff _).2 ⟨n, ⟨hi⟩⟩

/-- A map has the right lifting property against the free cells on {lean}`T` exactly when the
underlying map of each of its levels has the right lifting property against {lean}`T`. -/
lemma rlp_freeCells (T : MorphismProperty SSet.{0}) : (freeCells T).rlp = levelwise T.rlp := by
  simp only [freeCells, rlp_iSup, levelwise, (freeAddBasepointAdjunction _).rlp_strictMap]

instance (T : MorphismProperty SSet.{0}) [IsSmall.{0} T] : IsSmall.{0} (freeCells T) := by
  dsimp only [freeCells]
  infer_instance

section SmallObject

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

/-- Free cells on maps with finitely presentable domains admit the small object argument with
countable cell attachments. -/
lemma isCardinalForSmallObjectArgument_freeCells (T : MorphismProperty SSet.{0}) [IsSmall.{0} T]
    (hT : ∀ ⦃A B : SSet.{0}⦄ (i : A ⟶ B), T i → IsFinitelyPresentable.{0} A) :
    IsCardinalForSmallObjectArgument (freeCells T) Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{0} A := by
      obtain ⟨n, ⟨hT'⟩⟩ := (freeCells_iff _).1 hi
      have := hT _ hT'
      exact isFinitelyPresentable_free_obj_addBasepoint n _
    infer_instance

/-- Free cells on maps with finitely presentable domains admit the small object argument. -/
lemma hasSmallObjectArgument_freeCells (T : MorphismProperty SSet.{0}) [IsSmall.{0} T]
    (hT : ∀ ⦃A B : SSet.{0}⦄ (i : A ⟶ B), T i → IsFinitelyPresentable.{0} A) :
    HasSmallObjectArgument.{0} (freeCells T) :=
  have := isCardinalForSmallObjectArgument_freeCells T hT
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- The free cells on the boundary inclusions admit the small object argument. -/
instance hasSmallObjectArgument_freeCells_I : HasSmallObjectArgument.{0} (freeCells I.{0}) :=
  hasSmallObjectArgument_freeCells _ (by
    rintro _ _ _ ⟨n⟩
    infer_instance)

/-- The free cells on the horn inclusions admit the small object argument. -/
instance hasSmallObjectArgument_freeCells_J : HasSmallObjectArgument.{0} (freeCells J.{0}) :=
  hasSmallObjectArgument_freeCells _ (by
    intro A B i hi
    simp only [J, iSup_iff] at hi
    obtain ⟨n, ⟨i⟩⟩ := hi
    infer_instance)

end SmallObject

/-- Level fibrations: the maps whose underlying map in every level is a Kan fibration. -/
def levelFibrations : MorphismProperty SymmetricSpectrum :=
  levelwise (fibrations SSet.{0})

/-- Level trivial fibrations: the maps whose underlying map in every level has the right lifting
property against all monomorphisms of simplicial sets. -/
def levelTrivialFibrations : MorphismProperty SymmetricSpectrum :=
  levelwise (monomorphisms SSet.{0}).rlp

/-- Level equivalences: the maps whose underlying map in every level is a weak equivalence of
simplicial sets, that is, its geometric realization is a weak homotopy equivalence. -/
def levelEquivalences : MorphismProperty SymmetricSpectrum :=
  levelwise (weakEquivalences SSet.{0})

/-- Projective cofibrations: the maps with the left lifting property against all level trivial
fibrations. -/
def projectiveCofibrations : MorphismProperty SymmetricSpectrum :=
  levelTrivialFibrations.llp

/-- A map is a projective cofibration exactly when it lifts on the left against all level trivial
fibrations. -/
lemma projectiveCofibrations_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    projectiveCofibrations f ↔ levelTrivialFibrations.llp f :=
  Iff.rfl

/-- A map is a level fibration exactly when its underlying map in every level is a Kan
fibration. -/
@[simp]
lemma levelFibrations_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelFibrations f ↔ ∀ n, Fibration ((evaluation n).map f).right := by
  simp only [levelFibrations, levelwise_iff, HomotopicalAlgebra.fibration_iff]

/-- A map is a level trivial fibration exactly when its underlying map in every level lifts
against all monomorphisms. -/
@[simp]
lemma levelTrivialFibrations_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelTrivialFibrations f ↔ ∀ n, (monomorphisms SSet.{0}).rlp ((evaluation n).map f).right :=
  levelwise_iff _ f

/-- A map is a level equivalence exactly when its underlying map in every level is a weak
equivalence of simplicial sets. -/
@[simp]
lemma levelEquivalences_iff {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    levelEquivalences f ↔ ∀ n, WeakEquivalence ((evaluation n).map f).right := by
  simp only [levelEquivalences, levelwise_iff, HomotopicalAlgebra.weakEquivalence_iff]

/-- The level trivial fibrations are the maps lifting against the free cells on the boundary
inclusions. -/
lemma rlp_freeCells_I : (freeCells I.{0}).rlp = levelTrivialFibrations := by
  rw [rlp_freeCells, levelTrivialFibrations, SSet.rlp_monomorphisms]

/-- The level fibrations are the maps lifting against the free cells on the horn inclusions. -/
lemma rlp_freeCells_J : (freeCells J.{0}).rlp = levelFibrations := by
  rw [rlp_freeCells, levelFibrations, fibrations_eq]

/-- The projective cofibrations are generated by the free cells on the boundary inclusions. -/
lemma llp_rlp_freeCells_I : (freeCells I.{0}).rlp.llp = projectiveCofibrations := by
  rw [rlp_freeCells_I, projectiveCofibrations]

instance : levelFibrations.IsMultiplicative := by
  rw [← rlp_freeCells_J]
  infer_instance

instance : levelFibrations.IsStableUnderRetracts := by
  rw [← rlp_freeCells_J]
  infer_instance

instance : levelFibrations.IsStableUnderBaseChange := by
  rw [← rlp_freeCells_J]
  infer_instance

instance : levelTrivialFibrations.IsMultiplicative := by
  rw [← rlp_freeCells_I]
  infer_instance

instance : levelTrivialFibrations.IsStableUnderRetracts := by
  rw [← rlp_freeCells_I]
  infer_instance

instance : levelTrivialFibrations.IsStableUnderBaseChange := by
  rw [← rlp_freeCells_I]
  infer_instance

instance : levelEquivalences.RespectsIso := by
  rw [levelEquivalences]
  infer_instance

instance : levelEquivalences.IsMultiplicative := by
  rw [levelEquivalences]
  infer_instance

instance : levelEquivalences.HasTwoOutOfThreeProperty := by
  rw [levelEquivalences]
  infer_instance

instance : levelEquivalences.IsStableUnderRetracts := by
  rw [levelEquivalences]
  infer_instance

instance : projectiveCofibrations.IsMultiplicative := by
  rw [projectiveCofibrations]
  infer_instance

instance : projectiveCofibrations.IsStableUnderRetracts := by
  rw [projectiveCofibrations]
  infer_instance

instance : projectiveCofibrations.IsStableUnderCobaseChange := by
  rw [projectiveCofibrations]
  infer_instance

/-- Projective cofibrations are the retracts of relative cell complexes built from free cells on
the boundary inclusions. -/
lemma projectiveCofibrations_eq_retracts_transfiniteCompositions :
    projectiveCofibrations =
      (transfiniteCompositions.{0} (coproducts.{0} (freeCells I.{0})).pushouts).retracts := by
  rw [← llp_rlp_freeCells_I, llp_rlp_of_hasSmallObjectArgument]

/-- The maps lifting against level fibrations are the retracts of relative cell complexes built
from free cells on the horn inclusions. -/
lemma llp_levelFibrations_eq_retracts_transfiniteCompositions :
    levelFibrations.llp =
      (transfiniteCompositions.{0} (coproducts.{0} (freeCells J.{0})).pushouts).retracts := by
  rw [← rlp_freeCells_J, llp_rlp_of_hasSmallObjectArgument]

/-- Every map of symmetric spectra factors functorially as a projective cofibration followed by
a level trivial fibration. -/
instance hasFunctorialFactorization_projectiveCofibrations :
    HasFunctorialFactorization projectiveCofibrations levelTrivialFibrations := by
  rw [← llp_rlp_freeCells_I, ← rlp_freeCells_I]
  infer_instance

/-- Projective cofibrations and level trivial fibrations form a weak factorization system. -/
instance isWeakFactorizationSystem_projectiveCofibrations :
    IsWeakFactorizationSystem projectiveCofibrations levelTrivialFibrations where
  rlp := by rw [← llp_rlp_freeCells_I, rlp_llp_rlp, rlp_freeCells_I]
  llp := rfl

/-- Every map of symmetric spectra factors functorially as a map lifting against all level
fibrations followed by a level fibration. -/
instance hasFunctorialFactorization_levelFibrations :
    HasFunctorialFactorization levelFibrations.llp levelFibrations := by
  rw [← rlp_freeCells_J]
  infer_instance

/-- The maps lifting against level fibrations and the level fibrations form a weak factorization
system. -/
instance isWeakFactorizationSystem_levelFibrations :
    IsWeakFactorizationSystem levelFibrations.llp levelFibrations where
  rlp := by rw [← rlp_freeCells_J, rlp_llp_rlp]
  llp := rfl

/-- Level trivial fibrations are level fibrations. -/
lemma levelTrivialFibrations_le_levelFibrations : levelTrivialFibrations ≤ levelFibrations := by
  rw [levelTrivialFibrations, levelFibrations, fibrations_eq]
  exact levelwise_monotone (antitone_rlp J_le_monomorphisms)

/-- Level trivial fibrations are level equivalences. -/
lemma levelTrivialFibrations_le_levelEquivalences : levelTrivialFibrations ≤ levelEquivalences :=
  levelwise_monotone fun _ _ _ hp ↦
    have := weakEquivalence_of_rlp_monomorphisms hp
    mem_weakEquivalences _

/-- The maps lifting against level fibrations are projective cofibrations. -/
lemma llp_levelFibrations_le_projectiveCofibrations :
    levelFibrations.llp ≤ projectiveCofibrations :=
  antitone_llp levelTrivialFibrations_le_levelFibrations

/-- A symmetric spectrum {lean}`E` has $`E \longrightarrow \top` in {name}`levelFibrations` if and
only if every level $`E_n` is a Kan complex. -/
lemma levelFibrations_terminal_from_iff (E : SymmetricSpectrum) :
    levelFibrations (terminal.from E) ↔
      ∀ n, SSet.KanComplex ((evaluation n).obj E).right := by
  rw [levelFibrations_iff]
  refine forall_congr' fun n ↦ ?_
  have hT := terminalIsTerminal.isTerminalObj (evaluation n ⋙ forgetBasepoint)
    (⊤_ SymmetricSpectrum)
  exact (isFibrant_iff_of_isTerminal ((evaluation n).map (terminal.from E)).right hT).symm

/-- If every level of a symmetric spectrum {lean}`E` is a Kan complex, then
$`E \longrightarrow \top` is a level fibration. -/
lemma levelFibrations_terminal_from (E : SymmetricSpectrum)
    [∀ n, SSet.KanComplex ((evaluation n).obj E).right] :
    levelFibrations (terminal.from E) :=
  (levelFibrations_terminal_from_iff E).2 inferInstance

/-- For every based map $`j : K \longrightarrow L` of pointed simplicial sets whose underlying map
is a monomorphism, the free spectrum map $`F_n j` is a projective cofibration. -/
lemma free_map_mem_projectiveCofibrations {K L : PointedSSet.{0}} (j : K ⟶ L) [Mono j.right]
    (n : ℕ) : projectiveCofibrations ((free n).map j) := by
  rw [projectiveCofibrations_iff]
  intro E F p hp
  rw [(freeEvaluationAdjunction n).hasLiftingProperty_iff]
  have : HasLiftingProperty j.right ((evaluation n).map p).right :=
    (levelTrivialFibrations_iff p).1 hp n j.right (.infer_property j.right)
  exact HasLiftingProperty.under j ((evaluation n).map p)

/-- For every based map $`j : K \longrightarrow L` of pointed simplicial sets whose underlying map
is an anodyne extension, the free spectrum map $`F_n j` lifts against all level fibrations. -/
lemma free_map_mem_llp_levelFibrations {K L : PointedSSet.{0}} {j : K ⟶ L}
    (hj : SSet.anodyneExtensions j.right) (n : ℕ) :
    levelFibrations.llp ((free n).map j) := by
  intro E F p hp
  rw [(freeEvaluationAdjunction n).hasLiftingProperty_iff]
  have : HasLiftingProperty j.right ((evaluation n).map p).right :=
    hj _ ((levelFibrations_iff p).1 hp n).mem
  exact HasLiftingProperty.under j ((evaluation n).map p)

/-- Every free symmetric spectrum $`F_n K` on a pointed simplicial set {lean}`K` is projectively
cofibrant. -/
lemma projectiveCofibrations_initial_to_free (K : PointedSSet.{0}) (n : ℕ) :
    projectiveCofibrations (initial.to ((free n).obj K)) := by
  let hI := initialIsInitial.isInitialObj (free n) (⊥_ PointedSSet.{0})
  have he : (hI.uniqueUpToIso initialIsInitial).inv ≫ (free n).map (initial.to K) =
      initial.to ((free n).obj K) :=
    initialIsInitial.hom_ext _ _
  rw [← he, projectiveCofibrations.cancel_left_of_respectsIso]
  exact free_map_mem_projectiveCofibrations (initial.to K) n

/-- The sphere spectrum {lean}`𝟙_ SymmetricSpectrum` is projectively cofibrant. -/
lemma projectiveCofibrations_initial_to_unit :
    projectiveCofibrations (initial.to (𝟙_ SymmetricSpectrum)) := by
  have he : initial.to ((free 0).obj (𝟙_ PointedSSet.{0})) ≫ suspensionUnitIso.hom =
      initial.to (𝟙_ SymmetricSpectrum) :=
    initialIsInitial.hom_ext _ _
  rw [← he, projectiveCofibrations.cancel_right_of_respectsIso]
  exact projectiveCofibrations_initial_to_free (𝟙_ PointedSSet.{0}) 0

end TauCeti.SymmetricSpectrum
