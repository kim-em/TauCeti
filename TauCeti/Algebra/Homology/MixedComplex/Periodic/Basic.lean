/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The periodic cyclic complex of a mixed complex

For a mixed complex $`(M, b, B)` and a formal variable $`u` of homological degree $`-2`, the
periodic cyclic complex is $`\operatorname{CP}(M) = (M((u)), b + u B)`, Laurent series with a finite
lower bound on the $`u`-exponents: its term in degree $`n` is
$`\operatorname{colim}_{r \to \infty} \prod_{i \ge -r} M_{n + 2 i}`. Its homology is the periodic
cyclic homology $`\operatorname{HP}_n(M)`.

We build it as the colimit, in chain complexes, of the stages $`u^{-r} \operatorname{CC}^-(M)`
({forward}`TauCeti.MixedComplex.periodicCyclicStage` of $`M` and $`r`), whose term in degree $`n` is
$`\prod_{i \ge 0} M_{n - 2 r + 2 i}`, the coefficient of $`u^{i - r}` lying in $`M_{n - 2 r + 2 i}`.
This is the negative cyclic complex $`\operatorname{CC}^-(M)` reindexed by $`n \mapsto n - 2 r`. The
stage $`r` includes into the stage $`r + 1`
({forward}`TauCeti.MixedComplex.periodicCyclicStageInclusion`) by renumbering the coefficients, the
coefficient of $`u^{-(r + 1)}` being zero. A morphism of mixed complexes acts on each stage
compatibly with these inclusions, which makes $`\operatorname{CP}` a functor.

The colimit, rather than the product over all $`i \in \mathbb{Z}`, is what bounds the $`u`-exponents
from below: for the mixed complex with $`M_n = k` in every degree and $`b = B = 0`, the family with
every coefficient $`1` in $`\prod_{i \in \mathbb{Z}} k` is not a Laurent series.

## Main definitions

* {forward}`TauCeti.MixedComplex.periodicCyclicStage` of $`M` and $`r`: the stage
  $`u^{-r} \operatorname{CC}^-(M)`.
* {forward}`TauCeti.MixedComplex.periodicCyclicStageπ` of $`M`, $`r`, $`n` and $`i`: the coefficient
  of $`u^{i - r}` on the stage $`r` in degree $`n`.
* {forward}`TauCeti.MixedComplex.periodicCyclicStageLift` of $`M` and $`c`: the morphism into a term
  of a stage with the coefficients $`c`.
* {forward}`TauCeti.MixedComplex.periodicCyclicStageInclusion` of $`M` and $`r`: the inclusion of
  the stage $`r` into the stage $`r + 1`.
* {forward}`TauCeti.MixedComplex.periodicCyclic`: the periodic cyclic complex
  $`\operatorname{CP}(M)`, the colimit of the stages, in a preadditive category with products and
  colimits indexed by $`\mathbb{N}`.
* {forward}`TauCeti.MixedComplex.toPeriodicCyclic` of $`M` and $`r`: the map from the stage $`r` to
  $`\operatorname{CP}(M)`.
* {forward}`TauCeti.MixedComplex.periodicCyclicDesc`: the chain map out of $`\operatorname{CP}(M)`
  given by compatible chain maps out of the stages.
* {forward}`TauCeti.MixedComplex.periodicCyclicXIso` of $`M` and $`n`: the term of
  $`\operatorname{CP}(M)` in degree $`n` is the colimit of the terms of the stages in degree $`n`.
* {forward}`TauCeti.MixedComplex.periodicCyclicMap`,
  {forward}`TauCeti.MixedComplex.periodicCyclicFunctor`: functoriality.

## Main results

* {forward}`TauCeti.MixedComplex.periodicCyclicStageInclusion_f_π_zero`,
  {forward}`TauCeti.MixedComplex.periodicCyclicStageInclusion_f_π_succ`: the coefficients of the
  stage inclusions.
* {forward}`TauCeti.MixedComplex.periodicCyclicStageInclusion_comp_toPeriodicCyclic`: the maps to
  $`\operatorname{CP}(M)` are compatible with the stage inclusions.
* {forward}`TauCeti.MixedComplex.toPeriodicCyclic_comp_periodicCyclicMap`: $`\operatorname{CP}(f)`
  restricts to $`f` on each stage.

## References

* J.-L. Loday and D. Quillen, _Cyclic homology and the Lie algebra homology of matrices_,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, _The homotopy fixed points of the circle action on Hochschild homology_,
  arXiv:1506.07123v2, §2, p. 4.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]
  (M : MixedComplex C)

/-- The stage $`u^{-r} \operatorname{CC}^-(M)` of the periodic cyclic complex: its term in degree
$`n` is $`\prod_{i \ge 0} M_{n - 2 r + 2 i}`, the coefficient of $`u^{i - r}` lying in
$`M_{n - 2 r + 2 i}`, with the differential $`b + u B` of $`\operatorname{CC}^-(M)` from degree
$`n - 2 r`. -/
noncomputable def periodicCyclicStage (r : ℕ) : ChainComplex C ℤ where
  X n := M.negativeCyclic.X (n - 2 * r)
  d n m := M.negativeCyclic.d (n - 2 * r) (m - 2 * r)
  shape n m h := M.negativeCyclic.shape _ _ (by simp only [ComplexShape.down_Rel] at h ⊢; omega)
  d_comp_d' _ _ _ _ _ := M.negativeCyclic.d_comp_d _ _ _

/-- The term of the stage {lean}`r` in degree {lean}`n` is $`\prod_{i \ge 0} M_{n - 2 r + 2 i}`. -/
lemma periodicCyclicStage_X (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStage r).X n = ∏ᶜ fun i : ℕ ↦ M.complex.X (n - 2 * r + 2 * i) :=
  (rfl)

/-- The differential of the stage {lean}`r` is that of $`\operatorname{CC}^-(M)`, reindexed by
$`n \mapsto n - 2 r`.
-/
lemma periodicCyclicStage_d (r : ℕ) (n m : ℤ) :
    (M.periodicCyclicStage r).d n m = M.negativeCyclic.d (n - 2 * r) (m - 2 * r) :=
  (rfl)

/-- The coefficient of $`u^{i - r}` on the stage {lean}`r` in degree {lean}`n`, the projection
$`(u^{-r} \operatorname{CC}^-(M))_n \to M_{n - 2 r + 2 i}`. -/
noncomputable def periodicCyclicStageπ (r : ℕ) (n : ℤ) (i : ℕ) :
    (M.periodicCyclicStage r).X n ⟶ M.complex.X (n - 2 * r + 2 * i) :=
  Pi.π (fun i : ℕ ↦ M.complex.X (n - 2 * r + 2 * i)) i

/-- The morphism into the term of the stage {lean}`r` in degree {lean}`n` with the given
coefficients. -/
noncomputable def periodicCyclicStageLift {r : ℕ} {n : ℤ} {Z : C}
    (c : ∀ i : ℕ, Z ⟶ M.complex.X (n - 2 * r + 2 * i)) : Z ⟶ (M.periodicCyclicStage r).X n :=
  Pi.lift c

/-- The coefficients of {name}`periodicCyclicStageLift` are the given ones. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageLift_π {r : ℕ} {n : ℤ} {Z : C}
    (c : ∀ i : ℕ, Z ⟶ M.complex.X (n - 2 * r + 2 * i)) (i : ℕ) :
    M.periodicCyclicStageLift c ≫ M.periodicCyclicStageπ r n i = c i :=
  Pi.lift_comp_π c i

/-- Two morphisms into a term of the stage {lean}`r` with the same coefficients are equal. -/
@[ext]
lemma periodicCyclicStage_hom_ext {r : ℕ} {n : ℤ} {Z : C}
    {f g : Z ⟶ (M.periodicCyclicStage r).X n}
    (h : ∀ i, f ≫ M.periodicCyclicStageπ r n i = g ≫ M.periodicCyclicStageπ r n i) : f = g :=
  Pi.hom_ext _ _ h

/-- The $`u^{-r}`-coefficient of the differential of the stage {lean}`r` is $`b`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStage_d_π_zero (r : ℕ) (n m : ℤ) :
    (M.periodicCyclicStage r).d n m ≫ M.periodicCyclicStageπ r m 0 =
      M.periodicCyclicStageπ r n 0 ≫ M.complex.d _ _ :=
  M.negativeCyclic_d_π_zero _ _

/-- The $`u^{i + 1 - r}`-coefficient of the differential of the stage {lean}`r` is
$`b x_{i + 1} + B x_i`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStage_d_π_succ (r : ℕ) (n m : ℤ) (i : ℕ) :
    (M.periodicCyclicStage r).d n m ≫ M.periodicCyclicStageπ r m (i + 1) =
      M.periodicCyclicStageπ r n (i + 1) ≫ M.complex.d _ _ +
        M.periodicCyclicStageπ r n i ≫ M.B _ _ :=
  M.negativeCyclic_d_π_succ _ _ i

/-- The inclusion $`u^{-r} \operatorname{CC}^-(M) \to u^{-(r + 1)} \operatorname{CC}^-(M)` of the
stage {lean}`r` into the stage $`r + 1`: it renumbers the coefficients, the new coefficient of
$`u^{-(r + 1)}` being zero and that of $`u^{j + 1 - (r + 1)} = u^{j - r}` being the coefficient $`j`
of the stage {lean}`r`. -/
noncomputable def periodicCyclicStageInclusion (r : ℕ) :
    M.periodicCyclicStage r ⟶ M.periodicCyclicStage (r + 1) where
  f n := M.periodicCyclicStageLift fun
    | 0 => 0
    | j + 1 => M.periodicCyclicStageπ r n j ≫ (M.complex.XIsoOfEq (by omega)).hom
  comm' n m _ := by
    ext (_ | _ | j) <;> simp

/-- The $`u^{-(r + 1)}`-coefficient of the inclusion of the stage {lean}`r` is zero. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_f_π_zero (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStageInclusion r).f n ≫ M.periodicCyclicStageπ (r + 1) n 0 = 0 :=
  M.periodicCyclicStageLift_π _ 0

/-- The coefficient $`j + 1` of the inclusion of the stage {lean}`r` is the coefficient {lean}`j` of
the stage {lean}`r`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_f_π_succ (r : ℕ) (n : ℤ) (j : ℕ) :
    (M.periodicCyclicStageInclusion r).f n ≫ M.periodicCyclicStageπ (r + 1) n (j + 1) =
      M.periodicCyclicStageπ r n j ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.periodicCyclicStageLift_π _ (j + 1)

/-- The sequence of stages
$`\operatorname{CC}^-(M) \to u^{-1} \operatorname{CC}^-(M) \to u^{-2} \operatorname{CC}^-(M) \to \cdots`.
-/
noncomputable def periodicCyclicDiagram : ℕ ⥤ ChainComplex C ℤ :=
  Functor.ofSequence M.periodicCyclicStageInclusion

/-- The term {lean}`r` of the sequence of stages is the stage {lean}`r`. -/
lemma periodicCyclicDiagram_obj (r : ℕ) :
    M.periodicCyclicDiagram.obj r = M.periodicCyclicStage r :=
  (rfl)

/-- The map from the term {lean}`r` to the term $`r + 1` of the sequence of stages is the stage
inclusion. -/
@[simp]
lemma periodicCyclicDiagram_map_succ (r : ℕ) :
    M.periodicCyclicDiagram.map (homOfLE (Nat.le_add_right r 1)) =
      M.periodicCyclicStageInclusion r :=
  Functor.ofSequence_map_homOfLE_succ _ r

section StageMap

variable {M} {N P : MixedComplex C}

/-- The chain map between the stages {lean}`r` induced by a morphism of mixed complexes: the map
$`\operatorname{CC}^-(f)` reindexed by $`n \mapsto n - 2 r`. -/
noncomputable def periodicCyclicStageMap (f : M ⟶ N) (r : ℕ) :
    M.periodicCyclicStage r ⟶ N.periodicCyclicStage r where
  f n := (negativeCyclicMap f).f (n - 2 * r)
  comm' _ _ _ := (negativeCyclicMap f).comm _ _

/-- In degree {lean}`n`, the map induced on the stages {lean}`r` is $`\operatorname{CC}^-(f)` in
degree $`n - 2 r`. -/
lemma periodicCyclicStageMap_f (f : M ⟶ N) (r : ℕ) (n : ℤ) :
    (periodicCyclicStageMap f r).f n = (negativeCyclicMap f).f (n - 2 * r) :=
  (rfl)

/-- The coefficients of the map induced on the stages by a morphism of mixed complexes. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageMap_f_π (f : M ⟶ N) (r : ℕ) (n : ℤ) (i : ℕ) :
    (periodicCyclicStageMap f r).f n ≫ N.periodicCyclicStageπ r n i =
      M.periodicCyclicStageπ r n i ≫ f.hom.f (n - 2 * r + 2 * i) :=
  negativeCyclicMap_f_π f _ i

/-- The identity of a mixed complex induces the identity of each stage. -/
@[simp]
lemma periodicCyclicStageMap_id (r : ℕ) :
    periodicCyclicStageMap (𝟙 M) r = 𝟙 (M.periodicCyclicStage r) := by
  ext n : 1
  ext i
  simp

/-- A composite of morphisms of mixed complexes induces the composite on each stage. -/
@[simp, reassoc]
lemma periodicCyclicStageMap_comp (f : M ⟶ N) (g : N ⟶ P) (r : ℕ) :
    periodicCyclicStageMap (f ≫ g) r = periodicCyclicStageMap f r ≫ periodicCyclicStageMap g r := by
  ext n : 1
  ext i
  simp

/-- The maps induced on the stages commute with the stage inclusions. -/
@[reassoc]
lemma periodicCyclicStageInclusion_comp_periodicCyclicStageMap (f : M ⟶ N) (r : ℕ) :
    M.periodicCyclicStageInclusion r ≫ periodicCyclicStageMap f (r + 1) =
      periodicCyclicStageMap f r ≫ N.periodicCyclicStageInclusion r := by
  ext n : 1
  ext (_ | j) <;>
    simp [HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The natural transformation between the sequences of stages induced by a morphism of mixed
complexes. -/
noncomputable def periodicCyclicDiagramMap (f : M ⟶ N) :
    M.periodicCyclicDiagram ⟶ N.periodicCyclicDiagram :=
  NatTrans.ofSequence (periodicCyclicStageMap f) fun r ↦ by
    simp only [periodicCyclicDiagram_map_succ]
    exact periodicCyclicStageInclusion_comp_periodicCyclicStageMap f r

/-- The component at {lean}`r` of the map of sequences of stages is the map induced on the stage
{lean}`r`. -/
@[simp]
lemma periodicCyclicDiagramMap_app (f : M ⟶ N) (r : ℕ) :
    (periodicCyclicDiagramMap f).app r = periodicCyclicStageMap f r :=
  NatTrans.ofSequence_app _ _ _

end StageMap

variable [HasColimitsOfShape ℕ C]

/-- The *periodic cyclic complex* $`\operatorname{CP}(M) = (M((u)), b + u B)` of a mixed complex,
with $`u` of degree $`-2`: the colimit of the stages $`u^{-r} \operatorname{CC}^-(M)`, so that in
degree $`n` it is $`\operatorname{colim}_{r \to \infty} \prod_{i \ge -r} M_{n + 2 i}` (Loday and
Quillen, Definition, p. 568). -/
noncomputable def periodicCyclic : ChainComplex C ℤ :=
  colimit M.periodicCyclicDiagram

/-- The map from the stage $`u^{-r} \operatorname{CC}^-(M)` to $`\operatorname{CP}(M)`. -/
noncomputable def toPeriodicCyclic (r : ℕ) : M.periodicCyclicStage r ⟶ M.periodicCyclic :=
  colimit.ι M.periodicCyclicDiagram r

/-- The maps from the stages to $`\operatorname{CP}(M)` are compatible with the stage inclusions. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_comp_toPeriodicCyclic (r : ℕ) :
    M.periodicCyclicStageInclusion r ≫ M.toPeriodicCyclic (r + 1) = M.toPeriodicCyclic r := by
  rw [toPeriodicCyclic, toPeriodicCyclic,
    ← colimit.w M.periodicCyclicDiagram (homOfLE (Nat.le_add_right r 1))]
  congr 1
  exact (M.periodicCyclicDiagram_map_succ r).symm

/-- Two chain maps out of $`\operatorname{CP}(M)` agreeing on every stage are equal. -/
@[ext]
lemma periodicCyclic_hom_ext {K : ChainComplex C ℤ} {f g : M.periodicCyclic ⟶ K}
    (h : ∀ r, M.toPeriodicCyclic r ≫ f = M.toPeriodicCyclic r ≫ g) : f = g :=
  colimit.hom_ext h

/-- The chain map out of $`\operatorname{CP}(M)` given by chain maps out of the stages compatible
with the stage inclusions. -/
noncomputable def periodicCyclicDesc {K : ChainComplex C ℤ}
    (g : ∀ r, M.periodicCyclicStage r ⟶ K)
    (hg : ∀ r, M.periodicCyclicStageInclusion r ≫ g (r + 1) = g r) : M.periodicCyclic ⟶ K :=
  colimit.desc M.periodicCyclicDiagram
    { pt := K
      ι := NatTrans.ofSequence g fun r ↦ by
        rw [periodicCyclicDiagram_map_succ]
        exact (hg r).trans (Category.comp_id _).symm }

/-- The chain map out of $`\operatorname{CP}(M)` built from chain maps out of the stages restricts
to them. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_periodicCyclicDesc {K : ChainComplex C ℤ}
    (g : ∀ r, M.periodicCyclicStage r ⟶ K)
    (hg : ∀ r, M.periodicCyclicStageInclusion r ≫ g (r + 1) = g r) (r : ℕ) :
    M.toPeriodicCyclic r ≫ M.periodicCyclicDesc g hg = g r :=
  colimit.ι_desc _ r

/-- The term of $`\operatorname{CP}(M)` in degree {lean}`n` is the colimit of the terms
$`\prod_{i \ge 0} M_{n - 2 r + 2 i}` of the stages in degree {lean}`n`. -/
noncomputable def periodicCyclicXIso (n : ℤ) :
    M.periodicCyclic.X n ≅ colimit (M.periodicCyclicDiagram ⋙ HomologicalComplex.eval C _ n) :=
  preservesColimitIso (HomologicalComplex.eval C _ n) M.periodicCyclicDiagram

/-- Under {name}`periodicCyclicXIso`, the map from the stage {lean}`r` to $`\operatorname{CP}(M)` in
degree {lean}`n` is the colimit inclusion of the term of the stage {lean}`r` in degree {lean}`n`. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_f_periodicCyclicXIso_hom (r : ℕ) (n : ℤ) :
    (M.toPeriodicCyclic r).f n ≫ (M.periodicCyclicXIso n).hom =
      colimit.ι (M.periodicCyclicDiagram ⋙ HomologicalComplex.eval C _ n) r :=
  ι_preservesColimitIso_hom (HomologicalComplex.eval C _ n) M.periodicCyclicDiagram r

variable {M} {N P : MixedComplex C}

section Functoriality

/-- The chain map $`\operatorname{CP}(M) \to \operatorname{CP}(N)` induced by a morphism of mixed
complexes, acting on each stage. -/
noncomputable def periodicCyclicMap (f : M ⟶ N) : M.periodicCyclic ⟶ N.periodicCyclic :=
  colim.map (periodicCyclicDiagramMap f)

/-- $`\operatorname{CP}(f)` restricts to the map induced by {lean}`f` on each stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_comp_periodicCyclicMap (f : M ⟶ N) (r : ℕ) :
    M.toPeriodicCyclic r ≫ periodicCyclicMap f =
      periodicCyclicStageMap f r ≫ N.toPeriodicCyclic r :=
  colimit.ι_map (periodicCyclicDiagramMap f) r

/-- The identity of a mixed complex induces the identity of $`\operatorname{CP}`. -/
@[simp]
lemma periodicCyclicMap_id : periodicCyclicMap (𝟙 M) = 𝟙 M.periodicCyclic := by
  ext r : 1
  simp

/-- $`\operatorname{CP}` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma periodicCyclicMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    periodicCyclicMap (f ≫ g) = periodicCyclicMap f ≫ periodicCyclicMap g := by
  ext r : 1
  simp

variable (C) in
/-- The periodic cyclic complex as a functor from mixed complexes to chain complexes. -/
@[simps]
noncomputable def periodicCyclicFunctor : MixedComplex C ⥤ ChainComplex C ℤ where
  obj M := M.periodicCyclic
  map f := periodicCyclicMap f

end Functoriality

end MixedComplex

end TauCeti
