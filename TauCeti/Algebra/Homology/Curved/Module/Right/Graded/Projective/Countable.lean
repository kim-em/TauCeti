/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Projective.Model
public import TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.ProdTotal
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded-projective model of the contraderived category

This file proves Positselski's graded-projective model theorem for the contraderived category
$`D_{\operatorname{ctr}}` of curved differential graded right modules over a right-convention curved
DG algebra $`A` (Positselski, _Differential graded Koszul duality: an introductory survey_, Theorem
7.9(b)).

By
{name (full := TauCeti.CurvedDGRightModuleCat.instIsTriangulatedGradedProjective)}`instIsTriangulatedGradedProjective`
(from {module}`TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Projective.Basic`), the
graded-projective curved right modules form a triangulated subcategory
$`\operatorname{gradedProjective}(R, h)` of the curved homotopy category, so the restriction
$`Q \circ \iota_{\operatorname{gradedProjective}(R, h)}` of the contraderived localization
functor $`Q` is a triangle functor. Because contraacyclic objects are right orthogonal to
graded-projective objects, this restriction is unconditionally fully faithful (via
{module}`TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Projective.Model`).

Essential surjectivity holds whenever every countable product of projective graded right
$`A`-modules has finite projective dimension
({forward (full := TauCeti.CurvedDGRightModuleCat.HasFiniteProjectiveDimensionOfCountableProductsOfProjective)}`HasFiniteProjectiveDimensionOfCountableProductsOfProjective`,
which in particular follows from Positselski's uniform countable-product hypothesis $`(\ast\ast)`).
Given any curved right module $`M`:

1. Choose a graded-projective left resolution $`r` of $`M`
   ({name (full := TauCeti.CurvedDGRightModuleCat.LeftResolution.ofGradedProjective)}`LeftResolution.ofGradedProjective`).
2. Its product totalization $`\operatorname{Tot}^{\Pi}(r)` has underlying graded module isomorphic
   to the countable product of the shifted graded-projective terms, so by the countable-product
   hypothesis it has finite graded projective dimension $`d`.
3. By
   {name (full := TauCeti.CurvedDGRightModuleCat.exists_gradedProjective_absolutelyAcyclic_trW)}`exists_gradedProjective_absolutelyAcyclic_trW`
   (from {module}`TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Projective.Model`), there is a
   morphism $`Q \longrightarrow \operatorname{Tot}^{\Pi}(r)` in the curved homotopy category from a
   graded-projective curved module $`Q` whose cone is absolutely acyclic, hence contraacyclic.
4. Lifting to a closed morphism and composing with the augmentation
   $`\operatorname{Tot}^{\Pi}(r) \longrightarrow M` (whose cone is contraacyclic by
   {name (full := TauCeti.CurvedDGRightModuleCat.LeftResolution.contraacyclic_cone_prodTotalAug)}`LeftResolution.contraacyclic_cone_prodTotalAug`)
   produces a closed morphism $`Q \longrightarrow M` with contraacyclic cone.

Combining full faithfulness with this replacement yields the triangulated equivalence
$`\operatorname{gradedProjective}(R, h) \simeq D_{\operatorname{ctr}}`. When every graded right
$`A`-module has finite projective dimension (for instance when the graded right global dimension is
finite),
{forward (full := TauCeti.CurvedDGRightModuleCat.HasFiniteProjectiveDimensionOfCountableProductsOfProjective)}`HasFiniteProjectiveDimensionOfCountableProductsOfProjective`
holds immediately, and
{module}`TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Projective.Model` also proves the
equivalence directly without product totalization.

## Main definitions

* {forward}`TauCeti.CurvedDGRightModuleCat.HasFiniteProjectiveDimensionOfCountableProductsOfProjective`:
  the countable-product projective-dimension hypothesis for graded right $`A`-modules (generalizing
  Positselski's uniform condition $`(\ast\ast)`).
* {forward (full := TauCeti.CurvedDGRightModuleCat.ContraderivedCategory.gradedProjectiveEquivalenceOfHasFiniteProjectiveDimensionOfCountableProductsOfProjective)}`gradedProjectiveEquivalenceOfHasFiniteProjectiveDimensionOfCountableProductsOfProjective`
  (in
  {forward_lean (ns := TauCeti.CurvedDGRightModuleCat.ContraderivedCategory)}`ContraderivedCategory`):
  under
  {forward (full := TauCeti.CurvedDGRightModuleCat.HasFiniteProjectiveDimensionOfCountableProductsOfProjective)}`HasFiniteProjectiveDimensionOfCountableProductsOfProjective`,
  the equivalence between the homotopy category of graded-projective curved right modules and the
  contraderived category.

## Main results

* {forward}`TauCeti.CurvedDGRightModuleCat.exists_gradedProjective_contraacyclic_cone`: when
  countable products of projective graded right $`A`-modules have finite projective dimension, every
  curved right module admits a closed morphism from a graded-projective curved right module with
  contraacyclic mapping cone.
* {forward (full := TauCeti.CurvedDGRightModuleCat.ContraderivedCategory.isEquivalence_ι_comp_Q_of_hasFiniteProjectiveDimensionOfCountableProductsOfProjective)}`isEquivalence_ι_comp_Q_of_hasFiniteProjectiveDimensionOfCountableProductsOfProjective`
  (in
  {forward_lean (ns := TauCeti.CurvedDGRightModuleCat.ContraderivedCategory)}`ContraderivedCategory`):
  Positselski's Theorem 7.9(b), asserting that
  $`Q \circ \iota_{\operatorname{gradedProjective}(R, h)}` is an equivalence when countable products
  of projective graded right $`A`-modules have finite projective dimension.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. *212* (2011), no. 996, Section 3.6.
* L. Positselski, _Differential graded Koszul duality: an introductory survey_, Bull. Lond. Math.
  Soc. *55* (2023), 1553–1640, Section 7.9, Theorem 7.9(b).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

local instance : SetLike.GradedMonoid (InternalGrading.ofDecomposition 𝒜).piece := by
  rw [InternalGrading.ofDecomposition_piece]
  infer_instance

/-! ### Graded-projective replacement under countable-product finite projective dimension -/

variable (𝒜) in
/-- Every countable product of projective graded right {lean}`A`-modules has finite projective
dimension. In particular, this holds under Positselski's uniform countable-product
projective-dimension condition $`(\ast\ast)`. -/
def HasFiniteProjectiveDimensionOfCountableProductsOfProjective : Prop :=
  ∀ (P : ULift.{u} ℕ →
      GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
    (∀ n, Projective (P n)) → ∃ d : ℕ, HasProjectiveDimensionLE (∏ᶜ P) d

variable (𝒜) in
/-- Defining characterization of
{name}`HasFiniteProjectiveDimensionOfCountableProductsOfProjective`. -/
theorem hasFiniteProjectiveDimensionOfCountableProductsOfProjective_def :
    HasFiniteProjectiveDimensionOfCountableProductsOfProjective 𝒜 ↔
      ∀ (P : ULift.{u} ℕ →
          GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
        (∀ n, Projective (P n)) → ∃ d : ℕ, HasProjectiveDimensionLE (∏ᶜ P) d :=
  Iff.rfl

/-- If every countable product of projective graded right modules has finite projective dimension,
then every curved right module admits a closed morphism from a graded-projective curved right
module whose mapping cone is contraacyclic. -/
theorem exists_gradedProjective_contraacyclic_cone
    (hprod : HasFiniteProjectiveDimensionOfCountableProductsOfProjective 𝒜)
    (M : CurvedDGRightModuleCat.{u, u, u} h) :
    ∃ (Q : CurvedDGRightModuleCat.{u, u, u} h)
      (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q ⟶
        ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M),
      Projective (toGradedModuleCat Q) ∧
        contraacyclic R h (DGHomotopyCategory.of R (cone f)) := by
  let r := LeftResolution.ofGradedProjective M
  let P : ULift.{u} ℕ → GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece :=
    fun n ↦ toGradedModuleCat ((r.term n.down).shift (n.down : ℤ))
  have hP : ∀ n, Projective (P n) := fun n ↦
    have := LeftResolution.projective_ofGradedProjective_term M n.down
    inferInstance
  obtain ⟨d, hProdDim⟩ :=
    (hasFiniteProjectiveDimensionOfCountableProductsOfProjective_def 𝒜).1 hprod P hP
  have hTotDim : HasProjectiveDimensionLT
      (toGradedModuleCat (DGHomotopyCategory.of R r.prodTotal).underlying) (d + 1) :=
    hasProjectiveDimensionLT_of_iso r.prodTotalToPiIso.symm (d + 1)
  obtain ⟨Q, s, hQ, hs⟩ :=
    exists_gradedProjective_absolutelyAcyclic_trW (d + 1) (DGHomotopyCategory.of R r.prodTotal)
  obtain ⟨g, hg⟩ := (dgClosedToHomotopy R).map_surjective
    (eqToHom (DGHomotopyCategory.of_underlying R Q) ≫ s)
  refine ⟨Q.underlying, g ≫ r.prodTotalAug, (gradedProjective_iff Q).1 hQ, ?_⟩
  have hgCone : contraacyclic R h (DGHomotopyCategory.of R (cone g)) :=
    (trW_dgClosedToHomotopy_map_iff (contraacyclic R h) g).1 <| by
      rw [hg]
      exact MorphismProperty.comp_mem _ _ _ (ObjectProperty.trW_of_isIso _ _)
        (ObjectProperty.trW_monotone (absolutelyAcyclic_le_contraacyclic R h) _ hs)
  exact cone_comp_mem_of_isTriangulated (contraacyclic R h) g r.prodTotalAug
    hgCone r.contraacyclic_cone_prodTotalAug

/-! ### The graded-projective model of $`D_{\operatorname{ctr}}` -/

namespace ContraderivedCategory

variable (R h) in
/-- *Positselski's graded-projective model of the contraderived category (Theorem 7.9(b)).* If every
countable product of projective graded right {lean}`A`-modules has finite projective dimension, then
the restriction of the contraderived localization functor to the triangulated full subcategory of
graded-projective curved right modules is an equivalence. -/
theorem isEquivalence_ι_comp_Q_of_hasFiniteProjectiveDimensionOfCountableProductsOfProjective
    (hprod : HasFiniteProjectiveDimensionOfCountableProductsOfProjective 𝒜) :
    ((gradedProjective R h).ι ⋙ Q R h).IsEquivalence := by
  refine ObjectProperty.isEquivalence_ι_comp_of_le_leftOrthogonal (Q R h)
    (gradedProjective_le_leftOrthogonal_contraacyclic R h) fun X ↦ ?_
  obtain ⟨P, f, hP, hf⟩ := exists_gradedProjective_contraacyclic_cone hprod X.underlying
  refine ⟨DGHomotopyCategory.of R P, (dgClosedToHomotopy R).map f,
    (gradedProjective_iff _).2 hP, ?_⟩
  exact (trW_dgClosedToHomotopy_map_iff _ f).2 hf

variable (R h) in
/-- Under {name}`HasFiniteProjectiveDimensionOfCountableProductsOfProjective`, the triangulated full
subcategory of graded-projective curved right modules is equivalent to the contraderived category
via the localization functor. -/
noncomputable def
    gradedProjectiveEquivalenceOfHasFiniteProjectiveDimensionOfCountableProductsOfProjective
    (hprod : HasFiniteProjectiveDimensionOfCountableProductsOfProjective 𝒜) :
    (gradedProjective R h).FullSubcategory ≌ ContraderivedCategory R h :=
  have :=
    isEquivalence_ι_comp_Q_of_hasFiniteProjectiveDimensionOfCountableProductsOfProjective R h hprod
  ((gradedProjective R h).ι ⋙ Q R h).asEquivalence

/-- The forward functor of
{name}`gradedProjectiveEquivalenceOfHasFiniteProjectiveDimensionOfCountableProductsOfProjective` is
the restriction of the contraderived localization functor. -/
@[simp]
theorem
    gradedProjectiveEquivalenceOfHasFiniteProjectiveDimensionOfCountableProductsOfProjective_functor
    (hprod : HasFiniteProjectiveDimensionOfCountableProductsOfProjective 𝒜) :
    (gradedProjectiveEquivalenceOfHasFiniteProjectiveDimensionOfCountableProductsOfProjective
      R h hprod).functor =
      (gradedProjective R h).ι ⋙ Q R h :=
  (rfl)

/-- The restriction of the contraderived localization functor to graded-projective curved right
modules is a triangle functor. -/
example : ((gradedProjective R h).ι ⋙ Q R h).IsTriangulated := inferInstance

end ContraderivedCategory

end TauCeti.CurvedDGRightModuleCat
