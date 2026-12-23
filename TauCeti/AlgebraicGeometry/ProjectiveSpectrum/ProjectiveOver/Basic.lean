/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective schemes over a ring

A scheme $`X` over $`\operatorname{Spec} R` is _projective over $`R`_ if it is a closed subscheme,
over $`R`, of the projective spectrum $`\operatorname{Proj}(\operatorname{Sym}_R M)` of the
symmetric algebra of a finite $`R`-module $`M`. Mathlib has no class of projective morphisms, so
this file records projectivity over an affine base as a predicate on schemes over
$`\operatorname{Spec} R`.

Over an affine base this is the usual notion: a finite $`R`-module $`M` is a quotient of some
$`R^n`, so $`\operatorname{Proj}(\operatorname{Sym}_R M)` is itself a closed subscheme of
$`\operatorname{Proj}(\operatorname{Sym}_R R^n) = \mathbb{P}^{n-1}_R`, and the definition agrees
with Hartshorne's (a closed subscheme of some $`\mathbb{P}^n_R`). Over a field $`k` every finite
module is a finite-dimensional vector space, so $`\operatorname{Proj}(\operatorname{Sym}_k M)` is a
projective space over $`k`.

A projective scheme over $`R` is proper over $`R`, because closed immersions are proper and
$`\operatorname{Proj}(\operatorname{Sym}_R M)` is proper over $`R` for finite $`M`
({name}`TauCeti.SymmetricAlgebra.instIsProperProjToSpec`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.IsProjectiveOver` $`R` $`X`: the scheme $`X` over
  $`\operatorname{Spec} R` is a closed subscheme, over $`R`, of
  $`\operatorname{Proj}(\operatorname{Sym}_R M)` for some finite $`R`-module $`M`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IsProjectiveOver.of_isClosedImmersion`: a closed subscheme over
  $`R` of a projective scheme over $`R` is projective over $`R`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_subscheme`: a closed subscheme
  of a projective scheme over an affine base is projective over that base.
* {forward}`AlgebraicGeometry.Scheme.IsProjectiveOver.exists_isClosedImmersion_pi`: a scheme
  projective over $`R` is a closed subscheme, over $`R`, of the projective space
  $`\operatorname{Proj}(\operatorname{Sym}_R R^{n+2})` of positive dimension $`n + 1`, for some
  $`n`.
* the instance that $`\operatorname{Proj}(\operatorname{Sym}_R M)` is projective over $`R` for a
  finite $`R`-module $`M`.
* {forward}`AlgebraicGeometry.Scheme.isProjectiveOver_proj_of_subset_adjoin`: the projective
  spectrum of a graded $`R`-algebra generated in positive degrees by finitely many elements of
  degree one is projective over $`R`.
* the instance that the structure morphism $`X \to \operatorname{Spec} R` is proper for $`X`
  projective over $`R`.
* {forward}`AlgebraicGeometry.Scheme.exists_isAffineOpen_superset_of_isProjectiveOver`: a finite set
  in a scheme projective over $`R` lies in a common affine open inside a prescribed open.
* {forward}`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver`:
  the same conclusion for affine morphisms to a scheme projective over $`R`.
* {forward}`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isImmersion_isProjectiveOver`:
  the same conclusion for immersions into a scheme projective over $`R`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Section II.4 (definition of a
  projective morphism before Theorem II.4.9).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- A scheme {lean}`X` over $`\operatorname{Spec} R` is _projective over {lean}`R`_ if it is a
closed subscheme, over {lean}`R`, of the projective spectrum
$`\operatorname{Proj}(\operatorname{Sym}_R M)` of the symmetric algebra of a finite {lean}`R`-module
$`M`. -/
class IsProjectiveOver : Prop where
  /-- There is a closed immersion over {lean}`R` into $`\operatorname{Proj}(\operatorname{Sym}_R M)`
  for a finite {lean}`R`-module $`M`. -/
  exists_isClosedImmersion : ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M)
    (_ : Module.Finite R M) (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)),
    IsClosedImmersion f ∧ f.IsOver (Spec (.of R))

/-- The projective spectrum of the symmetric algebra of a finite {lean}`R`-module is projective
over {lean}`R`. -/
instance isProjectiveOver_proj (M : Type u) [AddCommMonoid M] [Module R M] [Module.Finite R M] :
    (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).IsProjectiveOver R :=
  ⟨⟨M, inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance, inferInstance⟩⟩

/-- A closed subscheme over {lean}`R` of a projective scheme over {lean}`R` is projective over
{lean}`R`. -/
theorem IsProjectiveOver.of_isClosedImmersion {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    [Y.IsProjectiveOver R] (f : X ⟶ Y) [IsClosedImmersion f] [f.IsOver (Spec (.of R))] :
    X.IsProjectiveOver R := by
  obtain ⟨M, _, _, _, g, hg, hgR⟩ := IsProjectiveOver.exists_isClosedImmersion (R := R) (X := Y)
  exact ⟨⟨M, inferInstance, inferInstance, inferInstance, f ≫ g, inferInstance, inferInstance⟩⟩

/-- A closed subscheme of a projective scheme over an affine base is projective over that base. -/
instance IdealSheafData.isProjectiveOver_subscheme [X.IsProjectiveOver R] (I : X.IdealSheafData) :
    I.subscheme.IsProjectiveOver R :=
  IsProjectiveOver.of_isClosedImmersion R I.subschemeι

/-- *The projective spectrum of a graded algebra generated in degree one is projective.* Let
{lean}`A` be a graded {lean}`R`-algebra and {lean}`s` a finite set of elements of degree one such
that every homogeneous element of positive degree lies in the {lean}`R`-subalgebra generated by
{lean}`s`. Then $`\operatorname{Proj} A` is projective over {lean}`R` through the coefficient
morphism {name}`Proj.toSpecCoeff`. The degree-zero part of {lean}`A` may be larger than the image of
{lean}`R`. The statement applies to any {name}`Over` instance whose structure morphism agrees with
{name}`Proj.toSpecCoeff`. -/
theorem isProjectiveOver_proj_of_subset_adjoin {A : Type u} [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [(Proj 𝒜).Over (Spec (.of R))]
    (h𝒜 : Proj 𝒜 ↘ Spec (.of R) = Proj.toSpecCoeff 𝒜) {s : Set A} (hs : s.Finite)
    (hs₁ : s ⊆ 𝒜 1) (hgen : ∀ i, 0 < i → (𝒜 i : Set A) ⊆ Algebra.adjoin R s) :
    (Proj 𝒜).IsProjectiveOver R := by
  have := hs.to_subtype
  let f : (s →₀ R) →ₗ[R] 𝒜 1 :=
    Finsupp.linearCombination R fun x : s ↦ (⟨x, hs₁ x.property⟩ : 𝒜 1)
  have hf (i : ℕ) (hi : 0 < i) :
      (𝒜 i : Set A) ⊆ Algebra.adjoin R (Set.range fun m ↦ (f m : A)) :=
    (hgen i hi).trans <| Algebra.adjoin_mono fun x hx ↦
      ⟨Finsupp.single ⟨x, hx⟩ 1, by simp [f, Finsupp.linearCombination_single]⟩
  let φ := Proj.map (_root_.SymmetricAlgebra.gradedLift R 𝒜 f)
    (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
      (hf i hi).trans (_root_.SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 f))
  have : IsClosedImmersion φ := Proj.isClosedImmersion_map_gradedLift 𝒜 hf
  have : φ.IsOver (Spec (.of R)) := by
    refine ⟨?_⟩
    rw [h𝒜, TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff _ _ _
      (_root_.SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R 𝒜 f)
  exact IsProjectiveOver.of_isClosedImmersion R φ

/-- Given a finite {lean}`R`-module {lean}`M`, there exist $`n : \mathbb{N}` and a surjective linear
map $`q`, $`R`-linear from $`\operatorname{Fin}(n + 2) \to R` to $`M`, whose graded
symmetric-algebra homomorphism is surjective and induces a closed immersion
$`\operatorname{Proj}(\operatorname{Sym}_R M) \to \operatorname{Proj}(\operatorname{Sym}_R (\operatorname{Fin}(n + 2) \to R))`
over $`\operatorname{Spec} R`. -/
theorem _root_.TauCeti.SymmetricAlgebra.exists_surjective_gradedMap_isClosedImmersion
    (M : Type u) [AddCommMonoid M] [Module R M] [Module.Finite R M] :
    ∃ (n : ℕ) (q : (Fin (n + 2) → R) →ₗ[R] M)
      (hirr : HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ≤
        (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))).map
            (_root_.SymmetricAlgebra.gradedMap R q)),
      Function.Surjective (_root_.SymmetricAlgebra.gradedMap R q) ∧
        IsClosedImmersion
          (Proj.map (_root_.SymmetricAlgebra.gradedMap R q) hirr) ∧
        (Proj.map (_root_.SymmetricAlgebra.gradedMap R q) hirr).IsOver (Spec (.of R)) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  -- The surjection `R^{n+2} → Rⁿ → M` forgets the last two coordinates.
  let q : (Fin (n + 2) → R) →ₗ[R] M := p ∘ₗ LinearMap.funLeft R R (Fin.castAdd 2)
  have hq : Function.Surjective q :=
    hp.comp (LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castAdd_injective n 2))
  let φ := _root_.SymmetricAlgebra.gradedMap R q
  have hφ : Function.Surjective φ := _root_.SymmetricAlgebra.gradedMap_surjective R q hq
  have hirr := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ
  exact ⟨n, q, hirr, hφ, Proj.isClosedImmersion_map φ hirr hφ,
    ⟨Proj.map_gradedMap_projToSpec R q hirr⟩⟩

/-- *A projective scheme is a closed subscheme of a projective space.* A scheme projective over
{lean}`R` admits a closed immersion over {lean}`R` into
$`\mathbb{P}^{n+1}_R = \operatorname{Proj}(\operatorname{Sym}_R R^{n+2})` for some $`n`. The finite
module $`M` of the definition is a quotient of some $`R^n`, hence of $`R^{n+2}`, and the induced
surjection $`\operatorname{Sym}_R R^{n+2} \to \operatorname{Sym}_R M` of graded algebras embeds
$`\operatorname{Proj}(\operatorname{Sym}_R M)` as a closed subscheme. The two extra coordinates make
the projective space positive-dimensional, as the cohomology computations on projective space over
{lean}`R` require. -/
theorem IsProjectiveOver.exists_isClosedImmersion_pi [X.IsProjectiveOver R] :
    ∃ (n : ℕ) (f : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))),
      IsClosedImmersion f ∧ f.IsOver (Spec (.of R)) := by
  obtain ⟨M, _, _, _, f, _, _⟩ := IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  obtain ⟨n, q, hirr, -, _, _⟩ :=
    TauCeti.SymmetricAlgebra.exists_surjective_gradedMap_isClosedImmersion R M
  exact ⟨n, f ≫ Proj.map (_root_.SymmetricAlgebra.gradedMap R q) hirr, inferInstance, inferInstance⟩

/-- *A projective scheme is proper*: a scheme projective over {lean}`R` is proper over {lean}`R`. -/
instance IsProjectiveOver.isProper [X.IsProjectiveOver R] : IsProper (X ↘ Spec (.of R)) := by
  obtain ⟨M, _, _, _, f, hf, hfR⟩ := IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  rw [← comp_over f (Spec (.of R))]
  infer_instance

/-- An affine morphism to a scheme projective over an affine base admits affine
neighbourhoods of finite sets inside any prescribed source open. -/
theorem Hom.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver
    [X.IsProjectiveOver R] {Z : Scheme.{u}} (f : Z ⟶ X) [IsAffineHom f]
    {s : Set Z} {W : Z.Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ U : Z.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨M, _, _, _, g, _, _⟩ := IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  exact (f ≫ g).exists_isAffineOpen_superset_of_isAffineHom_proj hs hsW

/-- A finite subset of a scheme projective over an affine base has a common affine
neighbourhood inside any prescribed open containing it. -/
theorem exists_isAffineOpen_superset_of_isProjectiveOver [X.IsProjectiveOver R]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W :=
  Hom.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver R (𝟙 X) hs hsW

/-- A finite subset of a scheme immersed in a scheme projective over an affine base has a
common affine neighbourhood inside any prescribed open containing it. -/
theorem Hom.exists_isAffineOpen_superset_of_isImmersion_isProjectiveOver
    [X.IsProjectiveOver R] {Z : Scheme.{u}} (f : Z ⟶ X) [IsImmersion f]
    {s : Set Z} {W : Z.Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ U : Z.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨M, _, _, _, g, _, _⟩ := IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  exact (f ≫ g).exists_isAffineOpen_superset_of_isImmersion_proj hs hsW

end AlgebraicGeometry.Scheme
