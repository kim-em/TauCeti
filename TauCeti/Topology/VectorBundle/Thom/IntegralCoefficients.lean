/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Relative.ULift
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral Thom classes from {lean}`ULift ℤ` coefficients

Thom classes of oriented real vector bundles ({name}`TauCeti.VectorBundleOrientation.thomClass`) and
their Euler classes are built with chain and value coefficients {lean}`ULift ℤ`, while the integral
Poincaré duality and intersection pairing of closed manifolds, through which tubes compute
self-intersections
({name (scope := "TauCeti.Topology.VectorBundle.Thom.IntersectionPairing")}`TauCeti.intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek`),
use the coefficients $`\mathbb{Z}`. This file carries Thom classes across the isomorphism
{lean}`ULift ℤ ≅ ℤ` ({name}`TauCeti.uliftIntIso`).

* For a topological pair $`P`, the isomorphism {name}`TopPair.uliftIntCoeffMap` changes the chain
  coefficients and the values of $`H^n(P; \operatorname{ULift} \mathbb{Z})` to $`\mathbb{Z}`. It
  sends Thom classes to Thom classes ({forward}`TauCeti.IsThomClass.uliftIntCoeffMap`), and the
  Euler class of the image, read back on chains with coefficients {lean}`ULift ℤ`, is the Euler
  class of the original class with values read in $`\mathbb{Z}`
  ({forward}`TauCeti.singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap`). Together
  with
  {name}`TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyChainCoefficientMap`
  this computes the integral Euler number of the image on the integral fundamental class of a closed
  oriented base as the Euler number of the original class
  ({forward}`TauCeti.singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass`).
* For a tube $`\Phi : E \to X` around $`f : B \to X`, the tubular extension of the integral image
  commutes with the change of coefficients in the same way
  ({forward}`TauCeti.singularCohomologyChainCoefficientMap_tubeExtension_uliftIntCoeffMap`). So its
  Kronecker pairing with the image $`g_*[N]_{\mathbb{Z}}` of the integral fundamental class of a
  closed oriented manifold under a map $`g : N \to X` is the evaluation of the tubular extension of
  the original class on $`g_*[N]`, read in $`\mathbb{Z}`
  ({forward}`TauCeti.singularKronecker_tubeExtension_uliftIntCoeffMap`). When $`g` meets the core in
  finitely many points, that evaluation is the sum of the local terms of $`g` there
  ({name (scope := "TauCeti.Topology.VectorBundle.Thom.Tube.Intersection")}`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`).
* The cohomology of {lean}`ModuleCat ℤ` can be read with two $`\mathbb{Z}`-linear structures, that
  of a category of modules and that of a preadditive category. For integral classes the Thom class
  condition and the Kronecker pairings of the Euler class and of a tubular extension do not depend
  on this choice ({forward}`TauCeti.isThomClass_eqToHom`,
  {forward}`TauCeti.singularKronecker_eulerClass_eqToHom`,
  {forward}`TauCeti.singularKronecker_tubeExtension_eqToHom`), and the Euler class is transported
  along with the class ({forward}`TauCeti.eulerClass_eqToHom`).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TauCeti

section ThomCoefficients

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

omit [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- *Integral Thom classes.* Changing the coefficients of a Thom class along {lean}`ULift ℤ ≅ ℤ`
gives a Thom class. -/
theorem IsThomClass.uliftIntCoeffMap {m : ℕ} (hF : finrank ℝ F = m)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m}
    (hu : IsThomClass F E (hF ▸ u)) :
    IsThomClass F E (hF ▸ (thomPair F E).uliftIntCoeffMap m u) := by
  subst hF
  refine isThomClass_iff.2 ⟨(isThomClass_iff.1 hu).1, fun b ↦ ?_⟩
  have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp_uliftIntCoeffMap
    (n := finrank ℝ F) (fiberThomPairMap F E b)) u
  simp only [ConcreteCategory.comp_apply] at h
  rw [← h]
  set φ := (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).uliftIntCoeffMap
    (finrank ℝ F)
  have hm := congrArg (Submodule.map φ.hom) ((isThomClass_iff.1 hu).2 b)
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top] at hm
  exact hm.trans (LinearMap.range_eq_top.2 (asIso φ).toLinearEquiv.surjective)

open TopPair in
/-- *The Euler class under the change to integral coefficients.* For a relative class {lean}`u` with
coefficients {lean}`ULift ℤ`, the Euler class of its integral image
{forward_lean}`TopPair.uliftIntCoeffMap u`, read back on chains with coefficients {lean}`ULift ℤ`,
is the Euler class of {lean}`u` with its values read in $`\mathbb{Z}` along {lean}`ULift ℤ ≅ ℤ`. -/
theorem singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap (n : ℕ)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    (TopCat.of B).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n
          ((thomPair F E).uliftIntCoeffMap n u)) =
      (TopCat.of B).singularCohomologyValueMap ℤ uliftIntIso.hom n
        (eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E n u) := by
  -- The Euler class is restriction to the total space followed by pull-back along the zero
  -- section; both commute with the changes of chain coefficients and of values.
  have key : (thomPair F E).uliftIntCoeffMap n ≫
      eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n ≫
        (TopCat.of B).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n =
      eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E n ≫
        (TopCat.of B).singularCohomologyValueMap ℤ uliftIntIso.hom n := by
    simp only [eulerClass_def, Category.assoc]
    -- The integral coefficients appear both as `𝟙_ (ModuleCat ℤ)` (in `eulerClass`) and as
    -- `ModuleCat.of ℤ ℤ` (in the coefficient map). The two are equal by definition but not
    -- syntactically, so this rewrite is an `erw`.
    erw [TopCat.singularCohomologyChainCoefficientMap_naturality (zeroSectionHom F E) ℤ
      (ModuleCat.of ℤ ℤ) uliftIntIso.hom n]
    rw [uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap_assoc,
      TopCat.singularCohomologyValueMap_naturality]
  exact ConcreteCategory.congr_hom key u

/-- *The integral Euler number of a class with coefficients {lean}`ULift ℤ`.* On a closed oriented
base of dimension {lean}`m`, the Euler class of the integral image
{forward_lean}`TopPair.uliftIntCoeffMap u` of a relative class {lean}`u` of degree {lean}`m`, paired
with the integral fundamental class, is the evaluation of the Euler class of {lean}`u` on the
fundamental class, read in $`\mathbb{Z}`. -/
theorem singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass [T2Space B]
    [CompactSpace B] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [ChartedSpace G B] {m : ℕ} (o : HomologicalOrientation B G m) (hm : finrank ℝ G = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m) :
    ((TopCat.of B).singularKronecker ℤ m
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m
          ((thomPair F E).uliftIntCoeffMap m u))).hom (o.intFundamentalClass hm) =
      (o.evalFundamentalClass hm (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id B)
        (eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E m
          u)).down := by
  rw [← o.uliftIntHomologyIso_hom_fundamentalClass hm, ← o.mapFundamentalClass_id hm]
  exact o.singularKronecker_uliftIntHomologyIso_hom_mapFundamentalClass hm _ _ _
    (singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap m u)

section LinearTransport

variable (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) (h : L₁ = L₂) {m : ℕ} (hF : finrank ℝ F = m)

omit [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- The Thom class condition for integral classes does not depend on how the $`\mathbb{Z}`-linear
structure of {lean}`ModuleCat ℤ` is presented. -/
theorem isThomClass_eqToHom
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) m)
    (hx : letI := L₁; IsThomClass F E (hF ▸ x)) :
    letI := L₂; IsThomClass F E (hF ▸ eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
      letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) m) h) x) := by
  subst h
  simpa using hx

/-- The Kronecker pairing of the Euler class of an integral class does not depend on how the
$`\mathbb{Z}`-linear structure of {lean}`ModuleCat ℤ` is presented. -/
theorem singularKronecker_eulerClass_eqToHom
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) m)
    (y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of B)) :
    (letI := L₂; ((TopCat.of B).singularKronecker ℤ m
      (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) m) h) x))).hom y) =
      letI := L₁; ((TopCat.of B).singularKronecker ℤ m
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m x)).hom y := by
  subst h
  simp

/-- The Euler class of an integral class does not depend on how the $`\mathbb{Z}`-linear structure
of {lean}`ModuleCat ℤ` is presented: transporting the class along the change of presentation
transports its Euler class back. -/
theorem eulerClass_eqToHom
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) m) :
    (letI := L₁; eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m x) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
        (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) m) h.symm)
        (letI := L₂; eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
            (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) m) h)
            x)) := by
  subst h
  simp

end LinearTransport

end ThomCoefficients

section TubeCoefficients

variable {B : Type} [TopologicalSpace B] {F : Type*} {E : B → Type} [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type} [TopologicalSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)} (hΦ : Topology.IsOpenEmbedding Φ)
  (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (Set.range f))

/-- *The tubular extension under the change to integral coefficients.* For a tube {lean}`Φ` around
$`f : B \to X` and a class $`u \in H^n(E, E_0; \operatorname{ULift} \mathbb{Z})`, the tubular
extension of its integral image {forward_lean}`TopPair.uliftIntCoeffMap u`, read back on chains with
coefficients {lean}`ULift ℤ`, is the tubular extension of {lean}`u` with its values read in
$`\mathbb{Z}` along {lean}`ULift ℤ ≅ ℤ`. -/
theorem singularCohomologyChainCoefficientMap_tubeExtension_uliftIntCoeffMap (n : ℕ)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    (TopCat.of X).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
          ((thomPair F E).uliftIntCoeffMap n u)) =
      (TopCat.of X).singularCohomologyValueMap ℤ uliftIntIso.hom n
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n u) := by
  -- The change of coefficients commutes with the excision isomorphism of the tube, hence with its
  -- inverse, and then with the map to absolute cohomology.
  have hinv : (thomPair F E).uliftIntCoeffMap n ≫
      (tubeCohomologyIso (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n).inv =
      (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv ≫
        (TopPair.ofSubset (X := TopCat.of X) (Set.range f)ᶜ).uliftIntCoeffMap n := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, tubeCohomologyIso_hom,
      tubeCohomologyIso_hom, TopPair.singularCohomologyMap_comp_uliftIntCoeffMap]
  have key : (thomPair F E).uliftIntCoeffMap n ≫
      tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n ≫
        (TopCat.of X).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ)
          uliftIntIso.hom n =
      tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n ≫ (TopCat.of X).singularCohomologyValueMap ℤ uliftIntIso.hom n := by
    rw [tubeExtension_def, tubeExtension_def, Category.assoc, ← Category.assoc _ _ (_ ≫ _), hinv,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (TopPair.ofSubset (X := TopCat.of X) (Set.range f)ᶜ
      |>.uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap n)
  exact ConcreteCategory.congr_hom key u

/-- *The integral pairing of a tubular extension with the image of a fundamental class.* Let
{lean}`N` be a closed oriented {lean}`n`-manifold and $`g : N \to X` continuous. For a tube
{lean}`Φ` around {lean}`f` and a class $`u \in H^n(E, E_0; \operatorname{ULift} \mathbb{Z})`, the
tubular extension of the integral image {forward_lean}`TopPair.uliftIntCoeffMap u` pairs with
$`g_*[N]`, read with chain coefficients $`\mathbb{Z}`, to the evaluation of the tubular extension of
{lean}`u` on $`g_*[N]`, read in $`\mathbb{Z}`. -/
theorem singularKronecker_tubeExtension_uliftIntCoeffMap {N G : Type} [TopologicalSpace N]
    [T2Space N] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [ChartedSpace G N] [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N G n)
    (hn : finrank ℝ G = n) (g : C(N, X))
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
          ((thomPair F E).uliftIntCoeffMap n u))).hom
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (o.mapFundamentalClass hn g)) =
      (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) g
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n u)).down :=
  o.singularKronecker_uliftIntHomologyIso_hom_mapFundamentalClass hn g _ _
    (singularCohomologyChainCoefficientMap_tubeExtension_uliftIntCoeffMap hΦ hΦf hf n u)

/-- The Kronecker pairing of the tubular extension of an integral class does not depend on how the
$`\mathbb{Z}`-linear structure of {lean}`ModuleCat ℤ` is presented. -/
theorem singularKronecker_tubeExtension_eqToHom (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ))
    (h : L₁ = L₂) {n : ℕ}
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) n)
    (y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of X)) :
    (letI := L₂; ((TopCat.of X).singularKronecker ℤ n
      (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) n) h) x))).hom y) =
      letI := L₁; ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n x)).hom
          y := by
  subst h
  simp

end TubeCoefficients

end TauCeti
