/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Module.Torsion.Localization
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat base change in singular homology

Let $`S` be a flat $`R`-algebra. Extension of scalars $`M \mapsto S \otimes_{R} M` is then an exact
functor from $`R`-modules to $`S`-modules which preserves coproducts, so it commutes with singular
homology:

$`S \otimes_R H_n(X; R) \cong H_n(X; S)`

({forward}`TauCeti.singularHomologyTensorIso`). This is the universal coefficient theorem for flat
coefficients, where the $`\operatorname{Tor}` term vanishes. It is the simplicial comparison
{name}`SSet.homologyExtendScalarsIso` applied to the singular simplicial set. The exactness of
$`S \otimes_{R} -` is the instance {name}`ModuleCat.preservesFiniteLimits_extendScalars_algebraMap`.

The main example is a localization $`S = M^{-1}R` of $`R` at a submonoid $`M`, for instance
$`\mathbb{Q} = (\mathbb{Z} \setminus 0)^{-1}\mathbb{Z}` or $`\mathbb{Z}[1/d]`. Since
$`M^{-1}R \otimes_{R} N` vanishes exactly when every element of $`N` is killed by an element of
$`M`, the homology with coefficients in $`M^{-1}R` vanishes in a degree exactly when the homology
with coefficients in $`R` is $`M`-torsion there
({forward}`TauCeti.isTorsion'_singularChains_homology_iff`). For $`R = \mathbb{Z}` and
$`S = \mathbb{Q}`: the rational homology of a space vanishes in a degree exactly when its integral
homology is a torsion group there ({forward}`TauCeti.isAddTorsion_singularChains_homology_iff`).

## Main declarations

* {forward}`TauCeti.singularHomologyTensorIso`: $`S \otimes_R H_n(X; R) \cong H_n(X; S)` for a flat
  $`R`-algebra $`S`, natural in $`X` ({forward}`TauCeti.singularHomologyTensorIso_hom_naturality`),
  with components given by {forward}`TauCeti.singularHomologyTensorIso_hom`.
* {forward}`TauCeti.isTorsion'_singularChains_homology_iff`: $`H_n(X; R)` is $`M`-torsion exactly
  when $`H_n(X; M^{-1}R)` vanishes; {forward}`TauCeti.isTorsion'_singularChains_int_homology_iff` is
  the case $`R = \mathbb{Z}`.
* A path-connected space whose reduced integral homology is $`S`-torsion up to degree $`N` has the
  $`S^{-1}\mathbb{Z}`-homology of a point up to degree $`N`:
  {forward (full := TauCeti.isIso_singularHomologyMap_isTerminalPUnit_from_of_forall_isTorsion'_reducedSingularHomology)}`isIso_singularHomologyMap_isTerminalPUnit_from_of_forall_isTorsion'_reducedSingularHomology`.
* {forward}`TauCeti.isAddTorsion_singularChains_homology_iff`: $`H_n(X; \mathbb{Z})` is a torsion
  group exactly when $`H_n(X; \mathbb{Q})` vanishes.
* {forward}`TauCeti.bijective_singularHomologyMap_baseChange_iff_isIso`,
  {forward}`TauCeti.isIso_singularHomologyMap_localization_iff`: characterization of when a
  continuous map induces an isomorphism on homology with localized coefficients.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TensorProduct

universe u

namespace TauCeti

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- *Flat base change in singular homology.* For a flat {lean}`R`-algebra {lean}`S`, singular
homology with coefficients in {lean}`S` is the extension of scalars of singular homology with
coefficients in {lean}`R`: $`S \otimes_R H_n(X; R) \cong H_n(X; S)`, as {lean}`S`-modules. It is the
simplicial comparison {name}`SSet.homologyExtendScalarsIso` for the singular simplicial set of
{lean}`X`. -/
def singularHomologyTensorIso [Module.Flat R S] (X : TopCat.{u}) (n : ℕ) :
    ModuleCat.of S (S ⊗[R] ((singularChains R).obj X).homology n) ≅
      ((singularChains S).obj X).homology n :=
  (ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    -- The simplicial comparison takes its `R`-coefficients in `ULift R`.
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapIso
      (HomologicalComplex.homologyMapIso (((SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj
        (TopCat.toSSet.obj X)).mapIso ULift.moduleEquiv.toModuleIso) n).symm ≪≫
    (TopCat.toSSet.obj X).homologyExtendScalarsIso (algebraMap R S) n

/-- The identification $`S \otimes_R H_n(X; R) \cong H_n(X; S)` identifies $`S \otimes_R H_n(X; R)`
with the extension of scalars of $`H_n(X; R)`, changes the coefficients {lean}`R` into
{lean}`ULift R`, and then applies the simplicial comparison {name}`SSet.homologyExtendScalarsIso`.
-/
theorem singularHomologyTensorIso_hom [Module.Flat R S] (X : TopCat.{u}) (n : ℕ) :
    (singularHomologyTensorIso R S X n).hom =
      (ModuleCat.extendScalarsAlgebraMapIso _).inv ≫
        (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).map
          (HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj
            (TopCat.toSSet.obj X)).map ULift.moduleEquiv.toModuleIso.inv) n) ≫
        ((TopCat.toSSet.obj X).homologyExtendScalarsIso (algebraMap R S) n).hom :=
  (rfl)

/-- The identification $`S \otimes_R H_n(X; R) \cong H_n(X; S)` is natural in the space {lean}`X`.
-/
@[reassoc]
theorem singularHomologyTensorIso_hom_naturality [Module.Flat R S] {X Y : TopCat.{u}} (f : X ⟶ Y)
    (n : ℕ) :
    ModuleCat.ofHom ((HomologicalComplex.homologyMap ((singularChains R).map f) n).hom.baseChange
        S) ≫ (singularHomologyTensorIso R S Y n).hom =
      (singularHomologyTensorIso R S X n).hom ≫
        HomologicalComplex.homologyMap ((singularChains S).map f) n := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  -- Changing the coefficients `R` into `ULift R` is natural in the space.
  let e : ModuleCat.of R (ULift.{u} R) ≅ ModuleCat.of R R := ULift.moduleEquiv.toModuleIso
  have h := congrArg (fun g ↦ F.map (HomologicalComplex.homologyMap g n))
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map e.inv).naturality (TopCat.toSSet.map f))
  simp only [HomologicalComplex.homologyMap_comp, F.map_comp] at h
  rw [singularHomologyTensorIso_hom, singularHomologyTensorIso_hom]
  -- The three squares name the same objects in different unfolded forms, so `rw` cannot match
  -- them in the goal, and they are chained explicitly.
  exact (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc _ _).trans <|
    congrArg (_ ≫ ·) <| ((reassoc_of% h) _).trans <|
      congrArg (_ ≫ ·) (SSet.homologyExtendScalarsIso_hom_naturality _ (algebraMap R S) n)

/-- For a flat {lean}`R`-algebra {lean}`S`, the homology with coefficients in {lean}`S` vanishes
exactly when the extension of scalars of the homology with coefficients in {lean}`R` does. -/
theorem subsingleton_singularChains_homology_iff_tensorProduct [Module.Flat R S]
    (X : TopCat.{u}) (n : ℕ) :
    Subsingleton (((singularChains S).obj X).homology n) ↔
      Subsingleton (S ⊗[R] ((singularChains R).obj X).homology n) :=
  (singularHomologyTensorIso R S X n).toLinearEquiv.toEquiv.subsingleton_congr.symm

/-- *Homology with localized coefficients detects torsion.* For a localization {lean}`S` of
{lean}`R` at a submonoid {lean}`M`, the singular homology $`H_n(X; R)` is {lean}`M`-torsion, every
class being killed by an element of {lean}`M`, exactly when $`H_n(X; S)` vanishes. -/
theorem isTorsion'_singularChains_homology_iff (M : Submonoid R) [IsLocalization M S]
    (X : TopCat.{u}) (n : ℕ) :
    Module.IsTorsion' (((singularChains R).obj X).homology n) M ↔
      Subsingleton (((singularChains S).obj X).homology n) := by
  have := IsLocalization.flat S M
  rw [subsingleton_singularChains_homology_iff_tensorProduct R S]
  exact M.isTorsion'_iff_subsingleton_tensorProduct S

/-- The case $`R = \mathbb{Z}` of {name}`TauCeti.isTorsion'_singularChains_homology_iff`, for the
canonical action of $`\mathbb{Z}` on the abelian group $`H_n(X; \mathbb{Z})`: for a localization
{lean}`k` of $`\mathbb{Z}` at a submonoid {lean}`S`, every class of $`H_n(X; \mathbb{Z})` is killed
by an element of {lean}`S` exactly when $`H_n(X; k)` vanishes. -/
theorem isTorsion'_singularChains_int_homology_iff (S : Submonoid ℤ) (k : Type) [CommRing k]
    [Algebra ℤ k] [IsLocalization S k] (X : TopCat.{0}) (n : ℕ) :
    Module.IsTorsion' (((singularChains ℤ).obj X).homology n) S ↔
      Subsingleton (((singularChains k).obj X).homology n) := by
  rw [← isTorsion'_singularChains_homology_iff ℤ k S X n]
  -- An element of `S` acts through its value in `ℤ`, and the scalar action of `ℤ` from
  -- `ModuleCat ℤ` is the canonical action of the abelian group.
  refine ⟨fun h x ↦ (@h x).imp fun _ ha ↦ ?_, fun h x ↦ (@h x).imp fun _ ha ↦ ?_⟩
  · simp only [Submonoid.smul_def] at ha ⊢
    exact (int_smul_eq_zsmul _ _ _).trans ha
  · simp only [Submonoid.smul_def] at ha ⊢
    exact (int_smul_eq_zsmul _ _ _).symm.trans ha

/-- If a path-connected space {lean}`W` has {lean}`S`-torsion reduced integral singular homology up
to degree {lean}`N`, then the map to a point induces an isomorphism on $`H_q(-; A)` for all
$`q \le N`, for every localization {lean}`A` of $`\mathbb{Z}` at {lean}`S`. -/
theorem isIso_singularHomologyMap_isTerminalPUnit_from_of_forall_isTorsion'_reducedSingularHomology
    (S : Submonoid ℤ) (A : Type) [CommRing A] [Algebra ℤ A] [IsLocalization S A]
    (W : TopCat.{0}) [PathConnectedSpace W] (N : ℕ)
    (hW : ∀ q ≤ N, Module.IsTorsion'
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) q).obj W) S)
    {q : ℕ} (hq : q ≤ N) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} A) q).obj (ModuleCat.of A A)).map
      (TopCat.isTerminalPUnit.from W)) := by
  cases q with
  | zero =>
    -- In degree `0`, path-connectedness identifies `H₀(W; A)` with `A ≅ H₀(*; A)`.
    exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε
      (ModuleCat.of A A) (TopCat.isTerminalPUnit.from W))
  | succ r =>
    -- In positive degrees, reduced and ordinary homology agree, so flat base change turns
    -- `S`-torsion in `H~_{r + 1}(W; ℤ)` into vanishing of `H_{r + 1}(W; A)`.
    have hsub : Subsingleton (((singularChains A).obj W).homology (r + 1)) :=
      (isTorsion'_singularChains_int_homology_iff S A W (r + 1)).1 <|
        ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) r).app
          W).symm.toLinearEquiv.toAddEquiv.isTorsion'_iff.2 (hW (r + 1) hq)
    exact (isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff
      (ModuleCat.of A A) W r).2 hsub

/-- *Rational homology detects torsion in integral homology.* The integral singular homology
$`H_n(X; \mathbb{Z})` of a space in the lowest universe is a torsion group exactly when its rational
homology $`H_n(X; \mathbb{Q})` vanishes. -/
theorem isAddTorsion_singularChains_homology_iff (X : TopCat.{0}) (n : ℕ) :
    IsAddTorsion (((singularChains ℤ).obj X).homology n) ↔
      Subsingleton (((singularChains ℚ).obj X).homology n) :=
  isAddTorsion_iff_isTorsion_int.trans
    (isTorsion'_singularChains_int_homology_iff (nonZeroDivisors ℤ) ℚ X n)

/-- The base-changed homology map the base change to $`S` of $`H_n(f; R)` is bijective if and only
if $`H_n(f; S)` is an isomorphism. -/
theorem bijective_singularHomologyMap_baseChange_iff_isIso [Module.Flat R S] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    Function.Bijective
        ((HomologicalComplex.homologyMap ((singularChains R).map f) n).hom.baseChange S) ↔
      IsIso (HomologicalComplex.homologyMap ((singularChains S).map f) n) := by
  let g := (HomologicalComplex.homologyMap ((singularChains R).map f) n).hom.baseChange S
  refine (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom g)).symm.trans ?_
  rw [← isIso_comp_right_iff _ (singularHomologyTensorIso R S Y n).hom,
    singularHomologyTensorIso_hom_naturality, isIso_comp_left_iff]

/-- A continuous map $`f : X \longrightarrow Y` induces an isomorphism on $`H_n(-; A)`, for a
localization {lean}`A` of {lean}`R` at {lean}`M`, if and only if the kernel and cokernel of
$`H_n(f; R)` are {lean}`M`-torsion. -/
theorem isIso_singularHomologyMap_localization_iff {R : Type u} [CommRing R] (M : Submonoid R)
    (A : Type u) [CommRing A] [Algebra R A] [IsLocalization M A] {X Y : TopCat.{u}} (f : X ⟶ Y)
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap ((singularChains A).map f) n) ↔
      Module.IsTorsion'
          (LinearMap.ker (HomologicalComplex.homologyMap ((singularChains R).map f) n).hom) M ∧
        Module.IsTorsion'
          ((((singularChains R).obj Y).homology n) ⧸
            LinearMap.range (HomologicalComplex.homologyMap ((singularChains R).map f) n).hom)
          M := by
  have := IsLocalization.flat A M
  rw [← bijective_singularHomologyMap_baseChange_iff_isIso R A f n, Function.Bijective,
    LinearMap.baseChange_injective_iff_isTorsion'_ker _ M A,
    LinearMap.baseChange_surjective_iff_isTorsion'_coker _ M A]

end TauCeti
