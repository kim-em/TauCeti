/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.Cube.Functor
public import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.UniversalCoefficient.Tensor
public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.Khovanov.Resolution.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of coefficients in Khovanov homology

Let $`f \colon R \to S` be a map of commutative rings and $`D` a planar oriented PD-code. Extending
scalars along $`f` in each degree of the normalized Khovanov complex of $`D` over $`R` gives the
normalized Khovanov complex of $`D` over $`S`
({forward}`TauCeti.OrientedPDCode.khovanovComplexBaseChangeIso`): the complex is the signed
totalization of the cube of resolutions, extension of scalars commutes with that totalization
({name}`CategoryTheory.Functor.mapCubeComplexIso`), and on the cube it is the comparison
{name}`TauCeti.PDCode.resolutionCubeBaseChangeIso` of the circle tensors, which preserves the
enhanced-state bases. No sign and no choice enter.

Over a hereditary ring $`R`, one over which every module has projective dimension at most one, for
instance $`\mathbb{Z}` or any principal ideal domain
({name}`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`), the Khovanov complex is a
complex of free modules, so its cycles and the quotients by them are projective, and the universal
coefficient theorem for cochain complexes
({name}`CochainComplex.homologyUniversalCoefficientShortComplex_shortExact`) computes Khovanov
homology with coefficients in any $`R`-algebra $`S` from Khovanov homology over $`R`: the sequence
of $`R`-modules

$`0 \to S \otimes_R \operatorname{Kh}^{i,j}(D; R) \to \operatorname{Kh}^{i,j}(D; S) \to \operatorname{Tor}_1^R(S, \operatorname{Kh}^{i+1,j}(D; R)) \to 0`

is exact
({forward}`TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplex_shortExact`) and
splits
({forward}`TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplexSplitting`). The
$`\operatorname{Tor}` term comes from cochain degree $`i + 1`, since the differential raises the
cochain degree. For $`R = \mathbb{Z}` and $`S = \mathbb{F}_2`, a summand $`\mathbb{Z}/2` of integral
Khovanov homology in bidegree $`(i + 1, j)` contributes a class to
$`\operatorname{Kh}^{i,j}(D; \mathbb{F}_2)` through the $`\operatorname{Tor}` term, besides the
class it contributes to $`\operatorname{Kh}^{i+1,j}(D; \mathbb{F}_2)` through the tensor term; over
$`S = \mathbb{Q}`, which is flat over $`\mathbb{Z}`, the $`\operatorname{Tor}` term vanishes and
rational Khovanov homology is the rationalization of integral Khovanov homology.

## Main definitions and results

* {forward}`TauCeti.OrientedPDCode.khovanovComplexBaseChangeIso`: the Khovanov complex over $`S` is
  the scalar extension of the Khovanov complex over $`R`, characterized on each state by
  {forward}`TauCeti.OrientedPDCode.map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f` and
  {forward}`TauCeti.OrientedPDCode.khovanovComplexι_comp_khovanovComplexBaseChangeIso_inv_f`.
* {forward}`TauCeti.OrientedPDCode.khovanovHomologyRestrictScalarsIso`: Khovanov homology over $`S`,
  viewed as an $`R`-module, is the homology of the tensor product of $`S[0]` with the Khovanov
  complex over $`R`.
* {forward}`TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplex` and
  {forward}`TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplex_shortExact`: the
  universal coefficient sequence of Khovanov homology over a hereditary ring.
* {forward}`TauCeti.OrientedPDCode.khovanovHomologyUniversalCoefficientShortComplexSplitting`: it
  splits.

## References

* M. Khovanov, _A categorification of the Jones polynomial_, Duke Math. J. 101 (2000), §7.
* D. Bar-Natan, _On Khovanov's categorification of the Jones polynomial_,
  Algebr. Geom. Topol. 2 (2002), §3.
* C. Weibel, _An Introduction to Homological Algebra_, Theorem 3.6.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Finset

namespace TauCeti.OrientedPDCode

universe u

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) {R S : Type u} [CommRing R]
  [CommRing S] (f : R →+* S)

/-! ### Change of coefficients for the Khovanov complex -/

/-- *Change of coefficients for the Khovanov complex.* Extending scalars along {lean}`f : R →+* S`
in each degree of the normalized Khovanov complex of a planar oriented code over {lean}`R`, in
quantum degree {lean}`j`, gives its normalized Khovanov complex over {lean}`S`. On each state it is
the scalar extension of the quantum piece of the circle tensor, which preserves the enhanced-state
basis
({forward}`TauCeti.OrientedPDCode.map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f`). -/
def khovanovComplexBaseChangeIso (j : ℤ) :
    (complexBaseChange f).obj (D.khovanovComplex hD R j) ≅ D.khovanovComplex hD S j :=
  (complexBaseChange f).mapIso (eqToIso (D.khovanovComplex_apply hD R j)) ≪≫
    (ComplexShape.embeddingUpAdd (D.negativeCrossingCount : ℤ)).mapRestrictionIso
      (ModuleCat.extendScalars f) _ ≪≫
    ((ComplexShape.embeddingUpAdd (D.negativeCrossingCount : ℤ)).restrictionFunctor
      (ModuleCat.{u} S)).mapIso
        ((ModuleCat.extendScalars f).mapCubeComplexIso
          (D.toPDCode.resolutionCubeBaseChangeIso hD f _)) ≪≫
    eqToIso (D.khovanovComplex_apply hD S j).symm

/-- On the state {lean}`T`, the change of coefficients for the Khovanov complex is the comparison
{name}`TauCeti.PDCode.resolutionCubeBaseChangeIso` of the scalar extension of the quantum piece of
its circle tensor with the quantum piece over {lean}`S`. -/
@[reassoc (attr := simp)]
theorem map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f (j : ℤ) {i : ℤ}
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) :
    (ModuleCat.extendScalars f).map (D.khovanovComplexι hD R j T) ≫
        (D.khovanovComplexBaseChangeIso hD f j).hom.f i =
      (D.toPDCode.resolutionCubeBaseChangeIso hD f _).hom.app T.val ≫
        D.khovanovComplexι hD S j T := by
  simp only [khovanovComplexBaseChangeIso, Iso.trans_hom, comp_f, Functor.mapIso_hom,
    eqToIso.hom, ComplexShape.Embedding.mapRestrictionIso_hom_f,
    ComplexShape.Embedding.restrictionFunctor_map,
    restrictionMap_f' _ (ComplexShape.embeddingUpAdd _) (ComplexShape.embeddingUpAdd_f _ i),
    restrictionXIso, eqToIso.inv, eqToHom_f, eqToHom_map, khovanovComplexι_def, Functor.map_comp,
    Category.assoc, eqToHom_trans_assoc]
  -- The remaining `eqToHom`s and the identity component of `mapRestrictionIso` compare the term
  -- in degree `i` of the restricted complex with the cube term of height `i + n₋`. These agree
  -- once the terms of the mapped and restricted complexes are unfolded, so they become identities.
  dsimp only [Functor.mapHomologicalComplex_obj_X, ComplexShape.Embedding.restrictionFunctor_obj,
    HomologicalComplex.restriction_X]
  simp only [eqToHom_refl, Category.id_comp, eqToHom_trans, eqToHom_trans_assoc,
    Functor.map_cubeComplexι_comp_mapCubeComplexIso_hom_f_assoc]

/-- On the state {lean}`T`, the inverse change of coefficients for the Khovanov complex is the
inverse of the comparison {name}`TauCeti.PDCode.resolutionCubeBaseChangeIso`, followed by the scalar
extension of the inclusion of the state over {lean}`R`. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_comp_khovanovComplexBaseChangeIso_inv_f (j : ℤ) {i : ℤ}
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD S j T ≫ (D.khovanovComplexBaseChangeIso hD f j).inv.f i =
      (D.toPDCode.resolutionCubeBaseChangeIso hD f _).inv.app T.val ≫
        (ModuleCat.extendScalars f).map (D.khovanovComplexι hD R j T) := by
  rw [← cancel_mono ((D.khovanovComplexBaseChangeIso hD f j).hom.f i), Category.assoc,
    ← HomologicalComplex.comp_f]
  simp

/-! ### The universal coefficient sequence -/

/-- *Khovanov homology over {lean}`S` as an {lean}`R`-module.* Restricting scalars along
{lean}`f : R →+* S`, Khovanov homology over {lean}`S` in bidegree $`(i, j)` is the cohomology in
degree {lean}`i` of the tensor product $`S[0] \otimes C(D; R)_j` of the Khovanov complex over
{lean}`R` with {lean}`S`, viewed as an {lean}`R`-module and concentrated in degree $`0`. -/
def khovanovHomologyRestrictScalarsIso (i j : ℤ) :
    (ModuleCat.restrictScalars f).obj (D.khovanovHomology hD S i j) ≅
      (HomologicalComplex.tensorObj ((single _ (ComplexShape.up ℤ) 0).obj
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))))
          (D.khovanovComplex hD R j)).homology i :=
  (((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ i).app
      (D.khovanovComplex hD S j)).symm ≪≫
    (homologyFunctor _ _ i).mapIso
      (((ModuleCat.restrictScalars f).mapHomologicalComplex _).mapIso
          (D.khovanovComplexBaseChangeIso hD f j).symm ≪≫
        (complexBaseChangeCompRestrictScalarsIso f).app (D.khovanovComplex hD R j))

section Hereditary

variable [∀ V : ModuleCat.{u} R, HasProjectiveDimensionLE V 1]

/-- *The universal coefficient short complex of Khovanov homology*
$`S \otimes_R \operatorname{Kh}^{i,j}(D; R) \to \operatorname{Kh}^{i,j}(D; S) \to \operatorname{Tor}_1^R(S, \operatorname{Kh}^{i+1,j}(D; R))`
of {lean}`R`-modules, for a ring map {lean}`f : R →+* S` from a hereditary ring, for instance
$`\mathbb{Z}` or any principal ideal domain. It is the universal coefficient short complex
{name}`CochainComplex.homologyUniversalCoefficientShortComplex` of the Khovanov complex over
{lean}`R` with the module {lean}`S`, with its middle term identified with Khovanov homology over
{lean}`S` by {name}`TauCeti.OrientedPDCode.khovanovHomologyRestrictScalarsIso`. -/
abbrev khovanovHomologyUniversalCoefficientShortComplex (i j : ℤ) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    ((CochainComplex.homologyUniversalCoefficientShortComplex
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))) (D.khovanovComplex hD R j) i).f ≫
      (D.khovanovHomologyRestrictScalarsIso hD f i j).inv)
    ((D.khovanovHomologyRestrictScalarsIso hD f i j).hom ≫
      (CochainComplex.homologyUniversalCoefficientShortComplex
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))) (D.khovanovComplex hD R j) i).g)
    (by simp)

/-- The universal coefficient short complex of the Khovanov complex over {lean}`R` with the module
{lean}`S` is isomorphic to the universal coefficient short complex of Khovanov homology: the
identity on the outer terms, and {name}`TauCeti.OrientedPDCode.khovanovHomologyRestrictScalarsIso`
in the middle. -/
def khovanovHomologyUniversalCoefficientShortComplexIso (i j : ℤ) :
    CochainComplex.homologyUniversalCoefficientShortComplex
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))) (D.khovanovComplex hD R j) i ≅
      D.khovanovHomologyUniversalCoefficientShortComplex hD f i j :=
  ShortComplex.isoMk (Iso.refl _) (D.khovanovHomologyRestrictScalarsIso hD f i j).symm
    (Iso.refl _) (by simp) (by simp)

/-- *The universal coefficient theorem for Khovanov homology.* For a planar oriented code {lean}`D`
and a ring map {lean}`f : R →+* S` from a hereditary ring {lean}`R`, for instance $`\mathbb{Z}` or
any principal ideal domain, the sequence of {lean}`R`-modules

$`0 \to S \otimes_R \operatorname{Kh}^{i,j}(D; R) \to \operatorname{Kh}^{i,j}(D; S) \to \operatorname{Tor}_1^R(S, \operatorname{Kh}^{i+1,j}(D; R)) \to 0`

is exact. -/
theorem khovanovHomologyUniversalCoefficientShortComplex_shortExact (i j : ℤ) :
    (D.khovanovHomologyUniversalCoefficientShortComplex hD f i j).ShortExact :=
  ShortComplex.shortExact_of_iso (D.khovanovHomologyUniversalCoefficientShortComplexIso hD f i j)
    (CochainComplex.homologyUniversalCoefficientShortComplex_shortExact _ _ i)

/-- *The universal coefficient sequence of Khovanov homology splits*, as a sequence of
{lean}`R`-modules:
$`\operatorname{Kh}^{i,j}(D; S) \cong (S \otimes_R \operatorname{Kh}^{i,j}(D; R)) \oplus \operatorname{Tor}_1^R(S, \operatorname{Kh}^{i+1,j}(D; R))`.
The splitting is that of {name}`CochainComplex.homologyUniversalCoefficientShortComplexSplitting`;
it is built from chosen splittings of the cycles of the Khovanov complex over {lean}`R` and need not
be natural. -/
def khovanovHomologyUniversalCoefficientShortComplexSplitting (i j : ℤ) :
    (D.khovanovHomologyUniversalCoefficientShortComplex hD f i j).Splitting :=
  (CochainComplex.homologyUniversalCoefficientShortComplexSplitting _ _ i).ofIso
    (D.khovanovHomologyUniversalCoefficientShortComplexIso hD f i j)

end Hereditary

end TauCeti.OrientedPDCode
