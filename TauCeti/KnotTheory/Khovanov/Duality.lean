/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Dimension
public import TauCeti.Algebra.Homology.LinearHomComplex.Single
public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.Khovanov.Mirror
import Mathlib.Algebra.Category.ModuleCat.Injective
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality of Khovanov homology under mirroring

The normalized Khovanov complex of the mirror $`\operatorname{mirror}(D)` of a planar oriented code
$`D` in quantum degree $`j` is the dual $`\operatorname{Hom}(C(D)_{-j}, R)` of the Khovanov complex
of $`D` in quantum degree $`-j` ({name}`TauCeti.OrientedPDCode.khovanovComplexMirrorIso`). The
universal coefficient sequence of a dual complex
({module}`TauCeti.Algebra.Homology.LinearHomComplex.Single`) turns this into statements about
Khovanov homology. The Kronecker map

from $`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R)` to
$`\operatorname{Hom}(\operatorname{Kh}^{-i,-j}(D; R), R)`, which is $`R`-linear,

evaluates a class of the mirror on classes of $`D` through the Frobenius pairing of complementary
states ({forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorKronecker`).

* Over a self-injective coefficient ring, for instance a field, it is an isomorphism:
  $`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R)` is the dual of
  $`\operatorname{Kh}^{-i,-j}(D; R)`
  ({forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorEquivDual`).
* Over a hereditary coefficient ring, for instance $`\mathbb{Z}`, it is surjective with kernel
  $`\operatorname{Ext}^1(\operatorname{Kh}^{1-i,-j}(D; R), R)`: the sequence

  $`0 \to \operatorname{Ext}^1(\operatorname{Kh}^{1-i,-j}(D; R), R) \to \operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R) \to \operatorname{Hom}(\operatorname{Kh}^{-i,-j}(D; R), R) \to 0`

  is exact. Over $`\mathbb{Z}`, the quotient
  $`\operatorname{Hom}(\operatorname{Kh}^{-i,-j}(D), \mathbb{Z})` of
  $`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D))` only sees the free part of
  $`\operatorname{Kh}^{-i,-j}(D)`, while the submodule
  $`\operatorname{Ext}^1(\operatorname{Kh}^{1-i,-j}(D), \mathbb{Z})` only sees the torsion of
  $`\operatorname{Kh}^{1-i,-j}(D)`, which is one cochain degree higher.

## Main definitions and results

* {forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorKronecker`: the Kronecker map of the
  mirror, characterized by
  {forward}`TauCeti.OrientedPDCode.homologyπ_khovanovHomologyMirrorKronecker`.
* {forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorKronecker_bijective` and
  {forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorEquivDual`: duality over a self-injective
  ring.
* {forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorExtToHomology`, characterized by
  {forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorExtToHomology_extClass_comp_mk₀`,
  {forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorExtToHomology_injective`,
  {forward}`TauCeti.OrientedPDCode.exact_khovanovHomologyMirrorExtToHomology_khovanovHomologyMirrorKronecker`
  and {forward}`TauCeti.OrientedPDCode.khovanovHomologyMirrorKronecker_surjective`: the short exact
  sequence over a hereditary ring.

## References

* M. Khovanov, _A categorification of the Jones polynomial_, Duke Math. J. 101 (2000), §7.3.
* D. Bar-Natan, _On Khovanov's categorification of the Jones polynomial_,
  Algebr. Geom. Topol. 2 (2002), §3.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian CochainComplex

namespace TauCeti.OrientedPDCode

universe u

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  (hD' : D.mirror.toPDCode.IsPlanar) (R : Type u) [CommRing R]

/-- Khovanov homology of the mirror is the cohomology of the dual of the Khovanov complex of
{lean}`D`, through {name}`TauCeti.OrientedPDCode.khovanovComplexMirrorIso`. -/
private def mirrorHomologyEquiv (i j : ℤ) :
    D.mirror.khovanovHomology hD' R i j ≃ₗ[R]
      (linearHomComplex R (D.khovanovComplex hD R (-j))
        ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))).homology i :=
  ((homologyFunctor _ _ i).mapIso (D.khovanovComplexMirrorIso hD R j hD')).toLinearEquiv

/-- *The Kronecker map of the mirror*: Khovanov homology of the mirror {lean}`D.mirror` in bidegree
$`(i, j)` maps to the linear forms on Khovanov homology of {lean}`D` in bidegree $`(-i, -j)`. A
cocycle of the mirror complex is identified with a cocycle of the dual complex
$`\operatorname{Hom}(C(D)_{-j}, R)` by {name}`TauCeti.OrientedPDCode.khovanovComplexMirrorIso`,
which is a linear form on $`C(D)^{-i}_{-j}` vanishing on coboundaries; its restriction to cocycles
descends to homology ({forward}`TauCeti.OrientedPDCode.homologyπ_khovanovHomologyMirrorKronecker`).
-/
def khovanovHomologyMirrorKronecker (i j : ℤ) :
    D.mirror.khovanovHomology hD' R i j →ₗ[R]
      (D.khovanovHomology hD R (-i) (-j) ⟶ ModuleCat.of R R) :=
  linearHomComplexSingleKronecker R _ _ i ∘ₗ (mirrorHomologyEquiv D hD hD' R i j).toLinearMap

/-- *The Kronecker map of the mirror on classes*: the class of a cocycle {lean}`z` of the mirror
complex evaluates on the class of a cocycle of {lean}`D` of degree $`-i` as the linear form
$`C(D)^{-i}_{-j} \longrightarrow R` underlying the image of {lean}`z` under the mirror isomorphism,
which {name}`TauCeti.OrientedPDCode.khovanovComplexMirrorIso_hom_f_apply` computes by the Frobenius
pairing of complementary states. -/
@[reassoc (attr := simp)]
lemma homologyπ_khovanovHomologyMirrorKronecker (i j : ℤ)
    (z : (D.mirror.khovanovComplex hD' R j).cycles i) :
    (D.khovanovComplex hD R (-j)).homologyπ (-i) ≫
        D.khovanovHomologyMirrorKronecker hD hD' R i j
          ((D.mirror.khovanovComplex hD' R j).homologyπ i z) =
      (D.khovanovComplex hD R (-j)).iCycles (-i) ≫
        HomComplex.Cochain.toSingleEquiv (neg_add_cancel i)
          ((D.khovanovComplexMirrorIso hD R j hD').hom.f i
            ((D.mirror.khovanovComplex hD' R j).iCycles i z)) := by
  simp [khovanovHomologyMirrorKronecker, mirrorHomologyEquiv, moduleCat_homologyMap_homologyπ,
    moduleCat_iCycles_cyclesMap_apply, -linearHomComplex_X]

section Injective

variable [Module.Injective R R]

/-- *Duality of Khovanov homology under mirroring* over a self-injective coefficient ring, for
instance a field: the $`R`-linear Kronecker map
$`\mathrm{Kh}^{i,j}(D^{\mathrm{mirror}}; R) \to_{R} \operatorname{Hom}_R(\mathrm{Kh}^{-i,-j}(D; R), R)`
is bijective. -/
theorem khovanovHomologyMirrorKronecker_bijective (i j : ℤ) :
    Function.Bijective (D.khovanovHomologyMirrorKronecker hD hD' R i j) := by
  have := Module.injective_object_of_injective_module R R
  rw [khovanovHomologyMirrorKronecker, LinearMap.coe_comp]
  exact (linearHomComplexSingleKronecker_bijective _ _ i).comp (LinearEquiv.bijective _)

/-- *Khovanov homology of the mirror is the dual of Khovanov homology* over a self-injective
coefficient ring {lean}`R`, for instance a field ({name}`Module.injective_of_isSemisimpleRing`):
$`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R) \simeq_{R} \operatorname{Hom}(\operatorname{Kh}^{-i,-j}(D; R), R)`
(an $`R`-linear isomorphism), given by the Kronecker map
{name}`TauCeti.OrientedPDCode.khovanovHomologyMirrorKronecker`. -/
def khovanovHomologyMirrorEquivDual (i j : ℤ) :
    D.mirror.khovanovHomology hD' R i j ≃ₗ[R] Module.Dual R (D.khovanovHomology hD R (-i) (-j)) :=
  (LinearEquiv.ofBijective _ (D.khovanovHomologyMirrorKronecker_bijective hD hD' R i j)).trans
    ModuleCat.homLinearEquiv

/-- The duality {name}`TauCeti.OrientedPDCode.khovanovHomologyMirrorEquivDual` is the Kronecker map,
read as a linear form. -/
@[simp]
lemma khovanovHomologyMirrorEquivDual_apply (i j : ℤ) (x : D.mirror.khovanovHomology hD' R i j) :
    D.khovanovHomologyMirrorEquivDual hD hD' R i j x =
      (D.khovanovHomologyMirrorKronecker hD hD' R i j x).hom :=
  (rfl)

end Injective

section Hereditary

variable [∀ V : ModuleCat.{u} R, HasProjectiveDimensionLE V 1]

/-- *The $`\operatorname{Ext}` term of the mirror duality sequence* over a hereditary coefficient
ring {lean}`R`, for instance $`\mathbb{Z}` or any principal ideal domain: the {lean}`R`-linear map
from $`\operatorname{Ext}^1(\operatorname{Kh}^{1-i,-j}(D; R), R)` to
$`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R)`. It is the $`\operatorname{Ext}^1` term of
the universal coefficient sequence of the dual complex
({name}`CochainComplex.linearHomComplexSingleExtToHomology`) transported along the mirror
isomorphism {name}`TauCeti.OrientedPDCode.khovanovComplexMirrorIso`. -/
def khovanovHomologyMirrorExtToHomology (i j : ℤ) :
    Ext.{u} (D.khovanovHomology hD R (1 - i) (-j)) (ModuleCat.of R R) 1 →ₗ[R]
      D.mirror.khovanovHomology hD' R i j :=
  (mirrorHomologyEquiv D hD hD' R i j).symm.toLinearMap ∘ₗ
    linearHomComplexSingleExtToHomology R _ _ i

/-- *The characterization of {name}`TauCeti.OrientedPDCode.khovanovHomologyMirrorExtToHomology`*:
the class in $`\operatorname{Ext}^1(\operatorname{Kh}^{1-i,-j}(D; R), R)` of a linear form {lean}`β`
on the coboundaries of $`C(D)_{-j}` in cochain degree $`1 - i` goes to the class of a cocycle
{lean}`z` of the mirror complex whose linear form on $`C(D)^{-i}_{-j}`, under the mirror isomorphism
{name}`TauCeti.OrientedPDCode.khovanovComplexMirrorIso`, is the differential followed by {lean}`β`.
-/
lemma khovanovHomologyMirrorExtToHomology_extClass_comp_mk₀ (i j : ℤ)
    (β : kernel ((D.khovanovComplex hD R (-j)).homologyπ (1 - i)) ⟶ ModuleCat.of R R)
    (z : (D.mirror.khovanovComplex hD' R j).cycles i)
    (hz : HomComplex.Cochain.toSingleEquiv (neg_add_cancel i)
        ((D.khovanovComplexMirrorIso hD R j hD').hom.f i
          ((D.mirror.khovanovComplex hD' R j).iCycles i z)) =
      (D.khovanovComplex hD R (-j)).toBoundaries (-i) (1 - i) ≫ β) :
    D.khovanovHomologyMirrorExtToHomology hD hD' R i j
        ((TauCeti.kernelSequence_shortExact
          ((D.khovanovComplex hD R (-j)).homologyπ (1 - i))).extClass.comp (Ext.mk₀ β)
          (add_zero 1)) =
      (D.mirror.khovanovComplex hD' R j).homologyπ i z := by
  refine (LinearEquiv.symm_apply_eq (mirrorHomologyEquiv D hD hD' R i j)).2
    ((linearHomComplexSingleExtToHomology_extClass_comp_mk₀ _ _ i β _ ?_).trans
      (moduleCat_homologyMap_homologyπ _ i z).symm)
  rw [moduleCat_iCycles_cyclesMap_apply, hz]

/-- *Injectivity in the mirror duality sequence*: over a hereditary coefficient ring the map from
$`\operatorname{Ext}^1(\operatorname{Kh}^{1-i,-j}(D; R), R)` to
$`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R)` is injective. -/
theorem khovanovHomologyMirrorExtToHomology_injective (i j : ℤ) :
    Function.Injective (D.khovanovHomologyMirrorExtToHomology hD hD' R i j) := by
  rw [khovanovHomologyMirrorExtToHomology, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp (linearHomComplexSingleExtToHomology_injective _ _ i)

/-- *Exactness in the middle of the mirror duality sequence*: over a hereditary coefficient ring, a
class in $`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R)` evaluates to zero on
$`\operatorname{Kh}^{-i,-j}(D; R)` exactly when it comes from
$`\operatorname{Ext}^1(\operatorname{Kh}^{1-i,-j}(D; R), R)`. -/
theorem exact_khovanovHomologyMirrorExtToHomology_khovanovHomologyMirrorKronecker (i j : ℤ) :
    Function.Exact (D.khovanovHomologyMirrorExtToHomology hD hD' R i j)
      (D.khovanovHomologyMirrorKronecker hD hD' R i j) := by
  rw [khovanovHomologyMirrorExtToHomology, khovanovHomologyMirrorKronecker,
    LinearEquiv.conj_symm_exact_iff_exact]
  exact exact_linearHomComplexSingleExtToHomology_linearHomComplexSingleKronecker _ _ i

/-- *Surjectivity in the mirror duality sequence*: over a hereditary coefficient ring every linear
form on $`\operatorname{Kh}^{-i,-j}(D; R)` is the evaluation of a class of
$`\operatorname{Kh}^{i,j}(\operatorname{mirror}(D); R)`. -/
theorem khovanovHomologyMirrorKronecker_surjective (i j : ℤ) :
    Function.Surjective (D.khovanovHomologyMirrorKronecker hD hD' R i j) := by
  rw [khovanovHomologyMirrorKronecker, LinearMap.coe_comp]
  exact (linearHomComplexSingleKronecker_surjective _ _ i).comp (LinearEquiv.surjective _)

end Hereditary

end TauCeti.OrientedPDCode
