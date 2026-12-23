/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Surjective
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
public import TauCeti.AlgebraicGeometry.VectorBundle.LinearScheme
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal sheaf and the closed embedding of the normal cone

Let $`i : X \longrightarrow Y` be an immersion, with ideal sheaf $`I` of the closed immersion
$`j` ({name (full := AlgebraicGeometry.Scheme.Hom.liftCoborder)}`liftCoborder`) of $`X` into the
open {name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`coborderRange` of $`Y` determined
by $`i`. The _normal sheaf_ of $`i` is the relative spectrum

$`N_X Y = \operatorname{Spec}_X (\operatorname{Sym} (I/I^2))`

of the symmetric algebra of the conormal sheaf $`I/I^2`, the linear scheme $`\mathbb{V}(I/I^2)` of
the conormal sheaf
({forward (full := AlgebraicGeometry.Scheme.Hom.normalSheafOver_eq_linearSpec)}`normalSheafOver_eq_linearSpec`).
It is the abelian cone $`C(I/I^2)` of Behrend and Fantechi and, for a regular immersion, Fulton's
normal bundle.

The identity of $`I/I^2`, which is the degree-one component of the normal cone algebra
$`\bigoplus_n I^n/I^{n+1}`, extends to a morphism of graded algebras

$`\operatorname{Sym}(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}`

({forward (full := AlgebraicGeometry.Scheme.Hom.symmetricAlgebraToNormalConeAlgebra)}`symmetricAlgebraToNormalConeAlgebra`),
and this morphism is surjective: the Rees algebra $`\bigoplus_n I^n` is generated in degree one
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.isGeneratedInDegreeOne_reesAlgebra)}`IdealSheafData.isGeneratedInDegreeOne_reesAlgebra`),
so $`\operatorname{Sym} I \longrightarrow \bigoplus_n I^n` is surjective, and the normal cone
algebra is its pullback along $`j`, as is $`\operatorname{Sym}(I/I^2) = \operatorname{Sym}(j^* I)`.
Taking relative spectra, the normal cone is a closed subscheme of the normal sheaf:

$`C_X Y \hookrightarrow N_X Y`

over $`X`
({forward (full := AlgebraicGeometry.Scheme.Hom.isClosedImmersion_normalConeToNormalSheaf)}`isClosedImmersion_normalConeToNormalSheaf`),
the relative spectrum of the morphism of direct sums underlying
{forward (full := AlgebraicGeometry.Scheme.Hom.symmetricAlgebraToNormalConeAlgebra)}`symmetricAlgebraToNormalConeAlgebra`.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.symmetricAlgebraToNormalConeAlgebra` $`i`: the surjection
  of graded algebras $`\operatorname{Sym}(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}`.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalSheafOver` $`i`: the normal sheaf
  $`\operatorname{Spec}_X (\operatorname{Sym} (I/I^2))`, as an affine scheme over $`X`, and
  {forward}`AlgebraicGeometry.Scheme.Hom.normalSheaf` $`i` with its projection
  {forward}`AlgebraicGeometry.Scheme.Hom.normalSheafToBase` $`i`.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeToNormalSheafOver` $`i` and
  {forward}`AlgebraicGeometry.Scheme.Hom.normalConeToNormalSheaf` $`i`: the embedding
  $`C_X Y \longrightarrow N_X Y` of the normal cone into the normal sheaf, over $`X`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.epi_toQuasicoherentAlgebra_map_symmetricAlgebraToNormalConeAlgebra`:
  the morphism of direct sums
  $`\bigoplus_n \operatorname{Sym}^n(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}` is an
  epimorphism.
* {forward}`AlgebraicGeometry.Scheme.Hom.epi_symmetricAlgebraToNormalConeAlgebra_hom`: so is each
  homogeneous component $`\operatorname{Sym}^n (I/I^2) \longrightarrow I^n/I^{n+1}`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isClosedImmersion_normalConeToNormalSheaf`: the normal cone
  is a closed subscheme of the normal sheaf.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeToNormalSheaf_normalSheafToBase`: the embedding
  is a morphism over $`X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isEmpty_normalSheaf`: an immersion with empty source has
  empty normal sheaf.

## References

* K. Behrend and B. Fantechi, _The intrinsic normal cone_, Invent. Math. 128 (1997), §1, where the
  normal sheaf $`N_{X/Y} = C(I/I^2)` and the closed embedding $`C_{X/Y} \hookrightarrow N_{X/Y}`
  appear.
* W. Fulton, _Intersection Theory_, 2nd ed., §4.1 and Appendix B.6.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry GradedQuasicoherentAlgebra

noncomputable section

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]

/-- The morphism of graded algebras
$`\operatorname{Sym}(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}` extending the identification of
the conormal sheaf $`I/I^2` with the degree-one component of the normal cone algebra
({name}`conormal_eq_degreeOne`). It is surjective
({forward}`epi_toQuasicoherentAlgebra_map_symmetricAlgebraToNormalConeAlgebra`). -/
def symmetricAlgebraToNormalConeAlgebra :
    (gradedSymmetricAlgebra X).obj i.conormal ⟶ i.normalConeAlgebra :=
  gradedSymmetricAlgebraLift (eqToHom i.conormal_eq_degreeOne)

/-- $`\operatorname{Sym}(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}` is the extension to the
symmetric algebra of the identification of $`I/I^2` with the degree-one component of the normal cone
algebra. -/
theorem symmetricAlgebraToNormalConeAlgebra_def :
    i.symmetricAlgebraToNormalConeAlgebra =
      gradedSymmetricAlgebraLift (eqToHom i.conormal_eq_degreeOne) :=
  (rfl)

/-- In degree one, $`\operatorname{Sym}(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}` is the
identification $`\operatorname{Sym}^1 (I/I^2) \cong I/I^2` followed by the identification of
$`I/I^2` with the degree-one component of the normal cone algebra. -/
@[simp]
theorem degreeOne_map_symmetricAlgebraToNormalConeAlgebra :
    degreeOne.map i.symmetricAlgebraToNormalConeAlgebra =
      (gradedSymmetricAlgebraDegreeOneIso X).hom.app i.conormal ≫
        eqToHom i.conormal_eq_degreeOne :=
  ((gradedSymmetricAlgebraDegreeOneIso X).app i.conormal).inv_comp_eq.mp
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift _)

/-- *$`\operatorname{Sym}(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}` is surjective.* The
morphism of direct sums
$`\bigoplus_n \operatorname{Sym}^n(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}` is an epimorphism
of module sheaves: it is the pullback along $`j` ({lean}`i.liftCoborder`) of
$`\bigoplus_n \operatorname{Sym}^n I \longrightarrow \bigoplus_n I^n`, which is surjective because
the Rees algebra is generated in degree one. -/
instance epi_toQuasicoherentAlgebra_map_symmetricAlgebraToNormalConeAlgebra :
    Epi (toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).hom.hom.hom := by
  have h : Epi (toQuasicoherentAlgebra.map
      (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj i.normalConeAlgebra)))).hom.hom.hom := by
    rw [normalConeAlgebra_def]
    exact epi_toQuasicoherentAlgebra_map_gradedSymmetricAlgebraLift_pullback _ _
      (epi_toQuasicoherentAlgebra_map_gradedSymmetricAlgebraLift _
        i.liftCoborder.ker.isGeneratedInDegreeOne_reesAlgebra)
  -- The extension of the identification `I/I² = (⨁ₙ Iⁿ/Iⁿ⁺¹)₁` is the extension of the identity.
  have key {F : QuasicoherentSheaf X} (e : F = degreeOne.obj i.normalConeAlgebra) :
      Epi (toQuasicoherentAlgebra.map (gradedSymmetricAlgebraLift (eqToHom e))).hom.hom.hom := by
    subst e
    exact h
  exact key _

/-- Every homogeneous component $`\operatorname{Sym}^n (I/I^2) \longrightarrow I^n/I^{n+1}` of
{name}`symmetricAlgebraToNormalConeAlgebra` is an epimorphism: it is a retract of the epimorphism of
direct sums $`\bigoplus_n \operatorname{Sym}^n(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}`. -/
theorem epi_symmetricAlgebraToNormalConeAlgebra_hom (n : ℕ) :
    Epi (i.symmetricAlgebraToNormalConeAlgebra.hom.hom.hom n) := by
  -- `πTotal` is typed in `X.Modules` and the components in `SheafOfModules X.ringCatSheaf`, so
  -- the instances are passed explicitly.
  have hπ : IsSplitEpi (πTotal i.normalConeAlgebra n) :=
    .mk' ⟨_, ιTotal_πTotal_self _ n⟩
  have hc := @epi_comp _ _ _ _ _ _
    i.epi_toQuasicoherentAlgebra_map_symmetricAlgebraToNormalConeAlgebra _
    (@IsSplitEpi.epi _ _ _ _ _ hπ)
  rw [toQuasicoherentAlgebra_map_πTotal] at hc
  exact @epi_of_epi _ _ _ _ _ _ _ hc

/-- The normal sheaf $`N_X Y = \operatorname{Spec}_X (\operatorname{Sym} (I/I^2))` of an immersion
$`i : X \longrightarrow Y`, as an affine scheme over {lean}`X`: the relative spectrum of the
symmetric algebra of the conormal sheaf. -/
@[expose]
def normalSheafOver : AffineSchemeOver X :=
  (relativeSpec X).obj (op ((symmetricAlgebra X).obj i.conormal))

/-- The normal sheaf over {lean}`X` is the relative spectrum of the symmetric algebra of the
conormal sheaf. -/
theorem normalSheafOver_def :
    i.normalSheafOver = (relativeSpec X).obj (op ((symmetricAlgebra X).obj i.conormal)) :=
  (rfl)

/-- The normal sheaf over {lean}`X` is the linear scheme $`\mathbb{V}(I/I^2)` of the conormal sheaf,
with its grading forgotten. -/
theorem normalSheafOver_eq_linearSpec :
    i.normalSheafOver =
      (QuasicoherentLinearScheme.forget X).obj ((linearSpec X).obj (op i.conormal)) :=
  (rfl)

/-- The normal sheaf $`N_X Y = \operatorname{Spec}_X (\operatorname{Sym} (I/I^2))` of an immersion
$`i : X \longrightarrow Y`. -/
@[expose]
def normalSheaf : Scheme.{u} :=
  i.normalSheafOver.left

/-- The projection $`N_X Y \longrightarrow X` of the normal sheaf. -/
@[expose]
def normalSheafToBase : i.normalSheaf ⟶ X :=
  i.normalSheafOver.hom

/-- The normal sheaf is the relative spectrum of the symmetric algebra of the conormal sheaf. -/
theorem normalSheaf_eq_relativeSpec :
    i.normalSheaf = ((symmetricAlgebra X).obj i.conormal).obj.relativeSpec :=
  (rfl)

/-- The projection of the normal sheaf is the structure morphism of the relative spectrum. -/
theorem normalSheafToBase_eq_relativeSpecToBase :
    i.normalSheafToBase = ((symmetricAlgebra X).obj i.conormal).obj.relativeSpecToBase :=
  (rfl)

/-- The projection of the normal sheaf is affine. -/
instance isAffineHom_normalSheafToBase : IsAffineHom i.normalSheafToBase :=
  inferInstanceAs (IsAffineHom i.normalSheafOver.hom)

/-- An immersion with empty source has empty normal sheaf, which lies over the source. -/
instance isEmpty_normalSheaf [IsEmpty X] : IsEmpty i.normalSheaf :=
  ⟨fun x ↦ isEmptyElim (i.normalSheafToBase x)⟩

/-- The embedding $`C_X Y \longrightarrow N_X Y` of the normal cone into the normal sheaf, as a
morphism of affine schemes over {lean}`X`: the relative spectrum of
$`\operatorname{Sym}(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}`. -/
def normalConeToNormalSheafOver : i.normalConeOver ⟶ i.normalSheafOver :=
  (relativeSpec X).map (toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op

/-- The embedding of the normal cone into the normal sheaf, over {lean}`X`, is the relative spectrum
of the morphism of direct sums
$`\bigoplus_n \operatorname{Sym}^n(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}`. -/
theorem normalConeToNormalSheafOver_def :
    i.normalConeToNormalSheafOver =
      (relativeSpec X).map (toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op :=
  (rfl)

/-- The embedding $`C_X Y \longrightarrow N_X Y` of the normal cone into the normal sheaf. -/
def normalConeToNormalSheaf : i.normalCone ⟶ i.normalSheaf :=
  i.normalConeToNormalSheafOver.left

/-- The underlying scheme morphism of the embedding over {lean}`X` is
{name}`normalConeToNormalSheaf`. -/
@[simp]
theorem normalConeToNormalSheafOver_left :
    i.normalConeToNormalSheafOver.left = i.normalConeToNormalSheaf :=
  (rfl)

/-- The embedding of the normal cone into the normal sheaf is the relative spectrum of the morphism
of direct sums $`\bigoplus_n \operatorname{Sym}^n(I/I^2) \longrightarrow \bigoplus_n I^n/I^{n+1}`.
-/
theorem normalConeToNormalSheaf_eq_relativeSpecMap :
    i.normalConeToNormalSheaf =
      CommMon.relativeSpecMap
        (toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).hom :=
  (rfl)

/-- The embedding of the normal cone into the normal sheaf is a morphism over {lean}`X`. -/
@[reassoc (attr := simp)]
theorem normalConeToNormalSheaf_normalSheafToBase :
    i.normalConeToNormalSheaf ≫ i.normalSheafToBase = i.normalConeToBase :=
  CommMon.relativeSpecMap_relativeSpecToBase _

/-- *The normal cone is a closed subscheme of the normal sheaf.* For an immersion
$`i : X \longrightarrow Y`, the embedding
$`C_X Y = \operatorname{Spec}_X\left(\bigoplus_n I^n/I^{n+1}\right) \longrightarrow \operatorname{Spec}_X(\operatorname{Sym}(I/I^2)) = N_X Y`
is a closed immersion. -/
instance isClosedImmersion_normalConeToNormalSheaf :
    IsClosedImmersion i.normalConeToNormalSheaf := by
  rw [normalConeToNormalSheaf_eq_relativeSpecMap]
  exact CommMon.isClosedImmersion_relativeSpecMap_of_epi _

end

end AlgebraicGeometry.Scheme.Hom
