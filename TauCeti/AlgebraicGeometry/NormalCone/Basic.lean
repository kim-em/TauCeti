/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The conormal sheaf and the normal cone

Let $`i : X \longrightarrow Y` be an immersion. It factors as a closed immersion
$`j = \operatorname{liftCoborder}(i)` of $`X` into the open subscheme
$`U = \operatorname{coborderRange}(i)` of $`Y`, the largest open in which $`X` is closed, followed
by the inclusion $`U \longrightarrow Y`. Let $`I = \ker j \subseteq \mathcal{O}_U` be the ideal
sheaf of $`X` in $`U`; for a closed immersion $`U = Y` and $`I` is the ideal sheaf of $`X` in $`Y`.
Pulling back the Rees algebra $`\bigoplus_n I^n` of $`I` along $`j` gives the graded quasi-coherent
$`\mathcal{O}_X`-algebra

$`j^*(\bigoplus_n I^n) = \bigoplus_n j^* I^n = \bigoplus_n I^n/I^{n+1}`,

the _normal cone algebra_ of $`i`, which is the associated graded algebra of $`I`, read as an
algebra on $`X`. Its degree-zero component is $`j^* I^0 = j^* \mathcal{O}_U = \mathcal{O}_X`
({forward (full := AlgebraicGeometry.Scheme.Hom.isIso_one_normalConeAlgebra)}`isIso_one_normalConeAlgebra`)
and its degree-one component is the _conormal sheaf_ $`j^* I = I/I^2` of $`i` (Stacks, Tag 01R1).
The _normal cone_ of $`i` is the relative spectrum

$`C_X Y = \operatorname{Spec}_X(\bigoplus_n I^n/I^{n+1})`,

an affine scheme over $`X`; this is Fulton's normal cone.

The normal cone is the linear approximation of $`Y` along $`X` used in intersection theory: the
deformation to the normal cone degenerates $`i` to the zero section $`X \longrightarrow C_X Y`, and
for a regular immersion $`C_X Y` is the normal bundle
$`\operatorname{Spec}_X (\operatorname{Sym} (I/I^2))`, a vector bundle whose dual is the conormal
sheaf.

Working in $`U` rather than $`Y` makes these constructions correct for every immersion: the ideal
sheaf $`\ker i \subseteq \mathcal{O}_Y` of the scheme-theoretic image restricts to $`I` on $`U` when
$`i` is quasi-compact, but need not do so in general. For a quasi-compact immersion, in particular a
closed immersion, the components are therefore the pullbacks $`i^*(\ker i)^n` along $`i` itself
({forward (full := AlgebraicGeometry.Scheme.Hom.normalConeAlgebraObjXIsoPullbackKerPow)}`normalConeAlgebraObjXIsoPullbackKerPow`,
{forward (full := AlgebraicGeometry.Scheme.Hom.conormalObjIsoPullbackKer)}`conormalObjIsoPullbackKer`).

Defining the normal cone algebra as a pullback of the Rees algebra makes it a graded
quasi-coherent algebra on $`X` directly, with its algebra structure transported from that of
$`\bigoplus_n I^n` by the strong monoidal pullback of quasi-coherent sheaves.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeAlgebra` of $`i`: the graded quasi-coherent
  $`\mathcal{O}_X`-algebra $`\bigoplus_n j^* I^n = \bigoplus_n I^n/I^{n+1}`.
* {forward}`AlgebraicGeometry.Scheme.Hom.conormal` of $`i`: the conormal sheaf $`j^* I = I/I^2`, as
  a quasi-coherent sheaf on $`X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeOver` of $`i`: the normal cone
  $`\operatorname{Spec}_X(\bigoplus_n I^n/I^{n+1})`, as an affine scheme over $`X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalCone` of $`i` and
  {forward}`AlgebraicGeometry.Scheme.Hom.normalConeToBase` of $`i`: the normal cone and its
  projection to $`X`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeAlgebra_obj_X`: the homogeneous components of the
  normal cone algebra are the pullbacks $`j^* I^n`, and
  {forward (full := AlgebraicGeometry.Scheme.Hom.one_normalConeAlgebra)}`one_normalConeAlgebra` and
  {forward (full := AlgebraicGeometry.Scheme.Hom.mul_normalConeAlgebra)}`mul_normalConeAlgebra`: its
  unit and multiplication are the pullbacks of those of $`\bigoplus_n I^n`.
* {forward}`AlgebraicGeometry.Scheme.Hom.conormal_obj`: the conormal sheaf is the pullback $`j^* I`,
  and {forward}`AlgebraicGeometry.Scheme.Hom.conormal_eq_degreeOne`: it is the degree-one component
  of the normal cone algebra.
* {forward}`AlgebraicGeometry.Scheme.Hom.normalConeAlgebraObjXIsoPullbackKerPow` and
  {forward}`AlgebraicGeometry.Scheme.Hom.conormalObjIsoPullbackKer`: for a quasi-compact immersion,
  for instance a closed immersion, these components are $`i^*(\ker i)^n` and $`i^*(\ker i)`, with
  the comparison morphisms described by the lemmas
  {forward}`AlgebraicGeometry.Scheme.Hom.normalConeAlgebraObjXIsoPullbackKerPow_hom`,
  {forward}`AlgebraicGeometry.Scheme.Hom.normalConeAlgebraObjXIsoPullbackKerPow_inv`,
  {forward}`AlgebraicGeometry.Scheme.Hom.conormalObjIsoPullbackKer_hom` and
  {forward}`AlgebraicGeometry.Scheme.Hom.conormalObjIsoPullbackKer_inv`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_one_normalConeAlgebra`: the unit
  $`\mathcal{O}_X \longrightarrow j^* I^0` is an isomorphism.
* {forward}`AlgebraicGeometry.Scheme.Hom.isAffineHom_normalConeToBase`: the projection of the normal
  cone is affine.
* {forward}`AlgebraicGeometry.Scheme.Hom.isEmpty_normalCone`: an immersion with empty source has
  empty normal cone.
* {forward}`AlgebraicGeometry.Scheme.Hom.isZero_conormal`: an open immersion, for instance an
  isomorphism, has zero conormal sheaf; more generally all positive-degree components of its normal
  cone algebra vanish
  ({forward (full := AlgebraicGeometry.Scheme.Hom.isZero_normalConeAlgebra_obj_X)}`isZero_normalConeAlgebra_obj_X`).

## References

* W. Fulton, _Intersection Theory_, 2nd ed., §4.1 and Appendix B.6.
* [The Stacks Project, Tag 01R1](https://stacks.math.columbia.edu/tag/01R1): the conormal sheaf
  of an immersion.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

noncomputable section

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]

/-- The normal cone algebra $`\bigoplus_n I^n/I^{n+1}` of an immersion $`i : X \longrightarrow Y`,
where $`I` is the ideal sheaf of the closed immersion $`j = \operatorname{liftCoborder}(i)` of
{lean}`X` into the open {lean}`i.coborderRange` of {lean}`Y`: the pullback $`\bigoplus_n j^* I^n`
along $`j` of the Rees algebra $`\bigoplus_n I^n` ({forward}`normalConeAlgebra_def`), i.e. the
associated graded algebra of $`I`, as an algebra on {lean}`X`. -/
def normalConeAlgebra : GradedQuasicoherentAlgebra X :=
  (GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj i.liftCoborder.ker.reesAlgebra

/-- The normal cone algebra is the pullback along {lean}`i.liftCoborder` of the Rees algebra of the
ideal sheaf {lean}`ker i.liftCoborder`. -/
theorem normalConeAlgebra_def :
    i.normalConeAlgebra =
      (GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj i.liftCoborder.ker.reesAlgebra :=
  (rfl)

/-- The homogeneous components of the normal cone algebra are the pullbacks $`j^* I^n` of the
powers of the ideal sheaf $`I = \ker j` of $`j = \operatorname{liftCoborder}(i)`. -/
@[simp]
theorem normalConeAlgebra_obj_X (n : ℕ) :
    i.normalConeAlgebra.obj.X n =
      (Scheme.Modules.pullback i.liftCoborder).obj (i.liftCoborder.ker ^ n).sheaf := by
  rw [normalConeAlgebra_def, GradedQuasicoherentAlgebra.pullback_obj_obj_X,
    IdealSheafData.reesAlgebra_obj_X]

/-- The unit of the normal cone algebra is the pullback along $`j = \operatorname{liftCoborder}(i)`
of the unit of the Rees algebra of $`I = \ker j` ({name}`IdealSheafData.one_reesAlgebra`), preceded
by $`\mathcal{O}_X \cong j^* \mathcal{O}_U`. The final transport identifies
$`j^*\big((\bigoplus_n I^n)_0\big)` with the degree-zero component of the normal cone algebra, by
{name}`normalConeAlgebra_def` and {name}`GradedQuasicoherentAlgebra.pullback_obj_obj_X`. -/
@[simp]
theorem one_normalConeAlgebra :
    i.normalConeAlgebra.obj.toMon.one =
      (Scheme.Modules.pullbackObjUnitIso i.liftCoborder).inv ≫
        (Scheme.Modules.pullback i.liftCoborder).map
          i.liftCoborder.ker.reesAlgebra.obj.toMon.one ≫
          eqToHom (by
            rw [normalConeAlgebra_def]
            exact (GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _).symm) :=
  GradedQuasicoherentAlgebra.pullback_obj_one _ _

open MonoidalCategory Functor.OplaxMonoidal in
/-- The homogeneous multiplication of the normal cone algebra is the pullback along
$`j = \operatorname{liftCoborder}(i)` of that of the Rees algebra of $`I = \ker j`
({name}`IdealSheafData.mul_reesAlgebra`), preceded by the inverse of the tensor comparison {name}`δ`
for $`j^*` on the components $`(\bigoplus_n I^n)_m` and $`(\bigoplus_n I^n)_n`. The transports
identify the components of the normal cone algebra with $`j^*\big((\bigoplus_n I^n)_{\_}\big)`, by
{name}`normalConeAlgebra_def` and {name}`GradedQuasicoherentAlgebra.pullback_obj_obj_X`. -/
@[simp]
theorem mul_normalConeAlgebra (m n : ℕ) :
    i.normalConeAlgebra.obj.toMon.mul m n =
      (eqToHom (by
          rw [normalConeAlgebra_def]
          exact GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _) ⊗ₘ
        eqToHom (by
          rw [normalConeAlgebra_def]
          exact GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _)) ≫
        inv (δ (Scheme.Modules.pullback i.liftCoborder)
          (i.liftCoborder.ker.reesAlgebra.obj.X m) (i.liftCoborder.ker.reesAlgebra.obj.X n)) ≫
          (Scheme.Modules.pullback i.liftCoborder).map
            (i.liftCoborder.ker.reesAlgebra.obj.toMon.mul m n) ≫
            eqToHom (by
              rw [normalConeAlgebra_def]
              exact (GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _).symm) :=
  GradedQuasicoherentAlgebra.pullback_obj_mul _ _ m n

/-- The unit $`\mathcal{O}_X \longrightarrow j^* I^0` of the normal cone algebra is an isomorphism:
$`I^0 = \mathcal{O}_U`, so the degree-zero component $`j^* I^0` of the normal cone algebra is
$`j^* \mathcal{O}_U = \mathcal{O}_X`. -/
instance isIso_one_normalConeAlgebra : IsIso i.normalConeAlgebra.obj.toMon.one :=
  inferInstanceAs (IsIso ((GradedQuasicoherentAlgebra.pullback i.liftCoborder).obj
    i.liftCoborder.ker.reesAlgebra).obj.toMon.one)

/-- The conormal sheaf $`j^* I = I/I^2` of an immersion $`i : X \longrightarrow Y`, where $`I` is
the ideal sheaf of the closed immersion $`j` = {name}`AlgebraicGeometry.Scheme.Hom.liftCoborder` of
$`i` (Stacks, Tag 01R1), as a quasi-coherent sheaf on {lean}`X`. It is the degree-one component of
the normal cone algebra ({forward}`conormal_eq_degreeOne`). -/
def conormal : QuasicoherentSheaf X :=
  (GradedQuasicoherentAlgebra.degree 1).obj i.normalConeAlgebra

/-- The conormal sheaf is the degree-one component of the normal cone algebra. -/
theorem conormal_eq_degreeOne :
    i.conormal = GradedQuasicoherentAlgebra.degreeOne.obj i.normalConeAlgebra :=
  (rfl)

/-- The underlying module of the conormal sheaf is the pullback $`j^* I` of the ideal sheaf
$`I = \ker j` of $`j = \operatorname{liftCoborder}(i)`. -/
@[simp]
theorem conormal_obj :
    i.conormal.obj = (Scheme.Modules.pullback i.liftCoborder).obj i.liftCoborder.ker.sheaf := by
  rw [conormal_eq_degreeOne, GradedQuasicoherentAlgebra.degree_obj_obj, normalConeAlgebra_obj_X,
    pow_one]

section QuasiCompact

variable [QuasiCompact i]

/-- For a quasi-compact immersion {lean}`i`, for instance a closed immersion, the homogeneous
components of the normal cone algebra are the pullbacks $`i^*(\ker i)^n` of the powers of the ideal
sheaf of {lean}`i`: the ideal sheaf $`I` of $`j = \operatorname{liftCoborder}(i)` is the restriction
of {lean}`ker i` ({name}`ker_liftCoborder`), and pulling an ideal sheaf back along an open immersion
is restricting it. -/
def normalConeAlgebraObjXIsoPullbackKerPow (n : ℕ) :
    i.normalConeAlgebra.obj.X n ≅ (Scheme.Modules.pullback i).obj (i.ker ^ n).sheaf :=
  eqToIso (by rw [normalConeAlgebra_obj_X, ker_liftCoborder, ← IdealSheafData.comap_pow]) ≪≫
    (Scheme.Modules.pullback i.liftCoborder).mapIso
      (asIso ((i.ker ^ n).pullbackSheafHom i.coborderRange.ι)).symm ≪≫
    (Scheme.Modules.pullbackComp i.liftCoborder i.coborderRange.ι).app _ ≪≫
    (Scheme.Modules.pullbackCongr i.liftCoborder_ι).app _

/-- The comparison $`j^* I^n \cong i^*(\ker i)^n` is the pullback along
$`j = \operatorname{liftCoborder}(i)` of the inverse of
$`\iota^*(\ker i)^n \cong \operatorname{comap}_\iota((\ker i)^n)` for the open immersion $`\iota`
from {lean}`i.coborderRange` to {lean}`Y`, followed by $`j^* \iota^* \cong (\iota \circ j)^* = i^*`.
-/
@[simp]
theorem normalConeAlgebraObjXIsoPullbackKerPow_hom (n : ℕ) :
    (i.normalConeAlgebraObjXIsoPullbackKerPow n).hom =
      eqToHom (by rw [normalConeAlgebra_obj_X, ker_liftCoborder, ← IdealSheafData.comap_pow]) ≫
        (Scheme.Modules.pullback i.liftCoborder).map
          (inv ((i.ker ^ n).pullbackSheafHom i.coborderRange.ι)) ≫
        (Scheme.Modules.pullbackComp i.liftCoborder i.coborderRange.ι).hom.app _ ≫
        (Scheme.Modules.pullbackCongr i.liftCoborder_ι).hom.app _ :=
  (rfl)

/-- The inverse comparison $`i^*(\ker i)^n \cong j^* I^n` identifies $`i^* = (\iota \circ j)^*` with
$`j^* \iota^*` and then applies the pullback along $`j = \operatorname{liftCoborder}(i)` of
$`\iota^*(\ker i)^n \cong \operatorname{comap}_\iota((\ker i)^n)`. -/
@[simp]
theorem normalConeAlgebraObjXIsoPullbackKerPow_inv (n : ℕ) :
    (i.normalConeAlgebraObjXIsoPullbackKerPow n).inv =
      (Scheme.Modules.pullbackCongr i.liftCoborder_ι).inv.app _ ≫
        (Scheme.Modules.pullbackComp i.liftCoborder i.coborderRange.ι).inv.app _ ≫
        (Scheme.Modules.pullback i.liftCoborder).map
          ((i.ker ^ n).pullbackSheafHom i.coborderRange.ι) ≫
        eqToHom (by rw [normalConeAlgebra_obj_X, ker_liftCoborder, ← IdealSheafData.comap_pow]) :=
  (rfl)

/-- For a quasi-compact immersion {lean}`i`, for instance a closed immersion, the conormal sheaf is
the pullback $`i^*(\ker i)` of the ideal sheaf of {lean}`i`. -/
def conormalObjIsoPullbackKer : i.conormal.obj ≅ (Scheme.Modules.pullback i).obj i.ker.sheaf :=
  eqToIso (by rw [conormal_eq_degreeOne, GradedQuasicoherentAlgebra.degree_obj_obj]) ≪≫
    i.normalConeAlgebraObjXIsoPullbackKerPow 1 ≪≫ eqToIso (by rw [pow_one])


/-- The conormal comparison $`j^* I \cong i^*(\ker i)` is the degree-one comparison of the normal
cone algebra. -/
@[simp]
theorem conormalObjIsoPullbackKer_hom :
    i.conormalObjIsoPullbackKer.hom =
      eqToHom (by rw [conormal_eq_degreeOne, GradedQuasicoherentAlgebra.degree_obj_obj]) ≫
        (i.normalConeAlgebraObjXIsoPullbackKerPow 1).hom ≫ eqToHom (by rw [pow_one]) :=
  (rfl)

/-- The inverse conormal comparison $`i^*(\ker i) \cong j^* I` is the inverse degree-one comparison
of the normal cone algebra. -/
@[simp]
theorem conormalObjIsoPullbackKer_inv :
    i.conormalObjIsoPullbackKer.inv =
      eqToHom (by rw [pow_one]) ≫ (i.normalConeAlgebraObjXIsoPullbackKerPow 1).inv ≫
        eqToHom (by rw [conormal_eq_degreeOne, GradedQuasicoherentAlgebra.degree_obj_obj]) :=
  (rfl)

end QuasiCompact

/-- The normal cone $`C_X Y = \operatorname{Spec}_X(\bigoplus_n I^n/I^{n+1})` of an immersion
$`i : X \longrightarrow Y`, as an affine scheme over {lean}`X`: the relative spectrum of the normal
cone algebra ({forward}`normalConeOver_def`). -/
@[expose]
def normalConeOver : AffineSchemeOver X :=
  (relativeSpec X).obj
    (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i.normalConeAlgebra))

/-- The normal cone over {lean}`X` is the relative spectrum of the direct-sum algebra underlying the
normal cone algebra. -/
theorem normalConeOver_def :
    i.normalConeOver =
      (relativeSpec X).obj
        (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i.normalConeAlgebra)) :=
  rfl

/-- The normal cone $`C_X Y = \operatorname{Spec}_X(\bigoplus_n I^n/I^{n+1})` of an immersion
$`i : X \longrightarrow Y`. -/
@[expose]
def normalCone : Scheme.{u} :=
  i.normalConeOver.left

/-- The projection $`C_X Y \longrightarrow X` of the normal cone. -/
@[expose]
def normalConeToBase : i.normalCone ⟶ X :=
  i.normalConeOver.hom

/-- The normal cone is the relative spectrum of the direct-sum algebra underlying the normal cone
algebra. -/
theorem normalCone_eq_relativeSpec :
    i.normalCone =
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        i.normalConeAlgebra).obj.relativeSpec :=
  rfl

/-- The projection of the normal cone is the structure morphism of the relative spectrum. -/
theorem normalConeToBase_eq_relativeSpecToBase :
    i.normalConeToBase =
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        i.normalConeAlgebra).obj.relativeSpecToBase :=
  rfl

/-- The projection of the normal cone is affine. -/
instance isAffineHom_normalConeToBase : IsAffineHom i.normalConeToBase :=
  inferInstanceAs (IsAffineHom i.normalConeOver.hom)

/-- An immersion with empty source has empty normal cone, which lies over the source. -/
instance isEmpty_normalCone [IsEmpty X] : IsEmpty i.normalCone :=
  ⟨fun x ↦ isEmptyElim (i.normalConeToBase x)⟩

end

variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- For an open immersion {lean}`i`, for instance an isomorphism, the positive-degree components of
the normal cone algebra vanish. -/
theorem isZero_normalConeAlgebra_obj_X [IsOpenImmersion i] {n : ℕ} (hn : n ≠ 0) :
    IsZero (i.normalConeAlgebra.obj.X n) := by
  -- `j = i.liftCoborder` is an open immersion as well, so `j^* Iⁿ` is the inverse image
  -- `(Iⁿ).comap j = (I.comap j)ⁿ`, and `I.comap j = ⊥` since `I = ker j`.
  rw [normalConeAlgebra_obj_X]
  set j := i.liftCoborder
  have : IsOpenImmersion (j ≫ i.coborderRange.ι) := by rw [i.liftCoborder_ι]; infer_instance
  have : IsOpenImmersion j := .of_comp j i.coborderRange.ι
  refine IsZero.of_iso ?_ (asIso ((j.ker ^ n).pullbackSheafHom j))
  rw [IdealSheafData.comap_pow, j.comap_ker_self]
  exact (zero_pow hn : (0 : X.IdealSheafData) ^ n = 0) ▸ IdealSheafData.isZero_sheaf_bot

/-- An open immersion, for instance an isomorphism, has zero conormal sheaf, as a sheaf of
modules. -/
theorem isZero_conormal_obj [IsOpenImmersion i] : IsZero i.conormal.obj := by
  rw [conormal_eq_degreeOne, GradedQuasicoherentAlgebra.degree_obj_obj]
  exact i.isZero_normalConeAlgebra_obj_X one_ne_zero

/-- An open immersion, for instance an isomorphism, has zero conormal sheaf. -/
theorem isZero_conormal [IsOpenImmersion i] : IsZero i.conormal :=
  IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ i.isZero_conormal_obj

end AlgebraicGeometry.Scheme.Hom
