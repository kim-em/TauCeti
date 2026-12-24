/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandCenter.FromBanding
public import TauCeti.CategoryTheory.Sites.Descent.BandCenter.Glue
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficient sheaf of a banding is the sheaf of intrinsic central sections

Let a pseudofunctor $`F` from $`\operatorname{LocallyDiscrete}(C^{\mathrm{op}})` to $`\mathrm{Cat}`
be a gerbe for a Grothendieck topology $`J` and $`b` an $`A`-banding of $`F` by a sheaf of abelian
groups $`A`. The coefficient maps $`c_b(U)`, monoid homomorphisms from $`A(U)` to $`ZF(U)`,
({name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBanding)}`AbelianBanding.centerFromBanding`)
are group isomorphisms
({name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingEquiv)}`AbelianBanding.centerFromBandingEquiv`,
{module}`TauCeti.CategoryTheory.Sites.Descent.BandCenter.FromBanding`). This file packages them as
an isomorphism of presheaves $`A \cong (U \mapsto \operatorname{Additive}(ZF(U)))` and then of
sheaves $`A \cong S` for any sheaf $`S` whose underlying presheaf is
$`U \mapsto \operatorname{Additive}(ZF(U))`, in particular the sheaf of intrinsic central sections
{name (full := CategoryTheory.Pseudofunctor.IntrinsicBandSections.sheaf)}`IntrinsicBandSections.sheaf`
applied to $`F` and $`J`. The sheaf isomorphism is the unique one whose value at a coefficient
$`a \in A(U)` evaluates at every $`f : V \longrightarrow U` and every object $`x` over $`V` to the
band automorphism $`b(V, x)(a|_V)`.

The banding $`b` is kept as data: two bandings by the same sheaf $`A` give different isomorphisms
whenever they differ at one coefficient and one object. No terminal object, global object,
neutrality or fibre products are assumed.

This is the fixed-band comparison in the varying-base step of the Stacks Project, Lemma 8.11.8
(0CJY).

## Main definitions

In the namespace {name}`CategoryTheory.Pseudofunctor.AbelianBanding`:

* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingPresheaf)}`centerFromBandingPresheaf`:
  the natural transformation $`A \longrightarrow (U \mapsto \operatorname{Additive}(ZF(U)))` with
  components $`c_b(U)`.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingPresheafIso)}`centerFromBandingPresheafIso`:
  the natural isomorphism extending it.
* {name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso)}`centerFromBandingSheafIso`
  applied to $`S` and $`h`: for a sheaf $`S` with
  $`h : S.\mathrm{obj} = (U \mapsto \operatorname{Additive}(ZF(U)))`, the isomorphism of sheaves
  $`A \cong S` lifting it.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.bandCenterIso)}`bandCenterIso`: the
  isomorphism from $`A` to the sheaf
  {name (full := CategoryTheory.Pseudofunctor.IntrinsicBandSections.sheaf)}`IntrinsicBandSections.sheaf`
  of $`F` and $`J`, with uniqueness
  {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.bandCenterIso_unique)}`bandCenterIso_unique`.

## Main results

* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso_hom)}`centerFromBandingSheafIso_hom`,
  {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso_inv)}`centerFromBandingSheafIso_inv`:
  the underlying maps of presheaves.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso_hom_transport)}`centerFromBandingSheafIso_hom_transport`,
  {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso_inv_transport)}`centerFromBandingSheafIso_inv_transport`:
  after transporting the target back to $`U \mapsto \operatorname{Additive}(ZF(U))`, the maps are
  {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingPresheaf)}`centerFromBandingPresheaf`
  and the inverse of
  {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingPresheafIso)}`centerFromBandingPresheafIso`.
* {forward (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso_unique)}`centerFromBandingSheafIso_unique`:
  a sheaf isomorphism $`A \cong S` whose value at every coefficient $`a \in A(U)` evaluates to
  $`b(V, x)(a|_V)` at every $`f : V \longrightarrow U` and $`x` over $`V` is
  {name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso)}`centerFromBandingSheafIso`
  applied to $`S` and $`h`.

## References

* [The Stacks Project, Lemma 8.11.8 (0CJY)](https://stacks.math.columbia.edu/tag/0CJY)
-/

public section

universe v u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.AbelianBanding

open IntrinsicBandSections

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{max u v u' v'}}
  (b : F.AbelianBanding J A)

/-! ### The presheaf map -/

section Presheaf

variable [∀ U : C, IsGroupoid (F.obj (.mk (op U)))]

/-- The *coefficient transformation* of a banding: the natural transformation from the coefficient
presheaf {lean}`A` to $`U \mapsto \operatorname{Additive}(ZF(U))` whose component at $`U` is
$`c_b(U)`. -/
noncomputable def centerFromBandingPresheaf : A.obj ⟶ IntrinsicBandSections.presheaf F where
  app U := AddCommGrpCat.ofHom (b.centerFromBanding U.unop).toAdditiveRight
  naturality _ _ f := AddCommGrpCat.ext fun a ↦
    congrArg Additive.ofMul (b.restrict_centerFromBanding f.unop (.ofAdd a)).symm

/-- The component of {name}`centerFromBandingPresheaf` at {lean}`U` sends {lean}`a` to $`c_b(U)(a)`.
-/
@[simp]
theorem centerFromBandingPresheaf_app_apply (U : Cᵒᵖ) (a : A.obj.obj U) :
    b.centerFromBandingPresheaf.app U a =
      Additive.ofMul (b.centerFromBanding U.unop (Multiplicative.ofAdd a)) :=
  (rfl)

end Presheaf

variable [F.IsGerbe J]

/-! ### The presheaf isomorphism -/

/-- The component of {name}`centerFromBandingPresheaf` at {lean}`U` is the forward map of
$`\operatorname{centerFromBandingEquiv}(U)`, viewed as an isomorphism of additive groups. -/
private theorem toAddCommGrpIso_centerFromBandingEquiv_hom (U : Cᵒᵖ) :
    (MulEquiv.toAdditiveRight (b.centerFromBandingEquiv U.unop)).toAddCommGrpIso.hom =
      b.centerFromBandingPresheaf.app U :=
  AddCommGrpCat.ext fun _ ↦ congrArg Additive.ofMul (b.centerFromBandingEquiv_apply _ _)

/-- The *presheaf comparison* of a banding: the natural isomorphism from the coefficient presheaf
{lean}`A` to $`U \mapsto \operatorname{Additive}(ZF(U))` whose component at $`U` is
$`\operatorname{centerFromBandingEquiv}(U)`, so whose forward map is
{name}`centerFromBandingPresheaf`. -/
noncomputable def centerFromBandingPresheafIso : A.obj ≅ IntrinsicBandSections.presheaf F :=
  NatIso.ofComponents
    (fun U ↦ (MulEquiv.toAdditiveRight (b.centerFromBandingEquiv U.unop)).toAddCommGrpIso)
    (fun f ↦ by
      simpa only [toAddCommGrpIso_centerFromBandingEquiv_hom] using
        b.centerFromBandingPresheaf.naturality f)

/-- The forward map of {name}`centerFromBandingPresheafIso` is {name}`centerFromBandingPresheaf`. -/
@[simp]
theorem centerFromBandingPresheafIso_hom :
    b.centerFromBandingPresheafIso.hom = b.centerFromBandingPresheaf :=
  NatTrans.ext (funext b.toAddCommGrpIso_centerFromBandingEquiv_hom)

/-- The inverse component of {name}`centerFromBandingPresheafIso` at {lean}`U` sends {lean}`z` to
the coefficient $`\operatorname{centerFromBandingEquiv}(U)^{-1}(z)`. -/
@[simp]
theorem centerFromBandingPresheafIso_inv_app_apply (U : Cᵒᵖ)
    (z : (IntrinsicBandSections.presheaf F).obj U) :
    b.centerFromBandingPresheafIso.inv.app U z =
      Multiplicative.toAdd ((b.centerFromBandingEquiv U.unop).symm (Additive.toMul z)) :=
  (rfl)

/-! ### The sheaf isomorphism -/

/-- The *sheaf comparison* of a banding: for a sheaf {lean}`S` whose underlying presheaf is
$`U \mapsto \operatorname{Additive}(ZF(U))`, the isomorphism of sheaves $`A \cong S` lifting
{name}`centerFromBandingPresheafIso` through the fully faithful inclusion of sheaves. The equality
{lean}`h` only identifies carriers. -/
noncomputable def centerFromBandingSheafIso (S : Sheaf J AddCommGrpCat.{max u v u' v'})
    (h : S.obj = IntrinsicBandSections.presheaf F) : A ≅ S :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso
    (b.centerFromBandingPresheafIso ≪≫ eqToIso h.symm)

variable (S : Sheaf J AddCommGrpCat.{max u v u' v'}) (h : S.obj = IntrinsicBandSections.presheaf F)

/-- The underlying presheaf map of
{name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso)}`centerFromBandingSheafIso`
applied to $`S` and $`h` is {name}`centerFromBandingPresheaf` followed by the carrier
identification. -/
theorem centerFromBandingSheafIso_hom :
    (b.centerFromBandingSheafIso S h).hom.hom = b.centerFromBandingPresheaf ≫ eqToHom h.symm := by
  rw [← centerFromBandingPresheafIso_hom]
  exact (fullyFaithfulSheafToPresheaf J _).map_preimage _

/-- The underlying presheaf map of the inverse of
{name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso)}`centerFromBandingSheafIso`
applied to $`S` and $`h` is the carrier identification followed by the inverse of
{name}`centerFromBandingPresheafIso`. -/
theorem centerFromBandingSheafIso_inv :
    (b.centerFromBandingSheafIso S h).inv.hom =
      eqToHom h ≫ b.centerFromBandingPresheafIso.inv := by
  rw [centerFromBandingSheafIso, Functor.FullyFaithful.preimageIso_inv]
  exact (fullyFaithfulSheafToPresheaf J _).map_preimage _

/-- *Transport of the forward map*: transporting the target of
{name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso)}`centerFromBandingSheafIso`
applied to $`S` and $`h` back to $`U \mapsto \operatorname{Additive}(ZF(U))` gives
{name}`centerFromBandingPresheaf`. -/
@[simp]
theorem centerFromBandingSheafIso_hom_transport :
    (b.centerFromBandingSheafIso S h).hom.hom ≫ eqToHom h = b.centerFromBandingPresheaf := by
  simp [centerFromBandingSheafIso_hom]

/-- *Transport of the inverse*: transporting the source of the inverse of
$`\operatorname{centerFromBandingSheafIso}(S, h)` to $`U \mapsto \operatorname{Additive}(ZF(U))`
gives the inverse of {name}`centerFromBandingPresheafIso`. -/
@[simp]
theorem centerFromBandingSheafIso_inv_transport :
    eqToHom h.symm ≫ (b.centerFromBandingSheafIso S h).inv.hom =
      b.centerFromBandingPresheafIso.inv := by
  simp [centerFromBandingSheafIso_inv]

/-- *Uniqueness of the sheaf comparison.* A sheaf isomorphism $`e : A \cong S` whose value at every
coefficient $`a \in A(U)`, read in $`U \mapsto \operatorname{Additive}(ZF(U))` through {lean}`h`,
evaluates at every $`f : V \longrightarrow U` and every object $`x` over $`V` to the band
automorphism $`b(V, x)(a|_V)` is
{name (full := CategoryTheory.Pseudofunctor.AbelianBanding.centerFromBandingSheafIso)}`centerFromBandingSheafIso`
applied to $`S` and $`h`. No object over $`U` is chosen. -/
theorem centerFromBandingSheafIso_unique (e : A ≅ S)
    (he : ∀ (U V : C) (f : V ⟶ U) (x : F.obj (.mk (op V))) (a : A.obj.obj (op U)),
      IntrinsicBandSections.evaluation f x (Additive.toMul ((e.hom.hom ≫ eqToHom h).app (op U) a)) =
        b.mulEquiv V x (.ofAdd (A.obj.map f.op a))) :
    e = b.centerFromBandingSheafIso S h := by
  refine Iso.ext (Sheaf.hom_ext ?_)
  rw [← cancel_mono (eqToHom h), centerFromBandingSheafIso_hom_transport]
  refine NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun a ↦ ?_)
  rw [centerFromBandingPresheaf_app_apply]
  exact congrArg Additive.ofMul (b.eq_centerFromBanding (.ofAdd a) _ fun V f x ↦ he U.unop V f x a)

/-! ### The intrinsic central-section sheaf -/

/-- *The coefficient sheaf of a banding is the intrinsic band*: the isomorphism of sheaves
{lean}`A ≅ IntrinsicBandSections.sheaf F J` whose component at $`U` is $`c_b(U)`. -/
noncomputable def bandCenterIso : A ≅ IntrinsicBandSections.sheaf F J :=
  b.centerFromBandingSheafIso _ (sheaf_obj F J)

/-- The underlying presheaf map of {name}`bandCenterIso` is {name}`centerFromBandingPresheaf`. -/
@[simp]
theorem bandCenterIso_hom : b.bandCenterIso.hom.hom = b.centerFromBandingPresheaf :=
  (b.centerFromBandingSheafIso_hom _ (sheaf_obj F J)).trans (Category.comp_id _)

/-- The underlying presheaf map of the inverse of {name}`bandCenterIso` is the inverse of
{name}`centerFromBandingPresheafIso`. -/
@[simp]
theorem bandCenterIso_inv : b.bandCenterIso.inv.hom = b.centerFromBandingPresheafIso.inv :=
  (b.centerFromBandingSheafIso_inv _ (sheaf_obj F J)).trans (Category.id_comp _)

/-- *Uniqueness of the intrinsic-band comparison.* An isomorphism of sheaves
{lean}`e : A ≅ IntrinsicBandSections.sheaf F J` whose value at every coefficient $`a \in A(U)`
evaluates at every $`f : V \longrightarrow U` and every object $`x` over $`V` to $`b(V, x)(a|_V)` is
{name}`bandCenterIso`. -/
theorem bandCenterIso_unique (e : A ≅ IntrinsicBandSections.sheaf F J)
    (he : ∀ (U V : C) (f : V ⟶ U) (x : F.obj (.mk (op V))) (a : A.obj.obj (op U)),
      IntrinsicBandSections.evaluation f x (Additive.toMul (e.hom.hom.app (op U) a)) =
        b.mulEquiv V x (.ofAdd (A.obj.map f.op a))) :
    e = b.bandCenterIso :=
  b.centerFromBandingSheafIso_unique _ (sheaf_obj F J) e he

end CategoryTheory.Pseudofunctor.AbelianBanding
