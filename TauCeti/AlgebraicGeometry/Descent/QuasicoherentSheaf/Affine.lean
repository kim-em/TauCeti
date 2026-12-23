/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Coalgebra
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithfully flat descent of quasi-coherent modules on affine schemes

Let $`\varphi : R \longrightarrow S` be a faithfully flat map of commutative rings. Mathlib shows
that extension of scalars $`\operatorname{ModuleCat}(R) \to \operatorname{ModuleCat}(S)` is
comonadic ({name}`comonadicExtendScalars`): an $`R`-module is the same as an $`S`-module $`N` with a
coassociative and counital $`S`-linear coaction $`N \to S \otimes_{R} N`. This file transports that
statement to quasi-coherent modules: pullback along
$`\operatorname{Spec} \varphi : \operatorname{Spec} S \longrightarrow \operatorname{Spec} R` is
comonadic as a functor
$`\operatorname{QuasicoherentSheaf}(\operatorname{Spec} R) \to \operatorname{QuasicoherentSheaf}(\operatorname{Spec} S)`,
with right adjoint the pushforward
{forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentSheaf)}`QuasicoherentSheaf.pushforwardSpecMap φ`.

Comonadicity is the affine case of faithfully flat descent for quasi-coherent modules: a coalgebra
for the comonad $`(\operatorname{Spec} \varphi)^* (\operatorname{Spec} \varphi)_*` on quasi-coherent
modules on $`\operatorname{Spec} S` is the sheaf form of an $`S`-module with a coaction as above,
and every such coalgebra comes, uniquely up to unique isomorphism, from a quasi-coherent module on
$`\operatorname{Spec} R`.

The transport goes through Mathlib's equivalence
{name (full := AlgebraicGeometry.tildeEquiv)}`tildeEquiv` between $`R`-modules and quasi-coherent
modules on $`\operatorname{Spec} R`, under which pullback along $`\operatorname{Spec} \varphi` is
extension of scalars along $`\varphi`
({forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentSheaf)}`tildeEquivFunctorCompPullbackIso`,
the quasi-coherent form of {name}`TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso`). So
pullback along $`\operatorname{Spec} \varphi` preserves finite limits when $`\varphi` is flat and
reflects isomorphisms when $`\varphi` is faithfully flat, and Beck's comonadicity theorem applies.

Combined with the passage from descent data to coalgebras
({name}`TauCeti.AlgebraicGeometry.Descent.qcohDescentDataToCoalgebra`, the Bénabou–Roubaud
comparison), this gives effective descent along $`\operatorname{Spec} \varphi`. For flat $`\varphi`,
the coaction of a descent datum along $`\operatorname{Spec} \varphi` is a morphism of quasi-coherent
modules, so descent data are coalgebras for the comonad
$`(\operatorname{Spec} \varphi)^* (\operatorname{Spec} \varphi)_*` on
$`\operatorname{QCoh}(\operatorname{Spec} S)`, fully faithfully. On the descent datum of a pullback
this is Beck's comparison coalgebra, so for faithfully flat $`\varphi` every coalgebra comes from a
descent datum and descent data along $`\operatorname{Spec} \varphi` are equivalent to quasi-coherent
modules on $`\operatorname{Spec} R`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.QuasicoherentSheaf.comonadicPullbackSpecMap`: for faithfully
  flat $`\varphi`, pullback of quasi-coherent modules along $`\operatorname{Spec} \varphi` is
  comonadic;
  {forward (full := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.isEquivalence_comparison_pullbackPushforwardSpecMapAdjunction)}`isEquivalence_comparison_pullbackPushforwardSpecMapAdjunction`
  states this for the comparison functor of
  {forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentSheaf)}`pullbackPushforwardSpecMapAdjunction φ`;
* {forward}`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctorMapSpecMapAdjunction` and
  {forward (full := TauCeti.AlgebraicGeometry.Descent.isEquivalence_comparison_qcohPseudofunctorMapSpecMapAdjunction)}`isEquivalence_comparison_qcohPseudofunctorMapSpecMapAdjunction`:
  the same adjunction and comonadicity for the functor
  {forward_lean (ns := TauCeti.AlgebraicGeometry.Descent)}`qcohPseudofunctor.map` along
  $`\operatorname{Spec} \varphi`, the form of pullback in which descent data are stated;
* {forward}`TauCeti.AlgebraicGeometry.Descent.qcohDescentDataToCoalgebraSpecMap`: descent data along
  $`\operatorname{Spec} \varphi` as coalgebras for this comonad, an equivalence for faithfully flat
  $`\varphi`
  ({forward (full := TauCeti.AlgebraicGeometry.Descent.isEquivalence_qcohDescentDataToCoalgebraSpecMap)}`isEquivalence_qcohDescentDataToCoalgebraSpecMap`);
* {forward}`TauCeti.AlgebraicGeometry.Descent.isEquivalence_toDescentData_specMap`: for faithfully
  flat $`\varphi`, quasi-coherent modules on $`\operatorname{Spec} R` are equivalent to descent data
  along $`\operatorname{Spec} \varphi`, so these descent data are effective.

## References

* The Stacks Project, Section 35.3, descent for modules along faithfully flat ring maps, and
  Proposition 35.5.2 (023T), descent of quasi-coherent modules along fpqc coverings.
* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII,
  Théorème 1.1.
* J. Bénabou, J. Roubaud, _Monades et descente_, C. R. Acad. Sci. Paris Sér. A-B 270 (1970),
  A96–A98.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.QuasicoherentSheaf

universe u

noncomputable section

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- *Faithfully flat descent for quasi-coherent modules on affine schemes.* For a faithfully flat
ring map $`\varphi : R \longrightarrow S`, pullback of quasi-coherent modules along
$`\operatorname{Spec} \varphi` is comonadic, with right adjoint {lean}`pushforwardSpecMap φ`: the
comparison functor from quasi-coherent modules on {lean}`Spec R` to coalgebras for the comonad
$`(\operatorname{Spec} \varphi)^* (\operatorname{Spec} \varphi)_*` is an equivalence. This is
Mathlib's {name}`comonadicExtendScalars` transported along {name}`tildeEquiv`. -/
@[instance_reducible]
def comonadicPullbackSpecMap (hφ : φ.hom.FaithfullyFlat) :
    ComonadicLeftAdjoint (pullback (Spec.map φ)) := by
  have := preservesFiniteLimits_pullback_specMap φ hφ.flat
  have := reflectsIsomorphisms_pullback_specMap φ hφ
  have : Comonad.HasEqualizerOfIsCosplitPair (pullback (Spec.map φ)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (pullback (Spec.map φ)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (pullbackPushforwardSpecMapAdjunction φ)

/-- For a faithfully flat ring map {lean}`φ`, the comparison functor from quasi-coherent modules on
{lean}`Spec R` to coalgebras for the comonad of the adjunction
{lean}`pullbackPushforwardSpecMapAdjunction φ` is an equivalence. -/
theorem isEquivalence_comparison_pullbackPushforwardSpecMapAdjunction
    (hφ : φ.hom.FaithfullyFlat) :
    (Comonad.comparison (pullbackPushforwardSpecMapAdjunction φ)).IsEquivalence :=
  (comonadicPullbackSpecMap φ hφ).eqv

end

end TauCeti.AlgebraicGeometry.QuasicoherentSheaf

namespace TauCeti.AlgebraicGeometry.Descent

universe u

noncomputable section

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The adjunction between pullback along $`\operatorname{Spec} \varphi` in the form of the functor
{lean}`qcohPseudofunctor.map`, in which descent data are stated, and
{forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentSheaf)}`pushforwardSpecMap φ`. Its unit
and counit are those of {name}`Scheme.Modules.pullbackPushforwardAdjunction` on underlying modules
by definition. The functor equals {lean}`QuasicoherentSheaf.pullback (Spec.map φ)` only
propositionally ({name}`qcohPseudofunctor_map_toFunctor`), so
{name (full := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.pullbackPushforwardSpecMapAdjunction)}`pullbackPushforwardSpecMapAdjunction`
does not apply to it directly. -/
def qcohPseudofunctorMapSpecMapAdjunction :
    (qcohPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor ⊣
      QuasicoherentSheaf.pushforwardSpecMap φ where
  unit :=
    { app A := ObjectProperty.homMk
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app A.obj)
      naturality _ _ x := ObjectProperty.hom_ext _
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.naturality x.hom) }
  counit :=
    { app B := ObjectProperty.homMk
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app B.obj)
      naturality _ _ x := ObjectProperty.hom_ext _
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.naturality x.hom) }
  left_triangle_components A := ObjectProperty.hom_ext _
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).left_triangle_components A.obj)
  right_triangle_components B := ObjectProperty.hom_ext _
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).right_triangle_components B.obj)

/-- The unit of {lean}`qcohPseudofunctorMapSpecMapAdjunction φ` is the unit of the adjunction for
modules. -/
@[simp]
lemma qcohPseudofunctorMapSpecMapAdjunction_unit_app_hom (A : QuasicoherentSheaf (Spec R)) :
    ((qcohPseudofunctorMapSpecMapAdjunction φ).unit.app A).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app A.obj :=
  (rfl)

/-- The counit of {lean}`qcohPseudofunctorMapSpecMapAdjunction φ` is the counit of the adjunction
for modules. -/
@[simp]
lemma qcohPseudofunctorMapSpecMapAdjunction_counit_app_hom (B : QuasicoherentSheaf (Spec S)) :
    ((qcohPseudofunctorMapSpecMapAdjunction φ).counit.app B).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app B.obj :=
  (rfl)

/-- For a faithfully flat ring map {lean}`φ`, the comparison functor from quasi-coherent modules on
{lean}`Spec R` to coalgebras for the comonad of {lean}`qcohPseudofunctorMapSpecMapAdjunction φ` is
an equivalence: Beck's comonadicity theorem applies as in
{name}`QuasicoherentSheaf.comonadicPullbackSpecMap`. -/
theorem isEquivalence_comparison_qcohPseudofunctorMapSpecMapAdjunction
    (hφ : φ.hom.FaithfullyFlat) :
    (Comonad.comparison (qcohPseudofunctorMapSpecMapAdjunction φ)).IsEquivalence := by
  have hL := qcohPseudofunctor_map_toFunctor (Spec.map φ).op.toLoc
  -- The categories of `qcohPseudofunctor` are `QuasicoherentSheaf` only up to unfolding, which
  -- instance search does not see.
  have : HasEqualizers (qcohPseudofunctor.obj ⟨.op (Spec R)⟩) :=
    inferInstanceAs (HasEqualizers (QuasicoherentSheaf (Spec R)))
  have : PreservesFiniteLimits (qcohPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor :=
    hL ▸ QuasicoherentSheaf.preservesFiniteLimits_pullback_specMap φ hφ.flat
  have : (qcohPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.ReflectsIsomorphisms :=
    hL ▸ QuasicoherentSheaf.reflectsIsomorphisms_pullback_specMap φ hφ
  have : Comonad.HasEqualizerOfIsCosplitPair
      (qcohPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair
      (qcohPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (qcohPseudofunctorMapSpecMapAdjunction φ)).eqv

section Coalgebra

open _root_.AlgebraicGeometry

variable [Flat (Spec.map φ)]

/-- *Descent data along $`\operatorname{Spec} \varphi` as coalgebras of quasi-coherent modules.* For
a flat ring map $`\varphi : R \longrightarrow S`, the coaction {name}`qcohDescentDataCoaction` of a
descent datum for quasi-coherent modules along
$`\operatorname{Spec} \varphi : \operatorname{Spec} S \longrightarrow \operatorname{Spec} R` is a
morphism of quasi-coherent modules, so the descent datum is a coalgebra for the comonad of
{lean}`qcohPseudofunctorMapSpecMapAdjunction φ` on $`\operatorname{QCoh}(\operatorname{Spec} S)`,
the comonad of Beck's comparison in
{name}`isEquivalence_comparison_qcohPseudofunctorMapSpecMapAdjunction`. This is
{lean}`qcohDescentDataToCoalgebra (Spec.map φ)` read in quasi-coherent modules. -/
@[expose, simps]
def qcohDescentDataToCoalgebraSpecMap :
    qcohPseudofunctor.DescentData (fun _ : PUnit ↦ Spec.map φ) ⥤
      (qcohPseudofunctorMapSpecMapAdjunction φ).toComonad.Coalgebra where
  obj D :=
    { A := D.obj PUnit.unit
      a := ObjectProperty.homMk (qcohDescentDataCoaction (Spec.map φ) D)
      counit := ObjectProperty.hom_ext _
        ((congrArg (qcohDescentDataCoaction (Spec.map φ) D ≫ ·)
          (qcohPseudofunctorMapSpecMapAdjunction_counit_app_hom φ _)).trans
            qcohDescentDataCoaction_counit)
      coassoc := ObjectProperty.hom_ext _
        ((congrArg (qcohDescentDataCoaction (Spec.map φ) D ≫ (Scheme.Modules.pullback _).map ·)
          (qcohPseudofunctorMapSpecMapAdjunction_unit_app_hom φ _)).trans
            qcohDescentDataCoaction_coassoc.symm) }
  map ψ :=
    { f := ψ.hom PUnit.unit
      h := ObjectProperty.hom_ext _ (qcohDescentDataCoaction_comp_map ψ) }

/-- The functor {lean}`qcohDescentDataToCoalgebraSpecMap φ` is fully faithful, as
{lean}`qcohDescentDataToCoalgebra (Spec.map φ)` is
({name}`fullyFaithfulQcohDescentDataToCoalgebra`). -/
def fullyFaithfulQcohDescentDataToCoalgebraSpecMap :
    (qcohDescentDataToCoalgebraSpecMap φ).FullyFaithful where
  preimage g := (fullyFaithfulQcohDescentDataToCoalgebra (Spec.map φ)).preimage
    { f := g.f.hom
      h := congrArg (·.hom) g.h }
  map_preimage _ := Comonad.Coalgebra.Hom.ext (ObjectProperty.hom_ext _
    (congrArg Comonad.Coalgebra.Hom.f
      ((fullyFaithfulQcohDescentDataToCoalgebra (Spec.map φ)).map_preimage _)))
  preimage_map ψ := (fullyFaithfulQcohDescentDataToCoalgebra (Spec.map φ)).preimage_map ψ

/-- On the descent datum of the pullback of a quasi-coherent module {lean}`M` on {lean}`Spec R`, the
coaction of {lean}`qcohDescentDataToCoalgebraSpecMap φ` is the coaction of Beck's comparison
coalgebra of {lean}`M`, the pullback of the unit
$`M \longrightarrow (\operatorname{Spec} \varphi)_* (\operatorname{Spec} \varphi)^* M`
({name}`qcohDescentDataCoaction_ofObj`). -/
lemma qcohDescentDataToCoalgebraSpecMap_obj_ofObj_a (M : QuasicoherentSheaf (Spec R)) :
    ((qcohDescentDataToCoalgebraSpecMap φ).obj (.ofObj M)).a =
      ((Comonad.comparison (qcohPseudofunctorMapSpecMapAdjunction φ)).obj M).a := by
  have : M.obj.IsQuasicoherent := M.property
  refine ObjectProperty.hom_ext _ ((qcohDescentDataCoaction_ofObj M).trans ?_)
  exact congrArg (Scheme.Modules.pullback (Spec.map φ)).map
    (qcohPseudofunctorMapSpecMapAdjunction_unit_app_hom φ M).symm

/-- On the descent datum of the pullback of a quasi-coherent module $`M` on {lean}`Spec R`, the
coalgebra {lean}`qcohDescentDataToCoalgebraSpecMap φ` is the coalgebra that Beck's comparison
functor of {lean}`qcohPseudofunctorMapSpecMapAdjunction φ` attaches to $`M`. -/
def toDescentDataCompQcohDescentDataToCoalgebraSpecMapIso :
    qcohPseudofunctor.toDescentData (fun _ : PUnit ↦ Spec.map φ) ⋙
        qcohDescentDataToCoalgebraSpecMap φ ≅
      Comonad.comparison (qcohPseudofunctorMapSpecMapAdjunction φ) :=
  NatIso.ofComponents
    (fun M ↦ Comonad.Coalgebra.isoMk (Iso.refl _) (by
      -- The two coactions agree. As `qcohPseudofunctor.obj T` is `QuasicoherentSheaf T` only up
      -- to unfolding, `simp` removes `T.map (𝟙 _)` only for a general comonad `T`.
      have key {C : Type (u + 1)} [Category.{u} C] (T : Comonad C) {A : C}
          (a b : A ⟶ T.obj A) (h : a = b) : a ≫ T.map (Iso.refl A).hom = (Iso.refl A).hom ≫ b := by
        simp [h]
      exact key _ _ _ (qcohDescentDataToCoalgebraSpecMap_obj_ofObj_a φ M)))
    (fun _ ↦ Comonad.Coalgebra.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))

variable [Surjective (Spec.map φ)]

/-- *Faithfully flat descent data are coalgebras.* For a flat ring map
$`\varphi : R \longrightarrow S` with $`\operatorname{Spec} \varphi` surjective, that is, for
{lean}`φ` faithfully flat, descent data for quasi-coherent modules along
$`\operatorname{Spec} \varphi : \operatorname{Spec} S \longrightarrow \operatorname{Spec} R` are
equivalent to coalgebras for the comonad
$`(\operatorname{Spec} \varphi)^* (\operatorname{Spec} \varphi)_*` on
$`\operatorname{QCoh}(\operatorname{Spec} S)`. This is the sheaf form of the description of descent
data on an {lean}`S`-module as a coassociative and counital coaction $`N \to S \otimes_{R} N`. -/
theorem isEquivalence_qcohDescentDataToCoalgebraSpecMap :
    (qcohDescentDataToCoalgebraSpecMap φ).IsEquivalence := by
  have := isEquivalence_comparison_qcohPseudofunctorMapSpecMapAdjunction φ
    ((flat_and_surjective_SpecMap_iff φ).1 ⟨‹_›, ‹_›⟩)
  have hK := fullyFaithfulQcohDescentDataToCoalgebraSpecMap φ
  have := hK.full
  have := hK.faithful
  -- Every coalgebra is Beck's comparison coalgebra of a quasi-coherent module on `Spec R`, which
  -- is the coalgebra of the descent datum of its pullback.
  have : (qcohDescentDataToCoalgebraSpecMap φ).EssSurj := ⟨fun C ↦
    ⟨_, ⟨(toDescentDataCompQcohDescentDataToCoalgebraSpecMapIso φ).app _ ≪≫
      (Comonad.comparison (qcohPseudofunctorMapSpecMapAdjunction φ)).objObjPreimageIso C⟩⟩⟩
  exact { }

/-- *Faithfully flat descent of quasi-coherent modules on affine schemes.* For a flat ring map
$`\varphi : R \longrightarrow S` with $`\operatorname{Spec} \varphi` surjective, that is, for
{lean}`φ` faithfully flat, the functor from quasi-coherent modules on {lean}`Spec R` to descent data
for quasi-coherent modules along
$`\operatorname{Spec} \varphi : \operatorname{Spec} S \longrightarrow \operatorname{Spec} R` is an
equivalence: descent data along $`\operatorname{Spec} \varphi` are effective and morphisms descend.
-/
theorem isEquivalence_toDescentData_specMap :
    (qcohPseudofunctor.toDescentData (fun _ : PUnit ↦ Spec.map φ)).IsEquivalence := by
  have := isEquivalence_comparison_qcohPseudofunctorMapSpecMapAdjunction φ
    ((flat_and_surjective_SpecMap_iff φ).1 ⟨‹_›, ‹_›⟩)
  have := isEquivalence_qcohDescentDataToCoalgebraSpecMap φ
  have :=
    Functor.isEquivalence_of_iso (toDescentDataCompQcohDescentDataToCoalgebraSpecMapIso φ).symm
  exact Functor.isEquivalence_of_comp_right _ (qcohDescentDataToCoalgebraSpecMap φ)

end Coalgebra

end

end TauCeti.AlgebraicGeometry.Descent
