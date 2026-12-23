/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.AlgebraicGeometry.Sites.Small
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.Topology.LocallyConstant.Basic

import TauCeti.CategoryTheory.Sites.Sieves.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The constant étale sheaf is the sheaf of locally constant functions

For a scheme $`S` and a set $`M`, the presheaf on the small étale site of $`S` sending an étale
$`S`-scheme $`U` to the locally constant functions $`U \to M` is an étale sheaf
({forward}`AlgebraicGeometry.Scheme.etaleLocallyConstantSheaf`): with the discrete topology on $`M`,
these are the continuous maps to $`M`, which form a sheaf even for the fpqc topology by Mathlib's
{name}`AlgebraicGeometry.isSheaf_fpqcTopology_continuousMapPresheaf`.

This sheaf is the constant étale sheaf with value $`M`
({forward}`AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantSheaf`), naturally in $`M`.
The comparison is induced by the map from the constant presheaf sending $`m` to the constant
function $`m`, which is locally bijective:

* it is locally injective, since two different constants agree only on an empty scheme, which is
  covered by the empty family ({name}`AlgebraicGeometry.Scheme.bot_mem_smallGrothendieckTopology`);
* it is locally surjective, since a locally constant function is constant on each of its fibres,
  and these fibres are open subschemes, hence étale, covering the source.

So the sections of the constant étale sheaf over $`U` are the locally constant functions on the
underlying space of $`U`, and its global sections are the locally constant functions on $`S`. This
is the concrete description used to recognise constant and locally constant étale sheaves, for
example the sheaves of sections of split finite étale covers.

For a group $`M`, the locally constant functions $`U \to M` form a sheaf of groups
({forward}`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf` applied to $`S` and $`M`), with
the pointwise group law. Its underlying presheaf of sets is that of
{forward_lean (ns := AlgebraicGeometry.Scheme)}`etaleLocallyConstantSheaf S` at $`M`
({forward}`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpPresheafCompForgetIso`), hence that of
the constant étale sheaf with value $`M`. It is the coefficient sheaf of étale torsors under a
constant group, for instance $`\mathbb{Z}/2`-torsors.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.etaleLocallyConstantSheaf S`: the étale sheaf of locally
  constant functions $`U \mapsto \operatorname{LocallyConstant}(U, M)`, as a functor of $`M`.
* {forward}`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf` applied to $`S` and $`M`: for a
  group $`M`, the étale sheaf of groups $`U \mapsto \operatorname{LocallyConstant}(U, M)`.
* {forward_lean}`AlgebraicGeometry.Scheme.constToEtaleLocallyConstantPresheaf S`: the map from the
  constant presheaf sending $`m` to the constant function $`m`.
* {forward_lean}`AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantSheaf S`: the constant
  étale sheaf functor is isomorphic to
  {forward_lean (ns := AlgebraicGeometry.Scheme)}`etaleLocallyConstantSheaf S`.
* {forward_lean}`AlgebraicGeometry.Scheme.etaleConstantSheafSectionsEquiv S M U`: the sections over
  $`U` of the constant étale sheaf with value $`M` are the locally constant functions $`U \to M`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.isSheaf_etaleLocallyConstantPresheaf`: locally constant
  functions form an étale sheaf.
* {forward}`AlgebraicGeometry.Scheme.toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom`:
  the comparison sends the class of $`m` to the constant function $`m`.
* The sheaf of locally constant functions with values in $`M` is a constant sheaf in the sense of
  {name}`CategoryTheory.Sheaf.IsConstant`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, _SGA 4_, Exposé IX, §2.0, for constant and locally
  constant étale sheaves.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The presheaf on the small étale site of {lean}`S` of locally constant functions with values in
$`M`, $`U \mapsto \operatorname{LocallyConstant}(U, M)`, as a functor of $`M`. Restriction is
composition with the underlying continuous map, and a map $`M \to M'` acts by composition. -/
@[expose, implicit_reducible, simps]
def etaleLocallyConstantPresheaf : Type u ⥤ S.Etaleᵒᵖ ⥤ Type u where
  obj M :=
    { obj U := LocallyConstant U.unop.left M
      map f := TypeCat.ofHom fun g ↦ g.comap f.unop.left.base.hom }
  map φ := { app U := TypeCat.ofHom fun g ↦ g.map φ }

/-- *Locally constant functions form an étale sheaf.* For the discrete topology on {lean}`M`, these
are the continuous maps to {lean}`M`, which form a sheaf for the fpqc topology, a fortiori for the
étale topology. -/
theorem isSheaf_etaleLocallyConstantPresheaf (M : Type u) :
    Presheaf.IsSheaf (smallEtaleTopology S) ((etaleLocallyConstantPresheaf S).obj M) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have := Functor.isContinuous_comp (Etale.forget S) (Over.forget S) (smallEtaleTopology S)
    (etaleTopology.over S) etaleTopology
  have h := (Etale.forget S ⋙ Over.forget S).op_comp_isSheaf_of_isSheaf
    (smallEtaleTopology S) etaleTopology (continuousMapPresheaf M)
    ((isSheaf_fpqcTopology_continuousMapPresheaf M).of_le
      (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology))
  -- For the discrete topology on `M`, locally constant functions are continuous maps.
  refine (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents (fun U ↦ Equiv.toIso
    (LocallyConstant.equivContinuousMap U.unop.left M)) fun _ ↦ rfl)).2 h

/-- The étale sheaf of locally constant functions with values in $`M`,
$`U \mapsto \operatorname{LocallyConstant}(U, M)`, as a functor of $`M`. It is the constant étale
sheaf, by {forward}`constantSheafIsoEtaleLocallyConstantSheaf`. -/
@[expose, implicit_reducible, simps! obj_obj map_hom]
def etaleLocallyConstantSheaf : Type u ⥤ Sheaf (smallEtaleTopology S) (Type u) :=
  ObjectProperty.lift _ (etaleLocallyConstantPresheaf S)
    (isSheaf_etaleLocallyConstantPresheaf S)

section Grp

variable (M : Type u) [Group M]

/-- The presheaf of groups on the small étale site of {lean}`S` of locally constant functions with
values in the group {lean}`M`, $`U \mapsto \operatorname{LocallyConstant}(U, M)` with the pointwise
group law. Restriction is composition with the underlying continuous map. -/
@[expose, implicit_reducible, simps]
def etaleLocallyConstantGrpPresheaf : S.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (LocallyConstant U.unop.left M)
  map f := GrpCat.ofHom (LocallyConstant.comapMonoidHom f.unop.left.base.hom)

/-- The underlying presheaf of sets of {lean}`etaleLocallyConstantGrpPresheaf S M` is the presheaf
of locally constant functions with values in {lean}`M`. -/
def etaleLocallyConstantGrpPresheafCompForgetIso :
    etaleLocallyConstantGrpPresheaf S M ⋙ CategoryTheory.forget GrpCat.{u} ≅
      (etaleLocallyConstantPresheaf S).obj M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- {lean}`etaleLocallyConstantGrpPresheafCompForgetIso S M` is the identity on each locally
constant function. Not a {tactic}`simp` lemma: {tactic}`simp` first unfolds the type of {lean}`z`.
-/
theorem etaleLocallyConstantGrpPresheafCompForgetIso_hom_app_apply (U : S.Etaleᵒᵖ)
    (z : (etaleLocallyConstantGrpPresheaf S M ⋙ CategoryTheory.forget GrpCat.{u}).obj U) :
    (etaleLocallyConstantGrpPresheafCompForgetIso S M).hom.app U z = z :=
  (rfl)

/-- *Locally constant functions form an étale sheaf of groups.* -/
theorem isSheaf_etaleLocallyConstantGrpPresheaf :
    Presheaf.IsSheaf (smallEtaleTopology S) (etaleLocallyConstantGrpPresheaf S M) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget GrpCat.{u})
    ((Presheaf.isSheaf_of_iso_iff (etaleLocallyConstantGrpPresheafCompForgetIso S M)).2
      (isSheaf_etaleLocallyConstantPresheaf S M))

/-- The constant étale sheaf of groups with value {lean}`M`: the sheaf of locally constant functions
$`U \mapsto \operatorname{LocallyConstant}(U, M)` on the small étale site of {lean}`S`, with the
pointwise group law. Its underlying presheaf of sets is that of {lean}`etaleLocallyConstantSheaf S`
at {lean}`M` ({name}`etaleLocallyConstantGrpPresheafCompForgetIso`), the constant sheaf by
{forward}`constantSheafIsoEtaleLocallyConstantSheaf`. -/
@[expose, implicit_reducible]
def etaleLocallyConstantGrpSheaf : Sheaf (smallEtaleTopology S) GrpCat.{u} :=
  ⟨etaleLocallyConstantGrpPresheaf S M, isSheaf_etaleLocallyConstantGrpPresheaf S M⟩

/-- The sections of {lean}`etaleLocallyConstantGrpSheaf S M` over {lean}`U` are the locally constant
functions $`U \to M`. -/
@[simp]
theorem etaleLocallyConstantGrpSheaf_obj_obj (U : S.Etaleᵒᵖ) :
    (etaleLocallyConstantGrpSheaf S M).obj.obj U = GrpCat.of (LocallyConstant U.unop.left M) :=
  (rfl)

/-- Restriction in {lean}`etaleLocallyConstantGrpSheaf S M` is composition with the underlying
continuous map. -/
@[simp]
theorem etaleLocallyConstantGrpSheaf_obj_map_apply {U V : S.Etaleᵒᵖ} (f : U ⟶ V)
    (z : LocallyConstant U.unop.left M) :
    (etaleLocallyConstantGrpSheaf S M).obj.map f z = z.comap f.unop.left.base.hom :=
  (rfl)

end Grp

/-- The map from the constant presheaf with value $`M` to the locally constant functions, sending
$`m` to the constant function $`m`, naturally in $`M`. -/
def constToEtaleLocallyConstantPresheaf :
    Functor.const S.Etaleᵒᵖ ⟶ etaleLocallyConstantPresheaf S where
  app M := { app U := TypeCat.ofHom fun m ↦ LocallyConstant.const _ m }

/-- The component of {name}`constToEtaleLocallyConstantPresheaf` at {lean}`M` and {lean}`U` sends
$`m` to the constant function $`m`. -/
@[simp]
theorem constToEtaleLocallyConstantPresheaf_app_app (M : Type u) (U : S.Etaleᵒᵖ) :
    ((constToEtaleLocallyConstantPresheaf S).app M).app U =
      TypeCat.ofHom fun m ↦ LocallyConstant.const U.unop.left m :=
  (rfl)

/-- Constant sections that agree are locally equal: two different constants agree only over an
empty étale {lean}`S`-scheme, which is covered by the empty sieve. -/
instance (M : Type u) : Presheaf.IsLocallyInjective (smallEtaleTopology S)
    ((constToEtaleLocallyConstantPresheaf S).app M) where
  equalizerSieve_mem {U} m m' h := by
    by_cases hm : m = m'
    · subst hm
      simp
    · have : IsEmpty U.unop.left := ⟨fun x ↦ hm ?_⟩
      · exact (smallEtaleTopology S).superset_covering bot_le
          (bot_mem_smallGrothendieckTopology _)
      -- By definition, the sections of `(etaleLocallyConstantPresheaf S).obj M` over `U` are
      -- `LocallyConstant U.unop.left M`, and the component of `constToEtaleLocallyConstantPresheaf`
      -- at `U` is `TypeCat.ofHom` of `LocallyConstant.const`, so `h` is this equation.
      have h' : LocallyConstant.const U.unop.left m = LocallyConstant.const U.unop.left m' := h
      simpa using congr($h' x)

/-- Every locally constant function is locally constant in the strict sense: it is constant on
each of its fibres, and these are open subschemes covering the source. -/
instance (M : Type u) : Presheaf.IsLocallySurjective (smallEtaleTopology S)
    ((constToEtaleLocallyConstantPresheaf S).app M) where
  imageSieve_mem {U} s' := by
    -- By definition, the sections of `(etaleLocallyConstantPresheaf S).obj M` over `U` are
    -- `LocallyConstant U.left M`.
    let s : LocallyConstant U.left M := s'
    -- The fibre of `s` over `m`, an open subscheme of `U`, hence étale over `S`.
    let V (m : M) : U.left.Opens := ⟨s ⁻¹' {m}, s.isLocallyConstant.isOpen_fiber m⟩
    let f (m : M) : Etale.mk ((V m).ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk (V m).ι
    refine (smallEtaleTopology S).superset_covering ?_
      ((ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
    · rw [Sieve.ofArrows_le_iff]
      -- Restriction along `f m` is `LocallyConstant.comap` of the inclusion of the fibre `V m`, on
      -- which `s` is the constant `m`.
      exact fun m ↦ ⟨m, LocallyConstant.ext fun x ↦ x.property.symm⟩
    · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨s x, ⟨x, rfl⟩, rfl⟩

/-- The map from the constant étale sheaf with value {lean}`M`, written as the sheafification of the
constant presheaf, to the sheaf of locally constant functions, induced by
{name}`constToEtaleLocallyConstantPresheaf`. -/
noncomputable def constantSheafToEtaleLocallyConstantSheaf (M : Type u) :
    (presheafToSheaf (smallEtaleTopology S) (Type u)).obj ((Functor.const _).obj M) ⟶
      (etaleLocallyConstantSheaf S).obj M :=
  ⟨sheafifyLift _ ((constToEtaleLocallyConstantPresheaf S).app M)
    (isSheaf_etaleLocallyConstantPresheaf S M)⟩

/-- The class in the constant sheaf of an element $`m` is sent to the constant function $`m`. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom (M : Type u) :
    toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) ≫
      (constantSheafToEtaleLocallyConstantSheaf S M).hom =
      (constToEtaleLocallyConstantPresheaf S).app M :=
  toSheafify_sheafifyLift _ _ _

/-- The map from the constant sheaf to the sheaf of locally constant functions is natural. -/
@[reassoc (attr := simp)]
theorem constantSheafToEtaleLocallyConstantSheaf_naturality {M M' : Type u} (φ : M ⟶ M') :
    (presheafToSheaf (smallEtaleTopology S) (Type u)).map ((Functor.const _).map φ) ≫
      constantSheafToEtaleLocallyConstantSheaf S M' =
      constantSheafToEtaleLocallyConstantSheaf S M ≫ (etaleLocallyConstantSheaf S).map φ := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ (isSheaf_etaleLocallyConstantPresheaf S M') ?_)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← toSheafify_naturality_assoc,
    toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom,
    toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom_assoc]
  exact (constToEtaleLocallyConstantPresheaf S).naturality φ

instance (M : Type u) : IsIso (constantSheafToEtaleLocallyConstantSheaf S M) :=
  isIso_homMk_sheafifyLift (F := (etaleLocallyConstantSheaf S).obj M) _
    ((constToEtaleLocallyConstantPresheaf S).app M)

/-- The constant function $`m` is sent back to the class of $`m` in the constant sheaf. -/
@[reassoc (attr := simp)]
theorem
    constToEtaleLocallyConstantPresheaf_app_comp_inv_constantSheafToEtaleLocallyConstantSheaf_hom
    (M : Type u) :
    (constToEtaleLocallyConstantPresheaf S).app M ≫
        inv (constantSheafToEtaleLocallyConstantSheaf S M).hom =
      toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) :=
  (IsIso.comp_inv_eq (α := (constantSheafToEtaleLocallyConstantSheaf S M).hom)).2
    (toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom S M).symm

/-- *The constant étale sheaf is the sheaf of locally constant functions*: for every set $`M`,
the constant sheaf with value $`M` on the small étale site of {lean}`S` is the sheaf
$`U \mapsto \operatorname{LocallyConstant}(U, M)`, naturally in $`M`. -/
noncomputable def constantSheafIsoEtaleLocallyConstantSheaf :
    constantSheaf (smallEtaleTopology S) (Type u) ≅ etaleLocallyConstantSheaf S :=
  -- `constantSheaf` is by definition the sheafification of the constant presheaf; elaborating
  -- `asIso` without the expected type lets the `IsIso` instance be found in that form.
  NatIso.ofComponents (fun M ↦ (asIso (constantSheafToEtaleLocallyConstantSheaf S M) :))
    (constantSheafToEtaleLocallyConstantSheaf_naturality S)

/-- The components of the comparison isomorphism are the comparison maps. This and
{forward}`constantSheafIsoEtaleLocallyConstantSheaf_inv_app` are not {tactic}`simp` lemmas: their
right-hand sides have source the sheafification of the constant presheaf rather than
{name}`constantSheaf`, so rewriting with them would stop {tactic}`simp` from cancelling the
components of the isomorphism. -/
theorem constantSheafIsoEtaleLocallyConstantSheaf_hom_app (M : Type u) :
    (constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M =
      constantSheafToEtaleLocallyConstantSheaf S M :=
  (rfl)

/-- The components of the inverse of the comparison isomorphism are the inverses of the comparison
maps. -/
theorem constantSheafIsoEtaleLocallyConstantSheaf_inv_app (M : Type u) :
    (constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M =
      inv (constantSheafToEtaleLocallyConstantSheaf S M) :=
  (rfl)

/-- The comparison isomorphism sends the class of a constant to that constant function. -/
@[simp]
theorem toSheafify_comp_constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom (M : Type u) :
    toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) ≫
        ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom =
      (constToEtaleLocallyConstantPresheaf S).app M :=
  toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom S M

/-- The comparison isomorphism sends the class of a constant to that constant function,
followed by any presheaf morphism. -/
-- Written explicitly because `sheafify` and `constantSheaf` do not agree at the transparency
-- used by `reassoc`.
@[simp]
theorem toSheafify_comp_constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom_assoc
    (M : Type u) {F : S.Etaleᵒᵖ ⥤ Type u}
    (f : ((etaleLocallyConstantSheaf S).obj M).obj ⟶ F) :
    toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) ≫
        ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom ≫ f =
      (constToEtaleLocallyConstantPresheaf S).app M ≫ f :=
  toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom_assoc S M f

/-- The inverse comparison isomorphism sends a constant function back to its class. -/
@[reassoc (attr := simp)]
theorem
  constToEtaleLocallyConstantPresheaf_app_comp_constantSheafIsoEtaleLocallyConstantSheaf_inv_app_hom
    (M : Type u) :
    (constToEtaleLocallyConstantPresheaf S).app M ≫
        ((constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M).hom =
      toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) := by
  apply (cancel_mono ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom).1
  simp only [Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id_app, ObjectProperty.FullSubcategory.id_hom]
  exact (toSheafify_comp_constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom S M).symm

/-- The inverse of the comparison map is natural. -/
@[reassoc (attr := simp)]
theorem inv_constantSheafToEtaleLocallyConstantSheaf_naturality {M M' : Type u} (φ : M ⟶ M') :
    (etaleLocallyConstantSheaf S).map φ ≫ inv (constantSheafToEtaleLocallyConstantSheaf S M') =
      inv (constantSheafToEtaleLocallyConstantSheaf S M) ≫
        (presheafToSheaf (smallEtaleTopology S) (Type u)).map ((Functor.const _).map φ) := by
  rw [IsIso.eq_inv_comp, ← constantSheafToEtaleLocallyConstantSheaf_naturality_assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- The sheaf of locally constant functions with values in {lean}`M` is a constant étale sheaf. -/
instance (M : Type u) : ((etaleLocallyConstantSheaf S).obj M).IsConstant (smallEtaleTopology S) :=
  Sheaf.isConstant_of_iso _ ((constantSheafIsoEtaleLocallyConstantSheaf S).app M).symm

/-- *Sections of the constant étale sheaf*: the sections over an étale {lean}`S`-scheme {lean}`U` of
the constant sheaf with value {lean}`M` are the locally constant functions $`U \to M`. -/
noncomputable def etaleConstantSheafSectionsEquiv (M : Type u) (U : S.Etale) :
    ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U) ≃
      LocallyConstant U.left M :=
  (((sheafToPresheaf _ _).mapIso ((constantSheafIsoEtaleLocallyConstantSheaf S).app M)).app
    (op U)).toEquiv

/-- The sections equivalence is the component at {lean}`U` of the comparison map. -/
theorem etaleConstantSheafSectionsEquiv_apply (M : Type u) (U : S.Etale)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    etaleConstantSheafSectionsEquiv S M U x =
      ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom.app (op U) x :=
  (rfl)

/-- Evaluating the comparison isomorphism on a section gives its locally constant function. -/
@[simp]
theorem constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom_app_apply (M : Type u) (U : S.Etale)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    (dsimp% ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom.app (op U) x) =
      etaleConstantSheafSectionsEquiv S M U x :=
  (etaleConstantSheafSectionsEquiv_apply S M U x).symm

/-- The class of {lean}`m` in the constant étale sheaf corresponds to the constant function
{lean}`m`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_toSheafify_app (M : Type u) (U : S.Etale) (m : M) :
    -- The source is written as `M` rather than `((Functor.const _).obj M).obj (op U)`, the form
    -- `simp` reaches through `Functor.const_obj_obj`.
    etaleConstantSheafSectionsEquiv S M U (ConcreteCategory.hom (X := M)
      ((toSheafify (smallEtaleTopology S) ((Functor.const _).obj M)).app (op U)) m) =
      LocallyConstant.const _ m :=
  congr($(toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom S M).app (op U) m)

/-- Restricting a section of the constant étale sheaf along $`f : V \longrightarrow U` corresponds
to composing the locally constant function with {lean}`f`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_map (M : Type u) {U V : S.Etale} (f : V ⟶ U)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    etaleConstantSheafSectionsEquiv S M V
      (((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.map f.op x) =
      (etaleConstantSheafSectionsEquiv S M U x).comap f.left.base.hom :=
  congr($(((constantSheafToEtaleLocallyConstantSheaf S M).hom.naturality f.op)) x)

/-- The map of constant étale sheaves induced by $`\varphi : M \longrightarrow M'` corresponds to
composing locally constant functions with {lean}`φ`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_naturality {M M' : Type u} (φ : M ⟶ M') (U : S.Etale)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    etaleConstantSheafSectionsEquiv S M' U
      (((constantSheaf (smallEtaleTopology S) (Type u)).map φ).hom.app (op U) x) =
      (etaleConstantSheafSectionsEquiv S M U x).map φ :=
  congr($(constantSheafToEtaleLocallyConstantSheaf_naturality S φ).hom.app (op U) x)

/-- The inverse of the sections equivalence is the component at {lean}`U` of the inverse of the
comparison map. -/
theorem etaleConstantSheafSectionsEquiv_symm_apply (M : Type u) (U : S.Etale)
    (g : LocallyConstant U.left M) :
    (etaleConstantSheafSectionsEquiv S M U).symm g =
      ((constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M).hom.app (op U) g :=
  (rfl)

/-- Evaluating the inverse comparison isomorphism gives the section attached to a locally
constant function. -/
@[simp]
theorem constantSheafIsoEtaleLocallyConstantSheaf_inv_app_hom_app_apply (M : Type u) (U : S.Etale)
    (g : LocallyConstant U.left M) :
    (dsimp% ((constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M).hom.app (op U) g) =
      (etaleConstantSheafSectionsEquiv S M U).symm g :=
  (etaleConstantSheafSectionsEquiv_symm_apply S M U g).symm

/-- The constant function {lean}`m` corresponds to the class of {lean}`m` in the constant étale
sheaf. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_symm_const (M : Type u) (U : S.Etale) (m : M) :
    (etaleConstantSheafSectionsEquiv S M U).symm (LocallyConstant.const _ m) =
      ConcreteCategory.hom (X := M)
        ((toSheafify (smallEtaleTopology S) ((Functor.const _).obj M)).app (op U)) m :=
  (Equiv.symm_apply_eq _).2 (etaleConstantSheafSectionsEquiv_toSheafify_app S M U m).symm

/-- Restricting the section of the constant étale sheaf attached to a locally constant function
along $`f : V \longrightarrow U` corresponds to composing the function with {lean}`f`. -/
@[simp]
theorem map_etaleConstantSheafSectionsEquiv_symm (M : Type u) {U V : S.Etale} (f : V ⟶ U)
    (g : LocallyConstant U.left M) :
    ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.map f.op
      ((etaleConstantSheafSectionsEquiv S M U).symm g) =
      (etaleConstantSheafSectionsEquiv S M V).symm (g.comap f.left.base.hom) := by
  rw [Equiv.eq_symm_apply, etaleConstantSheafSectionsEquiv_map, Equiv.apply_symm_apply]

/-- The map of constant étale sheaves induced by $`\varphi : M \longrightarrow M'` sends the section
attached to a locally constant function {lean}`g` to the section attached to {lean}`g` composed with
{lean}`φ`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_symm_naturality {M M' : Type u} (φ : M ⟶ M') (U : S.Etale)
    (g : LocallyConstant U.left M) :
    ((constantSheaf (smallEtaleTopology S) (Type u)).map φ).hom.app (op U)
      ((etaleConstantSheafSectionsEquiv S M U).symm g) =
      (etaleConstantSheafSectionsEquiv S M' U).symm (g.map φ) := by
  rw [Equiv.eq_symm_apply, etaleConstantSheafSectionsEquiv_naturality, Equiv.apply_symm_apply]

end AlgebraicGeometry.Scheme
