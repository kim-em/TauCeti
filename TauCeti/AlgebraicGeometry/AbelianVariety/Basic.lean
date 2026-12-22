/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommGrp_

public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Abelian varieties

This file defines an *abelian variety* over a field $`K`.

An abelian variety is bundled as a proper geometrically integral group scheme over $`K`. From
geometric integrality and the group-scheme smoothness theorem we derive that it is smooth and
geometrically connected, while Mathlib's rigidity theorem gives commutativity.

We bundle the data as a structure {forward}`TauCeti.AlgebraicGeometry.AbelianVariety` $`K`, so that
an abelian variety $`A` is a single term, with underlying scheme
{forward}`TauCeti.AlgebraicGeometry.AbelianVariety.toScheme` of $`A` and base changes
{forward}`TauCeti.AlgebraicGeometry.AbelianVariety.baseChange` of $`A` to $`L`. From the bundled
hypotheses we derive:

* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.isCommMonObj)}`AbelianVariety.isCommMonObj`:
  the group law is commutative, straight from Mathlib's rigidity theorem
  {name}`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.isIntegral)}`AbelianVariety.isIntegral`:
  the underlying scheme is integral;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.smooth)}`AbelianVariety.smooth` and
  {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.geometricallyConnected)}`AbelianVariety.geometricallyConnected`:
  the structure morphism is smooth and geometrically connected, derived from geometric integrality;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.isLocallyNoetherian)}`AbelianVariety.isLocallyNoetherian`:
  the underlying scheme is locally Noetherian, since the structure morphism is locally of finite
  type; this is what makes the tangent space at the identity finite-dimensional downstream;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.dim)}`AbelianVariety.dim`: the
  topological Krull dimension of the underlying scheme;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.ofGeometricallyIntegral)}`AbelianVariety.ofGeometricallyIntegral`:
  a constructor from the geometrically integral package used by Mathlib's rigidity theorem;
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.baseChange)}`AbelianVariety.baseChange`:
  the base change of an abelian variety along a field extension $`K \to L` is again an abelian
  variety, since properness and geometric integrality are stable under base change and the monoidal
  pullback functor carries the group-object structure.

The unit of the group law is a $`K`-rational point, so the file also records the identity-point
interface used by every later construction at the identity — the zero section
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.zeroSection)}`AbelianVariety.zeroSection`,
the identity point
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.zeroPoint)}`AbelianVariety.zeroPoint`,
which is a closed point
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.isClosed_singleton_zeroPoint)}`AbelianVariety.isClosed_singleton_zeroPoint`),
and the resulting identification
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.zeroResidueFieldRingEquiv)}`AbelianVariety.zeroResidueFieldRingEquiv`,
a ring isomorphism $`\kappa(0) \simeq_{+*} K` of the residue field there with the ground field,
with its $`K`-algebra instance. These specialize the rational-point API of
{module}`TauCeti.AlgebraicGeometry.RationalPoint.Basic` at the unit section; the tangent
space built on them lives in
{module -checked}`TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace`.

No external mathematics is vendored; the proofs reuse Mathlib's
{name (full := CategoryTheory.Over)}`Over`/{name (full := CategoryTheory.GrpObj)}`GrpObj` monoidal
API, the
{name (full := AlgebraicGeometry.GeometricallyIntegral)}`GeometricallyIntegral` and
{name (full := AlgebraicGeometry.IsProper)}`IsProper` morphism-property instances, and the
commutativity theorem in {module}`Mathlib.AlgebraicGeometry.Group.Abelian`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- An *abelian variety* over a field {lean}`K`: a proper geometrically integral group scheme over
$`\operatorname{Spec} K`.

The group-object structure lives on
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.toOver)}`toOver` :
{lean}`Over (Spec (.of K))`; the underlying scheme
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.toScheme)}`toScheme` is the left
component of {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.toOver)}`toOver`. The
fields are the standing hypotheses of the theory:
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.grpObj)}`grpObj` is the group law,
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.isProper)}`isProper` says the structure
morphism to $`\operatorname{Spec} K` is proper, and
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.geometricallyIntegral)}`geometricallyIntegral`
records the geometric hypothesis from which smoothness, geometric connectedness, absolute
integrality, and commutativity are derived. -/
structure AbelianVariety (K : Type u) [Field K] where
  /-- The underlying group scheme over $`\operatorname{Spec} K`. -/
  toOver : Over (Spec (.of K))
  /-- The group-object structure on
  {name (full := TauCeti.AlgebraicGeometry.AbelianVariety.toOver)}`toOver`. -/
  grpObj : GrpObj toOver
  /-- The structure morphism to $`\operatorname{Spec} K` is proper. -/
  isProper : IsProper toOver.hom
  /-- The structure morphism to $`\operatorname{Spec} K` is geometrically integral. -/
  geometricallyIntegral : GeometricallyIntegral toOver.hom

namespace AbelianVariety

variable {K : Type u} [Field K]

attribute [instance] AbelianVariety.grpObj AbelianVariety.isProper
  AbelianVariety.geometricallyIntegral

/-- The underlying scheme of an abelian variety. -/
noncomputable abbrev toScheme (A : AbelianVariety K) : Scheme.{u} :=
  A.toOver.left

/-- The dimension of an abelian variety, defined as the topological Krull dimension of its
underlying scheme. -/
noncomputable abbrev dim (A : AbelianVariety K) : WithBot ℕ∞ :=
  topologicalKrullDim A.toScheme

@[simp]
lemma dim_def (A : AbelianVariety K) :
    A.dim = topologicalKrullDim A.toScheme :=
  rfl

/-- An abelian variety is smooth over the base field. -/
instance smooth (A : AbelianVariety K) : Smooth A.toOver.hom := by
  have : GrpObj (Over.mk A.toOver.hom) := inferInstanceAs (GrpObj A.toOver)
  exact smooth_of_grpObj A.toOver.hom

/-- The underlying scheme of an abelian variety is locally Noetherian. -/
instance isLocallyNoetherian (A : AbelianVariety K) : IsLocallyNoetherian A.toScheme :=
  LocallyOfFiniteType.isLocallyNoetherian A.toOver.hom

/-- The underlying scheme of an abelian variety is quasi-compact: it is proper over
$`\operatorname{Spec} K`. -/
instance compactSpace_toScheme (A : AbelianVariety K) : CompactSpace A.toScheme :=
  QuasiCompact.compactSpace_of_compactSpace A.toOver.hom

/-- An abelian variety is geometrically connected over the base field. -/
instance geometricallyConnected (A : AbelianVariety K) :
    GeometricallyConnected A.toOver.hom :=
  inferInstance

/-- The group law of an abelian variety is commutative: a proper geometrically integral group scheme
over a field is a commutative group object. This is the abstract rigidity theorem
{name}`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`, packaged for the
bundled {name}`AbelianVariety`. -/
instance isCommMonObj (A : AbelianVariety K) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

/-- The underlying scheme of an abelian variety is integral: geometric integrality over the
one-point base $`\operatorname{Spec} K` descends to absolute integrality. In particular the
underlying space is nonempty, irreducible, and reduced. -/
instance isIntegral (A : AbelianVariety K) : IsIntegral A.toScheme :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

/-! ## The identity point

The unit of the group law is a section $`\operatorname{Spec} K \longrightarrow A` of the structure
morphism, so it is a $`K`-rational point of $`A` and the residue field there is canonically the
ground field. Following the additive convention for abelian varieties, these carry the
{lit}`zero` stem.
-/

/-- The zero section $`\operatorname{Spec} K \longrightarrow A` of an abelian variety, that is, the
unit of its group law. -/
noncomputable abbrev zeroSection (A : AbelianVariety K) : Spec (.of K) ⟶ A.toScheme :=
  η[A.toOver].left

/-- The zero section is a section of the structure morphism of {lean}`A`. -/
lemma zeroSection_comp_toOver_hom (A : AbelianVariety K) :
    A.zeroSection ≫ A.toOver.hom = 𝟙 (Spec (.of K)) := by
  simpa only [Over.tensorUnit_hom] using η[A.toOver].w

/-- The identity point $`0` of an abelian variety, obtained by evaluating the zero section at the
unique point of $`\operatorname{Spec} K`. Its implementation is kept opaque; use
{forward}`zeroPoint_def` to rewrite it explicitly. -/
noncomputable def zeroPoint (A : AbelianVariety K) : A.toScheme :=
  A.zeroSection (IsLocalRing.closedPoint K)

/-- The identity point is the value of the zero section. Not a simp lemma: the simp normal form of
the structure morphism at the identity point is {forward}`toOver_hom_zeroPoint`, whose left-hand
side this equation would rewrite. -/
lemma zeroPoint_def (A : AbelianVariety K) :
    A.zeroPoint = A.zeroSection (IsLocalRing.closedPoint K) :=
  (rfl)

/-- The structure morphism sends the identity point to the unique point of $`\operatorname{Spec} K`.
-/
@[simp]
lemma toOver_hom_zeroPoint (A : AbelianVariety K) :
    A.toOver.hom A.zeroPoint = IsLocalRing.closedPoint K := by
  rw [zeroPoint_def]
  exact section_apply (zeroSection_comp_toOver_hom A) (IsLocalRing.closedPoint K)

/-- The identity point is closed: the zero section is a closed immersion, and its image is the
identity point. -/
lemma isClosed_singleton_zeroPoint (A : AbelianVariety K) : IsClosed {A.zeroPoint} := by
  rw [zeroPoint_def]
  exact isClosed_singleton_of_section (zeroSection_comp_toOver_hom A)

/-- The residue field of an abelian variety at its identity is canonically the ground field
{lean}`K`, through the evaluation map of the zero section. -/
noncomputable def zeroResidueFieldRingEquiv (A : AbelianVariety K) :
    IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint) ≃+* K :=
  residueFieldRingEquivOfSection (zeroSection_comp_toOver_hom A)

/-- {name}`zeroResidueFieldRingEquiv` is the evaluation map of the identity point. The argument is
transported explicitly from {name}`zeroPoint` to the value of the zero section. -/
@[simp]
lemma zeroResidueFieldRingEquiv_apply (A : AbelianVariety K)
    (z : IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) :
    A.zeroResidueFieldRingEquiv z =
      A.toScheme.descResidueField (Scheme.stalkClosedPointTo A.zeroSection)
        (A.zeroPoint_def ▸ z) := by
  exact residueFieldRingEquivOfSection_apply (zeroSection_comp_toOver_hom A)
    (A.zeroPoint_def ▸ z)

/-- The residue of a stalk element at the zero point evaluates along the zero section. -/
lemma zeroResidueFieldRingEquiv_residue (D : AbelianVariety K)
    (a : D.toScheme.presheaf.stalk D.zeroPoint) :
    D.zeroResidueFieldRingEquiv (IsLocalRing.residue _ a) =
      ((D.toScheme.presheaf.stalkCongr (.of_eq D.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo D.zeroSection) a := by
  rw [zeroResidueFieldRingEquiv_apply]
  refine (congrArg (fun z ↦ D.toScheme.descResidueField
    (Scheme.stalkClosedPointTo D.zeroSection) z)
    (D.toScheme.residue_cast D.zeroPoint_def a)).trans ?_
  have h := Scheme.residue_descResidueField (Scheme.stalkClosedPointTo D.zeroSection)
  simpa only [ConcreteCategory.comp_apply] using
    congrArg (fun (F : _ ⟶ CommRingCat.of K) ↦
      F ((D.toScheme.presheaf.stalkCongr (.of_eq D.zeroPoint_def)).hom a)) h

/-- The residue field at the identity is a {lean}`K`-algebra through
{name}`zeroResidueFieldRingEquiv`. -/
noncomputable instance algebraZeroResidueField (A : AbelianVariety K) :
    Algebra K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) :=
  A.zeroResidueFieldRingEquiv.symm.toRingHom.toAlgebra

/-- The structure map of the {lean}`K`-algebra $`\kappa(0)` is the inverse of
{name}`zeroResidueFieldRingEquiv`. -/
@[simp]
lemma algebraMap_zeroResidueField (A : AbelianVariety K) (k : K) :
    algebraMap K (IsLocalRing.ResidueField (A.toScheme.presheaf.stalk A.zeroPoint)) k =
      A.zeroResidueFieldRingEquiv.symm k := by
  rw [RingHom.algebraMap_toAlgebra, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- A constructor for abelian varieties from Mathlib's geometrically integral package. -/
noncomputable def ofGeometricallyIntegral (G : Over (Spec (.of K))) [GrpObj G]
    [IsProper G.hom] [GeometricallyIntegral G.hom] : AbelianVariety K where
  toOver := G
  grpObj := inferInstance
  isProper := inferInstance
  geometricallyIntegral := inferInstance

@[simp]
lemma ofGeometricallyIntegral_toOver (G : Over (Spec (.of K))) [GrpObj G]
    [IsProper G.hom] [GeometricallyIntegral G.hom] : (ofGeometricallyIntegral G).toOver = G :=
  (rfl)

/-- The unit of {lean}`ofGeometricallyIntegral G` is the unit of {lean}`G`. -/
@[simp]
lemma ofGeometricallyIntegral_one (G : Over (Spec (.of K))) [GrpObj G]
    [IsProper G.hom] [GeometricallyIntegral G.hom] :
    η[(ofGeometricallyIntegral G).toOver] ≫
        eqToHom (ofGeometricallyIntegral_toOver G) = η[G] := by
  unfold ofGeometricallyIntegral
  simp

/-- The multiplication of {lean}`ofGeometricallyIntegral G` is the multiplication of {lean}`G`. -/
@[simp]
lemma ofGeometricallyIntegral_mul (G : Over (Spec (.of K))) [GrpObj G]
    [IsProper G.hom] [GeometricallyIntegral G.hom] :
    μ[(ofGeometricallyIntegral G).toOver] ≫
        eqToHom (ofGeometricallyIntegral_toOver G) =
      (eqToHom (ofGeometricallyIntegral_toOver G) ⊗ₘ
          eqToHom (ofGeometricallyIntegral_toOver G)) ≫ μ[G] := by
  unfold ofGeometricallyIntegral
  -- After `unfold` the named casts are between syntactically equal objects, so `change` reduces
  -- them to identities and `simp` cancels them.
  change μ[G] = (𝟙 G ⊗ₘ 𝟙 G) ≫ μ[G]
  simp

/-- The inverse of {lean}`ofGeometricallyIntegral G` is the inverse of {lean}`G`. -/
@[simp]
lemma ofGeometricallyIntegral_inv (G : Over (Spec (.of K))) [GrpObj G]
    [IsProper G.hom] [GeometricallyIntegral G.hom] :
    ι[(ofGeometricallyIntegral G).toOver] ≫
        eqToHom (ofGeometricallyIntegral_toOver G) =
      eqToHom (ofGeometricallyIntegral_toOver G) ≫ ι[G] := by
  unfold ofGeometricallyIntegral
  -- As in `ofGeometricallyIntegral_mul`, the named casts reduce to identities.
  change ι[G] = 𝟙 G ≫ ι[G]
  simp

/-! ### Base change along a field extension -/

/-- The base change of an abelian variety along a field extension $`K \to L`, obtained by pulling
back the group scheme along $`\operatorname{Spec} L \to \operatorname{Spec} K`.

Properness and geometric integrality are stable under base change, and the monoidal pullback
functor carries the group-object structure ({name}`Functor.grpObjObj`), so the result is again an
abelian variety. -/
noncomputable def baseChange (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] : AbelianVariety L where
  toOver := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A.toOver
  grpObj := Functor.grpObjObj
  isProper := inferInstanceAs
    (IsProper (Limits.pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  geometricallyIntegral := inferInstanceAs
    (GeometricallyIntegral (Limits.pullback.snd A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))))

@[simp]
lemma baseChange_toOver (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).toOver =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A.toOver :=
  (rfl)

/-- Bundling the underlying {name}`Over` object of a base change with {name}`CommGrp.mk` gives the
commutative group object obtained by applying pullback. -/
lemma commGrpMk_baseChange_toOver (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    CommGrp.mk (A.baseChange L).toOver =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.obj
        (CommGrp.mk A.toOver) := by
  unfold baseChange
  rfl

/-- The unit of a base-changed abelian variety is the pullback of the original unit, with the
monoidal comparison for {name}`Over.pullback`. -/
@[simp]
lemma baseChange_one (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    η[(A.baseChange L).toOver] ≫ eqToHom (baseChange_toOver A L) =
      Functor.LaxMonoidal.ε
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map η[A.toOver] :=
  by
    unfold baseChange
    simp

/-- The multiplication of a base-changed abelian variety is the pullback of the original
multiplication, with the monoidal comparison for {name}`Over.pullback`. -/
@[simp]
lemma baseChange_mul (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    μ[(A.baseChange L).toOver] ≫ eqToHom (baseChange_toOver A L) =
      (eqToHom (baseChange_toOver A L) ⊗ₘ eqToHom (baseChange_toOver A L)) ≫
        Functor.LaxMonoidal.μ
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))) A.toOver A.toOver ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map μ[A.toOver] :=
  by
    unfold baseChange
    -- After `unfold` the named casts are between syntactically equal objects, so `change` reduces
    -- them to identities and `simp` cancels them.
    change _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    simp

/-- The inverse of a base-changed abelian variety is the pullback of the original inverse. -/
@[simp]
lemma baseChange_inv (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    ι[(A.baseChange L).toOver] ≫ eqToHom (baseChange_toOver A L) =
      eqToHom (baseChange_toOver A L) ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map ι[A.toOver] :=
  by
    unfold baseChange
    -- As in `baseChange_mul`, the named casts reduce to identities.
    change _ = 𝟙 _ ≫ _
    simp

/-- The underlying scheme of a base change is the fibre product of the abelian variety with
$`\operatorname{Spec} L` over $`\operatorname{Spec} K`. -/
@[simp]
lemma baseChange_toScheme (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).toScheme =
      Limits.pullback A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  simp only [toScheme, baseChange_toOver, Over.pullback_obj_left]

@[simp]
lemma baseChange_dim (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).dim =
      topologicalKrullDim
        (Limits.pullback A.toOver.hom
          (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u}) := by
  rw [dim, baseChange_toScheme]

end AbelianVariety

end AlgebraicGeometry

end TauCeti
