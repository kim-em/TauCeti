/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.TrivSqZeroExt.Semilinear
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import Mathlib.RingTheory.Localization.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The category of Hodge pairs over a commutative ring

A _Hodge pair_ over a commutative ring $`k` is a commutative $`k`-algebra $`A` equipped with a
finite linearly ordered index set $`\iota`, representing the pair $`(A, A^{\iota})` of an algebra
together with a finite free module modeling a module of differentials. A morphism
$`(A, A^{\iota}) \longrightarrow (B, B^{\kappa})` consists of a $`k`-algebra homomorphism
$`\operatorname{alg} : A \to B` and an
{forward (full := TauCeti.CommAlgCat.HodgePair.Hom.alg)}`alg`-semilinear map
$`\operatorname{mod} : A^{\iota} \to B^{\kappa}`.

Hodge pairs are the test objects for defining Hodge cohomology of functors on test rings; this file
provides the square-zero extension functor
$`\operatorname{sqZeroExt} : (A, A^{\iota}) \mapsto A \oplus A^{\iota}` and the exterior algebra
functor $`\operatorname{exteriorAlg} : (A, A^{\iota}) \mapsto \bigwedge_A A^{\iota}` that such a
definition evaluates on. The localization lifting results
({forward (full := TauCeti.CommAlgCat.HodgePair.existsUnique_lift_iff)}`existsUnique_lift_iff` and
its principal-localization specialization
{forward (full := TauCeti.CommAlgCat.HodgePair.existsUnique_lift_away_iff)}`existsUnique_lift_away_iff`)
establish the universal property of morphisms out of Hodge pairs along submonoid and principal
localizations.

## Main definitions and results

* {forward}`TauCeti.CommAlgCat.HodgePair`: the category of pairs $`(A, A^{\iota})` over $`k`, with
  morphisms {forward}`TauCeti.CommAlgCat.HodgePair.Hom`, projection lemmas
  ({forward (full := TauCeti.CommAlgCat.HodgePair.id_alg)}`id_alg`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.id_mod)}`id_mod`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.id_mod_apply)}`id_mod_apply`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.comp_alg)}`comp_alg`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.comp_mod_apply)}`comp_mod_apply`), and
  extensionality ({forward (full := TauCeti.CommAlgCat.HodgePair.hom_ext)}`hom_ext`).
* {forward}`TauCeti.CommAlgCat.HodgePair.withIndex`: the functor $`A \mapsto (A, A^{\iota})` from
  $`\operatorname{CommAlgCat}(k)` to $`\operatorname{HodgePair}(k)`, with characterizing lemmas
  ({forward (full := TauCeti.CommAlgCat.HodgePair.withIndex_obj_baseAlg)}`withIndex_obj_baseAlg`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.withIndex_obj_Index)}`withIndex_obj_Index`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.withIndex_map_alg)}`withIndex_map_alg`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.withIndex_map_mod_apply)}`withIndex_map_mod_apply`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.withIndex_map_mod_single)}`withIndex_map_mod_single`).
* {forward}`TauCeti.CommAlgCat.HodgePair.sqZeroExt`: the square-zero extension functor
  $`(A, A^{\iota}) \mapsto A \oplus A^{\iota}`, with
  {forward (full := TauCeti.CommAlgCat.HodgePair.sqZeroExt_obj)}`sqZeroExt_obj` and
  {forward (full := TauCeti.CommAlgCat.HodgePair.sqZeroExt_map_hom_apply)}`sqZeroExt_map_hom_apply`.
* {forward}`TauCeti.CommAlgCat.HodgePair.exteriorAlg`: the exterior algebra functor
  $`(A, A^{\iota}) \mapsto \bigwedge_A A^{\iota}`, with
  {forward (full := TauCeti.CommAlgCat.HodgePair.exteriorAlg_obj)}`exteriorAlg_obj` and
  {forward (full := TauCeti.CommAlgCat.HodgePair.exteriorAlg_map_hom_apply)}`exteriorAlg_map_hom_apply`.
* {forward}`TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp`
  ({forward (full := TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp_map_apply)}`exteriorAddCommGrp_map_apply`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp_map_scaleEnd_app)}`exteriorAddCommGrp_map_scaleEnd_app`)
  and {forward}`TauCeti.CommAlgCat.HodgePair.scaleEnd`
  ({forward (full := TauCeti.CommAlgCat.HodgePair.scaleEnd_app_alg)}`scaleEnd_app_alg`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.scaleEnd_app_mod_apply)}`scaleEnd_app_mod_apply`):
  the {name}`AddCommGrpCat`-valued exterior-algebra coefficient functor (an abbreviation for
  {name (full := CategoryTheory.Functor.moduleCoeff)}`Functor.moduleCoeff`) and the module-scaling
  endomorphism $`(A, A^{\iota}) \mapsto (id_A, m \mapsto t \cdot m)` on
  $`\operatorname{HodgePair}(k)`.
* {forward}`TauCeti.CommAlgCat.HodgePair.scaleEnd_one` and
  {forward}`TauCeti.CommAlgCat.HodgePair.scaleEnd_mul`: the scalings form an action of the
  multiplicative monoid of $`k`.
* {forward}`TauCeti.CommAlgCat.HodgePair.exteriorAction`: the action of $`k` on
  {forward (full := TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp)}`exteriorAddCommGrp`.
* {forward}`TauCeti.CommAlgCat.HodgePair.semilinearMap_mod_basis` and
  {forward}`TauCeti.CommAlgCat.HodgePair.repr_withIndex_map`: compatibility of the exterior algebra
  map with the standard wedge-product basis.
* {forward}`TauCeti.CommAlgCat.HodgePair.existsUnique_lift_iff` and
  {forward}`TauCeti.CommAlgCat.HodgePair.existsUnique_lift_away_iff`: universal property of
  localization on Hodge pairs—morphisms out of $`(B, B^{\iota})` for a localization $`A \to B` at a
  submonoid $`M` (or at the powers of $`g`) correspond uniquely to morphisms out of
  $`(A, A^{\iota})` whose algebra map sends $`M` (respectively $`g`) to units.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), files src/Lib/General/Geometry/EtaleCharts.lean (New.Variety.HodgeTest) and
src/Lib/Cohomology/Hodge/Site.lean (New.Variety.HodgeTest.withIndex,
New.Variety.HodgeTest.sqZeroExt, New.Variety.exteriorAlg, the source's wedge-basis compatibility
lemma, the source's analogue of {forward}`TauCeti.CommAlgCat.HodgePair.repr_withIndex_map`, the
source's principal-localization lifting lemma (analogue of
{forward}`TauCeti.CommAlgCat.HodgePair.existsUnique_lift_away_iff`)).
-/

public section

open CategoryTheory ExteriorAlgebra TrivSqZeroExt

universe u

namespace TauCeti.CommAlgCat

/-- A Hodge pair over {lean}`k`: a commutative {lean}`k`-algebra $`A` together with a finite
linearly ordered index set {name}`ι`, standing for the pair $`(A, A^{\iota})`. -/
structure HodgePair (k : Type u) [CommRing k] where
  /-- The underlying commutative {lean}`k`-algebra. -/
  baseAlg : _root_.CommAlgCat.{u} k
  /-- The finite ordered index set of the free module
  $`\operatorname{baseAlg}^{\operatorname{Index}}`. -/
  Index : Type u
  [fintypeIndex : Fintype Index]
  [linearOrderIndex : LinearOrder Index]

attribute [instance] HodgePair.fintypeIndex HodgePair.linearOrderIndex

namespace HodgePair

variable {k : Type u} [CommRing k]

/-- A morphism of Hodge pairs $`(A, A^{\iota}) \longrightarrow (B, B^{\kappa})` consists of a
{lean}`k`-algebra map $`\operatorname{alg} : A \longrightarrow B` and an
{forward (full := TauCeti.CommAlgCat.HodgePair.Hom.alg)}`alg`-semilinear map
$`\operatorname{mod} : A^{\iota} \to B^{\kappa}`. -/
structure Hom (X Y : HodgePair k) where
  /-- The morphism on underlying {lean}`k`-algebras. -/
  alg : X.baseAlg ⟶ Y.baseAlg
  /-- The {name (full := TauCeti.CommAlgCat.HodgePair.Hom.alg)}`alg`-semilinear map on free modules.
-/
  mod : (X.Index → X.baseAlg) →ₛₗ[(alg.hom : X.baseAlg →+* Y.baseAlg)] (Y.Index → Y.baseAlg)

/-- The algebra components of composable Hodge-pair morphisms satisfy {name}`RingHomCompTriple`. -/
instance instRingHomCompTripleComp {X Y Z : HodgePair k} (f : Hom X Y) (g : Hom Y Z) :
    RingHomCompTriple (f.alg.hom : X.baseAlg →+* Y.baseAlg)
      (g.alg.hom : Y.baseAlg →+* Z.baseAlg)
      ((f.alg ≫ g.alg).hom : X.baseAlg →+* Z.baseAlg) := ⟨rfl⟩

instance : Category (HodgePair k) where
  Hom := Hom
  id _ := ⟨𝟙 _, LinearMap.id⟩
  comp f g := ⟨f.alg ≫ g.alg, g.mod ∘ₛₗ f.mod⟩

/-- The algebra component of the identity morphism is the identity. -/
@[simp]
theorem id_alg (X : HodgePair k) : (𝟙 X : X ⟶ X).alg = 𝟙 X.baseAlg := rfl

/-- The semilinear component of the identity morphism is the identity. -/
@[simp]
theorem id_mod (X : HodgePair k) : (𝟙 X : X ⟶ X).mod = LinearMap.id := rfl

/-- The semilinear component of the identity morphism acts as the identity. -/
theorem id_mod_apply (X : HodgePair k) (x : X.Index → X.baseAlg) :
    (𝟙 X : X ⟶ X).mod x = x := rfl

/-- The algebra component of a composition is the composition of algebra components. -/
@[simp]
theorem comp_alg {X Y Z : HodgePair k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).alg = f.alg ≫ g.alg := rfl

/-- The semilinear component of a composition acts as the composition of semilinear components. -/
@[simp]
theorem comp_mod_apply {X Y Z : HodgePair k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.Index → X.baseAlg) : (f ≫ g).mod x = g.mod (f.mod x) := rfl

/-- Two morphisms of Hodge pairs agree if their algebra maps agree and their semilinear maps agree
on the standard basis vectors. -/
@[ext]
theorem hom_ext {P Q : HodgePair k} {f g : P ⟶ Q} (h_ring : f.alg = g.alg)
    (h_basis : ∀ i : P.Index, f.mod (Pi.single i 1) = g.mod (Pi.single i 1)) : f = g := by
  cases f with
  | mk a m =>
    cases g with
    | mk a' m' =>
      dsimp at h_ring h_basis
      subst h_ring
      congr 1
      exact (Pi.basisFun P.baseAlg P.Index).ext fun i ↦ by simpa using h_basis i

/-- The functor $`A \mapsto (A, A^{\iota})` from {lean}`CommAlgCat k` to {lean}`HodgePair k`, acting
coordinatewise on $`A^{\iota}`. -/
@[expose] def withIndex (ι : Type u) [Fintype ι] [LinearOrder ι] :
    _root_.CommAlgCat.{u} k ⥤ HodgePair k where
  obj A := ⟨A, ι⟩
  map a :=
    ⟨a,
      { toFun x := a ∘ x
        map_add' x y := by ext i; simp
        map_smul' r x := by ext i; simp }⟩

/-- The underlying algebra of {lean}`(withIndex ι).obj A` is {lean}`A`. -/
@[simp]
theorem withIndex_obj_baseAlg (ι : Type u) [Fintype ι] [LinearOrder ι]
    (A : _root_.CommAlgCat.{u} k) : ((withIndex ι).obj A).baseAlg = A := (rfl)

/-- The index set of {lean}`(withIndex ι).obj A` is {name}`ι`. -/
@[simp]
theorem withIndex_obj_Index (ι : Type u) [Fintype ι] [LinearOrder ι]
    (A : _root_.CommAlgCat.{u} k) : ((withIndex ι).obj A).Index = ι := (rfl)

/-- The algebra component of {lean}`(withIndex ι).map f` is {lean}`f`. -/
@[simp]
theorem withIndex_map_alg {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) :
    ((withIndex ι).map f).alg = f := (rfl)

/-- The semilinear component of {lean}`(withIndex ι).map f` acts by postcomposition with {lean}`f`.
-/
@[simp]
theorem withIndex_map_mod_apply {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) (x : ι → A) :
    ((withIndex ι).map f).mod x = f ∘ x := (rfl)

/-- The semilinear component of {lean}`(withIndex ι).map f` fixes the standard basis vectors. -/
@[simp]
theorem withIndex_map_mod_single {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) (i : ι) :
    ((withIndex ι).map f).mod (Pi.single i 1) = Pi.single i 1 :=
  (Pi.single_op (fun _ ↦ f) (fun _ ↦ map_zero f.hom) i 1).symm.trans
    (congrArg (Pi.single i) (map_one f.hom))

/-- The functor $`(A, A^{\iota}) \mapsto A \oplus A^{\iota}` taking a Hodge pair to its trivial
square-zero extension. -/
@[expose] def sqZeroExt : HodgePair k ⥤ _root_.CommAlgCat.{u} k where
  obj X := _root_.CommAlgCat.sqZeroExt X.baseAlg (X.Index → X.baseAlg)
  map f := _root_.CommAlgCat.ofHom (f.alg.hom.trivSqZeroExtMapAlgHom f.mod)
  -- Intended definitional equalities: `(𝟙 X).alg.hom = AlgHom.id`, `(𝟙 X).mod = LinearMap.id`,
  -- `(f ≫ g).alg.hom = g.alg.hom.comp f.alg.hom`, and `(f ≫ g).mod = g.mod.comp f.mod`.
  map_id _ := _root_.CommAlgCat.hom_ext (AlgHom.trivSqZeroExtMapAlgHom_id (k := k))
  map_comp f g := _root_.CommAlgCat.hom_ext
    (AlgHom.trivSqZeroExtMapAlgHom_comp f.alg.hom g.alg.hom g.mod f.mod)

/-- On objects, {name}`sqZeroExt` sends $`(A, A^{\iota})` to
{lean}`_root_.CommAlgCat.sqZeroExt X.baseAlg (X.Index → X.baseAlg)`. -/
@[simp]
theorem sqZeroExt_obj (X : HodgePair k) :
    sqZeroExt.obj X = _root_.CommAlgCat.sqZeroExt X.baseAlg (X.Index → X.baseAlg) := (rfl)

/-- On morphisms, {lean}`sqZeroExt.map f` acts by {lean}`f.alg` on the base component and
{lean}`f.mod` on the module component. -/
@[simp]
theorem sqZeroExt_map_hom_apply {X Y : HodgePair k} (f : X ⟶ Y)
    (x : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) :
    (sqZeroExt.map f).hom x = inl (f.alg x.fst) + inr (f.mod x.snd) :=
  AlgHom.trivSqZeroExtMapAlgHom_apply f.alg.hom f.mod x

/-- The functor $`(A, A^{\iota}) \mapsto \bigwedge_A A^{\iota}` taking a Hodge pair to its exterior
algebra as a {lean}`k`-algebra.
-/
@[expose] noncomputable def exteriorAlg : HodgePair k ⥤ AlgCat.{u} k where
  obj X := AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  map f := AlgCat.ofHom <|
    AlgHom.mk' (ExteriorAlgebra.semilinearMap f.mod) fun r x ↦ by
      simpa only [algebraMap_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] using
        ExteriorAlgebra.semilinearMap_smul f.mod (algebraMap k _ r) x
  map_id _ := by
    ext x
    exact DFunLike.congr_fun ExteriorAlgebra.semilinearMap_id x
  map_comp f g := by
    have := instRingHomCompTripleComp f g
    ext x
    exact ExteriorAlgebra.semilinearMap_comp_apply g.mod f.mod x

/-- On objects, {name}`exteriorAlg` sends $`(A, A^{\iota})` to the exterior algebra
$`\bigwedge_A A^{\iota}`. -/
@[simp]
theorem exteriorAlg_obj (X : HodgePair k) :
    exteriorAlg.obj X = AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := (rfl)

/-- On morphisms, {lean}`exteriorAlg.map f` acts as {lean}`ExteriorAlgebra.semilinearMap f.mod`. -/
@[simp]
theorem exteriorAlg_map_hom_apply {X Y : HodgePair k} (f : X ⟶ Y)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    (exteriorAlg.map f).hom x = ExteriorAlgebra.semilinearMap f.mod x := (rfl)

/-- The exterior-algebra coefficient functor on {lean}`HodgePair k`, valued in
{name}`AddCommGrpCat`. -/
noncomputable abbrev exteriorAddCommGrp : HodgePair.{u} k ⥤ AddCommGrpCat.{u} :=
  Functor.moduleCoeff (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))

/-- The action of {lean}`k` on the exterior-algebra coefficients
$`(A, A^{\iota}) \mapsto \bigwedge_A A^{\iota}` by scalar multiplication. -/
noncomputable abbrev exteriorAction : k →+* End (exteriorAddCommGrp (k := k)) :=
  Functor.moduleScalarAction (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))

/-- On morphisms, {lean}`exteriorAddCommGrp.map f` acts as
{lean}`ExteriorAlgebra.semilinearMap f.mod`. -/
theorem exteriorAddCommGrp_map_apply {X Y : HodgePair.{u} k} (f : X ⟶ Y)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    exteriorAddCommGrp.map f x = ExteriorAlgebra.semilinearMap f.mod x :=
  (rfl)

/-- Module scaling $`(A, M) \mapsto (id_A, m \mapsto t \cdot m)` as an endomorphism of the identity
functor on {lean}`HodgePair k`. -/
noncomputable def scaleEnd (t : k) : 𝟭 (HodgePair.{u} k) ⟶ 𝟭 (HodgePair.{u} k) where
  app X :=
    { alg := 𝟙 X.baseAlg
      mod := algebraMap k X.baseAlg t •
        (LinearMap.id : (X.Index → X.baseAlg) →ₗ[X.baseAlg] (X.Index → X.baseAlg)) }
  naturality {X Y} f := by
    apply hom_ext
    · simp
    · intro i
      rw [comp_mod_apply, comp_mod_apply]
      calc
        algebraMap k Y.baseAlg t • f.mod (Pi.single i 1)
          = f.alg.hom (algebraMap k X.baseAlg t) • f.mod (Pi.single i 1) := by
              rw [AlgHom.commutes]
        _ = f.mod (algebraMap k X.baseAlg t • Pi.single i 1) :=
              (f.mod.map_smulₛₗ (algebraMap k X.baseAlg t) (Pi.single i 1)).symm

/-- The algebra component of {lean}`(scaleEnd t).app X` is the identity. -/
@[simp]
theorem scaleEnd_app_alg (t : k) (X : HodgePair.{u} k) :
    ((scaleEnd t).app X).alg = 𝟙 X.baseAlg :=
  (rfl)

/-- The module component of {lean}`(scaleEnd t).app X` scales by {lean}`algebraMap k X.baseAlg t`.
-/
theorem scaleEnd_app_mod_apply (t : k) (X : HodgePair.{u} k) (x : X.Index → X.baseAlg) :
    ((scaleEnd t).app X).mod x = algebraMap k X.baseAlg t • x :=
  (rfl)

/-- On {name}`exteriorAddCommGrp`, {lean}`(scaleEnd t).app X` acts as {name}`ExteriorAlgebra.map` of
scalar multiplication by {lean}`algebraMap k X.baseAlg t`. -/
theorem exteriorAddCommGrp_map_scaleEnd_app (t : k) (X : HodgePair.{u} k)
    (x : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    exteriorAddCommGrp.map ((scaleEnd t).app X) x =
      ExteriorAlgebra.map
        (algebraMap k X.baseAlg t •
          (LinearMap.id : (X.Index → X.baseAlg) →ₗ[X.baseAlg] (X.Index → X.baseAlg))) x := by
  rw [exteriorAddCommGrp_map_apply]
  -- `((scaleEnd t).app X).mod` is, by definition of `scaleEnd`, the `X.baseAlg`-linear map
  -- `algebraMap k X.baseAlg t • LinearMap.id`, semilinear over `𝟙 X.baseAlg = RingHom.id`; it
  -- cannot be rewritten to that form because the two sides have different semilinear types.
  exact DFunLike.congr_fun
    (ExteriorAlgebra.semilinearMap_linearMap
      (algebraMap k X.baseAlg t •
        (LinearMap.id : (X.Index → X.baseAlg) →ₗ[X.baseAlg] (X.Index → X.baseAlg)))) x

/-- Scaling by $`1` is the identity. -/
@[simp]
theorem scaleEnd_one : scaleEnd (1 : k) = 𝟙 (𝟭 (HodgePair.{u} k)) := by
  ext X : 2
  refine hom_ext rfl fun i ↦ ?_
  -- `simp` does not see through `(𝟭 _).obj X`, so the module component is rewritten directly.
  rw [scaleEnd_app_mod_apply, map_one, one_smul, NatTrans.id_app, id_mod_apply]

/-- Scaling by $`s \cdot t` is scaling by {lean}`t`, then by {lean}`s`. -/
theorem scaleEnd_mul (s t : k) :
    scaleEnd (s * t) = scaleEnd t ≫ (scaleEnd s : 𝟭 (HodgePair.{u} k) ⟶ _) := by
  ext X : 2
  refine hom_ext (by simp) fun i ↦ ?_
  -- `simp` does not see through `(𝟭 _).obj X`, so the module component is rewritten directly.
  rw [NatTrans.comp_app, comp_mod_apply, scaleEnd_app_mod_apply, scaleEnd_app_mod_apply,
    scaleEnd_app_mod_apply, map_mul, mul_smul]

/-- A morphism of Hodge pairs sending standard basis vectors along an order embedding {lean}`j` maps
the basis wedge form of {lean}`s` to the basis wedge form of {lean}`s.map j.toEmbedding`. -/
theorem semilinearMap_mod_basis {P Q : HodgePair k} (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.mod (Pi.single i 1) = Pi.single (j i) 1) (s : Finset P.Index) :
    ExteriorAlgebra.semilinearMap f.mod ((Pi.basisFun P.baseAlg P.Index).ExteriorAlgebra s) =
      (Pi.basisFun Q.baseAlg Q.Index).ExteriorAlgebra (s.map j.toEmbedding) :=
  ExteriorAlgebra.semilinearMap_basis f.mod (Pi.basisFun P.baseAlg P.Index)
    (Pi.basisFun Q.baseAlg Q.Index) j (by simpa only [Pi.basisFun_apply] using h_basis) s

/-- Under {lean}`(withIndex ι).map f`, the coordinate of a form in the exterior algebra basis
transforms by applying {lean}`f`. -/
@[simp]
theorem repr_withIndex_map {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B)
    (x : ExteriorAlgebra A (ι → A)) (s : Finset ι) :
    (Pi.basisFun B ι).ExteriorAlgebra.repr
        (ExteriorAlgebra.semilinearMap ((withIndex ι).map f).mod x) s =
      f ((Pi.basisFun A ι).ExteriorAlgebra.repr x s) :=
  ExteriorAlgebra.repr_semilinearMap_apply ((withIndex ι).map f).mod
    (Pi.basisFun A ι) (Pi.basisFun B ι)
    (fun i ↦ (congrArg ((withIndex ι).map f).mod (Pi.basisFun_apply A ι i)).trans
      ((withIndex_map_mod_single f i).trans (Pi.basisFun_apply B ι i).symm)) x s

/-- For a localization $`f : A \longrightarrow B` at a submonoid {lean}`M : Submonoid A`, a morphism
$`(A, A^{\iota}) \longrightarrow Z` factors (necessarily uniquely) through
{lean}`(withIndex ι).map f` iff its algebra map sends every element of {lean}`M` to a unit. -/
theorem existsUnique_lift_iff {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) {M : Submonoid A}
    (h_loc : M.IsLocalizationMap f.hom.toRingHom)
    {Z : HodgePair k} (φ : (withIndex ι).obj A ⟶ Z) :
    (∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ) ↔
      ∀ m : M, IsUnit (φ.alg (m : A)) := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.hom.commutes r).symm
  have : IsLocalization M B := ⟨h_loc⟩
  constructor
  · rintro ⟨y, rfl, -⟩ m
    exact (IsLocalization.map_units B m).map y.alg.hom
  · intro hm
    let liftAlg : B ⟶ Z.baseAlg :=
      _root_.CommAlgCat.ofHom
        (IsLocalization.liftAlgHom (A := k) (M := M) (S := B)
          (f := (φ.alg.hom : A →ₐ[k] Z.baseAlg)) hm)
    let liftMod : (ι → B) →ₛₗ[(liftAlg.hom : B →+* Z.baseAlg)] (Z.Index → Z.baseAlg) :=
      ((Pi.basisFun B ι).semilinearMapEquivFun Z.baseAlg liftAlg.hom.toRingHom).symm
        (fun i ↦ φ.mod (Pi.single i 1))
    have h_liftMod (i : ι) : liftMod (Pi.single i 1) = φ.mod (Pi.single i 1) := by
      rw [← Pi.basisFun_apply B ι i]
      exact (Pi.basisFun B ι).semilinearMapEquivFun_symm_apply_basis Z.baseAlg
        liftAlg.hom.toRingHom (fun j ↦ φ.mod (Pi.single j 1)) i
    have h_liftEq (x : A) : (f ≫ liftAlg) x = φ.alg x :=
      IsLocalization.lift_eq (M := M) (S := B) (g := (φ.alg.hom.toRingHom : A →+* Z.baseAlg)) hm x
    refine ⟨⟨liftAlg, liftMod⟩, hom_ext (_root_.CommAlgCat.hom_ext (AlgHom.ext h_liftEq))
      fun i ↦ ?_, fun y hy ↦ hom_ext ?_ fun i ↦ ?_⟩
    · exact (comp_mod_apply ((withIndex ι).map f) ⟨liftAlg, liftMod⟩ (Pi.single i 1)).trans <|
        (congrArg liftMod (withIndex_map_mod_single f i)).trans (h_liftMod i)
    · have h_fst : f ≫ y.alg = φ.alg := congrArg Hom.alg hy
      have h_alg : (y.alg.hom : B →ₐ[k] Z.baseAlg) = liftAlg.hom :=
        IsLocalization.algHom_ext (R := k) (L := B) M
          (AlgHom.ext fun x ↦
            (congrArg (fun u : A ⟶ Z.baseAlg ↦ u x) h_fst).trans (h_liftEq x).symm)
      exact _root_.CommAlgCat.hom_ext h_alg
    · have h_snd := congrArg (fun h : (withIndex ι).obj A ⟶ Z ↦ h.mod (Pi.single i 1)) hy
      exact (congrArg y.mod (withIndex_map_mod_single f i)).symm.trans <|
        (comp_mod_apply ((withIndex ι).map f) y (Pi.single i 1)).symm.trans <|
        h_snd.trans (h_liftMod i).symm

/-- For a localization $`f : A \longrightarrow B` at the powers of $`g : A`, a morphism
$`(A, A^{\iota}) \longrightarrow Z` factors (necessarily uniquely) through
{lean}`(withIndex ι).map f` iff its algebra map sends {lean}`g` to a unit. -/
theorem existsUnique_lift_away_iff {ι : Type u} [Fintype ι] [LinearOrder ι]
    {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) (g : A)
    (h_loc : (Submonoid.powers g).IsLocalizationMap f.hom.toRingHom)
    {Z : HodgePair k} (φ : (withIndex ι).obj A ⟶ Z) :
    (∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ) ↔ IsUnit (φ.alg g) := by
  rw [existsUnique_lift_iff f h_loc φ]
  constructor
  · intro h
    exact h ⟨g, Submonoid.mem_powers g⟩
  · rintro hg ⟨x, n, rfl⟩
    exact (map_pow (φ.alg.hom : A →ₐ[k] Z.baseAlg) g n).symm ▸ hg.pow n

end HodgePair

end TauCeti.CommAlgCat
