/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.CategoryTheory.Preadditive.FunctorCocycle
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Cocycle
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic

import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import scripts.DocRoles

set_option doc.verso true

/-!
# The category of Hodge–Tate pairs and the contraction 1-cocycle

A _Hodge–Tate pair_ over a commutative ring $`R` at a prime $`p` is a $`p`-adic test $`S` together
with a finite free module $`M = T^r` over its generic ring $`T = S[1/p]`. A morphism
$`(S, M) \longrightarrow (S', M')` consists of a map of $`p`-adic tests $`f : S \longrightarrow S'`
and a semilinear pair map $`\varphi` from $`M` to $`T' \times M'`, semilinear along $`T \to T'`,
composed via the twisted law {name}`LinearMap.pairComp`.

This file builds the category {forward}`TauCeti.PadicTest.HodgeTatePair` of $`p` and $`R`, the
exterior algebra functor
{forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorAlg)}`exteriorAlg`
sending $`(S, M)` to $`\bigwedge_T M`, the contraction 1-cocycle
{forward (full := TauCeti.PadicTest.HodgeTatePair.contractionCocycle)}`contractionCocycle` in
{name}`TauCeti.FunctorCocycle`, and the basis universal property
{forward (full := TauCeti.PadicTest.HodgeTatePair.existsUnique_hom)}`existsUnique_hom` showing that
a morphism out of $`(S, T^r)` is uniquely determined by its test map and the images of the standard
basis vectors.

## Main definitions and results

* {forward}`TauCeti.PadicTest.HodgeTatePair`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.GenericRing)}`HodgeTatePair.GenericRing`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.FreeModule)}`HodgeTatePair.FreeModule`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.Hom)}`HodgeTatePair.Hom`: Hodge–Tate pairs and
  their category instance ({forward (full := TauCeti.PadicTest.HodgeTatePair.hom_ext)}`hom_ext`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.id_testHom)}`id_testHom`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.id_modHom_apply)}`id_modHom_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.comp_testHom)}`comp_testHom`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.comp_modHom_apply)}`comp_modHom_apply`).
* {forward}`TauCeti.PadicTest.HodgeTatePair.forgetTest`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.forgetTest_obj)}`forgetTest_obj`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.forgetTest_map)}`forgetTest_map`): the forgetful
  functor to {name (full := TauCeti.PadicTest)}`PadicTest` of $`p` and $`R`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.exteriorAlg`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorAlg_obj)}`exteriorAlg_obj`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorAlg_map_apply)}`exteriorAlg_map_apply`):
  the exterior algebra functor from {forward}`TauCeti.PadicTest.HodgeTatePair` of $`p` and $`R` to
  {name}`AddCommGrpCat`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.genericAddCommGrp`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.genericAddCommGrp_obj)}`genericAddCommGrp_obj`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.genericAddCommGrp_map_apply)}`genericAddCommGrp_map_apply`):
  the generic-ring functor $`(S, M) \mapsto T = S[1/p]` into {name}`AddCommGrpCat`, built by
  composing {forward (full := TauCeti.PadicTest.HodgeTatePair.forgetTest)}`forgetTest` with
  {name (full := TauCeti.PadicTest.genericFunctor)}`PadicTest.genericFunctor` and the forgetful
  functors.
* {forward}`TauCeti.PadicTest.HodgeTatePair.exteriorProj`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorProj_app_apply)}`exteriorProj_app_apply`):
  the degree-zero projection
  $`\operatorname{exteriorAlg}(p, R) \longrightarrow \operatorname{genericAddCommGrp}(p, R)` via
  {name}`ExteriorAlgebra.algebraMapInv`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.genericScalarEnd`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.genericScalarEnd_app_apply)}`genericScalarEnd_app_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.genericScalarEnd_pow)}`genericScalarEnd_pow`),
  {forward}`TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd_app_apply)}`exteriorScalarEnd_app_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd_comp_exteriorProj)}`exteriorScalarEnd_comp_exteriorProj`),
  {forward}`TauCeti.PadicTest.HodgeTatePair.scaleModule`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.scaleModule_app_apply)}`scaleModule_app_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.scaleModule_comp_exteriorProj)}`scaleModule_comp_exteriorProj`):
  natural endomorphisms induced by a natural family of scalars $`a(P)` in the generic ring of $`P`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.contractionCocycle`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.contractionCocycle_component_apply)}`contractionCocycle_component_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd_app_comp_contractionCocycle_component)}`exteriorScalarEnd_app_comp_contractionCocycle_component`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.scaleModule_app_comp_contractionCocycle_component)}`scaleModule_app_comp_contractionCocycle_component`):
  the contraction 1-cocycle on
  {forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorAlg)}`exteriorAlg`, packaged as a
  {name}`TauCeti.FunctorCocycle`, together with its compatibility with
  {forward (full := TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd)}`exteriorScalarEnd` and
  {forward (full := TauCeti.PadicTest.HodgeTatePair.scaleModule)}`scaleModule`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.existsUnique_hom`: morphisms out of $`(S, T^r)` are
  uniquely determined by the map of tests and the images of the standard basis vectors
  {name}`Pi.single` at $`i` with value $`1`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/HodgeTate/Map.lean][Map] (the source's HodgeTatePair structure,
its contraction cocycle, its basis universal property,
its module scaling, its scalar action generalized to arbitrary
natural scalar families, and the degree-zero projection used in the source's contraction power).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Map]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/Map.lean
-/

public section

universe u

open CategoryTheory ExteriorAlgebra

namespace TauCeti.PadicTest

/-- A _Hodge–Tate pair_ $`(S, T^r)` over {lean}`R` at a prime {lean}`p`: a {lean}`p`-adic test $`S`
together with the rank $`r` of a finite free module over its generic ring $`T = S[1/p]`. -/
structure HodgeTatePair (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] where
  /-- The underlying {lean}`p`-adic test. -/
  test : PadicTest p R
  /-- The rank of the free module over the generic ring. -/
  rank : ℕ

namespace HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The generic ring $`T = S[1/p]` of a Hodge–Tate pair. -/
abbrev GenericRing (P : HodgeTatePair p R) : Type u := P.test.GenericRing

/-- The free module $`T^r` of a Hodge–Tate pair. -/
abbrev FreeModule (P : HodgeTatePair p R) : Type u := Fin P.rank → P.GenericRing

/-- A morphism of Hodge–Tate pairs $`(S, M) \longrightarrow (S', M')`: a map of {lean}`p`-adic tests
{forward (full := TauCeti.PadicTest.HodgeTatePair.Hom.testHom)}`testHom` : $`S \longrightarrow S'`
together with a semilinear pair map
{forward (full := TauCeti.PadicTest.HodgeTatePair.Hom.modHom)}`modHom` : $`M \to T' \times M'`,
semilinear along $`T \to T'`. -/
structure Hom (P Q : HodgeTatePair p R) where
  /-- The underlying morphism of {lean}`p`-adic tests. -/
  testHom : P.test ⟶ Q.test
  /-- The semilinear pair map $`M \to T' \times M'`. -/
  modHom : P.FreeModule →ₛₗ[(genericRingMap (c := P.test) testHom).toRingHom]
    Q.GenericRing × Q.FreeModule

noncomputable instance : CategoryStruct.{u} (HodgeTatePair p R) where
  Hom := Hom
  id P :=
    { testHom := 𝟙 P.test
      modHom :=
        { toFun := LinearMap.inr P.GenericRing P.GenericRing P.FreeModule
          map_add' := (LinearMap.inr P.GenericRing P.GenericRing P.FreeModule).map_add
          map_smul' r m := by
            simp [(LinearMap.inr P.GenericRing P.GenericRing P.FreeModule).map_smul] } }
  comp {P Q W} f g :=
    { testHom := f.testHom ≫ g.testHom
      modHom :=
        g.modHom.pairComp (c := (genericRingMap (c := P.test) (f.testHom ≫ g.testHom)).toRingHom)
          f.modHom }

/-- Two morphisms of Hodge–Tate pairs are equal when their test maps and module pair maps agree. -/
@[ext]
theorem hom_ext {P Q : HodgeTatePair p R} {f g : P ⟶ Q} (ht : f.testHom = g.testHom)
    (hm : ∀ m : P.FreeModule, f.modHom m = g.modHom m) : f = g := by
  cases f; cases g
  simp only at ht
  subst ht
  congr 1
  exact LinearMap.ext hm

@[simp]
theorem id_testHom (P : HodgeTatePair p R) : (𝟙 P : P ⟶ P).testHom = 𝟙 P.test :=
  rfl

@[simp]
theorem id_modHom_apply (P : HodgeTatePair p R) (m : P.FreeModule) :
    (𝟙 P : P ⟶ P).modHom m = (0, m) :=
  rfl

@[simp]
theorem comp_testHom {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W) :
    (f ≫ g).testHom = f.testHom ≫ g.testHom :=
  rfl

@[simp]
theorem comp_modHom_apply {P Q W : HodgeTatePair p R} (f : P ⟶ Q) (g : Q ⟶ W) (m : P.FreeModule) :
    (f ≫ g).modHom m =
      (genericRingMap (c := Q.test) g.testHom (f.modHom m).fst + (g.modHom (f.modHom m).snd).fst,
        (g.modHom (f.modHom m).snd).snd) :=
  Prod.ext (LinearMap.pairComp_apply_fst g.modHom f.modHom m)
    (LinearMap.pairComp_apply_snd g.modHom f.modHom m)

noncomputable instance : Category.{u} (HodgeTatePair p R) where
  id_comp f := hom_ext (Category.id_comp _) fun m ↦ by
    rw [comp_modHom_apply, id_modHom_apply]; simp
  comp_id f := hom_ext (Category.comp_id _) fun m ↦ by
    rw [comp_modHom_apply, id_modHom_apply]; simp
  assoc f g h :=
    hom_ext (Category.assoc _ _ _) fun m ↦
      congrArg (· m) (LinearMap.pairComp_assoc h.modHom g.modHom f.modHom).symm

/-- The forgetful functor from Hodge–Tate pairs to {lean}`p`-adic tests. Marked {attr}`@[expose]` so
Lean's module system exposes {name (full := Prefunctor.obj)}`obj` in the signature of
{forward}`forgetTest_map`. -/
@[expose]
def forgetTest (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HodgeTatePair p R ⥤ PadicTest p R where
  obj P := P.test
  map f := f.testHom

@[simp]
theorem forgetTest_obj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (P : HodgeTatePair p R) :
    (forgetTest p R).obj P = P.test :=
  (rfl)

@[simp]
theorem forgetTest_map (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (forgetTest p R).map f = f.testHom :=
  (rfl)

/-- The exterior algebra functor $`(S, M) \mapsto \bigwedge_T M` from Hodge–Tate pairs to
{name}`AddCommGrpCat`. Marked {attr}`@[expose]` so Lean's module system exposes
{name (full := Prefunctor.obj)}`obj` in the signatures of {forward}`exteriorAlg_map_apply` and
{forward}`contractionCocycle_component_apply`. -/
@[expose]
noncomputable def exteriorAlg (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HodgeTatePair p R ⥤ AddCommGrpCat.{u} where
  obj P := AddCommGrpCat.of (ExteriorAlgebra P.GenericRing P.FreeModule)
  map {P Q} f := AddCommGrpCat.ofHom
    (semilinearMap
      (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)).toAddMonoidHom
  map_id P := by
    have h_id : ∀ x : ExteriorAlgebra P.GenericRing P.FreeModule,
        semilinearMap
          (LinearMap.snd P.GenericRing P.GenericRing P.FreeModule ∘ₛₗ (𝟙 P : P ⟶ P).modHom)
          x = x := fun x ↦ by
      induction x using ExteriorAlgebra.induction with
      | algebraMap r => simp [semilinearMap_algebraMap]
      | ι m => rw [semilinearMap_ι, LinearMap.comp_apply, id_modHom_apply, LinearMap.snd_apply]
      | add x y hx hy => rw [map_add, hx, hy]
      | mul x y hx hy => rw [map_mul, hx, hy]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext h_id)
  map_comp {P Q W} f g := by
    exact AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun x ↦ semilinearMap_snd_pairComp g.modHom f.modHom x)

@[simp]
theorem exteriorAlg_obj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (P : HodgeTatePair p R) :
    (exteriorAlg p R).obj P = AddCommGrpCat.of (ExteriorAlgebra P.GenericRing P.FreeModule) :=
  (rfl)

@[simp]
theorem exteriorAlg_map_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorAlg p R).map f x =
      semilinearMap (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x :=
  (rfl)

/-- The generic-ring functor $`(S, M) \mapsto T = S[1/p]` from Hodge–Tate pairs to
{name}`AddCommGrpCat`, obtained by composing {name}`forgetTest`, {name}`PadicTest.genericFunctor`,
and the forgetful functors to {name}`AddCommGrpCat`. -/
-- Marked `@[expose]` so Lean's module system exposes `obj` in the signatures of
-- `genericAddCommGrp_map_apply` and `exteriorProj_app_apply`.
@[expose]
noncomputable def genericAddCommGrp (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HodgeTatePair p R ⥤ AddCommGrpCat.{u} :=
  forgetTest p R ⋙ genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙
    forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}

@[simp]
theorem genericAddCommGrp_obj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    (P : HodgeTatePair p R) :
    (genericAddCommGrp p R).obj P = AddCommGrpCat.of P.GenericRing :=
  (rfl)

@[simp]
theorem genericAddCommGrp_map_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.GenericRing) :
    (genericAddCommGrp p R).map f x = genericRingMap (c := P.test) f.testHom x :=
  (rfl)

/-- The degree-zero projection $`\bigwedge_T M \longrightarrow T` on Hodge–Tate pairs, given by
{name}`ExteriorAlgebra.algebraMapInv`. -/
noncomputable def exteriorProj (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    exteriorAlg p R ⟶ genericAddCommGrp p R where
  app P := AddCommGrpCat.ofHom
    (RingHom.toAddMonoidHom
      (ExteriorAlgebra.algebraMapInv (R := P.GenericRing) (M := P.FreeModule)).toRingHom)
  naturality {P Q} f := AddCommGrpCat.ext fun x ↦ by
    -- Unfold `exteriorAlg` / `genericAddCommGrp` / `AddCommGrpCat.ofHom` wrappers to the raw maps.
    change ExteriorAlgebra.algebraMapInv
        (semilinearMap (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x) =
      genericRingMap (c := P.test) f.testHom (ExteriorAlgebra.algebraMapInv x)
    exact algebraMapInv_semilinearMap
      (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x

@[simp]
theorem exteriorProj_app_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorProj p R).app P x = ExteriorAlgebra.algebraMapInv x :=
  (rfl)

/-- Multiplication by a natural family of scalars $`a(P)` in the generic ring of $`P` on
{lean}`genericAddCommGrp p R`. -/
noncomputable def genericScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    genericAddCommGrp p R ⟶ genericAddCommGrp p R where
  app P := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (a P))
  naturality {P Q} f := AddCommGrpCat.ext fun (x : P.GenericRing) ↦ by
    -- Unfold `genericAddCommGrp` / `AddCommGrpCat.ofHom` wrappers to the underlying ring map.
    change a Q * genericRingMap (c := P.test) f.testHom x =
      genericRingMap (c := P.test) f.testHom (a P * x)
    rw [map_mul, ha f]

@[simp]
theorem genericScalarEnd_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : P.GenericRing) :
    (genericScalarEnd a ha).app P x = a P * x :=
  (rfl)

/-- The {lean}`n`-th endomorphism power of {lean}`genericScalarEnd a ha` is multiplication by
$`a P^n`. -/
theorem genericScalarEnd_pow
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) (n : ℕ) :
    ((End.of (genericScalarEnd a ha)) ^ n).asHom =
      genericScalarEnd (fun P ↦ a P ^ n) (fun f ↦ by rw [map_pow, ha f]) := by
  induction n with
  | zero =>
    rw [pow_zero, End.one_asHom]
    refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
    rw [NatTrans.id_app, AddCommGrpCat.id_apply, genericScalarEnd_app_apply _ _ P x, pow_zero]
    exact (one_mul (M := P.GenericRing) x).symm
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, ih]
    refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
    rw [NatTrans.comp_app, AddCommGrpCat.comp_apply]
    dsimp only [End.of]
    rw [genericScalarEnd_app_apply a ha P x, genericScalarEnd_app_apply _ _ P _,
      genericScalarEnd_app_apply _ _ P x, pow_succ]
    exact (mul_assoc (a P ^ n) (a P) x).symm

/-- Scalar multiplication by a natural family of scalars $`a(P)` in the generic ring of $`P` on
{lean}`exteriorAlg p R`. -/
noncomputable def exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorAlg p R ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (DistribSMul.toAddMonoidHom (ExteriorAlgebra P.GenericRing P.FreeModule) (a P))
  naturality {P Q} f := AddCommGrpCat.ext fun (x : ExteriorAlgebra P.GenericRing P.FreeModule) ↦ by
    -- Unfold `exteriorAlg` / `AddCommGrpCat.ofHom` wrappers to the semilinear map.
    change a Q • semilinearMap
        (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x =
      semilinearMap
        (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) (a P • x)
    rw [semilinearMap_smul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha f]

@[simp]
theorem exteriorScalarEnd_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (exteriorScalarEnd a ha).app P x = a P • x :=
  (rfl)

/-- The endomorphism of {lean}`exteriorAlg p R` induced by scaling each free module by $`a(P)`
($`m \mapsto a P \cdot m`). -/
noncomputable def scaleModule
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorAlg p R ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (RingHom.toAddMonoidHom
      (ExteriorAlgebra.map
        (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule))).toRingHom)
  naturality {P Q} f := AddCommGrpCat.ext fun (x : ExteriorAlgebra P.GenericRing P.FreeModule) ↦ by
    -- Unfold `exteriorAlg` / `AddCommGrpCat.ofHom` wrappers to the semilinear map.
    change ExteriorAlgebra.map
        (a Q • (LinearMap.id : Q.FreeModule →ₗ[Q.GenericRing] Q.FreeModule))
        (semilinearMap (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) x) =
      semilinearMap (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom)
        (ExteriorAlgebra.map
          (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) x)
    rw [semilinearMap_map_smul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha f]

@[simp]
theorem scaleModule_app_apply
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (P : HodgeTatePair p R) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (scaleModule a ha).app P x =
      ExteriorAlgebra.map (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) x :=
  (rfl)

/-- {lean}`exteriorScalarEnd a ha` commutes with the degree-zero projection {name}`exteriorProj`. -/
@[reassoc]
theorem exteriorScalarEnd_comp_exteriorProj
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    exteriorScalarEnd a ha ≫ exteriorProj p R = exteriorProj p R ≫ genericScalarEnd a ha := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
    exteriorScalarEnd_app_apply a ha P x, exteriorProj_app_apply p R P _,
    exteriorProj_app_apply p R P x, genericScalarEnd_app_apply a ha P _]
  have h := map_smul (X := ExteriorAlgebra P.GenericRing P.FreeModule)
    (ExteriorAlgebra.algebraMapInv (R := P.GenericRing) (M := P.FreeModule)) (a P) x
  rw [smul_eq_mul] at h
  exact h

/-- {lean}`scaleModule a ha` fixes the degree-zero projection {name}`exteriorProj`. -/
@[reassoc (attr := simp)]
theorem scaleModule_comp_exteriorProj
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    scaleModule a ha ≫ exteriorProj p R = exteriorProj p R := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, AddCommGrpCat.comp_apply, scaleModule_app_apply a ha P x,
    exteriorProj_app_apply p R P _, exteriorProj_app_apply p R P x]
  exact algebraMapInv_map
    (a P • (LinearMap.id : P.FreeModule →ₗ[P.GenericRing] P.FreeModule)) x

/-- The contraction 1-cocycle on {lean}`exteriorAlg p R`, sending $`f : P \longrightarrow Q` to
{name}`ExteriorAlgebra.semilinearContraction` applied to the pair map
{name (full := TauCeti.PadicTest.HodgeTatePair.Hom.modHom)}`modHom` of $`f`. -/
noncomputable def contractionCocycle (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    FunctorCocycle (exteriorAlg p R) (exteriorAlg p R) where
  component f := AddCommGrpCat.ofHom (semilinearContraction f.modHom).toAddMonoidHom
  cocycle_comp f g :=
    AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun x ↦ semilinearContraction_pairComp g.modHom f.modHom x)

@[simp]
theorem contractionCocycle_component_apply (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : ExteriorAlgebra P.GenericRing P.FreeModule) :
    (contractionCocycle p R).component f x = semilinearContraction f.modHom x :=
  (rfl)

/-- Scalar multiplication {lean}`exteriorScalarEnd a ha` commutes with each component of
{lean}`contractionCocycle p R`. -/
@[reassoc]
theorem exteriorScalarEnd_app_comp_contractionCocycle_component
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (exteriorScalarEnd a ha).app P ≫ (contractionCocycle p R).component f =
      (contractionCocycle p R).component f ≫ (exteriorScalarEnd a ha).app Q := by
  refine AddCommGrpCat.ext fun x ↦ ?_
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, exteriorScalarEnd_app_apply a ha P x,
    contractionCocycle_component_apply p R f _, contractionCocycle_component_apply p R f x,
    exteriorScalarEnd_app_apply a ha Q _]
  have h := (semilinearContraction f.modHom).map_smulₛₗ (a P) x
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha f] at h
  exact h

/-- Precomposing a component of {lean}`contractionCocycle p R` with {lean}`scaleModule a ha` equals
postcomposing with {lean}`scaleModule a ha ≫ exteriorScalarEnd a ha`. -/
@[reassoc]
theorem scaleModule_app_comp_contractionCocycle_component
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    (scaleModule a ha).app P ≫ (contractionCocycle p R).component f =
      (contractionCocycle p R).component f ≫ (scaleModule a ha ≫ exteriorScalarEnd a ha).app Q := by
  refine AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
    AddCommGrpCat.comp_apply, scaleModule_app_apply a ha P x,
    contractionCocycle_component_apply p R f _, contractionCocycle_component_apply p R f x,
    scaleModule_app_apply a ha Q _, exteriorScalarEnd_app_apply a ha Q _]
  have h := semilinearContraction_map_smul f.modHom (a P) x
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha f] at h
  exact h

/-- *Universal property of morphisms out of a Hodge–Tate pair.* A morphism $`P \longrightarrow Q` is
uniquely determined by its test map {lean}`f : P.test ⟶ Q.test` and the images $`v(i)` in
{lean}`Q.GenericRing × Q.FreeModule` of the standard basis vectors {name}`Pi.single` at $`i` with
value $`1`. -/
theorem existsUnique_hom {P Q : HodgeTatePair p R} (f : P.test ⟶ Q.test)
    (v : Fin P.rank → Q.GenericRing × Q.FreeModule) :
    ∃! g : P ⟶ Q, g.testHom = f ∧ ∀ i : Fin P.rank, g.modHom (Pi.single i 1) = v i := by
  let b := Pi.basisFun P.GenericRing (Fin P.rank)
  let σ := (genericRingMap (c := P.test) f).toRingHom
  let φ : P.FreeModule →ₛₗ[σ] Q.GenericRing × Q.FreeModule :=
    (b.semilinearMapEquivFun Q.GenericRing σ).symm v
  have hφ : ∀ i : Fin P.rank, φ (Pi.single i 1) = v i := fun i ↦ by
    simpa [b, φ, Pi.basisFun_apply] using
      b.semilinearMapEquivFun_symm_apply_basis Q.GenericRing σ v i
  refine ⟨⟨f, φ⟩, ⟨rfl, hφ⟩, fun g ⟨ht, hv⟩ ↦ hom_ext ht fun m ↦ ?_⟩
  cases g with
  | mk gt gm =>
    simp only at ht hv
    subst ht
    have hEq : gm = φ := b.ext fun i ↦ by rw [Pi.basisFun_apply, hv, hφ]
    exact congrArg (fun h ↦ h m) hEq

end HodgeTatePair

end TauCeti.PadicTest
