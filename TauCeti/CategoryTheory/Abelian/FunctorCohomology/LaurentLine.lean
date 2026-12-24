/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.Algebra.MonoidAlgebra.LaurentGluing
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing map and character twists for the Laurent projective line cover

For a commutative ring $`R`, a linearly ordered additive commutative group $`G` with nonnegative
cone $`G_+`, given by {name}`AddSubmonoid.nonneg` of $`G`, a functor $`T` from $`C` to
{name}`CommAlgCat` $`R`, and an endofunctor $`\psi` of {name}`CommAlgCat` $`R`, the cover of the
Laurent projective line by two discs is modelled on free abelian functors by the gluing morphism
$`\mathbb{Z}[\text{torus} \sqcup \text{point}] \longrightarrow \mathbb{Z}[\text{two discs}]`,
sending a torus point $`t` to $`[t^{-1}] - [t]` in the two discs and a point to the origin $`T = 0`
of the disc {name}`false`. When $`\psi = \mathbb{1}`, this gluing map is a monomorphism and commutes
with the operators $`1 - \Delta` attached to any character $`\chi`, a monoid homomorphism from
{name}`Multiplicative` $`G` to $`R`.

## Main definitions and results

* {forward}`CategoryTheory.LaurentLine.pointsSum`,
  {forward (full := CategoryTheory.LaurentLine.pointsSum_map_apply)}`pointsSum_map_apply`,
  {forward (full := CategoryTheory.LaurentLine.torusOrPoint)}`torusOrPoint`,
  {forward (full := CategoryTheory.LaurentLine.twoDiscs)}`twoDiscs`: the functor of points of a pair
  of $`R`-algebras valued in $`T`, and the pairs $`(R[G], R)` and $`(R[G_+], R[G_+])`.
* {forward}`CategoryTheory.LaurentLine.discToTorus`,
  {forward (full := CategoryTheory.LaurentLine.hom_discToTorus)}`hom_discToTorus`,
  {forward (full := CategoryTheory.LaurentLine.epi_discToTorus_subtype)}`epi_discToTorus_subtype`,
  {forward (full := CategoryTheory.LaurentLine.evalZero)}`evalZero`,
  {forward (full := CategoryTheory.LaurentLine.hom_evalZero)}`hom_evalZero`,
  {forward (full := CategoryTheory.LaurentLine.evalZero_comp)}`evalZero_comp`: the algebra maps
  $`R[G_+] \longrightarrow R[G]` (epimorphic for the inclusion $`G_+ \hookrightarrow G`) and
  evaluation at $`0`.
* {forward}`CategoryTheory.LaurentLine.gluing`,
  {forward (full := CategoryTheory.LaurentLine.gluing_app_torus)}`gluing_app_torus`,
  {forward (full := CategoryTheory.LaurentLine.gluing_app_point)}`gluing_app_point`: the gluing
  morphism
  $`\mathbb{Z}[\text{torus} \sqcup \text{point}] \longrightarrow \mathbb{Z}[\text{two discs}]` and
  its evaluation on generators.
* {forward}`CategoryTheory.LaurentLine.oneSub`,
  {forward (full := CategoryTheory.LaurentLine.oneSub_app_freeMk)}`oneSub_app_freeMk`,
  {forward (full := CategoryTheory.LaurentLine.torusOrPointTwist)}`torusOrPointTwist`,
  {forward (full := CategoryTheory.LaurentLine.hom_torusOrPointTwist_true)}`hom_torusOrPointTwist_true`,
  {forward (full := CategoryTheory.LaurentLine.torusOrPointTwist_false)}`torusOrPointTwist_false`,
  {forward (full := CategoryTheory.LaurentLine.discTwist)}`discTwist`,
  {forward (full := CategoryTheory.LaurentLine.hom_discTwist_true)}`hom_discTwist_true`,
  {forward (full := CategoryTheory.LaurentLine.hom_discTwist_false)}`hom_discTwist_false`,
  {forward (full := CategoryTheory.LaurentLine.discTwist_true_comp_discToTorus)}`discTwist_true_comp_discToTorus`,
  {forward (full := CategoryTheory.LaurentLine.discTwist_false_comp_discToTorus)}`discTwist_false_comp_discToTorus`,
  {forward (full := CategoryTheory.LaurentLine.discTwist_comp_evalZero)}`discTwist_comp_evalZero`:
  the operator $`1 - \Delta`, the character twists on the torus/point and two discs, and their
  compatibilities with {forward (full := CategoryTheory.LaurentLine.discToTorus)}`discToTorus` and
  {forward (full := CategoryTheory.LaurentLine.evalZero)}`evalZero`.
* {forward}`CategoryTheory.LaurentLine.mono_gluing`: for $`\psi = \mathbb{1}`,
  {forward (full := CategoryTheory.LaurentLine.gluing)}`gluing` is a monomorphism.
* {forward}`CategoryTheory.LaurentLine.oneSub_comp_gluing`: for $`\psi = \mathbb{1}` and any
  character $`\chi`, a monoid homomorphism from {name}`Multiplicative` $`G` to $`R`,
  {forward (full := CategoryTheory.LaurentLine.gluing)}`gluing` commutes with $`1 - \Delta`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean)
(New.Variety.PerfectLine.gluing (here {forward}`CategoryTheory.LaurentLine.gluing`),
New.Variety.PerfectLine.oneSub (here {forward}`CategoryTheory.LaurentLine.oneSub`), the source's
compatibility theorem of oneSub with gluing (here
{forward}`CategoryTheory.LaurentLine.oneSub_comp_gluing`), and
New.Variety.PerfectLine.instMonoGluing (here {forward}`CategoryTheory.LaurentLine.mono_gluing`)),
generalized from $`O^\flat`-algebras and $`\mathbb{Q}` to an arbitrary commutative ring $`R`,
linearly ordered additive commutative group $`G`, and functor $`T` from $`C` to {name}`CommAlgCat`
$`R`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open CategoryTheory

universe u v w

namespace CategoryTheory.LaurentLine

variable {R : Type w} [CommRing R]

/-- The functor {lean}`fun (c : C) ↦ Σ b : Bool, (B b ⟶ T.obj c)` of points of a pair of
{lean}`R`-algebras {lean}`B` valued in a functor {lean}`T : C ⥤ CommAlgCat R`. -/
abbrev pointsSum {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (B : Bool → CommAlgCat.{w} R) : C ⥤ Type w where
  obj c := Σ b : Bool, (B b ⟶ T.obj c)
  map f := TypeCat.ofHom fun x ↦ ⟨x.fst, x.snd ≫ T.map f⟩
  map_id _ := by ext x <;> simp
  map_comp _ _ := by ext x <;> simp

/-- Evaluating {lean}`(pointsSum T B).map f` on a point {lean}`x` postcomposes {lean}`x.snd` with
{lean}`T.map f`. -/
@[simp]
theorem pointsSum_map_apply {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (B : Bool → CommAlgCat.{w} R) {c c' : C} (f : c ⟶ c') (x : (pointsSum T B).obj c) :
    (pointsSum T B).map f x = ⟨x.fst, x.snd ≫ T.map f⟩ :=
  rfl

/-- The pair of {lean}`R`-algebras consisting of the torus algebra $`R[G]` at {name}`true` and the
point algebra {lean}`R` at {name}`false`. -/
noncomputable abbrev torusOrPoint (R G : Type w) [CommRing R] [AddCommGroup G] :
    Bool → CommAlgCat.{w} R
  | true => CommAlgCat.of R (AddMonoidAlgebra R G)
  | false => CommAlgCat.of R R

/-- The pair of {lean}`R`-algebras consisting of two copies of the disc algebra $`R[G_+]`. -/
noncomputable abbrev twoDiscs (R G : Type w) [CommRing R] [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] : Bool → CommAlgCat.{w} R
  | _ => CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))

/-- The {lean}`R`-algebra map $`R[G_+] \longrightarrow R[G]` sending $`T^a` to $`T^{f a}`. -/
noncomputable def discToTorus (R G : Type w) [CommRing R] [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] (f : AddSubmonoid.nonneg G →+ G) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶
      CommAlgCat.of R (AddMonoidAlgebra R G) :=
  CommAlgCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R f)

/-- The underlying {lean}`R`-algebra homomorphism of {name}`discToTorus` is
{name}`AddMonoidAlgebra.mapDomainAlgHom`. -/
@[simp]
theorem hom_discToTorus {G : Type w} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    (f : AddSubmonoid.nonneg G →+ G) :
    (discToTorus R G f).hom = AddMonoidAlgebra.mapDomainAlgHom R R f := by
  rfl

/-- Evaluation at $`0`: the {lean}`R`-algebra map $`R[G_+] \longrightarrow B` sending $`T^0` to $`1`
and $`T^a` to $`0` for $`a \ne 0`. -/
noncomputable def evalZero (R G : Type w) [CommRing R] [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] (B : CommAlgCat.{w} R) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶ B :=
  CommAlgCat.ofHom (AddMonoidAlgebra.evalZeroNonneg R B)

/-- The underlying {lean}`R`-algebra homomorphism of {name}`evalZero` is
{name}`AddMonoidAlgebra.evalZeroNonneg`. -/
@[simp]
theorem hom_evalZero {G : Type w} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    (B : CommAlgCat.{w} R) :
    (evalZero R G B).hom = AddMonoidAlgebra.evalZeroNonneg R B := by
  rfl

/-- Postcomposing evaluation at $`0` with an {lean}`R`-algebra map $`g : B \longrightarrow B'` gives
evaluation at $`0` into {lean}`B'`. -/
@[simp, reassoc]
theorem evalZero_comp {G : Type w} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    {B B' : CommAlgCat.{w} R} (g : B ⟶ B') :
    evalZero R G B ≫ g = evalZero R G B' :=
  CommAlgCat.hom_ext (AddMonoidAlgebra.comp_evalZeroNonneg g.hom)

/-- The inclusion $`R[G_+] \longrightarrow R[G]` is an epimorphism in {lean}`CommAlgCat R`. -/
instance epi_discToTorus_subtype {G : Type w} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    Epi (discToTorus R G (AddSubmonoid.nonneg G).subtype) :=
  ⟨fun _ _ h ↦ CommAlgCat.hom_ext <| AddMonoidAlgebra.algHom_ext_of_comp_nonneg <|
    congrArg CommAlgCat.Hom.hom h⟩

section TorusOrPointTwist

variable {G : Type w} [AddCommGroup G]

/-- The character twist $`T^s \mapsto \chi(s) T^s` on the torus algebra $`R[G]` and the identity on
the point algebra {lean}`R`. -/
noncomputable def torusOrPointTwist (χ : Multiplicative G →* R) :
    ∀ b, torusOrPoint R G b ⟶ torusOrPoint R G b
  | true => CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ)
  | false => 𝟙 _

/-- On the torus summand ({name}`true`), {lean}`torusOrPointTwist χ` is
$`\operatorname{charTwistAlgHom}(\chi)`. -/
@[simp]
theorem hom_torusOrPointTwist_true (χ : Multiplicative G →* R) :
    (torusOrPointTwist χ true).hom = AddMonoidAlgebra.charTwistAlgHom χ := by
  rfl

/-- On the point summand ({name}`false`), {lean}`torusOrPointTwist χ` is the identity. -/
@[simp]
theorem torusOrPointTwist_false (χ : Multiplicative G →* R) :
    torusOrPointTwist χ false = 𝟙 _ := by
  rfl

end TorusOrPointTwist

variable {G : Type w} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- The gluing morphism
$`\mathbb{Z}[\text{torus} \sqcup \text{point}] \longrightarrow \mathbb{Z}[\text{two discs}]`,
sending a torus point $`t` to $`[t^{-1}]` in disc {name}`false` minus $`[t]` in disc {name}`true`,
and a point $`t` to the origin of disc {name}`false`.
-/
noncomputable def gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    pointsSum T (fun b ↦ ψ.obj (torusOrPoint R G b)) ⋙ AddCommGrpCat.free ⟶
      pointsSum T (fun b ↦ ψ.obj (twoDiscs R G b)) ⋙ AddCommGrpCat.free where
  app _ := AddCommGrpCat.freeDesc fun
    | ⟨true, t⟩ =>
      AddCommGrpCat.freeMk ⟨false, ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
        AddCommGrpCat.freeMk ⟨true, ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype) ≫ t⟩
    | ⟨false, t⟩ =>
      AddCommGrpCat.freeMk ⟨false, ψ.map (evalZero R G (CommAlgCat.of R R)) ≫ t⟩
  naturality _ _ _ := by
    apply AddCommGrpCat.freeDesc_naturality
    rintro ⟨b, t⟩
    -- Disable `free_obj_coe` and `free_map` so `simp` matches `free_map_apply` on `free.map`.
    cases b <;> simp [-AddCommGrpCat.free_obj_coe, -AddCommGrpCat.free_map, Functor.comp_map,
      AddCommGrpCat.free_map_apply]

/-- Evaluation of {name}`gluing` on a generator from the torus summand ({name}`true`). -/
theorem gluing_app_torus {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R G)) ⟶ T.obj c) :
    (gluing (G := G) T ψ).app c (AddCommGrpCat.freeMk ⟨true, t⟩) =
      AddCommGrpCat.freeMk
          ⟨false, ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
        AddCommGrpCat.freeMk
          ⟨true, ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype) ≫ t⟩ :=
  AddCommGrpCat.freeDesc_apply _ _

/-- Evaluation of {name}`gluing` on a generator from the point summand ({name}`false`). -/
theorem gluing_app_point {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (CommAlgCat.of R R) ⟶ T.obj c) :
    (gluing (G := G) T ψ).app c (AddCommGrpCat.freeMk ⟨false, t⟩) =
      AddCommGrpCat.freeMk ⟨false, ψ.map (evalZero R G (CommAlgCat.of R R)) ≫ t⟩ :=
  AddCommGrpCat.freeDesc_apply _ _

/-- The endomorphism $`1 - \Delta` on $`\mathbb{Z}[\operatorname{pointsSum}(T, B)]` sending
$`[\langle b, t\rangle]` to $`[\langle b, t\rangle] - [\langle b, \Delta b \gg t\rangle]`. -/
noncomputable def oneSub {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    {B : Bool → CommAlgCat.{w} R} (Δ : ∀ b, B b ⟶ B b) :
    pointsSum T B ⋙ AddCommGrpCat.free ⟶ pointsSum T B ⋙ AddCommGrpCat.free where
  app _ := AddCommGrpCat.freeDesc fun x ↦
    AddCommGrpCat.freeMk x - AddCommGrpCat.freeMk ⟨x.fst, Δ x.fst ≫ x.snd⟩
  naturality _ _ _ := by
    apply AddCommGrpCat.freeDesc_naturality
    rintro ⟨b, t⟩
    -- Disable `free_obj_coe` and `free_map` so `simp` matches `free_map_apply` on `free.map`.
    simp [-AddCommGrpCat.free_obj_coe, -AddCommGrpCat.free_map, Functor.comp_map,
      AddCommGrpCat.free_map_apply]

/-- Evaluation of {name}`oneSub` on a generator. -/
theorem oneSub_app_freeMk {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    {B : Bool → CommAlgCat.{w} R} (Δ : ∀ b, B b ⟶ B b) (c : C) (b : Bool) (t : B b ⟶ T.obj c) :
    (oneSub T Δ).app c (AddCommGrpCat.freeMk ⟨b, t⟩) =
      AddCommGrpCat.freeMk ⟨b, t⟩ - AddCommGrpCat.freeMk ⟨b, Δ b ≫ t⟩ :=
  AddCommGrpCat.freeDesc_apply _ _

/-- The character twist $`T^a \mapsto \chi(a) T^a` on disc {name}`true` and
$`T^a \mapsto \chi(-a) T^a` on disc {name}`false`. -/
noncomputable def discTwist (χ : Multiplicative G →* R) :
    ∀ b, twoDiscs R G b ⟶ twoDiscs R G b
  | true => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative))
  | false => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative))

/-- On disc {name}`true`, {lean}`discTwist χ` is the twist by {lean}`χ` restricted to $`G_+`. -/
@[simp]
theorem hom_discTwist_true (χ : Multiplicative G →* R) :
    (discTwist χ true).hom =
      AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative) := by
  rfl

/-- On disc {name}`false`, {lean}`discTwist χ` is the twist by $`\chi \circ (-\cdot)` on $`G_+`. -/
@[simp]
theorem hom_discTwist_false (χ : Multiplicative G →* R) :
    (discTwist χ false).hom =
      AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative) := by
  rfl

/-- The character twist on disc {name}`true` intertwines with the inclusion
$`R[G_+] \longrightarrow R[G]`. -/
@[reassoc]
theorem discTwist_true_comp_discToTorus (χ : Multiplicative G →* R) :
    discTwist χ true ≫ discToTorus R G (AddSubmonoid.nonneg G).subtype =
      discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ torusOrPointTwist χ true :=
  CommAlgCat.hom_ext <|
    AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom (AddSubmonoid.nonneg G).subtype χ

/-- The character twist on disc {name}`false` intertwines with the inverted inclusion
$`R[G_+] \longrightarrow R[G]`. -/
@[reassoc]
theorem discTwist_false_comp_discToTorus (χ : Multiplicative G →* R) :
    discTwist χ false ≫ discToTorus R G (-(AddSubmonoid.nonneg G).subtype) =
      discToTorus R G (-(AddSubmonoid.nonneg G).subtype) ≫ torusOrPointTwist χ true :=
  CommAlgCat.hom_ext <|
    AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom (-(AddSubmonoid.nonneg G).subtype) χ

/-- The character twist on either disc fixes evaluation at $`0`. -/
@[simp, reassoc]
theorem discTwist_comp_evalZero (χ : Multiplicative G →* R) (b : Bool) (B : CommAlgCat.{w} R) :
    discTwist χ b ≫ evalZero R G B = evalZero R G B := by
  cases b <;> exact CommAlgCat.hom_ext (AddMonoidAlgebra.evalZeroNonneg_comp_charTwistAlgHom _)

/-- For $`\psi = \mathbb{1}`, the gluing morphism
$`\mathbb{Z}[\text{torus} \sqcup \text{point}] \longrightarrow \mathbb{Z}[\text{two discs}]` is a
monomorphism. -/
instance mono_gluing {G : Type w} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R) :
    Mono (gluing (G := G) T (𝟭 (CommAlgCat.{w} R))) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  intro c
  -- The unique `R`-algebra morphism `R ⟶ T.obj c`.
  let pt : CommAlgCat.of R R ⟶ T.obj c := CommAlgCat.ofHom (Algebra.ofId R (T.obj c))
  -- Objectwise retraction `r`: sends every disc-`false` point to `[pt]`, and sends a disc-`true`
  -- point `x` to `[pt] - [s]` when `x` extends uniquely to a torus point `s` (else `[pt]`).
  -- Then `r([origin_false]) = [pt]` and `r([t⁻¹_false] - [t_true]) = [pt] - ([pt] - [t]) = [t]`.
  let r : (pointsSum T (fun b ↦ (𝟭 (CommAlgCat.{w} R)).obj (twoDiscs R G b)) ⋙
        AddCommGrpCat.free).obj c ⟶
      (pointsSum T (fun b ↦ (𝟭 (CommAlgCat.{w} R)).obj (torusOrPoint R G b)) ⋙
        AddCommGrpCat.free).obj c :=
    AddCommGrpCat.freeDesc fun x ↦
      AddCommGrpCat.freeMk ⟨false, pt⟩ -
        cond x.fst (Function.extend
          (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
            discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s)
          (fun s ↦ AddCommGrpCat.freeMk ⟨true, s⟩) 0 x.snd) 0
  refine SplitMono.mono ⟨r, AddCommGrpCat.free_hom_ext fun
    | ⟨false, t⟩ => ?_
    | ⟨true, t⟩ => ?_⟩
  · have ht : t = pt := CommAlgCat.hom_ext (Subsingleton.elim (α := R →ₐ[R] T.obj c) t.hom pt.hom)
    dsimp only [Functor.comp_obj]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply, gluing_app_point]
    simp only [r, AddCommGrpCat.freeDesc_apply, Bool.cond_false, sub_zero, ht]
  · have hinj : Function.Injective
        (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
          discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s) :=
      fun _ _ h ↦ (cancel_epi (discToTorus R G (AddSubmonoid.nonneg G).subtype)).mp h
    dsimp only [Functor.comp_obj]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply, gluing_app_torus, map_sub]
    simp only [r, AddCommGrpCat.freeDesc_apply, Bool.cond_false, Bool.cond_true, sub_zero,
      Functor.id_map, hinj.extend_apply, sub_sub_cancel]

/-- For $`\psi = \mathbb{1}` and any character {lean}`χ : Multiplicative G →* R`, the gluing
morphism commutes with the operators $`1 - \Delta`. -/
theorem oneSub_comp_gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (χ : Multiplicative G →* R) :
    oneSub T (torusOrPointTwist χ) ≫ gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) =
      gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) ≫ oneSub T (discTwist χ) := by
  refine AddCommGrpCat.free_natTrans_ext fun c ↦ fun
    | ⟨false, t⟩ => ?_
    | ⟨true, t⟩ => ?_
  · -- `Functor.comp_obj` wraps the domain of `(oneSub _ _).app c` and `(gluing _ _).app c`,
    -- preventing `simp` from unifying them with `free.obj`; expand the evaluations with `rw` first.
    simp only [NatTrans.comp_app]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, oneSub_app_freeMk, gluing_app_point,
      oneSub_app_freeMk]
    simp [-AddCommGrpCat.free_obj_coe]
  · -- Same `Functor.comp_obj` wrapping as in the point case: expand inner, distribute, then outer.
    simp only [NatTrans.comp_app]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, oneSub_app_freeMk, gluing_app_torus]
    simp only [map_sub]
    rw [gluing_app_torus, gluing_app_torus, oneSub_app_freeMk, oneSub_app_freeMk]
    simp [discTwist_true_comp_discToTorus_assoc, discTwist_false_comp_discToTorus_assoc]
    abel

end CategoryTheory.LaurentLine
