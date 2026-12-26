/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ContractionPow

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.Algebra.Homology.Ext.YonedaPower
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge–Tate map on Hodge–Tate pairs: linearity, naturality, degree, and scaling

Given a prime $`p`, a commutative ring $`R`, and a ring homomorphism $`\psi` from $`k` to
{name}`Localization.Away` $`p` in $`R` (in the motivating $`p`-adic Hodge theory setting, $`R = O_C`
and $`k` embeds in an algebraic closure of $`\mathbb{Q}_p` inside $`\mathbb{C}_p \cong O_C[1/p]`),
every $`p`-adic test $`S` over $`R` has generic ring $`T = S[1/p]` naturally equipped with a
$`k`-algebra structure via {name}`TauCeti.PadicTest.genericStructureMap`. Sending a Hodge–Tate pair
$`(S, T^r)` to the Hodge pair $`(T, T^{\operatorname{ULift}(\operatorname{Fin}(r))})` over $`k`
defines a functor {forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePair)}`toHodgePair` $`p`
$`R` $`\psi` from {name (full := TauCeti.PadicTest.HodgeTatePair)}`HodgeTatePair` $`p` $`R` to
{name (full := TauCeti.CommAlgCat.HodgePair)}`CommAlgCat.HodgePair` $`k`, together with a natural
identification
{forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePairExteriorHom)}`toHodgePairExteriorHom`
of exterior-algebra coefficients.

For any functor $`B` from {name (full := TauCeti.PadicTest.HodgeTatePair)}`HodgeTatePair` $`p` $`R`
to {name}`CommAlgCat` $`k` equipped with a natural transformation $`\mathrm{toSqZero}` from $`B` to
the composite of {forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePair)}`toHodgePair` $`p`
$`R` $`\psi` with
{name (full := TauCeti.CommAlgCat.HodgePair.sqZeroExt)}`CommAlgCat.HodgePair.sqZeroExt` (such as
$`B_{S,M} = B_S \times_T (T \oplus M) \to T \oplus M`) and any functor $`N` from {name}`CommAlgCat`
$`k` to {name}`AddCommGrpCat`, the _Hodge–Tate map_
{forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap)}`hodgeTateMap` sends a degree-$`q`
Hodge cohomology class on $`N` to the total cohomology
$`\operatorname{TotalExt}(B \ggg N, \operatorname{genericAddCommGrp}(p, R))` by pulling back along
$`\mathrm{toSqZero}` and composing with the $`h`-th contraction power
$`\operatorname{contractionPow}(p, R, h)`.

This file establishes the four structural properties of the Hodge–Tate map:
* homogeneity of degree $`q + h`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.exists_hodgeTateMap_eq_directSumOf)}`exists_hodgeTateMap_eq_directSumOf`);
* naturality in $`N`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.mk₀_comp_hodgeTateMap)}`mk₀_comp_hodgeTateMap`);
* $`k`-linearity
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_comp_mk₀)}`hodgeTateMap_comp_mk₀`);
* weight-$`h` scaling: the scaling $`(a, m) \mapsto (a, t \cdot m)` of Hodge cohomology becomes
  multiplication by $`t^h`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_scale)}`hodgeTateMap_scale`).

## Main definitions

* {forward}`TauCeti.PadicTest.HodgeTatePair.genericScalar`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.genericScalar_def)}`genericScalar_def`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.genericRingMap_genericScalar)}`genericRingMap_genericScalar`):
  natural scalar family on Hodge–Tate pairs induced by $`\psi` from $`k` to
  {name}`Localization.Away` of $`p` in $`R`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.freeModuleULiftEquiv`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.freeModuleULiftEquiv_apply)}`freeModuleULiftEquiv_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.freeModuleULiftEquiv_symm_apply)}`freeModuleULiftEquiv_symm_apply`):
  reindexing equivalence between functions from {name}`ULift` ({name}`Fin` of the rank of $`P`) to
  the generic ring of $`P` and
  {name (scope := "TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Basic")}`TauCeti.PadicTest.HodgeTatePair.FreeModule`
  of $`P`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.toHodgePair`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePair_obj_baseAlg)}`toHodgePair_obj_baseAlg`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePair_obj_Index)}`toHodgePair_obj_Index`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePair_map_alg_apply)}`toHodgePair_map_alg_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePair_map_mod_apply)}`toHodgePair_map_mod_apply`):
  the functor from {name (full := TauCeti.PadicTest.HodgeTatePair)}`HodgeTatePair` $`p` $`R` to
  {name (full := TauCeti.CommAlgCat.HodgePair)}`CommAlgCat.HodgePair` $`k` induced by $`\psi` from
  $`k` to {name}`Localization.Away` of $`p` in $`R`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.toHodgePairExteriorHom`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePairExteriorHom_app_apply)}`toHodgePairExteriorHom_app_apply`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom)}`whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom`,
  {forward (full := TauCeti.PadicTest.HodgeTatePair.whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom)}`whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom`):
  the natural identification of exterior-algebra coefficients along
  {forward (full := TauCeti.PadicTest.HodgeTatePair.toHodgePair)}`toHodgePair`, intertwining both
  scalar multiplication and module scaling.
* {forward}`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap`: the Hodge–Tate map $`\lambda_h`.

## Main results

* {forward}`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_apply`:
  {forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap)}`hodgeTateMap` is pull-back along
  $`\mathrm{toSqZero}` followed by Yoneda composition with
  $`\operatorname{contractionPow}(p, R, h)`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.exists_hodgeTateMap_eq_directSumOf`:
  {forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap)}`hodgeTateMap` lands in degree
  $`q + h`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.mk₀_comp_hodgeTateMap`:
  {forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap)}`hodgeTateMap` is natural in $`N`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_comp_mk₀`:
  {forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap)}`hodgeTateMap` is $`k`-linear.
* {forward}`TauCeti.PadicTest.HodgeTatePair.hodgeTateMap_scale`:
  {forward (full := TauCeti.PadicTest.HodgeTatePair.hodgeTateMap)}`hodgeTateMap` turns the scaling
  $`(a, m) \mapsto (a, t \cdot m)` of Hodge cohomology into multiplication by $`t^h`.

## References

* B. Bhatt, _The Hodge–Tate decomposition via perfectoid spaces_, §3.4 (construction of the
  Hodge–Tate map via pullback along the square-zero thickening and Yoneda composition with the
  contraction class).
* P. Scholze, _p-adic Hodge theory for rigid-analytic varieties_, Forum Math. Pi 1 (2013), e1,
  Corollary 1.8.

The map constructed here is an adaptation to Hodge cohomology of functors on test rings;
bijectivity is not claimed.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/HodgeTate/Map.lean][Map]
(New.Variety.HodgeTatePair.toHodgeTest, New.Variety.hodgeTateMap,
New.Variety.hodgeTateMap\_map, New.Variety.hodgeTateMap\_scale).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Map]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/Map.lean
-/

public section

universe t w u

open CategoryTheory Abelian ExteriorAlgebra

namespace TauCeti.PadicTest.HodgeTatePair

section Scalar

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]

/-- The natural scalar family on Hodge–Tate pairs induced by $`t : k` along
{lean}`ψ : k →+* Localization.Away (p : R)`. -/
noncomputable def genericScalar (ψ : k →+* Localization.Away (p : R)) (t : k)
    (P : HodgeTatePair p R) : P.GenericRing :=
  P.test.genericStructureMap (ψ t)

/-- Defining equation of {name}`genericScalar`. -/
theorem genericScalar_def (ψ : k →+* Localization.Away (p : R)) (t : k)
    (P : HodgeTatePair p R) :
    genericScalar ψ t P = P.test.genericStructureMap (ψ t) :=
  (rfl)

/-- {lean}`genericScalar ψ t` is preserved by every morphism of Hodge–Tate pairs. -/
@[simp]
theorem genericRingMap_genericScalar (ψ : k →+* Localization.Away (p : R)) (t : k)
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) :
    genericRingMap (c := P.test) f.testHom (genericScalar ψ t P) = genericScalar ψ t Q :=
  P.test.genericRingMap_genericStructureMap f.testHom (ψ t)

/-- Reindexing {lean}`ULift (Fin P.rank) → P.GenericRing` to
{lean}`P.FreeModule = (Fin P.rank → P.GenericRing)` along {name}`Equiv.ulift`. -/
def freeModuleULiftEquiv (P : HodgeTatePair p R) :
    (ULift.{u} (Fin P.rank) → P.GenericRing) ≃ₗ[P.GenericRing] P.FreeModule :=
  LinearEquiv.funCongrLeft P.GenericRing P.GenericRing (Equiv.ulift (α := Fin P.rank)).symm

/-- {name}`freeModuleULiftEquiv` evaluates at {lean}`i : Fin P.rank` by lifting {lean}`i`. -/
@[simp]
theorem freeModuleULiftEquiv_apply (P : HodgeTatePair p R)
    (x : ULift.{u} (Fin P.rank) → P.GenericRing) (i : Fin P.rank) :
    P.freeModuleULiftEquiv x i = x (ULift.up i) := by
  simp [freeModuleULiftEquiv]

/-- {lean}`P.freeModuleULiftEquiv.symm` evaluates at {lean}`i : ULift (Fin P.rank)` by unlifting
{lean}`i`.
-/
@[simp]
theorem freeModuleULiftEquiv_symm_apply (P : HodgeTatePair p R)
    (x : P.FreeModule) (i : ULift.{u} (Fin P.rank)) :
    P.freeModuleULiftEquiv.symm x i = x i.down := by
  simp [freeModuleULiftEquiv]

end Scalar

section ToHodgePair

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] {k : Type u} [CommRing k]

/-- The functor {lean}`HodgeTatePair p R ⥤ CommAlgCat.HodgePair k` induced by
{lean}`ψ : k →+* Localization.Away (p : R)`, sending $`(S, T^r)` to
$`(T, T^{\operatorname{ULift}(\operatorname{Fin}(r))})` and $`(f, (\varphi_0, \varphi_1))` to
$`(f[1/p], \varphi_1)`. -/
@[expose]
noncomputable def toHodgePair (ψ : k →+* Localization.Away (p : R)) :
    HodgeTatePair p R ⥤ TauCeti.CommAlgCat.HodgePair.{u} k where
  obj P :=
    let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
    { baseAlg := CommAlgCat.of k P.GenericRing
      Index := ULift.{u} (Fin P.rank)
      fintypeIndex := inferInstance
      linearOrderIndex := Equiv.linearOrder Equiv.ulift }
  map {P Q} f :=
    let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
    letI : Algebra k Q.GenericRing := (Q.test.genericStructureMap.comp ψ).toAlgebra
    { alg := CommAlgCat.ofHom
        { (genericRingMap (c := P.test) f.testHom).toRingHom with
          commutes' := fun r ↦ P.test.genericRingMap_genericStructureMap f.testHom (ψ r) }
      mod :=
        Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ
          (LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom) ∘ₛₗ
          P.freeModuleULiftEquiv.toLinearMap }
  map_id P := by
    apply TauCeti.CommAlgCat.HodgePair.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      simp [genericRingMap_id]
    · intro i
      have h (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
          P.freeModuleULiftEquiv.symm (((𝟙 P : P ⟶ P).modHom (P.freeModuleULiftEquiv m)).snd) =
            m := by
        ext j
        rw [freeModuleULiftEquiv_symm_apply, id_modHom_apply]
        simp
      exact h (Pi.single i 1)
  map_comp {P Q W} f g := by
    apply TauCeti.CommAlgCat.HodgePair.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      exact DFunLike.congr_fun (genericRingMap_comp (c := P.test) f.testHom g.testHom) x
    · intro i
      have h (m : ULift.{u} (Fin P.rank) → P.GenericRing) :
          W.freeModuleULiftEquiv.symm (((f ≫ g).modHom (P.freeModuleULiftEquiv m)).snd) =
            W.freeModuleULiftEquiv.symm
              ((g.modHom (Q.freeModuleULiftEquiv (Q.freeModuleULiftEquiv.symm
                ((f.modHom (P.freeModuleULiftEquiv m)).snd)))).snd) := by
        ext j
        simp only [freeModuleULiftEquiv_symm_apply, LinearEquiv.apply_symm_apply]
        exact congrFun
          (LinearMap.pairComp_apply_snd g.modHom f.modHom (P.freeModuleULiftEquiv m)) j.down
      exact h (Pi.single i 1)

/-- The underlying algebra of {lean}`(toHodgePair p R ψ).obj P` is {lean}`P.GenericRing` with the
{lean}`k`-algebra structure induced by {lean}`P.test.genericStructureMap.comp ψ`. -/
@[simp]
theorem toHodgePair_obj_baseAlg (ψ : k →+* Localization.Away (p : R)) (P : HodgeTatePair p R) :
    ((toHodgePair p R ψ).obj P).baseAlg =
      let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
      CommAlgCat.of k P.GenericRing :=
  (rfl)

/-- The index set of {lean}`(toHodgePair p R ψ).obj P` is {lean}`ULift (Fin P.rank)`. -/
@[simp]
theorem toHodgePair_obj_Index (ψ : k →+* Localization.Away (p : R)) (P : HodgeTatePair p R) :
    ((toHodgePair p R ψ).obj P).Index = ULift.{u} (Fin P.rank) :=
  (rfl)

/-- The algebra component of {lean}`(toHodgePair p R ψ).map f` acts as
{lean}`genericRingMap (c := P.test) f.testHom`.
-/
@[simp]
theorem toHodgePair_map_alg_apply (ψ : k →+* Localization.Away (p : R))
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : P.GenericRing) :
    ((toHodgePair p R ψ).map f).alg x = genericRingMap (c := P.test) f.testHom x :=
  (rfl)

/-- The module component of {lean}`(toHodgePair p R ψ).map f` acts by conjugating
{lean}`Prod.snd ∘ f.modHom` with {name}`freeModuleULiftEquiv`. -/
@[simp]
theorem toHodgePair_map_mod_apply (ψ : k →+* Localization.Away (p : R))
    {P Q : HodgeTatePair p R} (f : P ⟶ Q) (x : ULift.{u} (Fin P.rank) → P.GenericRing) :
    ((toHodgePair p R ψ).map f).mod x =
      Q.freeModuleULiftEquiv.symm (f.modHom (P.freeModuleULiftEquiv x)).snd :=
  (rfl)

/-- The natural comparison map
{lean}`toHodgePair p R ψ ⋙ CommAlgCat.HodgePair.exteriorAddCommGrp ⟶ exteriorAlg p R`
identifying exterior algebras along {name}`freeModuleULiftEquiv`. -/
noncomputable def toHodgePairExteriorHom (ψ : k →+* Localization.Away (p : R)) :
    toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp ⟶ exteriorAlg p R where
  app P := AddCommGrpCat.ofHom
    (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap).toRingHom.toAddMonoidHom
  naturality {P Q} f := AddCommGrpCat.ext fun x ↦ by
    let φ := LinearMap.snd Q.GenericRing Q.GenericRing Q.FreeModule ∘ₛₗ f.modHom
    have hlin : Q.freeModuleULiftEquiv.toLinearMap ∘ₛₗ
        (Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap) =
        φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap := by
      ext m i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, freeModuleULiftEquiv_apply,
        freeModuleULiftEquiv_symm_apply]
    -- The `AddCommGrpCat.ext` goal compares the bundled composites
    -- `(toHodgePair p R ψ ⋙ exteriorAddCommGrp).map f ≫ app Q` and
    -- `app P ≫ (exteriorAlg p R).map f` applied to `x`. Unfolding `AddCommGrpCat` composition,
    -- `exteriorAddCommGrp_map_apply`, `toHodgePair_map_mod_apply` and `exteriorAlg_map_apply`
    -- (all `rfl` lemmas) turns its two sides into the two ends of this `calc`. `rw` cannot do this
    -- reduction: `app` has no lemma yet inside its own definition, and the semilinear types of
    -- the two sides agree only up to unfolding.
    calc
      ExteriorAlgebra.map Q.freeModuleULiftEquiv.toLinearMap
          (semilinearMap
            (Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap)
            x)
        = semilinearMap
            (Q.freeModuleULiftEquiv.toLinearMap ∘ₛₗ
              (Q.freeModuleULiftEquiv.symm.toLinearMap ∘ₛₗ φ ∘ₛₗ
                P.freeModuleULiftEquiv.toLinearMap)) x := map_semilinearMap _ _ x
      _ = semilinearMap (φ ∘ₛₗ P.freeModuleULiftEquiv.toLinearMap) x := by rw [hlin]
      _ = semilinearMap φ (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap x) :=
            (semilinearMap_map φ P.freeModuleULiftEquiv.toLinearMap x).symm

/-- At {lean}`P`, {lean}`(toHodgePairExteriorHom p R ψ).app P` is the exterior-algebra map induced
by {lean}`P.freeModuleULiftEquiv`. -/
theorem toHodgePairExteriorHom_app_apply (ψ : k →+* Localization.Away (p : R))
    (P : HodgeTatePair p R)
    (x : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing)) :
    (toHodgePairExteriorHom p R ψ).app P x =
      ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap x :=
  (rfl)

/-- {name}`toHodgePairExteriorHom` intertwines {name}`Functor.moduleScalarAction` on
{name}`CommAlgCat.HodgePair.exteriorAlg` with {lean}`exteriorScalarEnd (genericScalar ψ t)`. -/
@[reassoc]
theorem whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom
    (ψ : k →+* Localization.Away (p : R)) (t : k) :
    (toHodgePair p R ψ).whiskerLeft
        (TauCeti.CommAlgCat.HodgePair.exteriorAction t).asHom ≫
        toHodgePairExteriorHom p R ψ =
      toHodgePairExteriorHom p R ψ ≫
        exteriorScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t) := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, AddCommGrpCat.comp_apply,
    AddCommGrpCat.comp_apply]
  -- `x` has the `forget₂`-wrapped functor-application type
  -- `(toHodgePair p R ψ ⋙ exteriorAddCommGrp).obj P`, which is definitionally
  -- `ExteriorAlgebra P.GenericRing (ULift (Fin P.rank) → P.GenericRing)` with the `k`-algebra
  -- structure `(P.test.genericStructureMap.comp ψ).toAlgebra`; re-type `x` as `y` so `rw` matches
  -- `toHodgePairExteriorHom_app_apply` and `algebraMap_smul` syntactically.
  let : Algebra k P.GenericRing := (P.test.genericStructureMap.comp ψ).toAlgebra
  let y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing) := x
  have hsmul : ((TauCeti.CommAlgCat.HodgePair.exteriorAction t).asHom.app
      ((toHodgePair p R ψ).obj P)) y = t • y :=
    Functor.moduleScalarAction_app_apply
      (TauCeti.CommAlgCat.HodgePair.exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))
      t ((toHodgePair p R ψ).obj P) y
  rw [hsmul, toHodgePairExteriorHom_app_apply p R ψ P (t • y),
    toHodgePairExteriorHom_app_apply p R ψ P y, exteriorScalarEnd_app_apply,
    ← algebraMap_smul P.GenericRing t y]
  exact map_smul (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap) (genericScalar ψ t P) y

/-- {name}`toHodgePairExteriorHom` intertwines the module-scaling site endomorphism
{lean}`CommAlgCat.HodgePair.scaleEnd t` with {lean}`scaleModule (genericScalar ψ t)`. -/
@[reassoc]
theorem whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom
    (ψ : k →+* Localization.Away (p : R)) (t : k) :
    (toHodgePair p R ψ).whiskerLeft
        (Functor.whiskerRight (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
          TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp) ≫
        toHodgePairExteriorHom p R ψ =
      toHodgePairExteriorHom p R ψ ≫
        scaleModule (genericScalar ψ t) (genericRingMap_genericScalar ψ t) := by
  refine NatTrans.ext <| funext fun P ↦ AddCommGrpCat.ext fun x ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  -- Re-type `x` from the `forget₂`-wrapped functor application
  -- `(toHodgePair p R ψ ⋙ exteriorAddCommGrp).obj P` to its definitional carrier
  -- `ExteriorAlgebra P.GenericRing (ULift (Fin P.rank) → P.GenericRing)` so `rw` matches
  -- `exteriorAddCommGrp_map_scaleEnd_app` and `toHodgePairExteriorHom_app_apply` syntactically.
  let y : ExteriorAlgebra P.GenericRing (ULift.{u} (Fin P.rank) → P.GenericRing) := x
  let sU : (ULift.{u} (Fin P.rank) → P.GenericRing) →ₗ[P.GenericRing]
      (ULift.{u} (Fin P.rank) → P.GenericRing) := genericScalar ψ t P • LinearMap.id
  let sF : P.FreeModule →ₗ[P.GenericRing] P.FreeModule := genericScalar ψ t P • LinearMap.id
  have hlin : P.freeModuleULiftEquiv.toLinearMap ∘ₗ sU =
      sF ∘ₗ P.freeModuleULiftEquiv.toLinearMap := by
    ext m i
    simp [sU, sF]
  have hext : (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap).comp
      (ExteriorAlgebra.map sU) =
        (ExteriorAlgebra.map sF).comp (ExteriorAlgebra.map P.freeModuleULiftEquiv.toLinearMap) := by
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, hlin]
  have hmap : TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp.map
      ((TauCeti.CommAlgCat.HodgePair.scaleEnd t).app ((toHodgePair p R ψ).obj P)) y =
      ExteriorAlgebra.map sU y :=
    TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp_map_scaleEnd_app t
      ((toHodgePair p R ψ).obj P) y
  rw [hmap, toHodgePairExteriorHom_app_apply p R ψ P (ExteriorAlgebra.map sU y),
    toHodgePairExteriorHom_app_apply p R ψ P y, scaleModule_app_apply]
  exact DFunLike.congr_fun hext y

end ToHodgePair

section HodgeTateMap

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]
  [HasExt.{t} (TauCeti.CommAlgCat.HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- The _Hodge–Tate map_ $`\lambda_h`, an additive map from the Hodge cohomology
$`H^q_{\mathrm{Hodge}}(N)` to {lean}`TotalExt (B ⋙ N) (genericAddCommGrp p R)`, for a functor
{lean}`B : HodgeTatePair p R ⥤ CommAlgCat k` equipped with
{lean}`toSqZero : B ⟶ toHodgePair p R ψ ⋙ CommAlgCat.HodgePair.sqZeroExt`. It pulls a Hodge class
back along {lean}`toSqZero` and takes its Yoneda product with {lean}`contractionPow p R h`. -/
noncomputable def hodgeTateMap (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ) :
    Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
        TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q →+
      TotalExt.{w} (B ⋙ N) (genericAddCommGrp p R) :=
  Functor.weightedExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N) h q

/-- Unfolding {name}`hodgeTateMap` in terms of
{name (full := CategoryTheory.Functor.totalExtComparison)}`totalExtComparison` and
{name}`contractionPow`. -/
theorem hodgeTateMap_apply (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q x =
      TotalExt.comp
        (Functor.totalExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
          (Functor.whiskerRight toSqZero N) (DirectSum.of _ q x))
        (contractionPow.{w} p R h) := by
  rw [hodgeTateMap, Functor.weightedExtComparison_apply, contractionPow_def,
    FunctorCocycle.totalExtClass_def]

/-- *Degree of the Hodge–Tate map.* For a Hodge class {lean}`x` of degree {lean}`q`,
{name}`hodgeTateMap` lands in homogeneous degree $`q + h`. -/
theorem exists_hodgeTateMap_eq_directSumOf (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    ∃ e : Ext.{w} (B ⋙ N) (genericAddCommGrp p R) (q + h),
      hodgeTateMap.{t, w} ψ toSqZero N h q x = DirectSum.of _ (q + h) e := by
  obtain ⟨e, he⟩ := exists_contractionPow_eq_directSumOf.{w} (p := p) (R := R) h
  refine ⟨(Functor.extComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (Functor.whiskerRight toSqZero N) q x).comp e rfl, ?_⟩
  rw [hodgeTateMap_apply, Functor.totalExtComparison_of, he, TotalExt.comp_of_of]

/-- *Naturality of the Hodge–Tate map.* For any natural transformation
$`\gamma : M \longrightarrow N` of functors {lean}`CommAlgCat k ⥤ AddCommGrpCat`, pulling back along
{lean}`B.whiskerLeft γ` commutes with {name}`hodgeTateMap`. -/
theorem mk₀_comp_hodgeTateMap (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    {M N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (γ : M ⟶ N) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    TotalExt.comp (TotalExt.mk₀ (B.whiskerLeft γ)) (hodgeTateMap.{t, w} ψ toSqZero N h q x) =
      hodgeTateMap.{t, w} ψ toSqZero M h q
        ((Ext.mk₀ (TauCeti.CommAlgCat.HodgePair.sqZeroExt.whiskerLeft γ)).comp x (zero_add q)) :=
  Functor.mk₀_comp_weightedExtComparison (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R)
    (by
      ext P
      simp [NatTrans.naturality])
    h q x

/-- *{lean}`k`-linearity of the Hodge–Tate map.* Pushing a Hodge class forward by scalar
multiplication by $`t : k` on exterior forms corresponds under {name}`hodgeTateMap` to multiplying
by {lean}`t` on {lean}`genericAddCommGrp p R`. -/
theorem hodgeTateMap_comp_mk₀ (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (t : k) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q
        (x.comp
          (Ext.mk₀ (TauCeti.CommAlgCat.HodgePair.exteriorAction t).asHom) (add_zero q)) =
      TotalExt.comp (hodgeTateMap.{t, w} ψ toSqZero N h q x)
        (TotalExt.mk₀
          (genericScalarEnd (genericScalar ψ t) (genericRingMap_genericScalar ψ t))) := by
  -- `weightedExtComparison` takes the class in the form `DirectSum.of _ 1 extClass`.
  have hκ := commute_totalExtClass_exteriorScalarEnd.{w}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  rw [FunctorCocycle.totalExtClass_def] at hκ
  rw [hodgeTateMap]
  exact Functor.weightedExtComparison_comp_mk₀ (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N)
    (whiskerLeft_moduleScalarAction_comp_toHodgePairExteriorHom p R ψ t) hκ
    (exteriorScalarEnd_comp_exteriorProj (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    h q x

/-- *Weight-{lean}`h` scaling of the Hodge–Tate map.* Pulling a Hodge class back along the module
scaling $`(a, m) \mapsto (a, t \cdot m)` of {lean}`CommAlgCat.HodgePair k` multiplies
{name}`hodgeTateMap` by $`t^h`. -/
theorem hodgeTateMap_scale (ψ : k →+* Localization.Away (p : R))
    {B : HodgeTatePair p R ⥤ CommAlgCat.{u} k}
    (toSqZero : B ⟶ toHodgePair p R ψ ⋙ TauCeti.CommAlgCat.HodgePair.sqZeroExt)
    (N : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (t : k) (h q : ℕ)
    (x : Ext.{t} (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N)
      TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp q) :
    hodgeTateMap.{t, w} ψ toSqZero N h q
        ((Ext.mk₀
          (Functor.whiskerRight (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
            (TauCeti.CommAlgCat.HodgePair.sqZeroExt ⋙ N))).comp x (zero_add q)) =
      TotalExt.comp (hodgeTateMap.{t, w} ψ toSqZero N h q x)
        (TotalExt.mk₀ (genericScalarEnd (fun P ↦ genericScalar ψ t P ^ h)
          (fun f ↦ by rw [map_pow, genericRingMap_genericScalar]))) := by
  -- `weightedExtComparison` takes the class in the form `DirectSum.of _ 1 extClass`.
  have hsκ := scaleModule_comp_totalExtClass.{w}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  have hmκ := commute_totalExtClass_exteriorScalarEnd.{w}
    (genericScalar ψ t) (genericRingMap_genericScalar ψ t)
  rw [FunctorCocycle.totalExtClass_def] at hsκ hmκ
  have hscale := Functor.weightedExtComparison_scale_whiskerRight
    (toHodgePair p R ψ) (toHodgePairExteriorHom p R ψ)
    (contractionCocycle p R).extClass (exteriorProj p R) (Functor.whiskerRight toSqZero N)
    (TauCeti.CommAlgCat.HodgePair.scaleEnd t)
    (whiskerLeft_whiskerRight_scaleEnd_comp_toHodgePairExteriorHom p R ψ t) hsκ hmκ
    (by rw [scaleModule_comp_exteriorProj, Category.comp_id])
    (exteriorScalarEnd_comp_exteriorProj (genericScalar ψ t) (genericRingMap_genericScalar ψ t))
    h q x
  rw [hodgeTateMap, hscale, TotalExt.comp_mk₀_id,
    TotalExt.mk₀_pow (End.of (genericScalarEnd (genericScalar ψ t)
      (genericRingMap_genericScalar ψ t))) h,
    genericScalarEnd_pow]

end HodgeTateMap

end TauCeti.PadicTest.HodgeTatePair
