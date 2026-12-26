/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Basic

import TauCeti.Algebra.Homology.Ext.YonedaPower
import scripts.DocRoles

set_option doc.verso true

/-!
# Contraction powers on Hodge–Tate pairs: linearity and weight

For a prime $`p` and a commutative ring $`R`, the contraction 1-cocycle
{name (full := TauCeti.PadicTest.HodgeTatePair.contractionCocycle)}`HodgeTatePair.contractionCocycle`
at $`p`, $`R` on
{name (full := TauCeti.PadicTest.HodgeTatePair.exteriorAlg)}`HodgeTatePair.exteriorAlg`
at $`p`, $`R` defines a degree-$`1` class $`\kappa` in
{forward_lean (ns := TauCeti.PadicTest.HodgeTatePair)}`TotalExt (exteriorAlg p R) (exteriorAlg p R)`.
Composing its $`h`-th Yoneda power $`\kappa^h` with the degree-zero projection
$`\operatorname{exteriorProj} : \operatorname{exteriorAlg}(p, R) \longrightarrow \operatorname{genericAddCommGrp}(p, R)`
gives the contraction power class
{forward (full := TauCeti.PadicTest.HodgeTatePair.contractionPow)}`contractionPow` at $`p`, $`R`,
$`h`, in
$`\operatorname{TotalExt}(\operatorname{exteriorAlg}(p, R), \operatorname{genericAddCommGrp}(p, R))`.

This file defines {forward (full := TauCeti.PadicTest.HodgeTatePair.contractionPow)}`contractionPow`
and proves that {forward (full := TauCeti.PadicTest.HodgeTatePair.contractionPow)}`contractionPow`
at $`p`, $`R`, $`h`:
* is homogeneous of degree $`h`;
* commutes with multiplication by any natural scalar family $`a(P)`, an element of the generic ring
  of $`P` (in particular, is linear over any base ring mapping naturally into the generic rings
  $`T = S[1/p]`);
* has weight $`h` under the exterior-algebra endomorphism
  {name (full := TauCeti.PadicTest.HodgeTatePair.scaleModule)}`scaleModule` induced by
  $`m \mapsto a P \cdot m`.

## Main definitions

* {forward}`TauCeti.PadicTest.HodgeTatePair.contractionPow`
  ({forward (full := TauCeti.PadicTest.HodgeTatePair.contractionPow_def)}`contractionPow_def`): the
  $`h`-th contraction power class $`\kappa_h = \kappa^h \gg \operatorname{exteriorProj}` in
  $`\operatorname{TotalExt}(\operatorname{exteriorAlg}(p, R), \operatorname{genericAddCommGrp}(p, R))`.

## Main results

* {forward}`TauCeti.PadicTest.HodgeTatePair.exists_contractionPow_eq_directSumOf`:
  {forward (full := TauCeti.PadicTest.HodgeTatePair.contractionPow)}`contractionPow` at $`p`, $`R`,
  $`h` lies in homogeneous degree $`h`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.totalExtClass_comp_exteriorScalarEnd`,
  {forward}`TauCeti.PadicTest.HodgeTatePair.commute_totalExtClass_exteriorScalarEnd`: scalar
  multiplication commutes with the contraction cocycle class.
* {forward}`TauCeti.PadicTest.HodgeTatePair.exteriorScalarEnd_comp_contractionPow`: natural scalar
  linearity of {forward (full := TauCeti.PadicTest.HodgeTatePair.contractionPow)}`contractionPow` at
  $`p`, $`R`, $`h`.
* {forward}`TauCeti.PadicTest.HodgeTatePair.scaleModule_comp_totalExtClass`,
  {forward}`TauCeti.PadicTest.HodgeTatePair.scaleModule_comp_contractionPow`:
  {forward_lean (ns := TauCeti.PadicTest.HodgeTatePair)}`contractionCocycle` has weight $`1` and
  {forward (full := TauCeti.PadicTest.HodgeTatePair.contractionPow)}`contractionPow` at $`p`, $`R`,
  $`h` has weight $`h` under
  {name (full := TauCeti.PadicTest.HodgeTatePair.scaleModule)}`scaleModule`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/HodgeTate/Map.lean][Map] (the source's definition of
contractionPow, the source's lemma on composing the scalar action with contractionPow, the source's
lemma on composing scaleModule with contractionPow, the source's lemma that contractionPow lies in a
homogeneous direct-sum degree).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Map]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/Map.lean
-/

public section

universe w u

open CategoryTheory Abelian ExteriorAlgebra

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})]

/-- The {lean}`h`-th contraction power class $`\kappa_h` in
{lean}`TotalExt (exteriorAlg p R) (genericAddCommGrp p R)`, defined as the {lean}`h`-th Yoneda power
of the contraction cocycle class followed by the degree-zero projection {lean}`exteriorProj p R`. -/
noncomputable def contractionPow (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [HasExt.{w} (HodgeTatePair p R ⥤ AddCommGrpCat.{u})] (h : ℕ) :
    TotalExt.{w} (exteriorAlg p R) (genericAddCommGrp p R) :=
  TotalExt.comp (((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) ^ h)
    (TotalExt.mk₀ (exteriorProj p R))

/-- Defining equation of {name}`contractionPow`. -/
theorem contractionPow_def (h : ℕ) :
    contractionPow.{w} p R h =
      TotalExt.comp (((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) ^ h)
        (TotalExt.mk₀ (exteriorProj p R)) := by
  simp [contractionPow]

/-- {lean}`contractionPow p R h` is homogeneous of degree {lean}`h`. -/
theorem exists_contractionPow_eq_directSumOf (h : ℕ) :
    ∃ e : Ext.{w} (exteriorAlg p R) (genericAddCommGrp p R) h,
      contractionPow.{w} p R h = DirectSum.of _ h e := by
  refine ⟨(GradedMonoid.GMonoid.gnpow h (contractionCocycle p R).extClass).comp
    (Ext.mk₀ (exteriorProj p R)) (by simp), ?_⟩
  rw [contractionPow_def, FunctorCocycle.totalExtClass_def, TotalExt.mk₀, DirectSum.ofPow,
    TotalExt.comp_of_of]

/-- Scalar multiplication {lean}`exteriorScalarEnd a ha` commutes with the contraction cocycle class
{lean}`(contractionCocycle p R).totalExtClass` in composition form. -/
theorem totalExtClass_comp_exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    TotalExt.comp ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
        (TotalExt.mk₀ (exteriorScalarEnd a ha)) =
      TotalExt.comp (TotalExt.mk₀ (exteriorScalarEnd a ha))
        ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) :=
  (contractionCocycle p R).totalExtClass_naturality (contractionCocycle p R)
    (exteriorScalarEnd a ha) (exteriorScalarEnd a ha)
    (fun f ↦ exteriorScalarEnd_app_comp_contractionCocycle_component a ha f)

/-- Scalar multiplication {lean}`exteriorScalarEnd a ha` commutes with the contraction cocycle class
{lean}`(contractionCocycle p R).totalExtClass`. -/
theorem commute_totalExtClass_exteriorScalarEnd
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    Commute ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
      (TotalExt.mk₀ (exteriorScalarEnd a ha)) := by
  rw [Commute, SemiconjBy, TotalExt.mul_eq_comp, TotalExt.mul_eq_comp]
  exact totalExtClass_comp_exteriorScalarEnd a ha

/-- *Natural scalar linearity of {name}`contractionPow`.* Precomposing {lean}`contractionPow p R h`
with scalar multiplication {lean}`exteriorScalarEnd a ha` equals postcomposing with
{lean}`genericScalarEnd a ha`. -/
theorem exteriorScalarEnd_comp_contractionPow
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (h : ℕ) :
    TotalExt.comp (TotalExt.mk₀ (exteriorScalarEnd a ha)) (contractionPow.{w} p R h) =
      TotalExt.comp (contractionPow.{w} p R h) (TotalExt.mk₀ (genericScalarEnd a ha)) := by
  rw [contractionPow_def, ← TotalExt.comp_assoc,
    ← TotalExt.pow_comp_eq_comp_pow (totalExtClass_comp_exteriorScalarEnd a ha) h,
    TotalExt.comp_assoc, TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀,
    exteriorScalarEnd_comp_exteriorProj]

/-- Precomposing the contraction cocycle class with {lean}`scaleModule a ha` equals postcomposing
with {lean}`scaleModule a ha` followed by {lean}`exteriorScalarEnd a ha`. -/
theorem scaleModule_comp_totalExtClass
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q) :
    TotalExt.comp (TotalExt.mk₀ (scaleModule a ha))
        ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _) =
      TotalExt.comp (TotalExt.comp ((contractionCocycle p R).totalExtClass : TotalExt.{w} _ _)
        (TotalExt.mk₀ (scaleModule a ha))) (TotalExt.mk₀ (exteriorScalarEnd a ha)) := by
  rw [TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀]
  exact ((contractionCocycle p R).totalExtClass_naturality (contractionCocycle p R)
    (scaleModule a ha) (scaleModule a ha ≫ exteriorScalarEnd a ha)
    (fun f ↦ scaleModule_app_comp_contractionCocycle_component a ha f)).symm

/-- *Weight-{lean}`h` scaling of {name}`contractionPow`.* Precomposing {lean}`contractionPow p R h`
with the module-scaling endomorphism {lean}`scaleModule a ha` ($`m \mapsto a P \cdot m`) equals
postcomposing with multiplication by $`a P^h`. -/
theorem scaleModule_comp_contractionPow
    (a : ∀ P : HodgeTatePair p R, P.GenericRing)
    (ha : ∀ {P Q : HodgeTatePair p R} (f : P ⟶ Q),
      genericRingMap (c := P.test) f.testHom (a P) = a Q)
    (h : ℕ) :
    TotalExt.comp (TotalExt.mk₀ (scaleModule a ha)) (contractionPow.{w} p R h) =
      TotalExt.comp (contractionPow.{w} p R h)
        (TotalExt.mk₀ (genericScalarEnd (fun P ↦ a P ^ h) (fun f ↦ by rw [map_pow, ha f]))) := by
  have hsπ : TotalExt.comp (TotalExt.mk₀ (scaleModule a ha))
      (TotalExt.mk₀ (exteriorProj p R)) = TotalExt.mk₀ (exteriorProj p R) := by
    rw [TotalExt.mk₀_comp_mk₀, scaleModule_comp_exteriorProj]
  have hmπ : TotalExt.comp (TotalExt.mk₀ (exteriorScalarEnd a ha))
      (TotalExt.mk₀ (exteriorProj p R)) =
      TotalExt.comp (TotalExt.mk₀ (exteriorProj p R))
        (TotalExt.mk₀ (genericScalarEnd a ha)) := by
    rw [TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀, exteriorScalarEnd_comp_exteriorProj]
  rw [contractionPow_def,
    TotalExt.comp_pow_comp_eq_pow_comp_comp_pow (scaleModule_comp_totalExtClass a ha)
      (commute_totalExtClass_exteriorScalarEnd a ha) hsπ hmπ h,
    TotalExt.mk₀_pow (End.of (genericScalarEnd a ha)) h, genericScalarEnd_pow]

end TauCeti.PadicTest.HodgeTatePair
