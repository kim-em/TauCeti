/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology of a summand cut out by an idempotent chain map

Let $`h : \operatorname{Retract}(L, K)` be a retract of a complex of modules, and let
$`e : K \longrightarrow K` be a chain map whose map on degree-$`n` homology is a known endomorphism
$`P` of $`H_n(K)`. If the idempotent $`h.r \gg h.i` of $`K` is $`e`, the inclusion $`i` of $`h` maps
$`H_n(L)` isomorphically onto the range of $`P`
({forward}`CategoryTheory.Retract.homologyEquivRange`). If instead it is $`\mathbb{1}_K - e` and
$`P` is idempotent, the inclusion maps $`H_n(L)` isomorphically onto the kernel of $`P`
({forward}`CategoryTheory.Retract.homologyEquivKer`).

This is the common form of the statements that the homology of the ordinary (or non-ordinary)
summand of a complex is the ordinary (or non-ordinary) part of its homology: there $`e` is a
degreewise ordinary projector and $`P` the ordinary projector of the map induced on homology.

## Main definitions

* {forward}`CategoryTheory.Retract.homologyEquivRange`: $`H_n(L) \simeq \operatorname{range} P` when
  $`r \gg i = e` for the retraction $`r` and inclusion $`i` of $`h`.
* {forward}`CategoryTheory.Retract.homologyEquivKer`: $`H_n(L) \simeq \ker P` when
  $`r \gg i = \mathbb{1}_K - e` for the retraction $`r` and inclusion $`i` of $`h`.

## Main results

* {forward}`CategoryTheory.Retract.range_homologyMap_i_eq_range` and
  {forward}`CategoryTheory.Retract.range_homologyMap_i_eq_ker`: the image of $`H_n(L)` in $`H_n(K)`.
-/

public section

open CategoryTheory HomologicalComplex

namespace CategoryTheory.Retract

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat R) c} (h : Retract L K) {e : K ⟶ K} (n : ι)
  {P : Module.End R (K.homology n)}

/-- If the idempotent {lean}`h.r ≫ h.i` of a retract {lean}`h` of {lean}`K` is a chain map {lean}`e`
inducing {lean}`P` on $`H_n(K)`, then the inclusion maps $`H_n(L)` onto the range of {lean}`P`. -/
theorem range_homologyMap_i_eq_range (he : h.r ≫ h.i = e) (hP : (homologyMap e n).hom = P) :
    LinearMap.range (homologyMap h.i n).hom = LinearMap.range P := by
  rw [h.range_homologyMap_i_eq_range_homologyMap_comp, he, hP]

/-- If the idempotent {lean}`h.r ≫ h.i` of a retract {lean}`h` of {lean}`K` is {lean}`𝟙 K - e` for a
chain map {lean}`e` inducing an idempotent {lean}`P` on $`H_n(K)`, then the inclusion maps $`H_n(L)`
onto the kernel of {lean}`P`. -/
theorem range_homologyMap_i_eq_ker (he : h.r ≫ h.i = 𝟙 K - e) (hP : (homologyMap e n).hom = P)
    (hPi : IsIdempotentElem P) :
    LinearMap.range (homologyMap h.i n).hom = LinearMap.ker P := by
  rw [h.range_homologyMap_i_eq_range_homologyMap_comp, he, homologyMap_sub, homologyMap_id,
    ModuleCat.hom_sub, ModuleCat.hom_id, hP, ← Module.End.one_eq_id]
  exact (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hPi).symm

/-- If the idempotent {lean}`h.r ≫ h.i` of a retract {lean}`h` of {lean}`K` is a chain map {lean}`e`
inducing {lean}`P` on $`H_n(K)`, then $`H_n(L)` is the range of {lean}`P`, through the map induced
by the inclusion. -/
noncomputable def homologyEquivRange (he : h.r ≫ h.i = e) (hP : (homologyMap e n).hom = P) :
    L.homology n ≃ₗ[R] LinearMap.range P :=
  (LinearEquiv.ofInjective _ (h.homologyMap_i_injective n)).trans
    (LinearEquiv.ofEq _ _ (h.range_homologyMap_i_eq_range n he hP))

/-- The identification {name}`CategoryTheory.Retract.homologyEquivRange` is the map induced on
homology by the inclusion. -/
@[simp]
theorem coe_homologyEquivRange_apply (he : h.r ≫ h.i = e) (hP : (homologyMap e n).hom = P)
    (x : L.homology n) : (h.homologyEquivRange n he hP x : K.homology n) = homologyMap h.i n x :=
  (rfl)

/-- If the idempotent {lean}`h.r ≫ h.i` of a retract {lean}`h` of {lean}`K` is {lean}`𝟙 K - e` for a
chain map {lean}`e` inducing an idempotent {lean}`P` on $`H_n(K)`, then $`H_n(L)` is the kernel of
{lean}`P`, through the map induced by the inclusion. -/
noncomputable def homologyEquivKer (he : h.r ≫ h.i = 𝟙 K - e) (hP : (homologyMap e n).hom = P)
    (hPi : IsIdempotentElem P) : L.homology n ≃ₗ[R] LinearMap.ker P :=
  (LinearEquiv.ofInjective _ (h.homologyMap_i_injective n)).trans
    (LinearEquiv.ofEq _ _ (h.range_homologyMap_i_eq_ker n he hP hPi))

/-- The identification {name}`CategoryTheory.Retract.homologyEquivKer` is the map induced on
homology by the inclusion. -/
@[simp]
theorem coe_homologyEquivKer_apply (he : h.r ≫ h.i = 𝟙 K - e) (hP : (homologyMap e n).hom = P)
    (hPi : IsIdempotentElem P) (x : L.homology n) :
    (h.homologyEquivKer n he hP hPi x : K.homology n) = homologyMap h.i n x :=
  (rfl)

end CategoryTheory.Retract
