/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Biproduct
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class of a complex finite-rank core

A complex point-indexed finite-rank core $`C` over $`B` reconstructs a complex vector bundle
{forward_lean (ns := TauCeti)}`fun (B : Type) [TopologicalSpace B] (C : FiniteRankBundleCore ℂ B) => C.core.Fiber`
with model fibre
{forward_lean (ns := TauCeti)}`fun (B : Type) [TopologicalSpace B] (C : FiniteRankBundleCore ℂ B) => Fin C.rank → ℂ`.
Its first Chern class {forward}`TauCeti.FiniteRankBundleCore.firstChernClass` is
{name}`TauCeti.firstChernClass` of this bundle, the first Chern class $`c_1 \in H^2(B; \mathbb{Z})`
of its determinant line.

Isomorphic cores have the same first Chern class
({forward (full := TauCeti.FiniteRankBundleCore.firstChernClass_eq_of_iso)}`firstChernClass_eq_of_iso`):
the fibre maps of an isomorphism of cores form a fibrewise complex-linear isomorphism of the
reconstructed bundles, continuous on total spaces. The ranks of isomorphic cores agree over a
nonempty base, and over the empty base every first Chern class vanishes
({name}`TauCeti.firstChernClass_eq_zero_of_isEmpty`). The first Chern class of a trivial core
vanishes
({forward (full := TauCeti.FiniteRankBundleCore.firstChernClass_trivial)}`firstChernClass_trivial`),
and that of the core presenting an actual complex vector bundle is the first Chern class of the
bundle
({forward (full := TauCeti.FiniteRankBundleCore.firstChernClass_ofBundle)}`firstChernClass_ofBundle`).

The first Chern class is additive under Whitney sums of cores
({forward (full := TauCeti.FiniteRankBundleCore.firstChernClass_whitneySum)}`firstChernClass_whitneySum`):
the Whitney sum of cores reconstructs Mathlib's direct-sum bundle
({name}`TauCeti.FiniteRankBundleCore.whitneySumTotalSpaceHomeomorph`), so this is the Whitney sum
formula {name}`TauCeti.firstChernClass_prod_eq_add`. In particular a trivial summand does not change
the first Chern class.
-/

public section

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti.FiniteRankBundleCore

variable {B : Type} [TopologicalSpace B]

/-- The first Chern class $`c_1(C) \in H^2(B; \mathbb{Z})` of a complex finite-rank core {lean}`C`:
the first Chern class {name}`TauCeti.firstChernClass` of the reconstructed complex vector bundle
{lean}`C.core.Fiber`, with model fibre {lean}`Fin C.rank → ℂ`. -/
def firstChernClass (C : FiniteRankBundleCore ℂ B) :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  _root_.TauCeti.firstChernClass (Fin C.rank → ℂ) C.core.Fiber

/-- The first Chern class of a core is that of its reconstructed bundle. -/
theorem firstChernClass_def (C : FiniteRankBundleCore ℂ B) :
    C.firstChernClass = _root_.TauCeti.firstChernClass (Fin C.rank → ℂ) C.core.Fiber :=
  (rfl)

/-- The first Chern class of the core presenting an actual complex vector bundle {lean}`E` is the
first Chern class of {lean}`E`: the reconstructed bundle is isomorphic to {lean}`E`. -/
@[simp]
theorem firstChernClass_ofBundle (n : ℕ) (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace (Fin n → ℂ) E)] [FiberBundle (Fin n → ℂ) E]
    [VectorBundle ℂ (Fin n → ℂ) E] :
    (ofBundle ℂ n E).firstChernClass = _root_.TauCeti.firstChernClass (Fin n → ℂ) E := by
  -- `ofBundle ℂ n E` has rank `n` and core `pointIndexedCore ℂ (Fin n → ℂ) E` by definition
  -- (`rank_ofBundle`, `core_ofBundle`); the rank occurs in the model fibre, so the class is
  -- restated rather than rewritten.
  change _root_.TauCeti.firstChernClass (Fin n → ℂ) (pointIndexedCore ℂ (Fin n → ℂ) E).Fiber = _
  exact _root_.TauCeti.firstChernClass_eq_of_fiberwise
    (φ := pointIndexedCoreFiberEquiv ℂ (Fin n → ℂ) E)
    ((pointIndexedCoreHomeomorph ℂ (Fin n → ℂ) E).continuous.congr
      (pointIndexedCoreHomeomorph_apply ℂ (Fin n → ℂ) E))

/-- *Isomorphic cores have the same first Chern class.* -/
theorem firstChernClass_eq_of_iso {C C' : FiniteRankBundleCore ℂ B} (e : C ≅ C') :
    C.firstChernClass = C'.firstChernClass := by
  cases isEmpty_or_nonempty B
  · rw [firstChernClass_def, firstChernClass_def, _root_.TauCeti.firstChernClass_eq_zero_of_isEmpty,
      _root_.TauCeti.firstChernClass_eq_zero_of_isEmpty]
  obtain ⟨r', core', h'⟩ := C'
  obtain rfl : C.rank = r' := rank_eq_of_iso e
  let φ (b : B) : C.core.Fiber b ≃L[ℂ] core'.Fiber b :=
    ContinuousLinearEquiv.ofContinuousLinearMap (e.hom.fiberMap b) (e.inv.fiberMap b)
      (ContinuousLinearMap.ext (e.fiberMap_inv_hom_id_apply b))
      (ContinuousLinearMap.ext (e.fiberMap_hom_inv_id_apply b))
  exact (_root_.TauCeti.firstChernClass_eq_of_fiberwise (φ := φ)
    (e.hom.continuous_totalSpaceMap.congr fun ⟨b, v⟩ ↦ e.hom.totalSpaceMap_mk b v))

/-- *The first Chern class of a trivial core vanishes*: the standard basis vectors are constant
sections forming a global frame. -/
@[simp]
theorem firstChernClass_trivial (n : ℕ) : (trivial ℂ B n).firstChernClass = 0 :=
  _root_.TauCeti.firstChernClass_eq_zero_of_linearIndependent
    (s := fun i _ ↦ Module.finBasis ℂ (Fin n → ℂ) i)
    (fun _ ↦ continuous_trivial_iff.2 ⟨continuous_id, continuous_const⟩)
    fun _ ↦ (Module.finBasis ℂ (Fin n → ℂ)).linearIndependent

/-- *The Whitney sum formula for the first Chern class of cores*: for complex cores {lean}`C` and
{lean}`D` over any topological space, $`c_1(C \oplus D) = c_1(C) + c_1(D)`. -/
@[simp]
theorem firstChernClass_whitneySum (C D : FiniteRankBundleCore ℂ B) :
    (whitneySum C D).firstChernClass = C.firstChernClass + D.firstChernClass := by
  rw [firstChernClass_def, firstChernClass_def, firstChernClass_def,
    ← _root_.TauCeti.firstChernClass_prod_eq_add]
  exact firstChernClass_eq_of_fiberwise (φ := whitneySumFiberEquiv C D)
    ((whitneySumTotalSpaceHomeomorph C D).continuous.congr
      (whitneySumTotalSpaceHomeomorph_apply C D))

end TauCeti.FiniteRankBundleCore
