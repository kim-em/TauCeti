/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Opposite
public import TauCeti.CategoryTheory.Graded.TotalHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The opposite of a graded linear quiver

The *opposite* of a graded linear quiver $`C` has the objects $`C^{\mathrm{op}}`, and its morphisms
$`op X \longrightarrow op Y` are the morphisms $`Y \longrightarrow X` of $`C`, with the same
grading. It is the quiver of the opposite of an $`A_\infty` category: a composable string of
$`C^{\mathrm{op}}` is a composable string of $`C` read backwards.

The opposite quiver and its total-module comparison work over any ring; multilinear operations
use commutative scalars.

The total module of morphisms of $`C^{\mathrm{op}}` is the total module of morphisms of $`C`, with
the summand of the pair $`(\operatorname{op} Y, \operatorname{op} X)` identified with the summand of
$`(X, Y)`; this is the linear equivalence {forward}`TauCeti.GradedLinearQuiver.opTotalHomEquiv`, and
it preserves the degreewise gradings. Reversing the inputs of a path-compatible operation on $`C`
and transporting it along this equivalence gives a path-compatible operation on $`C^{\mathrm{op}}`.

## Main definitions

* {forward}`TauCeti.GradedLinearQuiver.opposite`: the opposite graded linear quiver.
* {forward}`TauCeti.GradedLinearQuiver.opTotalHomEquiv`: the identification of the total modules of
  morphisms of $`C` and of $`C^{\mathrm{op}}`.

## Main results

* {forward}`TauCeti.GradedLinearQuiver.opTotalHomEquiv_homInclusion`: the identification sends the
  summand $`X \longrightarrow Y` of $`C` to the summand $`op Y \longrightarrow op X` of
  $`C^{\mathrm{op}}`.
* {forward}`TauCeti.GradedLinearQuiver.totalGrading_map_opTotalHomEquiv`: the identification
  preserves the degreewise gradings.
* {forward}`TauCeti.GradedLinearQuiver.IsPathCompatible.reverse`: a path-compatible operation on
  $`C` with its inputs reversed is a path-compatible operation on $`C^{\mathrm{op}}`.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Section 7.1.
-/

public section

open Opposite

namespace TauCeti.GradedLinearQuiver

universe u v w

section Ring

variable {R : Type w} [Ring R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- The *opposite* graded linear quiver: the morphisms $`op X \longrightarrow op Y` are the
morphisms $`Y \longrightarrow X` of {lean}`C`, with the same grading. -/
instance opposite : GradedLinearQuiver.{u, v, w} R Cᵒᵖ where
  homModule X Y := homModule (R := R) (unop Y) (unop X)
  grading X Y := grading (R := R) (unop Y) (unop X)

/-- The morphisms $`op X \longrightarrow op Y` of the opposite quiver are the morphisms
$`Y \longrightarrow X`. -/
theorem homModule_op (X Y : C) :
    homModule (R := R) (op X) (op Y) = homModule (R := R) Y X :=
  rfl

/-- The grading of the morphisms $`op X \longrightarrow op Y` of the opposite quiver is the grading
of the morphisms $`Y \longrightarrow X`. -/
@[simp]
theorem grading_op (X Y : C) :
    grading (R := R) (op X) (op Y) = grading (R := R) Y X :=
  rfl

/-- The pairs of objects of {lean}`C` and of $`C^{\mathrm{op}}`, matched as source and target of the
same morphisms: the pair $`(X, Y)` goes to $`(\operatorname{op} Y, \operatorname{op} X)`. -/
private def opPairEquiv : C × C ≃ Cᵒᵖ × Cᵒᵖ where
  toFun p := (op p.2, op p.1)
  invFun p := (unop p.2, unop p.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (R C) in
/-- The *total module of morphisms of the opposite quiver* is the total module of morphisms of
{lean}`C`: the summand $`X \longrightarrow Y` of {lean}`C` is the summand
$`op Y \longrightarrow op X` of $`C^{\mathrm{op}}`. -/
noncomputable def opTotalHomEquiv : TotalHom R C ≃ₗ[R] TotalHom R Cᵒᵖ :=
  DirectSum.lequivCongrLeft R (opPairEquiv (C := C))

/-- The identification of the total modules of morphisms sends the morphism
$`f : X \longrightarrow Y` of {lean}`C` to the same morphism $`op Y \longrightarrow op X` of
$`C^{\mathrm{op}}`. -/
@[simp]
theorem opTotalHomEquiv_homInclusion (X Y : C) (f : homModule (R := R) X Y) :
    opTotalHomEquiv R C (homInclusion X Y f) = homInclusion (op Y) (op X) f := by
  classical
  rw [homInclusion_eq_lof, homInclusion_eq_lof]
  exact DirectSum.lequivCongrLeft_lof (R := R) (M := fun p : C × C ↦ homModule (R := R) p.1 p.2)
    (e := opPairEquiv (C := C)) (i := (X, Y)) (k := (op Y, op X)) rfl f f rfl

/-- The inverse identification of the total modules of morphisms sends the morphism
$`f : X \longrightarrow Y` of $`C^{\mathrm{op}}` to the same morphism
$`\operatorname{unop}(Y) \longrightarrow \operatorname{unop}(X)` of {lean}`C`. -/
@[simp]
theorem opTotalHomEquiv_symm_homInclusion (X Y : Cᵒᵖ) (f : homModule (R := R) X Y) :
    (opTotalHomEquiv R C).symm (homInclusion X Y f) = homInclusion (unop Y) (unop X) f := by
  rw [LinearEquiv.symm_apply_eq, opTotalHomEquiv_homInclusion]

/-- The component $`X \longrightarrow Y` in $`C^{\mathrm{op}}` of an element of the total module of
morphisms of {lean}`C` is its component
$`\operatorname{unop}(Y) \longrightarrow \operatorname{unop}(X)`. -/
@[simp]
theorem homProjection_opTotalHomEquiv (X Y : Cᵒᵖ) (x : TotalHom R C) :
    homProjection X Y (opTotalHomEquiv R C x) = homProjection (unop Y) (unop X) x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of p f =>
    obtain ⟨A, B⟩ := p
    rw [← DirectSum.lof_eq_of R, ← homInclusion_eq_lof, opTotalHomEquiv_homInclusion]
    by_cases h : (A, B) = (unop Y, unop X)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact (homProjection_homInclusion X Y f).trans
        (homProjection_homInclusion (unop Y) (unop X) f).symm
    · have h' : (op B, op A) ≠ (X, Y) := fun e ↦ h <| by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        rfl
      rw [homProjection_homInclusion_of_ne h, homProjection_homInclusion_of_ne h']
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The identification of the total modules of morphisms preserves the degreewise gradings. -/
theorem totalGrading_map_opTotalHomEquiv :
    (totalGrading R C).map (opTotalHomEquiv R C) = totalGrading R Cᵒᵖ := by
  refine InternalGrading.ext fun p ↦ Submodule.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (opTotalHomEquiv R C).surjective x
  rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_apply_apply, mem_totalGrading_piece_iff,
    mem_totalGrading_piece_iff]
  simp only [homProjection_opTotalHomEquiv]
  exact ⟨fun h X Y ↦ h (unop Y) (unop X), fun h X Y ↦ h (op Y) (op X)⟩

/-- An element of the total module of morphisms has degree {lean}`n` in $`C^{\mathrm{op}}` exactly
when it has degree {lean}`n` in {lean}`C`. -/
@[simp]
theorem opTotalHomEquiv_mem_totalGrading_piece_iff (n : ℤ) (x : TotalHom R C) :
    opTotalHomEquiv R C x ∈ (totalGrading R Cᵒᵖ).piece n ↔ x ∈ (totalGrading R C).piece n := by
  rw [← totalGrading_map_opTotalHomEquiv, InternalGrading.apply_mem_map_piece_iff]

end Ring

section CommRing

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- The operation on $`C^{\mathrm{op}}` given by a multilinear operation {lean}`f` on {lean}`C` with
its inputs reversed: $`(x_0, \ldots, x_{n-1}) \mapsto f (x_{n-1}, \ldots, x_0)`, along the
identification of the total modules of morphisms. -/
noncomputable def reverseOperation {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R Cᵒᵖ) (TotalHom R Cᵒᵖ) :=
  (opTotalHomEquiv R C).toLinearMap.compMultilinearMap
    ((f.domDomCongr Fin.revPerm).compLinearMap fun _ ↦ (opTotalHomEquiv R C).symm.toLinearMap)

/-- The reversed operation evaluates the original operation on the reversed inputs. -/
@[simp]
theorem reverseOperation_apply {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C))
    (x : Fin n → TotalHom R Cᵒᵖ) :
    reverseOperation f x = opTotalHomEquiv R C (f fun i ↦ (opTotalHomEquiv R C).symm (x i.rev)) :=
  (rfl)

/-- *The reverse of a path-compatible operation is path-compatible.* A composable string of
$`C^{\mathrm{op}}`, read backwards, is a composable string of {lean}`C` between the same endpoints.
-/
theorem IsPathCompatible.reverse {n : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C)}
    (hf : IsPathCompatible id f) : IsPathCompatible id (reverseOperation f) where
  mem_range_homInclusion X x := by
    rcases n with _ | n
    · obtain ⟨y, hy⟩ := hf.mem_range_homInclusion (fun _ ↦ unop (X 0)) fun i ↦ i.elim0
      refine ⟨y, ?_⟩
      rw [reverseOperation_apply, Subsingleton.elim (fun i : Fin 0 ↦ _)
        fun i ↦ homInclusion (unop (X 0)) (unop (X 0)) i.elim0, ← hy, opTotalHomEquiv_homInclusion]
      rfl
    · obtain ⟨y, hy⟩ := hf.mem_range_homInclusion_of_chain (fun i ↦ unop (X i.rev.rev.succ))
        (fun i ↦ unop (X i.rev.rev.castSucc)) (fun i ↦ x i.rev)
        (fun j ↦ by simp only [Fin.rev_rev, Fin.succ_castSucc])
        (a := unop (X (Fin.last (n + 1)))) (b := unop (X 0)) (by simp) (by simp)
      refine ⟨y, ?_⟩
      rw [reverseOperation_apply]
      simp only [opTotalHomEquiv_symm_homInclusion]
      rw [← hy, opTotalHomEquiv_homInclusion]
      rfl
  eq_zero_of_ne s t x i j hij hne := by
    rw [reverseOperation_apply]
    simp only [opTotalHomEquiv_symm_homInclusion]
    rw [hf.eq_zero_of_ne (fun k ↦ unop (t k.rev)) (fun k ↦ unop (s k.rev)) (fun k ↦ x k.rev)
      j.rev i.rev (by simp [Fin.val_rev]; omega) (by simpa using unop_injective.ne hne.symm),
      map_zero]

end CommRing

end TauCeti.GradedLinearQuiver
