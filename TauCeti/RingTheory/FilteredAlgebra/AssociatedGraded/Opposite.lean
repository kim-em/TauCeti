/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Noetherian
public import TauCeti.RingTheory.FilteredAlgebra.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# The associated graded ring of the opposite filtration

A decreasing filtration $`F` of a ring $`A` by two-sided ideals is also a filtration of the opposite
ring $`A^{mop}`, the opposite filtration $`\operatorname{op}(F)` of
{module}`TauCeti.RingTheory.FilteredAlgebra.Opposite`. Its graded pieces are those of $`F`, and
reversing the order of multiplication identifies its associated graded ring with the opposite of the
associated graded ring of $`F`.

Right ideals of $`A` are left ideals of $`A^{mop}`, so right-sided statements about associated
graded rings follow from left-sided ones through this file. In particular, a complete separated
filtered ring whose associated graded ring is right noetherian is right noetherian.

## Main definitions

* {forward}`TauCeti.AlgFiltration.gradedPieceOpEquiv` of $`F` and $`n`: the identification of the
  graded pieces.
* {forward}`TauCeti.AlgFiltration.associatedGradedOpEquiv` of $`F`: the ring isomorphism
  $`\operatorname{gr}(A^{mop}) \simeq_{+*} (\operatorname{gr} A)^{mop}`.

## Main results

* {forward (full := TauCeti.AlgFiltration.isNoetherianRing_mulOpposite_of_isNoetherianRing_mulOpposite_associatedGraded)}`isNoetherianRing_mulOpposite_of_isNoetherianRing_mulOpposite_associatedGraded`,
  in the namespace {name}`TauCeti.AlgFiltration`: a complete separated filtered ring with right
  noetherian associated graded ring is right noetherian.
-/

public section

open MulOpposite

namespace TauCeti.AlgFiltration

variable {A : Type*} [Ring A] {F : AlgFiltration A}

variable (F) in
/-- The {lean}`n`-th term of the opposite filtration is additively the {lean}`n`-th term of the
filtration. -/
private def opIdealEquiv (n : ℕ) : F.op.ideal n ≃+ F.ideal n where
  toFun x := ⟨x.val.unop, mem_op_ideal.1 x.property⟩
  invFun y := ⟨MulOpposite.op y.val, mem_op_ideal.2 y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (F) in
/-- The graded pieces of the opposite filtration are those of the filtration. -/
def gradedPieceOpEquiv (n : ℕ) : F.op.GradedPiece n ≃+ F.GradedPiece n :=
  QuotientAddGroup.congr _ _ (opIdealEquiv F n) <| by
    ext y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
      LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, mem_op_ideal]
    exact ⟨fun ⟨_, hx, hxy⟩ => hxy ▸ hx,
      fun hy => ⟨(opIdealEquiv F n).symm y, hy, (opIdealEquiv F n).apply_symm_apply y⟩⟩

/-- The identification of graded pieces keeps representatives. -/
@[simp]
theorem gradedPieceOpEquiv_mk {n : ℕ} (x : F.op.ideal n) :
    F.gradedPieceOpEquiv n x =
      ((⟨x.val.unop, mem_op_ideal.1 x.property⟩ : F.ideal n) : F.GradedPiece n) :=
  (rfl)

/-- The ring homomorphism $`gr (A^{mop}) \to (gr A)^{mop}` sending the class of $`x` to the class of
$`\operatorname{unop}(x)`. -/
private def associatedGradedOpHom : F.op.AssociatedGraded →+* F.AssociatedGradedᵐᵒᵖ :=
  DirectSum.toSemiring
    (fun i => (opAddEquiv : F.AssociatedGraded ≃+ _).toAddMonoidHom.comp
      ((DirectSum.of F.GradedPiece i).comp (F.gradedPieceOpEquiv i).toAddMonoidHom))
    (by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, gOne_def, gradedZeroMk_apply,
        AddEquiv.coe_toAddMonoidHom, gradedPieceOpEquiv_mk, unop_one, opAddEquiv_apply,
        op_eq_one_iff]
      rw [one_eq_of_gradedZeroMk, gradedZeroMk_apply])
    fun {i j} x y => by
      induction x using QuotientAddGroup.induction_on with | H x =>
      induction y using QuotientAddGroup.induction_on with | H y =>
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, gMul_def, gradedMul_mk_mk,
        AddEquiv.coe_toAddMonoidHom, gradedPieceOpEquiv_mk, opAddEquiv_apply, ← op_mul,
        of_mk_mul_of_mk, op_inj, unop_mul]
      exact of_mk_eq_of_mk (Nat.add_comm i j) _ _ _

/-- Additively, {name}`associatedGradedOpHom` is the identification of graded pieces in each degree.
-/
private theorem associatedGradedOpHom_eq :
    ⇑(associatedGradedOpHom (F := F)) =
      ⇑((opAddEquiv : F.AssociatedGraded ≃+ F.AssociatedGradedᵐᵒᵖ).toAddMonoidHom.comp
        (DirectSum.map fun i => (F.gradedPieceOpEquiv i).toAddMonoidHom)) :=
  congrArg DFunLike.coe (DirectSum.addHom_ext (f := (associatedGradedOpHom (F := F)).toAddMonoidHom)
    fun i x => by simp [associatedGradedOpHom])

variable (F) in
/-- The associated graded ring of the opposite filtration is the opposite of the associated graded
ring: the class of $`x \in (A^{mop})^n` corresponds to the class of
$`\operatorname{unop}(x) \in A^n`. -/
noncomputable def associatedGradedOpEquiv : F.op.AssociatedGraded ≃+* F.AssociatedGradedᵐᵒᵖ :=
  RingEquiv.ofBijective associatedGradedOpHom <| associatedGradedOpHom_eq (F := F) ▸
    opAddEquiv.bijective.comp
      ⟨(DirectSum.map_injective _).2 fun i => (F.gradedPieceOpEquiv i).injective,
        (DirectSum.map_surjective _).2 fun i => (F.gradedPieceOpEquiv i).surjective⟩

/-- The ring isomorphism $`\operatorname{gr}(A^{mop}) \simeq_{+*} (\operatorname{gr} A)^{mop}` on
homogeneous classes. -/
@[simp]
theorem associatedGradedOpEquiv_of_mk {n : ℕ} (x : F.op.ideal n) :
    F.associatedGradedOpEquiv (DirectSum.of F.op.GradedPiece n (x : F.op.GradedPiece n)) =
      MulOpposite.op (DirectSum.of F.GradedPiece n
        ((⟨x.val.unop, mem_op_ideal.1 x.property⟩ : F.ideal n) : F.GradedPiece n)) := by
  simp [associatedGradedOpEquiv, associatedGradedOpHom]

/-- A ring with a complete separated decreasing ideal filtration whose associated graded ring is
right noetherian is right noetherian. -/
theorem isNoetherianRing_mulOpposite_of_isNoetherianRing_mulOpposite_associatedGraded
    (hF : IsCompleteFiltration F.ideal) [IsNoetherianRing F.AssociatedGradedᵐᵒᵖ] :
    IsNoetherianRing Aᵐᵒᵖ :=
  have := isNoetherianRing_of_ringEquiv _ (associatedGradedOpEquiv F).symm
  isNoetherianRing_of_isNoetherianRing_associatedGraded (isCompleteFiltration_op hF)

end TauCeti.AlgFiltration
