/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CellAttachment
import scripts.DocRoles

set_option doc.verso true

/-!
# CW approximation: the inductive step

A CW approximation of a space $`X` is built by attaching cells, one dimension at a time, to a space
mapping to $`X` (Hatcher, Proposition 4.13). This file carries out one step. Let
$`f : Z \longrightarrow X` be a map, $`z` a point of $`Z` and $`n \ge 1`. Attach $`(n + 1)`-cells to
$`Z` of two kinds:

* one along the attaching map {forward_lean (ns := TauCeti)}`GenLoop.diskBoundaryMap p` of every
  generalized loop $`p` of dimension $`n` at $`z` whose class $`f` sends to the identity of
  $`\pi_n(X, f z)`;
* one along the constant map at $`z` for every generalized loop $`\gamma` of dimension $`n + 1` of
  $`X` at $`f(z)`.

The result is {forward}`TauCeti.cwApproximationStep` applied to $`f`, $`z` and $`n`, a cell
attachment by definition, so the general API of {name}`TauCeti.cellAttachment` applies to it. The
map $`f` extends to {forward_lean (ns := TauCeti)}`TauCeti.cwApproximationStepMap f z n` out of
it: over a cell of the first kind through a null-homotopy of the composite of its attaching map
with $`f`, and over the cell attached for $`\gamma` by $`\gamma` itself, read on the disk through
{name}`TauCeti.diskHomeomorphCube`. On homotopy groups at the base point, the first two items below
assume that $`Z` is Hausdorff, while the third holds for any $`Z`:

* attaching $`(n + 1)`-cells changes no $`\pi_k` with $`k < n` and is surjective on $`\pi_n`
  (Hatcher, Corollary 4.12), so the extension is bijective on $`\pi_k` for $`k < n` exactly when
  $`f` is ({forward}`TauCeti.bijective_homotopyGroupMap_cwApproximationStepMap_iff_of_lt`);
* the cells of the first kind kill the kernel of $`f` on $`\pi_n`, so the extension is injective on
  $`\pi_n` ({forward}`TauCeti.injective_homotopyGroupMap_cwApproximationStepMap`), and bijective
  exactly when $`f` is surjective on $`\pi_n`
  ({forward}`TauCeti.bijective_homotopyGroupMap_cwApproximationStepMap_iff_surjective`);
* the cell attached for $`\gamma` is a sphere sent onto $`\gamma`, so the extension is surjective on
  $`\pi_{n+1}` ({forward}`TauCeti.surjective_homotopyGroupMap_cwApproximationStepMap_succ`).

So if $`Z` is Hausdorff and $`f` is bijective on $`\pi_k` for $`k < n` and surjective on $`\pi_n`,
the extension is bijective on $`\pi_k` for $`k \le n` and surjective on $`\pi_{n+1}`, which is the
inductive step of Hatcher's construction. All statements are about the homotopy groups at $`z` and
at its images.

## Main definitions

* {forward}`TauCeti.cwApproximationAttachingMap` applied to $`f`, $`z` and $`n`: the attaching maps
  of the cells.
* {forward}`TauCeti.cwApproximationStep` applied to $`f`, $`z` and $`n`: the space obtained by
  attaching them, with the inclusion {forward}`TauCeti.cwApproximationStepIncl` applied to $`f`,
  $`z` and $`n` of $`Z`.
* {forward}`TauCeti.cwApproximationStepMap` applied to $`f`, $`z` and $`n`: the extension of $`f`.

## Main results

* {forward}`TauCeti.injective_homotopyGroupMap_cwApproximationStepMap`: for Hausdorff $`Z`, the
  extension is injective on $`\pi_n`.
* {forward}`TauCeti.surjective_homotopyGroupMap_cwApproximationStepMap_succ`: the extension is
  surjective on $`\pi_{n+1}`.
* {forward}`TauCeti.bijective_homotopyGroupMap_cwApproximationStepMap_iff_of_lt`: for Hausdorff
  $`Z`, below $`n`, the extension is bijective on $`\pi_k` exactly when $`f` is.
* {forward}`TauCeti.bijective_homotopyGroupMap_cwApproximationStepMap_iff_surjective`: for Hausdorff
  $`Z`, the extension is bijective on $`\pi_n` exactly when $`f` is surjective on $`\pi_n`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.13 (CW approximation) and Corollary 4.12.
-/

public section

noncomputable section

universe u v

open CategoryTheory Topology
open scoped Topology.Homotopy unitInterval

namespace TauCeti

variable {Z X : TopCat.{u}} (f : Z ⟶ X) (z : Z) (n : ℕ) [NeZero n]

/-- The attaching maps of the $`(n + 1)`-cells of the inductive step of CW approximation for
$`f : Z \longrightarrow X` at {lean}`z`. A generalized loop $`p` of dimension {lean}`n` at {lean}`z`
whose class {lean}`f` sends to the identity of $`\pi_n(X, f z)` gives a cell attached along
{name}`GenLoop.diskBoundaryMap` of $`p`, which kills the class of $`p`. A generalized loop of
dimension $`n + 1` of {lean}`X` at {lean}`f z` gives a cell attached along the constant map at
{lean}`z`, a sphere on which {lean}`f` is extended by that loop. -/
def cwApproximationAttachingMap :
    {p : Ω^ (Fin n) Z z // HomotopyGroup.map f.hom rfl (⟦p⟧ : HomotopyGroup (Fin n) Z z) = 1} ⊕
        Ω^ (Fin (n + 1)) X (f z) → (TopCat.diskBoundary (n + 1) ⟶ Z)
  | .inl p => GenLoop.diskBoundaryMap p.val
  | .inr _ => TopCat.ofHom (ContinuousMap.const _ z)

/-- A cell killing the class of {lean}`p` is attached along {name}`GenLoop.diskBoundaryMap` of $`p`.
-/
@[simp]
lemma cwApproximationAttachingMap_inl
    (p : {p : Ω^ (Fin n) Z z //
      HomotopyGroup.map f.hom rfl (⟦p⟧ : HomotopyGroup (Fin n) Z z) = 1}) :
    cwApproximationAttachingMap f z n (.inl p) = GenLoop.diskBoundaryMap p.val :=
  (rfl)

/-- The cell attached for a generalized loop of {lean}`X` is attached along the constant map at
{lean}`z`. -/
@[simp]
lemma cwApproximationAttachingMap_inr (γ : Ω^ (Fin (n + 1)) X (f z)) :
    cwApproximationAttachingMap f z n (.inr γ) = TopCat.ofHom (ContinuousMap.const _ z) :=
  (rfl)

/-- The space of the inductive step of CW approximation for $`f : Z \longrightarrow X` at {lean}`z`:
{lean}`Z` with the $`(n + 1)`-cells {lean}`TauCeti.cwApproximationAttachingMap f z n` attached. It
is reducibly a {name}`TauCeti.cellAttachment`, so it is Hausdorff when {lean}`Z` is and carries the
cell-attachment API. -/
abbrev cwApproximationStep : TopCat.{u} :=
  cellAttachment (cwApproximationAttachingMap f z n)

/-- The inclusion of {lean}`Z` into {lean}`TauCeti.cwApproximationStep f z n`. -/
abbrev cwApproximationStepIncl : Z ⟶ cwApproximationStep f z n :=
  cellAttachmentIncl (cwApproximationAttachingMap f z n)

/-- The attaching map of a cell killing a class, followed by {lean}`f`, extends over the disk. -/
private lemma exists_diskBoundaryInclusion_comp_eq_diskBoundaryMap_comp
    (p : {p : Ω^ (Fin n) Z z //
      HomotopyGroup.map f.hom rfl (⟦p⟧ : HomotopyGroup (Fin n) Z z) = 1}) :
    ∃ F : TopCat.disk (n + 1) ⟶ X,
      TopCat.diskBoundaryInclusion (n + 1) ≫ F = GenLoop.diskBoundaryMap p.val ≫ f :=
  (TopCat.Hom.nullhomotopic_iff_exists_diskBoundaryInclusion_comp_eq _).1
    ((HomotopyGroup.map_mk_eq_one_iff_nullhomotopic_diskBoundaryMap_comp f rfl p.val).1 p.property)

/-- The map of a cell of the inductive step to {lean}`X`: a chosen null-homotopy of the attaching
map followed by {lean}`f` for a cell killing a class, and the loop $`\gamma` read on the disk for
the cell attached for $`\gamma`. -/
private def cwApproximationCellMap :
    {p : Ω^ (Fin n) Z z // HomotopyGroup.map f.hom rfl (⟦p⟧ : HomotopyGroup (Fin n) Z z) = 1} ⊕
        Ω^ (Fin (n + 1)) X (f z) → (TopCat.disk (n + 1) ⟶ X)
  | .inl p => (exists_diskBoundaryInclusion_comp_eq_diskBoundaryMap_comp f z n p).choose
  | .inr γ => GenLoop.diskMap γ

/-- Each cell map restricts on the boundary sphere to the attaching map followed by {lean}`f`. -/
private lemma cwApproximationAttachingMap_comp_eq (i) :
    cwApproximationAttachingMap f z n i ≫ f =
      TopCat.diskBoundaryInclusion (n + 1) ≫ cwApproximationCellMap f z n i :=
  match i with
  | .inl p => (exists_diskBoundaryInclusion_comp_eq_diskBoundaryMap_comp f z n p).choose_spec.symm
  | .inr γ => (GenLoop.diskBoundaryInclusion_comp_diskMap γ).symm

/-- The extension of {lean}`f` over {lean}`TauCeti.cwApproximationStep f z n`. It agrees with
{lean}`f` on {lean}`Z` ({forward}`TauCeti.cwApproximationStepIncl_comp_cwApproximationStepMap`), and
on the cell attached for a generalized loop $`\gamma` of dimension $`n + 1` of {lean}`X` it is
$`\gamma`, read on the disk through {name}`TauCeti.diskHomeomorphCube`
({forward}`TauCeti.cellAttachmentCell_inr_comp_cwApproximationStepMap`). -/
def cwApproximationStepMap : cwApproximationStep f z n ⟶ X :=
  cellAttachmentLift _ f (cwApproximationCellMap f z n) (cwApproximationAttachingMap_comp_eq f z n)

/-- The extension {lean}`TauCeti.cwApproximationStepMap f z n` restricts to {lean}`f` on {lean}`Z`.
-/
@[reassoc (attr := simp)]
theorem cwApproximationStepIncl_comp_cwApproximationStepMap :
    cwApproximationStepIncl f z n ≫ cwApproximationStepMap f z n = f :=
  cellAttachmentIncl_lift _ _ _ _

/-- The extension {lean}`TauCeti.cwApproximationStepMap f z n` agrees with {lean}`f` on the points
of {lean}`Z`. -/
@[simp]
theorem cwApproximationStepMap_cwApproximationStepIncl_apply (w : Z) :
    cwApproximationStepMap f z n (cwApproximationStepIncl f z n w) = f w := by
  rw [← ConcreteCategory.comp_apply, cwApproximationStepIncl_comp_cwApproximationStepMap]

/-- On the cell attached for a generalized loop {lean}`γ` of dimension $`n + 1` of {lean}`X`, the
extension {lean}`TauCeti.cwApproximationStepMap f z n` is {lean}`γ`, read on the disk
({lean}`GenLoop.diskMap γ`). -/
@[reassoc]
theorem cellAttachmentCell_inr_comp_cwApproximationStepMap (γ : Ω^ (Fin (n + 1)) X (f z)) :
    cellAttachmentCell (cwApproximationAttachingMap f z n) (.inr γ) ≫
      cwApproximationStepMap f z n = GenLoop.diskMap γ :=
  cellAttachmentCell_lift _ _ _ _ _

/-- On homotopy groups at the base point, the extension {lean}`TauCeti.cwApproximationStepMap f z n`
composed with the inclusion of {lean}`Z` induces the map induced by {lean}`f`. -/
theorem homotopyGroupMap_cwApproximationStepMap_comp_homotopyGroupMap {N : Type v} :
    HomotopyGroup.map (N := N) (cwApproximationStepMap f z n).hom
        (cwApproximationStepMap_cwApproximationStepIncl_apply f z n z) ∘
      HomotopyGroup.map (cwApproximationStepIncl f z n).hom rfl =
    HomotopyGroup.map f.hom rfl := by
  rw [HomotopyGroup.map_comp_map]
  exact funext <| HomotopyGroup.map_congr
    (congrArg TopCat.Hom.hom (cwApproximationStepIncl_comp_cwApproximationStepMap f z n)) _ _

/-- *The extension is surjective on $`\pi_{n+1}`.* Every class of $`\pi_{n+1}(X, f z)` is the image
under {lean}`TauCeti.cwApproximationStepMap f z n` of the sphere formed by the cell attached for a
representative. -/
theorem surjective_homotopyGroupMap_cwApproximationStepMap_succ :
    Function.Surjective (HomotopyGroup.map (N := Fin (n + 1)) (cwApproximationStepMap f z n).hom
      (cwApproximationStepMap_cwApproximationStepIncl_apply f z n z)) :=
  Quotient.ind fun γ ↦ mk_mem_range_homotopyGroupMap_of_cellAttachmentCell_comp _
    (cwApproximationAttachingMap_inr f z n γ) _ _ γ
    (cellAttachmentCell_inr_comp_cwApproximationStepMap f z n γ)

variable [T2Space Z]

/-- *The extension is injective on $`\pi_n`.* The cells attached along generalized loops whose
classes {lean}`f` kills make the map
$`\pi_n(\operatorname{cwApproximationStep}(f, z, n)) \to \pi_n(X, f(z))` injective, for a Hausdorff
space {lean}`Z`. -/
theorem injective_homotopyGroupMap_cwApproximationStepMap :
    Function.Injective (HomotopyGroup.map (N := Fin n) (cwApproximationStepMap f z n).hom
      (cwApproximationStepMap_cwApproximationStepIncl_apply f z n z)) := by
  let g := HomotopyGroup.mapHom (N := Fin n) (cwApproximationStepMap f z n).hom
    (cwApproximationStepMap_cwApproximationStepIncl_apply f z n z)
  refine (injective_iff_map_eq_one g).2 fun a ha ↦ ?_
  -- Every class comes from `Z`, and a class of `Z` killed by `f` is killed by a cell.
  obtain ⟨b, rfl⟩ := surjective_homotopyGroupMap_cellAttachmentIncl
    (cwApproximationAttachingMap f z n) (N := Fin n) (by simp) z a
  induction b using Quotient.inductionOn with
  | h p =>
    have hp : HomotopyGroup.map f.hom rfl (⟦p⟧ : HomotopyGroup (Fin n) Z z) = 1 :=
      (congrFun (homotopyGroupMap_cwApproximationStepMap_comp_homotopyGroupMap f z n) _).symm.trans
        ha
    exact map_cellAttachmentIncl_mk_eq_one _ (i := .inl ⟨p, hp⟩) rfl

/-- *The extension is bijective below {lean}`n` exactly when {lean}`f` is.* For $`k < n`, the
extension {lean}`TauCeti.cwApproximationStepMap f z n` induces a bijection on $`\pi_k` if and only
if {lean}`f` does, for a Hausdorff space {lean}`Z`: attaching $`(n + 1)`-cells does not change
$`\pi_k`. Here {forward_lean}`k = Nat.card N`. -/
theorem bijective_homotopyGroupMap_cwApproximationStepMap_iff_of_lt {N : Type v} [Finite N]
    (hN : Nat.card N < n) :
    Function.Bijective (HomotopyGroup.map (N := N) (cwApproximationStepMap f z n).hom
        (cwApproximationStepMap_cwApproximationStepIncl_apply f z n z)) ↔
      Function.Bijective (HomotopyGroup.map (N := N) (x := z) f.hom rfl) := by
  rw [← Function.Bijective.of_comp_iff _
    (bijective_homotopyGroupMap_cellAttachmentIncl (cwApproximationAttachingMap f z n) hN z),
    homotopyGroupMap_cwApproximationStepMap_comp_homotopyGroupMap]

/-- *The extension is bijective on $`\pi_n` exactly when {lean}`f` is surjective on $`\pi_n`.* The
extension {lean}`TauCeti.cwApproximationStepMap f z n` is always injective on $`\pi_n`, and it is
surjective on $`\pi_n` exactly when {lean}`f` is, for a Hausdorff space {lean}`Z`. -/
theorem bijective_homotopyGroupMap_cwApproximationStepMap_iff_surjective :
    Function.Bijective (HomotopyGroup.map (N := Fin n) (cwApproximationStepMap f z n).hom
        (cwApproximationStepMap_cwApproximationStepIncl_apply f z n z)) ↔
      Function.Surjective (HomotopyGroup.map (N := Fin n) f.hom (rfl : f z = f z)) := by
  rw [← homotopyGroupMap_cwApproximationStepMap_comp_homotopyGroupMap f z n,
    Function.Surjective.of_comp_iff _ (surjective_homotopyGroupMap_cellAttachmentIncl
      (cwApproximationAttachingMap f z n) (N := Fin n) (by simp) z)]
  exact and_iff_right (injective_homotopyGroupMap_cwApproximationStepMap f z n)

end TauCeti
