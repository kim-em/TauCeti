/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.MayerVietoris

import TauCeti.Algebra.Category.Grp.EpiMono
import TauCeti.Algebra.Category.Grp.IsSheafFor
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech complexes of two-member covers for presheaves of abelian groups

Let $`X` be a meet-semilattice with a greatest element $`\top`, for instance the opens of a
topological space contained in a fixed open, and let $`P` be a presheaf of abelian groups on $`X`.
For two elements $`U 0` and $`U 1`,
{name (full := TauCeti.CategoryTheory.quasiIso_cechAugmentation_fin_two_iff)}`quasiIso_cechAugmentation_fin_two_iff`
says that the augmented Čech complex
$`0 \to P(\top) \to \check{C}^0(U, P) \to \check{C}^1(U, P) \to \cdots` is exact exactly when the
Mayer-Vietoris sequence $`0 \to P(\top) \to P(U 0) \boxplus P(U 1) \to P(U 0 \times U 1) \to 0` is
short exact. This file restates that criterion elementwise, in the form in which it is checked in
practice: the underlying presheaf of sets satisfies the sheaf condition for the family
$`U i \le \top`, and every element of $`P(U 0 \sqcap U 1)` is a difference of restrictions of
elements of $`P(U 0)` and $`P(U 1)`. The categorical product $`U 0 \times U 1` is the meet
$`U 0 \sqcap U 1` ({name}`CategoryTheory.Limits.CompleteLattice.prod_eq_inf`).

## Main results

* {forward}`TauCeti.CategoryTheory.quasiIso_cechAugmentation_fin_two_iff_isSheafFor_and_surjective`:
  the augmented Čech complex of a presheaf of abelian groups on a meet-semilattice with top, for a
  two-member family, is exact if and only if the underlying presheaf of sets satisfies the sheaf
  condition for the family and the difference of restrictions
  $`P(U 0) \times P(U 1) \to P(U 0 \sqcap U 1)` is surjective.
-/

public section

open CategoryTheory Limits Opposite

universe w u

namespace TauCeti.CategoryTheory

variable {X : Type u} [SemilatticeInf X] [OrderTop X] (P : Xᵒᵖ ⥤ AddCommGrpCat.{w})
  (U : Fin 2 → X)

/-- *The Čech complex of a two-member cover, elementwise.* Let {lean}`P` be a presheaf of abelian
groups on a meet-semilattice {lean}`X` with a greatest element $`\top`, and let {lean}`U 0`,
{lean}`U 1` be two elements of {lean}`X`. The augmented Čech complex
$`0 \to P(\top) \to \check{C}^0(U, P) \to \check{C}^1(U, P) \to \cdots` is exact if and only if the
underlying presheaf of sets of {lean}`P` satisfies the sheaf condition for the family
$`U i \le \top`, and every element of $`P(U 0 \sqcap U 1)` is the difference of the restrictions of
an element of $`P(U 0)` and an element of $`P(U 1)`. -/
theorem quasiIso_cechAugmentation_fin_two_iff_isSheafFor_and_surjective :
    QuasiIso (cechAugmentation U isTerminalTop P) ↔
      (Presieve.ofArrows U fun _ ↦ homOfLE le_top).IsSheafFor (P ⋙ forget AddCommGrpCat) ∧
        Function.Surjective fun x : P.obj (op (U 0)) × P.obj (op (U 1)) ↦
          P.map (homOfLE inf_le_left : U 0 ⊓ U 1 ⟶ U 0).op x.1 -
            P.map (homOfLE inf_le_right : U 0 ⊓ U 1 ⟶ U 1).op x.2 := by
  -- the maps to the terminal object `⊤` are the inequalities `U i ≤ ⊤`
  have hπ : (fun i ↦ isTerminalTop.from (U i)) = fun _ ↦ homOfLE le_top :=
    funext fun _ ↦ Subsingleton.elim _ _
  rw [quasiIso_cechAugmentation_fin_two_iff,
    P.epi_biprod_desc_map_prod_fst_neg_map_prod_snd_iff_surjective,
    Presieve.isSheafFor_comp_forget_addCommGrpCat_iff, hπ]

end TauCeti.CategoryTheory
