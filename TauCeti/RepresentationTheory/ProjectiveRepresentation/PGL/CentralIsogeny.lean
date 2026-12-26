/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.LiftObstruction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.DetSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting projective representations through a finite central isogeny

Let $`R` be a commutative ring in which every unit has an $`n`-th root for each $`n \ne 0`
($`\operatorname{IsRootableBy}(R^\times, \mathbb{N})`; for instance an algebraically closed field
such as $`\mathbb{C}`, by
{name (scope := "TauCeti.FieldTheory.IsAlgClosed.Units")}`TauCeti.IsAlgClosed.unitsIsRootableByNat`),
$`\iota` a nonempty finite index type and $`D \subseteq R^x` a subgroup. The group
$`G_D = \{A \in \operatorname{GL}_{\iota}(R) \mid \det A \in D\}` ({name}`TauCeti.detSubgroup`
applied to ι and $`D`) is a central extension
$`1 \to \mu_D \to G_D \to \operatorname{PGL}_{\iota}(R) \to 1` ({name}`TauCeti.detSubgroupExtension`
applied to ι and $`D`), where $`\mu_D` is the group of scalars $`\zeta` with
$`\zeta^{|\iota|} \in D` ({name}`TauCeti.detSubgroupKernel` applied to ι and $`D`). When $`R` is a
domain (such as $`\mathbb{C}`) and $`D` is finite, $`\mu_D` is finite and this is a finite central
isogeny onto $`\operatorname{PGL}_{\iota}(R)`.

For a group $`G` and a homomorphism $`q : G \to \operatorname{PGL}_{\iota}(R)`, the obstruction to
lifting $`q` to $`G \to G_D` is the class $`o_D(q) \in H^2(G, \mu_D)` (trivial action) of the
pullback of this extension along $`q` ({forward}`TauCeti.detLiftObstruction`, an instance of
{name}`GroupExtension.liftObstruction`). It vanishes exactly when $`q` lifts
({forward}`TauCeti.detLiftObstruction_eq_zero_iff`), and two lifts differ by multiplication by a
unique homomorphism $`G \to \mu_D`
({name}`TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`). The class is natural under
pullback: for $`f : G' \to G`, $`o_D(q \circ f)` is the image of $`o_D(q)` under the map
$`H^2(G, \mu_D) \to H^2(G', \mu_D)` induced by $`f` and the identity of $`\mu_D`
({forward}`TauCeti.detLiftObstruction_comp`). In rank one $`\operatorname{PGL}` is trivial and the
obstruction vanishes ({forward}`TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`).

## Main definitions

* {forward}`TauCeti.detLiftObstruction` applied to ι, $`D` and $`q`: the class $`o_D(q)`.

## Main results

* {forward}`TauCeti.detLiftObstruction_eq_zero_iff`: *$`o_D(q)` vanishes exactly when $`q` lifts to
  $`G_D`.*
* {forward}`TauCeti.detLiftObstruction_comp`: *naturality of $`o_D` under pullback.*
* {forward}`TauCeti.detLiftObstruction_eq_zero_of_card_eq_one`: in rank one $`o_D(q)` vanishes.

## References

* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

namespace TauCeti

open Matrix groupCohomology
open scoped MatrixGroups

attribute [local instance] trivialMulDistribMulAction

section Obstruction

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {R : Type} [CommRing R]
  [IsRootableBy Rˣ ℕ] (D : Subgroup Rˣ) {G : Type} [Group G] (q : G →* PGL(ι, R))

/-- *The obstruction $`o_D(q) \in H^2(G, \mu_D)`* to lifting
$`q : G \to \operatorname{PGL}_{\iota}(R)` to $`G \to G_D`: the class, for the trivial action of
{lean}`G` on $`\mu_D`, of the pullback of the central extension
{lean}`TauCeti.detSubgroupExtension ι D` along {lean}`q`. -/
noncomputable def detLiftObstruction : H2 (Rep.ofMulDistribMulAction G (detSubgroupKernel ι D)) :=
  (detSubgroupExtension ι D).liftObstruction (range_detSubgroupExtension_inl_le_center ι D) q

/-- {name}`TauCeti.detLiftObstruction` is the lifting obstruction of the extension
{lean}`TauCeti.detSubgroupExtension ι D`. -/
theorem detLiftObstruction_def :
    detLiftObstruction ι D q =
      (detSubgroupExtension ι D).liftObstruction (range_detSubgroupExtension_inl_le_center ι D) q :=
  (rfl)

/-- *$`o_D(q)` vanishes exactly when {lean}`q` lifts to a homomorphism $`G \to G_D`.* -/
theorem detLiftObstruction_eq_zero_iff :
    detLiftObstruction ι D q = 0 ↔
      ∃ ρ : G →* detSubgroup ι D, (detSubgroupToPGL ι D).comp ρ = q := by
  rw [detLiftObstruction_def, GroupExtension.liftObstruction_eq_zero_iff,
    detSubgroupExtension_rightHom]

/-- *Naturality of $`o_D` under pullback.* For {lean}`f : G' →* G`, the obstruction
$`o_D(q \circ f)` is the image of $`o_D(q)` under the map $`H^2(G, \mu_D) \to H^2(G', \mu_D)`
induced by {lean}`f` and the identity of $`\mu_D` ({name}`TauCeti.Rep.resOfMulDistribMulActionHom`).
-/
theorem detLiftObstruction_comp {G' : Type} [Group G'] (f : G' →* G) :
    detLiftObstruction ι D (q.comp f) =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f fun _ _ => rfl) 2
        (detLiftObstruction ι D q) :=
  (detSubgroupExtension ι D).liftObstruction_comp q f (range_detSubgroupExtension_inl_le_center ι D)

/-- *In rank one the obstruction vanishes.* -/
theorem detLiftObstruction_eq_zero_of_card_eq_one (h : Fintype.card ι = 1) :
    detLiftObstruction ι D q = 0 := by
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
  exact (detLiftObstruction_eq_zero_iff ι D q).2
    ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩

end Obstruction

end TauCeti
