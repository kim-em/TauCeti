/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.SpecialLinear
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{PSU}(2) \cong \operatorname{SO}(3)`, and $`\operatorname{PSL}(2, \mathbb{C})` is
homotopy equivalent to $`\operatorname{SO}(3)`

The double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)` ({name}`TauCeti.SU2.toSO3`) and
the map $`\operatorname{SU}(2) \to \operatorname{PSL}(2, \mathbb{C})`
({name}`Matrix.specialUnitaryGroup.toPSL`) have the same kernel $`\{1, -1\}`. So the projective
special unitary group $`\operatorname{PSU}(2)`, the image of $`\operatorname{SU}(2)` in
$`\operatorname{PSL}(2, \mathbb{C})`, is isomorphic as a topological group to the rotation group
$`\operatorname{SO}(3)` ({forward}`TauCeti.SU2.psuEquivSO3`): both are
$`\operatorname{SU}(2) / \{\pm 1\}`, by the compact-to-Hausdorff identifications
{name}`Matrix.specialUnitaryGroup.quotientKerToPSLContinuousMulEquiv` and
{name}`TauCeti.SU2.quotientKerToSO3`.

Combined with the polar deformation retraction of $`\operatorname{PSL}(2, \mathbb{C})` onto
$`\operatorname{PSU}(2)` ({name}`Matrix.ProjectiveSpecialLinearGroup.polarHomotopyEquiv`), this
shows that the group $`\operatorname{PSL}(2, \mathbb{C})` of Möbius transformations of the Riemann
sphere is homotopy equivalent to $`\operatorname{SO}(3)` ({forward}`TauCeti.pslHomotopyEquivSO3`).
The equivalence sends the class of $`g \in \operatorname{SL}(2, \mathbb{C})` to the rotation
{forward_lean (ns := TauCeti.SU2)}`toSO3 k` of the polar unitary factor $`k` of $`g`.

## Main definitions

* {forward}`TauCeti.SU2.psuEquivSO3`: the isomorphism of topological groups
  $`\operatorname{PSU}(2) \simeq_{\mathrm{t}*} \operatorname{SO}(3)`.
* {forward}`TauCeti.pslHomotopyEquivSO3`: the homotopy equivalence
  $`\operatorname{PSL}(2, \mathbb{C}) \simeq_{\mathrm{h}} \operatorname{SO}(3)`.

## References

* Brian C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Sections 1.3 and 2.5.
* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, Chapter 2.
-/

public section

noncomputable section

open Matrix Matrix.specialUnitaryGroup
open scoped ContinuousMap

namespace TauCeti

namespace SU2

/-- The maps $`\operatorname{SU}(2) \to \operatorname{PSL}(2, \mathbb{C})` and
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` have the same kernel $`\{1, -1\}`. -/
theorem ker_toPSL_eq_ker_toSO3 :
    (toPSL : SU2 →* ProjectiveSpecialLinearGroup (Fin 2) ℂ).ker = toSO3.ker := by
  ext g
  rw [mem_ker_toPSL_iff, MonoidHom.mem_ker, toSO3_eq_one_iff]

/-- Two elements of $`\operatorname{SU}(2)` have the same Möbius transformation exactly when they
have the same rotation, since both maps have kernel $`\{1, -1\}`. -/
theorem toPSL_eq_toPSL_iff {U V : SU2} : toPSL U = toPSL V ↔ toSO3 U = toSO3 V := by
  rw [MonoidHom.eq_iff, ker_toPSL_eq_ker_toSO3, MonoidHom.eq_iff]

/-- *$`\operatorname{PSU}(2) \cong \operatorname{SO}(3)`*: the projective special unitary group, the
image of $`\operatorname{SU}(2)` in $`\operatorname{PSL}(2, \mathbb{C})`, is isomorphic as a
topological group to the rotation group $`\operatorname{SO}(3)`, through the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`.
-/
def psuEquivSO3 : (toPSL : SU2 →* ProjectiveSpecialLinearGroup (Fin 2) ℂ).range ≃ₜ*
    specialOrthogonalGroup (Fin 3) ℝ :=
  quotientKerToPSLContinuousMulEquiv.symm.trans <|
    ((ContinuousMulEquiv.refl SU2).quotientCongr _ _ (by
        rw [ker_toPSL_eq_ker_toSO3]
        exact Subgroup.map_id _)).trans
    quotientKerToSO3

/-- The isomorphism $`\operatorname{PSU}(2) \simeq_{\mathrm{t}*} \operatorname{SO}(3)` sends the
class of $`g \in \operatorname{SU}(2)` to the rotation {lean}`toSO3 g`. -/
@[simp]
theorem psuEquivSO3_rangeRestrict (g : SU2) :
    psuEquivSO3 (toPSL.rangeRestrict g) = toSO3 g := by
  have h : quotientKerToPSLContinuousMulEquiv (g : SU2 ⧸ _) = toPSL.rangeRestrict g :=
    Subtype.ext (coe_quotientKerToPSLContinuousMulEquiv_mk g)
  simp [psuEquivSO3, ← h, quotientKerToSO3_mk]

end SU2

/-- *$`\operatorname{PSL}(2, \mathbb{C})` is homotopy equivalent to $`\operatorname{SO}(3)`*: the
group of Möbius transformations of the Riemann sphere deformation retracts onto its rotation
subgroup $`\operatorname{PSU}(2) \cong \operatorname{SO}(3)`. -/
def pslHomotopyEquivSO3 :
    ProjectiveSpecialLinearGroup (Fin 2) ℂ ≃ₕ specialOrthogonalGroup (Fin 3) ℝ :=
  (ProjectiveSpecialLinearGroup.polarHomotopyEquiv (Fin 2) ℂ).symm.trans
    SU2.psuEquivSO3.toHomeomorph.toHomotopyEquiv

/-- The homotopy equivalence
$`\operatorname{PSL}(2, \mathbb{C}) \simeq_{\mathrm{h}} \operatorname{SO}(3)` sends the class of
$`g \in \operatorname{SL}(2, \mathbb{C})` to the rotation of the polar unitary factor of {lean}`g`.
-/
@[simp]
theorem pslHomotopyEquivSO3_mk (g : SpecialLinearGroup (Fin 2) ℂ) :
    pslHomotopyEquivSO3 (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      SU2.toSO3 (SpecialLinearGroup.polarRetraction (Fin 2) ℂ g) := by
  simp [pslHomotopyEquivSO3]

/-- The homotopy inverse of
$`\operatorname{PSL}(2, \mathbb{C}) \simeq_{\mathrm{h}} \operatorname{SO}(3)` is the inverse of
$`\operatorname{PSU}(2) \simeq_{\mathrm{t}*} \operatorname{SO}(3)` followed by the inclusion
$`\operatorname{PSU}(2) \to \operatorname{PSL}(2, \mathbb{C})`. -/
@[simp]
theorem pslHomotopyEquivSO3_symm_apply (R : specialOrthogonalGroup (Fin 3) ℝ) :
    pslHomotopyEquivSO3.symm R =
      (SU2.psuEquivSO3.symm R : ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  simp [pslHomotopyEquivSO3, ← Homeomorph.symm_toHomotopyEquiv]

/-- The homotopy inverse of
$`\operatorname{PSL}(2, \mathbb{C}) \simeq_{\mathrm{h}} \operatorname{SO}(3)` sends the rotation
{forward_lean (ns := TauCeti.SU2)}`toSO3 k` of $`k \in \operatorname{SU}(2)` to the class of
{lean}`k`. -/
theorem pslHomotopyEquivSO3_symm_toSO3 (k : SU2) :
    pslHomotopyEquivSO3.symm (SU2.toSO3 k) = toPSL k := by
  rw [pslHomotopyEquivSO3_symm_apply, ← SU2.psuEquivSO3_rangeRestrict,
    ContinuousMulEquiv.symm_apply_apply, MonoidHom.coe_rangeRestrict]

end TauCeti
