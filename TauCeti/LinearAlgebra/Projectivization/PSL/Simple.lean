/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Simplicity of the projective special linear groups

Let $`F` be a field and $`\iota` a finite type with at least two elements. The projective special
linear group
$`\operatorname{PSL} \iota F = \operatorname{SL} \iota F / Z(\operatorname{SL} \iota F)` acts
faithfully and primitively on the projective space $`\mathbb{P} F (\iota \to F)`. For a line $`p`,
the subgroup $`\operatorname{lineStab}(p)` of $`\operatorname{SL} \iota F` of matrices $`A` with
$`A v - v \in p` for every vector $`v` is commutative, and these subgroups are permuted by
conjugation exactly as the lines are permuted by $`\operatorname{SL} \iota F`. Every elementary
transvection $`x_{ij}(c)` lies in the subgroup of the coordinate line through $`e_i`, and
transvections generate $`\operatorname{SL} \iota F`, so their images form an Iwasawa structure on
the action of $`\operatorname{PSL} \iota F`. Iwasawa's criterion
{name}`MulAction.IwasawaStructure.isSimpleGroup` then shows that $`\operatorname{PSL} \iota F` is
simple as soon as it is perfect, which holds when $`\operatorname{SL} \iota F` is.

$`\operatorname{SL} \iota F` is perfect on at least three coordinates over every field, and on two
coordinates when $`F` has a nonzero element whose square is not one, in particular when $`F` has at
least four elements. This gives the simplicity of $`\operatorname{PSL}_n(F)` in all the classical
cases: every $`n \ge 3`, and $`n = 2` outside $`F = \mathbb{F}_2, \mathbb{F}_3`.

Mathlib proves the case of {lean}`Fin 2` coordinates
({name}`Matrix.ProjectiveSpecialLinearGroup.rank_two_simple`, with the Iwasawa structure
{name}`PSL2.Iwasawa`). Its commutativity and conjugation arguments apply verbatim to every
coordinate type and are reused here, while the generation step is the general generation of
$`\operatorname{SL} \iota F` by transvections.

## Main definitions

* {forward}`Matrix.ProjectiveSpecialLinearGroup.iwasawaStructure`: the Iwasawa structure of the
  action of $`\operatorname{PSL} \iota F` on $`\mathbb{P} F (\iota \to F)`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.iSup_lineStab_eq_top`: the subgroups
  $`\operatorname{lineStab}(p)` generate $`\operatorname{SL} \iota F`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_commutator_eq_top`:
  $`\operatorname{PSL} \iota F` is simple when $`\operatorname{SL} \iota F` is perfect.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card`:
  $`\operatorname{PSL} \iota F` is simple on at least three coordinates.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one` and
  {forward}`Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard`:
  $`\operatorname{PSL} \iota F` is simple on at least two coordinates over a field with a nonzero
  element whose square is not one, for example a field with at least four elements.

## References

* K. Iwasawa, _Über die Einfachheit der speziellen projektiven Gruppen_, Proc. Imp. Acad. Tokyo
  *17* (1941), 57–59.
* E. Artin, _Geometric Algebra_, Interscience (1957), Chapter IV, Theorem 4.10.
-/

public section

open MulAction

open scoped LinearAlgebra.Projectivization

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

namespace Matrix.SpecialLinearGroup

/-- *The subgroups $`\operatorname{lineStab}(p)` generate the special linear group.* Each
transvection $`x_{ij}(c)` lies in the subgroup of the coordinate line through $`e_i`, and
transvections generate $`\operatorname{SL} \iota F`. This extends Mathlib's
{name}`PSL.iSup_lineStab_eq_top` from {lean}`Fin 2` to every finite coordinate type. -/
theorem iSup_lineStab_eq_top :
    ⨆ p : ℙ F (ι → F), lineStab p.submodule = (⊤ : Subgroup (SpecialLinearGroup ι F)) := by
  apply le_antisymm le_top
  rw [← closure_range_toSpecialLinearGroup_eq_top_of_field (ι := ι) (K := F),
    Subgroup.closure_le]
  rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
  have hv : (Pi.single i (1 : F) : ι → F) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  refine Subgroup.mem_iSup_of_mem (Projectivization.mk F _ hv) ?_
  rw [Projectivization.submodule_mk, TransvectionStruct.toSpecialLinearGroup_mk]
  exact SL2Gen.transvection_mem_lineStab hij c

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The images in $`\operatorname{PSL} \iota F` of the subgroups $`\operatorname{lineStab}(p)`
generate $`\operatorname{PSL} \iota F`. -/
theorem iSup_iwasawaT_eq_top : iSup (PSL.iwasawaT (F := F) (ι := ι)) = ⊤ := by
  rw [← Subgroup.map_iSup, SpecialLinearGroup.iSup_lineStab_eq_top]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

/-- *The Iwasawa structure of $`\operatorname{PSL} \iota F` acting on {lean}`ℙ F (ι → F)`.* The
subgroup attached to a line $`p` is the image of $`\operatorname{lineStab}(p)`; these subgroups are
commutative, permuted by conjugation as the lines are permuted, and generate
$`\operatorname{PSL} \iota F`. This extends Mathlib's {name}`PSL2.Iwasawa` from {lean}`Fin 2` to
every finite coordinate type. -/
noncomputable def iwasawaStructure :
    IwasawaStructure (ProjectiveSpecialLinearGroup ι F) (ℙ F (ι → F)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (SpecialLinearGroup.lineStab (F := F) (ι := ι) p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact SpecialLinearGroup.lineStab_isMulCommutative_of_span p.rep
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    simp only [PSL.iwasawaT]
    rw [smul_proj_mk, PSL.smul_submodule, SpecialLinearGroup.lineStab_smul,
      PSL.iwasawaT_map_conj]
  is_generator := iSup_iwasawaT_eq_top

/-- The subgroup that {name}`iwasawaStructure` attaches to a line {lean}`p` is the image of
$`\operatorname{lineStab}(p)`. -/
@[simp]
theorem iwasawaStructure_T (p : ℙ F (ι → F)) : iwasawaStructure.T p = PSL.iwasawaT p :=
  (rfl)

/-- *Iwasawa's theorem for $`\operatorname{PSL}`.* On at least two coordinates, the projective
special linear group is simple as soon as the special linear group is perfect. -/
theorem isSimpleGroup_of_commutator_eq_top [Nontrivial ι]
    (h : commutator (SpecialLinearGroup ι F) = ⊤) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup ι F) :=
  have : Group.IsPerfect (SpecialLinearGroup ι F) := ⟨h⟩
  IwasawaStructure.isSimpleGroup Group.IsPerfect.commutator_eq_top iwasawaStructure
    inferInstance

/-- *$`\operatorname{PSL}_n(F)` is simple for $`n \ge 3`*, over every field. -/
theorem isSimpleGroup_of_three_le_card (h : 3 ≤ Fintype.card ι) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup ι F) :=
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  isSimpleGroup_of_commutator_eq_top (SpecialLinearGroup.commutator_eq_top_of_three_le_card h)

/-- *$`\operatorname{PSL}_n(F)` is simple for $`n \ge 2`* over a field with a nonzero element whose
square is not one. This extends Mathlib's
{name}`Matrix.ProjectiveSpecialLinearGroup.rank_two_simple'` from {lean}`Fin 2` to every finite
coordinate type with at least two elements. -/
theorem isSimpleGroup_of_sq_ne_one [Nontrivial ι] {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup ι F) :=
  isSimpleGroup_of_commutator_eq_top (SpecialLinearGroup.commutator_eq_top ha hasq)

/-- *$`\operatorname{PSL}_n(F)` is simple for $`n \ge 2`* over a field with at least four elements.
This extends Mathlib's {name}`Matrix.ProjectiveSpecialLinearGroup.rank_two_simple` from
{lean}`Fin 2` to every finite coordinate type with at least two elements. -/
theorem isSimpleGroup_of_four_le_natCard [Nontrivial ι] (hF : 4 ≤ Nat.card F) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup ι F) :=
  isSimpleGroup_of_commutator_eq_top (SpecialLinearGroup.commutator_eq_top_of_four_le_natCard hF)

end Matrix.ProjectiveSpecialLinearGroup
