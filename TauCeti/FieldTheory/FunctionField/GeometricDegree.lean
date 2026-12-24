/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.FieldTheory.IntermediateField.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The geometric degree of an extension of function fields

Let $`F' / k'` be a finite extension of an algebraic function field $`F / k`, so that $`k'` is the
constant field upstairs and $`k` the constant field downstairs. The two degrees $`[F' : F]` and
$`[k' : k]` are related through the *compositum* $`F \cdot k'`, formed inside $`F'`: the tower
$`F \subseteq F\cdot k' \subseteq F'` splits $`[F' : F]` as
$`[F\cdot k' : F] \cdot [F' : F\cdot k']`, and the second factor is the *geometric degree*
$`n(F'/F)`, the degree of the extension after the constants have been absorbed.

When $`F` and $`k'` are linearly disjoint over $`k` this reads $`[F' : F] = n(F'/F) \cdot [k' : k]`.
The hypothesis is carried here in the degree form $`[F\cdot k' : F] = [k' : k]`; that equality is
equivalent to linear disjointness when $`k' / k` is finite and $`k` sits in both $`F` and $`k'`
compatibly with the two routes into $`F'`, and without those provisos it can hold for want of
content, both sides being $`0`. In particular $`[k' : k]` divides $`[F' : F]`, which is what turns
the cross-multiplied degree identity
$`[k' : k] \cdot \operatorname{deg}(\operatorname{Con}(D)) = [F' : F] \cdot \operatorname{deg}(D)`
for the conorm into
$`\operatorname{deg}(\operatorname{Con}(D)) = n(F'/F) \cdot \operatorname{deg}(D)`.

Linear disjointness is not automatic; it is what an inseparable constant field extension can
destroy. It does hold whenever $`k' / k` is separable and $`k` is the exact constant field of $`F`;
that is {name}`TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn`, from which the degree
equality is derived here. Mathlib's predicate {name}`IntermediateField.LinearDisjoint` also supplies
the degree equality, through
{forward}`TauCeti.finrank_constantCompositum_eq_finrank_of_linearDisjoint`.

The name is justified by extending the constants: if $`k'` is relatively algebraically closed in
$`F'` and $`K / k'` is separable algebraic, for instance an algebraic closure of a perfect $`k'`,
then the degree of $`F' \cdot K` over $`F \cdot K` is again $`n(F'/F)`. Over a perfect $`k`, with
$`K` an algebraic closure of $`k`, this is Stichtenoth's splitting
$`[F' : F] = [F' \cdot K : F \cdot K] \cdot [k' : k]`.

## Main definitions

* {forward}`TauCeti.constantCompositum`: the compositum $`F \cdot k'` inside $`F'`.
* {forward}`TauCeti.geometricDegree`: the geometric degree $`n(F'/F) = [F' : F\cdot k']`.
* {forward}`TauCeti.constantCompositumAlgebra`: the $`k'`-algebra structure on $`F \cdot k'`, with
  the scalar towers {forward}`TauCeti.isScalarTower_constantCompositum` and
  {forward}`TauCeti.isScalarTower_base_constantCompositum`.

## Main results

* {forward}`TauCeti.constantCompositum_toSubfield_eq_adjoin_toSubfield`: adjoining constants to a
  field gives the same subfield as adjoining its image to the constants.
* {forward}`TauCeti.constantCompositum_adjoin_simple_toSubfield`: extending the constants of $`k(t)`
  gives $`K(t)` as a subfield of the ambient field.
* {forward}`TauCeti.constantCompositum_eq_top_iff`: an intermediate field into which $`k'` maps is
  generated over $`F` by the image of $`k'` exactly when it is the compositum $`F \cdot k'`.
* {forward}`TauCeti.constantCompositum_eq_top_iff_of_range_eq`: the compositum $`F \cdot k'` depends
  only on the image of $`F` in $`F'`.
* {forward}`TauCeti.constantCompositum_eq_top_of_eq_top`: if $`F' = F \cdot k'`, then
  $`F' = E \cdot k'` for every intermediate field $`E` of $`F' / F`.
* {forward}`TauCeti.constantCompositum_tower_eq_top`: if $`F' = F \cdot k'` and
  $`F'' = F' \cdot k''` in a compatible square of extensions, then $`F'' = F \cdot k''`.
* {forward}`TauCeti.constantCompositum_eq_top_iff_adjoin_range_eq_top`: $`F'` is the compositum
  $`F \cdot k'` exactly when the image of $`F` generates $`F'` over $`k'`.
* {forward}`TauCeti.algHom_ext_of_constantCompositum_eq_top`: algebra maps out of a compositum
  $`F' = F \cdot k'` over a $`k'`-algebra are determined by their values on $`F`.
* {forward}`TauCeti.constantCompositum_eq_top_of_span_eq_top`: $`F'` is the compositum $`F \cdot k'`
  when the image of $`F` spans $`F'` linearly over $`k'`.
* {forward}`TauCeti.finrank_constantCompositum_mul_geometricDegree`: the tower law
  $`[F\cdot k' : F] \cdot n(F'/F) = [F' : F]`.
* {forward}`TauCeti.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`:
  $`[F' : F] = n(F'/F) \cdot [k' : k]` when adjoining the constants to $`F` costs $`[k' : k]`, and
  {forward}`TauCeti.finrank_dvd_finrank_of_finrank_constantCompositum_eq` for the divisibility it
  contains.
* {forward}`TauCeti.geometricDegree_eq_finrank_of_constantCompositum_eq_bot`: the geometric degree
  is the whole degree as soon as the compositum is trivial, however that is established.
* {forward}`TauCeti.geometricDegree_eq_finrank`: the geometric degree is the whole degree when the
  constants of $`F'` already lie in $`F`.
* {forward}`TauCeti.geometricDegree_eq_one_iff`: the geometric degree is one exactly when $`F'` is
  the compositum $`F \cdot k'`.
* {forward}`TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable`: that degree equality
  holds for a separable constant field extension over an exact constant field.
* {name}`TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn` and
  {name}`TauCeti.linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn`: the stronger
  linear-disjointness and persistence-of-linear-independence statements from which that degree
  equality follows.
* {forward}`TauCeti.finrank_constantCompositum_eq_finrank_of_linearDisjoint`: it also follows from
  {name}`IntermediateField.LinearDisjoint`, under which $`F \cdot M' \le F \cdot M` forces
  $`M' \le M` for subextensions $`M`, $`M'` of $`k' / k`
  ({forward}`TauCeti.le_of_constantCompositum_le_of_linearDisjoint`).
* {forward}`TauCeti.geometricDegree_eq_relfinrank_adjoin`: the geometric degree is the degree
  $`[F' \cdot K : F \cdot K]` after a separable algebraic constant field extension $`K / k'`.
* {forward}`TauCeti.finrank_eq_relfinrank_adjoin_mul_finrank`:
  $`[F' : F] = [F' \cdot K : F \cdot K] \cdot [k' : k]` (Stichtenoth, Proposition 3.6.6).

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009, Section
  III.6: the degree form $`[F\cdot k' : F] = [k' : k]` extracted from Proposition 3.6.1(b) (whose
  own statement, the persistence over $`k'` of linear independence over $`k`, is
  {name}`TauCeti.linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn`) is
  {forward}`TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable`, the geometric degree
  $`[F' : F\cdot k']` is the factor appearing in Corollary 3.6.4, the splitting
  $`[F' : F] = n(F'/F) \cdot [k' : k]` is the companion of Proposition 3.6.6, and
  {forward}`TauCeti.finrank_eq_relfinrank_adjoin_mul_finrank` is Proposition 3.6.6 itself. Section
  III.1 (Corollary 3.1.14) is the cross-multiplied conorm identity this feeds, in
  {module -checked}`TauCeti.FieldTheory.FunctionField.Divisor.Conorm`.

-/

public section

open IntermediateField TauCeti.IntermediateField

namespace TauCeti

universe u u' v v'

variable {k : Type u} {F : Type v} {k' : Type u'} {F' : Type v'}
variable [Field F] [Field F']

section Compositum

variable [CommSemiring k'] [Algebra k' F'] [Algebra F F'] (F k' F')

/-- The *compositum* $`F \cdot k'` formed inside {lean}`F'`: the smallest intermediate field of
$`F' / F` containing the image of the commutative semiring {lean}`k'` under
{lean}`algebraMap k' F'`.

In the intended application {lean}`k'` is the constant field of the upper function field $`F' / k'`
and $`F / k` is the lower function field, so $`F \cdot k'` is {lean}`F` with the constants of
{lean}`F'` adjoined. -/
def constantCompositum : IntermediateField F F' :=
  IntermediateField.adjoin F (Set.range (algebraMap k' F'))

/-- The image of every element of {lean}`k'` lies in the compositum $`F \cdot k'`. -/
@[simp]
theorem algebraMap_mem_constantCompositum (c : k') :
    algebraMap k' F' c ∈ constantCompositum F k' F' :=
  IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩

/-
Proved by `(rfl)`, not `rfl`: the body of `constantCompositum` is not `@[expose]`d, so the equation
is definitional only inside this module, and downstream consumers need this lemma to connect the
compositum to `IntermediateField.adjoin`.
-/
/-- The defining equation of the compositum $`F \cdot k'`: it is {lean}`F` with the image of
{lean}`k'` in {lean}`F'` adjoined. -/
theorem constantCompositum_def :
    constantCompositum F k' F' = IntermediateField.adjoin F (Set.range (algebraMap k' F')) :=
  (rfl)

/-- The universal property of the compositum $`F \cdot k'`: it is the least intermediate field of
$`F' / F` containing the image of {lean}`k'`. -/
@[simp]
theorem constantCompositum_le_iff {K : IntermediateField F F'} :
    constantCompositum F k' F' ≤ K ↔ ∀ c : k', algebraMap k' F' c ∈ K := by
  simp [constantCompositum_def, IntermediateField.adjoin_le_iff, Set.range_subset_iff]

/-- *The compositum depends only on the image of the lower field*: if fields {lean}`E` and {lean}`F`
have the same image in {lean}`F'`, then $`E \cdot k'` and $`F \cdot k'` are the same subfield of
{lean}`F'`. -/
theorem constantCompositum_toSubfield_eq_of_range_eq {E : Type*} [Field E] [Algebra E F']
    (h : (algebraMap E F').range = (algebraMap F F').range) :
    (constantCompositum E k' F').toSubfield = (constantCompositum F k' F').toSubfield := by
  simp only [constantCompositum_def, adjoin_toSubfield, ← RingHom.coe_range, h]

/-- If fields {lean}`E` and {lean}`F` have the same image in {lean}`F'`, then $`F' = E \cdot k'`
exactly when $`F' = F \cdot k'`. -/
theorem constantCompositum_eq_top_iff_of_range_eq {E : Type*} [Field E] [Algebra E F']
    (h : (algebraMap E F').range = (algebraMap F F').range) :
    constantCompositum E k' F' = ⊤ ↔ constantCompositum F k' F' = ⊤ := by
  rw [← toSubfield_inj, ← toSubfield_inj, top_toSubfield, top_toSubfield,
    constantCompositum_toSubfield_eq_of_range_eq F k' F' h]

/-- *The compositum commutes with passing to an intermediate field*: if {lean}`k'` maps into an
intermediate field {lean}`E` of $`F' / F` compatibly with {lean}`F'`, the compositum $`F \cdot k'`
formed inside {lean}`E` is carried by the inclusion $`E \to F'` onto the compositum formed inside
{lean}`F'`. -/
theorem map_val_constantCompositum (E : IntermediateField F F') [Algebra k' E]
    [IsScalarTower k' E F'] :
    (constantCompositum F k' E).map E.val = constantCompositum F k' F' := by
  rw [constantCompositum_def, IntermediateField.adjoin_map, ← Set.range_comp,
    constantCompositum_def, IsScalarTower.algebraMap_eq k' E F']
  rfl

/-- *An intermediate field is generated by the image of {lean}`k'` exactly when it is
$`F \cdot k'`*: for an intermediate field {lean}`E` of $`F' / F` into which {lean}`k'` maps
compatibly with {lean}`F'`, the compositum $`F \cdot k'` formed inside {lean}`E` is all of {lean}`E`
if and only if {lean}`E` is the compositum $`F \cdot k'` formed inside {lean}`F'`. In particular
$`F \cdot k'` is itself the compositum of {lean}`F` and {lean}`k'`. -/
theorem constantCompositum_eq_top_iff (E : IntermediateField F F') [Algebra k' E]
    [IsScalarTower k' E F'] :
    constantCompositum F k' E = ⊤ ↔ constantCompositum F k' F' = E := by
  rw [← map_val_constantCompositum F k' F' E, ← (IntermediateField.map_injective E.val).eq_iff,
    ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]

/-- *Enlarging the lower field keeps the compositum everything*: if $`F' = F \cdot k'`, then
$`F' = E \cdot k'` for every intermediate field {lean}`E` of $`F' / F`, because $`E \cdot k'`
contains both {lean}`F` and the image of {lean}`k'`. -/
theorem constantCompositum_eq_top_of_eq_top (E : IntermediateField F F')
    (h : constantCompositum F k' F' = ⊤) : constantCompositum E k' F' = ⊤ := by
  have hle : constantCompositum F k' F' ≤ (constantCompositum E k' F').restrictScalars F :=
    (constantCompositum_le_iff F k' F').2 fun c ↦ algebraMap_mem_constantCompositum E k' F' c
  rw [h] at hle
  exact eq_top_iff.2 fun z _ ↦ hle IntermediateField.mem_top

variable {F k' F'} in
/-- *Transitivity of constant composita in a tower*: if $`F' = F \cdot k'` and $`F'' = F' \cdot k''`
in a compatible square of extensions, then $`F'' = F \cdot k''`. -/
theorem constantCompositum_tower_eq_top {k'' F'' : Type*} [CommSemiring k''] [Field F'']
    [Algebra k' k''] [Algebra k' F''] [Algebra k'' F''] [Algebra F F''] [Algebra F' F'']
    [IsScalarTower F F' F''] [IsScalarTower k' F' F''] [IsScalarTower k' k'' F'']
    (h₁ : constantCompositum F k' F' = ⊤) (h₂ : constantCompositum F' k'' F'' = ⊤) :
    constantCompositum F k'' F'' = ⊤ := by
  let M := constantCompositum F k'' F''
  have hF' : ∀ y : F', algebraMap F' F'' y ∈ M := by
    have hle : constantCompositum F k' F' ≤ M.comap (IsScalarTower.toAlgHom F F' F'') :=
      (constantCompositum_le_iff F k' F').mpr fun a ↦ by
        rw [IntermediateField.mem_comap, IsScalarTower.toAlgHom_apply,
          ← IsScalarTower.algebraMap_apply k' F' F'', IsScalarTower.algebraMap_apply k' k'' F'']
        exact algebraMap_mem_constantCompositum F k'' F'' (algebraMap k' k'' a)
    exact fun y ↦ hle (h₁ ▸ IntermediateField.mem_top)
  have hle₂ : constantCompositum F' k'' F'' ≤ M.toSubfield.toIntermediateField hF' :=
    (constantCompositum_le_iff F' k'' F'').mpr fun w ↦
      algebraMap_mem_constantCompositum F k'' F'' w
  rw [h₂] at hle₂
  exact eq_top_iff.mpr fun z _ ↦ hle₂ IntermediateField.mem_top

/-- *The compositum is everything when the image of {lean}`F` spans {lean}`F'` over {lean}`k'`*: if
the {lean}`k'`-linear span of the image of {lean}`F` is all of {lean}`F'`, then $`F' = F \cdot k'`,
because $`F \cdot k'` is closed under addition and multiplication and contains the images of both
{lean}`F` and {lean}`k'`. -/
theorem constantCompositum_eq_top_of_span_eq_top
    (h : Submodule.span k' (Set.range (algebraMap F F')) = ⊤) :
    constantCompositum F k' F' = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  have hy : y ∈ Submodule.span k' (Set.range (algebraMap F F')) := h ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    exact (constantCompositum F k' F').algebraMap_mem x
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul a _ _ hx =>
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_constantCompositum F k' F' a) hx

/-- The {lean}`k'`-algebra structure on the compositum $`F \cdot k'` formed inside {lean}`F'`,
through which {lean}`k'` maps into $`F \cdot k'`. It is not an instance: $`F \cdot k'` may carry
another {lean}`k'`-algebra structure, for instance one through {lean}`F` when {lean}`k'` is the
original constant field. -/
abbrev constantCompositumAlgebra : Algebra k' (constantCompositum F k' F') :=
  ((algebraMap k' F').codRestrict _ (algebraMap_mem_constantCompositum F k' F')).toAlgebra

/-- Through {name}`TauCeti.constantCompositumAlgebra`, the maps $`k' \to F \cdot k' \to F'` form a
scalar tower. -/
theorem isScalarTower_constantCompositum :
    letI := constantCompositumAlgebra F k' F'
    IsScalarTower k' (constantCompositum F k' F') F' :=
  letI := constantCompositumAlgebra F k' F'
  .of_algebraMap_eq fun _ ↦ rfl

/-- The *geometric degree* $`n(F'/F)`: the degree $`[F' : F\cdot k']` of {lean}`F'` over the
compositum $`F \cdot k'`, that is, what remains of $`F' / F` once the image of {lean}`k'` has been
adjoined to {lean}`F`.

In the intended application $`F' / k'` is a finite extension of the function field $`F / k` with
constant field {lean}`k'` upstairs, and $`n(F'/F)` is the degree of the extension after the
constants have been absorbed. Under linear disjointness of {lean}`F` and {lean}`k'` over $`k` it is
the quotient $`[F' : F] / [k' : k]`; see
{forward}`TauCeti.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`. It is
the factor $`[F' : F\cdot k']` by which the conorm multiplies degrees in Stichtenoth's Corollary
3.6.4. -/
noncomputable def geometricDegree : ℕ :=
  Module.finrank (constantCompositum F k' F') F'

/-
Proved by `(rfl)`, not `rfl`: the body of `geometricDegree` is not `@[expose]`d, so the equation is
definitional only inside this module, and downstream consumers need this lemma to pin the value.
-/
/-- The defining equation of the geometric degree: $`n(F'/F)` is the degree of {lean}`F'` over the
compositum $`F \cdot k'`. -/
theorem geometricDegree_def :
    geometricDegree F k' F' = Module.finrank (constantCompositum F k' F') F' :=
  (rfl)

/-- The tower law for the compositum: $`[F\cdot k' : F] \cdot n(F'/F) = [F' : F]`. -/
theorem finrank_constantCompositum_mul_geometricDegree :
    Module.finrank F (constantCompositum F k' F') * geometricDegree F k' F' =
      Module.finrank F F' := by
  rw [geometricDegree_def]
  exact Module.finrank_mul_finrank ..

/-- The geometric degree is positive if the extension over the constant compositum is finite. -/
theorem geometricDegree_pos [FiniteDimensional (constantCompositum F k' F') F'] :
    0 < geometricDegree F k' F' := by
  rw [geometricDegree_def]
  exact Module.finrank_pos

/-- *The geometric degree is the whole degree as soon as the compositum is trivial*, that is, when
adjoining the image of {lean}`k'` to {lean}`F` adds nothing. {forward}`geometricDegree_eq_finrank`
is the special case where {lean}`k'` maps to {lean}`F'` through {lean}`F`. -/
theorem geometricDegree_eq_finrank_of_constantCompositum_eq_bot
    (h : constantCompositum F k' F' = ⊥) :
    geometricDegree F k' F' = Module.finrank F F' := by
  rw [geometricDegree_def, h, IntermediateField.finrank_bot']

/-- *The geometric degree is one exactly when {lean}`F'` is the compositum $`F \cdot k'`*: nothing
is left after the image of {lean}`k'` has been adjoined. For a constant field extension the
compositum is all of {lean}`F'`; combined with the conorm degree formula
{name (scope := "TauCeti.FieldTheory.FunctionField.Divisor.Conorm")}`TauCeti.Divisor.degree_conorm`,
this makes the conorm preserve degrees. -/
@[simp]
theorem geometricDegree_eq_one_iff :
    geometricDegree F k' F' = 1 ↔ constantCompositum F k' F' = ⊤ := by
  rw [geometricDegree_def, IntermediateField.finrank_eq_one_iff_eq_top]

/-! ### When $`k'` maps to $`F'` through $`F` -/

section ConstantsInBase

variable [Algebra k' F] [IsScalarTower k' F F']

/-- *The compositum is {lean}`F` itself when {lean}`k'` maps to {lean}`F'` through {lean}`F`*, as
when the constants of {lean}`F'` already lie in {lean}`F`: there is nothing to adjoin. -/
@[simp]
theorem constantCompositum_eq_bot : constantCompositum F k' F' = ⊥ :=
  le_antisymm ((constantCompositum_le_iff F k' F').2 fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k' F F']
    exact IntermediateField.algebraMap_mem _ _) bot_le

/-- *The geometric degree is the whole degree* when {lean}`k'` maps to {lean}`F'` through {lean}`F`,
as when the constants of {lean}`F'` already lie in {lean}`F`: $`n(F'/F) = [F' : F]`. -/
@[simp]
theorem geometricDegree_eq_finrank : geometricDegree F k' F' = Module.finrank F F' :=
  geometricDegree_eq_finrank_of_constantCompositum_eq_bot F k' F'
    (constantCompositum_eq_bot F k' F')

end ConstantsInBase

end Compositum

/-- The compositum $`F \cdot k'` is the same subfield of {lean}`F'` whether it is formed by
adjoining {lean}`k'` to {lean}`F` or by adjoining the image of {lean}`F` to {lean}`k'`. -/
theorem constantCompositum_toSubfield_eq_adjoin_toSubfield (F k' F' : Type*) [Field F] [Field k']
    [Field F'] [Algebra F F'] [Algebra k' F'] :
    (constantCompositum F k' F').toSubfield =
      (IntermediateField.adjoin k' (Set.range (algebraMap F F'))).toSubfield := by
  rw [constantCompositum_def, IntermediateField.adjoin_toSubfield,
    IntermediateField.adjoin_toSubfield, Set.union_comm]

/-- The compositum $`F \cdot k'` is all of {lean}`F'` if and only if the image of {lean}`F`
generates {lean}`F'` over {lean}`k'`. -/
theorem constantCompositum_eq_top_iff_adjoin_range_eq_top (F k' F' : Type*) [Field F] [Field k']
    [Field F'] [Algebra F F'] [Algebra k' F'] :
    constantCompositum F k' F' = ⊤ ↔
      IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := by
  rw [← IntermediateField.toSubfield_inj, ← IntermediateField.toSubfield_inj,
    IntermediateField.top_toSubfield, IntermediateField.top_toSubfield,
    constantCompositum_toSubfield_eq_adjoin_toSubfield]

/-- *Maps out of a constant compositum are determined on the original field.* Algebra maps
{lean}`E' →ₐ[R] B` over an {lean}`L`-algebra {lean}`R` (for instance $`L(t)`) out of
$`E' = E \cdot L` are equal once they agree on {lean}`E`. -/
theorem algHom_ext_of_constantCompositum_eq_top {L E E' R B : Type*} [Field L] [Field E]
    [Field E'] [Algebra L E'] [Algebra E E'] [CommSemiring R] [Algebra L R] [Algebra R E']
    [IsScalarTower L R E'] [Semiring B] [Algebra R B]
    (hE : constantCompositum E L E' = ⊤) {φ₁ φ₂ : E' →ₐ[R] B}
    (h : ∀ x : E, φ₁ (algebraMap E E' x) = φ₂ (algebraMap E E' x)) : φ₁ = φ₂ :=
  -- Equip `B` with the `L`-algebra structure through `R`, so that both maps are `L`-linear.
  letI := Algebra.compHom B (algebraMap L R)
  haveI : IsScalarTower L R B := .of_algebraMap_eq' (Algebra.compHom_algebraMap_eq B _)
  AlgHom.restrictScalars_injective L <| IntermediateField.algHom_ext_of_adjoin_eq_top
    ((constantCompositum_eq_top_iff_adjoin_range_eq_top E L E').mp hE) <| by
      rintro _ ⟨x, rfl⟩
      exact h x

/-! ### The compositum of an intermediate field with the constants -/

section IntermediateFieldCompositum

open scoped IntermediateField

variable {K : Type*} [Field k] [Field K]
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F']

/-- For a simple parameter field $`k(t)`, extending constants gives exactly $`K(t)`
as a subfield of the ambient field. -/
theorem constantCompositum_adjoin_simple_toSubfield (x : F) :
    (constantCompositum k⟮x⟯ K F').toSubfield = K⟮algebraMap F F' x⟯.toSubfield := by
  rw [constantCompositum_toSubfield_eq_adjoin_toSubfield,
    IntermediateField.range_algebraMap_adjoin_simple, IntermediateField.adjoin_adjoin_right]

end IntermediateFieldCompositum

/-! ### Generators of the compositum -/

section GeneratedCompositum

variable [Field k] [Field k'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] (F k' F')

/-- If a set generates {lean}`k'` over {lean}`k`, its image generates the compositum over {lean}`F`.
-/
theorem constantCompositum_eq_adjoin_of_adjoin_eq_top (S : Set k')
    (hS : IntermediateField.adjoin k S = ⊤) :
    constantCompositum F k' F' =
      IntermediateField.adjoin F ((algebraMap k' F') '' S) := by
  have hrange : Set.range (algebraMap k' F') =
      (IntermediateField.adjoin k ((algebraMap k' F') '' S) : IntermediateField k F') := by
    rw [← IsScalarTower.toAlgHom_fieldRange k k' F', AlgHom.fieldRange_eq_map, ← hS,
      IntermediateField.adjoin_map, IsScalarTower.coe_toAlgHom']
  rw [constantCompositum_def, hrange, IntermediateField.adjoin_adjoin_right]

end GeneratedCompositum

/-! ### The constants of the compositum over the original constants -/

section ConstantCompositumAlgebra

variable [CommSemiring k] [CommSemiring k'] [Algebra k k'] [SMul k F] [Algebra k F']
variable [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
variable (k F k' F')

/-- Through {name}`TauCeti.constantCompositumAlgebra`, the maps $`k \to k' \to F \cdot k'` form a
scalar tower. -/
theorem isScalarTower_base_constantCompositum :
    letI := constantCompositumAlgebra F k' F'
    IsScalarTower k k' (constantCompositum F k' F') :=
  letI := constantCompositumAlgebra F k' F'
  .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply k k' F' c)

end ConstantCompositumAlgebra

/-! ### The degree of $`F' / F` when $`[F\cdot k' : F]` is known -/

section DegreeForm

variable [Semiring k] [CommSemiring k'] [Module k k'] [Algebra k' F'] [Algebra F F'] (F k' F')

/-- *The degree of $`F' / F` in terms of the geometric degree*: for any {lean}`k`-module structure
on {lean}`k'`, if $`[F\cdot k' : F]` equals {lean}`Module.finrank k k'`, then
$`[F' : F] = n(F'/F) \cdot \operatorname{finrank}_k(k')`.

When $`k' / k` is a field extension compatible with $`k \subseteq F` inside {lean}`F'`, the
hypothesis {lean}`h` is the degree form $`[F\cdot k' : F] = [k' : k]` of the linear-disjointness
condition on {lean}`F` and {lean}`k'` over {lean}`k`. It is then supplied by
{forward}`TauCeti.finrank_constantCompositum_eq_finrank_of_linearDisjoint` from
{name}`IntermediateField.LinearDisjoint`, and by
{forward}`TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable` for a separable constant
field extension over an exact constant field; it can fail for an inseparable $`k' / k`.

This is the companion of Stichtenoth's Proposition 3.6.6, which splits $`[F' : F]` the same way. -/
theorem finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') :
    Module.finrank F F' = geometricDegree F k' F' * Module.finrank k k' := by
  rw [← finrank_constantCompositum_mul_geometricDegree F k' F', h, mul_comm]

/-- *{lean}`Module.finrank k k'` divides $`[F' : F]`* when it equals $`[F\cdot k' : F]`, with the
geometric degree as quotient. For a constant field extension $`k' / k` compatible with
$`k \subseteq F`, the hypothesis is the degree form of linear disjointness (see
{name}`TauCeti.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`), and the
conclusion says $`[k' : k]` divides $`[F' : F]`. -/
theorem finrank_dvd_finrank_of_finrank_constantCompositum_eq
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') :
    Module.finrank k k' ∣ Module.finrank F F' :=
  ⟨geometricDegree F k' F', by
    rw [finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq F k' F' h,
      mul_comm]⟩

end DegreeForm

/-! ### Linear disjointness from the constant field -/

section LinearDisjoint

variable [Field k] [Field k'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] (F k' F')

/-- *Mathlib's linear disjointness implies the degree hypothesis*: if the constants of {lean}`F'`
and the lower function field {lean}`F` are linearly disjoint over {lean}`k` in the sense of
{name}`IntermediateField.LinearDisjoint`, then adjoining the constants to {lean}`F` costs exactly
$`[k' : k]` (both sides are $`0` when $`k' / k` is infinite).

This is the bridge from Mathlib's predicate to the degree form $`[F\cdot k' : F] = [k' : k]` in
which the hypothesis is carried by
{name}`TauCeti.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`,
{name}`TauCeti.finrank_dvd_finrank_of_finrank_constantCompositum_eq` and
{name (scope := "TauCeti.FieldTheory.FunctionField.Divisor.Conorm")}`TauCeti.Divisor.degree_conorm`.
-/
theorem finrank_constantCompositum_eq_finrank_of_linearDisjoint
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F) :
    Module.finrank F (constantCompositum F k' F') = Module.finrank k k' := by
  have e := (IsScalarTower.toAlgHom k k' F').equivFieldRange
  by_cases hk : Algebra.IsAlgebraic k k'
  · have halg : Algebra.IsAlgebraic k (IsScalarTower.toAlgHom k k' F').fieldRange :=
      e.isAlgebraic
    have hrank := H.adjoin_rank_eq_rank_left_of_isAlgebraic (.inl halg)
    rw [constantCompositum_def, ← IsScalarTower.toAlgHom_fieldRange k k' F',
      e.toLinearEquiv.finrank_eq]
    exact congrArg Cardinal.toNat hrank
  · have hk' : ¬ Module.Finite k k' := fun _ ↦ hk (Algebra.IsAlgebraic.of_finite k k')
    rw [Module.finrank_of_not_finite hk', Module.finrank_of_not_finite]
    intro hfin
    have h2 : Module.rank k (IsScalarTower.toAlgHom k k' F').fieldRange ≤
        Module.rank F (constantCompositum F k' F') := H.rank_left_le_adjoin_rank
    have := Module.rank_lt_aleph0_iff.mp (h2.trans_lt (Module.rank_lt_aleph0_iff.mpr hfin))
    exact hk' (Module.Finite.equiv e.symm.toLinearEquiv)

variable {F k' F'} in
/-- Under linear disjointness, a constant $`c \in k'` lies in the compositum $`F \cdot M` of a
subextension {lean}`M` of $`k' / k` exactly when it lies in {lean}`M`. -/
@[simp]
theorem algebraMap_mem_constantCompositum_iff_of_linearDisjoint
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    {M : IntermediateField k k'} {m : k'} :
    algebraMap k' F' m ∈ constantCompositum F M F' ↔ m ∈ M := by
  refine ⟨fun hmF ↦ by_contra fun hmM ↦ ?_,
    fun hm ↦ algebraMap_mem_constantCompositum F M F' ⟨m, hm⟩⟩
  -- `1` and `m` are independent over `M`, hence over `F · M`, which contains `m`.
  have h1m : LinearIndependent M ![(1 : k'), m] :=
    (LinearIndependent.pair_iff' one_ne_zero).2 fun a ha ↦ hmM (by
      rw [← ha, Algebra.smul_def, mul_one]
      exact a.property)
  have hli := H.symm'.linearIndependent_adjoin_algebraMap_comp M h1m
  -- The image of the pair `![1, m]` under `algebraMap k' F'`, computed entrywise.
  have hvec : algebraMap k' F' ∘ ![(1 : k'), m] = ![1, algebraMap k' F' m] := by
    ext i
    fin_cases i <;> simp
  rw [hvec, ← constantCompositum_def] at hli
  exact (LinearIndependent.pair_iff' one_ne_zero).1 hli ⟨_, hmF⟩ (by
    rw [Algebra.smul_def, mul_one]
    rfl)

variable {F k' F'} in
/-- Under linear disjointness, $`F \cdot M' \le F \cdot M` forces $`M' \le M` for subextensions
{lean}`M`, {lean}`M'` of $`k' / k`. -/
theorem le_of_constantCompositum_le_of_linearDisjoint
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    {M M' : IntermediateField k k'}
    (hle : constantCompositum F M' F' ≤ constantCompositum F M F') : M' ≤ M := fun m hm ↦
  (algebraMap_mem_constantCompositum_iff_of_linearDisjoint H).1
    (hle (algebraMap_mem_constantCompositum F M' F' ⟨m, hm⟩))

/-- *Adjoining a separable constant field extension to the lower function field preserves finrank*,
provided the constant field downstairs is exact: $`[F\cdot k' : F] = [k' : k]`, which for finite
$`k' / k` is the degree form of linear disjointness of {lean}`F` and {lean}`k'` over {lean}`k`.

This is the degree consequence of Stichtenoth's Proposition 3.6.1(b); that proposition's own
statement — the persistence over {lean}`k'` of linear independence over {lean}`k` — is
{name}`TauCeti.linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn`.

The statement is over the full compatible tower: {lean}`k` embeds in {lean}`F` and in {lean}`k'`,
and the two routes $`k \to F \to F'` and $`k \to k' \to F'` agree. -/
theorem finrank_constantCompositum_eq_finrank_of_isSeparable (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsSeparable k k'] :
    Module.finrank F (constantCompositum F k' F') = Module.finrank k k' :=
  finrank_constantCompositum_eq_finrank_of_linearDisjoint F k' F'
    (linearDisjoint_fieldRange_of_isIntegrallyClosedIn hex)

end LinearDisjoint

/-! ### The geometric degree after extending the constants -/

section ConstantExtension

variable [Field k'] [Algebra k' F'] [Algebra F F'] (F k' F')
variable {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra F' Ω] [IsScalarTower F F' Ω]
variable [Algebra k' Ω] [IsScalarTower k' F' Ω]

/-- *The geometric degree survives a separable constant field extension.* Let {lean}`k'` be
relatively algebraically closed in {lean}`F'`, and let {lean}`K` be a separable algebraic extension
of {lean}`k'` inside a common overfield {lean}`Ω` of {lean}`F'` and {lean}`K`. Then the degree of
$`F' \cdot K` over $`F \cdot K` is the geometric degree $`n(F'/F) = [F' : F\cdot k']`.

For a perfect {lean}`k'` the field {lean}`K` can be an algebraic closure of {lean}`k'`, and the
geometric degree is the degree $`[F' \cdot K : F \cdot K]` of the extension of function fields over
the algebraically closed constant field {lean}`K`. -/
theorem geometricDegree_eq_relfinrank_adjoin (hex' : IsIntegrallyClosedIn k' F')
    (K : IntermediateField k' Ω) [Algebra.IsSeparable k' K] :
    geometricDegree F k' F' = IntermediateField.relfinrank (adjoin F (K : Set Ω))
      ((adjoin F' (K : Set Ω)).restrictScalars F) := by
  let fF : F' →ₐ[F] Ω := IsScalarTower.toAlgHom F F' Ω
  let fk : F' →ₐ[k'] Ω := IsScalarTower.toAlgHom k' F' Ω
  -- the images of `F'` and of `F · k'` in `Ω`, as intermediate fields over `k'`
  let B : IntermediateField k' Ω := fk.fieldRange
  let C : IntermediateField k' Ω := adjoin k' (Set.range (algebraMap F Ω))
  have hCB : C ≤ B := adjoin_le_iff.2 <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F F' x, (IsScalarTower.algebraMap_apply F F' Ω x).symm⟩
  have hld : K.LinearDisjoint B := by
    have h := linearDisjoint_fieldRange_of_isIntegrallyClosedIn (k' := K) (E := Ω) hex'
    have hKr : (IsScalarTower.toAlgHom k' K Ω).fieldRange = K := by
      ext x
      simp
    rw [hKr] at h
    rw [linearDisjoint_iff] at h
    rw [linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra]
    exact h
  -- both relative degrees only depend on the underlying subfields of `Ω`
  have hKS : ∀ S : Set Ω, Subfield.closure (S ∪ K) = K.toSubfield ⊔ Subfield.closure S := by
    intro S
    rw [Set.union_comm, Subfield.closure_union, ← coe_toSubfield, Subfield.closure_eq]
  have hk' : Subfield.closure (Set.range (algebraMap k' Ω)) ≤ K.toSubfield :=
    Subfield.closure_le.2 fun _ ⟨c, hc⟩ ↦ hc ▸ K.algebraMap_mem c
  have hFK : (adjoin F (K : Set Ω)).toSubfield = (K ⊔ C).toSubfield := by
    simp [C, adjoin_toSubfield, sup_toSubfield, hKS, Subfield.closure_union, ← sup_assoc, hk']
  have hF'K : ((adjoin F' (K : Set Ω)).restrictScalars F).toSubfield = (K ⊔ B).toSubfield := by
    simp [B, fk, adjoin_toSubfield, sup_toSubfield, hKS, ← RingHom.coe_fieldRange]
  have hE : ((constantCompositum F k' F').map fF).toSubfield = C.toSubfield := by
    simp [C, fF, constantCompositum_def, adjoin_map, adjoin_toSubfield, Set.union_comm,
      ← Set.range_comp, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  have htop : ((⊤ : IntermediateField F F').map fF).toSubfield = B.toSubfield := by
    simp [B, fF, fk, ← AlgHom.fieldRange_eq_map]
  rw [geometricDegree_def, ← relfinrank_top_right, ← relfinrank_map_map _ _ fF,
    relfinrank_eq_relfinrank_of_toSubfield_eq hE htop,
    ← K.relfinrank_sup_sup_eq_relfinrank_of_linearDisjoint B C hCB hld]
  exact relfinrank_eq_relfinrank_of_toSubfield_eq hFK.symm hF'K.symm

variable [Field k] [Algebra k k'] [Algebra k F] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- *The degree of an extension of function fields splits into a geometric and a constant
part* (Stichtenoth, Proposition 3.6.6): $`[F' : F] = [F' \cdot K : F \cdot K] \cdot [k' : k]`.

Here {lean}`k` is relatively algebraically closed in {lean}`F`, {lean}`k'` is relatively
algebraically closed in {lean}`F'`, $`k' / k` is separable, and {lean}`K` is a separable algebraic
extension of {lean}`k'` inside a common overfield {lean}`Ω`. Stichtenoth takes {lean}`k` perfect and
{lean}`K` an algebraic closure of {lean}`k`; over a perfect {lean}`k'` the relative algebraic
closure {lean}`algebraicClosure k' Ω` is such a {lean}`K`. -/
theorem finrank_eq_relfinrank_adjoin_mul_finrank (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsSeparable k k'] (hex' : IsIntegrallyClosedIn k' F') (K : IntermediateField k' Ω)
    [Algebra.IsSeparable k' K] :
    Module.finrank F F' = IntermediateField.relfinrank (adjoin F (K : Set Ω))
      ((adjoin F' (K : Set Ω)).restrictScalars F) * Module.finrank k k' := by
  rw [← geometricDegree_eq_relfinrank_adjoin F k' F' hex' K]
  exact finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq F k' F'
    (finrank_constantCompositum_eq_finrank_of_isSeparable F k' F' hex)

end ConstantExtension

end TauCeti
