/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.Matsumoto
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior Bloch group

Let $`A` be a commutative ring and write $`U(A) = \operatorname{Additive}(A^\times)`. The Bloch
boundary $`\partial : P(A) \to \operatorname{antisymSquare}(\mathbb{Z}, U(A))`,
$`[x] \mapsto x \land (1 - x)`, has the Bloch group $`B(A)` as its kernel. Following it by the
exterior projection
$`\operatorname{antisymSquare}(\mathbb{Z}, U(A)) \to \textstyle\bigwedge^2_{\mathbb{Z}} U(A)`, which
kills the diagonal classes $`a \land a`, gives a second boundary, whose kernel is the _exterior
Bloch group_ $`\tilde{B}(A)`. Over a field this is the group that Calegari, Garoufalidis and Zagier
call Suslin's Bloch group. It contains $`B(A)`, in general strictly: over $`\mathbb{F}_5` the symbol
$`[3]` lies in $`\tilde{B}(\mathbb{F}_5) = P(\mathbb{F}_5)` but not in $`B(\mathbb{F}_5)`. This and
further checks, over algebraically closed fields and over $`\mathbb{Q}`, are in
{module -checked}`TauCeti.Examples.RingTheory.BlochGroup.Exterior`.

The kernel of the exterior projection is the image of the injective diagonal map
$`A^\times/A^{\times 2} \to \operatorname{antisymSquare}(\mathbb{Z}, U(A))`, $`a \mapsto a \land a`,
where $`A^x/A^{x2}` is $`\operatorname{ElementaryTwoQuotient}(A^\times)`. So the boundary of
$`\xi \in \tilde{B}(A)` is $`a \land a` for a unique class $`a \in A^x/A^{x2}`, the _diagonal class_
of $`\xi`, and $`\xi \in B(A)` exactly when it vanishes. A class $`a` occurs exactly when
$`a \land a` is a boundary. Over a field $`F`, Matsumoto exactness of the Bloch boundary says that
this happens exactly when the symbol $`\{a, a\} = \{-1, a\}` vanishes in $`K_2(F)`. This gives the
exact sequence

$`0 \to B(F) \to \tilde{B}(F) \to F^\times/F^{\times 2} \to K_2(F)`, $`a \mapsto \{-1, a\}`,

and so $`\tilde{B}(F)/B(F)` is isomorphic to the group of classes $`a \in F^x/F^{x2}` with
$`\{-1, a\} = 0`. This is all of $`F^x/F^{x2}` for a finite field, whose $`K_2` vanishes, and it is
zero when every unit is a square, for instance over $`\mathbb{C}`.

## Main definitions

* {forward}`TauCeti.exteriorBlochGroup` of $`A`: the exterior Bloch group $`\tilde{B}(A)`, a
  subgroup of $`P(A)`.
* {forward}`TauCeti.exteriorBlochGroup.map`: the homomorphism induced by a ring homomorphism.
* {forward}`TauCeti.exteriorBlochGroup.diagClass` of $`A`: the diagonal class
  $`\tilde{B}(A) \to A^\times/A^{\times 2}`.
* {forward}`TauCeti.exteriorBlochGroup.quotientBlochGroupEquiv` of $`F`: the isomorphism from
  $`\tilde{B}(F)/B(F)` onto the kernel of $`F^x/F^{x2} \to K_2(F)`.

## Main results

* {forward}`TauCeti.mem_exteriorBlochGroup`: $`z \in \tilde{B}(A)` exactly when the exterior
  projection of $`\partial z` vanishes.
* {forward}`TauCeti.blochGroup_le_exteriorBlochGroup`: $`B(A) \le \tilde{B}(A)`.
* {forward}`TauCeti.map_mem_exteriorBlochGroup`: a ring homomorphism maps $`\tilde{B}(A)` into
  $`\tilde{B}(B)`.
* {forward}`TauCeti.exteriorBlochGroup.diagModTwo_diagClass`: the boundary of $`\xi` is the diagonal
  class of $`\operatorname{diagClass}(A, \xi)`.
* {forward}`TauCeti.exteriorBlochGroup.diagClass_map`: the diagonal class is natural in ring
  homomorphisms.
* {forward}`TauCeti.exteriorBlochGroup.exact_inclusion_diagClass`:
  $`0 \to B(A) \to \tilde{B}(A) \to A^\times/A^{\times 2}` is exact.
* {forward}`TauCeti.exteriorBlochGroup.mem_range_diagClass_iff`: $`a` is a diagonal class exactly
  when $`a \land a` is a boundary.
* {forward}`TauCeti.exteriorBlochGroup.exact_diagClass_negOneSymbol`:
  $`\tilde{B}(F) \to F^\times/F^{\times 2} \to K_2(F)` is exact.
* {forward}`TauCeti.exteriorBlochGroup.diagClass_surjective`: over a finite field every class in
  $`F^x/F^{x2}` is a diagonal class.
* {forward}`TauCeti.exteriorBlochGroup_eq_blochGroup`: $`\tilde{B}(A) = B(A)` when every unit of
  $`A` is a square.
* {forward}`TauCeti.exteriorBlochGroup_eq_top`: $`\tilde{B}(A) = P(A)` when the unit group of $`A`
  is cyclic, for instance when $`A` is a finite field.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, arXiv:1712.04887v3 (2021), Definition 2.1.
* C. Weibel, _The K-book: an introduction to algebraic K-theory_, Graduate Studies in
  Mathematics *145*, AMS, 2013, Chapter VI, opening of §5 and Definition 5.1.
-/

public section

open Additive

namespace TauCeti

open antisymSquare

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-! ### The exterior Bloch group -/

variable (A) in
/-- The _exterior Bloch group_ $`\tilde{B}(A)` of a commutative ring {lean}`A`: the kernel of the
composite
$`P(A) \to \operatorname{antisymSquare}(\mathbb{Z}, \operatorname{Additive}(A^\times)) \to \textstyle\bigwedge^2_{\mathbb{Z}} \operatorname{Additive}(A^\times)`
of the Bloch boundary with the exterior projection, which sends $`[x]` to $`x \land (1 - x)` in the
exterior square. Over a field it is the group that Calegari, Garoufalidis and Zagier call Suslin's
Bloch group. It contains the Bloch group $`B(A)`
({forward}`TauCeti.blochGroup_le_exteriorBlochGroup`), in general strictly.
-/
noncomputable def exteriorBlochGroup : AddSubgroup (preBloch A) :=
  ((toExterior ℤ (Additive Aˣ)).toAddMonoidHom.comp (preBloch.boundary A)).ker

/-- An element of the pre-Bloch group lies in the exterior Bloch group exactly when the exterior
projection of its boundary vanishes. -/
@[simp]
theorem mem_exteriorBlochGroup {z : preBloch A} :
    z ∈ exteriorBlochGroup A ↔ toExterior ℤ (Additive Aˣ) (preBloch.boundary A z) = 0 :=
  Iff.rfl

variable (A) in
/-- The Bloch group is contained in the exterior Bloch group. -/
theorem blochGroup_le_exteriorBlochGroup : blochGroup A ≤ exteriorBlochGroup A := fun z hz ↦ by
  rw [mem_exteriorBlochGroup, mem_blochGroup.1 hz, map_zero]

/-- The homomorphism of pre-Bloch groups induced by a ring homomorphism maps the exterior Bloch
group into the exterior Bloch group. -/
theorem map_mem_exteriorBlochGroup (f : A →+* B) {z : preBloch A}
    (hz : z ∈ exteriorBlochGroup A) : preBloch.map f z ∈ exteriorBlochGroup B := by
  rw [mem_exteriorBlochGroup] at hz ⊢
  rw [preBloch.boundary_map, toExterior_map, hz, map_zero]

namespace exteriorBlochGroup

/-- The homomorphism of exterior Bloch groups induced by a ring homomorphism {lean}`f : A →+* B`,
the restriction of {lean}`TauCeti.preBloch.map f`. -/
noncomputable def map (f : A →+* B) : exteriorBlochGroup A →+ exteriorBlochGroup B :=
  ((preBloch.map f).comp (exteriorBlochGroup A).subtype).codRestrict _ fun z ↦
    map_mem_exteriorBlochGroup f z.property

/-- The induced homomorphism of exterior Bloch groups is {lean}`TauCeti.preBloch.map f` on the
underlying elements. -/
@[simp]
theorem coe_map (f : A →+* B) (z : exteriorBlochGroup A) :
    (map f z : preBloch B) = preBloch.map f z :=
  (rfl)

/-- The identity ring homomorphism induces the identity of the exterior Bloch group. -/
@[simp]
theorem map_id : map (RingHom.id A) = AddMonoidHom.id (exteriorBlochGroup A) := by
  ext z
  simp

/-- The induced homomorphisms of exterior Bloch groups compose. -/
theorem map_comp (g : B →+* C) (f : A →+* B) : map (g.comp f) = (map g).comp (map f) := by
  ext z
  simp [preBloch.map_comp]

/-! ### The diagonal class -/

variable (A) in
/-- The _diagonal class_ $`\tilde{B}(A) \to A^\times/A^{\times 2}`. The boundary of an element
$`\xi` of the exterior Bloch group lies in the kernel of the exterior projection, which is the image
of the injective diagonal map
$`A^\times/A^{\times 2} \to \operatorname{antisymSquare}(\mathbb{Z}, \operatorname{Additive}(A^\times))`,
$`a \mapsto a \land a`; so $`\partial\xi = a \land a` for a unique class $`a`, and $`\xi` is sent to
$`a` ({forward}`TauCeti.exteriorBlochGroup.diagModTwo_diagClass`). Its kernel is the Bloch group
({forward}`TauCeti.exteriorBlochGroup.exact_inclusion_diagClass`). -/
noncomputable def diagClass : exteriorBlochGroup A →+ ElementaryTwoQuotient Aˣ :=
  (AddMonoidHom.ofInjective (diagModTwo_injective (A := Additive Aˣ))).symm.toAddMonoidHom.comp <|
    ((preBloch.boundary A).comp (exteriorBlochGroup A).subtype).codRestrict _ fun ξ ↦
      AddMonoidHom.mem_range.mpr <|
        (exact_diagModTwo_toExterior _).1 (mem_exteriorBlochGroup.mp ξ.property)

/-- The boundary of an element {lean}`ξ` of the exterior Bloch group is the diagonal class
$`a \land a` of its diagonal class $`a`. -/
@[simp]
theorem diagModTwo_diagClass (ξ : exteriorBlochGroup A) :
    diagModTwo (Additive Aˣ) (diagClass A ξ) = preBloch.boundary A ξ := by
  -- Unfold `diagClass` into the inverse of the range equivalence of `diagModTwo`, applied to the
  -- boundary of `ξ` restricted to that range.
  simp only [diagClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.apply_ofInjective_symm, AddMonoidHom.codRestrict_apply, AddSubgroup.coe_subtype]

/-- The diagonal class of {lean}`ξ` is {lean}`u` exactly when the boundary of {lean}`ξ` is the
diagonal class of {lean}`u`. -/
theorem diagClass_eq_iff {ξ : exteriorBlochGroup A} {u : ElementaryTwoQuotient Aˣ} :
    diagClass A ξ = u ↔ diagModTwo (Additive Aˣ) u = preBloch.boundary A ξ := by
  rw [← diagModTwo_diagClass, diagModTwo_injective.eq_iff, eq_comm]

/-- The diagonal class of {lean}`ξ` is the class of the unit {lean}`a` exactly when
$`\partial\xi = a \land a`. -/
theorem diagClass_eq_elementaryTwoQuotientMk_iff {ξ : exteriorBlochGroup A} {a : Aˣ} :
    diagClass A ξ = elementaryTwoQuotientMk a ↔
      preBloch.boundary A ξ = antisymSquare.mk ℤ _ (ofMul a) (ofMul a) := by
  rw [diagClass_eq_iff, diagModTwo_elementaryTwoQuotientMk, eq_comm]

/-- An element of the exterior Bloch group lies in the Bloch group exactly when its diagonal class
vanishes. -/
theorem diagClass_eq_zero_iff {ξ : exteriorBlochGroup A} :
    diagClass A ξ = 0 ↔ (ξ : preBloch A) ∈ blochGroup A := by
  rw [diagClass_eq_iff, map_zero, eq_comm, mem_blochGroup]

variable (A) in
/-- The kernel of the diagonal class is the Bloch group, as a subgroup of the exterior Bloch
group. -/
theorem ker_diagClass :
    (diagClass A).ker = (blochGroup A).addSubgroupOf (exteriorBlochGroup A) := by
  ext ξ
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, diagClass_eq_zero_iff]

/-- *Naturality of the diagonal class*: the diagonal class of the image of {lean}`ξ` under a ring
homomorphism {lean}`f : A →+* B` is the image of the diagonal class of {lean}`ξ` under the induced
map $`A^x/A^{x2} \to B^x/B^{x2}`. -/
@[simp]
theorem diagClass_map (f : A →+* B) (ξ : exteriorBlochGroup A) :
    diagClass B (map f ξ) =
      elementaryTwoQuotientMap (Units.map (f : A →* B)) (diagClass A ξ) := by
  rw [diagClass_eq_iff, coe_map, preBloch.boundary_map, ← diagModTwo_diagClass]
  obtain ⟨a, ha⟩ := elementaryTwoQuotientMk_surjective (diagClass A ξ)
  -- Both sides compute on `a` by `elementaryTwoQuotientMap_mk`,
  -- `diagModTwo_elementaryTwoQuotientMk` and `antisymSquare.map_mk`.
  rw [← ha]
  simp

variable (A) in
/-- *The Bloch group in the exterior Bloch group.* The sequence
$`0 \to B(A) \to \tilde{B}(A) \to A^\times/A^{\times 2}` is exact at $`\tilde{B}(A)`: an element of
the exterior Bloch group lies in the Bloch group exactly when its diagonal class vanishes. The
inclusion $`B(A) \to \tilde{B}(A)` is injective ({name}`AddSubgroup.inclusion_injective`). -/
theorem exact_inclusion_diagClass :
    Function.Exact (AddSubgroup.inclusion (blochGroup_le_exteriorBlochGroup A)) (diagClass A) :=
  fun ξ ↦ diagClass_eq_zero_iff.trans
    ⟨fun h ↦ ⟨⟨ξ, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩

/-- A class $`u \in A^x/A^{x2}` is the diagonal class of an element of the exterior Bloch group
exactly when its diagonal $`u \land u` is a boundary. -/
theorem mem_range_diagClass_iff {u : ElementaryTwoQuotient Aˣ} :
    u ∈ Set.range (diagClass A) ↔
      diagModTwo (Additive Aˣ) u ∈ Set.range (preBloch.boundary A) := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ ▸ (diagModTwo_diagClass ξ).symm⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  refine ⟨⟨z, ?_⟩, diagClass_eq_iff.2 hz.symm⟩
  rw [mem_exteriorBlochGroup, hz]
  exact (exact_diagModTwo_toExterior _).2 ⟨u, rfl⟩

end exteriorBlochGroup

/-! ### The exact sequence over a field -/

section Field

variable {F : Type*} [Field F]

namespace exteriorBlochGroup

variable (F) in
/-- *The exact sequence at $`F^x/F^{x2}`.* The sequence
$`\tilde{B}(F) \to F^\times/F^{\times 2} \to K_2(F)` is exact: a class $`a` is the diagonal class of
an element of the exterior Bloch group exactly when $`\{-1, a\} = 0`. This is Matsumoto exactness of
the Bloch boundary ({name}`TauCeti.preBloch.exact_boundary_toSymbolGroup`) at the diagonal classes.
-/
theorem exact_diagClass_negOneSymbol :
    Function.Exact (diagClass F) (SymbolGroup.negOneSymbol F) := fun u ↦ by
  rw [← toSymbolGroup_diagModTwo]
  exact (preBloch.exact_boundary_toSymbolGroup (diagModTwo _ u)).trans mem_range_diagClass_iff.symm

variable (F) in
/-- The image of the diagonal class is the kernel of $`F^x/F^{x2} \to K_2(F)`,
$`a \mapsto \{-1, a\}`. -/
theorem range_diagClass : (diagClass F).range = (SymbolGroup.negOneSymbol F).ker :=
  (exact_diagClass_negOneSymbol F).addMonoidHom_ker_eq.symm

variable (F) in
/-- *The exterior Bloch group modulo the Bloch group.* The diagonal class induces an isomorphism
from $`\tilde{B}(F)/B(F)` onto the group of classes $`a \in F^x/F^{x2}` with $`\{-1, a\} = 0` in
$`K_2(F)`. -/
noncomputable def quotientBlochGroupEquiv :
    exteriorBlochGroup F ⧸ (blochGroup F).addSubgroupOf (exteriorBlochGroup F) ≃+
      (SymbolGroup.negOneSymbol F).ker :=
  (QuotientAddGroup.liftEquiv _ (diagClass F).rangeRestrict_surjective
    (by rw [AddMonoidHom.ker_rangeRestrict, ker_diagClass])).trans
      (AddEquiv.addSubgroupCongr (range_diagClass F))

/-- The isomorphism $`\tilde{B}(F)/B(F) \simeq \ker(F^\times/F^{\times 2} \to K_2(F))` sends the
class of {lean}`ξ` to its diagonal class. -/
@[simp]
theorem coe_quotientBlochGroupEquiv_mk (ξ : exteriorBlochGroup F) :
    (quotientBlochGroupEquiv F (QuotientAddGroup.mk ξ) : ElementaryTwoQuotient Fˣ) =
      diagClass F ξ := by
  simp [quotientBlochGroupEquiv]

/-- Over a finite field every class in $`F^x/F^{x2}` is a diagonal class, since $`K_2` of a finite
field vanishes: so $`\tilde{B}(F)/B(F)` is isomorphic to $`F^x/F^{x2}`. -/
theorem diagClass_surjective [Finite F] : Function.Surjective (diagClass F) := fun _ ↦
  mem_range_diagClass_iff.2 (preBloch.boundary_surjective _)

end exteriorBlochGroup

end Field

/-! ### Unit groups of special form -/

/-- If every unit of {lean}`A` is a square, for instance if {lean}`A` is an algebraically closed
field such as $`\mathbb{C}`, the exterior Bloch group is the Bloch group: the kernel of the exterior
projection consists of the diagonal classes $`a \land a`, and $`a \land a` vanishes when $`a` is a
square ({name}`TauCeti.antisymSquare.mk_ofMul_self_eq_zero_iff`). -/
theorem exteriorBlochGroup_eq_blochGroup (h : ∀ u : Aˣ, IsSquare u) :
    exteriorBlochGroup A = blochGroup A := by
  refine le_antisymm (fun z hz ↦ ?_) (blochGroup_le_exteriorBlochGroup A)
  obtain ⟨a, ha⟩ := (toExterior_eq_zero_iff _).1 (mem_exteriorBlochGroup.1 hz)
  obtain ⟨u, rfl⟩ := ofMul.surjective a
  rw [mem_blochGroup, ← ha, diag_apply, mk_ofMul_self_eq_zero_iff]
  exact h u

/-- If the unit group of {lean}`A` is cyclic, for instance if {lean}`A` is a finite field, every
element of the pre-Bloch group lies in the exterior Bloch group, since the exterior square of a
cyclic group vanishes. -/
theorem exteriorBlochGroup_eq_top [IsCyclic Aˣ] : exteriorBlochGroup A = ⊤ :=
  eq_top_iff.2 fun z _ ↦ by
    rw [mem_exteriorBlochGroup, toExterior_eq_zero_of_isAddCyclic, LinearMap.zero_apply]

end TauCeti
