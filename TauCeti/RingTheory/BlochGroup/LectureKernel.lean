/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The full-tensor lecture kernel

Let $`A` be a commutative ring, $`A_0(A)` the free abelian group on its exceptional units (over a
field $`F`, on $`F \setminus \{0, 1\}`), and
$`T(A) = \operatorname{Additive}(A^\times) \otimes_{\mathbb{Z}} \operatorname{Additive}(A^\times)`
the full tensor square of its unit group. The _lecture boundary_ $`\lambda : A_0(A) \to T(A)` sends
the generator $`[x]` to $`(1 - x) \otimes x` ({forward}`TauCeti.lectureBoundary`), and the
_full-tensor lecture kernel_ $`B_{\mathrm{raw}}(A) \subseteq A_0(A)` is its kernel
({forward}`TauCeti.lectureKernel`), whose elements we call lecture cycles. No five-term relation is
imposed and the target is the full tensor square; the name refers to this convention of Bloch's
lectures. The group differs from the Bloch group $`B(A) \subseteq P(A)`, the kernel of the boundary
$`\partial : P(A) \to \operatorname{antisymSquare}(\mathbb{Z}, \operatorname{Additive}(A^\times))`
into the antisymmetric tensor cokernel.

The two are compared through the quotient map $`q : A_0(A) \to P(A)` of the reduced presentation
({name}`TauCeti.preBloch.reducedMk`), whose kernel is the subgroup $`R_5` of five-term relations.
Write $`\pi : T(A) \to \operatorname{antisymSquare}(\mathbb{Z}, \operatorname{Additive}(A^\times))`
for the quotient map. Then $`\partial \circ q = -\pi \circ \lambda`
({forward}`TauCeti.preBloch.boundary_reducedMk`), since
$`\pi((1 - x) \otimes x) = (1 - x) \land x = -(x \land (1 - x))`. So $`q` maps
$`B_{\mathrm{raw}}(A)` into $`B(A)`, which gives $`\mu : B_{\mathrm{raw}}(A) \to B(A)`
({forward}`TauCeti.lectureKernel.toBlochGroup`). A lecture cycle maps to zero exactly when it lies
in $`R_5`, so the kernel of $`\mu` is $`K_{\mathrm{raw}} = R_5 \cap B_{\mathrm{raw}}(A)`
({forward}`TauCeti.lectureKernel.relations`, {forward}`TauCeti.lectureKernel.ker_toBlochGroup`), and
$`\mu` induces an injection $`B_{\mathrm{raw}}(A)/K_{\mathrm{raw}} \to B(A)` with the same image
({forward}`TauCeti.lectureKernel.quotientToBlochGroup`).

The relations $`R_5` need not lie in $`B_{\mathrm{raw}}(A)`, so $`\lambda` does not factor through
$`P(A)`: over $`\mathbb{F}_5` the five-term element of the pair $`(2, 3)` is $`[4]`, and
$`\lambda[4] = 2 \otimes 4` has order two. This and further checks, over $`\mathbb{F}_2`,
$`\mathbb{F}_3` and $`\mathbb{Q}`, are in
{module -checked}`TauCeti.Examples.RingTheory.BlochGroup.LectureKernel`.

## Main definitions

* {forward}`TauCeti.lectureBoundary` of $`A`: the lecture boundary $`\lambda`,
  $`[x] \mapsto (1 - x) \otimes x`.
* {forward}`TauCeti.lectureKernel` of $`A`: the full-tensor lecture kernel $`B_{\mathrm{raw}}(A)`,
  the kernel of $`\lambda` ({forward}`TauCeti.lectureKernel_def`).
* {forward}`TauCeti.lectureKernel.map` along $`f`: the map of lecture kernels induced by a ring
  homomorphism.
* {forward}`TauCeti.lectureKernel.toBlochGroup` of $`A`: the map
  $`\mu : B_{\mathrm{raw}}(A) \to B(A)` induced by $`q`.
* {forward}`TauCeti.lectureKernel.relations` of $`A`: the subgroup
  $`K_{\mathrm{raw}} = R_5 \cap B_{\mathrm{raw}}(A)` of $`B_{\mathrm{raw}}(A)`, the preimage of
  $`R_5` under the inclusion ({forward}`TauCeti.lectureKernel.relations_def`).
* {forward}`TauCeti.lectureKernel.quotientToBlochGroup` of $`A`: the injection
  $`B_{\mathrm{raw}}(A)/K_{\mathrm{raw}} \to B(A)`.

## Main results

* {forward}`TauCeti.lectureBoundary_preBlochReducedRawSymbol_coe`: $`\lambda[u] = v \otimes u` for
  units with $`u + v = 1`.
* {forward}`TauCeti.lectureBoundary_comp_preBlochReducedMap`: $`\lambda` commutes with the maps
  induced by a ring homomorphism.
* {forward}`TauCeti.preBloch.boundary_reducedMk`,
  {forward}`TauCeti.preBloch.boundary_comp_reducedMk`: $`\partial \circ q = -\pi \circ \lambda`.
* {forward}`TauCeti.lectureKernel.toBlochGroup_eq_zero_iff`,
  {forward}`TauCeti.lectureKernel.ker_toBlochGroup`: a lecture cycle maps to zero in $`B(A)` exactly
  when it lies in $`R_5`.
* {forward}`TauCeti.lectureKernel.toBlochGroup_map`: $`\mu` commutes with the maps induced by a ring
  homomorphism.
* {forward}`TauCeti.lectureKernel.quotientToBlochGroup_comp_mk'`: the induced map composed with the
  quotient map is $`\mu`.
* {forward}`TauCeti.lectureKernel.quotientToBlochGroup_injective`,
  {forward}`TauCeti.lectureKernel.range_quotientToBlochGroup`,
  {forward}`TauCeti.lectureKernel.eq_quotientToBlochGroup`: the induced map is injective, has the
  image of $`\mu`, and is the only map through which $`\mu` factors.

## References

* C. Weibel, _The K-book: an introduction to algebraic K-theory_, Graduate Studies in
  Mathematics *145*, AMS, 2013, Chapter VI, §5.
* S. Bloch, _Higher regulators, algebraic K-theory, and zeta functions of elliptic curves_, CRM
  Monograph Series *11*, AMS, 2000, Lecture 6, for the name of the convention.
-/

public section

open Additive TensorProduct

namespace TauCeti

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-! ### The lecture boundary -/

variable (A) in
/-- The _lecture boundary_
$`\lambda : \mathbb{Z}[\text{exceptional units of } A] \to \operatorname{Additive}(A^\times) \otimes_{\mathbb{Z}} \operatorname{Additive}(A^\times)`
of a commutative ring {lean}`A`, sending the generator $`[x]` of an exceptional unit $`x` to
$`(1 - x) \otimes x` ({forward}`TauCeti.lectureBoundary_of`,
{forward}`TauCeti.lectureBoundary_preBlochReducedRawSymbol_coe`). Its source carries no five-term
relation, and its target is the full tensor square of the unit group. -/
noncomputable def lectureBoundary :
    FreeAddCommGroup (exceptionalUnits A) →+ Additive Aˣ ⊗[ℤ] Additive Aˣ :=
  FreeAddCommGroup.lift fun w =>
    ofMul (mem_exceptionalUnits.1 w.property).2.unit ⊗ₜ
      ofMul (mem_exceptionalUnits.1 w.property).1.unit

/-- The lecture boundary of the generator $`[w]` of an exceptional unit {lean}`w` is
$`(1 - w) \otimes w`, with the units $`1 - w` and {lean}`w` that {lean}`w.property` provides. -/
@[simp]
theorem lectureBoundary_of (w : exceptionalUnits A) :
    lectureBoundary A (FreeAddCommGroup.of w) =
      ofMul (mem_exceptionalUnits.1 w.property).2.unit ⊗ₜ
        ofMul (mem_exceptionalUnits.1 w.property).1.unit := by
  rw [lectureBoundary, FreeAddCommGroup.lift_apply_of]

/-- The lecture boundary of the generator of a unit {lean}`u` whose complement $`1 - u` is the unit
{lean}`v` is $`v \otimes u`. -/
theorem lectureBoundary_preBlochReducedRawSymbol_coe {u v : Aˣ} (huv : (u : A) + v = 1) :
    lectureBoundary A (preBlochReducedRawSymbol (u : A)) = ofMul v ⊗ₜ ofMul u := by
  have hv : 1 - (u : A) = v := (eq_sub_of_add_eq' huv).symm
  have hu : (u : A) ∈ exceptionalUnits A := mem_exceptionalUnits.2 ⟨u.isUnit, hv ▸ v.isUnit⟩
  rw [preBlochReducedRawSymbol_of_mem hu, lectureBoundary_of]
  congr 3
  · exact Units.ext (by rw [IsUnit.unit_spec, hv])
  · exact Units.ext (IsUnit.unit_spec _)

/-- Over a field, the lecture boundary of the generator of {lean}`x ∉ ({0, 1} : Set F)` is
$`(1 - x) \otimes x`. -/
theorem lectureBoundary_preBlochReducedRawSymbol_mk0 {F : Type*} [Field F] {x : F} (hx : x ≠ 0)
    (hx1 : 1 - x ≠ 0) :
    lectureBoundary F (preBlochReducedRawSymbol x) =
      ofMul (Units.mk0 (1 - x) hx1) ⊗ₜ ofMul (Units.mk0 x hx) :=
  lectureBoundary_preBlochReducedRawSymbol_coe (u := Units.mk0 x hx) (by simp)

/-- The lecture boundary commutes with the maps induced by a ring homomorphism {lean}`f : A →+* B`,
on the free abelian groups on the exceptional units and on the tensor squares of the unit groups. -/
theorem lectureBoundary_comp_preBlochReducedMap (f : A →+* B) :
    (lectureBoundary B).comp (preBlochReducedMap f) =
      (TensorProduct.map (Units.map (f : A →* B)).toAdditive.toIntLinearMap
        (Units.map (f : A →* B)).toAdditive.toIntLinearMap).toAddMonoidHom.comp
        (lectureBoundary A) := by
  refine FreeAddCommGroup.lift_ext _ _ fun ⟨x, hx⟩ => ?_
  obtain ⟨⟨X, rfl⟩, P, hP⟩ := mem_exceptionalUnits.1 hx
  have hXP : (X : A) + P = 1 := by rw [hP]; ring
  have hfX : f X = (Units.map (f : A →* B) X : B) := by simp
  rw [← preBlochReducedRawSymbol_coe, AddMonoidHom.comp_apply,
    preBlochReducedMap_preBlochReducedRawSymbol f hx, hfX,
    lectureBoundary_preBlochReducedRawSymbol_coe (v := Units.map (f : A →* B) P)
      (by simp [← map_add, hXP]),
    AddMonoidHom.comp_apply, lectureBoundary_preBlochReducedRawSymbol_coe hXP]
  simp

/-- The lecture boundary commutes with the maps induced by a ring homomorphism, applied to an
element: see {name}`TauCeti.lectureBoundary_comp_preBlochReducedMap`. -/
theorem lectureBoundary_preBlochReducedMap (f : A →+* B)
    (α : FreeAddCommGroup (exceptionalUnits A)) :
    lectureBoundary B (preBlochReducedMap f α) =
      TensorProduct.map (Units.map (f : A →* B)).toAdditive.toIntLinearMap
        (Units.map (f : A →* B)).toAdditive.toIntLinearMap (lectureBoundary A α) :=
  congr($(lectureBoundary_comp_preBlochReducedMap f) α)

/-! ### The lecture kernel -/

variable (A) in
/-- The _full-tensor lecture kernel_ $`B_{\mathrm{raw}}(A)` of a commutative ring {lean}`A`: the
kernel of the lecture boundary {lean}`TauCeti.lectureBoundary A`, a subgroup of the free abelian
group on the exceptional units. Its elements are the _lecture cycles_. -/
noncomputable def lectureKernel : AddSubgroup (FreeAddCommGroup (exceptionalUnits A)) :=
  (lectureBoundary A).ker

variable (A) in
/-- $`B_{\mathrm{raw}}(A)` is the kernel of the lecture boundary. -/
theorem lectureKernel_def : lectureKernel A = (lectureBoundary A).ker := by
  rw [lectureKernel]

@[simp]
theorem mem_lectureKernel {α : FreeAddCommGroup (exceptionalUnits A)} :
    α ∈ lectureKernel A ↔ lectureBoundary A α = 0 :=
  Iff.rfl

/-- The map induced by a ring homomorphism sends lecture cycles to lecture cycles. -/
theorem preBlochReducedMap_mem_lectureKernel (f : A →+* B)
    {α : FreeAddCommGroup (exceptionalUnits A)} (hα : α ∈ lectureKernel A) :
    preBlochReducedMap f α ∈ lectureKernel B := by
  rw [mem_lectureKernel] at hα ⊢
  rw [lectureBoundary_preBlochReducedMap, hα, map_zero]

namespace lectureKernel

/-- The homomorphism of lecture kernels induced by a ring homomorphism {lean}`f : A →+* B`, the
restriction of {lean}`TauCeti.preBlochReducedMap f`. -/
noncomputable def map (f : A →+* B) : lectureKernel A →+ lectureKernel B :=
  ((preBlochReducedMap f).comp (lectureKernel A).subtype).codRestrict _ fun α =>
    preBlochReducedMap_mem_lectureKernel f α.property

@[simp]
theorem coe_map (f : A →+* B) (α : lectureKernel A) :
    (map f α : FreeAddCommGroup (exceptionalUnits B)) = preBlochReducedMap f α :=
  (rfl)

@[simp]
theorem map_id : map (RingHom.id A) = AddMonoidHom.id (lectureKernel A) := by
  ext α
  simp

theorem map_comp (g : B →+* C) (f : A →+* B) : map (g.comp f) = (map g).comp (map f) := by
  ext α
  simp [preBlochReducedMap_comp]

end lectureKernel

/-! ### Comparison with the Bloch group -/

/-- The boundary of the class in $`P(A)` of an element {lean}`α` of the free abelian group on the
exceptional units is minus the class of its lecture boundary in the antisymmetric tensor cokernel.
On a generator $`[x]` both sides are $`x \land (1 - x) = -((1 - x) \land x)`. -/
theorem preBloch.boundary_reducedMk (α : FreeAddCommGroup (exceptionalUnits A)) :
    boundary A (reducedMk A α) = -Submodule.Quotient.mk (lectureBoundary A α) := by
  induction α using FreeAddCommGroup.induction_on with
  | zero => simp
  | of w =>
    obtain ⟨x, hx⟩ := w
    obtain ⟨⟨X, rfl⟩, P, hP⟩ := mem_exceptionalUnits.1 hx
    have hXP : (X : A) + P = 1 := by rw [hP]; ring
    rw [reducedMk_of, boundary_preBlochSymbol_coe hXP, ← preBlochReducedRawSymbol_coe,
      lectureBoundary_preBlochReducedRawSymbol_coe hXP, ← antisymSquare.mk_apply,
      antisymSquare.mk_swap]
  | neg w ih => simp only [map_neg, Submodule.Quotient.mk_neg, ih]
  | add α β hα hβ => simp only [map_add, Submodule.Quotient.mk_add, neg_add, hα, hβ]

/-- $`\partial \circ q = -\pi \circ \lambda` as homomorphisms
$`\mathbb{Z}[\text{exceptional units of } A] \to \operatorname{antisymSquare}(\mathbb{Z}, \operatorname{Additive}(A^\times))`,
where $`q` is the quotient map of the reduced presentation of $`P(A)`, $`\lambda` the lecture
boundary and $`\pi` the quotient map from the tensor square onto the antisymmetric tensor cokernel.
-/
theorem preBloch.boundary_comp_reducedMk :
    (boundary A).comp (reducedMk A) =
      -((Submodule.mkQ _).toAddMonoidHom.comp (lectureBoundary A)) :=
  AddMonoidHom.ext fun α => by simp [boundary_reducedMk]

/-- The class in $`P(A)` of a lecture cycle lies in the Bloch group. -/
theorem preBloch.reducedMk_mem_blochGroup {α : FreeAddCommGroup (exceptionalUnits A)}
    (hα : α ∈ lectureKernel A) : reducedMk A α ∈ blochGroup A := by
  rw [mem_blochGroup, boundary_reducedMk, mem_lectureKernel.1 hα, Submodule.Quotient.mk_zero,
    neg_zero]

namespace lectureKernel

variable (A) in
/-- The map $`\mu : B_{\mathrm{raw}}(A) \to B(A)` from the full-tensor lecture kernel to the Bloch
group, sending a lecture cycle to its class in $`P(A)`
({forward}`TauCeti.lectureKernel.coe_toBlochGroup`). -/
noncomputable def toBlochGroup : lectureKernel A →+ blochGroup A :=
  ((preBloch.reducedMk A).comp (lectureKernel A).subtype).codRestrict _ fun α =>
    preBloch.reducedMk_mem_blochGroup α.property

@[simp]
theorem coe_toBlochGroup (α : lectureKernel A) :
    (toBlochGroup A α : preBloch A) = preBloch.reducedMk A α :=
  (rfl)

/-- A lecture cycle maps to zero in the Bloch group exactly when it lies in the subgroup of
five-term relations. -/
@[simp]
theorem toBlochGroup_eq_zero_iff {α : lectureKernel A} :
    toBlochGroup A α = 0 ↔
      (α : FreeAddCommGroup (exceptionalUnits A)) ∈ preBlochReducedRelations A := by
  rw [← preBloch.reducedMk_eq_zero_iff, ← coe_toBlochGroup, ZeroMemClass.coe_eq_zero]

/-- $`\mu` commutes with the maps induced by a ring homomorphism {lean}`f : A →+* B`. -/
theorem toBlochGroup_map (f : A →+* B) (α : lectureKernel A) :
    toBlochGroup B (map f α) = blochGroup.map f (toBlochGroup A α) :=
  Subtype.ext <| by
    rw [coe_toBlochGroup, coe_map, blochGroup.coe_map, coe_toBlochGroup,
      preBloch.reducedMk_preBlochReducedMap]

variable (A) in
/-- The subgroup $`K_{\mathrm{raw}} = R_5 \cap B_{\mathrm{raw}}(A)` of the lecture cycles that lie
in the subgroup of five-term relations. It is the kernel of $`\mu : B_{\mathrm{raw}}(A) \to B(A)`
({forward}`TauCeti.lectureKernel.ker_toBlochGroup`). -/
noncomputable def relations : AddSubgroup (lectureKernel A) :=
  (preBlochReducedRelations A).addSubgroupOf (lectureKernel A)

variable (A) in
/-- $`K_{\mathrm{raw}}` is the preimage of the subgroup $`R_5` of five-term relations under the
inclusion of $`B_{\mathrm{raw}}(A)` into the free abelian group on the exceptional units. -/
theorem relations_def :
    relations A = (preBlochReducedRelations A).comap (lectureKernel A).subtype := by
  rw [relations, AddSubgroup.addSubgroupOf]

@[simp]
theorem mem_relations {α : lectureKernel A} :
    α ∈ relations A ↔ (α : FreeAddCommGroup (exceptionalUnits A)) ∈ preBlochReducedRelations A :=
  AddSubgroup.mem_addSubgroupOf

variable (A) in
/-- The kernel of $`\mu : B_{\mathrm{raw}}(A) \to B(A)` is
$`K_{\mathrm{raw}} = R_5 \cap B_{\mathrm{raw}}(A)`. -/
@[simp]
theorem ker_toBlochGroup : (toBlochGroup A).ker = relations A :=
  AddSubgroup.ext fun _ => by rw [AddMonoidHom.mem_ker, toBlochGroup_eq_zero_iff, mem_relations]

variable (A) in
/-- The injection $`B_{\mathrm{raw}}(A)/K_{\mathrm{raw}} \to B(A)` induced by $`\mu`. -/
noncomputable def quotientToBlochGroup : lectureKernel A ⧸ relations A →+ blochGroup A :=
  QuotientAddGroup.lift (relations A) (toBlochGroup A) (ker_toBlochGroup A).ge

@[simp]
theorem quotientToBlochGroup_mk (α : lectureKernel A) :
    quotientToBlochGroup A (α : lectureKernel A ⧸ relations A) = toBlochGroup A α :=
  QuotientAddGroup.lift_mk _ _ _

variable (A) in
/-- $`\mu` factors through the quotient map
$`B_{\mathrm{raw}}(A) \to B_{\mathrm{raw}}(A)/K_{\mathrm{raw}}`: composed with it,
$`B_{\mathrm{raw}}(A)/K_{\mathrm{raw}} \to B(A)` is $`\mu`. -/
@[simp]
theorem quotientToBlochGroup_comp_mk' :
    (quotientToBlochGroup A).comp (QuotientAddGroup.mk' (relations A)) = toBlochGroup A :=
  AddMonoidHom.ext quotientToBlochGroup_mk

/-- The map $`B_{\mathrm{raw}}(A)/K_{\mathrm{raw}} \to B(A)` induced by $`\mu` is injective. -/
theorem quotientToBlochGroup_injective : Function.Injective (quotientToBlochGroup A) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2 (ker_toBlochGroup A).symm

/-- The image of $`B_{\mathrm{raw}}(A)/K_{\mathrm{raw}} \to B(A)` is the image of $`\mu`. -/
theorem range_quotientToBlochGroup :
    (quotientToBlochGroup A).range = (toBlochGroup A).range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨α, (quotientToBlochGroup_mk α).symm⟩
  · rintro ⟨α, rfl⟩
    exact ⟨α, quotientToBlochGroup_mk α⟩

/-- $`B_{\mathrm{raw}}(A)/K_{\mathrm{raw}} \to B(A)` is the only homomorphism through which $`\mu`
factors. -/
theorem eq_quotientToBlochGroup {g : lectureKernel A ⧸ relations A →+ blochGroup A}
    (hg : ∀ α : lectureKernel A, g α = toBlochGroup A α) : g = quotientToBlochGroup A :=
  QuotientAddGroup.addMonoidHom_ext _ <| by
    rw [quotientToBlochGroup_comp_mk']
    exact AddMonoidHom.ext hg

end lectureKernel

end TauCeti
