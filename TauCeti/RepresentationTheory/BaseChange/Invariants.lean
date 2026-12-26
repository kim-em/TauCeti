/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants under free scalar extension

Let $`\rho` be a representation of a group $`G` over a commutative ring $`R`, and let $`A` be a
commutative $`R`-algebra that is free as an $`R`-module (for instance any field extension of a field
$`R`). Then the comparison map $`A \otimes_R V^G \to (A \otimes_R V)^G`
({name}`Representation.invariantsBaseChangeMap`) is bijective, with no finiteness assumption on $`G`
or $`V` ({forward}`Representation.invariantsBaseChangeEquivOfFree`). Unlike
{name}`Representation.invariantsBaseChangeMap_bijective`, this does not require $`G` to be finitely
generated as a monoid.

Proof: a $`R`-basis $`(b_i)` of $`A` writes every $`w \in A \otimes V` uniquely as
$`\sum_i b_i \otimes v_i`, and $`G` acts on the coefficients $`v_i`
({name}`Representation.equivFinsuppOfBasisLeft_apply_fixed_of_baseChange`), so $`w` is invariant
exactly when every $`v_i` is. Injectivity holds because free modules are flat.

## Main results

* {forward}`Representation.mem_baseChange_iff_fixed_of_free`: scalar extension of a submodule
  characterized by fixedness is again characterized by fixedness for free coefficients.
* {forward}`Representation.invariantsBaseChangeMap_surjective_of_free`,
  {forward}`Representation.invariantsBaseChangeMap_bijective_of_free`: the comparison map is
  surjective and bijective for free coefficients.
* {forward}`Representation.invariantsBaseChangeEquivOfFree`:
  $`A \otimes_R V^G \simeq (A \otimes_R V)^G`.
-/

public section

open TensorProduct

namespace Representation

section CommSemiring

variable {G R A V : Type*} [Monoid G] [CommSemiring R] [Semiring A] [Algebra R A]
  [Module.Free R A] [AddCommMonoid V] [Module R V]

/-- Under scalar extension to an algebra free as a module, a fixed vector comes from the tensor
of any submodule containing every fixed vector of the original representation. -/
theorem mem_range_lTensor_subtype_of_fixed_baseChange_of_free (ρ : Representation R G V)
    (P : Submodule R V) (hP : ∀ v, (∀ g, ρ g v = v) → v ∈ P)
    {w : A ⊗[R] V} (hw : ∀ g, baseChange A ρ g w = w) :
    w ∈ LinearMap.range (P.subtype.lTensor A) := by
  classical
  let b := Module.Free.chooseBasis R A
  exact (b.mem_range_lTensor_subtype_iff P w).2 fun i ↦
    hP _ (equivFinsuppOfBasisLeft_apply_fixed_of_baseChange b ρ hw i)

/-- For an algebra free as a module, scalar extension of a submodule of fixed vectors is
the submodule of fixed vectors of the extended monoid action. -/
theorem mem_baseChange_iff_fixed_of_free (ρ : Representation R G V) (P : Submodule R V)
    (hP : ∀ v, v ∈ P ↔ ∀ g, ρ g v = v) {w : A ⊗[R] V} :
    w ∈ P.baseChange A ↔ ∀ g, baseChange A ρ g w = w := by
  rw [Submodule.baseChange, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩ g
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      simp only [LinearMap.baseChange_tmul, Submodule.subtype_apply, baseChange_apply,
        (hP v).1 v.property g]
  · intro hw
    have hw' := ρ.mem_range_lTensor_subtype_of_fixed_baseChange_of_free P
      (fun v ↦ (hP v).2) hw
    simpa only [LinearMap.mem_range, LinearMap.baseChange_eq_lTensor] using hw'

end CommSemiring

variable {G R A V : Type*} [Group G] [CommRing R] [CommRing A] [Algebra R A] [Module.Free R A]
  [AddCommGroup V] [Module R V]

/-- *Free scalar extension: every invariant comes from an invariant.* For {lean}`A` free over
{lean}`R`, the comparison map $`A \otimes_R V^G \to (A \otimes_R V)^G` is surjective for every group
{lean}`G`. -/
theorem invariantsBaseChangeMap_surjective_of_free (ρ : Representation R G V) :
    Function.Surjective (ρ.invariantsBaseChangeMap (A := A)) := by
  rintro ⟨w, hw⟩
  obtain ⟨y, hy⟩ := ρ.mem_range_lTensor_subtype_of_fixed_baseChange_of_free ρ.invariants
    (fun v ↦ (mem_invariants ρ v).2) ((mem_invariants _ w).1 hw)
  exact ⟨y, Subtype.ext ((coe_invariantsBaseChangeMap ρ y).trans hy)⟩

/-- *Free scalar extension commutes with invariants*: for {lean}`A` free over {lean}`R`, the
comparison map $`A \otimes_R V^G \to (A \otimes_R V)^G` is bijective for every group {lean}`G`. -/
theorem invariantsBaseChangeMap_bijective_of_free (ρ : Representation R G V) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) :=
  ⟨ρ.invariantsBaseChangeMap_injective, ρ.invariantsBaseChangeMap_surjective_of_free⟩

/-- *Invariants of a free scalar extension*: $`A \otimes_R V^G \simeq (A \otimes_R V)^G` for
{lean}`A` free over {lean}`R` and any group {lean}`G`, by the comparison map
{name}`Representation.invariantsBaseChangeMap`. -/
noncomputable def invariantsBaseChangeEquivOfFree (ρ : Representation R G V) :
    A ⊗[R] ρ.invariants ≃ₗ[A] (baseChange A ρ).invariants :=
  LinearEquiv.ofBijective _ ρ.invariantsBaseChangeMap_bijective_of_free

/-- The free base-change equivalence of invariants is the comparison map. -/
@[simp]
theorem toLinearMap_invariantsBaseChangeEquivOfFree (ρ : Representation R G V) :
    (ρ.invariantsBaseChangeEquivOfFree (A := A)).toLinearMap = ρ.invariantsBaseChangeMap :=
  LinearMap.ext fun _ ↦ LinearEquiv.ofBijective_apply _ _

/-- The free base-change equivalence of invariants is the scalar extension of the inclusion of the
invariant submodule. -/
@[simp]
theorem coe_invariantsBaseChangeEquivOfFree (ρ : Representation R G V) (x : A ⊗[R] ρ.invariants) :
    (ρ.invariantsBaseChangeEquivOfFree x : A ⊗[R] V) = ρ.invariants.subtype.lTensor A x := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquivOfFree,
    coe_invariantsBaseChangeMap]

end Representation
