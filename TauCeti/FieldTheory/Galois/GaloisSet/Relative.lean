/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.Galois.GaloisSet.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Labelled Galois sets over an intermediate field

For an intermediate field $`L` of $`\operatorname{SeparableClosure}(K) / K`, a labelled Galois set
of size $`m` over $`L` is a permutation representation of
$`\operatorname{Gal}(K^s / L) = \operatorname{fixingSubgroup}(L)` on {forward_lean}`Fin m` with open
kernel ({forward}`TauCeti.RelativeGaloisSet` of $`L` and $`m`). These are the Galois sets of $`L`
itself, read inside the absolute Galois group of $`K`: they describe the étale $`L`-algebras of
degree $`m`, and a fibre of a tower $`M / L / K` of étale algebras is one of them.

Since {name}`SeparableClosure` of $`K` is a separable closure of $`L`, conjugation by the
identification {name}`IntermediateField.separableClosureAlgEquiv` of $`L`, an $`L`-algebra
isomorphism $`L^s \simeq K^s`, is an isomorphism of topological groups from
{name}`IntermediateField.fixingSubgroup` of $`L` to $`\operatorname{Gal}(L^s / L)`
({name}`IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup`). Composing with it identifies the
Galois sets over $`L` with the labelled Galois sets {name}`TauCeti.GaloisSet` of $`L` and $`m` of
the field $`L` ({forward}`TauCeti.RelativeGaloisSet.equivGaloisSet`). The
identification keeps the orbits ({forward}`TauCeti.RelativeGaloisSet.orbit_equivGaloisSet`, and on
orbit spaces {forward}`TauCeti.RelativeGaloisSet.orbitRelQuotientEquiv`), and the fixed field in
$`K^s` of a point stabilizer is the image, under the identification of separable closures, of the
fixed field in $`L^s` of the corresponding stabilizer
({forward}`TauCeti.RelativeGaloisSet.fixedField_map_stabilizer`). This is how invariants of Galois
sets over $`L`, such as discriminant exponents, are computed from those of Galois sets of $`L`.

## References

* K. S. Kedlaya, _Mass formulas for local Galois representations_, IMRN 2007, rnm021.
* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory *2* (2008), 391–405, §2.
-/

public section

noncomputable section

namespace TauCeti

universe u

variable {K : Type u} [Field K]

/-- A *labelled Galois set of size {lean}`m` over an intermediate field {lean}`L`* of
$`\operatorname{SeparableClosure}(K) / K` is a permutation representation of
$`\operatorname{Gal}(K^s / L) = \operatorname{fixingSubgroup}(L)` on {lean}`Fin m` with open kernel
in the Krull topology. -/
abbrev RelativeGaloisSet (L : IntermediateField K (SeparableClosure K)) (m : ℕ) : Type u :=
  {χ : L.fixingSubgroup →* Equiv.Perm (Fin m) // IsOpen (χ.ker : Set L.fixingSubgroup)}

namespace RelativeGaloisSet

variable {L : IntermediateField K (SeparableClosure K)} {m : ℕ}

/-- Galois sets over {lean}`L` agree if their permutations agree at every group element and label.
-/
@[ext]
theorem ext {χ ψ : RelativeGaloisSet L m} (h : ∀ σ i, χ.val σ i = ψ.val σ i) : χ = ψ :=
  Subtype.ext <| MonoidHom.ext fun σ ↦ Equiv.ext (h σ)

/-- The action of {lean}`L.fixingSubgroup` associated to a Galois set over {lean}`L`. Install it
locally with {tactic}`letI := χ.mulAction` to use the group-action API. -/
abbrev mulAction (χ : RelativeGaloisSet L m) : MulAction L.fixingSubgroup (Fin m) :=
  MulAction.compHom (Fin m) χ.val

/-- The associated action evaluates the permutation representation. -/
@[simp]
theorem smul_def (χ : RelativeGaloisSet L m) (σ : L.fixingSubgroup) (i : Fin m) :
    letI := χ.mulAction; σ • i = χ.val σ i :=
  (rfl)

/-- *Galois sets over {lean}`L` are the Galois sets of the field {lean}`L`*: composing with the
isomorphism {lean}`IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup L` of topological groups
from {name}`IntermediateField.fixingSubgroup` of $`L` to $`\operatorname{Gal}(L^s / L)` identifies
the permutation representations with open kernel of the two groups. -/
def equivGaloisSet : RelativeGaloisSet L m ≃ GaloisSet L m where
  toFun χ := ⟨χ.val.comp L.fixingSubgroupEquivAbsoluteGaloisGroup.symm.toMonoidHom, by
    rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
    exact χ.property.preimage L.fixingSubgroupEquivAbsoluteGaloisGroup.symm.continuous⟩
  invFun ρ := ⟨ρ.val.comp L.fixingSubgroupEquivAbsoluteGaloisGroup.toMonoidHom, by
    rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
    exact ρ.property.preimage L.fixingSubgroupEquivAbsoluteGaloisGroup.continuous⟩
  left_inv χ := ext fun σ i ↦ by simp
  right_inv ρ := GaloisSet.ext fun σ i ↦ by simp

/-- The Galois set of {lean}`L` attached to a Galois set over {lean}`L` acts through the inverse of
{lean}`IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup L`. -/
@[simp]
theorem equivGaloisSet_val_apply (χ : RelativeGaloisSet L m)
    (σ : SeparableClosure L ≃ₐ[L] SeparableClosure L) :
    (equivGaloisSet χ).val σ = χ.val (L.fixingSubgroupEquivAbsoluteGaloisGroup.symm σ) :=
  (rfl)

/-- The Galois set over {lean}`L` attached to a Galois set of {lean}`L` acts through
{lean}`IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup L`. -/
@[simp]
theorem equivGaloisSet_symm_val_apply (ρ : GaloisSet L m) (σ : L.fixingSubgroup) :
    (equivGaloisSet.symm ρ).val σ = ρ.val (L.fixingSubgroupEquivAbsoluteGaloisGroup σ) :=
  (rfl)

/-- A Galois set over {lean}`L` and the corresponding Galois set of {lean}`L` have the same orbits.
-/
theorem orbit_equivGaloisSet (χ : RelativeGaloisSet L m) (i : Fin m) :
    (letI := (equivGaloisSet χ).mulAction
    MulAction.orbit (SeparableClosure L ≃ₐ[L] SeparableClosure L) i) =
      (letI := χ.mulAction; MulAction.orbit L.fixingSubgroup i) := by
  let := (equivGaloisSet χ).mulAction
  let := χ.mulAction
  ext j
  simp only [MulAction.mem_orbit_iff, GaloisSet.smul_def, smul_def, equivGaloisSet_val_apply]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨_, hσ⟩, fun ⟨σ, hσ⟩ ↦
    ⟨L.fixingSubgroupEquivAbsoluteGaloisGroup σ, by simpa using hσ⟩⟩

/-- *The orbits of a Galois set over {lean}`L` are those of the corresponding Galois set of
{lean}`L`*: the identity of {lean}`Fin m` induces a bijection between the orbit spaces of
{lean}`equivGaloisSet χ` and of {lean}`χ`.
-/
def orbitRelQuotientEquiv (χ : RelativeGaloisSet L m) :
    (letI := (equivGaloisSet χ).mulAction
    MulAction.orbitRel.Quotient (SeparableClosure L ≃ₐ[L] SeparableClosure L) (Fin m)) ≃
      (letI := χ.mulAction; MulAction.orbitRel.Quotient L.fixingSubgroup (Fin m)) :=
  letI := (equivGaloisSet χ).mulAction
  letI := χ.mulAction
  MulAction.orbitRelQuotientCongr L.fixingSubgroupEquivAbsoluteGaloisGroup.symm.toMulEquiv
    (Equiv.refl (Fin m)) fun σ j ↦ by simp

/-- {lean}`orbitRelQuotientEquiv χ` sends the orbit of {lean}`i` for {lean}`equivGaloisSet χ` to the
orbit of {lean}`i` for {lean}`χ`. -/
@[simp]
theorem orbitRelQuotientEquiv_mk (χ : RelativeGaloisSet L m) (i : Fin m) :
    χ.orbitRelQuotientEquiv
        (letI := (equivGaloisSet χ).mulAction
        (Quotient.mk'' i :
          MulAction.orbitRel.Quotient (SeparableClosure L ≃ₐ[L] SeparableClosure L) (Fin m))) =
      (letI := χ.mulAction
      (Quotient.mk'' i : MulAction.orbitRel.Quotient L.fixingSubgroup (Fin m))) :=
  letI := (equivGaloisSet χ).mulAction
  letI := χ.mulAction
  MulAction.orbitRelQuotientCongr_mk L.fixingSubgroupEquivAbsoluteGaloisGroup.symm.toMulEquiv
    (Equiv.refl (Fin m)) (fun σ j ↦ by simp) i

/-- *The fixed fields of a Galois set over {lean}`L` are those of the corresponding Galois set of
{lean}`L`*: the field of {lean}`SeparableClosure K` fixed by the stabilizer of {lean}`i` is the
image, under the identification {lean}`IntermediateField.separableClosureAlgEquiv L` of separable
closures, of the field of $`L^s` fixed by the stabilizer of {lean}`i` for {lean}`equivGaloisSet χ`.
-/
theorem fixedField_map_stabilizer (χ : RelativeGaloisSet L m) (i : Fin m) :
    (letI := χ.mulAction
    IntermediateField.fixedField
      ((MulAction.stabilizer L.fixingSubgroup i).map L.fixingSubgroup.subtype)) =
      (letI := (equivGaloisSet χ).mulAction
      ((IntermediateField.fixedField
          (MulAction.stabilizer (SeparableClosure L ≃ₐ[L] SeparableClosure L) i)).map
        L.separableClosureAlgEquiv.toAlgHom).restrictScalars K) := by
  let := χ.mulAction
  let := (equivGaloisSet χ).mulAction
  set e := L.fixingSubgroupEquivAbsoluteGaloisGroup
  set φ := L.separableClosureAlgEquiv
  have hstab (σ : SeparableClosure L ≃ₐ[L] SeparableClosure L) :
      σ ∈ MulAction.stabilizer _ i ↔ e.symm σ ∈ MulAction.stabilizer L.fixingSubgroup i := by
    simp only [MulAction.mem_stabilizer_iff, GaloisSet.smul_def, smul_def, equivGaloisSet_val_apply,
      e]
  ext x
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_map,
    IntermediateField.mem_fixedField_iff]
  constructor
  · -- `φ⁻¹ x` is fixed by `σ` because `x` is fixed by `e⁻¹ σ`, which conjugates `σ` by `φ`.
    refine fun hx ↦ ⟨φ.symm x, (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ ↦
      φ.injective ?_, by simp [φ]⟩
    have h := hx _ (Subgroup.mem_map_of_mem _ ((hstab σ).1 hσ))
    rw [Subgroup.coe_subtype,
      IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup_symm_apply] at h
    simpa [φ] using h
  · rintro ⟨y, hy, rfl⟩ _ ⟨σ, hσ, rfl⟩
    have h := (IntermediateField.mem_fixedField_iff _ _).1 hy (e σ) ((hstab _).2 (by simpa))
    rw [Subgroup.coe_subtype, ← e.symm_apply_apply σ,
      IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup_symm_apply]
    simp [φ, h]

end RelativeGaloisSet

end TauCeti
