/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Factors of von Neumann algebras

Factors—von Neumann algebras with trivial center—are the indecomposable building blocks of von
Neumann algebra classification and the target of the Murray–von Neumann ICC factor theorem
({name (scope := "TauCeti.Analysis.VonNeumannAlgebra.Group.Factor")}`TauCeti.isFactor_groupVonNeumannAlgebra_iff`).
{forward}`VonNeumannAlgebra.IsFactor` holds when the identity operator on $`H` is nonzero and every
central element $`x \in M \cap M'` is a scalar multiple of $`1`, equivalently
{forward_lean}`Nontrivial H` and $`M \sqcap M' = \bot`
({forward}`VonNeumannAlgebra.isFactor_iff_inf_commutant_eq_bot`). Factorhood is preserved under
commutants ({forward}`VonNeumannAlgebra.isFactor_commutant_iff`) and holds for $`\top` and $`\bot`
on any nontrivial Hilbert space.

## References

* J. Peterson, _Notes on von Neumann Algebras_ (2013), Proposition 2.1.3.
* C. Anantharaman and S. Popa, _An Introduction to II₁ Factors_, §2.1.
-/

public section

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra {lean}`M` on {lean}`H` is a *factor* when
{lean}`(1 : H →L[ℂ] H) ≠ 0` and every element of the center $`M \cap M'` is a scalar multiple of the
identity. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  (1 : H →L[ℂ] H) ≠ 0 ∧
    ∀ x : H →L[ℂ] H, x ∈ M → x ∈ M.commutant → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

theorem isFactor_def (M : VonNeumannAlgebra H) :
    M.IsFactor ↔
      (1 : H →L[ℂ] H) ≠ 0 ∧
        ∀ x : H →L[ℂ] H, x ∈ M → x ∈ M.commutant → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) :=
  Iff.rfl

/-- In a factor on {lean}`H`, the identity operator on {lean}`H` is nonzero. -/
theorem IsFactor.one_ne_zero {M : VonNeumannAlgebra H} (hM : M.IsFactor) :
    (1 : H →L[ℂ] H) ≠ 0 :=
  hM.1

/-- The underlying Hilbert space of a factor is nontrivial. -/
theorem IsFactor.nontrivial {M : VonNeumannAlgebra H} (hM : M.IsFactor) : Nontrivial H := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hM.1 (Subsingleton.elim _ _)

/-- Every element in both a factor {lean}`M` and its commutant $`M'` is a scalar multiple of $`1`.
-/
theorem IsFactor.exists_eq_smul_one {M : VonNeumannAlgebra H} (hM : M.IsFactor) {x : H →L[ℂ] H}
    (hx : x ∈ M) (hx' : x ∈ M.commutant) : ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) :=
  hM.2 x hx hx'

/-- No von Neumann algebra on a subsingleton Hilbert space is a factor. -/
@[simp]
theorem not_isFactor_of_subsingleton [Subsingleton H] (M : VonNeumannAlgebra H) : ¬ M.IsFactor :=
  fun hM => hM.1 (Subsingleton.elim _ _)

/-- {lean}`M` is a factor if and only if {lean}`H` is nontrivial and the center $`M \sqcap M'` is
the scalar algebra {lean}`(⊥ : VonNeumannAlgebra H)`. -/
theorem isFactor_iff_inf_commutant_eq_bot (M : VonNeumannAlgebra H) :
    M.IsFactor ↔ Nontrivial H ∧ M ⊓ M.commutant = ⊥ := by
  refine ⟨fun hM => ⟨hM.nontrivial, le_antisymm (fun x hx => ?_) bot_le⟩, fun ⟨_, hbot⟩ => ?_⟩
  · obtain ⟨c, rfl⟩ := hM.2 x (mem_inf.1 hx).1 (mem_inf.1 hx).2
    exact mem_bot.2 ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · refine ⟨one_ne_zero, fun x hx hx' => ?_⟩
    obtain ⟨c, rfl⟩ := mem_bot.1 (hbot ▸ mem_inf.2 ⟨hx, hx'⟩)
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩

/-- The commutant of a factor is a factor. -/
theorem IsFactor.commutant {M : VonNeumannAlgebra H} (hM : M.IsFactor) : M.commutant.IsFactor :=
  ⟨hM.1, fun x hx hx' => hM.2 x (by simpa using hx') hx⟩

/-- A von Neumann algebra's commutant is a factor if and only if the algebra itself is a factor. -/
@[simp]
theorem isFactor_commutant_iff (M : VonNeumannAlgebra H) : M.commutant.IsFactor ↔ M.IsFactor :=
  ⟨fun h => by simpa using h.commutant, IsFactor.commutant⟩

/-- On a nontrivial Hilbert space, $`\top = B(H)` is a factor. -/
@[simp]
theorem isFactor_top [Nontrivial H] : (⊤ : VonNeumannAlgebra H).IsFactor := by
  rw [isFactor_iff_inf_commutant_eq_bot, commutant_top, top_inf_eq]
  exact ⟨inferInstance, rfl⟩

/-- On a nontrivial Hilbert space, the scalar algebra $`\bot = \mathbb{C} \cdot 1` is a factor. -/
@[simp]
theorem isFactor_bot [Nontrivial H] : (⊥ : VonNeumannAlgebra H).IsFactor := by
  rw [← commutant_top, isFactor_commutant_iff]; exact isFactor_top

end VonNeumannAlgebra
