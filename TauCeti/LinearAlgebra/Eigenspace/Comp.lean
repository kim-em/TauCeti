/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspaces of $`g \circ f` and $`f \circ g`

For linear maps $`f : M \to N` and $`g : N \to M` and a unit $`\mu`, the map $`f` carries the
$`\mu`-eigenspace of $`g \circ f` isomorphically onto the $`\mu`-eigenspace of $`f \circ g`, with
inverse $`\mu^{-1} \cdot g`. In particular the two composites have the same eigenvalue
multiplicities at every nonzero eigenvalue over a field. This is the multiplicity form of Mathlib's
{name}`spectrum.nonzero_mul_comm`, and applied to $`f = A` and $`g = A^\dagger` it shows that the
source and target Gram operators $`A^\dagger A` and $`A A^\dagger` of a linear map between inner
product spaces have the same nonzero eigenvalues with multiplicity.

## Main declarations

* {forward}`Module.End.eigenspaceCompEquiv`: the linear equivalence induced by $`f` between the
  $`\mu`-eigenspaces of $`g \circ f` and $`f \circ g`.
* {forward}`Module.End.finrank_eigenspace_comp_comm`: the two eigenspaces have the same dimension.
* {forward}`Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id`: the conjugate
  $`P \circ A \circ Q` of $`A` by a map $`P` with left inverse $`Q` has the same eigenvalue
  multiplicities as $`A` at every unit.

## References

* R. A. Horn and C. R. Johnson, _Matrix Analysis_, second edition, Cambridge University Press,
  2013, Theorem 1.3.22.
-/

public section

namespace Module.End

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For a unit {lean}`μ`, {lean}`f` restricts to a linear equivalence from the {lean}`μ`-eigenspace
of {lean}`g ∘ₗ f` onto the {lean}`μ`-eigenspace of {lean}`f ∘ₗ g`; the inverse is the restriction of
$`\mu^{-1} \cdot g`. -/
noncomputable def eigenspaceCompEquiv (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    eigenspace (g ∘ₗ f) μ ≃ₗ[R] eigenspace (f ∘ₗ g) μ :=
  LinearEquiv.ofLinearMap
    (f.restrict fun _ hx ↦ mapsTo_genEigenspace_of_comp f (LinearMap.comp_assoc f g f) μ 1 hx)
    (((↑hμ.unit⁻¹ : R) • g).restrict fun _ hy ↦ Submodule.smul_mem _ _ <|
      mapsTo_genEigenspace_of_comp g (LinearMap.comp_assoc g f g) μ 1 hy)
    (by
      ext ⟨y, hy⟩
      rw [mem_eigenspace_iff, LinearMap.comp_apply] at hy
      simp [hy, smul_smul])
    (by
      ext ⟨x, hx⟩
      rw [mem_eigenspace_iff, LinearMap.comp_apply] at hx
      simp [hx, smul_smul])

@[simp]
theorem coe_eigenspaceCompEquiv_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ)
    (x : eigenspace (g ∘ₗ f) μ) : (eigenspaceCompEquiv f g hμ x : N) = f x :=
  (rfl)

@[simp]
theorem coe_eigenspaceCompEquiv_symm_apply (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R}
    (hμ : IsUnit μ) (y : eigenspace (f ∘ₗ g) μ) :
    ((eigenspaceCompEquiv f g hμ).symm y : M) = (↑hμ.unit⁻¹ : R) • g y :=
  (rfl)

/-- At a unit {lean}`μ`, the {lean}`μ`-eigenspaces of {lean}`g ∘ₗ f` and {lean}`f ∘ₗ g` have the
same dimension. -/
theorem finrank_eigenspace_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) {μ : R} (hμ : IsUnit μ) :
    finrank R (eigenspace (g ∘ₗ f) μ) = finrank R (eigenspace (f ∘ₗ g) μ) :=
  (eigenspaceCompEquiv f g hμ).finrank_eq

/-- *Conjugation preserves the multiplicity of a unit eigenvalue.* If {lean}`Q ∘ₗ P = LinearMap.id`,
then at a unit {lean}`μ` the {lean}`μ`-eigenspaces of {lean}`P ∘ₗ A ∘ₗ Q` and of {lean}`A` have the
same dimension. For instance, $`P A P^{-1}` and {lean}`A` have the same eigenvalue multiplicities at
every unit. -/
theorem finrank_eigenspace_comp_comp_of_comp_eq_id (A : Module.End R M) {P : M →ₗ[R] N}
    {Q : N →ₗ[R] M} (hQP : Q ∘ₗ P = LinearMap.id) {μ : R} (hμ : IsUnit μ) :
    finrank R (eigenspace (P ∘ₗ A ∘ₗ Q) μ) = finrank R (eigenspace A μ) := by
  rw [← finrank_eigenspace_comp_comm P (A ∘ₗ Q) hμ, LinearMap.comp_assoc, hQP, LinearMap.comp_id]

end Module.End
