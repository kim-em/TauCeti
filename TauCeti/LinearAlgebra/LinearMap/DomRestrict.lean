/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of a restricted linear map

For a submodule $`V` of $`M` and a linear map $`g : M \to N`, the kernel of the restriction
{name}`LinearMap.domRestrict` of $`g` to $`V` is the part $`V \sqcap \ker g` of $`V` on which $`g`
vanishes: the inclusion of $`V \sqcap \ker g` into $`V` followed by {name}`LinearMap.domRestrict` of
$`g` to $`V` is exact ({forward}`LinearMap.exact_inclusion_inf_ker_domRestrict`).
-/

public section

namespace LinearMap

variable {R R₂ M N : Type*} [Semiring R] [Semiring R₂] {τ : R →+* R₂}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R₂ N]

/-- For a submodule {lean}`V` and a semilinear map {lean}`g`, the inclusion of {lean}`V ⊓ ker g`
into {lean}`V` followed by the restriction of {lean}`g` to {lean}`V` is exact. -/
theorem exact_inclusion_inf_ker_domRestrict (V : Submodule R M) (g : M →ₛₗ[τ] N) :
    Function.Exact (Submodule.inclusion (inf_le_left : V ⊓ ker g ≤ V)) (g.domRestrict V) := by
  rintro ⟨x, hx⟩
  constructor
  · intro h
    exact ⟨⟨x, hx, h⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    rw [← h]
    exact (Submodule.mem_inf.1 hy).2

end LinearMap
