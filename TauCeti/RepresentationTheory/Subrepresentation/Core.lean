/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.Module.Submodule.GroupAction
public import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The largest subrepresentation contained in a submodule

For a representation $`\rho` of a monoid $`G` on a module $`W` and a submodule $`N` of $`W`, which
need not be stable under $`G`, the vectors $`v` with $`\rho g v \in N` for all $`g` form the largest
subrepresentation of $`\rho` contained in $`N`. This is the *core* of $`N`. Taking for $`N` the
kernel of a covector $`\xi`, the core is the largest subrepresentation on which every translate
$`\xi \circ \rho g` vanishes. It lets one replace a representation by a subrepresentation on which a
given coefficient function is zero.

## Main results

* {forward}`Subrepresentation.core`: the largest subrepresentation contained in a submodule.
* {forward}`Subrepresentation.mem_core`: membership in the core.
* {forward}`Subrepresentation.toSubmodule_core_le`: the core is contained in the submodule.
* {forward}`Subrepresentation.le_core_iff`: the universal property of the core.
* {forward}`Subrepresentation.gc_toSubmodule_core`, {forward}`Subrepresentation.core_mono`: the core
  as an upper adjoint, and its monotonicity.
* {forward}`Subrepresentation.core_eq_self`, {forward}`Subrepresentation.core_eq_top_iff`: when the
  core is the given submodule or everything.
* {forward}`Representation.IntertwiningMap.apply_mem_core`: if an intertwining map takes the
  translates of $`v` into a submodule, then it takes $`v` into the core.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), proof of Theorem VIII.4.1.
-/

public section

namespace Subrepresentation

variable {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W]

/-- The operator {lean}`ρ g`, as an element of the monoid of operators of {lean}`ρ`, acts as
{lean}`ρ g`. -/
private theorem mrange_smul (ρ : Representation A G W) (g : G) (v : W) :
    (⟨ρ g, g, rfl⟩ : MonoidHom.mrange ρ) • v = ρ g v := by
  rw [Submonoid.smul_def, Module.End.smul_def]

/-- The *core* of a submodule {lean}`N` for a representation {lean}`ρ`: the largest
subrepresentation of {lean}`ρ` contained in {lean}`N`. It is the invariant core of {lean}`N` under
the operators $`\rho g`, so its vectors are the $`v` with $`\rho g v \in N` for every $`g`. -/
def core (ρ : Representation A G W) (N : Submodule A W) : Subrepresentation ρ where
  toSubmodule := N.invariantCore (MonoidHom.mrange ρ)
  apply_mem_toSubmodule g v hv := by
    rw [← mrange_smul ρ g v]
    exact Submodule.smul_mem_invariantCore _ hv

variable {ρ : Representation A G W} {N : Submodule A W} {v : W}

/-- A vector lies in the core of {lean}`N` exactly when all its translates lie in {lean}`N`. -/
@[simp]
theorem mem_core : v ∈ core ρ N ↔ ∀ g, ρ g v ∈ N := by
  rw [← Subrepresentation.mem_toSubmodule]
  refine (Submodule.mem_invariantCore (Γ := MonoidHom.mrange ρ)).trans
    ⟨fun h g ↦ by simpa only [mrange_smul] using h ⟨ρ g, g, rfl⟩, ?_⟩
  rintro h ⟨_, g, rfl⟩
  simpa only [mrange_smul] using h g

/-- The core of a submodule is contained in it. -/
theorem toSubmodule_core_le : (core ρ N).toSubmodule ≤ N := fun _ hv ↦ by
  simpa using mem_core.1 hv 1

/-- *The universal property of the core.* A subrepresentation lies in the core of {lean}`N` exactly
when its underlying submodule lies in {lean}`N`. -/
theorem le_core_iff {S : Subrepresentation ρ} : S ≤ core ρ N ↔ S.toSubmodule ≤ N :=
  ⟨fun h _ hv ↦ toSubmodule_core_le (h hv),
    fun h _ hv ↦ mem_core.2 fun g ↦ h (S.apply_mem_toSubmodule g hv)⟩

variable (ρ) in
/-- The core is the upper adjoint of the map from subrepresentations to submodules. -/
theorem gc_toSubmodule_core :
    GaloisConnection (toSubmodule : Subrepresentation ρ → Submodule A W) (core ρ) :=
  fun _ _ ↦ le_core_iff.symm

variable (ρ) in
/-- The core is monotone in the submodule. -/
theorem core_mono : Monotone (core ρ) :=
  (gc_toSubmodule_core ρ).monotone_u

/-- The core of a subrepresentation is the subrepresentation. -/
@[simp]
theorem core_eq_self (S : Subrepresentation ρ) : core ρ S.toSubmodule = S :=
  le_antisymm (fun _ hv ↦ toSubmodule_core_le hv) (le_core_iff.2 le_rfl)

/-- The core of {lean}`N` is the whole representation exactly when {lean}`N` is the whole module. -/
@[simp]
theorem core_eq_top_iff : core ρ N = ⊤ ↔ N = ⊤ :=
  ⟨fun h ↦ eq_top_iff.2 fun _ _ ↦ toSubmodule_core_le (h.symm ▸ mem_top),
    fun h ↦ eq_top_iff.2 (le_core_iff.2 (h.symm ▸ le_top))⟩

end Subrepresentation

namespace Representation.IntertwiningMap

variable {A G V W : Type*} [Semiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {σ : Representation A G V} {ρ : Representation A G W}

/-- If an intertwining map takes the {lean}`σ`-translates of {lean}`v` into {lean}`N`, then it takes
{lean}`v` into the core of {lean}`N`. -/
theorem apply_mem_core (f : IntertwiningMap σ ρ) {N : Submodule A W} {v : V}
    (hv : ∀ g, f (σ g v) ∈ N) : f v ∈ Subrepresentation.core ρ N :=
  Subrepresentation.mem_core.2 fun g ↦ by
    -- `f` intertwines `σ g` and `ρ g`.
    have h : f (σ g v) = ρ g (f v) := congr($(f.isIntertwining' g) v)
    rw [← h]
    exact hv g

end Representation.IntertwiningMap
