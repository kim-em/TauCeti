/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideal multiples of the image of a projection

If $`f` is a linear projection of an $`R`-module $`M` onto a submodule $`N` (Mathlib's
{name}`LinearMap.IsProj`), then $`N` meets $`I \cdot M` in $`I \cdot N` for every ideal $`I` of
$`R`: an element of $`I \cdot M \sqcap N` is its own image under $`f`, and $`f` maps $`I \cdot M`
into $`I \cdot N`. Mathlib has the analogous statement for kernels of surjections with flat
cokernel,
{name (scope := "Mathlib.RingTheory.Smooth.Quotient")}`LinearMap.ker_inf_smul_top_eq_smul_of_flat`;
the image of a projection is a direct summand, so no flatness is needed here.

## Main results

* {forward}`LinearMap.IsProj.smul_top_inf_eq_smul`: $`I \cdot \top \sqcap N = I \cdot N` for the
  image $`N` of a projection.
-/

public section

namespace LinearMap.IsProj

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : Submodule R M}
  {f : M →ₗ[R] M}

/-- The image {lean}`N` of a linear projection meets $`I \cdot M` in $`I \cdot N`, for every ideal
{lean}`I`. -/
theorem smul_top_inf_eq_smul (hf : IsProj N f) (I : Ideal R) : I • ⊤ ⊓ N = I • N := by
  refine le_antisymm ?_ (le_inf (smul_mono_right I le_top) Submodule.smul_le_right)
  rintro x ⟨hx, hxN⟩
  rw [← hf.map_id x hxN, ← hf.range, ← Submodule.map_top, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem hx

end LinearMap.IsProj
