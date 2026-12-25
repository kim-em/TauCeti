/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvectors of the skew swap

The skew swap {name}`LinearEquiv.skewSwap` $`R` $`M` $`M`, given by $`(x, y) \mapsto (-y, x)` on
$`M \times M` squares to $`-1`; over $`\mathbb{C}` it is the standard complex structure on
$`M \times M`. This file describes its eigenvectors in coordinates: a $`\mu`-eigenvector $`x` has
second coordinate $`-\mu \cdot x_1`, and when $`\mu \cdot \mu = -1` this relation characterizes the
$`\mu`-eigenspace. Over $`\mathbb{C}` this applies to both $`\mu = i` and $`\mu = -i`.

## Main declarations

* {forward}`TauCeti.snd_eq_neg_smul_fst_of_mem_eigenspace_skewSwap`: a $`\mu`-eigenvector $`x` of
  the skew swap satisfies $`x_2 = -\mu \cdot x_1`.
* {forward}`TauCeti.mem_eigenspace_skewSwap_iff`: for $`\mu \cdot \mu = -1`, the $`\mu`-eigenspace
  of the skew swap is $`\{x \mid x_2 = -\mu \cdot x_1\}`.
-/

public section

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {μ : R} {x : M × M}

/-- A {lean}`μ`-eigenvector of the skew swap $`(x, y) \mapsto (-y, x)` has second coordinate $`-\mu`
times its first coordinate. -/
theorem snd_eq_neg_smul_fst_of_mem_eigenspace_skewSwap
    (hx : x ∈ Module.End.eigenspace (LinearEquiv.skewSwap R M M).toLinearMap μ) :
    x.2 = -μ • x.1 := by
  rw [Module.End.mem_eigenspace_iff, Prod.ext_iff] at hx
  simpa [neg_eq_iff_eq_neg] using hx.1

/-- If $`\mu \cdot \mu = -1`, a vector {lean}`x` is a {lean}`μ`-eigenvector of the skew swap
$`(x, y) \mapsto (-y, x)` if and only if its second coordinate is $`-\mu` times its first
coordinate. -/
theorem mem_eigenspace_skewSwap_iff (hμ : μ * μ = -1) :
    x ∈ Module.End.eigenspace (LinearEquiv.skewSwap R M M).toLinearMap μ ↔ x.2 = -μ • x.1 := by
  refine ⟨snd_eq_neg_smul_fst_of_mem_eigenspace_skewSwap, fun hx => ?_⟩
  rw [Module.End.mem_eigenspace_iff]
  ext <;> simp [hx, smul_smul, hμ]

end TauCeti
