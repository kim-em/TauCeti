/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.FinsumExtension
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameSection
import scripts.DocRoles

set_option doc.verso true

/-!
# Local sections over cosets

Let $`H` be a subgroup of $`\operatorname{GL}(n, A)` with representatives $`r` of the left cosets
$`\operatorname{GL} n A / H`. The local section at an $`m \times n` matrix $`X` with weight $`w`
({forward}`Matrix.localSection`) is the linear functional of a datum $`\Psi` with values in a field
$`K` that is the coset sum $`\sum^{\mathrm{f}}_{q} w(r_q) \cdot \Psi(X r_q)` whenever only finitely
many summands are nonzero. It is defined on all data through a linear extension of finitely
supported sums ({name}`TauCeti.finsumExtension`), so it is linear even when the coset sum is
infinite.

## Main results

* {forward}`Matrix.localSection`: the local section, a linear functional.
* {forward}`Matrix.localSection_eq_frameSection`: with finitely many nonzero summands it is the
  weighted coset sum {name}`Matrix.frameSection`.
* {forward}`Matrix.localSection_congr`: local sections agree when the data agree at every translated
  frame.

## Formalization source

Ported from
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at [bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6),
[src/New/Determinant/Exchange/MatchingPartners.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/New/Determinant/Exchange/MatchingPartners.lean)
(the source's New.localSection), Apache 2.0, which descends from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean). The representatives are explicit parameters
here, as for {name}`Matrix.frameSection`, where the source fixes one choice of them, and the weight
and the field are arbitrary, where the source takes $`\chi \circ \det` for a complex character
$`\chi`.
-/

public section

namespace Matrix

open TauCeti (finsumExtension finsumExtension_apply)

section LocalSection

variable {A K m n : Type*} [CommRing A] [Field K] [Fintype n] [DecidableEq n]
  {H : Subgroup (GL n A)}

/-- The local section at {lean}`X`, for representatives {lean}`r` of the left cosets of {lean}`H`
and a weight {lean}`w`: the linear functional of a datum $`\Psi` given by
{name}`TauCeti.finsumExtension` of $`q \mapsto w(r(q)) \cdot \Psi(X \cdot r(q))`. With finitely many
nonzero terms it is the weighted coset sum {name}`Matrix.frameSection`
({forward}`Matrix.localSection_eq_frameSection`). -/
noncomputable def localSection (r : GL n A ⧸ H → GL n A) (w : GL n A → K) (X : Matrix m n A) :
    (Matrix m n A → K) →ₗ[K] K :=
  finsumExtension K _ ∘ₗ LinearMap.pi fun q ↦ w (r q) • LinearMap.proj (X * (r q).val)

/-- The local section is the extension of the sum of the weighted values at $`X \cdot r(q)`. -/
theorem localSection_apply (r : GL n A ⧸ H → GL n A) (w : GL n A → K) (X : Matrix m n A)
    (Ψ : Matrix m n A → K) :
    localSection r w X Ψ = finsumExtension K _ fun q ↦ w (r q) * Ψ (X * (r q).val) :=
  -- Both sides unfold to the same composite of linear maps.
  (rfl)

/-- With finitely many nonzero summands, the local section is the weighted coset sum. -/
theorem localSection_eq_frameSection (r : GL n A ⧸ H → GL n A) (w : GL n A → K)
    (X : Matrix m n A) (Ψ : Matrix m n A → K)
    (h : (Function.support fun q ↦ w (r q) * Ψ (X * (r q).val)).Finite) :
    localSection r w X Ψ = X.frameSection r w Ψ := by
  rw [localSection_apply, finsumExtension_apply _ h, frameSection_def]

/-- Two local sections agree when their data agree at every translated frame. -/
theorem localSection_congr {r : GL n A ⧸ H → GL n A} {w : GL n A → K} {X X' : Matrix m n A}
    {Ψ Ψ' : Matrix m n A → K} (h : ∀ q, Ψ (X * (r q).val) = Ψ' (X' * (r q).val)) :
    localSection r w X Ψ = localSection r w X' Ψ' := by
  simp only [localSection_apply, h]

end LocalSection

end Matrix
