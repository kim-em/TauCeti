/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.Module.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Adelic matrices acting on adelic vectors

Let $`E` be a number field, $`E_{\infty}` its infinite adele ring and $`\mathbb{A}_f` its finite
adele ring. An adelic matrix $`M = (M_{\infty}, M_f)`, a pair of an $`n \times m` matrix over
$`E_{\infty}` and one over $`\mathbb{A}_f`, acts on the adelic vectors
$`\mathbb{A}^m = E_{\infty}^m \times \mathbb{A}_f^m` componentwise,
$`u \mapsto (M_{\infty} u_{\infty}, M_f u_f)`: the product ({name}`ContinuousAddMonoidHom.prodMap`)
of the continuous matrix actions {name}`Matrix.smulVecHom` of $`M_{\infty}` and $`M_f`.

## Main definitions

* {forward}`Prod.adelicMulVec`: the continuous additive map $`u \mapsto M u` of a pair of adelic
  matrices.

## Main results

* {forward}`Prod.adelicMulVec_apply`: $`M u = (M_\infty \cdot u_\infty, M_f \cdot u_f)`.
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace Prod

variable {E : Type*} [Field E] [NumberField E] {m n : Type*} [Fintype m]

/-- The adelic matrix $`M = (M_{\infty}, M_f)` acting on adelic vectors
$`\mathbb{A}^m = E_{\infty}^m \times \mathbb{A}_f^m` componentwise,
$`u \mapsto (M_{\infty} u_{\infty}, M_f u_f)`, as a continuous additive map. -/
def adelicMulVec (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) :
    ((m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) →ₜ+ ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :=
  (M.1.smulVecHom (InfiniteAdeleRing E)).prodMap (M.2.smulVecHom 𝔸ᶠ[E])

/-- Applying the adelic matrix action is ordinary matrix-vector multiplication in each component:
$`M u = (M_\infty \cdot u_\infty, M_f \cdot u_f)`. -/
@[simp]
theorem adelicMulVec_apply (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E])
    (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) :
    M.adelicMulVec u = (M.1 *ᵥ u.1, M.2 *ᵥ u.2) := by
  simp [adelicMulVec]

end Prod
