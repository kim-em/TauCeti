/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Signature.Matrix
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# The crossing form formula for the Maslov index of a path of graphs

Let $`t \mapsto A t` be a path of real symmetric matrices on $`[0, 1]`, and $`\gamma` a path of
unitary frames of the Lagrangian graphs $`\Lambda(t) = \{x + i A(t) x\}`, so that the Souriau maps
$`\gamma t \gamma t^T` are the Cayley transforms of $`A(t)`. The graph $`\Lambda t` meets the fixed
Lagrangian $`\mathbb{R}^n` in the kernel of $`A(t)`, so the _crossings_ of the path relative to
$`\mathbb{R}^n` are the parameters at which $`A(t)` is singular. At a crossing $`t` the _crossing
form_ of Robbin and Salamon is the quadratic form $`x \mapsto x \cdot A'(t) x` of the derivative of
$`A`, restricted to the kernel of $`A(t)` ({name}`Matrix.crossingForm`): for $`x` in that kernel,
$`x + i (A(s) - A(t)) x` is the point of $`\Lambda s` above $`x`, and the symplectic form
$`\operatorname{Im} \langle \cdot, \cdot \rangle` pairs $`x` with its displacement to
$`x \cdot (A(s) - A(t)) x`. A crossing is _regular_ when its crossing form is nondegenerate.

If every crossing is regular, the Maslov index of $`\gamma` is the sum of the signatures of the
crossing forms, the crossings at the endpoints $`0` and $`1` counting one half
({forward}`Matrix.UnitaryGroup.maslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley`):

$`\mu(\gamma) = \frac{\operatorname{sign} \Gamma(0) + \operatorname{sign} \Gamma(1)}{2} + \sum_{t \in (0, 1)} \operatorname{sign} \Gamma(t)`.

This compares the definition of the Maslov index for paths by crossing forms (Robbin–Salamon, §2)
with the spectral definition {name}`Matrix.UnitaryGroup.maslovIndex`, for the paths of Lagrangians
transverse to $`i\mathbb{R}^n`, which are exactly the graphs $`\{x + i A x\}` of symmetric matrices.
The proof combines the localization axiom
{name}`Matrix.UnitaryGroup.maslovIndex_eq_signature_sub_of_souriau_eq_cayley`, which gives the index
as half the change of the signature of $`A`, with the regular-crossing formula for the signature of
a path of symmetric matrices,
{name}`Matrix.signature_sub_signature_eq_crossingForm_add_two_mul_finsum`.

Matrices carry no preferred norm, so the derivative of $`A` at a crossing is asked for entry by
entry.

## Main results

* {forward}`Matrix.UnitaryGroup.maslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley`: the
  crossing form formula for the Maslov index of a path of graphs with regular crossings.

## References

* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827--844,
  Section 2 (crossing forms, and the Maslov index of a path with regular crossings as the sum of
  their signatures, with half weights at the endpoints).
-/

public section

open Set
open scoped unitInterval

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace UnitaryGroup

/-- *The crossing form formula for the Maslov index of a path of graphs.* Let $`t \mapsto A t` be a
path of real symmetric matrices, continuous on $`[0, 1]`, and {lean}`γ` a path of unitary frames of
their graphs $`\{x + i A(t) x\}`, that is, with Souriau maps $`\gamma t \gamma t^T` the Cayley
transforms of $`A(t)`. Suppose that at every crossing $`t \in [0, 1]`, where $`A(t)` is singular,
{lean}`A` has entrywise derivative $`A'(t)` within $`[0, 1]` and the crossing form
{lean}`fun t ↦ Matrix.crossingForm (A t) (A' t)` at $`t` is nondegenerate. Then the Maslov index of
{lean}`γ` relative to $`\mathbb{R}^n` is the sum of the signatures of the crossing forms, the
crossings at the endpoints counting one half. Parameters where $`A(t)` is invertible contribute
zero. -/
theorem maslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley {U V : unitaryGroup n ℂ}
    (γ : Path U V) {A A' : ℝ → Matrix n n ℝ} (hAc : ContinuousOn A (Icc 0 1))
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, (A t).IsHermitian)
    (hγ : ∀ t : I, (souriau (γ t) : Matrix n n ℂ) = cayley ((A t).map ((↑) : ℝ → ℂ)))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (A t).det = 0 →
      ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (A t).det = 0 → (crossingForm (A t) (A' t)).Nondegenerate) :
    maslovIndex γ =
      (((sigPos (crossingForm (A 0) (A' 0)) : ℤ) - sigNeg (crossingForm (A 0) (A' 0)) +
        ((sigPos (crossingForm (A 1) (A' 1)) : ℤ) - sigNeg (crossingForm (A 1) (A' 1))) : ℤ) :
          ℝ) / 2 +
      ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
        ((sigPos (crossingForm (A t) (A' t)) : ℤ) - sigNeg (crossingForm (A t) (A' t))) : ℤ) :
          ℝ) := by
  -- The localization axiom: the index is half the change of the signature of `A`.
  have hloc := maslovIndex_eq_signature_sub_of_souriau_eq_cayley γ (A := fun t : I ↦ A t)
    (hAc.comp_continuous continuous_subtypeVal fun t ↦ t.property) (fun t ↦ hA t t.property) hγ
  simp only [Icc.coe_one, Icc.coe_zero] at hloc
  rw [hloc, ← Int.cast_sub, signature_sub_signature_eq_crossingForm_add_two_mul_finsum zero_lt_one
    hAc (fun t ht ↦ (hA t ht).isSymm) hd hreg]
  push_cast
  ring

end UnitaryGroup

end Matrix
