/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolute values lying over the $`p`-adic absolute value on $`\mathbb{Q}`

An absolute value $`w` on a division algebra over $`\mathbb{Q}` satisfies
{name}`AbsoluteValue.LiesOver` for $`w` over {name}`Rat.AbsoluteValue.padic` at $`p` exactly when it
agrees with {forward_lean}`padicNorm p` on $`\mathbb{Q}`.

Let $`F` be a normed division ring (such as a normed field) which is a normed algebra over
$`\mathbb{Q}_p`, not necessarily complete, such as $`\mathbb{C}_p` or an algebraic closure of
$`\mathbb{Q}_p`. For a ring homomorphism $`\sigma \colon E \to F` from a field over $`\mathbb{Q}`,
the absolute value $`x \mapsto \|\sigma x\|` of $`E` (Mathlib's {name}`NumberField.place` applied
to $`\sigma`) restricts on $`\mathbb{Q}` to the $`p`-adic absolute value
{name}`Rat.AbsoluteValue.padic` $`p`, in the sense of Mathlib's {name}`AbsoluteValue.LiesOver`:
a rational number has the same norm in $`F` as in $`\mathbb{Q}_p`. This is the normalisation
of the places of a number field read through $`p`-adic embeddings, and the input of their
classification by the primes above $`p`.

## Main results

* {forward}`AbsoluteValue.liesOver_padic_iff` characterizes lying over $`p` by restriction to
  $`\mathbb{Q}`.
* {forward}`RingHom.place_liesOver_padic`: $`x \mapsto \|\sigma x\|` lies over the $`p`-adic
  absolute value of $`\mathbb{Q}`.
-/

public section

/-- An absolute value lies over the p-adic absolute value exactly when its restriction
to rational numbers agrees with the p-adic norm. -/
theorem AbsoluteValue.liesOver_padic_iff {K : Type*} [DivisionRing K] [Algebra ℚ K]
    (w : AbsoluteValue K ℝ) (p : ℕ) [Fact p.Prime] :
    w.LiesOver (Rat.AbsoluteValue.padic p) ↔ ∀ x : ℚ, w x = padicNorm p x := by
  simp [AbsoluteValue.liesOver_iff, AbsoluteValue.ext_iff]

open NumberField

namespace RingHom

variable {E : Type*} [Field E] [Algebra ℚ E] {F : Type*} [NormedDivisionRing F] (σ : E →+* F)
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- On $`\mathbb{Q}`, the absolute value $`x \mapsto \|\sigma x\|` is the {lean}`p`-adic absolute
value. The field {lean}`E` is any field over $`\mathbb{Q}`, not necessarily a number field: for
instance an algebraic closure of $`\mathbb{Q}`. -/
instance place_liesOver_padic : (place σ).LiesOver (Rat.AbsoluteValue.padic p) :=
  ⟨AbsoluteValue.ext fun q ↦ by
    -- `F` is a normed algebra over `ℚ_[p]`, so a rational number has the same norm in both
    have hq : ‖(q : F)‖ = ‖(q : ℚ_[p])‖ := by
      rw [← map_ratCast (algebraMap ℚ_[p] F), norm_algebraMap']
    simp [place_apply, hq]⟩

end RingHom
