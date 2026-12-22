/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Grading
public import TauCeti.Algebra.PositiveDegrees.Scale.Basic

set_option doc.verso true

/-!
# Scaling a positive degree function on a grading

Multiplying a positive degree function by a positive integer $`c` preserves positivity of gradings
and replaces the order-$`k` degree submodule by the order-$`\lfloor k / c\rfloor` degree submodule.

Adapted from [Mei/Algebra/PositiveDegrees/Scale.lean][Scale] in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
[b8e87a259d4a511370e5f8365cc9bc604614d979][Mei-b8e87a2] (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Claude.

[Scale]: https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Algebra/PositiveDegrees/Scale.lean
[Mei-b8e87a2]: https://github.com/yuma-mizuno-lean/Mei/tree/b8e87a259d4a511370e5f8365cc9bc604614d979
-/

public section

namespace TauCeti

variable {N R M : Type*} [AddCommMonoid N] [Semiring R] [AddCommMonoid M] [Module R M]
  (d : PositiveDegrees N) (ℳ : N → Submodule R M) (c : ℕ) [NeZero c]

/-- Scaling the degree function preserves the vanishing pieces of a positive grading. -/
instance IsPositiveGrading.scale [IsPositiveGrading d ℳ] :
    IsPositiveGrading (d.scale c) ℳ :=
  IsPositiveGrading.of_monoid_eq (d.scale_monoid c).symm

/-- The pieces of scaled degree greater than {lean}`k` are those of original degree greater
than $`\lfloor k / c\rfloor`. -/
@[simp]
theorem PositiveDegrees.degreeSubmodule_scale (k : ℕ) :
    (d.scale c).degreeSubmodule ℳ k = d.degreeSubmodule ℳ (k / c) := by
  simp only [degreeSubmodule_def, iSup_subtype, d.lt_scale_degree_iff c]

end TauCeti
