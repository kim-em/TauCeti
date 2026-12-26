/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.StarSubalgebra
public import TauCeti.Algebra.Star.Idealizer

set_option doc.verso true

/-!
# Closedness of the idealizer of a closed nonunital $`\star`-subalgebra

In a semitopological $`\star`-algebra $`A`, the idealizer $`\operatorname{idealizer}(S)` of any
closed nonunital $`\star`-subalgebra $`S` is closed, as an intersection of preimages of $`S` under
left and right multiplication. When $`A` is a unital C⋆-algebra, Mathlib's
{name (scope := "Mathlib.Analysis.CStarAlgebra.Classes")}`StarSubalgebra.cstarAlgebra` instance then
automatically equips {name}`NonUnitalStarSubalgebra.idealizer` of $`S` with a unital C⋆-algebra
structure.
-/

public section

namespace NonUnitalStarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A] [Algebra R A]
  [StarModule R A] [TopologicalSpace A] [IsSemitopologicalSemiring A]

/-- The idealizer of a closed nonunital $`\star`-subalgebra in a semitopological $`\star`-algebra is
closed. -/
instance isClosed_idealizer (S : NonUnitalStarSubalgebra R A) [hS : IsClosed (S : Set A)] :
    IsClosed (S.idealizer : Set A) := by
  convert isClosed_iInter fun x : S =>
    (hS.preimage (continuous_mul_const (x : A))).inter (hS.preimage (continuous_const_mul (x : A)))
  ext a; simp [Set.mem_iInter, Subtype.forall]

end NonUnitalStarSubalgebra
