/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.Lie.AdjointAction.Regular
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular elements of the Lie algebra of an affine group

Let $`G = \operatorname{Spec} H` be a finite-type affine group over a field $`k` of characteristic
zero, with Lie algebra $`\mathfrak{g}`. An element $`x \in \mathfrak{g}` is regular
({name}`LieAlgebra.IsCentralizerRegular`) when its centralizer $`\ker(\operatorname{ad}(x))` in
$`\mathfrak{g}` has minimal dimension. By Cartier's theorem the scheme-theoretic centralizer
$`C_G(x)` is smooth with Lie algebra $`\ker(\operatorname{ad}(x))`, so
$`\dim C_G(x) = \dim \ker(\operatorname{ad}(x))`
({name}`TauCeti.ringKrullDim_quotient_centralizerHopfIdeal`). Hence the regular elements are exactly
the elements whose group centralizer $`C_G(x)` has minimal dimension
({forward}`Module.Dual.isCentralizerRegular_iff_forall_ringKrullDim_le`). Dimensions are Krull
dimensions of coordinate rings.

In positive characteristic a centralizer can be nonreduced, its Lie algebra can be larger than its
dimension, and the two notions need not agree; the comparison is stated in characteristic zero.

## Main results

* {forward}`Module.Dual.isCentralizerRegular_iff_forall_ringKrullDim_le`: in characteristic zero,
  $`x \in \mathfrak{g}` is regular exactly when $`C_G(x)` has minimal dimension among the
  centralizers $`C_G(y)`.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, Van
  Nostrand Reinhold, 1993, §1.3 and Chapter 4.
-/

public section

open TauCeti

namespace Module.Dual

universe u

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- *Regular elements have centralizers of minimal dimension.* Over a field of characteristic zero,
an element {lean}`x` of the Lie algebra of a finite-type affine group $`G` is regular, in the sense
that $`\ker(\operatorname{ad}(x))` has minimal dimension, exactly when its centralizer $`C_G(x)` has
minimal dimension among the centralizers of elements of the Lie algebra. -/
theorem isCentralizerRegular_iff_forall_ringKrullDim_le
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    LieAlgebra.IsCentralizerRegular k x ↔
      ∀ y : Module.Dual k (Bialgebra.CotangentSpace k H),
        ringKrullDim (H ⧸ (centralizerHopfIdeal H x).toIdeal) ≤
          ringKrullDim (H ⧸ (centralizerHopfIdeal H y).toIdeal) := by
  simp only [LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le,
    ringKrullDim_quotient_centralizerHopfIdeal, Nat.cast_le]

end Module.Dual
