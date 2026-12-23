/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.PrimeKernel
-- Proof-only: `#ker [n] = n ²`, which the dimension is read off from.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathcal{l}`-torsion is a two-dimensional {forward_lean}`ZMod ℓ`-vector space

For a prime $`\mathcal{l}` invertible in the base field, $`\ker [\mathcal{l}]` is free of rank two
over {forward_lean}`ZMod ℓ` as soon as the geometric $`\mathcal{l}`-torsion is rational. Every point
of the kernel is killed by $`\mathcal{l}`, which makes it a {forward_lean}`ZMod ℓ`-module, and
{forward_lean}`ZMod ℓ` is a field, so the kernel is a vector space whose cardinality $`\ell^2` reads
off its dimension.

Beyond $`\mathcal{l}` being invertible, rationality is the only thing the base field is asked for,
so the statements take the two together, and a closure assumption enters only where the rationality
is discharged.

Rank two is what lets an endomorphism act on the torsion as a $`2 \times 2` matrix over
{forward_lean}`ZMod ℓ`, which is the form the degree and the trace are read off in.

## Main results

* {forward}`TauCeti.Isogeny.finrank_ker_mulByPrimeIsogeny_of_torsion_rational`: it has dimension
  two.
* {forward}`TauCeti.Isogeny.nonempty_linearEquiv_ker_mulByPrimeIsogeny_of_torsion_rational`: hence
  $`E[\ell]` is isomorphic to $`\operatorname{ZMod}(\ell)^2` as a {forward_lean}`ZMod ℓ`-module.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6.4(b).
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
  {l : ℕ} [hl : Fact l.Prime]

/-- The dimension read off a kernel of $`\ell^2` points: {forward_lean}`ZMod ℓ` is a field of
$`\mathcal{l}` elements, so a vector space over it with $`\ell^2` points has dimension two. -/
private theorem finrank_ker_of_card_eq
    (hcard : Nat.card (mulByPrimeIsogeny W l).ker = l ^ 2) :
    Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2 := by
  have : Module.Finite (ZMod l) (mulByPrimeIsogeny W l).ker := Module.Finite.of_finite
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod l) (V := (mulByPrimeIsogeny W l).ker)
  rw [hcard, Nat.card_zmod] at hpow
  exact (Nat.pow_right_injective hl.out.two_le hpow).symm

/-- A two-dimensional {forward_lean}`ZMod ℓ`-space is $`\operatorname{ZMod}(\ell)^2`. -/
private theorem nonempty_linearEquiv_of_finrank_eq
    (h : Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2) :
    Nonempty ((mulByPrimeIsogeny W l).ker ≃ₗ[ZMod l] (Fin 2 → ZMod l)) := by
  have : Module.Finite (ZMod l) (mulByPrimeIsogeny W l).ker := Module.Finite.of_finite
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa using h)

open scoped Classical in
/-- *$`E[\mathcal{l}]` is two-dimensional over {forward_lean}`ZMod ℓ`* for $`\mathcal{l}` invertible
in the base field whenever the geometric $`\mathcal{l}`-torsion is rational. -/
theorem finrank_ker_mulByPrimeIsogeny_of_torsion_rational
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      (l : ℤ) • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (l : F) ≠ 0) :
    Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2 :=
  finrank_ker_of_card_eq W (card_ker_mulByPrimeIsogeny_of_torsion_rational W hrat hchar)

open scoped Classical in
/-- *$`E[\ell]` is isomorphic to $`\operatorname{ZMod}(\ell)^2` as a {lean}`ZMod l`-module* for
$`\mathcal{l}` invertible in the base field whenever the geometric $`\mathcal{l}`-torsion is
rational: the $`\mathcal{l}`-torsion is free of rank two. -/
theorem nonempty_linearEquiv_ker_mulByPrimeIsogeny_of_torsion_rational
    (hrat : ∀ P : (W.baseChange (AlgebraicClosure W.FunctionField)).toAffine.Point,
      (l : ℤ) • P = 0 →
        P ∈ Set.range (Point.baseChange (W' := W) F (AlgebraicClosure W.FunctionField)))
    (hchar : (l : F) ≠ 0) :
    Nonempty ((mulByPrimeIsogeny W l).ker ≃ₗ[ZMod l] (Fin 2 → ZMod l)) :=
  nonempty_linearEquiv_of_finrank_eq W
    (finrank_ker_mulByPrimeIsogeny_of_torsion_rational W hrat hchar)

end TauCeti.Isogeny

end
