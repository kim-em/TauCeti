/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate powers of integral lattices

For an integral lattice $`L` in $`V` and a finite type $`\iota`, the coordinate power $`L^{\iota}`
is the orthogonal sum of $`\iota` copies of $`L`: its carrier consists of the functions
$`\iota \to V` all of whose values lie in $`L`, and its form is the sum of the coordinate pairings,

```
B(x, y) = ∑ i, L(x i, y i).
```

It is the orthogonal sum {name}`TauCeti.IntegralLattice.pi` of the constant family at $`L`, and is
reducible to it, so the carrier, form, norm, nondegeneracy and evenness lemmas for
{name (full := TauCeti.IntegralLattice.pi)}`pi` apply directly.

This is the lattice-level counterpart of the coordinate powers of finite bilinear and quadratic
modules: codes over the discriminant alphabet of $`L` are glue subgroups for $`L^{\iota}`, as in the
constructions of lattices from copies of $`A_2` or $`D_4`. The coordinate power is
nondegenerate when $`L` is, and even exactly when $`L` is (for nonempty $`\iota`).

## Main declarations

* {forward}`TauCeti.IntegralLattice.coordinatePower`: the coordinate power lattice.
* {forward}`TauCeti.IntegralLattice.nondegenerate_coordinatePower_iff`: nondegeneracy is inherited
  from and, for nonempty $`\iota`, detected by the factor.
* {forward}`TauCeti.IntegralLattice.isEven_coordinatePower_iff`: the same for evenness.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 4, §3.
* W. Ebeling, _Lattices and Codes_, Chapter 1.
-/

public section

namespace TauCeti.IntegralLattice

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable (L : IntegralLattice V) (ι : Type v) [Fintype ι]

/-- The coordinate power $`L^{\iota}` of an integral lattice: the orthogonal sum of {lean}`ι` copies
of {lean}`L`, with carrier the functions $`\iota \to V` whose values all lie in {lean}`L`.

Reducible, so that the API of the orthogonal sum {name}`TauCeti.IntegralLattice.pi` applies to it.
-/
abbrev coordinatePower : IntegralLattice (ι → V) :=
  pi fun _ : ι ↦ L

/-- The coordinate-power form is nondegenerate when the factor form is, and conversely when the
index type is nonempty. -/
theorem nondegenerate_coordinatePower_iff [Nonempty ι] :
    (L.coordinatePower ι).form.Nondegenerate ↔ L.form.Nondegenerate :=
  (nondegenerate_pi_iff _).trans (forall_const ι)

/-- A coordinate power of an even lattice is even. -/
theorem IsEven.coordinatePower {L : IntegralLattice V} (hL : L.IsEven) :
    (L.coordinatePower ι).IsEven :=
  isEven_pi fun _ ↦ hL

/-- A coordinate power over a nonempty index type is even exactly when the factor is even. -/
theorem isEven_coordinatePower_iff [Nonempty ι] :
    (L.coordinatePower ι).IsEven ↔ L.IsEven :=
  (isEven_pi_iff _).trans (forall_const ι)

end TauCeti.IntegralLattice
