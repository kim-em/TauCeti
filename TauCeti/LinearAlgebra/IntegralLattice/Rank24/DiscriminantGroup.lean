/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.RootSystems
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.GlueAlphabet.CyclicFactors
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant groups of the rootful rank-24 root systems

Conway--Sloane's rank-24 table displays, for each of the 23 rootful rows, the discriminant group
$`A_R` of the root lattice $`R` of the row as a product of cyclic groups, such as
$`\mathbb{Z}/18 \times \mathbb{Z}/2` for $`A_{17} E_7` or
$`(\mathbb{Z}/10)^2 \times (\mathbb{Z}/2)^2` for $`A_9^2 D_6`. This file transcribes these
presentations as the lists of factor orders
{forward}`TauCeti.RootfulNiemeierType.discriminantFactors`, independently of the component lists,
and proves that the discriminant group of the orthogonal sum of the component root lattices of every
row is additively equivalent to the displayed product
({forward}`TauCeti.RootfulNiemeierType.nonempty_addEquiv_discriminantGroup`).

The transcription is checked by evaluation against the cyclic factors of the ordered components
({forward}`TauCeti.RootfulNiemeierType.discriminantFactors_eq`), so a displayed presentation that
disagreed with the components, for instance one treating an even-rank $`D_n` alphabet as
$`\mathbb{Z}/4`, is rejected by this check. The products are group structures: $`(\mathbb{Z}/2)^4`
is the list $`[2, 2, 2, 2]`, and is not identified with any other group of order sixteen.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, 3rd ed.,
  Chapter 16, Table 16.1.
* J. H. Conway and N. J. A. Sloane, _On the enumeration of lattices of determinant one_,
  Journal of Number Theory 15 (1982), Table V.
-/

public section

namespace TauCeti.RootfulNiemeierType

open IntegralLattice

/-- The displayed presentation of the discriminant group of a row's root system, as the orders
of its cyclic factors in the source's order; {lean}`[]` is the trivial group of $`E_8^3`. -/
@[expose] def discriminantFactors : RootfulNiemeierType → List ℕ
  | .d24 => [2, 2]
  | .d16e8 => [2, 2]
  | .e8Cubed => []
  | .a24 => [25]
  | .d12Squared => List.replicate 4 2
  | .a17e7 => [18, 2]
  | .d10e7Squared => List.replicate 4 2
  | .a15d9 => [16, 4]
  | .d8Cubed => List.replicate 6 2
  | .a12Squared => List.replicate 2 13
  | .a11d7e6 => [12, 4, 3]
  | .e6Fourth => List.replicate 4 3
  | .a9SquaredD6 => List.replicate 2 10 ++ List.replicate 2 2
  | .d6Fourth => List.replicate 8 2
  | .a8Cubed => List.replicate 3 9
  | .a7SquaredD5Squared => List.replicate 2 8 ++ List.replicate 2 4
  | .a6Fourth => List.replicate 4 7
  | .a5FourthD4 => List.replicate 4 6 ++ List.replicate 2 2
  | .d4Sixth => List.replicate 12 2
  | .a4Sixth => List.replicate 6 5
  | .a3Eighth => List.replicate 8 4
  | .a2Twelfth => List.replicate 12 3
  | .a1TwentyFourth => List.replicate 24 2

/-- The displayed presentation of every row consists of the cyclic factors of its ordered
components, concatenated in the component order. -/
theorem discriminantFactors_eq (r : RootfulNiemeierType) :
    r.discriminantFactors =
      (List.ofFn fun i : Fin r.components.length ↦
        r.components[i].val.glueCyclicFactors).flatten := by
  cases r <;> decide

/-- *The displayed discriminant groups.* For every rootful row, the discriminant group of the
orthogonal sum of the root lattices of its ordered components is additively equivalent to the
displayed product of cyclic groups $`\prod_k \mathbb{Z}/d_k`, where $`d` =
{lean}`r.discriminantFactors`. -/
theorem nonempty_addEquiv_discriminantGroup (r : RootfulNiemeierType) :
    Nonempty ((pi fun i : Fin r.components.length ↦
        r.components[i].val.rootLattice r.components[i].property.2).DiscriminantGroup ≃+
      ((k : Fin r.discriminantFactors.length) → ZMod r.discriminantFactors[k])) :=
  DynkinType.nonempty_addEquiv_discriminantGroup_pi_rootLattice _ _
      (fun i ↦ r.components[i].property.1)
    (discriminantFactors_eq r).symm

end TauCeti.RootfulNiemeierType
