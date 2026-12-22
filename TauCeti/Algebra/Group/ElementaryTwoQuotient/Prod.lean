/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.LinearAlgebra.FreeModule.ModN
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal elementary-2 quotient distributes over products

The maximal elementary-2 quotient $`G / G^2` of
{module}`TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic` sends a product of commutative groups to
the product of the quotients, {lean}`ZMod 2`-linearly: $`(G \times H)/(G \times H)^2` is
$`G/G^2 \times H/H^2`, and the same holds for an arbitrary indexed product. Reading
{lean}`ZMod 2`-dimensions over a finite index, the *2-rank is additive*:

$`\operatorname{twoRank}(G \times H) = \operatorname{twoRank}(G) + \operatorname{twoRank}(H)`

and $`\operatorname{twoRank}\left(\prod_i G(i)\right) = \sum_i \operatorname{twoRank}(G(i))`.

Both structural equivalences specialize {name}`ModN.prodLinearEquiv` and {name}`ModN.piLinearEquiv`
(from {module}`TauCeti.LinearAlgebra.FreeModule.ModN`) at $`n = 2` on {name}`Additive`.

This is the structural tool behind computing a class group's 2-rank from a decomposition: a finite
abelian group is a product of cyclic groups, and its 2-rank is the number of even-order factors. For
instance the class group $`(\mathbb{Z}/2)^2` of $`\mathbb{Q}(\sqrt{-}21)` has 2-rank $`1 + 1 = 2`,
matching the genus theory count $`t - 1 = 3 - 1` from its $`t = 3` ramified primes $`2`, $`3` and
$`7`.

## Main results

* {forward}`TauCeti.elementaryTwoQuotientProdLinearEquiv`: the {lean}`ZMod 2`-linear equivalence
  $`(G \times H)/(G \times H)^2 \simeq_{\ell} G/G^2 \times H/H^2`, with
  {forward}`TauCeti.twoRank_prod` and {forward}`TauCeti.card_elementaryTwoQuotient_prod` its
  dimension and cardinality readings.
* {forward}`TauCeti.elementaryTwoQuotientPiLinearEquiv`: the {lean}`ZMod 2`-linear equivalence
  $`\left(\prod_i G(i)\right)/(\ldots)^2 \simeq_{\ell} \prod_i G(i)/G(i)^2` over an arbitrary index,
  with {forward}`TauCeti.twoRank_pi` and {forward}`TauCeti.card_elementaryTwoQuotient_pi` its
  dimension and cardinality readings over a finite index.
-/

public section

namespace TauCeti

section Prod

/-- *The elementary-2 quotient of a product is the product of the elementary-2 quotients.* For
commutative groups {lean}`G` and {lean}`H`, the class map identifies $`(G \times H)/(G \times H)^2`
with $`G/G^2 \times H/H^2` {lean}`ZMod 2`-linearly, specializing {name}`ModN.prodLinearEquiv` at
$`n = 2`. -/
noncomputable def elementaryTwoQuotientProdLinearEquiv (G H : Type*) [CommGroup G] [CommGroup H] :
    ElementaryTwoQuotient (G × H) ≃ₗ[ZMod 2]
      ElementaryTwoQuotient G × ElementaryTwoQuotient H :=
  ModN.prodLinearEquiv (Additive G) (Additive H) 2

/-- The product equivalence sends the class of $`(a, b)` to the pair of classes. -/
@[simp] theorem elementaryTwoQuotientProdLinearEquiv_mk (G H : Type*) [CommGroup G] [CommGroup H]
    (p : G × H) :
    elementaryTwoQuotientProdLinearEquiv G H (elementaryTwoQuotientMk p) =
      (elementaryTwoQuotientMk p.1, elementaryTwoQuotientMk p.2) := by
  simp only [elementaryTwoQuotientProdLinearEquiv, elementaryTwoQuotientMk_eq_mkQ]
  exact ModN.prodLinearEquiv_mkQ (Additive G) (Additive H) 2 (Additive.ofMul p)

/-- The inverse product equivalence sends a pair of classes to the class of the pair. -/
@[simp] theorem elementaryTwoQuotientProdLinearEquiv_symm_mk (G H : Type*)
    [CommGroup G] [CommGroup H] (a : G) (b : H) : (elementaryTwoQuotientProdLinearEquiv G H).symm
        (elementaryTwoQuotientMk a, elementaryTwoQuotientMk b) =
      elementaryTwoQuotientMk (a, b) := by
  rw [LinearEquiv.symm_apply_eq, elementaryTwoQuotientProdLinearEquiv_mk]

/-- *The 2-rank is additive over products.* For commutative groups whose elementary-2 quotients
are finite-dimensional, {lean}`twoRank (G × H) = twoRank G + twoRank H`. -/
theorem twoRank_prod (G H : Type*) [CommGroup G] [CommGroup H]
    [Module.Finite (ZMod 2) (ElementaryTwoQuotient G)]
    [Module.Finite (ZMod 2) (ElementaryTwoQuotient H)] :
    twoRank (G × H) = twoRank G + twoRank H := by
  rw [twoRank_def, (elementaryTwoQuotientProdLinearEquiv G H).finrank_eq, Module.finrank_prod,
    ← twoRank_def, ← twoRank_def]

/-- The cardinality reading of {name}`TauCeti.elementaryTwoQuotientProdLinearEquiv`:
$`|(G \times H)/(G \times H)^2| = |G/G^2| \cdot |H/H^2|`. -/
theorem card_elementaryTwoQuotient_prod (G H : Type*) [CommGroup G] [CommGroup H] :
    Nat.card (ElementaryTwoQuotient (G × H)) =
      Nat.card (ElementaryTwoQuotient G) * Nat.card (ElementaryTwoQuotient H) := by
  rw [Nat.card_congr (elementaryTwoQuotientProdLinearEquiv G H).toEquiv, Nat.card_prod]

end Prod

section Pi

variable {ι : Type*} (G : ι → Type*) [∀ i, CommGroup (G i)]

/-- *The elementary-2 quotient of an indexed product is the product of the elementary-2 quotients.*
For a family of commutative groups $`G(i)` over an arbitrary index, the class map identifies
$`\left(\prod_i G(i)\right)/(\ldots)^2` with $`\prod_i G(i)/G(i)^2` {lean}`ZMod 2`-linearly,
specializing {name}`ModN.piLinearEquiv` at $`n = 2`. -/
noncomputable def elementaryTwoQuotientPiLinearEquiv :
    ElementaryTwoQuotient (∀ i, G i) ≃ₗ[ZMod 2] ∀ i, ElementaryTwoQuotient (G i) :=
  ModN.piLinearEquiv (fun i ↦ Additive (G i)) 2

/-- The indexed-product equivalence sends the class of {lean}`g` to the family of componentwise
classes. -/
@[simp] theorem elementaryTwoQuotientPiLinearEquiv_mk (g : ∀ i, G i) :
    elementaryTwoQuotientPiLinearEquiv G (elementaryTwoQuotientMk g) =
      fun i => elementaryTwoQuotientMk (g i) := by
  simp only [elementaryTwoQuotientPiLinearEquiv, elementaryTwoQuotientMk_eq_mkQ]
  exact ModN.piLinearEquiv_mkQ (fun i ↦ Additive (G i)) 2 (Additive.ofMul g)

/-- The inverse indexed-product equivalence sends a family of componentwise classes to the class
of the assembled family. -/
@[simp] theorem elementaryTwoQuotientPiLinearEquiv_symm_mk (g : ∀ i, G i) :
    (elementaryTwoQuotientPiLinearEquiv G).symm (fun i => elementaryTwoQuotientMk (g i)) =
      elementaryTwoQuotientMk g := by
  rw [LinearEquiv.symm_apply_eq, elementaryTwoQuotientPiLinearEquiv_mk]

/-- *The 2-rank is additive over finite indexed products.* For a finite family of commutative
groups whose elementary-2 quotients are finite-dimensional,
{lean}`twoRank (∀ i, G i) = ∑ i, twoRank (G i)`. -/
theorem twoRank_pi [Fintype ι] [∀ i, Module.Finite (ZMod 2) (ElementaryTwoQuotient (G i))] :
    twoRank (∀ i, G i) = ∑ i, twoRank (G i) := by
  rw [twoRank_def, (elementaryTwoQuotientPiLinearEquiv G).finrank_eq, Module.finrank_pi_fintype]
  simp only [twoRank_def]

/-- The cardinality reading of {name}`TauCeti.elementaryTwoQuotientPiLinearEquiv`:
$`\left|\left(\prod_i G(i)\right)/(\ldots)^2\right| = \prod_i \left|G(i)/G(i)^2\right|`. -/
theorem card_elementaryTwoQuotient_pi [Fintype ι] :
    Nat.card (ElementaryTwoQuotient (∀ i, G i)) =
      ∏ i, Nat.card (ElementaryTwoQuotient (G i)) := by
  rw [Nat.card_congr (elementaryTwoQuotientPiLinearEquiv G).toEquiv, Nat.card_pi]

end Pi

end TauCeti
