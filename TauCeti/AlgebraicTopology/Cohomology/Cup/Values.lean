/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Values of cup products of ring-valued singular cochains

For a commutative ring $`k`, a singular cochain with coefficients the tensor unit of
{name}`ModuleCat` $`k` is determined by its values in $`k` on singular simplices
({name}`TauCeti.cochainValuesEquiv`). This file computes the cup product along the unitors in these
terms: $`\varphi \smile \psi` takes a simplex to the product of the values of $`\varphi` on its
front face and of $`\psi` on its back face, the cup product of Hatcher, Section 3.2.

The tensor unit $`\mathbb{1}_{\operatorname{ModuleCat}(k)}` is {name}`ModuleCat.of` applied to $`k`
and $`k` by definition (the
{name (full := CategoryTheory.MonoidalCategoryStruct.tensorUnit)}`tensorUnit` field of Mathlib's
monoidal structure on {name}`ModuleCat` over $`k`). The statements below use this definitional
equality: cochains with coefficients $`\mathbb{1}_{\operatorname{ModuleCat}(k)}`, which is how the
cup product is typed, are given directly to
{lean}`fun (k : Type) [CommRing k] => TauCeti.cochainValuesEquiv k (ModuleCat.of k k)` at $`k`,
with no transport between the two.

## Main results

* {forward}`TopCat.cochainValuesEquiv_cupCochain`: the cup product of a $`p`-cochain and a
  $`q`-cochain on a singular $`(p + q)`-simplex.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial TauCeti

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

/-- *The cup product of two cochains on a simplex*: with values in a commutative ring {lean}`k`, the
cup product of a {lean}`p`-cochain {lean}`φ` and a {lean}`q`-cochain {lean}`ψ` takes a singular
$`(p + q)`-simplex {lean}`σ` to {lean}`φ` of the front {lean}`p`-face of {lean}`σ` times {lean}`ψ`
of its back {lean}`q`-face. -/
lemma cochainValuesEquiv_cupCochain (p q n : ℕ) (h : p + q = n)
    (φ : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ (ModuleCat.{w} k))
    (ψ : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X q ⟶ 𝟙_ (ModuleCat.{w} k))
    (σ : (toSSet.obj X) _⦋n⦌) :
    cochainValuesEquiv k (ModuleCat.of k k) (toSSet.obj X) n
        (TauCeti.ChainComplex.cupCochain k (X.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom
          p q n h φ ψ) σ =
      cochainValuesEquiv k (ModuleCat.of k k) (toSSet.obj X) p φ
          ((toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
        cochainValuesEquiv k (ModuleCat.of k k) (toSSet.obj X) q ψ
          ((toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) := by
  rw [cochainValuesEquiv_apply, ← ModuleCat.comp_apply,
    ιChainComplex_cupCochain_alexanderWhitneyDiagonal]
  -- `simp` does not unfold this composite through the unit object `𝟙_ (ModuleCat k)`, so the
  -- composite and the unitors are rewritten explicitly first.
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  simp

end TopCat
