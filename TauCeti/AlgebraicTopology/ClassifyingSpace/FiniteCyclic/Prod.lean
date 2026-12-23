/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod $`p` cohomology of the classifying space of a product of two finite cyclic groups

Let $`k` be a field and let $`G` and $`H` be finite cyclic groups whose orders vanish in $`k`, for
instance two cyclic groups of order $`p` and $`k = \mathbb{F}_p`. This file shows that the singular
cohomology of Milnor's classifying space $`B(G \times H)` with coefficients in $`k` has
{name}`Module.finrank` $`d + 1` in every degree $`d`
({forward}`TauCeti.finrank_classifyingSpace_prod_singularCohomology_of_natCast_card_eq_zero`). In
particular $`H^d(B(\mathbb{Z}/p \times \mathbb{Z}/p); \mathbb{F}_p)` is $`(d + 1)`-dimensional.

The dimension grows without bound. This is the cohomological input for the theorem that
$`\mathbb{Z}/p \times \mathbb{Z}/p` admits no free action on a sphere $`S^n` (for $`n = 0` this is
clear, as a group of order $`p^2` cannot act freely on two points). For a free action with
$`n \ge 1`, the Borel construction gives a sphere bundle $`S^n \to S^n \times_G EG \to BG` whose
total space is homotopy equivalent to the $`n`-dimensional quotient $`S^n / G`, so it has no mod
$`p` cohomology above degree $`n`. Its Gysin sequence then makes $`H^{n+1}(BG; \mathbb{F}_p)` a
quotient of $`H^0(BG; \mathbb{F}_p) = \mathbb{F}_p`, while it is $`(n + 2)`-dimensional. That
argument is not formalised here.

The computation goes through homology. Over a field, cohomology and homology have the same
{name}`Module.finrank` in every degree ({name}`TopCat.finrank_singularCohomology`), and
$`H_i(BG; k)` has {name}`Module.finrank` one for every $`i` by the homology of a finite cyclic group
({name}`TauCeti.finrank_classifyingSpace_singularHomology_of_natCast_card_eq_zero`); in particular
it is finite-dimensional
({name}`TauCeti.finite_classifyingSpace_singularHomology_of_natCast_card_eq_zero`). The comparison
map $`B(G \times H) \to BG \times BH` induces isomorphisms on homology
({name}`TauCeti.isIso_singularHomologyMap_classifyingSpaceProdMap`), and the Künneth formula
({name}`TopCat.finrank_singularHomology_tensor`) gives
$`\dim H_d(BG \times BH; k) = \sum_{a + b = d} \dim H_a(BG; k) \cdot \dim H_b(BH; k) = d + 1`.

## Main results

* {forward}`TauCeti.finrank_classifyingSpace_prod_singularCohomology_of_natCast_card_eq_zero`: if
  the orders of the finite cyclic groups $`G` and $`H` vanish in the field $`k`, then
  $`H^d(B(G \times H); k)` has {name}`Module.finrank` $`d + 1`; for instance for
  $`G = H = \mathbb{Z}/p` and $`k = \mathbb{F}_p`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.B (the Künneth
  formula), Section 4.D (the Gysin sequence), and Section 4.2, Exercise 28 (free actions of
  $`\mathbb{Z}/p \times \mathbb{Z}/p` on spheres).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

universe u

namespace TauCeti

variable (k : Type u) [Field k]

/-- *The cohomology of $`B(G \times H)` for finite cyclic groups {lean}`G` and {lean}`H` with
coefficients in a field of characteristic dividing both orders.* If the orders of {lean}`G` and
{lean}`H` vanish in the field {lean}`k`, then $`H^d(B(G \times H); k)` has {name}`Module.finrank`
$`d + 1` for every {lean}`d`. For $`G = H = \mathbb{Z}/p` and {forward_lean}`k = ZMod p`, $`p`
prime, this is the mod $`p` cohomology of $`B(\mathbb{Z}/p \times \mathbb{Z}/p)`. -/
theorem finrank_classifyingSpace_prod_singularCohomology_of_natCast_card_eq_zero
    {G H : Type u} [Group G] [Finite G] [IsCyclic G] [Group H] [Finite H] [IsCyclic H]
    (hG : (Nat.card G : k) = 0) (hH : (Nat.card H : k) = 0) (d : ℕ) :
    Module.finrank k ((TopCat.of (classifyingSpace (G × H))).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) d) = d + 1 := by
  -- The monoidal unit of `ModuleCat k` is `ModuleCat.of k k`, and the homology functor applied to
  -- it is the homology of `singularChains k`, both by definition.
  have : ∀ i, Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) i).obj
      (𝟙_ (ModuleCat.{u} k))).obj (TopCat.of (classifyingSpace G))) :=
    finite_classifyingSpace_singularHomology_of_natCast_card_eq_zero k hG
  have : ∀ i, Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) i).obj
      (𝟙_ (ModuleCat.{u} k))).obj (TopCat.of (classifyingSpace H))) :=
    finite_classifyingSpace_singularHomology_of_natCast_card_eq_zero k hH
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) :=
    have := Module.Free.of_divisionRing k (𝟙_ (ModuleCat.{u} k))
    Module.Projective.of_free
  -- The comparison map `B(G × H) ⟶ BG × BH`, followed by the left unitor `𝟙_ ⊗ 𝟙_ ≅ 𝟙_` of the
  -- coefficients. Its composition uses that the monoidal unit of `ModuleCat k` is
  -- `ModuleCat.of k k` by definition. `isIso_singularHomologyMap_classifyingSpaceProdMap` is a
  -- theorem rather than an instance, so it is supplied to `asIso` explicitly.
  have e : ((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj
        (TopCat.of (classifyingSpace (G × H))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) d).obj
        (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k))).obj
        (TopCat.of (classifyingSpace G) ⊗ TopCat.of (classifyingSpace H)) :=
    @asIso _ _ _ _ _ (isIso_singularHomologyMap_classifyingSpaceProdMap G H k d) ≪≫
      (((singularHomologyFunctor (ModuleCat.{u} k) d).mapIso
        (λ_ (𝟙_ (ModuleCat.{u} k)))).app _).symm
  rw [TopCat.finrank_singularCohomology, e.toLinearEquiv.finrank_eq,
    TopCat.finrank_singularHomology_tensor]
  -- Each summand `dim Hₐ(BG; k) · dim H_b(BH; k)` is `1 · 1`, again because the monoidal unit is
  -- `ModuleCat.of k k` by definition; the antidiagonal of `d` has `d + 1` elements.
  rw [Finset.sum_congr rfl fun x _ ↦ (congrArg₂ (· * ·)
    (finrank_classifyingSpace_singularHomology_of_natCast_card_eq_zero k hG x.1)
    (finrank_classifyingSpace_singularHomology_of_natCast_card_eq_zero k hH x.2)).trans
      (one_mul 1)]
  simp

end TauCeti
