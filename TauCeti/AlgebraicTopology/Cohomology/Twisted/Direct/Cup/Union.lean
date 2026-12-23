/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup.Excisive
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the relative cup product into the union, with values in local systems

Let $`U` and $`V` be subsets of a space $`X`. The cochains of $`X` vanishing on the simplices of
$`U` and on those of $`V` ({name}`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`)
contain the relative cochains of $`(X, U \cup V)`, by a quasi-isomorphism when $`U` and $`V` are
open in $`U \cup V`, and the cup product of a relative cochain of $`(X, U)` with one of $`(X, V)`
lies in them. This gives the relative cup product

$`H^p(X, U; L) \times H^q(X, V; K) \longrightarrow H^n(X, U \cup V; N)`

for a pairing $`\mu : L \otimes K \longrightarrow N` over a commutative ring
({name}`TauCeti.LocalCoefficientSystem.directRelativeCup`).

This file shows that these constructions are natural in the local systems.

* *Small relative cochains.* A morphism $`\zeta : N \longrightarrow N'` of local systems keeps a
  cochain vanishing on the simplices of $`U` and of $`V`
  ({forward}`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexCoefficientMap`),
  functorially, and the inclusion of the relative cochains of $`(X, U \cup V)` commutes with it
  ({forward}`TauCeti.LocalCoefficientSystem.directCochainComplexToSmallRelative_naturality`).
* *The relative cup product.* For morphisms $`\eta`, $`\theta` and $`\zeta` of local systems
  compatible with the pairings, $`\mu \gg \zeta = (\eta \otimes \theta) \gg \mu'`, the image under
  $`\zeta` of $`x \smile y` is $`\eta(x) \smile \theta(y)`
  ({forward}`TauCeti.LocalCoefficientSystem.directRelativeCup_coefficient_naturality`).

## Main definitions

* {forward}`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexCoefficientMap`: change of
  coefficients on the cochains vanishing on the simplices of $`U` and of $`V`.

## Main results

* {forward}`TauCeti.LocalCoefficientSystem.directRelativeCup_coefficient_naturality`: naturality of
  the relative cup product in the coefficients.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.2, the relative cup product
  $`H^k(X, A) \times H^l(X, B) \longrightarrow H^{k+l}(X, A \cup B)` for $`A` and $`B` open, and
  Section 3.H, local coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {X : TopCat.{v}}

section SmallCoefficients

variable {R : Type u} [Ring R] {N N' N'' : LocalCoefficientSystem.{u, v, max v w} R X}
  (U V : Set X)

/-- *Change of coefficients on the cochains vanishing on the simplices of {lean}`U` and of
{lean}`V`*: a morphism $`\zeta : N \longrightarrow N'` of local systems keeps a cochain vanishing on
those simplices. -/
def smallRelativeCochainComplexCoefficientMap (ζ : N ⟶ N') :
    smallRelativeCochainComplex N U V ⟶ smallRelativeCochainComplex N' U V :=
  smallRelativeCochainComplexLift
    (smallRelativeCochainComplexι N U V ≫ cochainComplexCoefficientMap ζ) (by
    ext n c : 3
    obtain ⟨hU, hV⟩ := (exists_smallRelativeCochainComplexι_f_apply_eq_iff N U V n
      ((smallRelativeCochainComplexι N U V).f n c)).1 ⟨c, rfl⟩
    -- Restriction to `U` and to `V` commutes with the change of coefficients.
    obtain ⟨c', hc'⟩ := (exists_smallRelativeCochainComplexι_f_apply_eq_iff N' U V n
      ((cochainComplexCoefficientMap ζ).f n ((smallRelativeCochainComplexι N U V).f n c))).2
      ⟨by rw [cochainComplexPullback_coefficient_naturality_f_apply, hU, map_zero],
        by rw [cochainComplexPullback_coefficient_naturality_f_apply, hV, map_zero]⟩
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [← hc', ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      smallRelativeCochainComplexι_unionCochainComplexToSmall]
    simp)

/-- Change of coefficients on the cochains vanishing on the simplices of {lean}`U` and of {lean}`V`
is change of coefficients on the cochains of {name}`X`. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexCoefficientMap_comp_smallRelativeCochainComplexι (ζ : N ⟶ N') :
    smallRelativeCochainComplexCoefficientMap U V ζ ≫ smallRelativeCochainComplexι N' U V =
      smallRelativeCochainComplexι N U V ≫ cochainComplexCoefficientMap ζ :=
  smallRelativeCochainComplexLift_ι _ _

/-- In each degree, the inclusion into the cochains of {name}`X` commutes with change of
coefficients. -/
@[reassoc, elementwise (attr := simp)]
lemma smallRelativeCochainComplexCoefficientMap_f_comp_smallRelativeCochainComplexι_f (ζ : N ⟶ N')
    (n : ℕ) :
    (smallRelativeCochainComplexCoefficientMap U V ζ).f n ≫
        (smallRelativeCochainComplexι N' U V).f n =
      (smallRelativeCochainComplexι N U V).f n ≫ (cochainComplexCoefficientMap ζ).f n :=
  HomologicalComplex.congr_hom
    (smallRelativeCochainComplexCoefficientMap_comp_smallRelativeCochainComplexι U V ζ) n

/-- The identity of a local system induces the identity on the cochains vanishing on the simplices
of {lean}`U` and of {lean}`V`. -/
@[simp]
lemma smallRelativeCochainComplexCoefficientMap_id
    (N : LocalCoefficientSystem.{u, v, max v w} R X) :
    smallRelativeCochainComplexCoefficientMap U V (𝟙 N) = 𝟙 _ := by
  rw [← cancel_mono (smallRelativeCochainComplexι N U V)]
  simp

/-- Change of coefficients on the cochains vanishing on the simplices of {lean}`U` and of {lean}`V`
is functorial. -/
@[reassoc]
lemma smallRelativeCochainComplexCoefficientMap_comp (ζ : N ⟶ N') (ζ' : N' ⟶ N'') :
    smallRelativeCochainComplexCoefficientMap U V (ζ ≫ ζ') =
      smallRelativeCochainComplexCoefficientMap U V ζ ≫
        smallRelativeCochainComplexCoefficientMap U V ζ' := by
  rw [← cancel_mono (smallRelativeCochainComplexι N'' U V)]
  simp [cochainComplexCoefficientMap_comp]

/-- The inclusion of the relative cochains of $`(X, U \cup V)` into the cochains vanishing on the
simplices of {lean}`U` and of {lean}`V` is natural in the local system. -/
@[reassoc]
lemma directCochainComplexToSmallRelative_naturality (ζ : N ⟶ N') :
    directCochainComplexToSmallRelative N U V ≫ smallRelativeCochainComplexCoefficientMap U V ζ =
      (TopPair.ofSubset (U ∪ V)).directCochainComplexCoefficientMap ζ ≫
        directCochainComplexToSmallRelative N' U V := by
  rw [← cancel_mono (smallRelativeCochainComplexι N' U V)]
  simp

end SmallCoefficients

section Coefficients

variable {R : Type (max v w)} [CommRing R]
  {L K L' K' N N' : LocalCoefficientSystem.{max v w, v, max v w} R X} (U V : Set X)
  {μ : L ⊗ K ⟶ N} {μ' : L' ⊗ K' ⟶ N'} {η : L ⟶ L'} {θ : K ⟶ K'} {ζ : N ⟶ N'}

/-- *Naturality of the relative cup product of cochains in the coefficients*: for morphisms
{lean}`η`, {lean}`θ` and {lean}`ζ` of local systems compatible with the pairings,
$`\mu \gg \zeta = (\eta \otimes \theta) \gg \mu'`, the image under {lean}`ζ` of $`a \smile b` is
$`\eta(a) \smile \theta(b)`. -/
lemma smallRelativeCochainComplexCoefficientMap_f_directRelativeCupCochain
    (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplexCoefficientMap U V ζ).f n).hom
        (directRelativeCupCochain μ U V p q n h a b) =
      directRelativeCupCochain μ' U V p q n h
        (((TopPair.ofSubset U).directCochainComplexCoefficientMap η).f p a)
        (((TopPair.ofSubset V).directCochainComplexCoefficientMap θ).f q b) := by
  refine smallRelativeCochainComplexι_f_injective N' U V n ?_
  simp [cochainComplexCoefficientMap_f_cupCochain hμ]

/-- *Naturality of the relative cup product in the coefficients*: for morphisms {lean}`η`, {lean}`θ`
and {lean}`ζ` of local systems compatible with the pairings,
$`\mu \gg \zeta = (\eta \otimes \theta) \gg \mu'`, the image under {lean}`ζ` of $`x \smile y` is
$`\eta(x) \smile \theta(y)`. -/
theorem directRelativeCup_coefficient_naturality (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ')
    {U V : Set X} (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    ((TopPair.ofSubset (U ∪ V)).directCohomologyCoefficientMap ζ n).hom
        (directRelativeCup μ hU hV p q n h x y) =
      directRelativeCup μ' hU hV p q n h
        (((TopPair.ofSubset U).directCohomologyCoefficientMap η p).hom x)
        (((TopPair.ofSubset V).directCohomologyCoefficientMap θ q).hom y) := by
  have := quasiIso_directCochainComplexToSmallRelative'.{v, w, w} N' hU hV
  refine (ModuleCat.mono_iff_injective
    (homologyMap (directCochainComplexToSmallRelative.{max v w, v, w} N' U V) n)).1
      inferInstance ?_
  -- The inclusion into the cochains vanishing on `U` and on `V` commutes with `ζ` in cohomology.
  have e := homologyMap_comp (directCochainComplexToSmallRelative.{max v w, v, w} N U V)
    (smallRelativeCochainComplexCoefficientMap U V ζ) n
  rw [directCochainComplexToSmallRelative_naturality, homologyMap_comp] at e
  rw [← ModuleCat.comp_apply, TopPair.directCohomologyCoefficientMap, e, ModuleCat.comp_apply,
    homologyMap_directRelativeCup, homologyMap_directRelativeCup]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (smallRelativeCochainComplexCoefficientMap_f_directRelativeCupCochain U V hμ) p q n h x y

end Coefficients

end TauCeti.LocalCoefficientSystem
