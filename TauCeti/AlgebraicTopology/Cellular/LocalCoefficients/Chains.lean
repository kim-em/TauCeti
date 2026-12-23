/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular chain complex with local coefficients

Let $`C \subseteq X` be a relative CW complex with skeleta
$`X^n = \operatorname{skeletonLT}(C, n + 1)` and base $`X^{-1} = \operatorname{skeletonLT}(C, 0)`,
and let $`L` be a local coefficient system on $`C`. Restricting $`L` to the skeleta
({forward}`TauCeti.skeletonSystem`), the relative twisted homology groups $`H_n(X^n, X^{n-1}; L)`
with the connecting morphisms of the triples $`(X^{n+1}, X^n, X^{n-1})` of consecutive skeleta form
a chain complex ({forward}`TauCeti.twistedCellularChainComplex`), the cellular chain complex of $`C`
with coefficients in $`L`. It is the local-coefficient form of {name}`TauCeti.cellularChainComplex`.

Consecutive differentials compose to zero for the same reason as for constant coefficients: the
triple connecting morphism factors as the connecting morphism
$`H_{n+1}(X^{n+1}, X^n; L) \to H_n(X^n; L)` of the pair $`(X^{n+1}, X^n)` followed by
$`H_n(X^n; L) \to H_n(X^n, X^{n-1}; L)`
({forward}`TauCeti.twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ`), and
$`H_{n+1}(X^{n+1}; L) \to H_{n+1}(X^{n+1}, X^n; L) \to H_n(X^n; L)` are consecutive maps in the long
exact sequence of that pair. The only new ingredient is the canonical comparison between restricting
$`L` to $`X^{n+1}` and then to $`X^n`, and restricting it to $`X^n` directly
({forward}`TauCeti.skeletonPairSubspaceSystemIso`).

The homology of this complex is computed in
{module -checked}`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology`. With coefficients
in the local system of fibre homology of a fibration over a CW complex, this homology is the group
$`H_p(B; H_q(F))` of the second page of the Serre spectral sequence.

## Main definitions

* {forward}`TauCeti.skeletonSystem` applied to $`C`, $`L` and $`n`: the restriction of $`L` to the
  stage $`\operatorname{skeletonLT}(C, n)`.
* {forward}`TauCeti.twistedCellularChainGroup` applied to $`C`, $`L` and $`n`: the group
  $`H_n(X^n, X^{n-1}; L)`.
* {forward}`TauCeti.twistedCellularDifferential` applied to $`C`, $`L` and $`n`: the connecting
  morphism of the triple $`(X^{n+1}, X^n, X^{n-1})`.
* {forward}`TauCeti.twistedCellularChainComplex` applied to $`C` and $`L`: the cellular chain
  complex with coefficients in $`L`.
* {forward}`TauCeti.twistedCellularChainComplexHomologyZeroIso` applied to $`C` and $`L`: its
  homology in degree zero is the cokernel of the cellular differential out of the $`1`-cells.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2 and Section 3.H.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {R : Type u} [Ring R] {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-- The restriction of a local coefficient system {lean}`L` on a relative CW complex {lean}`C` to
the stage $`\operatorname{skeletonObj}(C, n) = \operatorname{skeletonLT}(C, n)` of its skeletal
filtration, that is, its pullback along the inclusion. -/
abbrev skeletonSystem (n : ℕ) : LocalCoefficientSystem.{u, w, max w v} R (skeletonObj C n) :=
  (LocalCoefficientSystem.pullback
    (ContinuousMap.inclusion (skeletonLT C (n : ℕ∞)).subset_complex)).obj L

/-- Restricting {lean}`skeletonSystem C L (n + 1)` further to the subspace {lean}`skeletonLT C n` of
the skeletal pair $`(X^n, X^{n-1})` gives {lean}`skeletonSystem C L n`: both are pullbacks of
{lean}`L` along the same inclusion. -/
def skeletonPairSubspaceSystemIso (n : ℕ) :
    (skeletonPair C n).subspaceSystem (skeletonSystem C L (n + 1)) ≅ skeletonSystem C L n :=
  ((LocalCoefficientSystem.pullbackCompIso (R := R) (Y := skeletonObj C (n + 1))
    (Z := TopCat.of C) (skeletonPair C n).map.hom
    (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)).app L).symm

lemma skeletonPairSubspaceSystemIso_def (n : ℕ) :
    skeletonPairSubspaceSystemIso C L n =
      ((LocalCoefficientSystem.pullbackCompIso (R := R) (Y := skeletonObj C (n + 1))
        (Z := TopCat.of C) (skeletonPair C n).map.hom
        (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)).app L).symm :=
  (rfl)

/-- The coefficient identification {name}`TauCeti.skeletonPairSubspaceSystemIso` is the identity on
every fibre. -/
@[simp]
lemma skeletonPairSubspaceSystemIso_hom_app (n : ℕ) (x : FundamentalGroupoid (skeletonObj C n)) :
    (skeletonPairSubspaceSystemIso C L n).hom.app x = 𝟙 _ :=
  LocalCoefficientSystem.pullbackCompIso_inv_app_app (Y := skeletonObj C (n + 1))
    (Z := TopCat.of C) (skeletonPair C n).map.hom
    (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex) L x

/-- The inverse of the coefficient identification {name}`TauCeti.skeletonPairSubspaceSystemIso` is
the identity on every fibre. -/
@[simp]
lemma skeletonPairSubspaceSystemIso_inv_app (n : ℕ) (x : FundamentalGroupoid (skeletonObj C n)) :
    (skeletonPairSubspaceSystemIso C L n).inv.app x = 𝟙 _ :=
  LocalCoefficientSystem.pullbackCompIso_hom_app_app (Y := skeletonObj C (n + 1))
    (Z := TopCat.of C) (skeletonPair C n).map.hom
    (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex) L x

/-- The cellular chain group of a relative CW complex in degree {lean}`n` with coefficients in a
local system {lean}`L`: the relative twisted homology $`H_n(X^n, X^{n-1}; L)` of the pair of
consecutive skeleta. -/
abbrev twistedCellularChainGroup (n : ℕ) : ModuleCat.{max w v} R :=
  (skeletonPair C n).twistedHomology (skeletonSystem C L (n + 1)) n

/-- The cellular differential $`H_{n+1}(X^{n+1}, X^n; L) \to H_n(X^n, X^{n-1}; L)` with coefficients
in a local system: the connecting morphism of the triple $`(X^{n+1}, X^n, X^{n-1})` of consecutive
skeleta, followed by the identification of the coefficients
{name}`TauCeti.skeletonPairSubspaceSystemIso`. -/
def twistedCellularDifferential (n : ℕ) :
    twistedCellularChainGroup C L (n + 1) ⟶ twistedCellularChainGroup C L n :=
  (skeletonTriple C n).twistedHomologyδ (skeletonSystem C L (n + 1 + 1)) (n + 1) n ≫
    (skeletonPair C n).twistedHomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C L (n + 1)).hom n

/-- The cellular differential is the connecting morphism of the triple of consecutive skeleta,
followed by the coefficient identification. -/
lemma twistedCellularDifferential_def (n : ℕ) :
    twistedCellularDifferential C L n =
      (skeletonTriple C n).twistedHomologyδ (skeletonSystem C L (n + 1 + 1)) (n + 1) n ≫
        (skeletonPair C n).twistedHomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).hom n :=
  (rfl)

/-- The cellular differential is the connecting morphism $`H_{n+1}(X^{n+1}, X^n; L) \to H_n(X^n; L)`
of the pair $`(X^{n+1}, X^n)`, followed by the map $`H_n(X^n; L) \to H_n(X^n, X^{n-1}; L)` and the
coefficient identification. -/
lemma twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ (n : ℕ) :
    twistedCellularDifferential C L n =
      (skeletonPair C (n + 1)).twistedHomologyδ (skeletonSystem C L (n + 1 + 1)) (n + 1) n rfl ≫
        (skeletonPair C n).twistedHomologyπ
          ((skeletonPair C (n + 1)).subspaceSystem (skeletonSystem C L (n + 1 + 1))) n ≫
        (skeletonPair C n).twistedHomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).hom n := by
  rw [twistedCellularDifferential,
    (skeletonTriple C n).twistedHomologyδ_eq_comp_twistedHomologyπ _ (n + 1) n rfl]
  exact Category.assoc _ _ _

/-- The map $`H_{n+1}(X^{n+1}; L) \to H_{n+1}(X^{n+1}, X^n; L)`, after the coefficient
identification, followed by the connecting morphism of the pair $`(X^{n+1}, X^n)` is zero. -/
@[reassoc]
private lemma twistedHomologyπ_comp_coefficientMap_comp_twistedHomologyδ (n : ℕ) :
    ((skeletonPair C (n + 1)).twistedHomologyπ
        ((skeletonPair C (n + 1 + 1)).subspaceSystem (skeletonSystem C L (n + 1 + 1 + 1))) (n + 1) ≫
      (skeletonPair C (n + 1)).twistedHomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1 + 1)).hom (n + 1)) ≫
      (skeletonPair C (n + 1)).twistedHomologyδ (skeletonSystem C L (n + 1 + 1)) (n + 1) n rfl =
      0 := by
  have := (skeletonPair C (n + 1)).twistedHomologyπ_comp_twistedHomologyCoefficientMap
    (skeletonPairSubspaceSystemIso C L (n + 1 + 1)).hom (n + 1)
  -- The ambient space of the pair `(Xⁿ⁺¹, Xⁿ)` is the subspace of the next pair only up to
  -- unfolding `MorphismProperty.Arrow.mk`, so `erw` is needed to match the composites.
  erw [this, Category.assoc,
    (skeletonPair C (n + 1)).twistedHomologyπ_comp_twistedHomologyδ _ (n + 1) n rfl, comp_zero]

/-- Two consecutive cellular differentials with local coefficients compose to zero. -/
@[reassoc (attr := simp)]
lemma twistedCellularDifferential_comp_twistedCellularDifferential (n : ℕ) :
    twistedCellularDifferential C L (n + 1) ≫ twistedCellularDifferential C L n = 0 := by
  rw [twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ,
    twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ]
  simp only [Category.assoc]
  -- As above, the middle composite is only matched up to unfolding the pair constructors.
  erw [twistedHomologyπ_comp_coefficientMap_comp_twistedHomologyδ_assoc C L n, zero_comp,
    comp_zero]

/-- The cellular chain complex of a relative CW complex {lean}`C` with coefficients in a local
system {lean}`L` on {lean}`C`. -/
def twistedCellularChainComplex : ChainComplex (ModuleCat.{max w v} R) ℕ :=
  ChainComplex.of (twistedCellularChainGroup C L) (twistedCellularDifferential C L)
    (twistedCellularDifferential_comp_twistedCellularDifferential C L)

/-- The objects of the cellular chain complex with local coefficients are the cellular chain
groups. -/
@[simp]
lemma twistedCellularChainComplex_X (n : ℕ) :
    (twistedCellularChainComplex C L).X n = twistedCellularChainGroup C L n := (rfl)

/-- The differentials of the cellular chain complex with local coefficients are the cellular
differentials, transported across {name}`TauCeti.twistedCellularChainComplex_X`. -/
@[simp]
lemma twistedCellularChainComplex_d (n : ℕ) :
    (twistedCellularChainComplex C L).d (n + 1) n =
      eqToHom (twistedCellularChainComplex_X C L (n + 1)) ≫ twistedCellularDifferential C L n ≫
        eqToHom (twistedCellularChainComplex_X C L n).symm := by
  -- The object equations hold by definition, so both transports are identities; the body of
  -- `twistedCellularChainComplex` is not exposed, so reducing its differential needs an `unfold`.
  have h : ∀ m : ℕ, twistedCellularChainComplex_X C L m = rfl := fun _ ↦ Subsingleton.elim _ _
  rw [h (n + 1), h n]
  unfold twistedCellularChainComplex
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ChainComplex.of_d _ _ n

/-- The cellular homology in degree zero with local coefficients is the cokernel of the cellular
differential out of the $`1`-cells. -/
def twistedCellularChainComplexHomologyZeroIso :
    (twistedCellularChainComplex C L).homology 0 ≅ cokernel (twistedCellularDifferential C L 0) :=
  (twistedCellularChainComplex C L).homologyZeroIsoCokernel ≪≫
    cokernelIsoOfEq (twistedCellularChainComplex_d C L 0) ≪≫ cokernelEpiComp _ _ ≪≫
    cokernelCompIsIso _ _

/-- Under {name}`TauCeti.twistedCellularChainComplexHomologyZeroIso`, the projection of the cycles
onto the cellular homology in degree zero is the projection of the cellular chains onto the cokernel
of the cellular differential out of the $`1`-cells, read across
{name}`TauCeti.twistedCellularChainComplex_X`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_twistedCellularChainComplexHomologyZeroIso_hom :
    (twistedCellularChainComplex C L).homologyπ 0 ≫
        (twistedCellularChainComplexHomologyZeroIso C L).hom =
      (twistedCellularChainComplex C L).iCycles 0 ≫ eqToHom (twistedCellularChainComplex_X C L 0) ≫
        cokernel.π (twistedCellularDifferential C L 0) := by
  simp [twistedCellularChainComplexHomologyZeroIso]

end TauCeti
