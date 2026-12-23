/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EulerCharacteristic
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents
public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.LocalCoefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coinvariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The column $`p = 0` of the Serre spectral sequence as monodromy coinvariants

Let $`p : E \longrightarrow B` be a Serre fibration and $`C \subseteq B` a path-connected CW
complex, with a point $`b`. The fundamental group $`\pi_1(C, b)` acts on the homology
$`H_q(p^{-1}(b); R)` of the fibre over $`b` by transport along loops, the monodromy of the local
system of fibre homology ({name}`TauCeti.TopCat.serreFiberLocalSystemOn`). This file identifies the
column $`p = 0` of the second page of the Serre spectral sequence of $`p` with the coinvariants of
this action,

$`E^2_{0,q} \cong H_q(p^{-1}(b); R)_{\pi_1(C, b)}`

({forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`), the classical
reading of $`E^2_{0,q} = H_0(C; H_q(F))` over a connected base. It is the composite of the
identification of the column with zeroth homology with local coefficients
({name}`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`), which is relative
to the empty base of the complex, and the computation of zeroth homology with local coefficients of
a path-connected space as monodromy coinvariants
({name}`TauCeti.LocalCoefficientSystem.twistedHomology₀IsoCoinvariants`).

On the first page, the column is the fibre homology over the $`0`-skeleton,
$`E^1_{0,q} = H_q(p^{-1}(X^0); R)`. The map from it to the coinvariants
({forward}`TauCeti.TopCat.serreZeroChainsToCoinvariants`), through which the identification is
induced
({forward}`TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom`),
sends the class of a fibre homology class $`a` over a point $`y` of the $`0`-skeleton to the
coinvariant class of its transport $`\tau_{\gamma} a` along any path $`\gamma` from $`y` to $`b` in
$`C`
({forward}`TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants`).
The input is the cellular–singular comparison in degree zero on the class of a coefficient
({name}`TauCeti.ιTwistedHomology₀_comp_twistedCellularSingularHomologyIso_hom`).

In the row $`q = 0` the monodromy is a permutation action. A loop at $`b` in $`C` sends the class of
a point $`e_0` of the fibre in $`H_0(p^{-1}(b); R)` to the class of the end point of a lift of the
loop starting at $`e_0`
({forward}`TauCeti.TopCat.monodromyRepresentation_serreFiberLocalSystemOn_zero_apply`), so the
augmentation is invariant
({forward}`TauCeti.TopCat.singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn`).
When every point of the fibre over $`b` is joined to a fixed one by a path of $`p^{-1}(C)`, the
action is transitive on the classes of the points, and the augmentation identifies the coinvariants
with $`R` ({forward}`TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv`): then
$`E^2_{0,0} \cong R` ({forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoOfJoinedIn`),
although $`H_0` of the fibre can be much larger.

## Main definitions

* {forward}`TauCeti.TopCat.serreZeroChainsToCoinvariants`: the map
  $`H_q(p^{-1}(X^0); R) \longrightarrow H_q(p^{-1}(b); R)_{\pi_1}`.
* {forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`: $`E^2_{0,q}` is the
  module of coinvariants of the monodromy action on the fibre homology over $`b`.
* {forward}`TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv`: the coinvariants of
  $`H_0(p^{-1}(b); R)` are $`R` when the fibre over $`b` lies in one path component of $`p^{-1}(C)`.
* {forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoOfJoinedIn`: in that case
  $`E^2_{0,0} \cong R`.

## Main results

* {forward}`TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants`:
  a fibre homology class over a point of the $`0`-skeleton goes to the coinvariant class of its
  transport to $`b`.
* {forward}`TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom`:
  the identification of $`E^2_{0,q}` with the coinvariants is induced by this map on the first page.
* {forward}`TauCeti.TopCat.monodromyRepresentation_serreFiberLocalSystemOn_zero_apply`: a loop sends
  the class of a point of the fibre to the class of the end of a lift of the loop.
* {forward}`TauCeti.TopCat.singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn`:
  the augmentation of $`H_0(p^{-1}(b); R)` is invariant under the monodromy.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H (zeroth homology with local coefficients as coinvariants).
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (C : Set B) [CWComplex C]
  [PathConnectedSpace C] (R : Type u) [CommRing R] (hp : serreFibrations p) (b : C) (q : ℕ)

/-- The map from the fibre homology over the $`0`-skeleton of a path-connected CW complex {lean}`C`,
the column $`E^1_{0,q} = H_q(p^{-1}(X^0); R)` of the first page of the Serre spectral sequence, to
the coinvariants of the monodromy action of $`\pi_1(C, b)` on the fibre homology over {lean}`b`. It
sends the class of a fibre homology class over a point of the $`0`-skeleton to the coinvariant class
of its transport to {lean}`b`
({forward}`TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants`).
-/
def serreZeroChainsToCoinvariants :
    (preimageSkeletonPair p C 0).singularHomology (ModuleCat.of R R) q ⟶
      ModuleCat.of R (LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn C R hp q) b).Coinvariants :=
  (serreZeroChainsIso C R hp q).hom ≫
    cokernel.π (twistedCellularDifferential.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0) ≫
    (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp q)).inv ≫
    (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp q) 0).hom ≫
    (twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).inv ≫
    (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q)
      b).hom

/-- *A fibre homology class over the $`0`-skeleton goes to the coinvariant class of its transport.*
For a point {lean}`y` of the $`0`-skeleton of {lean}`C` and a path {lean}`γ` from {lean}`y` to
{lean}`b` in {lean}`C`, the map {name}`TauCeti.TopCat.serreZeroChainsToCoinvariants` sends the class
in $`H_q(p^{-1}(X^0); R)` of a fibre homology class $`a` over {lean}`y` to the coinvariant class of
the transport of $`a` along {lean}`γ`. -/
@[reassoc]
theorem fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsToCoinvariants
    (y : skeletonObj C 1)
    (γ : Path (Set.inclusion (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y) b) :
    fiberHomologyToPreimageSkeletonZero p C R q y.property ≫
        serreZeroChainsToCoinvariants C R hp b q =
      fiberHomologyTransport hp (ModuleCat.of R R) q (γ.map continuous_subtypeVal) ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
          (FundamentalGroupoid.mk (b : B))).inv ≫ ModuleCat.ofHom (Representation.Coinvariants.mk
            (LocalCoefficientSystem.monodromyRepresentation
              (serreFiberLocalSystemOn C R hp q) b)) := by
  -- The cellular–singular comparison in degree zero sends the class of a fibre homology class over
  -- `y` to its class with local coefficients, whose coinvariant class is that of its transport.
  have key := ιTwistedHomology₀_comp_twistedCellularSingularHomologyIso_hom C
    (serreFiberLocalSystemOn C R hp q) y =≫
      ((twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).inv ≫
        (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q)
          b).hom)
  simp only [Category.assoc] at key
  have hπ : LocalCoefficientSystem.ιTwistedHomology₀ (serreFiberLocalSystemOn C R hp q)
        (Set.inclusion (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y) ≫
        (complexBasePair C).twistedHomologyπ (serreFiberLocalSystemOn C R hp q) 0 ≫
        (twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).inv ≫
        (LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q)
          b).hom =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (FundamentalGroupoid.mk (y : B))).hom ≫
        fiberHomologyTransport hp (ModuleCat.of R R) q (γ.map continuous_subtypeVal) ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
          (FundamentalGroupoid.mk (b : B))).inv ≫ ModuleCat.ofHom (Representation.Coinvariants.mk
            (LocalCoefficientSystem.monodromyRepresentation
              (serreFiberLocalSystemOn C R hp q) b)) := by
    rw [← twistedHomologyIsoComplexBasePair_hom, Iso.hom_inv_id_assoc]
    refine (LocalCoefficientSystem.ιTwistedHomology₀_isoCoinvariants_hom_of_path
      (serreFiberLocalSystemOn C R hp q) b _ γ).trans ?_
    -- On the class of a path, the restriction of the local system of fibre homology to `C` acts
    -- by transport along the image of the path in `B` (`LocalCoefficientSystem.pullback_obj_map`).
    exact (congrArg (· ≫ _) (serreFiberLocalSystem_map_mk hp (ModuleCat.of R R) q
      (b₀ := FundamentalGroupoid.mk (y : B)) (b₁ := FundamentalGroupoid.mk (b : B))
      (γ.map continuous_subtypeVal))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  rw [serreZeroChainsToCoinvariants,
    fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom_assoc,
    fiberHomologyToTwistedZeroChains_def, twistedZeroCellChain_def]
  -- The cellular chain group in degree zero is the relative homology of `skeletonPair C 0` only up
  -- to unfolding, so the composites are matched by unification.
  erw [Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (key.trans hπ)).trans ?_
  exact Iso.inv_hom_id_assoc _ _

/-- *The column $`p = 0` of the second page of the Serre spectral sequence is the module of
monodromy coinvariants.* For a Serre fibration $`p : E \longrightarrow B` and a path-connected CW
complex $`C \subseteq B` with a point {lean}`b`, the object $`E^2_{0,q}` of the second page
(numbered $`3`) of the Serre spectral sequence over {lean}`C`, at $`pq = (a, b')` with $`b' = -1`
and $`a + b' = -q`, is the module of coinvariants $`H_q(p^{-1}(b); R)_{\pi_1(C, b)}` of the action
of the fundamental group by transport. It is induced by
{name}`TauCeti.TopCat.serreZeroChainsToCoinvariants` on the first page
({forward}`TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom`).
-/
def serreSpectralSequenceSecondPageXZeroIsoCoinvariants (pq : ℤ × ℤ) (hb : pq.2 = -1)
    (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p R).page 3).X pq ≅
      ModuleCat.of R (LocalCoefficientSystem.monodromyRepresentation
        (serreFiberLocalSystemOn C R hp q) b).Coinvariants :=
  serreSpectralSequenceSecondPageXZeroIsoTwistedHomology C R hp q pq hb ha ≪≫
    (twistedHomologyIsoComplexBasePair.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0).symm ≪≫
    LocalCoefficientSystem.twistedHomology₀IsoCoinvariants (serreFiberLocalSystemOn C R hp q) b

/-- Under {name}`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`, the projection
of the first page onto the second is the map {name}`TauCeti.TopCat.serreZeroChainsToCoinvariants`
from the fibre homology over the $`0`-skeleton to the monodromy coinvariants. -/
@[reassoc]
lemma homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCoinvariants_hom (pq : ℤ × ℤ)
    (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p R).page 2).homologyπ pq ≫
        ((serreSpectralSequence C p R).iso 2 3 pq rfl le_rfl).hom ≫
        (serreSpectralSequenceSecondPageXZeroIsoCoinvariants C R hp b q pq hb ha).hom =
      ((serreSpectralSequence C p R).page 2).iCycles pq ≫
        (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton p) pq pq.2 (pq.2 + 1) rfl rfl _ rfl q ha).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) q)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair 0 pq.2 (by lia))) ≫
        serreZeroChainsToCoinvariants C R hp b q := by
  rw [serreSpectralSequenceSecondPageXZeroIsoCoinvariants, Iso.trans_hom, Iso.trans_hom,
    homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom_assoc,
    Iso.symm_hom, serreZeroChainsToCoinvariants]

/-! ### The row $`q = 0` -/

section RowZero

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (C : Set B) (R : Type u) [CommRing R]
  (hp : serreFibrations p)

/-- The augmentation of $`H_0(p^{-1}(b); R)`, read on the fibre of the local system of fibre
homology, sends the class of a point of the fibre on the coefficient {lean}`r` to {lean}`r`. -/
theorem serreFiberLocalSystemObjIso_hom_singularHomology₀ε_inv_apply {b : B} (e : p.fiber b)
    (r : R) :
    ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk b)).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk b)).inv
          ((singularHomology₀Section (ModuleCat.of R R) e).hom r)) = r := by
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
  exact singularHomology₀Section_singularHomology₀ε_apply R (p.fiber b) (ModuleCat.of R R) e r

variable {C R} in
/-- Two linear maps out of the fibre over $`b \in C` of the local system of $`H_0` of the fibres
agree as soon as they agree on the class of every point of the fibre of {lean}`p` over {lean}`b`,
with coefficient $`1`: these classes span $`H_0(p^{-1}(b); R)`. -/
theorem serreFiberLocalSystemOn_zero_linearMap_ext {b : C} {M : Type u} [AddCommGroup M]
    [Module R M] {f g : (serreFiberLocalSystemOn C R hp 0).obj (.mk b) →ₗ[R] M}
    (h : ∀ e : p.fiber b,
      f ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e).hom 1)) =
        g ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e).hom 1))) :
    f = g := by
  have key : (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv ≫
      ModuleCat.ofHom f =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv ≫ ModuleCat.ofHom g :=
    singularHomology₀_hom_ext (X := p.fiber b) _ fun e ↦
      ModuleCat.hom_ext (LinearMap.ext_ring (h e))
  exact congrArg ModuleCat.Hom.hom ((cancel_epi _).1 key)

/-- *The monodromy on the classes of the points of the fibre.* Let {lean}`δ` be a loop at {lean}`b`
in $`C \subseteq B`, and {lean}`γ` a path of {lean}`E` lifting it, from a point {lean}`e₀` to a
point {lean}`e₁` of the fibre over {lean}`b`. Then the monodromy action of the class of {lean}`δ` on
$`H_0(p^{-1}(b); R)` sends the class of {lean}`e₀` to the class of {lean}`e₁`. -/
theorem monodromyRepresentation_serreFiberLocalSystemOn_zero_apply {b : C} (δ : Path b b)
    {e₀ e₁ : p.fiber b} (γ : Path e₀.val e₁.val) (hγ : ∀ t, p (γ t) = δ t) (r : R) :
    LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e₁).hom r) := by
  -- The local system `serreFiberLocalSystemOn` restricts the local system of fibre homology along
  -- the inclusion of `C`, so the class of `δ` acts by transport along its image in `B`.
  have h := (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv_hom_id_assoc
    (fiberHomologyTransport hp (ModuleCat.of R R) 0 (δ.map continuous_subtypeVal) ≫
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv)
  rw [← serreFiberLocalSystem_map_mk hp (ModuleCat.of R R) 0 (b₀ := .mk (b : B))
    (b₁ := .mk (b : B))] at h
  have h' := congrArg (· ≫ (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv)
    (singularHomology₀Section_comp_fiberHomologyTransport hp (ModuleCat.of R R)
      (δ.map continuous_subtypeVal) γ hγ e₀.property e₁.property)
  simp only [Category.assoc, ← h] at h'
  exact ConcreteCategory.congr_hom h' r

/-- *The monodromy permutes the classes of the points of the fibre.* Every element of $`\pi_1(C, b)`
sends the class in $`H_0(p^{-1}(b); R)` of a point of the fibre to the class of another point, the
end of a lift of a loop representing it. -/
theorem exists_monodromyRepresentation_serreFiberLocalSystemOn_zero_apply {b : C}
    (g : FundamentalGroup (_root_.TopCat.of C) b) (e₀ : p.fiber b) :
    ∃ e₁ : p.fiber b, ∀ r : R,
      LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b g
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e₁).hom r) := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with | mk δ => ?_
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift_of_mem_serreFibrations hp
    ((δ.map continuous_subtypeVal).cast e₀.property rfl)
  have hΓ' (t) : p (Γ t) = δ t := congrFun hΓ t
  exact ⟨⟨Γ 1, (hΓ' 1).trans (by simp)⟩,
    monodromyRepresentation_serreFiberLocalSystemOn_zero_apply C R hp δ (e₀ := e₀)
      ⟨Γ, hΓ0, rfl⟩ hΓ'⟩

/-- *The augmentation is invariant under the monodromy.* The augmentation $`H_0(p^{-1}(b); R) \to R`
is unchanged by the action of $`\pi_1(C, b)`, which permutes the classes of the points of the fibre.
-/
theorem singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn {b : C}
    (g : FundamentalGroup (_root_.TopCat.of C) b) :
    ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom ∘ₗ
        LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b g =
      ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom := by
  -- Both sides are `1` on the class of every point of the fibre.
  refine serreFiberLocalSystemOn_zero_linearMap_ext hp fun e₀ ↦ ?_
  obtain ⟨e₁, he₁⟩ :=
    exists_monodromyRepresentation_serreFiberLocalSystemOn_zero_apply C R hp g e₀
  -- The fibre of `serreFiberLocalSystemOn` is that of `serreFiberLocalSystem` only up to unfolding,
  -- which `rw` does not see through on the class of a point, so the steps are chained.
  exact (LinearMap.comp_apply _ _ _).trans <| (congrArg _ (he₁ 1)).trans <|
    (serreFiberLocalSystemObjIso_hom_singularHomology₀ε_inv_apply R hp e₁ 1).trans
      (serreFiberLocalSystemObjIso_hom_singularHomology₀ε_inv_apply R hp e₀ 1).symm

variable {C R} in
/-- Two points of the fibre over {lean}`b` joined by a path of $`p^{-1}(C)` have the same
coinvariant class: the path projects to a loop at {lean}`b` in {lean}`C`, whose class sends one to
the other. -/
private theorem mk_serreFiberLocalSystemObjIso_inv_eq {b : C} {e₀ e₁ : p.fiber b}
    (h : JoinedIn (p ⁻¹' C) e₀.val e₁.val) (r : R) :
    Representation.Coinvariants.mk
        (LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b)
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₁).hom r)) =
      Representation.Coinvariants.mk
        (LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0) b)
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) := by
  let γ := h.somePath
  let δ : Path b b :=
    { toFun t := ⟨p (γ t), h.somePath_mem t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext ((congrArg p γ.source).trans e₀.property)
      target' := Subtype.ext ((congrArg p γ.target).trans e₁.property) }
  rw [← monodromyRepresentation_serreFiberLocalSystemOn_zero_apply C R hp δ γ (fun _ ↦ rfl) r]
  exact Representation.Coinvariants.mk_self_apply _ _ _

/-- *The coinvariants of the fibre components.* Let {lean}`e₀` be a point of the fibre of {lean}`p`
over a point {lean}`b` of $`C \subseteq B`, joined to every point of this fibre by a path of
$`p^{-1}(C)`. Then the augmentation identifies the module of coinvariants of the monodromy action of
$`\pi_1(C, b)` on $`H_0(p^{-1}(b); R)` with {lean}`R`: the monodromy permutes the classes of the
points of the fibre, which span $`H_0(p^{-1}(b); R)`, and it permutes them transitively. This is the
classical $`H_0(C; H_0(F)) \cong R` for a fibration whose total space is path-connected. -/
noncomputable def serreFiberZeroCoinvariantsLinearEquiv {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) :
    (LocalCoefficientSystem.monodromyRepresentation (serreFiberLocalSystemOn C R hp 0)
      b).Coinvariants ≃ₗ[R] R :=
  .ofLinearMap
    (Representation.Coinvariants.lift _
      ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).hom ≫
        (p.fiber b).singularHomology₀ε (ModuleCat.of R R)).hom
      (singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn C R hp))
    (Representation.Coinvariants.mk _ ∘ₗ (singularHomology₀Section (ModuleCat.of R R) e₀ ≫
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv).hom)
    (LinearMap.ext_ring ((Representation.Coinvariants.lift_mk _ _
      (singularHomology₀ε_comp_monodromyRepresentation_serreFiberLocalSystemOn C R hp) _).trans
      (serreFiberLocalSystemObjIso_hom_singularHomology₀ε_inv_apply R hp e₀ 1)))
    (Representation.Coinvariants.hom_ext <| serreFiberLocalSystemOn_zero_linearMap_ext hp fun e ↦
      -- On the class of a point `e`, both sides give the coinvariant class of `e₀`. As above, the
      -- steps are chained rather than rewritten.
      (LinearMap.comp_apply _ _ _).trans <| (LinearMap.comp_apply _ _ _).trans <|
        (congrArg _ ((Representation.Coinvariants.lift_mk _ _ _ _).trans
          (serreFiberLocalSystemObjIso_hom_singularHomology₀ε_inv_apply R hp e 1))).trans
          (mk_serreFiberLocalSystemObjIso_inv_eq hp (h e) (1 : R)).symm)

/-- {name}`TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv` sends the coinvariant class of a
point of the fibre on the coefficient {lean}`r` to {lean}`r`. -/
theorem serreFiberZeroCoinvariantsLinearEquiv_mk {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) (e : p.fiber b) (r : R) :
    serreFiberZeroCoinvariantsLinearEquiv C R hp e₀ h (Representation.Coinvariants.mk _
      ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
        ((singularHomology₀Section (ModuleCat.of R R) e).hom r))) = r := by
  rw [serreFiberZeroCoinvariantsLinearEquiv, LinearEquiv.coe_ofLinearMap]
  exact (Representation.Coinvariants.lift_mk _ _ _ _).trans
    (serreFiberLocalSystemObjIso_hom_singularHomology₀ε_inv_apply R hp e r)

/-- The inverse of {name}`TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv` sends {lean}`r` to
the coinvariant class of {lean}`e₀` on the coefficient {lean}`r`. -/
theorem serreFiberZeroCoinvariantsLinearEquiv_symm_apply {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) (r : R) :
    (serreFiberZeroCoinvariantsLinearEquiv C R hp e₀ h).symm r =
      Representation.Coinvariants.mk _
        ((serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 (.mk (b : B))).inv
          ((singularHomology₀Section (ModuleCat.of R R) e₀).hom r)) :=
  (LinearEquiv.symm_apply_eq _).2 (serreFiberZeroCoinvariantsLinearEquiv_mk C R hp e₀ h e₀ r).symm

variable [T2Space B] [CWComplex C] [PathConnectedSpace C]

/-- *The object $`E^2_{0,0}` of the Serre spectral sequence when the fibre lies in one path
component.* If a point {lean}`e₀` of the fibre over $`b \in C` is joined to every point of this
fibre by a path of $`p^{-1}(C)`, then $`E^2_{0,0} \cong R`: it is the module of monodromy
coinvariants ({name}`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCoinvariants`), which the
augmentation identifies with {lean}`R`
({name}`TauCeti.TopCat.serreFiberZeroCoinvariantsLinearEquiv`). -/
noncomputable def serreSpectralSequenceSecondPageXZeroIsoOfJoinedIn {b : C} (e₀ : p.fiber b)
    (h : ∀ e : p.fiber b, JoinedIn (p ⁻¹' C) e₀.val e.val) (pq : ℤ × ℤ) (hb : pq.2 = -1)
    (ha : pq.1 + pq.2 = 0) :
    ((serreSpectralSequence C p R).page 3).X pq ≅ ModuleCat.of R R :=
  serreSpectralSequenceSecondPageXZeroIsoCoinvariants C R hp b 0 pq hb (by simpa using ha) ≪≫
    (serreFiberZeroCoinvariantsLinearEquiv C R hp e₀ h).toModuleIso

end RowZero

end TopCat

end TauCeti
