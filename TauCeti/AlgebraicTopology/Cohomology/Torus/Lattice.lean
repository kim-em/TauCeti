/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.LinearAlgebra.FreeModule.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The first cohomology of a lattice quotient

Let $`L` be a discrete additive subgroup of a simply connected topological additive commutative
group $`E`, for instance a lattice in a finite-dimensional real or complex vector space, and let
$`E / L` be the orbit space {name}`AddAction.orbitRel.Quotient` of $`L` acting on $`E`. For every
abelian group $`M`, the first singular cohomology group of $`E / L` with coefficients in $`M` is the
group of homomorphisms $`L \to M` ({forward}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv`): the
universal coefficient theorem in degree one identifies $`H^1(E / L; M)` with
$`\operatorname{Hom}(H_1(E / L; \mathbb{Z}), M)` ({name}`TopCat.singularKroneckerEquivOne`), and
$`H_1(E / L; \mathbb{Z})` is $`L` ({name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`).

For $`M = \mathbb{Z} / 2`, the classes of $`H^1(E / L; \mathbb{Z} / 2)` are thus the characters
$`L \to \mathbb{Z} / 2`, the holonomies of the flat real lines over $`E / L`: on a torus
$`C = \mathbb{C} / \Lambda`, these are the sign characters $`\pi_1(C) \to \{\pm 1\}` of $`C`, by
which the normal operator of a square-zero torus is twisted.

The class corresponding to $`\chi : L \to M` takes the value $`\chi (\Gamma 1 - \Gamma 0)` on the
homology class of a loop with lift $`\Gamma`
({forward}`AddSubgroup.singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm_loopClass`). The
identification is natural: pulling a class back along a continuous map of quotients induced by a
continuous additive map $`f : E \to E'` carrying $`L` into $`L'` composes its homomorphism with the
restriction of $`f` to the lattices
({forward}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap`). For $`E = E'`,
$`f = \operatorname{id}` and $`L' \le L`, this describes the pullback of classes to the covering
$`E / L' \to E / L` as the restriction of homomorphisms from $`L` to $`L'`
({forward}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le`). For a
lattice of finite rank $`r`,
$`\operatorname{Nat.card}(H^1(E / L; M)) = \operatorname{Nat.card}(M)^r`
({forward}`AddSubgroup.natCard_orbitRelQuotient_singularCohomology_one`); since {name}`Nat.card` is
$`0` on infinite types, for finite $`M` this says that $`H^1(E / L; M)` has
{forward_lean}`Nat.card M ^ r` elements.

Singular chains with integer coefficients are defined on spaces in the lowest universe, so $`E` is a
type in {lean}`Type`.

## Main declarations

* {forward}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv`: the isomorphism
  $`H^1(E / L; M) \simeq_{+} \operatorname{Hom}(L, M)` of additive groups, onto the additive
  homomorphisms from $`L` to $`M`.
* {forward}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_apply`: its value at $`l \in L` is the
  Kronecker pairing with the homology class corresponding to $`l`.
* {forward}`AddSubgroup.singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm_loopClass`: the
  class of a homomorphism evaluated on a loop is the homomorphism evaluated on its period
  displacement.
* {forward}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap`: naturality in
  lattice-preserving maps.
* {forward}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le`: pullback
  to a covering restricts homomorphisms to the sublattice.
* {forward}`AddSubgroup.natCard_orbitRelQuotient_singularCohomology_one`: {name}`Nat.card` of
  $`H^1(E / L; M)`, its order for finite $`M`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.2 (universal coefficients) and Theorem 2A.1 (Hurewicz in degree one).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology unitInterval TauCeti TauCeti.HurewiczOne

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

namespace AddSubgroup

variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [SimplyConnectedSpace E] (L : AddSubgroup E) [DiscreteTopology L] (M : ModuleCat.{0} ℤ)

/-- {name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`, on the first homology written as a value
of the singular homology functor, the source of the Kronecker map. -/
private def firstHomologyEquiv :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).obj
      (TopCat.of (AddAction.orbitRel.Quotient L E)) ≃ₗ[ℤ] L :=
  L.orbitRelQuotientFirstHomologyEquiv

/-- *The first cohomology of a lattice quotient.* For a discrete additive subgroup {lean}`L` of a
simply connected topological additive commutative group {lean}`E` and an abelian group {lean}`M`,
the first singular cohomology group $`H^1(E / L; M)` is the group of homomorphisms $`L \to M`: a
class is sent to its Kronecker pairing with the first homology $`H_1(E / L; \mathbb{Z}) = L`. -/
def orbitRelQuotientFirstCohomologyEquiv :
    (TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1
      ≃+ (L →+ M) :=
  -- `LinearEquiv.toAddEquiv` would synthesize `AddCommGroup.toIntModule` on the `Hom` group, not
  -- the `ModuleCat.Hom.instModule` of its type; the structure instance takes the fields directly
  AddEquiv.trans
    { (TopCat.of (AddAction.orbitRel.Quotient L E)).singularKroneckerEquivOne M with } <|
    ModuleCat.homAddEquiv.trans <|
      ((firstHomologyEquiv L).arrowCongrAddEquiv (LinearEquiv.refl ℤ M)).trans
        intLinearMapAddEquivAddMonoidHom

/-- The homomorphism of a class $`\alpha \in H^1(E / L; M)` takes $`l \in L` to the Kronecker
pairing of {lean}`α` with the homology class corresponding to {lean}`l`. -/
theorem orbitRelQuotientFirstCohomologyEquiv_apply
    (α : (TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ))
      ℤ M 1) (l : L) :
    L.orbitRelQuotientFirstCohomologyEquiv M α l =
      (TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1 α
        (L.orbitRelQuotientFirstHomologyEquiv.symm l) := by
  simp only [orbitRelQuotientFirstCohomologyEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk,
    Equiv.coe_fn_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
    TopCat.singularKroneckerEquivOne_apply, ModuleCat.homAddEquiv_apply,
    LinearEquiv.arrowCongrAddEquiv_apply, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
    intLinearMapAddEquivAddMonoidHom_apply_apply, LinearMap.coe_comp, Function.comp_apply]
  -- `firstHomologyEquiv` is `orbitRelQuotientFirstHomologyEquiv` on a restated source
  rfl

/-- The Kronecker pairing of the class of a homomorphism $`\chi : L \to M` with a homology class
{lean}`c` is {lean}`χ` evaluated at the element of {lean}`L` corresponding to {lean}`c`. -/
@[simp]
theorem singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm (χ : L →+ M)
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1) :
    (TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1
        ((L.orbitRelQuotientFirstCohomologyEquiv M).symm χ) c =
      χ (L.orbitRelQuotientFirstHomologyEquiv c) := by
  have h := orbitRelQuotientFirstCohomologyEquiv_apply L M
    ((L.orbitRelQuotientFirstCohomologyEquiv M).symm χ) (L.orbitRelQuotientFirstHomologyEquiv c)
  rw [AddEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- *Evaluation on loops.* The class of a homomorphism $`\chi : L \to M` takes the value {lean}`χ l`
on the homology class of a loop {lean}`γ` in $`E / L`, where {lean}`l = Γ 1 - Γ 0` is the period
displacement of any continuous lift $`\Gamma : I \to E` of {lean}`γ`. -/
theorem singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm_loopClass (χ : L →+ M)
    {x : AddAction.orbitRel.Quotient L E} (γ : Path x x) (Γ : C(I, E))
    (hΓ : _root_.Quotient.mk (AddAction.orbitRel L E) ∘ Γ = γ) (l : L)
    (hl : (l : E) = Γ 1 - Γ 0) :
    (TopCat.of (AddAction.orbitRel.Quotient L E)).singularKronecker ℤ 1
        ((L.orbitRelQuotientFirstCohomologyEquiv M).symm χ)
        (H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (AddAction.orbitRel.Quotient L E)) γ)) = χ l := by
  rw [singularKronecker_orbitRelQuotientFirstCohomologyEquiv_symm]
  congr 1
  exact Subtype.ext ((L.orbitRelQuotientFirstHomologyEquiv_loopClass γ Γ hΓ).trans hl.symm)

/-- *Naturality.* Let $`f : E \to E'` be a continuous additive map and
$`\varphi : E / L \to E' / L'` a continuous map induced by {lean}`f`, so that {lean}`f` carries
{lean}`L` into {lean}`L'` ({name}`AddMonoidHom.apply_mem_of_orbitRelQuotient_mk`). Pulling a class
of $`H^1(E' / L'; M)` back along {lean}`φ` composes its homomorphism $`L' \to M` with the
restriction $`L \to L'` of {lean}`f`. -/
theorem orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap {E' : Type} [AddCommGroup E']
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [SimplyConnectedSpace E']
    (L' : AddSubgroup E') [DiscreteTopology L'] (f : E →+ E') (hf : Continuous f)
    (φ : C(AddAction.orbitRel.Quotient L E, AddAction.orbitRel.Quotient L' E'))
    (hφ : ∀ v, φ (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L' E') (f v))
    (α : (TopCat.of (AddAction.orbitRel.Quotient L' E')).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1) :
    L.orbitRelQuotientFirstCohomologyEquiv M
        (TopCat.singularCohomologyMap (TopCat.ofHom φ) 1 α) =
      (L'.orbitRelQuotientFirstCohomologyEquiv M α).comp
        ((f.comp L.subtype).codRestrict L' fun l ↦
          f.apply_mem_of_orbitRelQuotient_mk φ hφ l.property) := by
  ext l
  rw [orbitRelQuotientFirstCohomologyEquiv_apply, TopCat.singularKronecker_naturality,
    AddMonoidHom.comp_apply, orbitRelQuotientFirstCohomologyEquiv_apply]
  -- the restriction `codRestrict` of `f` sends `l` to the pair of `f l` and a membership proof
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _
    (L.orbitRelQuotientFirstHomologyEquiv_symm_singularHomologyMap L' f hf φ hφ l))

/-- *Pullback to a covering.* For a discrete subgroup $`L' \le L` and the covering
$`\pi : E / L' \to E / L`, pulling a class of $`H^1(E / L; M)` back along {lean}`π` restricts its
homomorphism from {lean}`L` to {lean}`L'`. -/
theorem orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le {L' : AddSubgroup E}
    [DiscreteTopology L'] (h : L' ≤ L)
    (π : C(AddAction.orbitRel.Quotient L' E, AddAction.orbitRel.Quotient L E))
    (hπ : ∀ v, π (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L E) v)
    (α : (TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1) :
    L'.orbitRelQuotientFirstCohomologyEquiv M (TopCat.singularCohomologyMap (TopCat.ofHom π) 1 α) =
      (L.orbitRelQuotientFirstCohomologyEquiv M α).comp (AddSubgroup.inclusion h) := by
  rw [L'.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap M L (AddMonoidHom.id E)
    continuous_id π hπ]
  -- the restriction of the identity of `E` to `L' → L` is the inclusion
  rfl

/-- *The order of $`H^1`.* For a lattice {lean}`L` of finite rank $`r`,
$`\operatorname{Nat.card}(H^1(E / L; M)) = \operatorname{Nat.card}(M)^r`. Since {name}`Nat.card` is
$`0` on infinite types, both sides vanish when {lean}`M` is infinite and $`r > 0`; for finite
{lean}`M`, $`H^1(E / L; M)` has {forward_lean}`Nat.card M ^ r` elements. -/
theorem natCard_orbitRelQuotient_singularCohomology_one [Module.Free ℤ L] [Module.Finite ℤ L] :
    Nat.card ((TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1) = Nat.card M ^ Module.finrank ℤ L :=
  (Nat.card_congr (L.orbitRelQuotientFirstCohomologyEquiv M).toEquiv).trans
    (natCard_addMonoidHom_eq_pow_finrank L M)

end AddSubgroup
