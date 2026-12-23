/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
import TauCeti.Algebra.Group.ZMultiples
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison of the two Hurewicz maps in degree one

Two Hurewicz maps are defined in degree one:

* {name}`HomotopyGroup.hurewiczHom` with coefficients $`R` in degree $`0` of
  {module}`TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Basic`, sending the class of a generalized
  loop $`p : (I^1, \partial I^1) \to (X, \{x\})` to the image of the generator of
  $`H_1(I^1, \partial I^1; R) \cong R`, read in $`H_1(X; R)`;
* {name}`TauCeti.HurewiczOne.hurewicz₁` of
  {module}`TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic`, sending a loop to the homology
  class of the singular $`1`-simplex it traces.

They differ by a *sign*: the generator of $`H_1(I^1, \partial I^1; R)`, transported from the
generator $`[-e_0] - [e_0]` of reduced $`H_0(S^0)`, is minus the class of the standard simplex
$`t \mapsto t` ({name}`TauCeti.singularHomologyCubeBoundaryPairIso_one_inv`). Hence the Hurewicz
class of a loop is minus the class of the simplex it traces
({forward}`GenLoop.hurewicz_eq_neg_ιHomology₁`), and with integer coefficients
$`\operatorname{hurewiczHom}(\mathbb{Z}, 0)`, evaluated at $`1`, is minus
{name (full := TauCeti.HurewiczOne.hurewicz₁)}`hurewicz₁` under the identification
{name}`TauCeti.HurewiczOne.H₁AddEquivHomology` of $`1`-cycles modulo boundaries with the homology of
the singular chain complex.

## Main results

* {forward}`GenLoop.hurewicz_eq_neg_ιHomology₁`: the Hurewicz class of a loop $`p : I^1 \to X` is
  minus the class of the singular $`1`-simplex {name}`GenLoop.simplex₁` of $`p` it traces, for any
  coefficients.
* {forward}`HomotopyGroup.hurewiczHom_hom_one_eq_neg_hurewicz₁`: with integer coefficients,
  $`\operatorname{hurewiczHom}(\mathbb{Z}, 0, a)` evaluated at $`1` is minus
  {name (full := TauCeti.HurewiczOne.hurewicz₁)}`hurewicz₁` of $`a`.
* {forward}`HomotopyGroup.hurewiczHom_hom_one_eq_neg_hurewiczHomologyAddEquiv`: the same, for a
  path-connected space, against the Hurewicz isomorphism
  {name}`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`.
* {forward}`HomotopyGroup.isIso_hurewicz_iff_bijective_zmultiplesHom_abelianization`: for a
  path-connected space, the Hurewicz class of a loop generates $`H_1(X; \mathbb{Z})` freely exactly
  when the abelianized class of the loop generates the abelianization of $`\pi_1(X, x)` freely.
* {forward}`HomotopyGroup.isIso_hurewicz_iff_bijective_zmultiplesHom_of_commute`: when
  $`\pi_1(X, x)` is moreover commutative, exactly when the class of the loop generates
  $`\pi_1(X, x)` freely.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial TauCeti
open scoped unitInterval Topology Topology.Homotopy

universe w v u

namespace GenLoop

variable {X : Type w} [TopologicalSpace X] {x : X}

/-- The simplicial set of singular simplices of {lean}`X`, as the ambient simplicial set of the pair
$`(X, \{x\})`. -/
abbrev pairSSet (x : X) : SSet.{w} :=
  (TopPair.toSSetPair.obj (TopPair.ofSubset ({x} : Set (TopCat.of X)))).right

/-- The singular $`1`-simplex of {lean}`X` traced by a generalized loop $`p : I^1 \to X`: the image
of the standard simplex of the cube. -/
def simplex₁ (p : Ω^ (Fin 1) X x) : pairSSet x _⦋1⦌ :=
  (TopPair.toSSetPair.map (toCubeBoundaryPairHom.{w} p)).right.app _ cubeSimplex

/-- The two endpoints of the singular $`1`-simplex traced by a loop agree: both are the base
point. -/
lemma δ_zero_simplex₁_eq_δ_one_simplex₁ (p : Ω^ (Fin 1) X x) :
    (pairSSet x).δ 0 (simplex₁ p) = (pairSSet x).δ 1 (simplex₁ p) := by
  have h₀ := SSetPair.δ_map_eq (Q := TopPair.toSSetPair.obj (cubeBoundaryPair.{w} 1))
    cubeSimplex (TopPair.toSSetPair.map (toCubeBoundaryPairHom.{w} p)) 0 _ δ_zero_cubeSimplex
  have h₁ := SSetPair.δ_map_eq (Q := TopPair.toSSetPair.obj (cubeBoundaryPair.{w} 1))
    cubeSimplex (TopPair.toSSetPair.map (toCubeBoundaryPairHom.{w} p)) 1 _ δ_one_cubeSimplex
  have hs : Subsingleton
      ((TopPair.toSSetPair.obj (TopPair.ofSubset ({x} : Set (TopCat.of X)))).left _⦋0⦌) :=
    @Equiv.subsingleton _ _ TopCat.toSSetObj₀Equiv (inferInstanceAs (Subsingleton ({x} : Set X)))
  exact h₀.trans ((congrArg _ (Subsingleton.elim _ _)).trans h₁.symm)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The Hurewicz class of a loop in degree one, read in $`H_1(X, \{x\}; R)`, is minus the image of
the class of the singular $`1`-simplex it traces: the generator of $`H_1(I^1, \partial I^1; R)` is
minus the class of the standard simplex
({name}`TauCeti.singularHomologyCubeBoundaryPairIso_one_inv`). -/
lemma hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom_eq_neg (p : Ω^ (Fin 1) X x) :
    hurewicz R p ≫ (singularHomologyIsoOfSubsetSingleton R 0 x).hom =
      -(SSet.ιHomology₁ R (pairSSet x) (simplex₁ p) (δ_zero_simplex₁_eq_δ_one_simplex₁ p) ≫
        (TopPair.ofSubset ({x} : Set (TopCat.of X))).singularHomologyπ R 1) := by
  rw [hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom,
    singularHomologyCubeBoundaryPairIso_one_inv, Preadditive.neg_comp,
    cubeRelClass_singularHomologyMap]
  congr 1
  exact (SSetPair.ιHomology₁_homologyπ R _ _ _ _ _ _ _).symm

/-- *The Hurewicz class of a loop in degree one* is minus the homology class of the singular
$`1`-simplex it traces. -/
theorem hurewicz_eq_neg_ιHomology₁ (p : Ω^ (Fin 1) X x) :
    hurewicz R p =
      -SSet.ιHomology₁ R (pairSSet x) (simplex₁ p) (δ_zero_simplex₁_eq_δ_one_simplex₁ p) :=
  (cancel_mono (singularHomologyIsoOfSubsetSingleton R 0 x).hom).1
    ((hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom_eq_neg R p).trans
      ((Preadditive.neg_comp _ _).symm.trans (congrArg (fun g ↦ (-SSet.ιHomology₁ R
        (pairSSet x) (simplex₁ p) (δ_zero_simplex₁_eq_δ_one_simplex₁ p)) ≫ g)
          (singularHomologyIsoOfSubsetSingleton_hom R 0 x).symm)))

/-- The singular $`1`-simplex traced by a generalized loop is the singular $`1`-simplex of the
corresponding loop ({name}`TauCeti.TopCat.simplex₁`). -/
@[simp]
lemma simplex₁_eq_topCatSimplex₁ (p : Ω^ (Fin 1) X x) :
    simplex₁ p = TauCeti.TopCat.simplex₁ (genLoopEquivOfUnique (Fin 1) p).toContinuousMap := by
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  refine ((TopCat.toSSetObjEquiv_toSSet_map_app
    (TopPair.Hom.fst (toCubeBoundaryPairHom.{w} p)) cubeSimplex).trans ?_).trans
      (TauCeti.TopCat.toSSetObjEquiv_simplex₁ _).symm
  ext a
  rw [ContinuousMap.comp_apply, toSSetObjEquiv_cubeSimplex_apply]
  exact (toCubeBoundaryPairHom_fst_apply p _).trans (congrArg p (cubePoint_down _))

section Integer

variable {X : Type} [TopologicalSpace X] {x : X}

/-- With integer coefficients, the class of the singular $`1`-simplex traced by a generalized loop
is the homology class of the corresponding loop. -/
lemma ιHomology₁_hom_one_eq_H₁AddEquivHomology_loopClass (p : Ω^ (Fin 1) X x) :
    (SSet.ιHomology₁ (ModuleCat.of ℤ ℤ) (pairSSet x) (simplex₁ p)
      (δ_zero_simplex₁_eq_δ_one_simplex₁ p)).hom 1 =
      HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of X)
        (HurewiczOne.loopClass ℤ (genLoopEquivOfUnique (Fin 1) p)) := by
  rw [SSet.ιHomology₁_def]
  refine (HurewiczOne.H₁AddEquivHomology_loopClass _ _ ?_).symm
  refine (congr($(HomologicalComplex.liftCycles_i
    ((pairSSet x).chainComplex (ModuleCat.of ℤ ℤ)) ((pairSSet x).ιChainComplex (simplex₁ p)) 0
      (by simp) _).hom 1)).trans ?_
  exact congrArg (fun s ↦ ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (R := ModuleCat.of ℤ ℤ) s).hom 1) (simplex₁_eq_topCatSimplex₁ p)

/-- With integer coefficients, the Hurewicz class of a generalized loop, evaluated at $`1`, is minus
the homology class of the corresponding loop. -/
theorem hurewicz_hom_one_eq_neg_loopClass (p : Ω^ (Fin 1) X x) :
    (hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 =
      -HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of X)
        (HurewiczOne.loopClass ℤ (genLoopEquivOfUnique (Fin 1) p)) :=
  (congrArg (fun f ↦ ModuleCat.Hom.hom f 1)
    (hurewicz_eq_neg_ιHomology₁ (ModuleCat.of ℤ ℤ) p)).trans
      (congrArg Neg.neg (ιHomology₁_hom_one_eq_H₁AddEquivHomology_loopClass p))

end Integer

end GenLoop

namespace HomotopyGroup

open TauCeti.HurewiczOne

variable {X : Type} [TopologicalSpace X] {x : X}

/-- *Comparison of the two Hurewicz maps in degree one*: on $`\pi_1(X, x)`, the Hurewicz
homomorphism {name}`HomotopyGroup.hurewiczHom` with integer coefficients, evaluated at
$`1 : \mathbb{Z}`, is *minus* the Hurewicz map {name}`TauCeti.HurewiczOne.hurewicz₁` sending a loop
to the homology class of the singular $`1`-simplex it traces. -/
theorem hurewiczHom_hom_one_eq_neg_hurewicz₁ (a : Additive (HomotopyGroup (Fin 1) X x)) :
    (hurewiczHom (ModuleCat.of ℤ ℤ) 0 a).hom 1 =
      -H₁AddEquivHomology ℤ (TopCat.of X) (Multiplicative.toAdd (hurewicz₁ ℤ (TopCat.of X) x
        (homotopyGroupOfUniqueMulEquivFundamentalGroup (Fin 1) a.toMul))) := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quotient.inductionOn with | h p =>
  refine (congrArg (fun f ↦ ModuleCat.Hom.hom f 1)
    ((hurewiczHom_apply _ 0 _).trans (hurewicz_mk _ 0 p))).trans
      ((GenLoop.hurewicz_hom_one_eq_neg_loopClass p).trans
        (congrArg (fun h ↦ -H₁AddEquivHomology ℤ _ h) ?_))
  exact (congrArg Multiplicative.toAdd
    (hurewicz₁_mk (X := TopCat.of X) (genLoopEquivOfUnique (Fin 1) p))).symm

/-- *Comparison of the two Hurewicz maps in degree one*, for a path-connected space: on
$`\pi_1(X, x)`, the Hurewicz homomorphism {name}`HomotopyGroup.hurewiczHom` with integer
coefficients, evaluated at $`1 : \mathbb{Z}`, is *minus* the Hurewicz isomorphism
{name}`TauCeti.HurewiczOne.hurewiczHomologyAddEquiv` on the abelianization. -/
theorem hurewiczHom_hom_one_eq_neg_hurewiczHomologyAddEquiv [PathConnectedSpace X]
    (a : Additive (HomotopyGroup (Fin 1) X x)) :
    (hurewiczHom (ModuleCat.of ℤ ℤ) 0 a).hom 1 =
      -hurewiczHomologyAddEquiv (X := TopCat.of X) x (.refl ℤ)
        (Additive.ofMul (Group.Abelianization.of
          (homotopyGroupOfUniqueMulEquivFundamentalGroup (Fin 1) a.toMul))) := by
  refine (hurewiczHom_hom_one_eq_neg_hurewicz₁ a).trans (congrArg Neg.neg ?_)
  exact (congrArg (H₁AddEquivHomology ℤ (TopCat.of X)) (hurewiczAb_ofMul_of x _).symm).trans
    (hurewiczHomologyAddEquiv_apply _ _).symm

/-- *The Hurewicz class of a loop generates exactly when its abelianized class does.* For a
path-connected space, the Hurewicz class of a loop {lean}`p` is an isomorphism
$`\mathbb{Z} \cong H_1(X; \mathbb{Z})` exactly when the image of its class in the abelianization of
$`\pi_1(X, x)` generates it freely: $`k \mapsto k \cdot [p]` is bijective. -/
theorem isIso_hurewicz_iff_bijective_zmultiplesHom_abelianization [PathConnectedSpace X]
    (p : Ω^ (Fin 1) X x) :
    IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p) ↔
      Function.Bijective
        (zmultiplesHom (Additive (Group.Abelianization (HomotopyGroup (Fin 1) X x)))
          (Additive.ofMul (Group.Abelianization.of ⟦p⟧))) := by
  -- Minus the Hurewicz isomorphism, read on `π₁(X, x)`, sends the class of `p` to its Hurewicz
  -- class.
  let e : Additive (Group.Abelianization (HomotopyGroup (Fin 1) X x)) ≃+
      ((singularChains ℤ).obj (TopCat.of X)).homology 1 :=
    ((pi1MulEquivFundamentalGroup (X := X) (x := x)).abelianizationCongr.toAdditive.trans
      (hurewiczHomologyAddEquiv (X := TopCat.of X) x (.refl ℤ))).trans
        (AddEquiv.neg (((singularChains ℤ).obj (TopCat.of X)).homology 1))
  have he : e (Additive.ofMul (Group.Abelianization.of ⟦p⟧)) =
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 := by
    refine Eq.trans ?_ ((hurewiczHom_hom_one_eq_neg_hurewiczHomologyAddEquiv
      (Additive.ofMul ⟦p⟧)).symm.trans (congrArg (fun f ↦ ModuleCat.Hom.hom f 1)
        ((hurewiczHom_apply _ 0 _).trans (hurewicz_mk _ 0 p))))
    simp only [e, AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
      AddEquiv.neg_apply]
    -- `pi1MulEquivFundamentalGroup` and `homotopyGroupOfUniqueMulEquivFundamentalGroup (Fin 1)`
    -- have the same underlying equivalence `pi1EquivFundamentalGroup`; they differ only in the
    -- decidable equality on `Fin 1` behind the group law, which is why `e` uses the former.
    rfl
  have h : ⇑(GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom =
      e ∘ zmultiplesHom (Additive (Group.Abelianization (HomotopyGroup (Fin 1) X x)))
        (Additive.ofMul (Group.Abelianization.of ⟦p⟧)) := by
    funext t
    have ht : (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom t =
        t • (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [ht, Function.comp_apply, zmultiplesHom_apply, map_zsmul, he]
    -- The two sides are the same multiple, taken in the two descriptions of `H₁(X; ℤ)`: the value
    -- of the singular homology functor and the homology of the singular chain complex.
    rfl
  rw [ConcreteCategory.isIso_iff_bijective, h]
  exact e.bijective.of_comp_iff' _

/-- *The Hurewicz class of a loop generates exactly when its homotopy class does*, for a
path-connected space whose fundamental group is commutative, such as a path-connected loop space:
the Hurewicz class of a loop {lean}`p` is an isomorphism $`\mathbb{Z} \cong H_1(X; \mathbb{Z})`
exactly when the class of {lean}`p` generates $`\pi_1(X, x)` freely. This is the degree-one analogue
of
{name (scope := "TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute")}`HomotopyGroup.isIso_hurewicz_iff_bijective_zmultiplesHom`,
under the extra hypothesis that $`\pi_1(X, x)` is commutative. -/
theorem isIso_hurewicz_iff_bijective_zmultiplesHom_of_commute [PathConnectedSpace X]
    (hX : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a) (p : Ω^ (Fin 1) X x) :
    IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p) ↔
      Function.Bijective
        (zmultiplesHom (Additive (HomotopyGroup (Fin 1) X x)) (Additive.ofMul ⟦p⟧)) := by
  let _ : CommGroup (HomotopyGroup (Fin 1) X x) := { mul_comm := hX }
  rw [isIso_hurewicz_iff_bijective_zmultiplesHom_abelianization]
  exact (Group.Abelianization.equivOfComm (H := HomotopyGroup (Fin 1) X x)).toAdditive
    |>.bijective_zmultiplesHom_apply_iff (Additive.ofMul ⟦p⟧)

end HomotopyGroup
