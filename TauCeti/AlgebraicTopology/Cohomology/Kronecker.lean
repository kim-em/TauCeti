/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.CategoryTheory.Linear.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kronecker map of singular cohomology

Let $`C` be a $`k`-linear abelian category with coproducts. For a space $`X`, the Kronecker map of
singular cochains is the Kronecker map {name}`TauCeti.ChainComplex.kronecker` of the singular chain
complex of $`X` with coefficients in $`R`: it evaluates a singular cohomology class in
$`H^n(X; R, M)` on singular homology classes in $`H_n(X; R)`, giving a $`k`-linear map from
$`H^n(X; R, M)` to $`(H_n(X; R) \longrightarrow M)`. On the classes of a cocycle $`\varphi` and a
cycle $`z` it is $`\varphi` evaluated on $`z`. It is natural in $`X`: evaluating the pull-back
$`f^*\alpha` of a class along a continuous map $`f` is evaluating $`\alpha` after pushing forward
along $`f`.

For coefficients in modules over a commutative ring $`k`, take $`C` to be {name}`ModuleCat` $`k` and
$`R = k`; then this is the evaluation $`\langle\alpha, x\rangle \in M` of a class
$`\alpha \in H^n(X; M)` on a class $`x \in H_n(X; k)`, which is how cohomology classes are paired
with fundamental classes of manifolds. When $`M` is an injective object, for instance a vector space
over a field $`k`, the Kronecker map is a $`k`-linear equivalence between $`H^n(X; M)` and
$`\operatorname{Hom}(H_n(X; k), M)`: the universal coefficient theorem in the case where its
$`\operatorname{Ext}^1`-term vanishes.

## Main definitions and results

* {forward}`TopCat.singularKronecker`: the Kronecker map of singular cohomology, the Kronecker map
  of the singular chain complex ({forward}`TopCat.singularKronecker_def`), with
  {forward}`TopCat.singularKronecker_homologyπ` computing it on classes of cocycles and cycles and
  {forward}`TopCat.singularKronecker_naturality` its naturality in the space and
  {forward}`TopCat.singularKronecker_singularCohomologyChainCoefficientMap` its naturality in the
  chain coefficients.
* {forward}`TopCat.singularKronecker_instLinear`: with values in $`\mathbb{Z}`, the Kronecker map
  does not depend on which of the two $`\mathbb{Z}`-linear structures of {lean}`ModuleCat ℤ` is
  used.
* {forward}`TopCat.singularKronecker_bijective`, {forward}`TopCat.singularKroneckerEquiv`: for an
  injective coefficient object $`M`, the Kronecker map is bijective, a $`k`-linear equivalence.
* {forward}`TopCat.singularKronecker_bijective_zero`: in degree zero the Kronecker map is bijective
  for every coefficient object.
* {forward}`TopCat.isIso_singularCohomologyMap_zero_of_isIso_singularHomologyFunctor_map`,
  {forward}`TopCat.isIso_singularCohomologyMap_zero_of_pathConnectedSpace`: so a map inducing an
  isomorphism on $`H_0`, for instance a map between path-connected spaces, induces one on $`H^0`.
* {forward}`TopCat.surjective_singularCohomologyMap_zero_of_pathConnectedSpace`: a map out of a
  path-connected space is onto on $`H^0`.
* {forward}`TopCat.singularKronecker_constSingularCocycle`: the class of the constant $`0`-cocycle
  with value $`e : R \longrightarrow M` evaluates on zeroth homology as the augmentation followed by
  $`e`.
* {forward}`TopPair.singularKronecker`: the Kronecker map from $`H^n(X, A; R, M)` to
  $`(H_n(X, A; R) \longrightarrow M)` of relative singular cohomology, the Kronecker map of the
  relative singular chain complex, with {forward}`TopPair.singularKronecker_homologyπ` and
  {forward}`TopPair.singularKronecker_naturality`;
  {forward}`TopPair.singularKronecker_singularCohomologyπ` (element-wise
  {forward}`TopPair.singularKronecker_singularCohomologyπ_apply`) compares it with the absolute
  Kronecker map, and {forward}`TopPair.singularKronecker_bijective` is its bijectivity for an
  injective coefficient object.
  {forward}`TopPair.singularKronecker_singularCohomologyChainCoefficientMap` and
  {forward}`TopPair.singularKronecker_coefficient_naturality` are its naturality in the chain
  coefficients and in the cochain values.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R M : C}

/-- *The Kronecker map of singular cohomology* from $`H^n(X; R, M)` to
$`(H_n(X; R) \longrightarrow M)`: it sends the class of a singular cocycle $`\varphi` to the
morphism which on the class of a singular cycle is $`\varphi` evaluated on that cycle
({forward}`TopCat.singularKronecker_homologyπ`). -/
def singularKronecker (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    X.singularCohomology R k M n →ₗ[k] (((singularHomologyFunctor C n).obj R).obj X ⟶ M) :=
  TauCeti.ChainComplex.kronecker k ((toSSet.obj X).chainComplex R) M n

/-- The Kronecker map of singular cohomology is the Kronecker map of the singular chain complex. -/
lemma singularKronecker_def (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    X.singularKronecker (R := R) (M := M) k n =
      TauCeti.ChainComplex.kronecker k ((toSSet.obj X).chainComplex R) M n :=
  (rfl)

/-- The Kronecker map on the classes of a singular cocycle and a singular cycle is the cocycle
evaluated on the cycle. -/
@[simp, reassoc]
lemma singularKronecker_homologyπ (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ)
    (φ : (X.singularCochainComplex R k M).cycles n) :
    ((toSSet.obj X).chainComplex R).homologyπ n ≫
        X.singularKronecker k n ((X.singularCochainComplex R k M).homologyπ n φ) =
      ((toSSet.obj X).chainComplex R).iCycles n ≫
        (X.singularCochainComplex R k M).iCycles n φ :=
  TauCeti.ChainComplex.kronecker_homologyπ n φ

/-- *Naturality of the Kronecker map*, $`\langle f^*\alpha, x\rangle = \langle \alpha, f_*x\rangle`:
for a continuous map $`f : X \longrightarrow Y`, evaluating the pull-back of a singular cohomology
class of {lean}`Y` is evaluating the class after pushing forward along {lean}`f`. -/
lemma singularKronecker_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (k : Type*) [Ring k]
    [Linear k C] (n : ℕ) (α : Y.singularCohomology R k M n) :
    X.singularKronecker k n (TopCat.singularCohomologyMap f n α) =
      ((singularHomologyFunctor C n).obj R).map f ≫ Y.singularKronecker k n α :=
  TauCeti.ChainComplex.kronecker_naturality (SSet.chainComplexMap (toSSet.map f) R) n α

/-- Evaluation of singular cohomology on homology commutes with changing the coefficient
object by postcomposition on singular cochains. -/
lemma singularKronecker_coefficient_naturality (X : TopCat.{w}) (k : Type*) [Ring k]
    [Linear k C] {N : C} (g : M ⟶ N) (n : ℕ) (α : X.singularCohomology R k M n) :
    X.singularKronecker k n
        (HomologicalComplex.homologyMap
          (((toSSet.obj X).chainComplex R).linearYonedaObjMap k g) n α) =
      X.singularKronecker k n α ≫ g :=
  TauCeti.ChainComplex.kronecker_coefficient_naturality g n α

/-- *Naturality of the Kronecker map in the chain coefficients*,
$`\langle f^*\alpha, x\rangle = \langle \alpha, f_*x\rangle`: for a morphism
$`f : R' \longrightarrow R` of chain coefficients, evaluating the class
{name}`TopCat.singularCohomologyChainCoefficientMap` pulled back along {lean}`f` on $`H_n(X; R')` is
evaluating {lean}`α` after the map $`H_n(X; R') \longrightarrow H_n(X; R)` induced by {lean}`f`. -/
lemma singularKronecker_singularCohomologyChainCoefficientMap (X : TopCat.{w}) (k : Type*)
    [Ring k] [Linear k C] {R' : C} (f : R' ⟶ R) (n : ℕ) (α : X.singularCohomology R k M n) :
    X.singularKronecker k n (X.singularCohomologyChainCoefficientMap k M f n α) =
      ((singularHomologyFunctor C n).map f).app X ≫ X.singularKronecker k n α :=
  TauCeti.ChainComplex.kronecker_naturality
    (((SSet.chainComplexFunctor C).map f).app (toSSet.obj X)) n α

variable (R M) in
/-- The Kronecker map of singular cohomology does not depend on how the {lean}`k`-linear structure
of {lean}`C` is presented: it commutes with the identification {name}`eqToHom` of the two cohomology
modules along an equality $`L_1 = L_2` of {lean}`k`-linear structures. -/
lemma singularKronecker_eqToHom {k : Type*} [Ring k] (L₁ L₂ : Linear k C) (h : L₁ = L₂)
    (X : TopCat.{w}) (n : ℕ) (a : @TopCat.singularCohomology _ _ _ _ R k _ L₁ M X n) :
    @TopCat.singularKronecker _ _ _ _ R M X k _ L₂ n (eqToHom (congrArg (fun L : Linear k C ↦
        @TopCat.singularCohomology _ _ _ _ R k _ L M X n) h) a) =
      @TopCat.singularKronecker _ _ _ _ R M X k _ L₁ n a := by
  subst h
  simp

/-- The Kronecker map of singular cohomology with values in $`\mathbb{Z}`, for chain coefficients in
a $`\mathbb{Z}`-module {lean}`R`, is the same for the $`\mathbb{Z}`-linear structure
{name}`ModuleCat.instLinear` of a category of modules and the structure
{name}`Linear.preadditiveIntLinear` of a preadditive category. -/
lemma singularKronecker_instLinear (R : ModuleCat.{0} ℤ) (X : TopCat.{0}) (n : ℕ)
    (a : @TopCat.singularCohomology _ _ _ _ R ℤ _ ModuleCat.instLinear (ModuleCat.of ℤ ℤ) X n) :
    @TopCat.singularKronecker _ _ _ _ R (ModuleCat.of ℤ ℤ) X ℤ _ ModuleCat.instLinear n a =
      @TopCat.singularKronecker _ _ _ _ R (ModuleCat.of ℤ ℤ) X ℤ _ Linear.preadditiveIntLinear n
        a := by
  have h := singularKronecker_eqToHom R (ModuleCat.of ℤ ℤ) Linear.preadditiveIntLinear
    ModuleCat.instLinear (Subsingleton.elim _ _) X n a
  -- with values in `ℤ`, the two `ℤ`-module structures on the cochain groups `Hom(Cₙ, ℤ)` both
  -- unfold to integer multiplication, so the two cohomology modules agree up to definitional
  -- equality and the comparison `eqToHom` is the identity
  have h₁ : eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
      @TopCat.singularCohomology _ _ _ _ R ℤ _ L (ModuleCat.of ℤ ℤ) X n)
        (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear)) = 𝟙 _ :=
    eqToHom_refl _ _
  rw [h₁] at h
  exact h

/-- *The universal coefficient theorem for injective coefficients*: for an injective object
{lean}`M`, the Kronecker map from $`H^n(X; R, M)` to $`(H_n(X; R) \longrightarrow M)` of singular
cohomology is bijective.
-/
theorem singularKronecker_bijective (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    [Injective M] (n : ℕ) : Function.Bijective (X.singularKronecker (R := R) (M := M) k n) :=
  TauCeti.ChainComplex.kronecker_bijective n

/-- *The universal coefficient theorem for injective coefficients*: for an injective object
{lean}`M`, the Kronecker map of singular cohomology is a {lean}`k`-linear equivalence
between $`H^n(X; R, M)` and $`(H_n(X; R) \longrightarrow M)`. -/
def singularKroneckerEquiv (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] [Injective M]
    (n : ℕ) :
    X.singularCohomology R k M n ≃ₗ[k] (((singularHomologyFunctor C n).obj R).obj X ⟶ M) :=
  TauCeti.ChainComplex.kroneckerEquiv k ((toSSet.obj X).chainComplex R) M n

/-- *The universal coefficient theorem in degree zero*: for every coefficient object {lean}`M`, the
Kronecker map from $`H^0(X; R, M)` to $`(H_0(X; R) \longrightarrow M)` is bijective, as no
differential leaves the degree-zero singular chains. -/
theorem singularKronecker_bijective_zero (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k 0) :=
  TauCeti.ChainComplex.kronecker_bijective_of_isIso 0

/-- The equivalence {name}`TopCat.singularKroneckerEquiv` is the Kronecker map. -/
@[simp]
lemma singularKroneckerEquiv_apply (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    [Injective M] (n : ℕ) (α : X.singularCohomology R k M n) :
    X.singularKroneckerEquiv k n α = X.singularKronecker k n α :=
  TauCeti.ChainComplex.kroneckerEquiv_apply n α

/-- *The Kronecker pairing of a constant $`0`-cocycle*: evaluating the class of the constant
$`0`-cocycle with value $`e : R \longrightarrow M` on zeroth homology is the augmentation followed
by {lean}`e`. For {lean}`e` the identity, the unit class of $`H^0(X; R)` pairs with zeroth homology
as the augmentation. -/
@[simp, reassoc]
lemma singularKronecker_constSingularCocycle (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (e : R ⟶ M) :
    X.singularKronecker k 0
        ((X.singularCochainComplex R k M).homologyπ 0 (X.constSingularCocycle k e)) =
      X.singularHomology₀ε R ≫ e :=
  -- The constant cochain evaluates a vertex to `e`, and the augmentation sends its class to `𝟙 R`.
  -- Zeroth singular homology is the homology of the singular chain complex only after unfolding
  -- `singularHomologyFunctor`, so `Category.assoc` is applied as a term rather than rewritten.
  SSet.homology₀_hom_ext R fun x ↦ by
    rw [SSet.ιHomology₀_def]
    refine (Category.assoc _ _ _).trans ?_
    simp only [singularKronecker_homologyπ, HomologicalComplex.liftCycles_i_assoc]
    simp only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier,
      iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
    exact ((Category.assoc _ _ _).trans
      (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε_assoc (X := toSSet.obj X) R x e)).symm

/-- *A map inducing an isomorphism on $`H_0` induces one on $`H^0`*, for every coefficient object
{lean}`M`: in degree zero the Kronecker maps are bijective
({name}`TopCat.singularKronecker_bijective_zero`) and they intertwine $`f^*` with precomposition by
$`f_*` ({name}`TopCat.singularKronecker_naturality`). -/
theorem isIso_singularCohomologyMap_zero_of_isIso_singularHomologyFunctor_map {X Y : TopCat.{w}}
    (f : X ⟶ Y) (k : Type*) [Ring k] [Linear k C]
    [IsIso (((singularHomologyFunctor C 0).obj R).map f)] :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f 0) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  obtain ⟨hX, -⟩ := X.singularKronecker_bijective_zero (R := R) (M := M) k
  obtain ⟨hY, hY'⟩ := Y.singularKronecker_bijective_zero (R := R) (M := M) k
  refine ⟨fun α β h ↦ ?_, fun β ↦ ?_⟩
  · -- `f_*` is an epimorphism, so precomposing with it is injective.
    have := congrArg (X.singularKronecker k 0) h
    simp only [singularKronecker_naturality, cancel_epi] at this
    exact hY this
  · -- Pull the value of `β` back along the inverse of `f_*` and lift it through the Kronecker map.
    obtain ⟨α, hα⟩ := hY' (inv (((singularHomologyFunctor C 0).obj R).map f) ≫
      X.singularKronecker k 0 β)
    refine ⟨α, hX ?_⟩
    rw [singularKronecker_naturality, hα, IsIso.hom_inv_id_assoc]

/-- *$`H^0` does not see the difference between path-connected spaces*: a map between
path-connected spaces induces an isomorphism on $`H^0` with every coefficient object, since it
induces one on $`H_0`, where both augmentations are isomorphisms. -/
theorem isIso_singularCohomologyMap_zero_of_pathConnectedSpace {X Y : TopCat.{w}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) (k : Type*) [Ring k] [Linear k C] :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f 0) :=
  have e : ((singularHomologyFunctor C 0).obj R).map f ≫ Y.singularHomology₀ε R =
      X.singularHomology₀ε R :=
    SSet.homologyMap_homology₀ε R (toSSet.map f)
  have : IsIso (((singularHomologyFunctor C 0).obj R).map f) := IsIso.of_isIso_fac_right e
  isIso_singularCohomologyMap_zero_of_isIso_singularHomologyFunctor_map f k

/-- *A map out of a path-connected space induces a surjection on $`H^0`*, for every coefficient
object and every target. -/
theorem surjective_singularCohomologyMap_zero_of_pathConnectedSpace {X Y : TopCat.{w}}
    [PathConnectedSpace X] (f : X ⟶ Y) (k : Type*) [Ring k] [Linear k C] :
    Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f 0) := by
  -- The composite `pt ⟶ X ⟶ Y ⟶ pt` through a point of `X` is the identity, and `pt ⟶ X`
  -- induces an isomorphism on `H⁰`.
  let i : TopCat.of PUnit.{w + 1} ⟶ X := TopCat.ofHom (.const _ (Classical.arbitrary X))
  let c : Y ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (.const _ PUnit.unit)
  have : PathConnectedSpace (TopCat.of PUnit.{w + 1}) := inferInstanceAs (PathConnectedSpace PUnit)
  have := isIso_singularCohomologyMap_zero_of_pathConnectedSpace (R := R) (M := M) i k
  have hic : i ≫ f ≫ c = 𝟙 _ := TopCat.ext fun _ ↦ rfl
  intro y
  refine ⟨TopCat.singularCohomologyMap c 0 (TopCat.singularCohomologyMap i 0 y),
    (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap i 0)).1 ?_⟩
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← singularCohomologyMap_comp, ← singularCohomologyMap_comp, Category.assoc, hic,
    singularCohomologyMap_id, ConcreteCategory.id_apply]

end TopCat

namespace TopPair

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R M : C}

/-- *The Kronecker map of relative singular cohomology* from $`H^n(X, A; R, M)` to
$`(H_n(X, A; R) \longrightarrow M)` of a topological pair: it sends the class of a relative singular
cocycle $`\varphi` to the morphism which on the class of a relative singular cycle is $`\varphi`
evaluated on that cycle ({forward}`TopPair.singularKronecker_homologyπ`). -/
def singularKronecker (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    P.singularCohomology R k M n →ₗ[k] (P.singularHomology R n ⟶ M) :=
  TauCeti.ChainComplex.kronecker k (P.singularChainComplex R) M n

/-- The Kronecker map of relative singular cohomology is the Kronecker map of the relative singular
chain complex. -/
lemma singularKronecker_def (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ) :
    P.singularKronecker (R := R) (M := M) k n =
      TauCeti.ChainComplex.kronecker k (P.singularChainComplex R) M n :=
  (rfl)

/-- The relative Kronecker map on the classes of a relative singular cocycle and a relative
singular cycle is the cocycle evaluated on the cycle. -/
@[simp, reassoc]
lemma singularKronecker_homologyπ (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] (n : ℕ)
    (φ : (P.singularCochainComplex R k M).cycles n) :
    (P.singularChainComplex R).homologyπ n ≫
        P.singularKronecker k n ((P.singularCochainComplex R k M).homologyπ n φ) =
      (P.singularChainComplex R).iCycles n ≫ (P.singularCochainComplex R k M).iCycles n φ :=
  TauCeti.ChainComplex.kronecker_homologyπ n φ

/-- *Naturality of the relative Kronecker map*,
$`\langle f^*\alpha, x\rangle = \langle \alpha, f_*x\rangle`: for a map of topological pairs
$`f : P \longrightarrow P'`, evaluating the pull-back of a relative class of {lean}`P'` is
evaluating the class after pushing forward along {lean}`f`. -/
lemma singularKronecker_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (k : Type*) [Ring k]
    [Linear k C] (n : ℕ) (α : P'.singularCohomology R k M n) :
    P.singularKronecker k n (TopPair.singularCohomologyMap f n α) =
      P.singularHomologyMap f R n ≫ P'.singularKronecker k n α :=
  TauCeti.ChainComplex.kronecker_naturality (singularChainComplexMap f R) n α

/-- *The universal coefficient theorem for injective coefficients, relative form*: for an injective
object {lean}`M`, the Kronecker map from $`H^n(X, A; R, M)` to $`(H_n(X, A; R) \longrightarrow M)`
of relative singular cohomology is bijective. -/
theorem singularKronecker_bijective (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [Injective M] (n : ℕ) : Function.Bijective (P.singularKronecker (R := R) (M := M) k n) :=
  TauCeti.ChainComplex.kronecker_bijective n

/-- Evaluating the image in $`H^n(X; R, M)` of a relative class $`\alpha \in H^n(X, A; R, M)` is
evaluating {lean}`α` after the map $`H_n(X; R) \longrightarrow H_n(X, A; R)`. -/
lemma singularKronecker_singularCohomologyπ (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    (n : ℕ) (α : P.singularCohomology R k M n) :
    P.fst.singularKronecker k n (P.singularCohomologyπ R k M n α) =
      P.singularHomologyπ R n ≫ P.singularKronecker k n α :=
  TauCeti.ChainComplex.kronecker_naturality (P.singularChainComplexπ R) n α

/-- Element-wise form of {name}`TopPair.singularKronecker_singularCohomologyπ`, in a concrete
category: evaluating the image in $`H^n(X; R, M)` of a relative class $`\alpha \in H^n(X, A; R, M)`
on $`x \in H_n(X; R)` is evaluating {lean}`α` on the image of {lean}`x` in $`H_n(X, A; R)`. -/
lemma singularKronecker_singularCohomologyπ_apply {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] (P : TopPair.{w})
    (k : Type*) [Ring k] [Linear k C] (n : ℕ) (α : P.singularCohomology R k M n)
    (x : ToType (((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj P.fst)) :
    P.fst.singularKronecker k n (P.singularCohomologyπ R k M n α) x =
      P.singularKronecker k n α (P.singularHomologyπ R n x) :=
  (ConcreteCategory.congr_hom (singularKronecker_singularCohomologyπ P k n α) x).trans
    (ConcreteCategory.comp_apply _ _ _)

/-- *Naturality of the relative Kronecker map in the chain coefficients*,
$`\langle f^*\alpha, x\rangle = \langle \alpha, f_*x\rangle`: for a morphism
$`f : R' \longrightarrow R` of chain coefficients, evaluating the class pulled back along {lean}`f`
on $`H_n(X, A; R')` is evaluating {lean}`α` after the map
$`H_n(X, A; R') \longrightarrow H_n(X, A; R)` induced by {lean}`f`. -/
lemma singularKronecker_singularCohomologyChainCoefficientMap (P : TopPair.{w}) (k : Type*)
    [Ring k] [Linear k C] {R' : C} (f : R' ⟶ R) (n : ℕ) (α : P.singularCohomology R k M n) :
    P.singularKronecker k n (P.singularCohomologyChainCoefficientMap k M f n α) =
      P.singularHomologyCoefficientMap f n ≫ P.singularKronecker k n α :=
  TauCeti.ChainComplex.kronecker_naturality _ n α

/-- Evaluation of relative singular cohomology on relative homology commutes with changing the
cochain values by postcomposition, $`\langle g_*\alpha, x\rangle = g\langle \alpha, x\rangle`. -/
lemma singularKronecker_coefficient_naturality (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] {N : C} (g : M ⟶ N) (n : ℕ) (α : P.singularCohomology R k M n) :
    P.singularKronecker k n
        (HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n α) =
      P.singularKronecker k n α ≫ g :=
  TauCeti.ChainComplex.kronecker_coefficient_naturality g n α

end TopPair
