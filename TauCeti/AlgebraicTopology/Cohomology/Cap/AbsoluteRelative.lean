/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Cap.Connecting
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Pairing
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup
import scripts.DocRoles

set_option doc.verso true

/-!
# The cap product of absolute cohomology with relative homology

For a topological pair $`(X, A)`, capping a singular $`n`-simplex $`\sigma` of $`X` with a cochain
$`\varphi` of $`X` of degree $`p` gives $`\varphi(\sigma|[0, \ldots, p])` times the back face
$`\sigma|[p, \ldots, n]`. If $`\sigma` lies in $`A`, so does its back face: capping with an absolute
cochain sends the chains of $`A` to chains of $`A`, and descends to relative chains, with values in
relative chains. On homology this is the cap product

$`H^p(X; M) \otimes H_n(X, A) \longrightarrow H_q(X, A)`,  $`p + q = n`,

the second of the two same-pair cap products, next to
$`H^p(X, A) \otimes H_n(X, A) \longrightarrow H_q(X)` of {name}`TopPair.singularCap`. It is the cap
product of Poincaré–Lefschetz duality: for a compact $`R`-oriented $`m`-manifold $`M` with boundary,
capping with the relative fundamental class $`[M] \in H_m(M, \partial M; R)` is an isomorphism
$`H^p(M; R) \cong H_{m - p}(M, \partial M; R)`.

The construction caps along the descent $`C(X, A) \longrightarrow C(X) \otimes C(X, A)` of the
Alexander–Whitney diagonal, followed by the quotient map on the second factor
({name}`TopPair.rightAlexanderWhitneyDiagonal`, in
{module}`TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup`), and lets the
coefficients act on relative chains through the descent
$`M \otimes C(X, A; S) \longrightarrow C(X, A; N)` of the coefficient pairing
({name}`SSetPair.chainComplexPairing`). The coefficients are as for the absolute cap product
{name}`TopCat.singularCap`: a coefficient morphism $`u : T \longrightarrow R \otimes S` and a
pairing $`\mu : M \otimes S \longrightarrow N` in an abelian monoidal category.

## Main definitions and results

* {forward}`TopPair.absoluteSingularCap`: the cap product
  $`H^p(X; R, M) \longrightarrow (H_n(X, A; T) \longrightarrow H_q(X, A; N))`, with
  {forward}`TopPair.absoluteSingularCap_homologyπ` computing it on classes of relative cycles and
  absolute cocycles.
* {forward}`TopPair.singularHomologyπ_comp_absoluteSingularCap`: compatibility with the absolute cap
  product, $`j_*(x \frown \alpha) = j_*x \frown \alpha` for
  $`j_* : H_n(X) \longrightarrow H_n(X, A)`.
* {forward}`TopPair.absoluteSingularCap_naturality`: naturality in maps of pairs, the projection
  formula $`f_*(x \frown f^*\alpha) = f_*x \frown \alpha`.
* {forward}`TopPair.absoluteSingularCap_comp_singularHomologyδ`: compatibility with the connecting
  morphism $`\partial` of the pair,
  $`\partial(x \frown \alpha) = (-1)^p \partial x \frown \alpha|_A`.
* {forward}`TopPair.absoluteSingularCap_singularCohomologyπ`: compatibility with the relative cap
  product, $`x \frown j^*\beta = j_*(x \frown \beta)` for $`\beta \in H^p(X, A)`,
  $`j^* : H^p(X, A) \longrightarrow H^p(X)` and $`j_* : H_q(X) \longrightarrow H_q(X, A)`.
* {forward}`TopPair.absoluteSingularCapWith`: for abelian groups, capping with a fixed class
  $`\gamma \in H_n(X, A; \mathbb{Z})` as a morphism $`H^p(X; L) \longrightarrow H_q(X, A; L)`.

With the absolute cap product on $`X` and on $`A`, capping with $`\alpha` therefore commutes, up to
the sign $`(-1)^p` at the connecting morphisms, with the maps of the long exact sequence of the
pair: with $`i_*` by {name}`TopCat.singularCap_naturality`, with $`j_*` by
{forward}`TopPair.singularHomologyπ_comp_absoluteSingularCap`, and with $`\partial` by
{forward}`TopPair.absoluteSingularCap_comp_singularHomologyδ`. Capping a fixed relative class with
relative cohomology classes and with their images in absolute cohomology is compatible in the same
way ({forward}`TopPair.absoluteSingularCap_singularCohomologyπ`): both are the cap product along the
descent $`C(X, A) \longrightarrow C(X, A) \otimes C(X, A)` of the Alexander–Whitney diagonal with
values in relative chains. These are the squares of the comparison of the cohomology and homology
sequences of a manifold with boundary in Lefschetz duality.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3,
  the relative cap product $`H_n(X, A) \times H^p(X) \longrightarrow H_{n - p}(X, A)` and its
  compatibility with the long exact sequences of pairs used for Lefschetz duality.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TopPair

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

/-- *The cap product of absolute cohomology with relative homology*,
$`H^p(X; R, M) \longrightarrow (H_n(X, A; T) \longrightarrow H_q(X, A; N))` for $`p + q = n`: the
cap product of relative homology classes and absolute cohomology classes along the right relative
Alexander–Whitney diagonal {lean}`P.rightAlexanderWhitneyDiagonal u` and the chain map on relative
chains induced by the pairing $`\mu : M \otimes S \longrightarrow N`, {lean}`k`-linear in the
cohomology class. -/
def absoluteSingularCap (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] [MonoidalLinear k C]
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n) :
    P.fst.singularCohomology R k M p →ₗ[k] (P.singularHomology T n ⟶ P.singularHomology N q) :=
  TauCeti.ChainComplex.cap k (P.rightAlexanderWhitneyDiagonal u)
    ((toSSetPair.obj P).chainComplexPairing μ) p q n h

/-- The cap product of absolute cohomology with relative homology is the cap product of chains and
cochains along the right relative Alexander–Whitney diagonal and the chain map on relative chains
induced by the coefficient pairing. -/
lemma absoluteSingularCap_def (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n) :
    P.absoluteSingularCap k u μ p q n h =
      TauCeti.ChainComplex.cap k (P.rightAlexanderWhitneyDiagonal u)
        ((toSSetPair.obj P).chainComplexPairing μ) p q n h :=
  (rfl)

/-- The cap product of the class of a relative cycle with the class of an absolute cocycle is the
class of their cap product. -/
@[reassoc (attr := simp)]
lemma absoluteSingularCap_homologyπ (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (φ : (P.fst.singularCochainComplex R k M).cycles p) :
    (P.singularChainComplex T).homologyπ n ≫
        P.absoluteSingularCap k u μ p q n h
          ((P.fst.singularCochainComplex R k M).homologyπ p φ) =
      TauCeti.ChainComplex.capCycles k (P.rightAlexanderWhitneyDiagonal u)
          ((toSSetPair.obj P).chainComplexPairing μ) p q n h φ ≫
        (P.singularChainComplex N).homologyπ q :=
  TauCeti.ChainComplex.cap_homologyπ _ _ _ _ _ _ _

/-- *Compatibility of the absolute and relative cap products*: for a class $`x` of $`H_n(X)` with
image $`j_*x` in $`H_n(X, A)` and a class {lean}`α` of $`H^p(X)`,
$`j_*(x \frown \alpha) = j_*x \frown \alpha`. -/
lemma singularHomologyπ_comp_absoluteSingularCap (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (α : P.fst.singularCohomology R k M p) :
    P.singularHomologyπ T n ≫ P.absoluteSingularCap k u μ p q n h α =
      P.fst.singularCap k u μ p q n h α ≫ P.singularHomologyπ N q := by
  have := TauCeti.ChainComplex.cap_naturality (k := k) (P.rightAlexanderWhitneyDiagonal u)
    ((toSSetPair.obj P).chainComplexPairing μ) (P.fst.alexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing μ) (P.singularChainComplexπ T) (𝟙 _)
    (P.singularChainComplexπ S) (P.singularChainComplexπ N)
    (singularChainComplexπ_rightAlexanderWhitneyDiagonal P u)
    (SSetPair.chainComplexπ_chainComplexPairing (toSSetPair.obj P) μ).symm p q n h α
  rw [ChainComplex.homologyMap_linearYonedaFunctor_map_id, ModuleCat.id_apply] at this
  rw [TopCat.singularCap_def, absoluteSingularCap_def]
  exact this.symm

/-- *Compatibility of the cap products with the map from relative to absolute cohomology*: for a
class {lean}`β` of $`H^p(X, A)` with image $`j^*\beta` in $`H^p(X)` and a class $`x` of
$`H_n(X, A)`, capping $`x` with $`j^*\beta` is the image of the relative cap product
$`x \frown \beta \in H_q(X)` under $`j_* : H_q(X) \longrightarrow H_q(X, A)`, that is
$`x \frown j^*\beta = j_*(x \frown \beta)`. -/
lemma absoluteSingularCap_singularCohomologyπ (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (β : P.singularCohomology R k M p) :
    P.absoluteSingularCap k u μ p q n h (P.singularCohomologyπ R k M p β) =
      P.singularCap k u μ p q n h β ≫ P.singularHomologyπ N q := by
  -- Both sides are the cap product along the diagonal `C(X, A) ⟶ C(X, A) ⊗ C(X, A)` with values
  -- in the relative chains, by naturality of the cap product along the two quotient maps.
  have h₁ := TauCeti.ChainComplex.cap_naturality (k := k)
    (P.rightAlexanderWhitneyDiagonal u ≫ (P.singularChainComplexπ R ▷ P.singularChainComplex S))
    ((toSSetPair.obj P).chainComplexPairing μ) (P.rightAlexanderWhitneyDiagonal u)
    ((toSSetPair.obj P).chainComplexPairing μ) (𝟙 _) (P.singularChainComplexπ R) (𝟙 _) (𝟙 _)
    (Category.id_comp _) (by simp) p q n h β
  have h₂ := TauCeti.ChainComplex.cap_naturality (k := k)
    (P.rightAlexanderWhitneyDiagonal u ≫ (P.singularChainComplexπ R ▷ P.singularChainComplex S))
    ((toSSetPair.obj P).chainComplexPairing μ) (P.alexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing μ) (𝟙 _) (𝟙 _) (P.singularChainComplexπ S)
    (P.singularChainComplexπ N)
    ((Category.id_comp _).trans
      (alexanderWhitneyDiagonal_whiskerLeft_singularChainComplexπ P u).symm)
    (SSetPair.chainComplexπ_chainComplexPairing (toSSetPair.obj P) μ).symm p q n h β
  rw [ChainComplex.homologyMap_linearYonedaFunctor_map_id, ModuleCat.id_apply,
    HomologicalComplex.homologyMap_id, Category.id_comp] at h₂
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_id, Category.comp_id,
    Category.id_comp] at h₁
  rw [absoluteSingularCap_def, singularCap_def]
  exact h₁.trans h₂.symm

/-- *Naturality of the cap product of absolute cohomology with relative homology*, the projection
formula $`f_*(x \frown f^*\alpha) = f_*x \frown \alpha`: for a map of pairs
$`f : (X, A) \longrightarrow (Y, B)`, capping with the pull-back of a cohomology class of $`Y` and
pushing forward along {lean}`f` is pushing forward along {lean}`f` and capping with the class. -/
lemma absoluteSingularCap_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (k : Type*) [Ring k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ)
    (h : p + q = n) (α : P'.fst.singularCohomology R k M p) :
    P.absoluteSingularCap k u μ p q n h (TopCat.singularCohomologyMap (Hom.fst f) p α) ≫
        TopPair.singularHomologyMap f N q =
      TopPair.singularHomologyMap f T n ≫ P'.absoluteSingularCap k u μ p q n h α :=
  TauCeti.ChainComplex.cap_naturality _ _ _ _ _ _ _ _
    (rightAlexanderWhitneyDiagonal_naturality f u)
    (SSetPair.chainComplexPairing_naturality (toSSetPair.map f) μ).symm p q n h α

/-- *The cap product with an absolute class commutes with the connecting morphism of a pair*, up to
the sign $`(-1)^p`: for a class $`x` of $`H_{n'}(X, A)` and a class {lean}`α` of $`H^p(X)`, the
connecting morphism $`\partial : H_{q'}(X, A) \longrightarrow H_q(A)` sends $`x \frown \alpha` to
$`(-1)^p \partial x \frown \alpha|_A`, where $`\alpha|_A` is the restriction of {lean}`α` to the
subspace, $`p + q = n`, $`q + 1 = q'` and $`n + 1 = n'`. -/
theorem absoluteSingularCap_comp_singularHomologyδ (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n q' n' : ℕ)
    (h : p + q = n) (h' : p + q' = n') (α : P.fst.singularCohomology R k M p)
    (hq : q + 1 = q' := by lia) (hn : n + 1 = n' := by lia) :
    P.absoluteSingularCap k u μ p q' n' h' α ≫ P.singularHomologyδ N q' q hq =
      ((-1 : ℤ) ^ p) • (P.singularHomologyδ T n' n hn ≫
        P.snd.singularCap k u μ p q n h (TopCat.singularCohomologyMap P.map p α)) := by
  rw [absoluteSingularCap_def, TopCat.singularCap_def]
  exact TauCeti.ChainComplex.cap_comp_δ (P.shortExact_singularChainComplexShortComplex T)
    (P.shortExact_singularChainComplexShortComplex N) (P.snd.alexanderWhitneyDiagonal u)
    (P.fst.alexanderWhitneyDiagonal u) (P.rightAlexanderWhitneyDiagonal u)
    ((TopCat.toSSet.obj P.snd).chainComplexPairing μ)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing μ) ((toSSetPair.obj P).chainComplexPairing μ)
    (SSet.chainComplexMap (TopCat.toSSet.map P.map) R)
    (SSet.chainComplexMap (TopCat.toSSet.map P.map) S) (P.singularChainComplexπ S)
    (TopCat.alexanderWhitneyDiagonal_naturality P.map u)
    (SSet.chainComplexPairing_naturality (TopCat.toSSet.map P.map) μ).symm
    (singularChainComplexπ_rightAlexanderWhitneyDiagonal P u)
    (SSetPair.chainComplexπ_chainComplexPairing (toSSetPair.obj P) μ).symm p q n q' n' h h' α hq hn

section FixedClass

/-! ### Capping with a fixed integral class -/

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- *Capping absolute cohomology with a fixed relative homology class*
$`\gamma \in H_n(X, A; \mathbb{Z})` of a pair $`P = (X, A)`: the map
$`H^p(X; L) \longrightarrow H_q(X, A; L)`, $`\alpha \mapsto \gamma \frown \alpha`, for $`p + q = n`.
-/
def absoluteSingularCapWith (P : TopPair.{0}) (L : ModuleCat.{0} ℤ) {n : ℕ}
    (γ : P.singularHomology (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n) (p q : ℕ)
    (h : p + q = n) :
    P.fst.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p ⟶ P.singularHomology L q :=
  -- As for `TopPair.singularCapWith`, the `ℤ`-linear structure is that of the objects of
  -- `ModuleCat ℤ`, not the one `AddMonoidHom.toIntLinearMap` would use.
  let f := (LinearMap.applyₗ (R := ℤ) γ).toAddMonoidHom.comp <|
    ModuleCat.homAddEquiv.toAddMonoidHom.comp
      (P.absoluteSingularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h).toAddMonoidHom
  ModuleCat.ofHom { f with map_smul' := map_intCast_smul f ℤ ℤ }

/-- Capping with a fixed class {lean}`γ` evaluates the cap product of absolute cohomology with
relative homology at {lean}`γ`. -/
lemma absoluteSingularCapWith_apply (P : TopPair.{0}) (L : ModuleCat.{0} ℤ) {n : ℕ}
    (γ : P.singularHomology (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n) (p q : ℕ)
    (h : p + q = n) (α : P.fst.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    P.absoluteSingularCapWith L γ p q h α =
      (P.absoluteSingularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h α).hom γ :=
  (rfl)

end FixedClass

end TopPair
