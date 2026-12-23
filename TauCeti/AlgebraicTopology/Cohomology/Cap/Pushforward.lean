/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Cap.ChainMap
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.CategoryTheory.Preadditive.Injective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative cap product followed by push-forward

For a topological pair $`P = (X, Z)`, a continuous map $`p_0 : X \longrightarrow Y`, and a relative
class $`u \in H^n(X, Z; K)` over a commutative ring $`K`, this file defines the homological
counterpart of {name}`TopPair.pullbackCup`,

{forward}`TopPair.pushforwardCap`: $`H_m(X, Z; A) \longrightarrow H_p(Y; A)`,
$`x \mapsto p_{0*}(x \frown u)` ($`n + p = m`),

as a $`K`-linear map in $`u` for any $`K`-module $`A`. Applied to the Thom pair $`(E, E_0)` of a
bundle and its projection $`\pi : E \longrightarrow B`, this is
{name (scope := "TauCeti.Topology.VectorBundle.Thom.Homology")}`TauCeti.homologyThomMap`.

Under the Kronecker pairing ({name}`TopPair.singularCap_comp_singularKronecker`) and graded
commutativity ({name}`TopPair.singularCup_gradedComm`),
{forward (full := TopPair.pushforwardCap)}`pushforwardCap` is transpose to
{name}`TopPair.pullbackCup` up to $`(-1)^{n p}`:
$`\langle a, p_{0*}(x \frown u)\rangle = (-1)^{n p} \langle p_0^* a \smile u, x\rangle`
({forward}`TopPair.pushforwardCap_comp_singularKronecker`). Over a field $`K`, universal coefficient
duality ({name}`TopCat.singularCohomologyDualEquiv`, {name}`TopPair.singularCohomologyDualEquiv`)
implies that bijectivity of $`p_{0*}(- \frown u)` on $`K`-homology is equivalent to that of
$`p_0^*(-) \smile u` on $`K`-cohomology ({forward}`TopPair.bijective_pushforwardCap_iff`). Over any
commutative ring $`K`, when the Kronecker maps of $`Y` in degree $`p` and of $`(X, Z)` in degree
$`m` are bijective, invertibility of $`p_{0*}(- \frown u)` yields bijectivity of
{name}`TopPair.pullbackCup` for $`M`
({forward}`TopPair.bijective_pullbackCup_of_isIso_pushforwardCap`). Conversely, over any commutative
ring, if $`p_0^*(-) \smile u` is bijective with coefficients in every injective $`K`-module, then
$`p_{0*}(- \frown u)` is an isomorphism on $`K`-homology
({forward}`TopPair.isIso_pushforwardCap_of_bijective_pullbackCup`): for injective coefficients the
Kronecker maps are bijective, so precomposition with $`p_{0*}(- \frown u)` is bijective on morphisms
into every injective module, and injective modules detect isomorphisms
({name}`CategoryTheory.Injective.isCoseparating_isInjective` and
{name}`CategoryTheory.ObjectProperty.IsCoseparating.isCodetecting`).

At the chain level, a relative cocycle $`\varphi` of degree $`n` representing $`u` gives a chain map
$`x \mapsto (-1)^{n p} p_{0*}(x \frown \varphi)` from the relative chains of $`(X, Z)` to the chains
of $`Y` placed $`n` degrees higher ({forward}`TopPair.pushforwardCapChainMap`, an instance of
{name}`TauCeti.ChainComplex.capChainMap`). It induces $`p_{0*}(- \frown u)` on homology up to sign,
so it is a quasi-isomorphism when $`p_{0*}(- \frown u)` is an isomorphism in every degree and the
relative homology vanishes below $`n` ({forward}`TopPair.quasiIso_pushforwardCapChainMap`), and it
is natural in maps of pairs ({forward}`TopPair.pushforwardCapChainMap_naturality`). This is the form
in which the homology Thom isomorphism can be compared with chain maps, for instance equivariant
ones.

The map $`x \mapsto p_{0*}(x \frown u)` is linear over the cohomology ring of $`Y` up to sign, the
*projection formula*
$`p_{0*}((x \frown p_0^* \psi) \frown u) = (-1)^{n r} p_{0*}(x \frown u) \frown \psi` for
$`\psi \in H^r(Y; K)`, where $`x \frown p_0^* \psi` is the cap product of absolute cohomology with
relative homology ({forward}`TopPair.map_singularCap_absoluteSingularCap`, and
{forward}`TopPair.pushforwardCap_absoluteSingularCap` for
{forward (full := TopPair.pushforwardCap)}`pushforwardCap`). Both sides are compared through their
Kronecker pairings with classes with injective coefficients, which separate homology classes: by
{name}`TopPair.absoluteSingularCap_comp_singularKronecker` and
{name}`TopPair.singularCap_comp_singularKronecker` the pairings are those of cup products, which
agree up to the sign by graded commutativity and associativity of the cup product of absolute and
relative cohomology ({forward}`TopPair.singularCup_cup_alexanderWhitneyDiagonal`). For the Thom pair
of a vector bundle this is the linearity of the homology Thom map over the cohomology of the base.

## Main definitions and results

* {forward}`TopPair.pushforwardCap`, {forward}`TopPair.pushforwardCap_naturality`:
  $`x \mapsto p_{0*}(x \frown u)` and naturality.
* {forward}`TopPair.pushforwardCap_eq_cap`:
  {forward (full := TopPair.pushforwardCap)}`pushforwardCap` as a single
  {name}`TauCeti.ChainComplex.cap`.
* {forward}`TopPair.pushforwardCap_comp_singularKronecker`: Kronecker duality with
  {name}`TopPair.pullbackCup`.
* {forward}`TopPair.bijective_pushforwardCap_iff`: field duality between
  {forward (full := TopPair.pushforwardCap)}`pushforwardCap` and
  {name (full := TopPair.pullbackCup)}`pullbackCup`.
* {forward}`TopPair.bijective_pullbackCup_of_isIso_pushforwardCap`: duality transferring
  invertibility of {forward (full := TopPair.pushforwardCap)}`pushforwardCap` to bijectivity of
  {name (full := TopPair.pullbackCup)}`pullbackCup` when the Kronecker maps in degrees $`p` and $`m`
  are bijective.
* {forward}`TopPair.isIso_pushforwardCap_of_bijective_pullbackCup`: over any commutative ring,
  bijectivity of {name (full := TopPair.pullbackCup)}`pullbackCup` for all injective coefficient
  modules makes {forward (full := TopPair.pushforwardCap)}`pushforwardCap` an isomorphism.
* {forward}`TopPair.pushforwardCapChainMap`: $`x \mapsto p_{0*}(x \frown \varphi)` for a relative
  cocycle $`\varphi`, as a chain map to the shifted chains of $`Y`, with its naturality
  {forward}`TopPair.pushforwardCapChainMap_naturality`.
* {forward}`TopPair.homologyMap_pushforwardCapChainMap_comp_extendHomologyIso_hom`: on homology it
  is {forward (full := TopPair.pushforwardCap)}`pushforwardCap` of the class of $`\varphi`, up to
  sign.
* {forward}`TopPair.quasiIso_pushforwardCapChainMap`: it is a quasi-isomorphism when
  {forward (full := TopPair.pushforwardCap)}`pushforwardCap` of the class is an isomorphism in every
  degree and the relative homology vanishes below $`n`.
* {forward}`TopPair.singularCup_cup_alexanderWhitneyDiagonal`:
  $`a \smile (v \smile b) = (-1)^{n r} v \smile (a \smile b)` for a relative class $`v` and absolute
  classes $`a` and $`b`.
* {forward}`TopPair.map_singularCap_absoluteSingularCap`,
  {forward}`TopPair.pushforwardCap_absoluteSingularCap`: the projection formula
  $`p_{0*}((x \frown p_0^* \psi) \frown u) = (-1)^{n r} p_{0*}(x \frown u) \frown \psi`.

## References

* E. H. Spanier, _Algebraic Topology_, Chapter 5, §§6–7.
* A. Hatcher, _Algebraic Topology_, §3.3.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory

universe w

namespace TopPair

/-- For $`P = (X, Z)`, $`p_0 : X \longrightarrow Y`, and $`u \in H^n(X, Z; K)`, the morphism
$`H_m(X, Z; A) \longrightarrow H_p(Y; A)`, $`x \mapsto p_{0*}(x \frown u)` ($`n + p = m`),
{lean}`K`-linear in $`u` ({name}`TopPair.singularCap` followed by $`H_p(p_0)`, paired via the left
unitor $`K \otimes A \cong A`). -/
def pushforwardCap {K : Type w} [CommRing K] (P : TopPair.{w}) {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y)
    (A : ModuleCat.{w} K) (n p m : ℕ) (h : n + p = m) :
    P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n →ₗ[K]
      (P.singularHomology A m ⟶
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).obj Y) :=
  Linear.rightComp K _
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map p₀) ∘ₗ
    P.singularCap K (λ_ A).inv (λ_ A).hom n p m h

/-- {name}`TopPair.pushforwardCap` is {name}`TopPair.singularCap` postcomposed with
$`H_p(-; A)(p_0)`. -/
theorem pushforwardCap_apply {K : Type w} [CommRing K] (P : TopPair.{w}) {Y : TopCat.{w}}
    (p₀ : P.fst ⟶ Y) (A : ModuleCat.{w} K) {n p m : ℕ} (h : n + p = m)
    (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    P.pushforwardCap p₀ A n p m h u = P.singularCap K (λ_ A).inv (λ_ A).hom n p m h u ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map p₀ := (rfl)

/-- {name}`TopPair.pushforwardCap` is the cap product {name}`TauCeti.ChainComplex.cap` along the
relative Alexander–Whitney diagonal, with the pairing of coefficients followed by the push-forward
along {lean}`p₀` as the action. -/
theorem pushforwardCap_eq_cap {K : Type w} [CommRing K] (P : TopPair.{w}) {Y : TopCat.{w}}
    (p₀ : P.fst ⟶ Y) (A : ModuleCat.{w} K) {n p m : ℕ} (h : n + p = m)
    (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    P.pushforwardCap p₀ A n p m h u =
      TauCeti.ChainComplex.cap K (P.alexanderWhitneyDiagonal (λ_ A).inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ A).hom ≫
          SSet.chainComplexMap (TopCat.toSSet.map p₀) A) n p m h u := by
  have := TauCeti.ChainComplex.cap_naturality (k := K) (P.alexanderWhitneyDiagonal (λ_ A).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ A).hom ≫
      SSet.chainComplexMap (TopCat.toSSet.map p₀) A)
    (P.alexanderWhitneyDiagonal (λ_ A).inv) ((TopCat.toSSet.obj P.fst).chainComplexPairing
      (λ_ A).hom) (𝟙 _) (𝟙 _) (𝟙 _) (SSet.chainComplexMap (TopCat.toSSet.map p₀) A)
    (by simp) (by simp) n p m h u
  simp only [op_id, CategoryTheory.Functor.map_id, TauCeti.ChainComplex.linearYonedaFunctor_obj,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
    Category.id_comp] at this
  rw [pushforwardCap_apply, singularCap_def]
  exact this

/-- *Naturality of $`x \mapsto p_{0*}(x \frown u)`* in maps of pairs covering maps of targets. -/
theorem pushforwardCap_naturality {K : Type w} [CommRing K] {P P' : TopPair.{w}}
    {Y Y' : TopCat.{w}} (φ : P' ⟶ P) (p₀ : P.fst ⟶ Y) (p₀' : P'.fst ⟶ Y') (g : Y' ⟶ Y)
    (hφ : TopPair.Hom.fst φ ≫ p₀ = p₀' ≫ g) (A : ModuleCat.{w} K) {n p m : ℕ} (h : n + p = m)
    (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    P'.pushforwardCap p₀' A n p m h (TopPair.singularCohomologyMap φ n u) ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map g =
      TopPair.singularHomologyMap φ A m ≫ P.pushforwardCap p₀ A n p m h u := by
  rw [pushforwardCap_apply, pushforwardCap_apply, Category.assoc, ← Functor.map_comp, ← hφ,
    Functor.map_comp, ← Category.assoc, TopPair.singularCap_naturality, Category.assoc]

/-- *Kronecker duality between {name}`TopPair.pushforwardCap` and {name}`TopPair.pullbackCup`*:
$`\langle a, p_{0*}(x \frown u)\rangle = (-1)^{n p} \langle p_0^* a \smile u, x\rangle` for
$`u \in H^n(P; K)`, $`a \in H^p(Y; K, M)`, $`n + p = m`.
-/
theorem pushforwardCap_comp_singularKronecker {K : Type w} [CommRing K] (P : TopPair.{w})
    {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y) {M : ModuleCat.{w} K} {n p m : ℕ} (h : n + p = m)
    (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : Y.singularCohomology (ModuleCat.of K K) K M p) :
    P.pushforwardCap p₀ (ModuleCat.of K K) n p m h u ≫ Y.singularKronecker K p a =
      ((-1 : ℤ) ^ (n * p)) • P.singularKronecker K m (P.pullbackCup M p₀ n p m (by omega) u a) := by
  rw [pushforwardCap_apply, Category.assoc, ← TopCat.singularKronecker_naturality,
    TopPair.singularCap_comp_singularKronecker, TopPair.pullbackCup_apply,
    TopPair.singularCup_gradedComm K P (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
      (u' := (λ_ (ModuleCat.of K K)).inv) (μ' := (λ_ M).hom) (μ := (ρ_ M).hom) ?_ ?_ (by omega),
    map_zsmul, mul_comm]
  -- `𝟙_ (ModuleCat K)` is definitionally `ModuleCat.of K K`.
  · rfl
  · rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, ← unitors_inv_equal]
    rfl
  · exact braiding_leftUnitor M

/-- *Over a field, {name}`TopPair.pushforwardCap` is bijective if and only if
{name}`TopPair.pullbackCup` is* ($`n + p = m`, coefficients in {lean}`K`). -/
theorem bijective_pushforwardCap_iff {K : Type w} [Field K] (P : TopPair.{w}) {Y : TopCat.{w}}
    (p₀ : P.fst ⟶ Y) {n p m : ℕ} (h : n + p = m)
    (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    Function.Bijective (P.pushforwardCap p₀ (ModuleCat.of K K) n p m h u).hom ↔
      Function.Bijective (P.pullbackCup (ModuleCat.of K K) p₀ n p m (by omega) u) := by
  set T := (P.pushforwardCap p₀ (ModuleCat.of K K) n p m h u).hom
  have hc : ((-1 : K) ^ (n * p)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have key (a) : P.singularCohomologyDualEquiv m
      (P.pullbackCup (ModuleCat.of K K) p₀ n p m (by omega) u a) =
      LinearEquiv.smulOfNeZero K _ _ hc (T.dualMap (Y.singularCohomologyDualEquiv p a)) := by
    ext x
    have hx := congrArg (fun φ ↦ φ.hom x) (P.pushforwardCap_comp_singularKronecker p₀ h u a)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zsmul,
      LinearMap.smul_apply] at hx
    rw [LinearEquiv.smulOfNeZero_apply, LinearMap.smul_apply, LinearMap.dualMap_apply,
      TopPair.singularCohomologyDualEquiv_apply, TopCat.singularCohomologyDualEquiv_apply, hx]
    simp [← Int.cast_smul_eq_zsmul K, ← mul_assoc, ← mul_pow]
  have e : ⇑(P.pullbackCup (ModuleCat.of K K) p₀ n p m (by omega) u) =
      ⇑(P.singularCohomologyDualEquiv m).symm ∘ ⇑(LinearEquiv.smulOfNeZero K _ _ hc) ∘
        ⇑T.dualMap ∘ ⇑(Y.singularCohomologyDualEquiv p) :=
    funext fun a ↦ by simp only [Function.comp_apply, ← key, LinearEquiv.symm_apply_apply]
  rw [e, EquivLike.comp_bijective, EquivLike.comp_bijective, EquivLike.bijective_comp,
    LinearMap.dualMap_bijective_iff]

/-- Over a commutative ring {lean}`K`, if the Kronecker maps of {lean}`Y` in degree {lean}`p` and of
{lean}`P` in degree {lean}`m` are bijective and {name}`TopPair.pushforwardCap` in degree
$`m = n + p` is an isomorphism in {lean}`ModuleCat K`, then {name}`TopPair.pullbackCup` in degree
{lean}`p` ($`p + n = m`) is bijective for {lean}`M`. -/
theorem bijective_pullbackCup_of_isIso_pushforwardCap {K : Type w} [CommRing K] (P : TopPair.{w})
    {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y) (M : ModuleCat.{w} K) {n p m : ℕ} (h : p + n = m)
    (hY : Function.Bijective (Y.singularKronecker (R := ModuleCat.of K K) (M := M) K p))
    (hP : Function.Bijective (P.singularKronecker (R := ModuleCat.of K K) (M := M) K m))
    (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    [IsIso (P.pushforwardCap p₀ (ModuleCat.of K K) n p m ((add_comm n p).trans h) u)] :
    Function.Bijective (P.pullbackCup M p₀ n p m h u) := by
  let T := asIso (P.pushforwardCap p₀ (ModuleCat.of K K) n p m ((add_comm n p).trans h) u)
  let eY := LinearEquiv.ofBijective _ hY
  let eP := LinearEquiv.ofBijective _ hP
  have hcomp : ⇑(P.pullbackCup M p₀ n p m h u) = ⇑eP.symm ∘ (fun ψ ↦ ((-1 : ℤ) ^ (n * p)) • ψ) ∘
      ⇑(Linear.homCongr K T.symm (Iso.refl M)) ∘ ⇑eY :=
    funext fun a ↦ eP.injective <| by
      simp only [Function.comp_apply, LinearEquiv.apply_symm_apply, Linear.homCongr_apply,
        Iso.symm_inv, Iso.refl_hom, Category.comp_id, eP, eY, T, asIso_hom,
        LinearEquiv.ofBijective_apply]
      have hx := congrArg (((-1 : ℤ) ^ (n * p)) • ·)
        (P.pushforwardCap_comp_singularKronecker p₀ ((add_comm n p).trans h) u a)
      have hc : (-1 : ℤ) ^ (n * p) * (-1 : ℤ) ^ (n * p) = 1 := by rw [← mul_pow]; simp
      rw [smul_smul, hc, one_zsmul] at hx
      exact hx.symm
  rw [hcomp]
  exact eP.symm.bijective.comp (((isUnit_neg_one.pow (n * p)).smul_bijective.comp
    (Linear.homCongr K T.symm (Iso.refl M)).bijective).comp eY.bijective)

/-- *Cohomology with injective coefficients detects the homology map*
$`x \mapsto p_{0*}(x \frown u)`: over a commutative ring {lean}`K`, if {name}`TopPair.pullbackCup`
in degree {lean}`p` ($`p + n = m`) is bijective with coefficients in every injective
{lean}`K`-module $`M`, then {name}`TopPair.pushforwardCap` with coefficients in {lean}`K` is an
isomorphism $`H_m(X, Z; K) \cong H_p(Y; K)` in {lean}`ModuleCat K`. No hypothesis on {lean}`K` or on
the homology is needed, unlike the field case {name}`TopPair.bijective_pushforwardCap_iff`. -/
theorem isIso_pushforwardCap_of_bijective_pullbackCup {K : Type w} [CommRing K] (P : TopPair.{w})
    {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y) {n p m : ℕ} (h : n + p = m)
    (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : ∀ (M : ModuleCat.{w} K) [Injective M],
      Function.Bijective (P.pullbackCup M p₀ n p m (by omega) u)) :
    IsIso (P.pushforwardCap p₀ (ModuleCat.of K K) n p m h u) := by
  refine (Injective.isCoseparating_isInjective (C := ModuleCat.{w} K)).isCodetecting _
    fun M _ ↦ Function.Bijective.existsUnique ?_
  -- With injective coefficients both Kronecker maps are bijective.
  let eY := Y.singularKroneckerEquiv (R := ModuleCat.of K K) (M := M) K p
  have hP : Function.Bijective (P.singularKronecker (R := ModuleCat.of K K) (M := M) K m) := by
    rw [TopPair.singularKronecker_def]
    exact TauCeti.ChainComplex.kronecker_bijective m
  -- Through them, precomposition with `p₀_*(- ⌢ u)` is `±` the cup map `p₀^*(-) ⌣ u`.
  have hcomp : CategoryStruct.comp (P.pushforwardCap p₀ (ModuleCat.of K K) n p m h u) =
      (fun ψ ↦ ((-1 : ℤ) ^ (n * p)) • ψ) ∘ ⇑(P.singularKronecker K m) ∘
        ⇑(P.pullbackCup M p₀ n p m (by omega) u) ∘ ⇑eY.symm := by
    funext g
    obtain ⟨a, rfl⟩ := eY.surjective g
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
    rw [TopCat.singularKroneckerEquiv_apply]
    exact P.pushforwardCap_comp_singularKronecker p₀ h u a
  rw [hcomp]
  exact (isUnit_neg_one.pow (n * p)).smul_bijective.comp
    (hP.comp ((hu M).comp eY.symm.bijective))

section ChainMap

open HomologicalComplex ComplexShape

variable {K : Type w} [CommRing K] (P : TopPair.{w}) {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y)
  (A : ModuleCat.{w} K) (n : ℕ)

/-- *$`x \mapsto p_{0*}(x \frown \varphi)` as a chain map.* For a relative cocycle {lean}`φ` of
degree {lean}`n` of the pair $`P = (X, Z)` with coefficients in {lean}`K` and a map
$`p_0 : X \longrightarrow Y`, the chain map from the relative chains of {lean}`P` to the chains of
{lean}`Y` placed {lean}`n` degrees higher which sends a relative chain $`x` of degree $`n + p` to
$`(-1)^{n p} p_{0*}(x \frown \varphi)`, with coefficients in any {lean}`K`-module {lean}`A`: capping
with {lean}`φ` ({name}`TauCeti.ChainComplex.capChainMap`) along the relative Alexander–Whitney
diagonal, paired by the left unitor $`K \otimes A \cong A` and followed by the push-forward along
{lean}`p₀`. On homology it is {name}`TopPair.pushforwardCap` of the class of {lean}`φ`, up to sign
({forward}`TopPair.homologyMap_pushforwardCapChainMap_comp_extendHomologyIso_hom`). -/
def pushforwardCapChainMap (φ : (P.singularChainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : (P.singularChainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    P.singularChainComplex A ⟶
      ((TopCat.toSSet.obj Y).chainComplex A).extend (embeddingDownNatAdd n) :=
  TauCeti.ChainComplex.capChainMap K (P.alexanderWhitneyDiagonal (λ_ A).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ A).hom ≫
      SSet.chainComplexMap (TopCat.toSSet.map p₀) A) n φ hφ

/-- {name}`TopPair.pushforwardCapChainMap` is capping with the cocycle along the relative
Alexander–Whitney diagonal, with the pairing of coefficients followed by the push-forward along
{lean}`p₀` as the action. -/
theorem pushforwardCapChainMap_def
    (φ : (P.singularChainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : (P.singularChainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    P.pushforwardCapChainMap p₀ A n φ hφ =
      TauCeti.ChainComplex.capChainMap K (P.alexanderWhitneyDiagonal (λ_ A).inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ A).hom ≫
          SSet.chainComplexMap (TopCat.toSSet.map p₀) A) n φ hφ :=
  (rfl)

/-- *Naturality of $`x \mapsto p_{0*}(x \frown \varphi)` as a chain map*, the chain-level projection
formula: for a map of pairs $`f : P' \longrightarrow P` covering $`g : Y' \longrightarrow Y`, in the
sense that $`f \gg p_0 = p_0' \gg g` on the ambient spaces, pushing chains forward along {lean}`f`
and then capping with {lean}`φ` is capping with the pull-back $`f^*\varphi` and then pushing forward
along {lean}`g`. -/
theorem pushforwardCapChainMap_naturality {P' : TopPair.{w}} {Y' : TopCat.{w}} (f : P' ⟶ P)
    (p₀' : P'.fst ⟶ Y') (g : Y' ⟶ Y) (hf : Hom.fst f ≫ p₀ = p₀' ≫ g)
    (φ : (P.singularChainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : (P.singularChainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    singularChainComplexMap f A ≫ P.pushforwardCapChainMap p₀ A n φ hφ =
      P'.pushforwardCapChainMap p₀' A n ((singularChainComplexMap f (ModuleCat.of K K)).f n ≫ φ)
          (by rw [← (singularChainComplexMap f (ModuleCat.of K K)).comm_assoc, hφ,
            Limits.comp_zero]) ≫
        extendMap (SSet.chainComplexMap (TopCat.toSSet.map g) A) (embeddingDownNatAdd n) := by
  -- Pushing forward along `p₀'` and then `g` is pushing forward along `f` and then `p₀`.
  have hg : SSet.chainComplexMap (TopCat.toSSet.map p₀') A ≫
      SSet.chainComplexMap (TopCat.toSSet.map g) A =
        SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) A ≫
          SSet.chainComplexMap (TopCat.toSSet.map p₀) A := by
    simp only [← Functor.map_comp, hf]
  -- The two sides of the action square differ only in writing the unit `𝟙_ (ModuleCat K)` of the
  -- monoidal structure as `ModuleCat.of K K`, which `rfl` identifies.
  exact TauCeti.ChainComplex.capChainMap_naturality _ _ _ _ _ _ _ _
    (alexanderWhitneyDiagonal_naturality f (λ_ A).inv)
    (by rw [Category.assoc, hg, ← SSet.chainComplexPairing_naturality_assoc]; rfl) hφ

/-- *$`x \mapsto p_{0*}(x \frown \varphi)` as a chain map computes {name}`TopPair.pushforwardCap`*:
for a relative cocycle {lean}`φ` of degree {lean}`n`, the map it induces on homology in degree
$`m = n + p`, read in $`H_p(Y; A)`, is $`(-1)^{n p}` times $`x \mapsto p_{0*}(x \frown u)` for the
class $`u` of {lean}`φ`. -/
theorem homologyMap_pushforwardCapChainMap_comp_extendHomologyIso_hom (p m : ℕ) (h : n + p = m)
    (φ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n) :
    homologyMap (P.pushforwardCapChainMap p₀ A n
          ((P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) φ)) m ≫
        (((TopCat.toSSet.obj Y).chainComplex A).extendHomologyIso (embeddingDownNatAdd n)
          ((embeddingDownNatAdd_f n p).trans (by omega))).hom =
      ((-1 : ℤ) ^ (n * p)) • P.pushforwardCap p₀ A n p m h
        ((P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n φ) := by
  -- The cocycle is an element of the module of cochains, so the general statement is applied up
  -- to unfolding that module and `TopPair.pushforwardCapChainMap` rather than by rewriting.
  refine (TauCeti.ChainComplex.homologyMap_capChainMap_comp_extendHomologyIso_hom (k := K) _ _ p m
    h φ).trans ?_
  exact congrArg (((-1 : ℤ) ^ (n * p)) • ·) (pushforwardCap_eq_cap P p₀ A h _).symm

/-- *$`x \mapsto p_{0*}(x \frown \varphi)` is a quasi-isomorphism* onto the chains of {lean}`Y`
placed {lean}`n` degrees higher when the relative homology of {lean}`P` with coefficients in
{lean}`A` vanishes below {lean}`n` and $`x \mapsto p_{0*}(x \frown u)` is an isomorphism
$`H_{n+p}(X, Z; A) \cong H_p(Y; A)` in every degree, for the class $`u` of the relative cocycle
{lean}`φ`. -/
theorem quasiIso_pushforwardCapChainMap
    (φ : (P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n)
    (hP : ∀ m < n, Limits.IsZero (P.singularHomology A m))
    (hu : ∀ p m (h : n + p = m), IsIso (P.pushforwardCap p₀ A n p m h
      ((P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n φ))) :
    QuasiIso (P.pushforwardCapChainMap p₀ A n
      ((P.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n φ)
      (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) φ)) := by
  refine TauCeti.ChainComplex.quasiIso_capChainMap (k := K) _ _ φ
    (fun m hm ↦ (exactAt_iff_isZero_homology _ m).2 (hP m hm)) fun p m h ↦ ?_
  rw [← pushforwardCap_eq_cap]
  exact hu p m h

end ChainMap

section ProjectionFormula

variable {K : Type w} [CommRing K] (P : TopPair.{w}) {S T I : ModuleCat.{w} K}
  (u : T ⟶ 𝟙_ (ModuleCat.{w} K) ⊗ S)

/-- *Moving an absolute class past a relative class in a cup product*,
$`a \smile (v \smile b) = (-1)^{n r} v \smile (a \smile b)`: for a pair $`(X, A)`, a relative class
$`v \in H^n(X, A; K)` and absolute classes $`a \in H^r(X; K)` and $`b \in H^q(X; S, I)`, cupping
{lean}`a` with the relative product $`v \smile b`, taken along the relative Alexander–Whitney
diagonal {lean}`P.alexanderWhitneyDiagonal u` with the relative factor first, is $`(-1)^{n r}` times
the relative product of {lean}`v` with $`a \smile b`. -/
theorem singularCup_cup_alexanderWhitneyDiagonal {n r q m' q' m : ℕ} (h₁ : n + q = m')
    (h₀ : r + m' = m) (h₂ : n + q' = m) (h₃ : r + q = q')
    (v : P.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    (a : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r)
    (b : P.fst.singularCohomology S K I q) :
    P.singularCup K (λ_ T).inv (λ_ I).hom r m' m h₀ a
        (TauCeti.ChainComplex.cup K (P.alexanderWhitneyDiagonal u) (λ_ I).hom n q m' h₁ v b) =
      ((-1 : ℤ) ^ (n * r)) • TauCeti.ChainComplex.cup K (P.alexanderWhitneyDiagonal u)
        (λ_ I).hom n q' m h₂ v (P.fst.singularCup K (λ_ S).inv (λ_ I).hom r q q' h₃ a b) := by
  subst h₁ h₀ h₃
  -- Put the relative class last in both products, by graded commutativity, and reassociate.
  have hu : (u ≫ (λ_ S).hom ≫ (ρ_ S).inv) ≫ (β_ S (𝟙_ (ModuleCat.{w} K))).hom = u := by
    simp [braiding_tensorUnit_right]
  have hμ := braiding_leftUnitor I
  have hassoc : (u ≫ (λ_ S).hom ≫ (ρ_ S).inv) ≫ (λ_ S).inv ▷ 𝟙_ (ModuleCat.{w} K) ≫
      (α_ (𝟙_ (ModuleCat.{w} K)) S (𝟙_ (ModuleCat.{w} K))).hom =
      (λ_ T).inv ≫ 𝟙_ (ModuleCat.{w} K) ◁ (u ≫ (λ_ S).hom ≫ (ρ_ S).inv) := by
    rw [← leftUnitor_inv_naturality, leftUnitor_tensor_inv]
  have hassocμ : (λ_ I).hom ▷ 𝟙_ (ModuleCat.{w} K) ≫ (ρ_ I).hom =
      (α_ (𝟙_ (ModuleCat.{w} K)) I (𝟙_ (ModuleCat.{w} K))).hom ≫
        𝟙_ (ModuleCat.{w} K) ◁ (ρ_ I).hom ≫ (λ_ I).hom := by
    rw [leftUnitor_naturality, leftUnitor_tensor_hom_assoc, Iso.hom_inv_id_assoc]
  rw [singularCup_gradedComm K P hu hμ (add_comm q n) b v, map_zsmul,
    singularCup_gradedComm K P hu hμ (by omega) _ v,
    ← singularCup_assoc K P hassoc hassocμ rfl (by omega) (add_comm q n) (by omega), smul_smul,
    ← pow_add, show n * r + (r + q) * n = q * n + 2 * (n * r) by ring, pow_add,
    (even_two_mul _).neg_one_pow, mul_one]

/-- *The projection formula for the relative cap product followed by push-forward*: for a pair
$`(X, Z)`, a map $`p_0 : X \longrightarrow Y`, a relative class $`v \in H^n(X, Z; K)`, a class
$`\psi \in H^r(Y; K)` and a relative class $`x \in H_m(X, Z; T)`,

$`p_{0*}((x \frown p_0^* \psi) \frown v) = (-1)^{n r} p_{0*}(x \frown v) \frown \psi`

in $`H_q(Y; S)`, where $`x \frown p_0^* \psi` is the cap product of absolute cohomology with
relative homology ({name}`TopPair.absoluteSingularCap`) and the relative cap products with {lean}`v`
are taken along a coefficient morphism $`u : T \longrightarrow K \otimes S`. So
$`x \mapsto p_{0*}(x \frown v)` is linear over the cohomology ring of {lean}`Y`, up to the sign
$`(-1)^{n r}`. For $`T = S` a module $`A` and $`u = \lambda_A^{-1}` this is the projection formula
for {name}`TopPair.pushforwardCap`; for the Thom pair of a vector bundle it is that for the homology
Thom map. -/
theorem map_singularCap_absoluteSingularCap {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y) {n r q m' q' m : ℕ}
    (h₀ : r + m' = m) (h₁ : n + q = m') (h₂ : n + q' = m) (h₃ : r + q = q')
    (v : P.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    (ψ : Y.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r)
    (x : (P.singularHomology T m : ModuleCat.{w} K)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj S).map p₀
        (P.singularCap K u (λ_ S).hom n q m' h₁ v
          (P.absoluteSingularCap K (λ_ T).inv (λ_ T).hom r m' m h₀
            (TopCat.singularCohomologyMap p₀ r ψ) x)) =
      ((-1 : ℤ) ^ (n * r)) • Y.singularCap K (λ_ S).inv (λ_ S).hom r q q' h₃ ψ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q').obj S).map p₀
          (P.singularCap K u (λ_ S).hom n q' m h₂ v x)) := by
  -- Classes of `H_q(Y; S)` are separated by their Kronecker pairings with classes with injective
  -- coefficients: the inclusion into an injective module is such a pairing.
  let ι := Injective.ι
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj S).obj Y)
  apply (ModuleCat.mono_iff_injective ι).1 inferInstance
  obtain ⟨c, hc⟩ := (Y.singularKronecker_bijective K (R := S) q).2 ι
  -- Both sides pair with `c` to `⟨v ⌣ p₀^*(ψ ⌣ c), x⟩`, up to the sign.
  have hL : Y.singularKronecker K q c
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj S).map p₀
        (P.singularCap K u (λ_ S).hom n q m' h₁ v
          (P.absoluteSingularCap K (λ_ T).inv (λ_ T).hom r m' m h₀
            (TopCat.singularCohomologyMap p₀ r ψ) x))) =
      ((-1 : ℤ) ^ (n * r)) • P.singularKronecker K m
        (TauCeti.ChainComplex.cup K (P.alexanderWhitneyDiagonal u) (λ_ _).hom n q' m h₂ v
          (TopCat.singularCohomologyMap p₀ q'
            (Y.singularCup K (λ_ S).inv (λ_ _).hom r q q' h₃ ψ c)))
        x := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularKronecker_naturality,
      ← ConcreteCategory.comp_apply, TopPair.singularCap_comp_singularKronecker,
      ← ConcreteCategory.comp_apply, absoluteSingularCap_comp_singularKronecker, ← singularCup_def,
      singularCup_cup_alexanderWhitneyDiagonal P u h₁ h₀ h₂ h₃, map_zsmul,
      TopCat.singularCup_naturality]
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  have hR : Y.singularKronecker K q c (Y.singularCap K (λ_ S).inv (λ_ S).hom r q q' h₃ ψ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q').obj S).map p₀
        (P.singularCap K u (λ_ S).hom n q' m h₂ v x))) =
      P.singularKronecker K m
        (TauCeti.ChainComplex.cup K (P.alexanderWhitneyDiagonal u) (λ_ _).hom n q' m h₂ v
          (TopCat.singularCohomologyMap p₀ q'
            (Y.singularCup K (λ_ S).inv (λ_ _).hom r q q' h₃ ψ c)))
        x := by
    rw [← ConcreteCategory.comp_apply, TopCat.singularCap_comp_singularKronecker,
      ← ConcreteCategory.comp_apply, ← TopCat.singularKronecker_naturality,
      ← ConcreteCategory.comp_apply, TopPair.singularCap_comp_singularKronecker]
  rw [← hc, map_zsmul, hL, hR]

/-- *The projection formula for {name}`TopPair.pushforwardCap`*: $`x \mapsto p_{0*}(x \frown v)` is
linear over the cohomology ring of {lean}`Y` up to sign,
$`p_{0*}((x \frown p_0^* \psi) \frown v) = (-1)^{n r} p_{0*}(x \frown v) \frown \psi` for
$`v \in H^n(X, Z; K)`, $`\psi \in H^r(Y; K)` and $`x \in H_m(X, Z; A)`. -/
theorem pushforwardCap_absoluteSingularCap {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y) (A : ModuleCat.{w} K)
    {n r q m' q' m : ℕ} (h₀ : r + m' = m) (h₁ : n + q = m') (h₂ : n + q' = m) (h₃ : r + q = q')
    (v : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (ψ : Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (x : (P.singularHomology A m : ModuleCat.{w} K)) :
    P.pushforwardCap p₀ A n q m' h₁ v
        (P.absoluteSingularCap K (λ_ A).inv (λ_ A).hom r m' m h₀
          (TopCat.singularCohomologyMap p₀ r ψ) x) =
      ((-1 : ℤ) ^ (n * r)) • Y.singularCap K (λ_ A).inv (λ_ A).hom r q q' h₃ ψ
        (P.pushforwardCap p₀ A n q' m h₂ v x) :=
  P.map_singularCap_absoluteSingularCap (λ_ A).inv p₀ h₀ h₁ h₂ h₃ v ψ x

end ProjectionFormula

end TopPair

end
