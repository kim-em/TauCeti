/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Chains
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Singular.Twisted.FlatSection
import scripts.DocRoles

set_option doc.verso true

/-!
# The components of the fibres of a Serre fibration

Let $`p : E \to B` be a Serre fibration. Every point $`e` of $`E` has a class $`[e]` in the zeroth
homology $`H_0(p^{-1}(p(e)); R)` of its fibre, the class of its path component. Transport in the
local system of fibre homology $`b \mapsto H_0(p^{-1}(b); R)` along the image of a path $`\gamma` of
$`E` sends the class of its starting point to the class of its end point
({forward}`TauCeti.TopCat.singularHomology₀Section_comp_fiberHomologyTransport`), since the lift
$`\gamma` joins the two points in the base change of $`p` along $`p \circ \gamma`. So
$`e \mapsto [e]` is a flat section of the pullback of this local system to $`E`: a morphism from the
constant system $`R` to it ({forward}`TauCeti.TopCat.serreFiberClassSection`).

This section relates the homology of $`E` to the homology of the base with coefficients in $`H_0` of
the fibres: pushing ordinary homology forward along it
({name}`TauCeti.LocalCoefficientSystem.sectionHomologyMap`), a singular simplex $`\sigma` of $`E`
goes to the simplex $`p \circ \sigma` with coefficient the class of the initial vertex of $`\sigma`
in its fibre.

For a relative CW complex $`C \subseteq B` with skeleta $`X^n`, this gives the *fibre-class maps*

$`H_n(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \longrightarrow H_n(X^n, X^{n-1}; H_0(F))`

({forward}`TauCeti.TopCat.serreFiberClassMap`) from the row $`q = 0` of the first page of the Serre
spectral sequence of $`p` to the cellular chains of $`C` with coefficients in the local system
$`H_0(F) : b \mapsto H_0(p^{-1}(b); R)`, where the fibres need not be path connected. They commute
with the first differentials, the connecting morphisms of the triples
$`(p^{-1}(X^{n+1}), p^{-1}(X^n), p^{-1}(X^{n-1}))`, and the cellular differentials with these
coefficients ({forward}`TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`), so they form a
map of chain complexes. This is the comparison of the first differential with the cellular
differential on which the identification $`E^2_{n,0} \cong H_n(B; H_0(F))` of the row $`q = 0` of
the second page rests; for path-connected fibres $`H_0(F)` is the constant system $`R` and this row
is computed in {module -checked}`TauCeti.AlgebraicTopology.Singular.Fibration.BaseRow`.

## Main definitions

* {forward}`TauCeti.TopCat.serreFiberClassSection`: the flat section $`e \mapsto [e]` of the
  pullback to $`E` of the local system $`b \mapsto H_0(p^{-1}(b); M)`, more generally along any map
  $`\varphi : X \longrightarrow E`.
* {forward}`TauCeti.TopCat.serreSkeletonFiberClassSection`: the flat section over the skeletal
  pairs.
* {forward}`TauCeti.TopCat.serreFiberClassMap`:
  $`H_n(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \longrightarrow H_n(X^n, X^{n-1}; H_0(F))`.

## Main results

* {forward}`TauCeti.TopCat.singularHomology₀Section_comp_fiberHomologyTransport`: transport along a
  path of the base sends the class of the start of a lift to the class of its end.
* {forward}`TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`: the fibre-class maps commute
  with the first differential and the cellular differential with coefficients in $`H_0(F)`.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)

section FiberClass

variable {R : Type*} [Ring R] (M : ModuleCat.{u} R)

include hp

/-- *Transport sends the class of the start of a lift to the class of its end.* For a Serre
fibration {lean}`p`, a path {lean}`δ` in {lean}`B` from {lean}`b₀` to {lean}`b₁` and a lift
{lean}`γ` of {lean}`δ` to {lean}`E`, from {lean}`e₀` to {lean}`e₁`, transport in the local system of
fibre homology along {lean}`δ` sends the class of {lean}`e₀` in $`H_0(p^{-1}(b_0); M)` to the class
of {lean}`e₁` in $`H_0(p^{-1}(b_1); M)`: in the base change of {lean}`p` along {lean}`δ`, the points
$`(0, e_0)` and $`(1, e_1)` are joined by the lift $`t \mapsto (t, \gamma t)`. -/
theorem singularHomology₀Section_comp_fiberHomologyTransport {b₀ b₁ : B} (δ : Path b₀ b₁)
    {e₀ e₁ : E} (γ : Path e₀ e₁) (hγ : ∀ t, p (γ t) = δ t) (h₀ : p e₀ = b₀) (h₁ : p e₁ = b₁) :
    singularHomology₀Section M (⟨e₀, h₀⟩ : p.fiber b₀) ≫ fiberHomologyTransport hp M 0 δ =
      singularHomology₀Section M (⟨e₁, h₁⟩ : p.fiber b₁) := by
  let g := (_root_.TopCat.pathEquiv.symm δ).hom
  have := isIso_singularHomologyMap_pullbackFiberι hp M 0 g
    (_root_.TopCat.pathEquiv.symm δ).hom₁
  rw [← cancel_mono (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj M).map
    (p.pullbackFiberι g (_root_.TopCat.pathEquiv.symm δ).hom₁)),
    Category.assoc, fiberHomologyTransport_comp_map_pullbackFiberι,
    singularHomology₀Section_naturality, singularHomology₀Section_naturality]
  refine singularHomology₀Section_eq_of_joined M ⟨?_⟩
  -- The lift `t ↦ (t, γ t)` of `δ` to its base change, reparametrized by `TopCat.I`.
  refine
    { toFun s := ⟨(_root_.TopCat.I.homeomorph.{u}.symm s, γ s), by
        rw [_root_.TopCat.pathEquiv_symm_hom_apply, Homeomorph.apply_symm_apply, hγ]⟩
      continuous_toFun := by fun_prop
      source' := ?_
      target' := ?_ }
  all_goals
    refine Subtype.ext ?_
    rw [TopCat.Hom.coe_pullbackFiberι_apply]
  · exact Prod.ext (_root_.TopCat.I.ext (by simp)) γ.source
  · exact Prod.ext (_root_.TopCat.I.ext (by simp)) γ.target

/-- The class of a point of {lean}`E` in its fibre, read in the local system
$`b \mapsto H_0(p^{-1}(b); M)`, does not depend on how the base point of the fibre is written: for
$`b = b'` and points {lean}`y` over {lean}`b` and {lean}`y'` over {lean}`b'` with the same image in
{lean}`E`, the two classes agree up to the transport {name}`eqToHom` between the two fibres of the
local system. -/
lemma singularHomology₀Section_comp_serreFiberLocalSystemObjIso_inv_comp_eqToHom
    {b b' : B} (h : b = b') (y : p.fiber b) (y' : p.fiber b') (hy : (y : E) = y')
    (hL : (serreFiberLocalSystem hp M 0).obj ⟨b⟩ = (serreFiberLocalSystem hp M 0).obj ⟨b'⟩) :
    (singularHomology₀Section M y ≫ (serreFiberLocalSystemObjIso hp M 0 ⟨b⟩).inv) ≫
        eqToHom hL =
      singularHomology₀Section M y' ≫ (serreFiberLocalSystemObjIso hp M 0 ⟨b'⟩).inv := by
  subst h
  obtain rfl : y = y' := Subtype.ext hy
  rw [eqToHom_refl, Category.comp_id]

variable {X : _root_.TopCat.{u}} {φ : X ⟶ E} {g : X ⟶ B} (hφ : φ ≫ p = g)

omit hp in
include hφ in
private lemma apply_mem_fiber (x : X) : φ x ∈ p ⁻¹' {g x} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← ConcreteCategory.comp_apply, hφ]

include hφ in
/-- *The classes of the points in the fibres form a flat section.* For a Serre fibration {lean}`p`
and a map $`\varphi : X \longrightarrow E` over $`g : X \longrightarrow B`, the classes
$`[\varphi(x)] \in H_0(p^{-1}(g(x)); M)` of the points $`\varphi x` in their fibres, as maps from
{lean}`M`, form a morphism from the constant local system {lean}`M` on {lean}`X` to the pullback
along {lean}`g` of the local system of fibre homology $`b \mapsto H_0(p^{-1}(b); M)`. For {lean}`φ`
the identity of {lean}`E` this is the section $`e \mapsto [e]` over {lean}`E`. -/
def serreFiberClassSection :
    (LocalCoefficientSystem.constantFunctor X).obj M ⟶
      (LocalCoefficientSystem.pullback g.hom).obj (serreFiberLocalSystem hp M 0) where
  app x := singularHomology₀Section M
      (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as)) ≫
    (serreFiberLocalSystemObjIso hp M 0 ⟨g x.as⟩).inv
  naturality {x₀ x₁} f := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    rw [LocalCoefficientSystem.constantFunctor_obj_map, LocalCoefficientSystem.pullback_obj_map]
    -- Transport along the image under `g` of a path of `X` is transport along the image of its
    -- lift `φ ∘ γ` under `p`. The constant system and the pullback are only matched up to
    -- unfolding their objects, hence `erw`.
    erw [Category.id_comp, serreFiberLocalSystem_map_mk hp M 0 (γ.map g.hom.continuous),
      Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      singularHomology₀Section_comp_fiberHomologyTransport hp M
        (γ.map g.hom.continuous) (γ.map φ.hom.continuous) (fun t ↦ apply_mem_fiber hφ (γ t))
        (apply_mem_fiber hφ x₀.as) (apply_mem_fiber hφ x₁.as)]
    -- The two sides now differ only in writing the points `φ x₁` and `g x₁` through
    -- `ConcreteCategory.hom` or through `TopCat.Hom.hom`.
    rfl

include hφ in
/-- The section {name}`TauCeti.TopCat.serreFiberClassSection` takes at {lean}`x` the class of
$`\varphi x` in the zeroth homology of its fibre. -/
@[simp]
lemma serreFiberClassSection_app (x : FundamentalGroupoid X) :
    (serreFiberClassSection hp M hφ).app x = singularHomology₀Section M
        (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as)) ≫
      (serreFiberLocalSystemObjIso hp M 0 ⟨g x.as⟩).inv :=
  (rfl)

end FiberClass

/-! ### The skeletal filtration -/

section Skeleton

variable {R : Type u} [Ring R] [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]

include hp in
variable (p R) in
/-- *The classes of the points in the fibres, over the skeletal pairs.* The flat section
$`x \mapsto [x] \in H_0(p^{-1}(p(x)); M)` over $`p^{-1}(X^n)` of the pullback along the projection
$`p^{-1}(X^n) \longrightarrow X^n` of the restriction to $`X^n` of the local system
$`b \mapsto H_0(p^{-1}(b); M)` ({name}`TauCeti.TopCat.serreFiberClassSection`, with the comparisons
of iterated pullbacks). -/
def serreSkeletonFiberClassSection (n : ℕ) :
    (LocalCoefficientSystem.constantFunctor (preimageSkeletonPair p C n).fst).obj
        (ModuleCat.of R R) ⟶
      (LocalCoefficientSystem.pullback (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom).obj
        (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) :=
  serreFiberClassSection hp (ModuleCat.of R R)
      (φ := _root_.TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
      (g := preimageSkeletonBaseMap p C n)
      rfl ≫
    ((LocalCoefficientSystem.pullbackCompIso (Y := skeletonObj C (n + 1))
      (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom
      ((ContinuousMap.subtypeVal C).comp (ContinuousMap.inclusion
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex))).app _).hom ≫
    (LocalCoefficientSystem.pullback _).map
      ((LocalCoefficientSystem.pullbackCompIso (X := skeletonObj C (n + 1))
        (Y := _root_.TopCat.of C) (ContinuousMap.inclusion
          (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)
          (ContinuousMap.subtypeVal C)).hom.app
            (serreFiberLocalSystem hp (ModuleCat.of R R) 0))

include hp in
/-- The section {name}`TauCeti.TopCat.serreSkeletonFiberClassSection` takes at a point {lean}`x` of
$`p^{-1}(X^n)` the class of {lean}`x` in the zeroth homology of its fibre. -/
@[simp]
lemma serreSkeletonFiberClassSection_app (n : ℕ)
    (x : FundamentalGroupoid (preimageSkeletonPair p C n).fst) :
    (serreSkeletonFiberClassSection p hp R C n).app x =
      singularHomology₀Section (ModuleCat.of R R) (⟨x.as.val, rfl⟩ : p.fiber (p x.as.val)) ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 ⟨p x.as.val⟩).inv := by
  simp only [serreSkeletonFiberClassSection]
  erw [NatTrans.comp_app, NatTrans.comp_app, serreFiberClassSection_app,
    LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackCompIso_hom_app_app,
    LocalCoefficientSystem.pullbackCompIso_hom_app_app]
  -- What remains composes with the two identities left by the comparisons of iterated pullbacks,
  -- which `Category.comp_id` cannot rewrite on these unfolded objects, and reads the point
  -- `Subtype.val x` in the fibre over `p x`, presented as the base point of `x` in `B`.
  rfl

include hp in
variable (p R) in
/-- *The fibre-class map on the row $`q = 0` of the first page.* For a Serre fibration {lean}`p`
over a relative CW complex {lean}`C`, the map
$`H_n(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \longrightarrow H_n(X^n, X^{n-1}; H_0(F))` to the cellular
chains of {lean}`C` with coefficients in the local system of $`H_0` of the fibres: a singular
simplex $`\sigma` of $`p^{-1}(X^n)` goes to the simplex $`p \circ \sigma` with coefficient the class
of the initial vertex of $`\sigma` in its fibre. It is the pushforward of ordinary homology along
the flat section {name}`TauCeti.TopCat.serreSkeletonFiberClassSection`. -/
def serreFiberClassMap (n : ℕ) :
    (preimageSkeletonPair p C n).singularHomology (ModuleCat.of R R) n ⟶
      twistedCellularChainGroup C (serreFiberLocalSystemOn C R hp 0) n :=
  TopPair.sectionHomologyMap (preimageSkeletonPairProj p C n) _
    (serreSkeletonFiberClassSection p hp R C n) n

include hp in
variable (p R) in
/-- The fibre-class map is the pushforward of ordinary homology along the flat section
{name}`TauCeti.TopCat.serreSkeletonFiberClassSection`. -/
lemma serreFiberClassMap_def (n : ℕ) :
    serreFiberClassMap p hp R C n =
      TopPair.sectionHomologyMap (preimageSkeletonPairProj p C n) _
        (serreSkeletonFiberClassSection p hp R C n) n :=
  (rfl)

include hp in
/-- The flat section over $`p^{-1}(X^{n+1})`, restricted to $`p^{-1}(X^n)` and read with the
coefficients of the {lean}`n`-th skeletal pair, is the flat section over $`p^{-1}(X^n)`: both take
the class of each point in its fibre. -/
private lemma subspaceSection_serreSkeletonFiberClassSection (n : ℕ) :
    TopPair.subspaceSection (TauCeti.TopTriple.outerPair.map (preimageSkeletonTripleProj p C n))
        (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1 + 1))
        (serreSkeletonFiberClassSection p hp R C (n + 1)) ≫
      (LocalCoefficientSystem.pullback (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom).map
        (skeletonPairSubspaceSystemIso C (serreFiberLocalSystemOn C R hp 0) (n + 1)).hom =
      serreSkeletonFiberClassSection p hp R C n := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  -- Both sides take the class of `x` in its fibre; the restriction to the subspace adds the
  -- transport `eqToHom` between two definitionally equal fibres, which the closing `rfl` of
  -- `erw` absorbs. The objects are only matched up to unfolding the pullbacks, hence `erw`.
  erw [NatTrans.comp_app, TopPair.subspaceSection_app, serreSkeletonFiberClassSection_app,
    serreSkeletonFiberClassSection_app, LocalCoefficientSystem.pullback_map_app,
    skeletonPairSubspaceSystemIso_hom_app, TopPair.subspaceSystemPullbackIso_hom_app,
    Category.comp_id]

include hp in
/-- *The fibre-class map commutes with the first differentials.* On the row $`q = 0` of the first
page of the Serre spectral sequence, the first differential, the connecting morphism of the triple
$`(p^{-1}(X^{n+1}), p^{-1}(X^n), p^{-1}(X^{n-1}))`, corresponds under the fibre-class maps
{name}`TauCeti.TopCat.serreFiberClassMap` to the cellular differential with coefficients in the
local system of $`H_0` of the fibres. So the fibre-class maps form a map of chain complexes from the
row $`q = 0` of the first page to the cellular chains of {lean}`C` with these coefficients. -/
theorem singularHomologyδ_comp_serreFiberClassMap (n : ℕ) :
    (preimageSkeletonTriple p C n).singularHomologyδ (ModuleCat.of R R) (n + 1) n rfl ≫
        serreFiberClassMap p hp R C n =
      serreFiberClassMap p hp R C (n + 1) ≫
        twistedCellularDifferential C (serreFiberLocalSystemOn C R hp 0) n := by
  have h := TauCeti.TopTriple.singularHomologyδ_comp_sectionHomologyMap_assoc
    (preimageSkeletonTripleProj p C n)
    (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1 + 1))
    (serreSkeletonFiberClassSection p hp R C (n + 1)) (n + 1) n rfl
    ((skeletonPair C n).twistedHomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C (serreFiberLocalSystemOn C R hp 0) (n + 1)).hom n)
  rw [twistedCellularDifferential_def]
  refine (congrArg (_ ≫ ·) ?_).trans h
  refine Eq.trans ?_ (TopPair.sectionHomologyMap_comp_twistedHomologyCoefficientMap _ _ _ _ _).symm
  exact congrArg (TopPair.sectionHomologyMap (preimageSkeletonPairProj p C n) _ · n)
    (subspaceSection_serreSkeletonFiberClassSection hp C n).symm

end Skeleton

end TauCeti.TopCat
