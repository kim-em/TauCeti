/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FlatSection
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation at the points of the fibres of a Serre fibration

Let $`p : E \to B` be a Serre fibration and $`M` a module over a commutative ring $`R`. Every point
$`e` of $`E` evaluates the zeroth cohomology $`H^0(p^{-1}(p(e)); R, M)` of its fibre, restricting a
class to the point $`e` ({name}`TauCeti.singularCohomologyZeroEvalHom`). Transport in the local
system of fibre cohomology $`b \mapsto H^0(p^{-1}(b); R, M)` along the image of a path $`\gamma` of
$`E`, followed by evaluation at its end point, is evaluation at its starting point
({forward}`TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom`), since the
lift $`\gamma` joins the two points in the base change of $`p` along $`p \circ \gamma`. So
evaluation is a flat section of $`\operatorname{Hom}` from the pullback of this local system to $`E`
to the constant system $`M`: a morphism from the pullback to the constant system
({forward}`TauCeti.TopCat.serreFiberEvaluation`).

This section relates the cohomology of the base with values in $`H^0` of the fibres to the
cohomology of $`E`: pulling cohomology with values in a local system back along it
({name}`TauCeti.LocalCoefficientSystem.sectionCohomologyMap`), a cochain $`c` of the base goes to
the cochain of $`E` whose value on a singular simplex $`\sigma` is $`c (p \circ \sigma)`, a class on
the fibre over the initial vertex of $`p \circ \sigma`, evaluated at the initial vertex of
$`\sigma`.

For a relative CW complex $`C \subseteq B` with skeleta $`X^n`, this gives the *fibre-evaluation
maps*

$`H^n(X^n, X^{n-1}; H^0(F)) \longrightarrow H^n(p^{-1}(X^n), p^{-1}(X^{n-1}); R, M)`

({forward}`TauCeti.TopCat.serreFiberEvaluationMap`) from the cellular cochains of $`C` with values
in the local system $`H^0(F) : b \mapsto H^0(p^{-1}(b); R, M)` to the row $`t = 0` of the first page
of the cohomological Serre spectral sequence of $`p`, where the fibres need not be path connected.
They commute with the cellular coboundaries with these values and the first differentials, the
connecting morphisms of the triples $`(p^{-1}(X^{n+1}), p^{-1}(X^n), p^{-1}(X^{n-1}))`
({forward}`TauCeti.TopCat.serreFiberEvaluationMap_comp_singularCohomologyδ`), so they form a map of
cochain complexes. This is the comparison of the cellular coboundary with the first differential on
which the identification $`E_2^{n,0} \cong H^n(B; H^0(F))` of the row $`t = 0` of the second page
rests; for path-connected fibres $`H^0(F)` is the constant system $`M` and this row is computed in
{module -checked}`TauCeti.AlgebraicTopology.Cohomology.Fibration.BaseRow`. The fibre-class maps
{name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents")}`TauCeti.TopCat.serreFiberClassMap`
are the homological counterpart.

## Main definitions

* {forward}`TauCeti.TopCat.serreFiberEvaluation`: evaluation at the points $`\varphi x` of the
  classes of $`H^0(p^{-1}(g(x)); R, M)`, a morphism from the pullback along $`g` of the local system
  $`b \mapsto H^0(p^{-1}(b); R, M)` to the constant system $`M`, for a map
  $`\varphi : X \longrightarrow E` over $`g : X \longrightarrow B`.
* {forward}`TauCeti.TopCat.serreSkeletonFiberEvaluation`: the evaluation over the skeletal pairs.
* {forward}`TauCeti.TopCat.serreFiberEvaluationMap`:
  $`H^n(X^n, X^{n-1}; H^0(F)) \longrightarrow H^n(p^{-1}(X^n), p^{-1}(X^{n-1}); R, M)`.

## Main results

* {forward}`TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom`: transport
  along a path of the base, followed by evaluation at the end of a lift, is evaluation at its start.
* {forward}`TauCeti.TopCat.serreFiberEvaluationMap_comp_singularCohomologyδ`: the fibre-evaluation
  maps commute with the cellular coboundaries with values in $`H^0(F)` and the first differentials.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)

section FiberEvaluation

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

include hp

/-- *Transport followed by evaluation at the end of a lift is evaluation at its start.* For a Serre
fibration {lean}`p`, a path {lean}`δ` in {lean}`B` from {lean}`b₀` to {lean}`b₁` and a lift
{lean}`γ` of {lean}`δ` to {lean}`E`, from {lean}`e₀` to {lean}`e₁`, transport in the local system of
fibre cohomology along {lean}`δ`, followed by evaluation of $`H^0(p^{-1}(b_1); R, M)` at {lean}`e₁`,
is evaluation of $`H^0(p^{-1}(b_0); R, M)` at {lean}`e₀`: in the base change of {lean}`p` along
{lean}`δ`, the points $`(0, e_0)` and $`(1, e_1)` are joined by the lift $`t \mapsto (t, \gamma t)`.
-/
theorem fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom {b₀ b₁ : B} (δ : Path b₀ b₁)
    {e₀ e₁ : E} (γ : Path e₀ e₁) (hγ : ∀ t, p (γ t) = δ t) (h₀ : p e₀ = b₀) (h₁ : p e₁ = b₁) :
    fiberCohomologyTransport hp (ModuleCat.of R R) R M 0 δ ≫
        singularCohomologyZeroEvalHom M (⟨e₁, h₁⟩ : p.fiber b₁) =
      singularCohomologyZeroEvalHom M (⟨e₀, h₀⟩ : p.fiber b₀) := by
  let g := (_root_.TopCat.pathEquiv.symm δ).hom
  have := isIso_singularCohomologyMap_pullbackFiberι hp (ModuleCat.of R R) R M 0 g
    (_root_.TopCat.pathEquiv.symm δ).hom₀
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap
      (p.pullbackFiberι g (_root_.TopCat.pathEquiv.symm δ).hom₀) 0),
    singularCohomologyMap_pullbackFiberι_comp_fiberCohomologyTransport_assoc,
    singularCohomologyMap_comp_singularCohomologyZeroEvalHom,
    singularCohomologyMap_comp_singularCohomologyZeroEvalHom]
  refine (singularCohomologyZeroEvalHom_eq_of_joined M ⟨?_⟩).symm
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

variable {X : _root_.TopCat.{u}} {φ : X ⟶ E} {g : X ⟶ B} (hφ : φ ≫ p = g)

omit hp in
include hφ in
private lemma apply_mem_fiber (x : X) : φ x ∈ p ⁻¹' {g x} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← ConcreteCategory.comp_apply, hφ]

include hφ in
/-- *Evaluation at the points of the fibres is a flat section.* For a Serre fibration {lean}`p` and
a map $`\varphi : X \longrightarrow E` over $`g : X \longrightarrow B`, the evaluations at
$`\varphi x` of the classes of $`H^0(p^{-1}(g(x)); R, M)` form a morphism from the pullback along
{lean}`g` of the local system of fibre cohomology $`b \mapsto H^0(p^{-1}(b); R, M)` to the constant
local system {lean}`M` on {lean}`X`. For {lean}`φ` the identity of {lean}`E` this is evaluation at
the points of {lean}`E`. -/
def serreFiberEvaluation :
    (LocalCoefficientSystem.pullback g.hom).obj
        (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0) ⟶
      (LocalCoefficientSystem.constantFunctor X).obj M where
  app x := (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨g x.as⟩).hom ≫
    singularCohomologyZeroEvalHom M
      (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as))
  naturality {x₀ x₁} f := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    rw [LocalCoefficientSystem.constantFunctor_obj_map, LocalCoefficientSystem.pullback_obj_map]
    -- Transport along the image under `g` of a path of `X` is transport along the image of its
    -- lift `φ ∘ γ` under `p`. The constant system and the pullback are only matched up to
    -- unfolding their objects, hence `erw`.
    erw [Category.comp_id, serreFiberCohomologyLocalSystem_map_mk hp _ R M 0
        (γ.map g.hom.continuous), Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom hp M
        (γ.map g.hom.continuous) (γ.map φ.hom.continuous) (fun t ↦ apply_mem_fiber hφ (γ t))
        (apply_mem_fiber hφ x₀.as) (apply_mem_fiber hφ x₁.as)]
    -- The two sides now differ only in writing the points `φ x₀` and `g x₀` through
    -- `ConcreteCategory.hom` or through `TopCat.Hom.hom`.
    rfl

include hφ in
/-- The section {name}`TauCeti.TopCat.serreFiberEvaluation` evaluates at {lean}`x` the classes of
the zeroth cohomology of the fibre over $`g(x)` at the point $`\varphi x`. -/
@[simp]
lemma serreFiberEvaluation_app (x : FundamentalGroupoid X) :
    (serreFiberEvaluation hp M hφ).app x =
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨g x.as⟩).hom ≫
        singularCohomologyZeroEvalHom M
          (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as)) :=
  (rfl)

end FiberEvaluation

/-! ### The skeletal filtration -/

section Skeleton

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) [T2Space B] (C : Set B) {D : Set B}
  [RelCWComplex C D]

include hp in
variable (p) in
/-- *Evaluation at the points of the fibres, over the skeletal pairs.* The evaluation of the classes
of $`H^0(p^{-1}(p(x)); R, M)` at $`x`, for $`x` in $`p^{-1}(X^n)`, as a morphism from the pullback
along the projection $`p^{-1}(X^n) \longrightarrow X^n` of the restriction to $`X^n` of the local
system $`b \mapsto H^0(p^{-1}(b); R, M)` to the constant system {lean}`M`
({name}`TauCeti.TopCat.serreFiberEvaluation`, with the comparisons of iterated pullbacks). -/
def serreSkeletonFiberEvaluation (n : ℕ) :
    (LocalCoefficientSystem.pullback (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom).obj
        (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)) ⟶
      (LocalCoefficientSystem.constantFunctor (preimageSkeletonPair p C n).fst).obj M :=
  (LocalCoefficientSystem.pullback _).map
      ((LocalCoefficientSystem.pullbackCompIso (X := skeletonObj C (n + 1))
        (Y := _root_.TopCat.of C) (ContinuousMap.inclusion
          (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)
          (ContinuousMap.subtypeVal C)).inv.app
            (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0)) ≫
    ((LocalCoefficientSystem.pullbackCompIso (Y := skeletonObj C (n + 1))
      (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom
      ((ContinuousMap.subtypeVal C).comp (ContinuousMap.inclusion
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex))).app _).inv ≫
    serreFiberEvaluation hp M
      (φ := _root_.TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
      (g := preimageSkeletonBaseMap p C n)
      rfl

include hp in
/-- The section {name}`TauCeti.TopCat.serreSkeletonFiberEvaluation` evaluates at a point {lean}`x`
of $`p^{-1}(X^n)` the classes of the zeroth cohomology of the fibre over $`p(x)` at {lean}`x`. -/
@[simp]
lemma serreSkeletonFiberEvaluation_app (n : ℕ)
    (x : FundamentalGroupoid (preimageSkeletonPair p C n).fst) :
    (serreSkeletonFiberEvaluation p hp M C n).app x =
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨p x.as.val⟩).hom ≫
        singularCohomologyZeroEvalHom M (⟨x.as.val, rfl⟩ : p.fiber (p x.as.val)) := by
  simp only [serreSkeletonFiberEvaluation]
  erw [NatTrans.comp_app, NatTrans.comp_app, serreFiberEvaluation_app,
    LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackCompIso_inv_app_app,
    LocalCoefficientSystem.pullbackCompIso_inv_app_app]
  -- What remains composes with the two identities left by the comparisons of iterated pullbacks,
  -- which `Category.id_comp` cannot rewrite on these unfolded objects, and reads the point
  -- `Subtype.val x` in the fibre over `p x`, presented as the base point of `x` in `B`.
  rfl

include hp in
variable (p) in
/-- *The fibre-evaluation map to the row $`t = 0` of the first page.* For a Serre fibration
{lean}`p` over a relative CW complex {lean}`C`, the map
$`H^n(X^n, X^{n-1}; H^0(F)) \longrightarrow H^n(p^{-1}(X^n), p^{-1}(X^{n-1}); R, M)` from the
cellular cochains of {lean}`C` with values in the local system of $`H^0` of the fibres: a cochain
$`c` goes to the cochain whose value on a singular simplex $`\sigma` of $`p^{-1}(X^n)` is the class
$`c (p \circ \sigma)` on the fibre over the initial vertex of $`p \circ \sigma`, evaluated at the
initial vertex of $`\sigma`. It is the pullback of cohomology with values in a local system along
the flat section {name}`TauCeti.TopCat.serreSkeletonFiberEvaluation`. -/
def serreFiberEvaluationMap (n : ℕ) :
    directCellularCochainGroup C (serreFiberCohomologyLocalSystemOn C R hp M 0) n ⟶
      (preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) R M n :=
  TopPair.sectionCohomologyMap (preimageSkeletonPairProj p C n) _
    (serreSkeletonFiberEvaluation p hp M C n) n

include hp in
variable (p) in
/-- The fibre-evaluation map is the pullback of cohomology with values in a local system along the
flat section {name}`TauCeti.TopCat.serreSkeletonFiberEvaluation`. -/
lemma serreFiberEvaluationMap_def (n : ℕ) :
    serreFiberEvaluationMap p hp M C n =
      TopPair.sectionCohomologyMap (preimageSkeletonPairProj p C n) _
        (serreSkeletonFiberEvaluation p hp M C n) n :=
  (rfl)

include hp in
/-- *The fibre-evaluation map commutes with the first differentials.* On the row $`t = 0` of the
first page of the cohomological Serre spectral sequence, the first differential, the connecting
morphism of the triple $`(p^{-1}(X^{n+1}), p^{-1}(X^n), p^{-1}(X^{n-1}))`, corresponds under the
fibre-evaluation maps {name}`TauCeti.TopCat.serreFiberEvaluationMap` to the cellular coboundary with
values in the local system of $`H^0` of the fibres. So the fibre-evaluation maps form a map of
cochain complexes from the cellular cochains of {lean}`C` with these values to the row $`t = 0` of
the first page. -/
theorem serreFiberEvaluationMap_comp_singularCohomologyδ (n : ℕ) :
    serreFiberEvaluationMap p hp M C n ≫
        (preimageSkeletonTriple p C n).singularCohomologyδ (ModuleCat.of R R) R M n (n + 1) =
      directCellularCoboundary C (serreFiberCohomologyLocalSystemOn C R hp M 0) n ≫
        serreFiberEvaluationMap p hp M C (n + 1) := by
  -- The cellular coboundary is a change of coefficients followed by the connecting morphism of the
  -- triple of skeleta, and the pullback along the evaluation over `p⁻¹(Xⁿ⁺¹)` commutes with the
  -- connecting morphisms of triples, the evaluation being restricted to `p⁻¹(Xⁿ)`.
  have h := TauCeti.TopTriple.sectionCohomologyMap_comp_singularCohomologyδ
    (preimageSkeletonTripleProj p C n)
    (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1 + 1))
    (serreSkeletonFiberEvaluation p hp M C (n + 1)) n (n + 1) rfl
  rw [directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ,
    Category.assoc]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_
    (TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap _ _ _ _ _).symm
  refine congrArg (TopPair.sectionCohomologyMap (preimageSkeletonPairProj p C n) _ · n) ?_
  -- It remains to see that the restricted evaluation, read with the values of the `n`-th skeletal
  -- pair, is the evaluation over `p⁻¹(Xⁿ)`: both evaluate at each point. The restriction to the
  -- subspace adds the transport `eqToHom` between two definitionally equal fibres, which `rfl`
  -- absorbs. The objects are only matched up to unfolding the pullbacks, hence `erw`.
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [serreSkeletonFiberEvaluation_app]
  erw [NatTrans.comp_app, TopPair.subspaceCosection_app, LocalCoefficientSystem.pullback_map_app,
    skeletonPairSubspaceSystemIso_inv_app, TopPair.subspaceSystemPullbackIso_inv_app,
    serreSkeletonFiberEvaluation_app, Category.id_comp]
  rfl

end Skeleton

end TauCeti.TopCat
