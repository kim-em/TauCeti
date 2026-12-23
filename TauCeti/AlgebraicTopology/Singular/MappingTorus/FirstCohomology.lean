/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Torsion
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.LinearAlgebra.Determinant.IdSub
import scripts.DocRoles

set_option doc.verso true

/-!
# The first cohomology of a mapping torus

Let $`\varphi : F \simeq_{t} F` be a homeomorphism of a path-connected space and $`T_{\varphi}` its
mapping torus, with singular homology taken with coefficients in a domain $`k`. The Wang sequence
ends with

  $`H_1(F) \longrightarrow H_1(F) \longrightarrow H_1(T_{\varphi}) \longrightarrow H_0(F) \longrightarrow 0`,

with maps $`\mathbb{1} - \varphi_*`, the fibre inclusion and the Wang connecting morphism $`\delta`
({name}`TauCeti.MappingTorus.wangδ`), and $`H_0(F) \cong k` by the augmentation. Suppose that
$`H_1(F)` is free of finite rank and $`\det(\mathbb{1} - \varphi_*) \neq 0` on it, so that
$`\varphi_*` has no eigenvalue one. Then the image of the fibre is the torsion submodule of
$`H_1(T_{\varphi})`
({name}`TauCeti.MappingTorus.torsion_homology_one_eq_range_homologyMap_fibreInclusionChainMap`), and
by exactness this is the kernel of $`\delta`. Hence:

* $`H_1(T_{\varphi})` modulo torsion is $`H_0(F)`, through $`\delta`
  ({forward}`TauCeti.MappingTorus.homologyOneQuotTorsionEquiv`);
* every morphism $`H_1(T_{\varphi}) \longrightarrow M` into a torsion-free module $`M` vanishes on
  the torsion, so it factors uniquely through $`\delta`
  ({forward}`TauCeti.MappingTorus.bijective_leftComp_wangδ_zero`).

With the universal coefficient theorem in degree one, where the Kronecker map
$`H^1(T_{\varphi}; M) \longrightarrow \operatorname{Hom}(H_1(T_{\varphi}), M)` is bijective because
$`H_0(T_{\varphi})` is free ({name}`TopCat.singularKronecker_bijective_of_projective_homology_lt`),
this computes the first cohomology of the mapping torus with torsion-free coefficients:

$`H^1(T_{\varphi}; M) \simeq \operatorname{Hom}(H_0(F), M) \simeq M`

({forward}`TauCeti.MappingTorus.cohomologyOneEquivHom`,
{forward}`TauCeti.MappingTorus.cohomologyOneEquiv`). The class corresponding to $`m \in M` evaluates
on $`c \in H_1(T_{\varphi})` to $`\varepsilon(\delta c) \cdot m`, where $`\varepsilon` is the
augmentation of $`H_0(F)`
({forward}`TauCeti.MappingTorus.singularKronecker_cohomologyOneEquiv_symm_apply`). So, up to the
coefficient $`m`, the only degree-one class is the one evaluating to $`\varepsilon \circ \delta`.
Geometrically $`\varepsilon \circ \delta` counts how many times a cycle winds around the base circle
of the mapping torus; that comparison with the projection $`T_{\varphi} \to S^1` is not made here.

For a closed orientable surface $`F`, $`H_1(F; \mathbb{Z})` is free of finite rank. If the integral
determinant $`\det(1 - \varphi_*)` is nonzero, then
$`H^1(Y_{\varphi}; \mathbb{Z}) \cong \mathbb{Z}`, with no torsion, while the torsion of
$`H_1(Y_{\varphi}; \mathbb{Z})` has order $`|\det(1 - \varphi_*)|`
({name}`TauCeti.MappingTorus.card_torsion_homology_one_eq_natAbs_det`). By the splitting of the
cohomology of a product with a circle
({name (scope := "TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic")}`TopCat.singularCohomologySphereProdEquiv`),
this makes the summand $`\theta \smile \operatorname{pr}_2^* H^1(Y_{\varphi}; \mathbb{Z})` of
$`H^2(S^1 \times Y_{\varphi}; \mathbb{Z})` a single copy of $`\mathbb{Z}`. The integral determinant
is nonzero exactly when $`b_1(Y_{\varphi}) = 1` over $`\mathbb{Q}`, or over any field of
characteristic zero
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.Rank")}`TauCeti.MappingTorus.finrank_homology_one_eq_one_iff_det_int_ne_zero`).

## Main results

* {forward}`TauCeti.MappingTorus.det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero_iff`: the
  hypothesis $`\det(\mathbb{1} - \varphi_*) \neq 0` is the same for $`\varphi` and $`\varphi^{-1}`.
* {forward}`TauCeti.MappingTorus.ker_wangδ_zero_eq_torsion`: the kernel of
  $`\delta : H_1(T_{\varphi}) \longrightarrow H_0(F)` is the torsion submodule.
* {forward}`TauCeti.MappingTorus.homologyOneQuotTorsionEquiv`:
  $`H_1(T_{\varphi}) / \operatorname{torsion} \simeq H_0(F)`.
* {forward}`TauCeti.MappingTorus.bijective_leftComp_wangδ_zero`: precomposition with $`\delta` is a
  bijection $`\operatorname{Hom}(H_0(F), M) \simeq \operatorname{Hom}(H_1(T_{\varphi}), M)` for a
  torsion-free module $`M`.
* {forward}`TauCeti.MappingTorus.cohomologyOneEquivHom`:
  $`H^1(T_{\varphi}; M) \simeq \operatorname{Hom}(H_0(F), M)`.
* {forward}`TauCeti.MappingTorus.cohomologyOneEquiv`: $`H^1(T_{\varphi}; M) \simeq M`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.48 (the Wang sequence of a mapping torus), and Section 3.1,
  Theorem 3.2 (the universal coefficient theorem).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

universe w

namespace TauCeti.MappingTorus

variable {k : Type w} [CommRing k] [IsDomain k] {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)

omit [IsDomain k] in
/-- *The monodromy and its inverse.* On $`H_n(F)`, $`\det(\mathbb{1} - (\varphi^{-1})_*) \neq 0`
exactly when $`\det(\mathbb{1} - \varphi_*) \neq 0`, since $`(\varphi^{-1})_*` and $`\varphi_*` are
mutually inverse ({name}`LinearMap.det_id_sub_ne_zero_iff_of_comp_eq_id`). -/
theorem det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero_iff (n : ℕ) :
    (LinearMap.id -
      (homologyMap (monodromyChainMap φ.symm (ModuleCat.of k k)) n).hom).det ≠ 0 ↔
      (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom).det ≠ 0 := by
  refine LinearMap.det_id_sub_ne_zero_iff_of_comp_eq_id ?_
  rw [← ModuleCat.hom_comp, ← homologyMap_comp, monodromyChainMap_comp_monodromyChainMap_symm,
    homologyMap_id, ModuleCat.hom_id]

omit [IsDomain k] in
variable {φ} in
/-- If $`\det(\mathbb{1} - \varphi_*) \neq 0` on $`H_n(F)`, then
$`\det(\mathbb{1} - (\varphi^{-1})_*) \neq 0` there. -/
theorem det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero {n : ℕ}
    (h : (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom).det ≠ 0) :
    (LinearMap.id -
      (homologyMap (monodromyChainMap φ.symm (ModuleCat.of k k)) n).hom).det ≠ 0 :=
  (det_id_sub_homologyMap_monodromyChainMap_symm_ne_zero_iff φ n).2 h

/-- *The kernel of the Wang connecting morphism is the torsion.* If $`H_1(F)` is free of finite rank
and $`\det(\mathbb{1} - \varphi_*) \neq 0` on it, the kernel of
$`\delta : H_1(T_{\varphi}) \longrightarrow H_0(F)` is the torsion submodule of $`H_1(T_{\varphi})`.
-/
theorem ker_wangδ_zero_eq_torsion
    [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]
    [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) :
    LinearMap.ker (wangδ φ (ModuleCat.of k k) 0).hom =
      Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 1) := by
  rw [← range_homologyMap_fibreInclusionChainMap,
    torsion_homology_one_eq_range_homologyMap_fibreInclusionChainMap φ hdet]

variable [PathConnectedSpace F]

variable [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
    (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]
  [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
    (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]

/-- *The first homology of a mapping torus modulo torsion.* If {lean}`F` is path-connected,
$`H_1(F)` is free of finite rank and $`\det(\mathbb{1} - \varphi_*) \neq 0` on it, the Wang
connecting morphism induces an isomorphism
$`H_1(T_{\varphi}) / \operatorname{torsion} \simeq H_0(F)`, and $`H_0(F) \cong k` by the
augmentation. -/
def homologyOneQuotTorsionEquiv
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) :
    ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 1 ⧸
      Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 1)) ≃ₗ[k]
      (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of F)).homology 0 :=
  (Submodule.quotEquivOfEq _ _ (ker_wangδ_zero_eq_torsion φ hdet).symm).trans
    ((wangδ φ (ModuleCat.of k k) 0).hom.quotKerEquivOfSurjective
      ((ModuleCat.epi_iff_surjective _).1 inferInstance))

/-- The isomorphism {name}`homologyOneQuotTorsionEquiv` sends the class of {lean}`c` to $`\delta c`.
-/
@[simp]
theorem homologyOneQuotTorsionEquiv_mk
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0)
    (c : (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 1) :
    homologyOneQuotTorsionEquiv φ hdet (Submodule.Quotient.mk c) =
      (wangδ φ (ModuleCat.of k k) 0).hom c :=
  (rfl)

variable (M : ModuleCat.{w} k) [Module.IsTorsionFree k M]

/-- *Morphisms out of the first homology of a mapping torus.* If {lean}`F` is path-connected,
$`H_1(F)` is free of finite rank and $`\det(\mathbb{1} - \varphi_*) \neq 0` on it, then for a
torsion-free module {lean}`M` every morphism $`H_1(T_{\varphi}) \longrightarrow M` factors uniquely
through the Wang connecting morphism $`\delta : H_1(T_{\varphi}) \longrightarrow H_0(F)`:
precomposition with $`\delta` is a bijection
$`\operatorname{Hom}(H_0(F), M) \simeq \operatorname{Hom}(H_1(T_{\varphi}), M)`. -/
theorem bijective_leftComp_wangδ_zero
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) :
    Function.Bijective (Linear.leftComp k M (wangδ φ (ModuleCat.of k k) 0)) := by
  refine ⟨fun g g' h ↦ (cancel_epi (wangδ φ (ModuleCat.of k k) 0)).1 h, fun f ↦ ?_⟩
  -- A morphism into a torsion-free module vanishes on the torsion, so it factors through the
  -- quotient by the torsion, which `δ` identifies with `H₀(F)`.
  refine ⟨(ModuleCat.homLinearEquiv (S := k)).symm
    ((Submodule.torsion k _).liftQ f.hom f.hom.torsion_le_ker ∘ₗ
      (homologyOneQuotTorsionEquiv φ hdet).symm.toLinearMap),
    ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)⟩
  simp [-homologyOneQuotTorsionEquiv_mk, ← homologyOneQuotTorsionEquiv_mk φ hdet c]

/-- *The first cohomology of a mapping torus, as morphisms out of $`H_0(F)`.* If {lean}`F` is
path-connected, $`H_1(F)` is free of finite rank and $`\det(\mathbb{1} - \varphi_*) \neq 0` on it,
then for a torsion-free module {lean}`M` the first cohomology $`H^1(T_{\varphi}; M)` is
$`\operatorname{Hom}(H_0(F), M)`: a class corresponds to the morphism through which its Kronecker
evaluation on $`H_1(T_{\varphi})` factors via the Wang connecting morphism
({forward}`TauCeti.MappingTorus.wangδ_zero_comp_cohomologyOneEquivHom`). -/
def cohomologyOneEquivHom
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) :
    (TopCat.of (MappingTorus φ)).singularCohomology (ModuleCat.of k k) k M 1 ≃ₗ[k]
      ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of F)).homology 0 ⟶ M) :=
  (LinearEquiv.ofBijective _
    ((TopCat.of (MappingTorus φ)).singularKronecker_bijective_of_projective_homology_lt M 1
      fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        exact ModuleCat.projective_of_free (Module.Free.chooseBasis k _))).trans
    (LinearEquiv.ofBijective _ (bijective_leftComp_wangδ_zero φ M hdet)).symm

/-- The Kronecker evaluation of a class of $`H^1(T_{\varphi}; M)` is the Wang connecting morphism
followed by the morphism {name}`cohomologyOneEquivHom` assigns to the class. -/
@[simp, reassoc]
theorem wangδ_zero_comp_cohomologyOneEquivHom
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0)
    (α : (TopCat.of (MappingTorus φ)).singularCohomology (ModuleCat.of k k) k M 1) :
    wangδ φ (ModuleCat.of k k) 0 ≫ cohomologyOneEquivHom φ M hdet α =
      (TopCat.of (MappingTorus φ)).singularKronecker k 1 α :=
  (LinearEquiv.ofBijective _ (bijective_leftComp_wangδ_zero φ M hdet)).apply_symm_apply _

/-- The Kronecker evaluation of the class that {name}`cohomologyOneEquivHom` assigns to a morphism
$`g : H_0(F) \longrightarrow M` is the Wang connecting morphism followed by {lean}`g`. -/
@[simp, reassoc]
theorem singularKronecker_cohomologyOneEquivHom_symm
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0)
    (g : (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 0 ⟶ M) :
    (TopCat.of (MappingTorus φ)).singularKronecker k 1 ((cohomologyOneEquivHom φ M hdet).symm g) =
      wangδ φ (ModuleCat.of k k) 0 ≫ g := by
  rw [← wangδ_zero_comp_cohomologyOneEquivHom φ M hdet, LinearEquiv.apply_symm_apply]

/-- *The first cohomology of a mapping torus.* If {lean}`F` is path-connected, $`H_1(F)` is free of
finite rank and $`\det(\mathbb{1} - \varphi_*) \neq 0` on it, then for a torsion-free module
{lean}`M`, $`H^1(T_{\varphi}; M) \simeq M`. The class corresponding to $`m` evaluates on
$`c \in H_1(T_{\varphi})` to $`\varepsilon(\delta c) \cdot m`, with $`\delta` the Wang connecting
morphism and $`\varepsilon` the augmentation of $`H_0(F)`
({forward}`TauCeti.MappingTorus.singularKronecker_cohomologyOneEquiv_symm_apply`). With
$`k = M = \mathbb{Z}` and a closed orientable surface {lean}`F`, this is
$`H^1(Y_{\varphi}; \mathbb{Z}) \cong \mathbb{Z}` when the integral determinant
$`\det(1 - \varphi_*)` is nonzero, which is the condition $`b_1(Y_{\varphi}) = 1` over $`\mathbb{Q}`
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.Rank")}`TauCeti.MappingTorus.finrank_homology_one_eq_one_iff_det_int_ne_zero`).
-/
def cohomologyOneEquiv
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) :
    (TopCat.of (MappingTorus φ)).singularCohomology (ModuleCat.of k k) k M 1 ≃ₗ[k] M :=
  (cohomologyOneEquivHom φ M hdet).trans
    ((ModuleCat.homLinearEquiv (S := k)).trans
      ((LinearEquiv.arrowCongr
        (asIso ((TopCat.of F).singularHomology₀ε (ModuleCat.of k k))).toLinearEquiv
        (LinearEquiv.refl k M)).trans (LinearMap.ringLmapEquivSelf k k M)))

/-- {name}`cohomologyOneEquiv` sends a class to the value at $`\varepsilon^{-1} 1` of the morphism
$`H_0(F) \longrightarrow M` that {name}`cohomologyOneEquivHom` assigns to it. -/
theorem cohomologyOneEquiv_apply
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0)
    (α : (TopCat.of (MappingTorus φ)).singularCohomology (ModuleCat.of k k) k M 1) :
    cohomologyOneEquiv φ M hdet α = (cohomologyOneEquivHom φ M hdet α).hom
      ((inv ((TopCat.of F).singularHomology₀ε (ModuleCat.of k k))).hom 1) :=
  (rfl)

/-- The class of $`H^1(T_{\varphi}; M)` corresponding to $`m \in M` evaluates on
$`c \in H_1(T_{\varphi})` to $`\varepsilon(\delta c) \cdot m`, where $`\delta` is the Wang
connecting morphism and $`\varepsilon` the augmentation of $`H_0(F)`. -/
@[simp]
theorem singularKronecker_cohomologyOneEquiv_symm_apply
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) (m : M)
    (c : (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 1) :
    ((TopCat.of (MappingTorus φ)).singularKronecker k 1
        ((cohomologyOneEquiv φ M hdet).symm m)).hom c =
      (TopCat.of F).singularHomology₀ε (ModuleCat.of k k) ((wangδ φ (ModuleCat.of k k) 0).hom c) •
        m := by
  have h := ConcreteCategory.congr_hom
    (wangδ_zero_comp_cohomologyOneEquivHom φ M hdet ((cohomologyOneEquiv φ M hdet).symm m)) c
  rw [ConcreteCategory.comp_apply] at h
  refine h.symm.trans ?_
  generalize (wangδ φ (ModuleCat.of k k) 0).hom c = x
  -- The morphism attached to the class is determined by its value `m` on the class `ε⁻¹ 1`.
  have hm : (cohomologyOneEquivHom φ M hdet ((cohomologyOneEquiv φ M hdet).symm m)).hom
      ((inv ((TopCat.of F).singularHomology₀ε (ModuleCat.of k k))).hom 1) = m := by
    rw [← cohomologyOneEquiv_apply, LinearEquiv.apply_symm_apply]
  have hx : x = (TopCat.of F).singularHomology₀ε (ModuleCat.of k k) x •
      (inv ((TopCat.of F).singularHomology₀ε (ModuleCat.of k k))).hom 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (ConcreteCategory.congr_hom
      (IsIso.hom_inv_id ((TopCat.of F).singularHomology₀ε (ModuleCat.of k k))) x).symm
  calc _ = (cohomologyOneEquivHom φ M hdet ((cohomologyOneEquiv φ M hdet).symm m)).hom
        ((TopCat.of F).singularHomology₀ε (ModuleCat.of k k) x •
          (inv ((TopCat.of F).singularHomology₀ε (ModuleCat.of k k))).hom 1) := congrArg _ hx
    _ = _ := (map_smul _ _ _).trans (congrArg _ hm)

end TauCeti.MappingTorus
