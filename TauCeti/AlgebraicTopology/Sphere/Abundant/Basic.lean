/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.Topology.MappingSpace.Evaluation
public import TauCeti.Topology.MappingSpace.Sphere.Basic
public import TauCeti.Topology.Sphere.Suspension
public import Mathlib.Topology.Homotopy.HomotopyGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Manifolds abundant with two-spheres

Let $`Q` be a closed connected oriented $`n`-manifold and let
$`ev : \operatorname{Map}(S^2, Q) \to Q` be evaluation at the north pole of $`S^2`, the evaluation
fibration with fibre $`\Omega^2Q` over a base point $`b`. Barraud, Damian, Humilière and Oancea call
$`Q` *abundant with 2-spheres* (their Definition 6.11 and Definition 1.7) if some class
$`\alpha \in H_k(\operatorname{Map}(S^2, Q); \mathbb{Z})` satisfies:

1. $`\alpha` lives over the fundamental class of $`Q`, that is its shriek
   $`j_!\alpha \in H_{k-n}(\Omega^2Q)` under the inclusion $`j` of $`b` is nonzero;
2. either $`k > n`, or $`k = n` and the image of $`j_!\alpha` in $`H_0(\Omega^2Q, pt)` is nonzero.

Their Theorem 6.12 (Theorem H of the introduction) shows that the $`\pi_1`-sensitive
Hofer–Zehnder capacity of the unit codisc bundle $`D\cdot Q` of such a manifold is finite.

This file states the definition in the chart-free form of {name}`TauCeti.LivesOverFundamentalClass`
({forward}`TauCeti.IsAbundantWithTwoSpheres`). The shriek map is the localization
$`H_k(E) \to H_k(E, E \setminus F)` at the fibre $`F = ev^{-1}(b)` followed by an identification
$`H_k(E, E \setminus F) \cong H_{k-n}(F)` that depends on a chart at $`b`
({name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology")}`TauCeti.livesOverFundamentalClass_iff_singularHomologyComplFiberIso_hom_ne_zero`),
so the first condition is that the localization of $`\alpha` is nonzero. For the second condition in
degree $`n`, the kernel of $`H_0(\Omega^2Q) \to H_0(\Omega^2Q, pt)` is spanned by the class of the
constant sphere at $`b`. The constant spheres $`c : Q \to \operatorname{Map}(S^2, Q)` are a section
of $`ev`, so they map the pair $`(Q, Q \setminus \{b\})` to $`(E, E \setminus F)`, and the local
homology $`H_n(Q, Q \setminus \{b\}) \cong H_0(pt)` goes under the chart identifications onto that
span: this is the square of the source's proof of Theorem 6.12, the naturality of the shriek map
(their Proposition 2.12) for the map of fibrations $`c` from the identity of $`Q` to $`ev`. So the
second condition in degree $`n` says that the localization of $`\alpha` does not lie in the image of
$`c_* : H_n(Q, Q \setminus \{b\}) \to H_n(E, E \setminus F)`.

The definition only uses the space $`Q`, a point $`b` and the dimension $`n`; it is meant for closed
connected oriented $`n`-manifolds, where it is the source's definition. Coefficients are the
integers, written {lean}`ULift ℤ` as for the integral fundamental classes of
{name}`TauCeti.HomologicalOrientation`. Witnesses are built as cross products of integral classes,
with coefficients $`\mathbb{Z} \otimes \mathbb{Z}` identified with $`\mathbb{Z}`
({name}`ModuleCat.uliftTensorSelfIso`), from classes of the double loop space carried to
$`\operatorname{Map}_*(S^2, Q)` ({forward}`TauCeti.doubleLoopSpaceHomologyIsoBasedMap`).

## Main definitions

* {forward}`TauCeti.IsAbundantWithTwoSpheres` $`Q` $`n` $`b`: $`Q` is abundant with 2-spheres at
  $`b`, in dimension $`n`, characterized by {forward}`TauCeti.isAbundantWithTwoSpheres_iff`.
* {forward}`TauCeti.doubleLoopSpaceHomologyIsoBasedMap`:
  $`H_m(\Omega^2Q; \mathbb{Z}) \cong H_m(\operatorname{Map}_*(S^2, Q); \mathbb{Z})`.

## Main results

* {forward}`TauCeti.isAbundantWithTwoSpheres_of_lt`: a class of degree above $`n` living over the
  fundamental class witnesses abundance.
* {forward}`TauCeti.isAbundantWithTwoSpheres_of_eq`: so does a class of degree $`n` living over the
  fundamental class whose localization is not that of a constant sphere class.
* {forward}`TauCeti.isAbundantWithTwoSpheres_of_livesOverFundamentalClass_sub`: this holds for a
  class $`\alpha` of degree $`n` when both $`\alpha` and $`\alpha - \rho_*\alpha` live over the
  fundamental class, where $`\rho` is the self-map
  $`f \mapsto \operatorname{const}(f(\mathrm{north}))` of $`\operatorname{Map}(S^2, Q)`.
* {forward}`TauCeti.fiberLocalization_mem_range_localHomologyMap_const'_iff`: the localization of a
  class $`\alpha` of $`\operatorname{Map}(B, X)` is that of a class of constant maps exactly when
  $`\alpha - \rho_*\alpha` does not live over the fundamental class, where $`\rho` sends a map to
  the constant map at its value at the base point.
* {forward}`TauCeti.IsAbundantWithTwoSpheres.homeomorph`: abundance is invariant under
  homeomorphisms.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definitions 1.7, 2.3 and 6.11,
  Proposition 2.12 and Theorem 6.12.
-/

public section

noncomputable section

open CategoryTheory
open scoped Topology Topology.Homotopy

namespace TauCeti

section ConstantMaps

universe w

variable {Λ : Type*} [Ring Λ] (R : ModuleCat.{w} Λ) {B X : Type w} [TopologicalSpace B]
  [TopologicalSpace X] (b₀ : B) (x : X)

/-- *Localizations of classes of constant maps.* For evaluation
$`ev : \operatorname{Map}(B, X) \to X` at {lean}`b₀`, let $`\rho = \operatorname{const} \circ ev`
send a map to the constant map at its value at {lean}`b₀`. The localization of a class
$`\alpha \in H_k(\operatorname{Map}(B, X))` at the fibre over {lean}`x` lies in the image of the
local homology $`H_k(X, X \setminus \{x\})` under the constant maps exactly when
$`\alpha - \rho_*\alpha` does not live over the fundamental class at {lean}`x`. Indeed $`\rho` lies
over {lean}`X` and fixes the constant maps, and its effect on localizations factors through $`ev`.
-/
theorem fiberLocalization_mem_range_localHomologyMap_const'_iff {k : ℕ}
    (α : ((TopCat.toSSet.obj (TopCat.of C(B, X))).homology R k : ModuleCat.{w} Λ)) :
    (fiberLocalization R (mappingSpaceEval b₀) x k).hom α ∈
        LinearMap.range (localHomologyMap R ContinuousMap.const'
          (const'_preimage_mappingSpaceEval_preimage_subset b₀ x) k).hom ↔
      ¬LivesOverFundamentalClass R (mappingSpaceEval b₀) x
        (α - (SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.const'.comp (mappingSpaceEval b₀)))) R k).hom α) := by
  have hρ : mappingSpaceEval b₀ ∘ (ContinuousMap.const'.comp (mappingSpaceEval (X := X) b₀)) =
      mappingSpaceEval b₀ := funext fun _ ↦ by simp
  -- `ρ` lies over `X`, so it acts on localizations through the map `ρ_*` of local homology,
  -- which is `const_* ∘ ev_*` and fixes the image of `const_*`.
  have h₁ := ConcreteCategory.congr_hom (homologyMap_comp_fiberLocalization R
    (ContinuousMap.const'.comp (mappingSpaceEval b₀)) hρ x k) α
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h₁
  have h₂ := localHomologyMap_comp R (mappingSpaceEval b₀) ContinuousMap.const' subset_rfl
    (const'_preimage_mappingSpaceEval_preimage_subset b₀ x) k
  have h₃ : localHomologyMap R ContinuousMap.const'
      (const'_preimage_mappingSpaceEval_preimage_subset b₀ x) k ≫
        localHomologyMap R (ContinuousMap.const'.comp (mappingSpaceEval b₀))
          (by rw [← Set.preimage_comp, hρ]) k =
      localHomologyMap R ContinuousMap.const'
        (const'_preimage_mappingSpaceEval_preimage_subset b₀ x) k := by
    rw [localHomologyMap_comp]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ by simp) _ k
  rw [livesOverFundamentalClass_iff, not_not, map_sub, sub_eq_zero, h₁]
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy, ← ModuleCat.comp_apply, h₃]
  · intro h
    rw [h, ← h₂, ModuleCat.comp_apply]
    exact ⟨_, rfl⟩

end ConstantMaps

variable (Q : Type) [TopologicalSpace Q]

/-- A space {lean}`Q` is *abundant with 2-spheres* at {lean}`b`, in dimension {lean}`n`
(Barraud–Damian–Humilière–Oancea, Definition 6.11), if some integral class
$`\alpha \in H_k(\operatorname{Map}(S^2, Q); \mathbb{Z})` lives over the fundamental class of
{lean}`Q` at {lean}`b` for evaluation at the north pole, and either $`n < k`, or $`k = n` and the
localization of $`\alpha` at the fibre over {lean}`b` is not in the image of the local homology
$`H_n(Q, Q \setminus \{b\}; \mathbb{Z})` under the constant spheres.

For a closed connected oriented {lean}`n`-manifold this is the source's definition: the localization
at the fibre is the chart-free form of their shriek map
$`j_! : H_k(\operatorname{Map}(S^2, Q)) \to H_{k-n}(\Omega^2Q)`, and in degree {lean}`n` the image
of the local homology is the span of the class of the constant sphere in $`H_0(\Omega^2Q)`, the
kernel of $`H_0(\Omega^2Q) \to H_0(\Omega^2Q, pt)`. -/
def IsAbundantWithTwoSpheres (n : ℕ) (b : Q) : Prop :=
  ∃ (k : ℕ) (α : ((TopCat.toSSet.obj (TopCat.of C(Sphere2, Q))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k : ModuleCat.{0} ℤ)),
    LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (mappingSpaceEval Sphere2.north) b
        α ∧
      (n < k ∨ k = n ∧ (fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ))
        (mappingSpaceEval Sphere2.north) b k).hom α ∉
          LinearMap.range (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ContinuousMap.const'
            (const'_preimage_mappingSpaceEval_preimage_subset Sphere2.north b) k).hom)

/-- Unfolding {name}`IsAbundantWithTwoSpheres`: some class of
$`H_k(\operatorname{Map}(S^2, Q); \mathbb{Z})` lives over the fundamental class at {lean}`b`, and
either $`n < k`, or $`k = n` and its localization at the fibre over {lean}`b` is not in the image of
the local homology of {lean}`Q` at {lean}`b` under the constant spheres. -/
theorem isAbundantWithTwoSpheres_iff (n : ℕ) (b : Q) :
    IsAbundantWithTwoSpheres Q n b ↔
      ∃ (k : ℕ) (α : ((TopCat.toSSet.obj (TopCat.of C(Sphere2, Q))).homology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k : ModuleCat.{0} ℤ)),
        LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ))
            (mappingSpaceEval Sphere2.north) b α ∧
          (n < k ∨ k = n ∧ (fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ))
            (mappingSpaceEval Sphere2.north) b k).hom α ∉
              LinearMap.range (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
                ContinuousMap.const'
                  (const'_preimage_mappingSpaceEval_preimage_subset Sphere2.north b) k).hom) :=
  Iff.rfl

variable {Q}

/-- *Abundance from a class of degree above the dimension.* If a class
$`\alpha \in H_k(\operatorname{Map}(S^2, Q); \mathbb{Z})` with $`n < k` lives over the fundamental
class at {lean}`b`, then {lean}`Q` is abundant with 2-spheres at {lean}`b` in dimension {lean}`n`.
-/
theorem isAbundantWithTwoSpheres_of_lt {n k : ℕ} {b : Q}
    {α : ((TopCat.toSSet.obj (TopCat.of C(Sphere2, Q))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k : ModuleCat.{0} ℤ)}
    (hα : LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ))
      (mappingSpaceEval Sphere2.north) b α) (hk : n < k) :
    IsAbundantWithTwoSpheres Q n b :=
  ⟨k, α, hα, Or.inl hk⟩

/-- *Abundance from a class in the dimension.* If a class
$`\alpha \in H_n(\operatorname{Map}(S^2, Q); \mathbb{Z})` lives over the fundamental class at
{lean}`b` and its localization at the fibre over {lean}`b` is not the image of a class of the local
homology $`H_n(Q, Q \setminus \{b\}; \mathbb{Z})` under the constant spheres, then {lean}`Q` is
abundant with 2-spheres at {lean}`b` in dimension {lean}`n`. -/
theorem isAbundantWithTwoSpheres_of_eq {n : ℕ} {b : Q}
    {α : ((TopCat.toSSet.obj (TopCat.of C(Sphere2, Q))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n : ModuleCat.{0} ℤ)}
    (hα : LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ))
      (mappingSpaceEval Sphere2.north) b α)
    (hc : ∀ β, (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ContinuousMap.const'
      (const'_preimage_mappingSpaceEval_preimage_subset Sphere2.north b) n).hom β ≠
        (fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ)) (mappingSpaceEval Sphere2.north) b
          n).hom α) :
    IsAbundantWithTwoSpheres Q n b :=
  ⟨n, α, hα, Or.inr ⟨rfl, fun ⟨β, hβ⟩ ↦ hc β hβ⟩⟩

/-- *Abundance from a class in the dimension not fixed by the constant spheres.* Let $`\rho` be the
self-map $`f \mapsto \operatorname{const}(f(\mathrm{north}))` of $`\operatorname{Map}(S^2, Q)`. If a
class $`\alpha \in H_n(\operatorname{Map}(S^2, Q); \mathbb{Z})` lives over the fundamental class at
{lean}`b`, and so does $`\alpha - \rho_*\alpha`, then {lean}`Q` is abundant with 2-spheres at
{lean}`b` in dimension {lean}`n`, by
{name}`TauCeti.fiberLocalization_mem_range_localHomologyMap_const'_iff`. -/
theorem isAbundantWithTwoSpheres_of_livesOverFundamentalClass_sub {n : ℕ} {b : Q}
    {α : ((TopCat.toSSet.obj (TopCat.of C(Sphere2, Q))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n : ModuleCat.{0} ℤ)}
    (hα : LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ))
      (mappingSpaceEval Sphere2.north) b α)
    (hρα : LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ))
      (mappingSpaceEval Sphere2.north) b (α - (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.const'.comp (mappingSpaceEval (X := Q) Sphere2.north))))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom α)) :
    IsAbundantWithTwoSpheres Q n b :=
  ⟨n, α, hα, Or.inr ⟨rfl, fun h ↦
    (fiberLocalization_mem_range_localHomologyMap_const'_iff _ _ _ α).1 h hρα⟩⟩

/-- The integral homology of the double loop space $`\Omega^2Q` at {lean}`x` is that of the based
mapping space $`\operatorname{Map}_*(S^2, Q)` of maps sending the north pole to {lean}`x`, with the
coefficients {lean}`ULift ℤ` of {name}`TauCeti.IsAbundantWithTwoSpheres`, through the homeomorphism
of $`\operatorname{Map}_*(S^2, Q)` with the iterated loop space
({name}`BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace`). -/
def doubleLoopSpaceHomologyIsoBasedMap (x : Q) (m : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (Ω (Ω Q x) (Path.refl x)))).homology m ≅
      (TopCat.toSSet.obj (TopCat.of (BasedMap Sphere2 Q Sphere2.north x))).homology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) m :=
  (uliftIntHomologyIso _ m).symm ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo
        (BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 2 ⟨Q, x⟩
          Sphere2.north).symm)

/-- *Abundance is invariant under homeomorphisms.* If {lean}`Q` is abundant with 2-spheres at
{lean}`b` in dimension {lean}`n`, and {lean}`e : Q ≃ₜ Q'`, then {lean}`Q'` is abundant with
2-spheres at {lean}`e b` in dimension {lean}`n`: composing with {lean}`e` carries a witness for
{lean}`Q` to a witness for {lean}`Q'`. -/
theorem IsAbundantWithTwoSpheres.homeomorph {Q' : Type} [TopologicalSpace Q'] {n : ℕ} {b : Q}
    (h : IsAbundantWithTwoSpheres Q n b) (e : Q ≃ₜ Q') : IsAbundantWithTwoSpheres Q' n (e b) := by
  obtain ⟨k, α, hα, hk⟩ := (isAbundantWithTwoSpheres_iff Q n b).1 h
  let H : C(C(Sphere2, Q), C(Sphere2, Q')) :=
    ⟨fun f ↦ e.toContinuousMap.comp f, ContinuousMap.continuous_postcomp _⟩
  let H' : C(C(Sphere2, Q'), C(Sphere2, Q)) :=
    ⟨fun f ↦ e.symm.toContinuousMap.comp f, ContinuousMap.continuous_postcomp _⟩
  have hH : H'.comp H = ContinuousMap.id _ :=
    ContinuousMap.ext fun f ↦ ContinuousMap.ext fun s ↦ by simp [H, H']
  -- Composing with `e` lies over `e`, and the fibre of `e ∘ ev` over `e b` is that of `ev`
  -- over `b`.
  have hlo : ∀ β : ((TopCat.toSSet.obj (TopCat.of C(Sphere2, Q))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k : ModuleCat.{0} ℤ),
      LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (mappingSpaceEval Sphere2.north)
          (e b) ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom H))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom β) ↔
        LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ))
          (mappingSpaceEval Sphere2.north) b β := fun β ↦
    (livesOverFundamentalClass_homologyMap_iff_of_comp_eq_id _ H H' hH
      (p := e ∘ mappingSpaceEval Sphere2.north) (funext fun f ↦ by simp [H])
      (funext fun f ↦ by simp [H'])).trans
      (livesOverFundamentalClass_congr _ (Set.ext fun f ↦ by simp) β)
  rcases hk with hk | ⟨rfl, hk⟩
  · exact isAbundantWithTwoSpheres_of_lt ((hlo α).2 hα) hk
  · refine (isAbundantWithTwoSpheres_iff _ _ _).2
      ⟨_, _, (hlo α).2 hα, Or.inr ⟨rfl, ?_⟩⟩
    rw [fiberLocalization_mem_range_localHomologyMap_const'_iff, not_not] at hk ⊢
    -- Composing with `e` commutes with sending maps to constant maps.
    have hcomm : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom H))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≫ SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.const'.comp (mappingSpaceEval (X := Q') Sphere2.north))))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k =
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.const'.comp (mappingSpaceEval (X := Q) Sphere2.north))))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≫ SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom H))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k :=
      homologyMap_toSSet_ofHom_comp_comm _ _
        (ContinuousMap.ext fun f ↦ ContinuousMap.ext fun s ↦ by simp [H])
    rw [← ModuleCat.comp_apply, hcomm, ModuleCat.comp_apply, ← map_sub]
    exact (hlo _).2 hk

end TauCeti
