/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Sum
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Constant
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Global generation of $`\mathcal{O}(k)`, $`k \ge 0`, and of the tangent bundle of
$`\mathbb{C}P^{m+1}` along lines

A holomorphic vector bundle $`V` over a complex manifold $`X` is globally generated at a point $`x`
when every vector of the fibre $`V(x)` is the value at $`x` of a global holomorphic section: the
evaluation $`H^0(X, V) \to V x` ({name}`TauCeti.holomorphicSectionSheaf.sectionEval` over the open
set $`\top`) is onto. This file proves global generation at every point for the bundles that occur
on the components of a genus-zero stable map in the class of a line of $`\mathbb{C}P^{m+1}`.

* *$`\mathcal{O}(k)` for $`k \ge 0`.* At a point $`x` of $`\mathbb{C}\mathbb{P}^n`, let $`a` be the
  index of the preferred affine chart at $`x`, so that the representative of $`x` has $`x a \ne 0`.
  The homogeneous polynomial $`c X_a^k` defines a holomorphic section of $`\mathcal{O}(k)`
  ({name}`Projectivization.homogeneousSection`) whose coordinate at $`x` in the frame of the chart
  $`a` is $`c` ({forward}`Projectivization.sectionEval_twistCore_surjective`).
* *Split bundles.* If every twist $`k l` is nonnegative, a vector of the fibre of
  $`\bigoplus_l \mathcal{O}(k l)` at $`x` is the value of the sum of the sections of its components
  placed in the summands ({forward}`Projectivization.sectionEval_twistSumCore_surjective`).
* *Lines.* Along a line $`\ell' : \mathbb{C}\mathbb{P}^1 \to \mathbb{C}P^{m+1}`, the pullback
  $`\ell'^* T\mathbb{C}P^{m+1}` is holomorphically $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`
  ({name (full := Projectivization.exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist)}`exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist`
  in the namespace {name}`Projectivization`), and global generation passes along isomorphisms of
  holomorphic bundles
  ({name}`TauCeti.holomorphicSectionSheaf.sectionEval_surjective_iff_of_linearEquiv`), so
  $`\ell'^* T\mathbb{C}P^{m+1}` is globally generated
  ({forward}`Projectivization.sectionEval_pullback_map_tangentSpace_surjective`).
* *Constant maps.* Along a constant map $`u : \mathbb{C}\mathbb{P}^n \to X`, the pullback $`u^* V`
  of a bundle with finite-dimensional model fibre is the trivial bundle
  $`\bigoplus_l \mathcal{O}(0)`
  ({name}`Projectivization.exists_continuousLinearEquiv_pullback_twistSumCore_zero_of_forall_eq`),
  hence globally generated
  ({forward}`Projectivization.sectionEval_pullback_surjective_of_forall_eq`); for the tangent
  bundle, {forward}`Projectivization.sectionEval_pullback_tangentSpace_surjective_of_forall_eq`.

On a nodal curve $`C` of arithmetic genus zero, with a map $`u` that is a line on one component and
constant on the others, the sheaf $`u^* T\mathbb{C}P^{m+1}` has $`H^1 = 0` on every component
({name (scope := "TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Tangent")}`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_map_tangentSpace`,
{name (scope := "TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Constant")}`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_forall_eq`).
In the normalization sequence of $`C`, the first cohomology of $`u^* T\mathbb{C}P^{m+1}` on $`C` is
then the cokernel of the map from the sections on the components to the fibres at the nodes, the
difference of the evaluations at the two branches of each node
({name (scope := "TauCeti.AlgebraicGeometry.Curves.DualGraph.Coboundary")}`TauCeti.DualGraph.twistedCoboundary`).
That map is onto as soon as every evaluation is onto
({name (scope := "TauCeti.AlgebraicGeometry.Curves.DualGraph.Coboundary")}`TauCeti.DualGraph.twistedCoboundary_surjective_of_firstBetti_eq_zero`),
and the results of this file are those evaluations.

## Main results

* {forward}`Projectivization.sectionEval_twistCore_surjective`: $`\mathcal{O}(k)` is globally
  generated for $`k \ge 0`.
* {forward}`Projectivization.sectionEval_twistSumCore_surjective`: so is
  $`\bigoplus_l \mathcal{O}(k l)` when all $`k l \ge 0`.
* {forward}`Projectivization.sectionEval_pullback_map_tangentSpace_surjective`: the pullback of the
  tangent bundle of $`\mathbb{C}P^{m+1}` along a line is globally generated.
* {forward}`Projectivization.sectionEval_pullback_surjective_of_forall_eq`,
  {forward}`Projectivization.sectionEval_pullback_tangentSpace_surjective_of_forall_eq`: pullbacks
  along constant maps are globally generated.

## References

* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_,
  arXiv:alg-geom/9608011, proof of Lemma 10 (the normalization sequence on a tree of rational
  curves, with $`\mu^* T_X` generated by global sections).
* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0, §1
  (sections of the hyperplane bundle and its powers).
-/

public noncomputable section

open Bundle CategoryTheory Opposite TopologicalSpace TauCeti MvPolynomial
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {n : ℕ}

/-- *$`\mathcal{O}(k)` is globally generated for $`k \ge 0`.* At every point {lean}`x` of
$`\mathbb{C}\mathbb{P}^n`, every value of the fibre of $`\mathcal{O}(k)` is taken at {lean}`x` by a
global holomorphic section: the section of the homogeneous polynomial $`c X_a^k`, for $`a` the
preferred chart at {lean}`x`. -/
theorem sectionEval_twistCore_surjective {k : ℤ} (hk : 0 ≤ k) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Function.Surjective (holomorphicSectionSheaf.sectionEval 𝓘(ℂ, Fin n → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := n) k).Fiber ⊤ x (Opens.mem_top x)) := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  -- The fibre `(twistCore k).Fiber x` of a vector bundle core is its model fibre `ℂ`, by
  -- definition of `Fiber`; this identification is used for `c`, for the ascription of the values
  -- of `homogeneousSection` below and for `hval`.
  intro (c : ℂ)
  set a := (twistCore (𝕜 := ℂ) (n := n) (d : ℤ)).indexAt x
  have hP : (C c * X a ^ d : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous d :=
    isHomogeneous_C_mul_X_pow _ _ _
  refine ⟨holomorphicSectionSheaf.ofContMDiff
    (fun y : (⊤ : Opens (ℙ ℂ (Fin (n + 1) → ℂ))) ↦
      (homogeneousSection (𝕜 := ℂ) d (C c * X a ^ d) (y : ℙ ℂ (Fin (n + 1) → ℂ)) :
        (twistCore (𝕜 := ℂ) (n := n) (d : ℤ)).Fiber y))
    ((contMDiff_homogeneousSection hP ω).comp contMDiff_subtypeVal), ?_⟩
  have ha : x.rep a ^ d ≠ 0 := pow_ne_zero _ (rep_indexAt_twistCore_ne_zero (d : ℤ) x)
  have hval : homogeneousSection d (C c * X a ^ d) x = c := by
    rw [homogeneousSection_def, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_div_cancel_right₀ c ha
  rw [holomorphicSectionSheaf.sectionEval_apply]
  -- `hval` is an equation in `ℂ`, which is the fibre `(twistCore d).Fiber x` by definition.
  exact (holomorphicSectionSheaf.ofContMDiff_apply _ _ _).trans hval

/-- *Split bundles with nonnegative twists are globally generated.* If $`k l \ge 0` for every $`l`,
then at every point {lean}`x` of $`\mathbb{C}\mathbb{P}^n` every vector of the fibre of
$`\bigoplus_l \mathcal{O}(k l)` is the value at {lean}`x` of a global holomorphic section. -/
theorem sectionEval_twistSumCore_surjective {κ : Type} [Fintype κ] {k : κ → ℤ}
    (hk : ∀ l, 0 ≤ k l) (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Function.Surjective (holomorphicSectionSheaf.sectionEval 𝓘(ℂ, Fin n → ℂ) (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber ⊤ x (Opens.mem_top x)) := by
  classical
  -- The fibre `(twistSumCore k).Fiber x` is its model fibre `κ → ℂ`, by definition of `Fiber`.
  intro (v : κ → ℂ)
  choose s hs using fun l ↦ sectionEval_twistCore_surjective (n := n) (hk l) x (v l)
  refine ⟨∑ l, (twistSumSectionSingle (n := n) k l).hom.app (op ⊤) (s l), ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (Finset.univ_sum_single v)
  rw [← hs l, holomorphicSectionSheaf.sectionEval_apply, holomorphicSectionSheaf.sectionEval_apply]
  exact twistSumSectionSingle_app_apply k l (s l) ⟨x, Opens.mem_top x⟩

/-- *The tangent bundle of $`\mathbb{C}P^{m+1}` along a line is globally generated.* Let {lean}`ℓ'`
be an analytic map $`\mathbb{C}\mathbb{P}^1 \to \mathbb{C}P^{m+1}` sending $`[v]` to $`[f(v)]` for
an injective linear map $`f : \mathbb{C}^2 \to \mathbb{C}^{m+2}`. At every point {lean}`x` of
$`\mathbb{C}\mathbb{P}^1`, every tangent vector of $`\mathbb{C}P^{m+1}` at {lean}`ℓ' x` is the value
at {lean}`x` of a global holomorphic section of the pullback $`\ell'^* T\mathbb{C}P^{m+1}`, which is
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`. -/
theorem sectionEval_pullback_map_tangentSpace_surjective {m : ℕ}
    (f : (Fin 2 → ℂ) →ₗ[ℂ] Fin (m + 2) → ℂ) (hf : Function.Injective f)
    (ℓ' : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); 𝓘(ℂ, Fin (m + 1) → ℂ),
      ℙ ℂ (Fin (m + 2) → ℂ)⟯)
    (hℓ' : ∀ x, ℓ' x = map f hf x) (x : ℙ ℂ (Fin 2 → ℂ)) :
    Function.Surjective (holomorphicSectionSheaf.sectionEval 𝓘(ℂ, Fin 1 → ℂ) (Fin (m + 1) → ℂ)
      ((ℓ' : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin (m + 2) → ℂ)) *ᵖ
        (TangentSpace 𝓘(ℂ, Fin (m + 1) → ℂ))) ⊤ x (Opens.mem_top x)) := by
  obtain ⟨e, he⟩ :=
    exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist f hf ℓ' hℓ'
  refine (holomorphicSectionSheaf.sectionEval_surjective_iff_of_linearEquiv
    (fun x ↦ (e x).toLinearEquiv) he (contMDiff_bundle_symm e he) (Opens.mem_top x)).2
    (sectionEval_twistSumCore_surjective (fun l ↦ ?_) x)
  refine Fin.cases ?_ (fun l ↦ ?_) l
  · rw [lineTwist_zero]
    norm_num
  · rw [lineTwist_succ]
    norm_num

variable {H : Type*} [TopologicalSpace H] {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- *Pullbacks along constant maps are globally generated.* Let {lean}`V` be a vector bundle with
finite-dimensional complex model fibre over a complex manifold {name}`X`, and
$`u : \mathbb{C}\mathbb{P}^n \to X` a holomorphic map with constant value {lean}`c`. At every point
{lean}`x` of $`\mathbb{C}\mathbb{P}^n`, every vector of {lean}`V c` is the value at {lean}`x` of a
global holomorphic section of the pullback $`u^* V`, which is trivial. -/
theorem sectionEval_pullback_surjective_of_forall_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : ModelWithCorners ℂ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    (u : C^ω⟮𝓘(ℂ, Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ); I, X⟯) {c : X} (hu : ∀ x, u x = c)
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Function.Surjective (holomorphicSectionSheaf.sectionEval 𝓘(ℂ, Fin n → ℂ) F
      ((u : ℙ ℂ (Fin (n + 1) → ℂ) → X) *ᵖ V) ⊤ x (Opens.mem_top x)) := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_pullback_twistSumCore_zero_of_forall_eq
    (F := F) (V := V) u hu
  exact (holomorphicSectionSheaf.sectionEval_surjective_iff_of_linearEquiv
    (fun x ↦ (e x).toLinearEquiv) he (contMDiff_bundle_symm e he) (Opens.mem_top x)).2
    (sectionEval_twistSumCore_surjective (fun _ ↦ le_rfl) x)

/-- *The tangent bundle along a constant map is globally generated.* For a holomorphic map
$`u : \mathbb{C}\mathbb{P}^n \to X` with constant value {lean}`c` into a complex manifold with
finite-dimensional model, at every point {lean}`x` of $`\mathbb{C}\mathbb{P}^n` every tangent vector
of {name}`X` at {lean}`c` is the value at {lean}`x` of a global holomorphic section of the pullback
$`u^* TX`. -/
theorem sectionEval_pullback_tangentSpace_surjective_of_forall_eq
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {I : ModelWithCorners ℂ E H} [IsManifold I 1 X]
    (u : C^ω⟮𝓘(ℂ, Fin n → ℂ), ℙ ℂ (Fin (n + 1) → ℂ); I, X⟯) {c : X} (hu : ∀ x, u x = c)
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Function.Surjective (holomorphicSectionSheaf.sectionEval 𝓘(ℂ, Fin n → ℂ) E
      ((u : ℙ ℂ (Fin (n + 1) → ℂ) → X) *ᵖ (TangentSpace I)) ⊤ x (Opens.mem_top x)) :=
  sectionEval_pullback_surjective_of_forall_eq u hu x

end Projectivization
