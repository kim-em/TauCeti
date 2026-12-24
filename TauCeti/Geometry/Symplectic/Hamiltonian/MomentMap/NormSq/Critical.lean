/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Isotropy
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Index
import TauCeti.LinearAlgebra.Dual.PosDef
import scripts.DocRoles

set_option doc.verso true

/-!
# The critical values of the norm square of a torus moment map are finite

Let a compact commutative Lie group $`G`, such as a torus, act smoothly on a compact
finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving $`\sigma`, with
moment map $`\mu : M \to \mathfrak{g}^*`, and let $`K : \mathfrak{g}^* \to \mathfrak{g}` be
symmetric and positive definite, $`\langle\nu, K \nu\rangle > 0` for $`\nu \ne 0`, such as the
inverse of an inner product on $`\mathfrak{g}`. This file proves Kirwan's finiteness theorem for the
norm square $`f = \|\mu\|^2 = \langle\mu, K \mu\rangle` ({name}`TauCeti.momentNormSq`): the moment
map takes only finitely many values on the critical set of $`f`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq`), so $`f` has
finitely many critical values
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_momentNormSq_criticalPoints`). The values
$`\lambda = \mu(x) \in \mathfrak{g}^*` of $`\mu` at critical points $`x` index the critical sets
$`C_{\lambda} = \mu^{-1}(\lambda) \cap \operatorname{Crit}(f)` and the strata of the norm-square
stratification.

## Isotropy algebras near a point

The first ingredient is the upper semicontinuity of isotropy algebras: every point $`x` has a
neighbourhood whose points $`y` have isotropy algebras $`\mathfrak{g}_y` contained in
$`\mathfrak{g}_x` ({name}`TauCeti.SmoothTwoForm.IsMomentMap.eventually_isotropy_le`). It is read in
the weight chart of the stabilizer $`G_x` at $`x`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`), with coordinates
$`z \in \mathbb{C}^n` and weights $`\beta_k`, in which $`\mu = \mu(x) + \mu_{\beta}(z)` on
$`\mathfrak{g}_x`.

## Finiteness

Now let $`y` near $`x` be critical for $`f`. Since $`\sigma` is nondegenerate,
$`K \mu(y) \in \mathfrak{g}` lies in $`\mathfrak{g}_y`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.mem_criticalPoints_momentNormSq_iff`), and so in
$`\mathfrak{g}_x`. For $`\eta \in \mathfrak{g}_y \subseteq \mathfrak{g}_x` the component
$`\mu^{\eta} = \mu^{\eta}(x) + \mu_{\beta}^{\eta}` is critical at $`y`, which in the weight model
says $`\beta_k(\eta) = 0` for every coordinate $`k` with $`z_k \ne 0`
({name}`TauCeti.weightGenerator`). Writing $`S` for the set of these coordinates and
$`L_S \subseteq \mathfrak{g}_x` for the common kernel of the $`\beta_k`, $`k \in S`, this gives
$`K \mu(y) \in L_S`, and $`\mu_{\beta}^{\eta}(z) = 0` for $`\eta \in L_S`, so $`\mu(y) = \mu(x)` on
$`L_S`. A covector $`\nu` with $`K \nu \in L_S` is determined by its restriction to $`L_S`: if
$`\nu` and $`\nu'` are two such, with equal restrictions, then $`d = \nu - \nu'` has
$`\langle d, K d\rangle = 0`. So $`\mu(y)` is determined by the set $`S` of coordinates, which takes
finitely many values. This gives finiteness of $`\mu(\operatorname{Crit}(f))` near each point, and
compactness of $`M` concludes.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_mem_nhds_finite_image_criticalPoints_momentNormSq)}`exists_mem_nhds_finite_image_criticalPoints_momentNormSq`:
  near every point, $`\mu` takes finitely many values on the critical set of $`\|\mu\|^2`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq)}`finite_image_criticalPoints_momentNormSq`:
  on a compact manifold, $`\mu` takes finitely many values on the critical set of $`\|\mu\|^2`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_norm_apply_sq)}`finite_image_criticalPoints_norm_apply_sq`:
  the same for $`\|T \circ \mu\|^2`, where $`T : \mathfrak{g}^* \to V` is an injective linear map
  into a real inner product space.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.finite_image_momentNormSq_criticalPoints)}`finite_image_momentNormSq_criticalPoints`:
  on a compact manifold, $`\|\mu\|^2` has finitely many critical values.

## References

* F. C. Kirwan, _Cohomology of Quotients in Symplectic and Algebraic Geometry_, Mathematical Notes
  31, Princeton University Press, 1984, Sections 3 and 4 (the critical sets, written $`C_{\beta}`
  there and $`C_{\lambda}` here, indexed by finitely many values).
* E. Lerman, _Gradient flow of the norm squared of a moment map_, L'Enseignement
  Mathématique 51 (2005), 117–127.
-/

public section

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The critical values of the norm square -/

variable [CompactSpace G] [T2Space G] [T2Space M]
  {K : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

/-- *Near a point, {lean}`μ` takes finitely many values on the critical set of $`\|\mu\|^2`.* For a
compact commutative Lie group acting on a symplectic manifold with moment map {lean}`μ`, and a
symmetric positive definite $`K : \mathfrak{g}^* \to \mathfrak{g}`, every point has a neighbourhood
on whose critical points of the norm square $`\|\mu\|^2 = \langle\mu, K \mu\rangle` the moment map
takes only finitely many values. -/
theorem exists_mem_nhds_finite_image_criticalPoints_momentNormSq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) (x : M) :
    ∃ U ∈ 𝓝 x, (μ '' (criticalPoints I' (momentNormSq μ K) ∩ U)).Finite := by
  classical
  obtain ⟨n, F, β, -, chart, hiso, -, hx, -, -, -, hμ, -, -⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  -- `L S ⊆ F` is the common kernel of the weights `βₖ`, `k ∈ S`.
  set L : Finset (Fin n) → Submodule ℝ E := fun S ↦
    (⨅ k ∈ S, LinearMap.ker (β k : F →ₗ[ℝ] ℝ)).map F.subtype
  refine ⟨chart.source ∩ {y | (InfinitesimalAction.fundamental I G I' M).isotropy y ≤
    (InfinitesimalAction.fundamental I G I' M).isotropy x},
    inter_mem (chart.open_source.mem_nhds hx) (h.eventually_isotropy_le hσ hG x),
    (finite_iUnion fun S ↦ (?_ : Set.Subsingleton
      {ν : Module.Dual ℝ (GroupLieAlgebra I G) | K ν ∈ L S ∧ ∀ ξ ∈ L S, ν ξ = μ x ξ}).finite).subset
      ?_⟩
  · -- A covector `ν` with `K ν ∈ L S` is determined by its restriction to `L S`.
    rintro ν ⟨hν, hνx⟩ ν' ⟨hν', hν'x⟩
    exact K.injOn_comp_setOf_apply_mem_range (Φ := (L S).subtype) hKpos ⟨⟨_, hν⟩, rfl⟩
      ⟨⟨_, hν'⟩, rfl⟩ (LinearMap.ext fun ξ ↦ (hνx ξ ξ.property).trans (hν'x ξ ξ.property).symm)
  · rintro _ ⟨y, ⟨hyc, hys, hyiso⟩, rfl⟩
    -- `S` is the set of nonzero coordinates of `chart y`.
    refine mem_iUnion.2 ⟨Finset.univ.filter fun k ↦ (chart y).1 k ≠ 0 ∨ (chart y).2 k ≠ 0, ?_, ?_⟩
    · -- `K (μ y)` lies in `𝔤_y ⊆ 𝔤_x = F`, and its weights vanish on the coordinates in `S`.
      have hKy : K (μ y) ∈ (InfinitesimalAction.fundamental I G I' M).isotropy y :=
        (InfinitesimalAction.mem_isotropy_iff _ _).2
          ((h.mem_criticalPoints_momentNormSq_iff hK
            (hσ.isNondegenerate.nondegenerate_bilinFormAt y)).1 hyc)
      have hF : K (μ y) ∈ F := (hiso _).1 (hyiso hKy)
      -- The component `μ^(K μ(y))` is critical at `y`, so its weight generator vanishes there.
      have hgen := (mem_criticalPoints_iff_weightGenerator_eq_zero (f := fun y' ↦ μ y' (K (μ y)))
        (fun y' hy' ↦ hμ y' hy' ⟨_, hF⟩) hys).1
          (h.mem_criticalPoints_of_eq_zero ((InfinitesimalAction.mem_isotropy_iff _ _).1 hKy))
      refine Submodule.mem_map_of_mem (f := F.subtype) (p := ⨅ k ∈ _, _) (r := ⟨_, hF⟩) ?_
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun k hk ↦ (weightGenerator_apply_eq_zero_iff _ _).1 hgen k (by simpa using hk)
    · -- On `L S` the weight model term vanishes, so `μ y = μ x` there.
      intro ξ hξ
      obtain ⟨η, hη, rfl⟩ := Submodule.mem_map.1 hξ
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_filter, Finset.mem_univ,
        true_and] at hη
      rw [Submodule.subtype_apply, hμ y hys η, add_eq_left, weightMomentMap_apply,
        Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
      by_cases hk : (chart y).1 k ≠ 0 ∨ (chart y).2 k ≠ 0
      · exact mul_eq_zero_of_left (hη k hk) _
      · simp only [not_or, not_not] at hk
        simp [hk.1, hk.2]

/-- *Kirwan's critical values are finite.* Let a compact commutative Lie group {lean}`G`, such as a
torus, act smoothly on a compact finite-dimensional symplectic manifold $`(M, \sigma)` without
boundary, preserving {lean}`σ`, with moment map {lean}`μ`, and let
$`K : \mathfrak{g}^* \to \mathfrak{g}` be symmetric and positive definite. Then {lean}`μ` takes only
finitely many values on the critical set of the norm square $`\|\mu\|^2 = \langle\mu, K \mu\rangle`.
-/
theorem finite_image_criticalPoints_momentNormSq [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) :
    (μ '' criticalPoints I' (momentNormSq μ K)).Finite := by
  choose U hU hfin using h.exists_mem_nhds_finite_image_criticalPoints_momentNormSq hσ hG hK hKpos
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine (t.finite_toSet.biUnion fun x _ ↦ hfin x).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (by rw [ht]; trivial : y ∈ ⋃ x ∈ t, U x)
  exact mem_biUnion hxt ⟨y, ⟨hy, hyx⟩, rfl⟩

/-- *Kirwan's index set is finite.* Let a compact commutative Lie group act smoothly on a compact
symplectic manifold without boundary, preserving the symplectic form, with moment map {lean}`μ`, and
let $`T : \mathfrak{g}^* \to V` be an injective linear map into a real inner product space. Then
{lean}`μ` takes only finitely many values on the critical set of $`\|T \circ \mu\|^2`. -/
theorem finite_image_criticalPoints_norm_apply_sq [CompactSpace M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V) (hT : Function.Injective T) :
    (μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)).Finite := by
  -- The map `K : 𝔤* → 𝔤` with `ν' (K ν) = ⟪T ν', T ν⟫` is symmetric and positive definite, and
  -- `⟨μ, K μ⟩ = ‖T ∘ μ‖²`.
  set K : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G :=
    (Module.evalEquiv ℝ _).symm.toLinearMap ∘ₗ ((innerₗ V).compl₁₂ T T).flip
  have hK (ν ν' : Module.Dual ℝ (GroupLieAlgebra I G)) : ν' (K ν) = inner ℝ (T ν') (T ν) := by
    simp [K]
  have hf : momentNormSq μ K = fun y ↦ ‖T (μ y)‖ ^ 2 := by
    ext y
    rw [momentNormSq_apply, hK, real_inner_self_eq_norm_sq]
  rw [← hf]
  refine h.finite_image_criticalPoints_momentNormSq hσ hG
    (fun ν ν' ↦ by rw [hK, hK, real_inner_comm]) fun ν hν ↦ ?_
  rw [hK, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 ((map_ne_zero_iff T hT).2 hν)) 2

/-- *The norm square of a torus moment map has finitely many critical values.* Under the hypotheses
of {name}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq`, the function
$`\|\mu\|^2 = \langle\mu, K \mu\rangle` takes only finitely many values on its critical set. -/
theorem finite_image_momentNormSq_criticalPoints [CompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Module.Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) :
    (momentNormSq μ K '' criticalPoints I' (momentNormSq μ K)).Finite := by
  refine ((h.finite_image_criticalPoints_momentNormSq hσ hG hK hKpos).image
    fun ν ↦ ν (K ν)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨μ y, ⟨y, hy, rfl⟩, (momentNormSq_apply μ K y).symm⟩

end TauCeti.SmoothTwoForm.IsMomentMap
