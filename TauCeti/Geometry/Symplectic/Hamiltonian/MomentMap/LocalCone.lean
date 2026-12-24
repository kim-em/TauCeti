/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Manifold.Morse.Prod
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import scripts.DocRoles

set_option doc.verso true

/-!
# Local cones of moment maps under translations, equivariant maps, subgroups and products

Let a Lie group $`G` act on a manifold $`M`, and let $`\mu : M \to \mathfrak{g}^*`. The local cone
$`C_x` = {forward_lean (ns := TauCeti)}`localCone I' μ x` at a point $`x` consists of the covectors
$`\nu \in \mathfrak{g}^*` for which some tangent vector $`v` at $`x` satisfies

$`\nu(\xi) = \tfrac{1}{2} \operatorname{Hess}_x(\mu^\xi)(v, v)` for every $`\xi` in the isotropy
algebra $`\mathfrak{g}_x`,

where $`\mu^{\xi}` is the component $`y \mapsto \mu y \xi`. For a moment map of a compact
commutative group, $`\mu` maps the neighbourhoods of $`x` onto the neighbourhoods of $`\mu(x)` in
$`\mu(x) + C_x` ({name}`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone`),
so $`\mu(x) + C_x` is the local convexity cone of Hilgert, Neeb and Plank. This file shows that the
cones are compatible with the standard operations on Hamiltonian actions, as the moment polytopes
are in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Naturality`.

* *Translations.* Adding a constant covector $`c` to $`\mu` does not change any local cone
  ({forward}`TauCeti.localCone_add_const`), since it does not change the Hessians of the components.
* *Equivariant maps.* Let $`\varphi : M \to N` be a $`C^2` map with
  $`\varphi (g \cdot x) = g \cdot \varphi x`, whose differential at $`x` is bijective, such as an
  equivariant symplectomorphism, and let $`\mu` be a moment map on $`N`. Then the local cone of
  $`\mu \circ \varphi` at $`x` is the local cone of $`\mu` at $`\varphi x`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.localCone_comp`). The differential of $`\varphi`
  carries $`\xi_M(x)` to $`\xi_N(\varphi x)`, so $`\mathfrak{g}_x = \mathfrak{g}_{\varphi x}`, and
  at the critical point $`\varphi x` of $`\mu^{\xi}`, $`\xi \in \mathfrak{g}_{\varphi x}`, the
  second-order chain rule gives
  $`\operatorname{Hess}_x(\mu^\xi \circ \varphi)(v, v) = \operatorname{Hess}_{\varphi x}(\mu^\xi)(d\varphi\, v, d\varphi\, v)`.
* *Subgroups.* Let $`K` act on $`M` through a homomorphism $`\varphi : K \to G` that is
  differentiable at the identity, such as the inclusion of a subtorus, so that
  $`x \mapsto \mu x \circ d\varphi` is the restricted moment map. Then the local cone of the
  restriction at $`x` is the image of the local cone of $`\mu` under restriction of covectors
  along $`d\varphi` ({forward}`TauCeti.localCone_comp_groupLieAlgebraMap`). The isotropy
  algebra of $`K` at $`x` is the preimage $`d\varphi^{-1}(\mathfrak{g}_x)`, so
  restricting a covector of $`C_x` gives one of the cone of $`K`.
  Conversely, given a covector $`\nu'` of the cone of $`K` for a tangent vector
  $`v`, a covector $`\nu \in \mathfrak{g}^*` with $`\nu \circ d\varphi = \nu'` and
  $`\nu(\xi) = \tfrac{1}{2} \operatorname{Hess}_x(\mu^\xi)(v, v)` on $`\mathfrak{g}_x` exists
  because these two prescriptions agree wherever both apply, on $`d\varphi^{-1}(\mathfrak{g}_x)`;
  this uses that the Hessian of $`\mu^{\xi}` is linear in $`\xi` and that a linear form vanishing on
  the kernel of a linear map factors through it
  ({name}`LinearMap.range_dualMap_eq_dualAnnihilator_ker`).
* *Products.* Let $`G \times G'` act on $`M \times N` factorwise, with moment map
  $`(x, y) \mapsto (\mu x, \nu y)`, where $`\operatorname{Lie}(G \times G')^*` is identified with
  $`\mathfrak{g}^* \times \mathfrak{g}'^*`. A covector $`\lambda` of
  $`\mathfrak{g} \times \mathfrak{g}'` lies in the local cone at $`(x, y)` exactly when its
  restrictions to $`\mathfrak{g}` and to $`\mathfrak{g}'` lie in the local cones of $`\mu` at $`x`
  and of $`\nu` at $`y` ({forward}`TauCeti.mem_localCone_prod_iff`): the isotropy algebra at
  $`(x, y)` is $`\mathfrak{g}_x \times \mathfrak{g}'_y` and the Hessian of a separated sum is block
  diagonal.

The subgroup and product statements only use that the components of the maps are $`C^2` (and, for
subgroups, that $`\mathfrak{g}` is finite-dimensional, which the extension of covectors needs), not
that they are moment maps. Neither compactness nor commutativity of the groups is assumed.

## Main results

* {forward}`TauCeti.localCone_add_const`: local cones are invariant under translation of the map.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.localCone_comp`: local cones are natural under
  equivariant maps with bijective differential.
* {forward}`TauCeti.localCone_comp_groupLieAlgebraMap`: the local cone of the restriction of $`\mu`
  along a homomorphism is the restriction of the local cone of $`\mu`.
* {forward}`TauCeti.mem_localCone_prod_iff`: the local cone of a product action is the product of
  the local cones.

## References

* J. Hilgert, K.-H. Neeb and W. Plank, _Symplectic convexity theorems and coadjoint orbits_,
  Compositio Math. 94 (1994), 129–180, Theorem 4.1 (the local cones of a moment map).
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-! ### Translations -/

/-- *Local cones are invariant under translation.* Adding a constant covector {lean}`c` to {lean}`μ`
does not change its local cones, since it does not change the Hessians of its components. -/
@[simp]
theorem localCone_add_const (μ : M → Module.Dual ℝ (GroupLieAlgebra I G))
    (c : Module.Dual ℝ (GroupLieAlgebra I G)) (x : M) :
    localCone I' (fun y ↦ μ y + c) x = localCone I' μ x := by
  ext ν
  simp only [mem_localCone_iff, LinearMap.add_apply, criticalHessian_add_const]

/-! ### Equivariant maps -/

section Equivariant

variable [I'.Boundaryless]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ F HN} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] [MulAction G N] [ContMDiffSMul I J ∞ G N]

/-- *Local cones under equivariant maps.* Let {lean}`μ` be a moment map of the action of {lean}`G`
on {lean}`N` for a two-form {lean}`σ`, and let $`\varphi : M \to N` be $`C^2` at {lean}`x`, with
$`\varphi (g \cdot x) = g \cdot \varphi x` for every $`g` and bijective differential at {lean}`x`,
such as an equivariant symplectomorphism. Then the local cone of $`\mu \circ \varphi` at {lean}`x`
is the local cone of {lean}`μ` at {lean}`φ x`. No nondegeneracy of {lean}`σ` is needed. -/
theorem SmoothTwoForm.IsMomentMap.localCone_comp {σ : SmoothTwoForm J N}
    {μ : N → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J N) μ) {φ : M → N} {x : M}
    (hφ : ContMDiffAt I' J 2 φ x) (hφx : ∀ g : G, φ (g • x) = g • φ x)
    (hdφ : Bijective (mfderiv I' J φ x)) :
    localCone I' (fun y ↦ μ (φ y)) x = localCone J μ (φ x) := by
  have hiso := isotropy_fundamental_eq_of_map_smul (I := I) (hφ.mdifferentiableAt two_ne_zero)
    hφx hdφ.1
  -- At the critical point `φ x` of `μ^ξ`, `ξ ∈ 𝔤_{φ x}`, the second-order chain rule applies.
  have hH (ξ) (hξ : ξ ∈ (InfinitesimalAction.fundamental I G J N).isotropy (φ x))
      (v : TangentSpace I' x) :
      criticalHessian I' (fun y ↦ μ (φ y) ξ) x v v =
        criticalHessian J (fun z ↦ μ z ξ) (φ x) (mfderiv I' J φ x v) (mfderiv I' J φ x v) :=
    criticalHessian_comp_apply (f := fun z ↦ μ z ξ) rfl
      ((h.contMDiff ξ).contMDiffAt.of_le ENat.LEInfty.out) hφ
      (h.mem_criticalPoints_of_eq_zero ((InfinitesimalAction.mem_isotropy_iff _ _).1 hξ)) v v
  ext ν
  simp only [mem_localCone_iff, hiso]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨mfderiv I' J φ x v, fun ξ hξ ↦ (hv ξ hξ).trans (by rw [hH ξ hξ v])⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := hdφ.2 w
    exact ⟨v, fun ξ hξ ↦ (hw ξ hξ).trans (by rw [hH ξ hξ v])⟩

end Equivariant

/-! ### Restriction to subgroups -/

section Homomorphism

variable [I'.Boundaryless] {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK} {K : Type*}
  [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J (minSmoothness ℝ 3) K]
  [MulAction K M] [ContMDiffSMul J I' ∞ K M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {x : M}

/-- Half the Hessians at {lean}`x` of the components $`\mu^{\xi}` on a tangent vector {lean}`v`, as
a linear form in $`\xi`: the values that the covectors of the local cone take on the isotropy
algebra. -/
private noncomputable def halfHessianForm
    (hμ : ∀ ξ, ContMDiffAt I' 𝓘(ℝ) 2 (fun y ↦ μ y ξ) x) (v : TangentSpace I' x) :
    GroupLieAlgebra I G →ₗ[ℝ] ℝ where
  toFun ξ := criticalHessian I' (fun y ↦ μ y ξ) x v v / 2
  map_add' ξ η := by
    have hfun : (fun y ↦ μ y (ξ + η)) = (fun y ↦ μ y ξ) + fun y ↦ μ y η :=
      funext fun y ↦ map_add (μ y) ξ η
    rw [hfun, criticalHessian_add (hμ ξ).contDiffAt_comp_extChartAt_symm
      (hμ η).contDiffAt_comp_extChartAt_symm]
    -- A sum of bilinear maps is evaluated pointwise.
    exact add_div _ _ _
  map_smul' c ξ := by
    have hfun : (fun y ↦ μ y (c • ξ)) = c • fun y ↦ μ y ξ :=
      funext fun y ↦ map_smul (μ y) c ξ
    rw [hfun, criticalHessian_const_smul]
    -- A multiple of a bilinear map is evaluated pointwise.
    exact mul_div_assoc _ _ _

/-- *Local cones of restricted moment maps.* Let {lean}`K` act on {lean}`M` through a homomorphism
{lean}`φ : K →* G` that is differentiable at the identity, $`k \cdot y = \varphi k \cdot y`, and let
$`d\varphi` be its differential at the identity, so that $`y \mapsto \mu y \circ d\varphi` is the
restriction of {lean}`μ` to {lean}`K`, for instance to a subtorus. If $`\mathfrak{g}` is
finite-dimensional and the components of {lean}`μ` are $`C^2` at {lean}`x`, as those of a moment map
are, then the local cone of the restriction at {lean}`x` is the image of the local cone of {lean}`μ`
at {lean}`x` under restriction of covectors along $`d\varphi`. -/
theorem localCone_comp_groupLieAlgebraMap [FiniteDimensional ℝ E]
    (hμ : ∀ ξ, ContMDiffAt I' 𝓘(ℝ) 2 (fun y ↦ μ y ξ) x) (φ : K →* G)
    (hφ : MDifferentiableAt J I φ 1) (hsmul : ∀ (k : K) (y : M), k • y = φ k • y) :
    localCone I' (fun y ↦ (μ y).comp (φ.groupLieAlgebraMap J I).toLinearMap) x =
      (fun ν : StrongDual ℝ E ↦ (ν.comp (φ.groupLieAlgebraMap J I) : StrongDual ℝ F)) ''
        localCone I' μ x := by
  set L := φ.groupLieAlgebraMap J I
  set S := ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule
  have hiso (η : GroupLieAlgebra J K) :
      η ∈ (InfinitesimalAction.fundamental J K I' M).isotropy x ↔ L η ∈ S :=
    (φ.groupLieAlgebraMap_mem_isotropy_fundamental_iff hφ hsmul).symm
  ext ν'
  simp only [mem_image, mem_localCone_iff]
  constructor
  · rintro ⟨v, hv⟩
    -- The linear map `(η, s) ↦ dφ η - s` from `𝔨 × 𝔤_x` to `𝔤`, and the linear form
    -- `(η, s) ↦ ν' η - ½ Hess_x(μ^s)(v, v)`, which vanishes on its kernel.
    let Φ : (GroupLieAlgebra J K × S) →ₗ[ℝ] GroupLieAlgebra I G :=
      L.toLinearMap.coprod (-S.subtype)
    let ψ : Module.Dual ℝ (GroupLieAlgebra J K × S) :=
      ν'.toLinearMap.coprod (-(halfHessianForm hμ v).domRestrict S)
    have hΦ (η : GroupLieAlgebra J K) (s : S) : Φ (η, s) = L η - s := by
      simp [Φ, sub_eq_add_neg]
    -- `ψ` evaluates by definition of `LinearMap.coprod`, `LinearMap.domRestrict` and
    -- `halfHessianForm`.
    have hψ' (η : GroupLieAlgebra J K) (s : S) :
        ψ (η, s) = ν' η + -(criticalHessian I' (fun y ↦ μ y s) x v v / 2) :=
      rfl
    have hψ : ψ ∈ (LinearMap.ker Φ).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      rintro ⟨η, s⟩ hηs
      rw [LinearMap.mem_ker, hΦ, sub_eq_zero] at hηs
      rw [hψ', hv η ((hiso η).2 (hηs ▸ s.property)), ← hηs]
      -- The component of `μ ∘ dφ` at `η` is the component of `μ` at `dφ η`.
      exact add_neg_cancel _
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hψ
    obtain ⟨ν₀, hν₀⟩ := hψ
    have hν₀L (η : GroupLieAlgebra J K) : ν₀ (L η) = ν' η := by
      have h := congr($hν₀ (η, 0))
      simpa [hΦ, hψ'] using h
    have hν₀S (s : S) : ν₀ s = criticalHessian I' (fun y ↦ μ y s) x v v / 2 := by
      have h := congr($hν₀ (0, s))
      -- `map_zero` is stated at the type `F` of `ν'`, so it is given the zero of `Lie(K)` here.
      simpa [hΦ, hψ', show ν' (0 : GroupLieAlgebra J K) = 0 from map_zero ν'] using h
    exact ⟨LinearMap.toContinuousLinearMap ν₀, ⟨v, fun ξ hξ ↦ hν₀S ⟨ξ, hξ⟩⟩,
      ContinuousLinearMap.ext hν₀L⟩
  · rintro ⟨ν, ⟨v, hv⟩, rfl⟩
    exact ⟨v, fun η hη ↦ hv (L η) ((hiso η).1 hη)⟩

end Homomorphism

/-! ### Products -/

section Prod

variable [I'.Boundaryless]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {G' : Type*} [TopologicalSpace G']
  [ChartedSpace H₂ G'] [Group G'] [LieGroup I₂ (minSmoothness ℝ 3) G']
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [MulAction G' N]
  [ContMDiffSMul I₂ J ∞ G' N] [MulAction (G × G') (M × N)]
  [ContMDiffSMul (I.prod I₂) (I'.prod J) ∞ (G × G') (M × N)]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {ν : N → Module.Dual ℝ (GroupLieAlgebra I₂ G')}

/-- *Local cones of products.* Let $`G \times G'` act on $`M \times N` factorwise,
$`(g, g') \cdot (x, y) = (g \cdot x, g' \cdot y)`, with the map $`(x, y) \mapsto (\mu x, \nu y)`,
where the dual of the Lie algebra of $`G \times G'` is identified with
$`\mathfrak{g}^* \times \mathfrak{g}'^*` by
{name}`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`. If the components of {lean}`μ` are $`C^2`
at {lean}`x` and those of {lean}`ν` at {lean}`y`, as those of moment maps are, then a covector
{lean}`l` of $`\operatorname{Lie}(G \times G')` lies in the local cone at $`(x, y)` exactly when its
restrictions to $`\mathfrak{g}` and to $`\mathfrak{g}'`, along the differentials of the inclusions
of the factors, lie in the local cones of {lean}`μ` at {lean}`x` and of {lean}`ν` at {lean}`y`. -/
theorem mem_localCone_prod_iff
    (hsmul : ∀ (g : G × G') (p : M × N), g • p = (g.1 • p.1, g.2 • p.2)) {x : M} {y : N}
    (hμ : ∀ ξ, ContMDiffAt I' 𝓘(ℝ) 2 (fun z ↦ μ z ξ) x)
    (hν : ∀ ξ, ContMDiffAt J 𝓘(ℝ) 2 (fun z ↦ ν z ξ) y) {l : StrongDual ℝ (E × E₂)} :
    l ∈ localCone (I'.prod J)
        (fun p ↦ Lie.groupLieAlgebraDualProdDualEquivDual ℝ I G I₂ G' (μ p.1, ν p.2)) (x, y) ↔
      (l.comp ((MonoidHom.inl G G').groupLieAlgebraMap I (I.prod I₂)) : StrongDual ℝ E) ∈
          localCone I' μ x ∧
        (l.comp ((MonoidHom.inr G G').groupLieAlgebraMap I₂ (I.prod I₂)) : StrongDual ℝ E₂) ∈
          localCone J ν y := by
  set dfst := (MonoidHom.fst G G').groupLieAlgebraMap (I.prod I₂) I
  set dsnd := (MonoidHom.snd G G').groupLieAlgebraMap (I.prod I₂) I₂
  set dinl := (MonoidHom.inl G G').groupLieAlgebraMap I (I.prod I₂)
  set dinr := (MonoidHom.inr G G').groupLieAlgebraMap I₂ (I.prod I₂)
  -- The isotropy algebra at `(x, y)` is `𝔤_x × 𝔤'_y`.
  have hiso (ξ : GroupLieAlgebra (I.prod I₂) (G × G')) :
      ξ ∈ (InfinitesimalAction.fundamental (I.prod I₂) (G × G') (I'.prod J) (M × N)).isotropy
          (x, y) ↔
        dfst ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ∧
          dsnd ξ ∈ (InfinitesimalAction.fundamental I₂ G' J N).isotropy y :=
    mem_isotropy_fundamental_prod_iff (MonoidHom.fst G G') (MonoidHom.snd G G')
      mdifferentiableAt_fst mdifferentiableAt_snd hsmul
  -- The Hessian of the component of `ξ` is block diagonal.
  have hH (ξ : GroupLieAlgebra (I.prod I₂) (G × G')) (v : TangentSpace I' x)
      (w : TangentSpace J y) :
      criticalHessian (I'.prod J)
          (fun p ↦ Lie.groupLieAlgebraDualProdDualEquivDual ℝ I G I₂ G' (μ p.1, ν p.2) ξ) (x, y)
          (v, w) (v, w) =
        criticalHessian I' (fun z ↦ μ z (dfst ξ)) x v v +
          criticalHessian J (fun z ↦ ν z (dsnd ξ)) y w w := by
    have hfun : (fun p : M × N ↦
        Lie.groupLieAlgebraDualProdDualEquivDual ℝ I G I₂ G' (μ p.1, ν p.2) ξ) =
          (fun z ↦ μ z (dfst ξ)) ∘ Prod.fst + (fun z ↦ ν z (dsnd ξ)) ∘ Prod.snd :=
      funext fun p ↦ Lie.groupLieAlgebraDualProdDualEquivDual_apply _ _
    rw [hfun]
    exact criticalHessian_comp_fst_add_comp_snd_apply (hμ _).contDiffAt_comp_extChartAt_symm
      (hν _).contDiffAt_comp_extChartAt_symm (v, w) (v, w)
  simp only [mem_localCone_iff]
  constructor
  · -- Typing the components as tangent vectors lets `simp` evaluate the zero Hessian on them.
    rintro ⟨⟨(v : TangentSpace I' x), (w : TangentSpace J y)⟩, hu⟩
    refine ⟨⟨v, fun ξ hξ ↦ ?_⟩, ⟨w, fun ξ hξ ↦ ?_⟩⟩
    · have hmem : dinl ξ ∈ _ := (hiso _).2 ⟨by simpa [dfst, dinl] using hξ, by simp [dsnd, dinl]⟩
      -- The component of `dinl ξ` on `𝔤'` is zero, so its Hessian is the zero form.
      exact (hu _ hmem).trans (by rw [hH]; simp [dfst, dsnd, dinl])
    · have hmem : dinr ξ ∈ _ := (hiso _).2 ⟨by simp [dfst, dinr], by simpa [dsnd, dinr] using hξ⟩
      -- As above, with the roles of the two factors exchanged.
      exact (hu _ hmem).trans (by rw [hH]; simp [dfst, dsnd, dinr])
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨(v, w), fun ξ hξ ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := (hiso ξ).1 hξ
    have hξ : dinl (dfst ξ) + dinr (dsnd ξ) = ξ := by
      simp [dinl, dfst, dinr, dsnd]
    -- `hv` and `hw` evaluate `l` on the images of the two factors.
    have hv' : l (dinl (dfst ξ)) = _ := hv _ h₁
    have hw' : l (dinr (dsnd ξ)) = _ := hw _ h₂
    -- `l` is typed on `E × E₂` and `ξ` on the Lie algebra, so `rw [map_add]` fails its motive
    -- check; the additivity step is stated by unification instead.
    have hsplit : l ξ = l (dinl (dfst ξ)) + l (dinr (dsnd ξ)) :=
      (congrArg l hξ).symm.trans (map_add l _ _)
    rw [hsplit, hv', hw', hH, add_div]

end Prod

end TauCeti
