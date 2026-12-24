/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Tube
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import scripts.DocRoles

set_option doc.verso true

/-!
# Tubes around orbits with a prescribed linear slice

Let a finite-dimensional real Lie group $`G` act smoothly and properly on a manifold $`M`, let $`p`
be a point with stabilizer $`K = G_p`, and let $`Z` be a finite-dimensional representation of $`K`.
A $`K`-equivariant linear map $`L : Z \to T_p M`,

$`L(k \cdot z) = dk_p(L(z))`,

which is injective with range a complement of the orbit tangent space $`\mathfrak{g} \cdot p`, is a
linear model of a slice at $`p`. This file realizes it by an actual slice and the resulting tube.

*The slice.* For any compact Lie group $`K` acting smoothly on $`M` with fixed point $`p`, and
smoothly and linearly on $`Z`, an equivariant linear $`L : Z \to T_p M` is the differential at $`0`
of a smooth $`K`-equivariant map $`\iota : Z \to M` with $`\iota 0 = p`
({name}`TauCeti.exists_equivariant_contMDiff_mfderiv_eq`, in
{module}`TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice`); the stabilizer of a point of a
proper action is such a group. It is $`\iota(z) = e^{-1}(\chi(z) \cdot L(z))`, where $`e` is a
Bochner chart at $`p`, in which $`K` acts linearly by $`k \mapsto dk_p`
({name (scope := "TauCeti.Geometry.Manifold.GroupAction.CompactLinearization")}`TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace`),
and $`\chi` is a smooth $`K`-invariant cutoff equal to $`1` near $`0` that keeps $`\chi z \cdot L z`
inside a ball in the target of $`e`
({name (scope := "TauCeti.Geometry.Manifold.GroupAction.InvariantCutoff")}`TauCeti.exists_invariant_cutoff_smul_mem_ball`).
Unlike $`e^{-1} \circ L`, this map is defined and $`K`-equivariant on the whole of $`Z`, so the
action map $`[g, z] \mapsto g \cdot \iota z` is defined on all of $`G \times_K Z`.

*The tube.* By the slice theorem ({name}`TauCeti.exists_isLinearSlice_of_finiteDimensional`),
$`\iota` restricts to a linear slice on a $`K`-invariant open neighbourhood $`V` of $`0`, which is
the fibre of a tube ({name}`TauCeti.IsLinearSlice.exists_partialDiffeomorph_liftRightTranslation`):
a $`G`-equivariant diffeomorphism $`\Phi : G \times_K V \cong G \cdot \iota(V)`,
$`\Phi [g, z] = g \cdot \iota z`, with $`\Phi [1, 0] = p`. Its differential at $`[1, 0]` is
prescribed by $`L`: for the projection $`q : G \times Z \to G \times_K Z`,

$`d\Phi_{[1, 0]}(dq_{(1, 0)}(\xi, z)) = \xi_M(p) + L(z)`

({forward}`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`). This
is the general formula $`d\Phi_{[1, z_0]}(dq(\xi, v)) = \xi_M(\iota(z_0)) + d\iota_{z_0}(v)` for the
descended action map of any smooth equivariant $`\iota`
({name}`TauCeti.BalancedProduct.mfderiv_liftRightTranslation_mfderiv_quotientMk_one`, in
{module}`TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem`).

So a linear identification of $`T_p M` with the tangent space of a model $`G \times_K Z` at
$`[1, 0]`, which sends the orbit directions $`\xi` to $`\xi_M(p)` and the fibre directions by an
equivariant $`L`, is the differential of a $`G`-equivariant tube. For a Hamiltonian action, the
linear normal form at $`p` is such an identification for the local model
$`G \times_K (\mathfrak{m}^* \times V)`; this tube is the comparison of that model with a
neighbourhood of the orbit through $`p`, matching the symplectic tensor at $`p`.

*Transporting a linear slice.* A linear map $`A : T_p M \to T_q N` which sends each orbit direction
$`\xi_M(p)` to $`\xi_N(q)` carries the orbit tangent space $`\mathfrak{g} \cdot p` onto
$`\mathfrak{g} \cdot q` ({name}`TauCeti.orbitTangent_fundamental_eq_map`), and if $`A` is injective,
$`p` and $`q` have the same isotropy algebra
({name}`TauCeti.isotropy_fundamental_eq_of_apply_fundamental_eq`); both are in
{module}`TauCeti.Geometry.Lie.FundamentalVectorField`. If $`A` is an isomorphism, $`A \circ L` is a
complement of $`\mathfrak{g} \cdot q` whenever $`L` is one of $`\mathfrak{g} \cdot p`
({forward}`TauCeti.isCompl_orbitTangent_range_comp`). If $`A` also intertwines the tangent
representations of $`K`, then so does $`A \circ L`
({forward}`TauCeti.comp_smul_eq_mfderiv_smul_comp`). Thus $`A \circ L` is a linear slice at $`q`,
and the two tubes can be compared on the common model $`G \times_K Z`.

## Main results

* {forward}`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`: the
  tube $`G \times_K V \cong G \cdot \iota(V)` of a proper action with prescribed differential at
  $`[1, 0]`.
* {forward}`TauCeti.isCompl_orbitTangent_range_comp`,
  {forward}`TauCeti.comp_smul_eq_mfderiv_smul_comp`: a linear slice composed with an isomorphism
  matching the orbit directions and the action of $`K` is a linear slice.

## References

* L. Bates, E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J. Math.
  181 (1997), 201–229, §2.
* E. Meinrenken, _Group actions on manifolds_, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and its proof.
-/

public section

open Function Set Manifold MulAction Module Metric
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [DistribMulAction K EZ] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

namespace BalancedProduct

variable [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- *The tube of a proper action with a prescribed linear slice.* Let {lean}`G` act properly on
{lean}`M`, let {lean}`K` be the stabilizer of {lean}`p`, with a Lie group structure, and let
$`L : Z \to T_p M` be an injective linear map from a finite-dimensional representation $`Z` of
{lean}`K`, with range a complement of the orbit tangent space $`\mathfrak{g} \cdot p`, intertwining
the action of {lean}`K` on $`Z` with its tangent representation at {lean}`p`:
$`L(k \cdot z) = dk_p(L(z))`. Then there are

* a smooth {lean}`K`-equivariant slice $`\iota : Z \to M` with $`\iota 0 = p` and differential
  {lean}`L` at $`0`;
* a {lean}`K`-invariant open neighbourhood $`V` of $`0`;
* a partial diffeomorphism $`\Phi` of $`G \times_K Z` into {lean}`M`, the descended action map
  $`[g, z] \mapsto g \cdot \iota z` on the source $`G \times_K V`, with target the open
  {lean}`G`-invariant neighbourhood $`G \cdot \iota(V)` of the orbit $`G \cdot p` and
  {lean}`G`-equivariant inverse,

such that the differential of $`\Phi` at $`[1, 0]` is prescribed by {lean}`L`: for the projection
$`q : G \times Z \to G \times_K Z`, $`d\Phi_{[1, 0]}(dq_{(1, 0)}(\xi, z)) = \xi_M(p) + L(z)`. -/
theorem exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq [CompleteSpace EM]
    [IM.Boundaryless] [ProperSMul G M] {p : M} (hK : (K : Set G) = stabilizer G p)
    (L : EZ →L[ℝ] TangentSpace IM p) (hLinj : Injective L)
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)
      (LinearMap.range L.toLinearMap))
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv IM IM (fun y : M ↦ (k : G) • y) p (L z)) :
    letI := rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
    ∃ (ι : EZ →ₑ[((↑) : K → G)] M) (V : Set EZ)
      (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
        (BalancedProduct K K.RightTranslation EZ) M ∞),
      ContMDiff 𝓘(ℝ, EZ) IM ∞ ι ∧ ι 0 = p ∧ mfderiv 𝓘(ℝ, EZ) IM ι 0 = L ∧
      IsOpen V ∧ (0 : EZ) ∈ V ∧ (∀ k : K, ∀ z ∈ V, k • z ∈ V) ∧
      ⇑Φ = liftRightTranslation ι ∧
      Φ.source = {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} ∧
      Φ.target = {x | ∃ g : G, ∃ z ∈ V, x = g • ι z} ∧
      (∀ g : G, ∀ x ∈ Φ.target, Φ.symm (g • x) = g • Φ.symm x) ∧
      ∀ (ξ : GroupLieAlgebra I G) (z : EZ),
        mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM Φ
            (mk K (K.toRightTranslation 1) 0)
            (mfderiv (I.prod 𝓘(ℝ, EZ)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
              (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × EZ)))
              (K.toRightTranslation 1, 0) (ξ, z)) =
          InfinitesimalAction.fundamental I G IM M ξ p + L z := by
  let _ := rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
  have : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := I) ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hK ▸ ProperSMul.isCompact_stabilizer (G := G) p)
  -- `K` acts smoothly on `M` through the inclusion `K → G`, and fixes `p`.
  have : ContMDiffSMul 𝓘(ℝ, F) IM ∞ K M := MulAction.contMDiffSMul_compHom (f := K.subtype)
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) K)
  have hp (k : K) : k • p = p := by
    have hk : (k : G) ∈ (stabilizer G p : Set G) := hK ▸ k.property
    exact MulAction.mem_stabilizer_iff.1 hk
  obtain ⟨ι, hι, rfl, hιL, hιK⟩ := exists_equivariant_contMDiff_mfderiv_eq 𝓘(ℝ, F) hp L hL
  let ι' : EZ →ₑ[((↑) : K → G)] M := ⟨ι, hιK⟩
  -- `⇑ι'` is `ι` by definition, so the slice data transfer to `ι'` unchanged.
  have hι'L : mfderiv 𝓘(ℝ, EZ) IM ι' 0 = L := hιL
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EZ)) (G := K) (M := EZ) ∞
  -- `ι` restricts to a linear slice on `V`, which is the fibre of the tube `Φ`.
  obtain ⟨V, hV⟩ := exists_isLinearSlice_of_finiteDimensional (I := I) (σ := ι')
    (.of_forall fun z ↦ hι.contMDiffAt) (.of_forall fun z k ↦ hιK k z) hK
    (by rw [hι'L]; exact hLinj) (by rw [hι'L]; exact hLc)
  obtain ⟨Φ, hΦ, hsource, htarget, hsymm⟩ :=
    hV.exists_partialDiffeomorph_liftRightTranslation (F := F)
  refine ⟨ι', V, Φ, hι, rfl, hιL, hV.isOpen, hV.zero_mem, hV.smul_mem, hΦ, hsource, htarget,
    hsymm, fun ξ z ↦ ?_⟩
  rw [hΦ, mfderiv_liftRightTranslation_mfderiv_quotientMk_one (ι := ι') hι 0 ξ z, hι'L]
  -- `ι' 0` is `ι 0` by definition.
  rfl

end BalancedProduct

/-! ### Transporting a linear slice along an isomorphism -/

section Transport

variable [CompleteSpace E] [CompleteSpace EM]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {p : M} {q : N}

omit [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [FiniteDimensional ℝ EZ] [DistribMulAction K EZ]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ] in
/-- If the range of $`L : Z \to T_p M` is a complement of the orbit tangent space
$`\mathfrak{g} \cdot p`, and the linear isomorphism $`A : T_p M \simeq T_q N` sends each orbit
direction $`\xi_M(p)` to $`\xi_N(q)`, then the range of $`A \circ L` is a complement of
$`\mathfrak{g} \cdot q`. -/
theorem isCompl_orbitTangent_range_comp {A : TangentSpace IM p ≃L[ℝ] TangentSpace IN q}
    {L : EZ →L[ℝ] TangentSpace IM p}
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)
      (LinearMap.range L.toLinearMap))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G IM M ξ p) =
      InfinitesimalAction.fundamental I G IN N ξ q) :
    IsCompl ((InfinitesimalAction.fundamental I G IN N).orbitTangent q)
      (LinearMap.range ((A : TangentSpace IM p →L[ℝ] TangentSpace IN q).comp L).toLinearMap) := by
  rw [orbitTangent_fundamental_eq_map (A := A.toContinuousLinearMap) hAG]
  exact LinearMap.range_comp L.toLinearMap A.toLinearEquiv.toLinearMap ▸
    Submodule.isCompl_map A.toLinearEquiv hLc

omit [TopologicalSpace G] [CompleteSpace E] [CompleteSpace EM] [CompleteSpace EN]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [FiniteDimensional ℝ EZ]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ] [IsManifold IM ∞ M] [IsManifold IN ∞ N] in
/-- If $`L : Z \to T_p M` intertwines the action of {lean}`K` on $`Z` with its tangent
representation at {lean}`p`, and the linear map $`A : T_p M \to T_q N` intertwines the tangent
representations of {lean}`K` at {lean}`p` and {lean}`q`, then $`A \circ L` intertwines the action on
$`Z` with the tangent representation at {lean}`q`. -/
theorem comp_smul_eq_mfderiv_smul_comp {A : TangentSpace IM p →L[ℝ] TangentSpace IN q}
    {L : EZ →L[ℝ] TangentSpace IM p}
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv IM IM (fun y : M ↦ (k : G) • y) p (L z))
    (hAK : ∀ (k : K) (v : TangentSpace IM p),
      A (mfderiv IM IM (fun y : M ↦ (k : G) • y) p v) =
        mfderiv IN IN (fun y : N ↦ (k : G) • y) q (A v)) (k : K) (z : EZ) :
    A.comp L (k • z) = mfderiv IN IN (fun y : N ↦ (k : G) • y) q (A.comp L z) :=
  (congrArg A (hL k z)).trans (hAK k (L z))

end Transport

end TauCeti
