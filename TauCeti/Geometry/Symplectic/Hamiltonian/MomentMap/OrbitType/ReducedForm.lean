/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
public import TauCeti.Geometry.Symplectic.Manifold.Descent

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Level
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced symplectic form on an orbit-type stratum

Let a Lie group $`G` act smoothly on a manifold $`M` with a symplectic form $`\sigma` and a moment
map $`\mu : M \to \mathfrak{g}^*`, and let $`K` be a compact subgroup of $`G` preserving $`\sigma`.
At a singular value $`c` the level $`\mu^{-1}(c)` is not a manifold, and neither is the singular
reduced space $`\mu^{-1}(c) / G_c`. Following Lerman–Sjamaar and Bates–Lerman, it is stratified by
orbit types: the points of the level with stabilizer $`K` (and fixed tangent spaces of a given
dimension) form a smooth piece $`\mu^{-1}(c) \cap M_K` with tangent spaces $`\ker d\mu \cap (T M)^K`
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq)}`exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). The group
$`N_{G_c}(K) = N_G(K) \cap G_c` acts on that piece
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Normalizer")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitTypeLevelSubMulAction`,
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Normalizer`), and
the stratum of type $`K` of the reduced space is its quotient by $`N_{G_c}(K) / K`. This file proves
that the form $`j^* \sigma` on such a piece descends to a unique symplectic form on any quotient
$`p : N \to Q` whose vertical directions are the null directions below; it does not construct the
quotient itself.

*The reduced form.* As for the regular reduced space
({name}`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback`), the
descent is proved for *stratum data* supplied as maps:

* a manifold $`N` with a smooth map $`j : N \to M` whose values all have stabilizer $`K`, along
  which the cocycle of $`\mu` vanishes, and whose tangent images are $`\ker d\mu \cap (T M)^K`;
* a surjective smooth submersion $`p : N \to Q` whose vertical tangent vectors are exactly those
  sent by $`dj` into $`\mathfrak{g}_c \cdot x \cap (T_x M)^K`, $`x = j(z)`, $`c = \mu x`;
* an action of some $`L` on $`N` by smooth maps over $`p`, transitive on the fibres of $`p` and
  preserving $`j^* \sigma`.

The null directions of $`j^* \sigma` are the vectors sent into
$`\mathfrak{g}_c \cdot x \cap (T_x M)^K`
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace)}`ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`), so they are the vertical vectors of
$`p`, and $`j^* \sigma` descends to a unique symplectic form $`\omega_K` on $`Q` with
$`p^* \omega_K = j^* \sigma`
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace)}`IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`).
For a coadjoint-equivariant moment map of an action by symplectomorphisms, the cocycle vanishes,
$`L` may act through any map $`\varphi : L \to G` compatible with $`j`, and the vertical directions
are the orbit directions $`(\mathfrak{g}_c \cap \mathfrak{g}^K) \cdot x` of the part of
$`\mathfrak{g}_c` fixed by the adjoint action of $`K`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace)}`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`).
These are the orbit directions at $`x` of $`N_{G_c}(K)`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Normalizer")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_ker_differential_inf_invariants_inf_orthogonal_iff`).

Unless stated otherwise, the names above are in the namespace {name}`TauCeti.SmoothTwoForm`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace)}`IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`:
  the reduced symplectic form on a stratum, for stratum data of a moment map.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace)}`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`:
  the reduced symplectic form on a stratum of a group-level moment map.

## References

* E. Lerman and R. Sjamaar, _Stratified symplectic spaces and reduction_, Ann. of Math. (2) 134
  (1991), 375–422, Theorem 2.1.
* L. Bates and E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J.
  Math. 181 (1997), 201–229, Corollary 12 and Theorem 15.
-/

public section

noncomputable section

open Function Manifold MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {F H'' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'']
  {J : ModelWithCorners ℝ F H''} [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold J ∞ N]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold JQ ∞ Q]
  {j : N → M} {p : N → Q}

/-! ### The reduced form on a stratum -/

namespace SmoothTwoForm.IsMomentMap

/-- *The reduced symplectic form on an orbit-type stratum.* Let {lean}`σ` be a symplectic form on
{lean}`M` with a moment map {lean}`μ` of the action of {lean}`G`, and let {lean}`K` be a compact
subgroup of {lean}`G` preserving {lean}`σ`. Let $`j : N \to M` be a smooth map whose values have
stabilizer {lean}`K`, along which the cocycle of {lean}`μ` vanishes, and whose tangent images are
$`\ker d\mu \cap (T M)^K`, such as the inclusion of an orbit-type piece of a level. Let
$`p : N \to Q` be a surjective smooth submersion out of a boundaryless manifold whose vertical
tangent vectors at $`z` are exactly those sent by $`dj` into
$`\mathfrak{g}_c \cdot x \cap (T_x M)^K`, where $`x = j(z)` and $`c = \mu x`. If {lean}`L` acts on
{lean}`N` by smooth maps over {lean}`p`, transitively on the fibres of {lean}`p` and preserving
$`j^* \sigma`, then there is a unique symplectic form $`\omega_K` on {lean}`Q` with
$`p^* \omega_K = j^* \sigma`. -/
theorem existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
    [J.Boundaryless] {L : Type*} [SMul L N]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    (hj : ContMDiff J I' ∞ j) (hK : ∀ z, stabilizer G (j z) = K)
    (hc : ∀ z, σ.momentCocycle (InfinitesimalAction.fundamental I G I' M) μ (j z) = 0)
    (hrange : ∀ z, LinearMap.range (mfderiv J I' j z).toLinearMap =
      LinearMap.ker (h.differential (j z)) ⊓ fixedTangentSubspace I' K (j z))
    (hp : IsSubmersion J JQ ∞ p) (hsurj : Surjective p)
    (hker : ∀ z, (mfderiv J JQ p z).ker =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) (μ (j z))).toSubmodule.map
          ((InfinitesimalAction.fundamental I G I' M).eval (j z)) ⊓
        fixedTangentSubspace I' K (j z)).comap (mfderiv J I' j z).toLinearMap)
    (hL : ∀ l : L, ContMDiff J J ∞ fun z : N ↦ l • z) (hpL : ∀ (l : L) z, p (l • z) = p z)
    (hfib : ∀ z z', p z = p z' → ∃ l : L, l • z = z')
    (hinv : ∀ l : L, SmoothForm.mpullback (fun z : N ↦ l • z) (hL l)
      (SmoothForm.mpullback j hj σ) = SmoothForm.mpullback j hj σ) :
    ∃! η : SmoothTwoForm JQ Q,
      η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = SmoothForm.mpullback j hj σ := by
  -- The vertical vectors of `p` are sent into orbit directions, and the tangent images of `j` lie
  -- in `ker dμ`, so `j^* σ` is basic; its null directions are the vertical vectors of `p`.
  refine existsUnique_isSymplectic_mpullback_eq hp hsurj (hσ.isClosed.mpullback j hj)
    (h.isBasic_mpullback hj (fun z ↦ (hrange z).trans_le inf_le_left)
      (hp.contMDiff.mdifferentiable (by simp))
      (fun z ↦ (hker z).trans_le (Submodule.comap_mono (inf_le_left.trans
        (LinearMap.map_le_range.trans_eq (InfinitesimalAction.orbitTangent_eq_range _ _).symm))))
      hL hpL hfib hinv) fun z ↦ ?_
  rw [h.ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace hσ.isNondegenerate hKc hσK
    hj (hK z) (hc z) (hrange z), hker z]

end SmoothTwoForm.IsMomentMap

namespace SmoothTwoForm.IsEquivariantMomentMap

/-- *The reduced symplectic form on an orbit-type stratum of a group-level moment map.* Let
{lean}`G` act on {lean}`M` by symplectomorphisms of {lean}`σ`, with coadjoint-equivariant moment map
{lean}`μ`, and let {lean}`K` be a compact subgroup of {lean}`G`. Let $`j : N \to M` be a smooth map
whose values have stabilizer {lean}`K` and whose tangent images are $`\ker d\mu \cap (T M)^K`, and
let $`p : N \to Q` be a surjective smooth submersion out of a boundaryless manifold whose vertical
tangent vectors at $`z` are exactly those sent by $`dj` into the orbit directions
$`(\mathfrak{g}_c \cap \mathfrak{g}^K) \cdot x` of the part of $`\mathfrak{g}_c` fixed by the
adjoint action of {lean}`K`, where $`x = j(z)` and $`c = \mu x`. Let {lean}`L` act on {lean}`N` by
smooth maps over {lean}`p`, transitively on the fibres of {lean}`p`, through a map
$`\varphi : L \to G` with $`j (l \cdot z) = \varphi l \cdot j z`; for the orbit-type piece of a
level, take $`L = N_{G_c}(K)` and {lean}`φ` the inclusion. Then there is a unique symplectic form
$`\omega_K` on {lean}`Q` with $`p^* \omega_K = j^* \sigma`. -/
theorem existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
    [J.Boundaryless] {L : Type*} [SMul L N]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hj : ContMDiff J I' ∞ j) (hK : ∀ z, stabilizer G (j z) = K)
    (hrange : ∀ z, LinearMap.range (mfderiv J I' j z).toLinearMap =
      LinearMap.ker (h.differential (j z)) ⊓ fixedTangentSubspace I' K (j z))
    (hp : IsSubmersion J JQ ∞ p) (hsurj : Surjective p)
    (hker : ∀ z, (mfderiv J JQ p z).ker =
      (((lieAnnihilator ℝ (GroupLieAlgebra I G) (μ (j z))).toSubmodule ⊓
          Representation.invariants ((Lie.adjointRepresentation ℝ I G).comp K.subtype)).map
        ((InfinitesimalAction.fundamental I G I' M).eval (j z))).comap
        (mfderiv J I' j z).toLinearMap)
    (hL : ∀ l : L, ContMDiff J J ∞ fun z : N ↦ l • z) (hpL : ∀ (l : L) z, p (l • z) = p z)
    (hfib : ∀ z z', p z = p z' → ∃ l : L, l • z = z') (φ : L → G)
    (hφ : ∀ (l : L) z, j (l • z) = φ l • j z) :
    ∃! η : SmoothTwoForm JQ Q,
      η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = SmoothForm.mpullback j hj σ := by
  refine
    h.toIsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
      hσ hKc (fun k _ ↦ hG k) hj hK (fun z ↦ h.momentCocycle_eq_zero (j z)) hrange hp hsurj
    (fun z ↦ ?_) hL hpL hfib fun l ↦ ?_
  · -- `K` fixes `j z` and the value `μ (j z)`, so the orbit directions of `𝔤_c` fixed by `K` are
    -- those of the part of `𝔤_c` fixed by the adjoint action of `K`.
    have hKν : K ≤ (Lie.coadjointRepresentation ℝ I G).stabilizer (μ (j z)) :=
      hK z ▸ h.stabilizer_le_stabilizer_coadjointRepresentation (j z)
    rw [hker z, ← Lie.toSubmodule_lieAnnihilatorSubrepresentation (μ (j z)) hKν,
      map_eval_inf_fixedTangentSubspace_eq hKc
        (fun k ↦ mem_stabilizer_iff.1 (hK z ▸ k.property : (k : G) ∈ stabilizer G (j z)))]
  · -- `j ∘ (l • ·) = (φ l • ·) ∘ j`, and `φ l` preserves `σ`.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq (hL l) hj hj
      (ContMDiffSMul.contMDiff_const_smul (I := I) (φ l)) (funext (hφ l)), hG]

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
