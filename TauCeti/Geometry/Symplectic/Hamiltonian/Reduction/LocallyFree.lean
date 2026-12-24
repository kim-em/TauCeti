/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Geometry.Symplectic.Manifold.Opens

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Slice.Chart
import TauCeti.Geometry.Symplectic.Manifold.SliceChart
import scripts.DocRoles

set_option doc.verso true

/-!
# The level form on the slices of a locally free level

Let a Lie group $`G` act smoothly and properly by symplectomorphisms on a symplectic manifold
$`(M, \sigma)`, with coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`, let $`c` be a
regular value of $`\mu`, and let $`G_c` be the coadjoint stabilizer of $`c`, acting on the level
$`Z = \mu^{-1}(c)` ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`), a
smooth manifold with inclusion $`i : Z \to M`. When $`G_c` acts only _locally freely_ on $`Z`, with
finite but possibly nontrivial stabilizers, the orbit space $`Z / G_c` is an orbifold rather than a
manifold, and the reduced symplectic form lives on its orbifold charts. This file constructs those
charts together with their symplectic forms.

*Local freeness.* At a point $`z \in Z`, the isotropy algebra of $`G_c` acting on $`Z` is trivial
exactly when the stabilizer of $`z` in $`G` is discrete: the stabilizer of $`z` in $`G_c` is
discrete exactly when its stabilizer in $`G` is
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.discreteTopology_stabilizer_levelSubMulAction_iff)}`discreteTopology_stabilizer_levelSubMulAction_iff`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), and a stabilizer is discrete
exactly when its isotropy algebra is trivial
({name}`TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot`). Where $`\sigma` is
nondegenerate this is also exactly when $`d\mu_z` is surjective
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction)}`differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), so a level on which $`G_c`
acts locally freely is a regular level.

*The null directions of the level form.* At a point $`z \in Z` where $`\sigma` is nondegenerate, the
kernel of the level form $`(i^* \sigma)_z` on $`T_z Z` is the orbit tangent space
$`\operatorname{Lie}(G_c) \cdot z` of $`G_c`
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.ker_bilinFormAt_mpullback_coe_levelSubMulAction)}`ker_bilinFormAt_mpullback_coe_levelSubMulAction`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). This is the kernel formula
$`\ker (i^* \sigma)_z = \mathfrak{g}_c \cdot z`, with no freeness of the action.

*Slices.* Consequently $`i^* \sigma` is nondegenerate on every submanifold of $`Z` transverse to the
$`G_c`-orbits: if $`s : S \to Z` has injective differential at $`v` whose image is a complement of
$`\operatorname{Lie}(G_c) \cdot s(v)`, then $`(i \circ s)^* \sigma` is nondegenerate at $`v`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`).
The slice arguments use only this kernel formula, closedness and invariance, and are proved in that
generality in {module}`TauCeti.Geometry.Symplectic.Manifold.SliceChart`. At a locally free point
$`x \in Z`, the finite-isotropy slice theorem ({name}`ProperSMul.exists_slice_of_isotropy_eq_bot`)
supplies such a slice $`s : V \to Z` through $`x` on a neighbourhood $`U` of $`0` in a complement
$`V \subseteq T_x Z` of $`\operatorname{Lie}(G_c) \cdot x`, invariant under the linear action
$`\rho` of the finite stabilizer $`K = (G_c)_x` by its differentials. Points of $`U` on one
$`G_c`-orbit differ by an element of $`K`, and $`v \mapsto [s v]` is a continuous open map
$`U \to Z / G_c`, so it identifies $`U / K` with an open subset of $`Z / G_c`: an orbifold chart. On
this chart
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_slice_isSymplectic_mpullback)}`exists_slice_isSymplectic_mpullback`,
in the same namespace):

* the pulled back level form $`(i \circ s)^* \sigma` is a symplectic form on $`U`: it is closed
  because $`\sigma` is, and nondegenerate by the transversality of the slice;
* it is invariant under the arrows $`\rho k`, $`k \in K`, of the chart, since
  $`s(\rho(k, v)) = k \cdot s(v)` and $`G` preserves $`\sigma`.

Every element of $`K` is kept, including those acting trivially on the slice: for the circle acting
on $`\mathbb{C}^2` with weights $`(2, 2)` every point of a nonzero level has stabilizer
$`\mathbb{Z} / 2`, and the chart retains it. No freeness of $`G_c` on the level and no quotient
manifold is used.

*Transitions.* The level forms of different charts are compatible. If $`g \in G_c` carries a point
$`s_1 v_1` of one slice to a point $`s_2 v_2` of another, then near $`v_1` the slice map of $`s_2`
gives a transition $`\varphi`, with $`\varphi v_1 = v_2`, and a map $`\gamma` to $`G_c`, with
$`\gamma v_1 = g`, both smooth at $`v_1`, such that $`\gamma(v) \cdot s_1(v) = s_2(\varphi(v))`
({name}`TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`); the other elements of
$`G_c` carrying $`s_1 v` into the second slice differ from $`\gamma v` by the stabilizer of that
slice. Such a transition pulls the level form of the second slice back to that of the first near
$`v_1`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq)}`exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq`,
in the same namespace). The element $`\gamma v` varies with $`v`, so the transition is not given by
a single element of $`G_c`, but the level form is $`G_c`-invariant and vanishes on the orbit
directions of $`G_c`, since $`\sigma(\xi_M, u) = \langle d\mu\, u, \xi \rangle` vanishes for $`u`
tangent to the level, so it does not see $`\gamma`. This compatibility holds for any maps into an
arbitrary regular level
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_mpullback_eq_of_eventually_smul_eq)}`mpullback_mpullback_eq_of_eventually_smul_eq`,
with the level form API in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace`), for every arrow $`g`
between the two charts, not only for one transition per pair of orbits. Neither statement uses the
nondegeneracy of $`\sigma`.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero)}`eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`:
  the level form is nondegenerate on a slice transverse to the orbits.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_slice_isSymplectic_mpullback)}`exists_slice_isSymplectic_mpullback`:
  at a locally free point, a finite-isotropy slice on which the level form pulls back to a
  symplectic form invariant under the stabilizer.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq)}`exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq`:
  the transitions into a slice through a given element of $`G_c`, smooth and unique up to the
  stabilizer of the slice, preserve the level form.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
* E. Meinrenken, _Symplectic geometry_, lecture notes, University of Toronto, 2000, Theorem 8.2
  ($`c` is a regular value exactly when the stabilizers along $`\mu^{-1}(c)` are discrete).
-/

public section

noncomputable section

open Module Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

/-! ### Nondegeneracy on slices -/

omit [FiniteDimensional ℝ F] in
/-- *The level form is nondegenerate on slices.* Let $`s : S \to \mu^{-1}(c)` be a map into the
regular level whose differential at {lean}`v` is injective with image a complement of the orbit
tangent space of the coadjoint stabilizer $`G_c` at {lean}`s v`. If {lean}`σ` is nondegenerate at
{lean}`s v`, then the pullback of {lean}`σ` along $`i \circ s`, for the inclusion $`i` of the level,
is nondegenerate at {lean}`v`: a tangent vector {lean}`w` at {lean}`v` with
$`\sigma(d(i \circ s) w, d(i \circ s) w') = 0` for every $`w'` is zero. This is
{name}`TauCeti.SmoothTwoForm.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero` for the inclusion of the
level. -/
theorem eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero {ES HS S : Type*} [NormedAddCommGroup ES]
    [NormedSpace ℝ ES] [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [TopologicalSpace S]
    [ChartedSpace HS S] (s : S → h.levelSubMulAction c) {v : S}
    (hσv : (σ.bilinFormAt (s v : M)).Nondegenerate) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    Function.Injective (mfderiv J 𝓘(ℝ, Fin n → ℝ) s v) →
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, F)
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
          (h.levelSubMulAction c)).orbitTangent (s v))
        (LinearMap.range (mfderiv J 𝓘(ℝ, Fin n → ℝ) s v).toLinearMap) →
      ∀ w : TangentSpace J v,
        (∀ w', SmoothBundleForm.eval₂ σ (s v : M)
            (mfderiv J I' (fun y ↦ (s y : M)) v w) (mfderiv J I' (fun y ↦ (s y : M)) v w') = 0) →
          w = 0 := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  intro hinj hcompl
  exact SmoothTwoForm.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero hemb.contMDiff σ s hinj
    ((h.ker_bilinFormAt_mpullback_coe_levelSubMulAction hreg hn d (s v) hσv).symm ▸ hcompl)

/-! ### Symplectic slices at locally free points -/

omit [FiniteDimensional ℝ F] in
/-- *Symplectic slices of a locally free level.* Let {lean}`G` act properly by symplectomorphisms on
a symplectic manifold $`(M, \sigma)`, let {lean}`c` be a regular value of the equivariant moment map
{lean}`μ`, and let {lean}`x` be a point of the level $`\mu^{-1}(c)` with discrete stabilizer in
{lean}`G`, so that the coadjoint stabilizer $`G_c`, with the Lie group structure {lean}`d`, acts
locally freely at {lean}`x` and its stabilizer $`K` of {lean}`x` is finite. There are a complement
$`V` of the orbit tangent space of $`G_c` in the tangent space $`T_x \mu^{-1}(c)`, the
representation $`\rho` of $`K` on $`V` by the differentials $`dk_x`, a slice
$`s : V \to \mu^{-1}(c)` through $`s(0) = x` with derivative the inclusion of $`V` at $`0`, and an
open neighbourhood $`U` of $`0` in $`V`, such that

* the slice map $`(g, v) \mapsto g \cdot s v` is a local diffeomorphism on $`G_c \times U`;
* each $`k \in K` maps $`U` to itself by $`\rho k`, through maps $`r k : U \to U`, and
  $`s(\rho(k, v)) = k \cdot s(v)`;
* for $`v, w \in U`, an element $`g \in G_c` carries $`s(v)` to $`s(w)` exactly when $`g \in K` and
  $`\rho g v = w`;
* the map $`v \mapsto [s v]` from $`U` to the reduced space $`\mu^{-1}(c) / G_c` is continuous and
  open;
* the level form, pulled back to $`U` along $`i \circ s` for the inclusion $`i` of the level, is a
  symplectic form on $`U`, invariant under each $`r(k)`.

So $`v \mapsto [s v]` identifies $`U / K` with an open neighbourhood of the orbit of {lean}`x` in
the reduced space $`\mu^{-1}(c) / G_c`: an orbifold chart, on which the pulled back level form is a
symplectic form invariant under the arrows $`\rho k`. This is
{name}`TauCeti.SmoothTwoForm.exists_slice_isSymplectic_mpullback` for the inclusion of the level,
whose level form has the orbit directions as its kernel. -/
theorem exists_slice_isSymplectic_mpullback [ProperSMul G M] (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (x : h.levelSubMulAction c) (hx : DiscreteTopology (MulAction.stabilizer G (x : M))) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    (MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x :
        Set ((Lie.coadjointRepresentation ℝ I G).stabilizer c)).Finite ∧
    ∃ (V : Submodule ℝ (Fin n → ℝ))
      (ρ : ContRepresentation ℝ
        (MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x) V)
      (s : V → h.levelSubMulAction c) (U : Opens V)
      (r : MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) x → U → U)
      (hs : ContMDiff 𝓘(ℝ, V) I' ∞ (fun v : U ↦ (s v : M)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (r k)),
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, F)
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
          (h.levelSubMulAction c)).orbitTangent x) V ∧
      (∀ k v, (ρ k v : Fin n → ℝ) =
        mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun y : h.levelSubMulAction c ↦ (k : _) • y) x
          (v : Fin n → ℝ)) ∧
      (0 : V) ∈ U ∧ s 0 = x ∧
      (∀ v : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) s 0 v = (v : Fin n → ℝ)) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, F).prod 𝓘(ℝ, V)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × V ↦ p.1 • s p.2)
        (univ ×ˢ (U : Set V)) ∧
      (∀ k (v : U), (r k v : V) = ρ k v ∧ s (ρ k v) = (k : _) • s v) ∧
      (∀ (g : (Lie.coadjointRepresentation ℝ I G).stabilizer c), ∀ v ∈ U, ∀ w ∈ U,
        g • s v = s w ↔ ∃ hg : g ∈ MulAction.stabilizer _ x, ρ ⟨g, hg⟩ v = w) ∧
      Continuous (fun v : U ↦ Quotient.mk (MulAction.orbitRel
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)) (s v)) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (MulAction.orbitRel
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)) (s v)) ∧
      IsSymplectic (SmoothForm.mpullback _ hs σ) ∧
      ∀ k, SmoothForm.mpullback (r k) (hr k) (SmoothForm.mpullback _ hs σ) =
        SmoothForm.mpullback _ hs σ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  have := h.properSMul_levelSubMulAction (c := c)
  have := d.finiteDimensional
  have hiso := (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := 𝓘(ℝ, F))
    (I' := 𝓘(ℝ, Fin n → ℝ))).1 ((h.discreteTopology_stabilizer_levelSubMulAction_iff x).2 hx)
  refine SmoothTwoForm.exists_slice_isSymplectic_mpullback hemb.contMDiff σ hσ.isClosed
    (fun y ↦ h.ker_bilinFormAt_mpullback_coe_levelSubMulAction hreg hn d y
      (hσ.isNondegenerate.nondegenerate_bilinFormAt (y : M))) (fun g ↦ ?_) hiso
  -- The level form is invariant: `i ∘ g` is `i` followed by `g`, which preserves `σ`.
  rw [SmoothForm.mpullback_mpullback_of_comp_eq
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) g) hemb.contMDiff hemb.contMDiff
    (ContMDiffSMul.contMDiff_const_smul (I := I) (g : G)) (funext fun y ↦ ?_), hG]
  simp only [Function.comp_apply]
  rw [SubMulAction.val_smul, Subgroup.smul_def]

/-! ### Transitions between slices -/

omit [FiniteDimensional ℝ F] in
/-- *Arrow charts of a locally free level preserve the level form.* Let $`s_2 : V \to \mu^{-1}(c)`
be a slice whose slice map $`(g, w) \mapsto g \cdot s_2 w` is a local diffeomorphism on
$`G_c \times U_2`, for an open {lean}`U₂`, and on which $`g \in G_c` carries $`s_2 v` to $`s_2 w`,
for $`v, w \in U_2`, exactly when {lean}`g` lies in a set {lean}`K` and $`A(g, v) = w`; the slices
of {name}`exists_slice_isSymplectic_mpullback`, with {lean}`K` the finite stabilizer and {lean}`A`
its linear action, are of this kind. Let $`s_1 : P \to \mu^{-1}(c)` be smooth at {lean}`v₁`, for
instance another such slice, and let $`g \in G_c` carry {lean}`s₁ v₁` to {lean}`s₂ v₂` with
$`v_2 \in U_2`. Then there are $`\gamma : P \to G_c` and a transition $`\varphi : P \to V`, smooth
at {lean}`v₁`, with $`\gamma v_1 = g` and $`\varphi v_1 = v_2`, such that for $`v` near {lean}`v₁`:

* $`\varphi v \in U_2` and $`\gamma(v) \cdot s_1(v) = s_2(\varphi(v))`;
* for $`w \in U_2`, an element $`k \in G_c` carries $`s_1 v` to $`s_2 w` exactly when
  $`k (\gamma v)^{-1} \in K` and $`A (k (\gamma v)^{-1}) (\varphi v) = w`;
* $`\varphi` pulls the level form of {lean}`s₂` back to that of {lean}`s₁` at $`v`:
  $`\varphi^* ((i \circ s_2)^* \sigma) = (i \circ s_1)^* \sigma`, for the inclusion $`i` of the
  level. -/
theorem exists_contMDiffAt_smul_eq_slice_and_mpullback_mpullback_eq
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s₂ : V → h.levelSubMulAction c}
    {U₂ : Set V} (hU₂ : IsOpen U₂)
    {K : Set ((Lie.coadjointRepresentation ℝ I G).stabilizer c)} {A : K → V → V}
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J 1 P]
    {s₁ : P → h.levelSubMulAction c} {v₁ : P} {g : (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    {v₂ : V} (hv₂ : v₂ ∈ U₂) (hg : g • s₁ v₁ = s₂ v₂) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    IsLocalDiffeomorphOn (𝓘(ℝ, F).prod 𝓘(ℝ, V)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun q : (Lie.coadjointRepresentation ℝ I G).stabilizer c × V ↦ q.1 • s₂ q.2)
        (univ ×ˢ U₂) →
      (∀ (k : (Lie.coadjointRepresentation ℝ I G).stabilizer c), ∀ v ∈ U₂, ∀ w ∈ U₂,
        k • s₂ v = s₂ w ↔ ∃ hk : k ∈ K, A ⟨k, hk⟩ v = w) →
      ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ s₁ v₁ →
      ∃ (γ : P → (Lie.coadjointRepresentation ℝ I G).stabilizer c) (φ : P → V),
        ContMDiffAt J 𝓘(ℝ, F) ∞ γ v₁ ∧ ContMDiffAt J 𝓘(ℝ, V) ∞ φ v₁ ∧ γ v₁ = g ∧ φ v₁ = v₂ ∧
        ∀ᶠ v in 𝓝 v₁, φ v ∈ U₂ ∧ γ v • s₁ v = s₂ (φ v) ∧
          (∀ k : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∀ w ∈ U₂,
            k • s₁ v = s₂ w ↔ ∃ hk : k * (γ v)⁻¹ ∈ K, A ⟨_, hk⟩ (φ v) = w) ∧
          mpullback J 𝓘(ℝ, V) φ (mpullback 𝓘(ℝ, V) I' (fun y ↦ (s₂ y : M)) σ.val) v =
            mpullback J I' (fun y ↦ (s₁ y : M)) σ.val v := by
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  intro hloc hiff hs₁
  obtain ⟨γ, φ, hγ, hφ, hγv₁, hφv₁, hev⟩ :=
    exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff hU₂ hloc hiff hs₁ hv₂ hg
  refine ⟨γ, φ, hγ, hφ, hγv₁, hφv₁, ?_⟩
  -- The maps `γ`, `φ` and `s₁`, smooth at `v₁`, are `C¹` at every point near `v₁`.
  have hγ1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hγ.of_le (by simp))
  have hφ1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hφ.of_le (by simp))
  have hs₁1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hs₁.of_le (by simp))
  filter_upwards [hev, eventually_eventually_nhds.2 hev, hγ1, hφ1, hs₁1]
    with v ⟨hφU, hrel, hK⟩ hev' hγv hφv hs₁v
  refine ⟨hφU, hrel, hK, ?_⟩
  -- The slice `s₂` is smooth on `U₂`, as the slice map restricted to `{1} × U₂`.
  have hs₂ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) s₂ (φ v) := by
    have hA := ((hloc ⟨(1, φ v), mem_univ _, hφU⟩).contMDiffAt.mdifferentiableAt
      (by simp)).comp (φ v) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    simpa only [Function.comp_def, one_smul] using hA
  exact h.mpullback_mpullback_eq_of_eventually_smul_eq hreg hn d hG
    (hγv.mdifferentiableAt one_ne_zero) (hs₁v.mdifferentiableAt one_ne_zero)
    (hφv.mdifferentiableAt one_ne_zero) hs₂ (hev'.mono fun _ h' ↦ h'.2.1)

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
