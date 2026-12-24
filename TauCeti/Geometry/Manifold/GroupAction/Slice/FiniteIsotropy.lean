/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.RepresentationTheory.Continuous.InvariantNeighborhood
import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import TauCeti.Topology.Algebra.GroupAction.SliceChart
import TauCeti.Topology.Algebra.ProperAction.TransverseSlice
import scripts.DocRoles

set_option doc.verso true

/-!
# Slices with finite isotropy for locally free proper actions

Let a finite-dimensional real Lie group $`G` act smoothly and properly on a finite-dimensional
Hausdorff manifold $`M` without boundary, and let $`x` be a point at which the action is locally
free: its isotropy algebra $`\mathfrak{g}_x = \{\xi \mid \xi_M(x) = 0\}` is trivial. The stabilizer
$`K = G_x` is then discrete and compact, hence finite
({forward}`ProperSMul.finite_stabilizer_of_isotropy_eq_bot`). This file constructs the local model
of the orbit space $`M / G` near the orbit of $`x`: a slice on which $`K` acts linearly, and whose
points on a common orbit differ exactly by an element of $`K`.

*The slice.* Let $`V \subseteq T_x M` be a $`K`-invariant complement of the orbit tangent space
$`\mathfrak{g} \cdot x`, and $`\sigma : V \to M` the slice through $`x` given by a $`K`-equivariant
chart at $`x` ({name}`ProperSMul.exists_equivariant_slice`), so that
$`\sigma(dk_x v) = k \cdot \sigma(v)` for $`k \in K`. Since $`\mathfrak{g}_x = 0`, the differential
$`(\xi, v) \mapsto \xi_M(x) + v` of the slice map $`(g, v) \mapsto g \cdot \sigma v` at $`(1, 0)` is
bijective, so the slice map is a local diffeomorphism there, and along whole orbits. Properness then
makes it injective modulo $`K` on small tubes
({name}`ProperSMul.exists_mem_nhds_smul_slice_eq_iff`). After shrinking, there is a $`K`-invariant
open neighbourhood $`U` of $`0` in $`V` such that
({forward}`ProperSMul.exists_slice_of_isotropy_eq_bot`):

* the slice map is a local diffeomorphism on $`G \times U`;
* $`K` acts on $`U` by the restriction $`\rho` to $`V` of its tangent representation
  $`k \mapsto dk_x` ({name}`TauCeti.tangentRepresentation`), and $`\sigma` is $`K`-equivariant;
* for $`v, w \in U`, an element $`g \in G` carries $`\sigma v` to $`\sigma w` exactly when
  $`g \in K` and $`w = \rho g v`.

So the slice map is a local diffeomorphism $`G \times U \to M` whose fibres are the orbits of $`K`
acting by $`k \cdot (g, v) = (g k^{-1}, dk_x v)`: near the orbit of $`x`, $`M` is modelled on
$`G \times_K U`. Every element of $`K` is retained, including those acting trivially near $`x`; for
the circle acting on $`\mathbb{C}^2` by $`\lambda \cdot (z, w) = (\lambda^2 z, \lambda^2 w)` the
element $`-1` fixes every point and is kept.

*The orbit-space chart.* For such a slice, the map $`v \mapsto [\sigma v]` from $`U` to $`M / G` is
continuous and open, and two points of $`U` lie on one orbit of $`G` exactly when they lie on one
orbit of $`K` ({forward}`ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot`, which
constructs a slice, a representation and a neighbourhood with these properties). So it identifies
$`U / K` with an open subset of $`M / G`: this is the finite quotient chart $`[U / K]` of the
orbifold $`M / G`.

*Transitions.* Let $`\sigma_2 : V_2 \to M`, $`\rho_2` and $`U_2` be a second slice of this kind, at
a point $`x_2` with stabilizer $`K_2`, and let $`g \cdot \tau v_1 = \sigma_2 v_2` for a map $`\tau`,
such as the slice of the first chart, smooth at $`v_1`. The last property of
{forward}`ProperSMul.exists_slice_of_isotropy_eq_bot` is the hypothesis of
{name (scope := "TauCeti.Geometry.Manifold.GroupAction.Slice.Chart")}`TauCeti.exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff`,
for the set $`K_2` and its action $`\rho_2` on $`V_2`. So near $`v_1` there are smooth maps
$`\gamma` to $`G` and $`\varphi` to $`U_2`, with $`\gamma v_1 = g` and $`\varphi v_1 = v_2`, such
that $`\gamma(v) \cdot \tau(v) = \sigma_2(\varphi(v))`, and these are the transitions up to $`K_2`:
$`h \cdot \tau v = \sigma_2 w` with $`w \in U_2` holds exactly when $`h (\gamma v)^{-1} \in K_2` and
$`w = \rho_2 (h (\gamma v)^{-1}) (\varphi v)`. The group elements relating the two charts are
retained, not only the induced maps of slices.

## Main results

* {forward}`ProperSMul.finite_stabilizer_of_isotropy_eq_bot`: at a locally free point of a proper
  action, the stabilizer is finite.
* {forward}`ProperSMul.exists_slice_of_isotropy_eq_bot`: a slice with finite isotropy at a locally
  free point.
* {forward}`ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot`: its orbit-space chart.

## References

* E. Meinrenken, _Group actions on manifolds_, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and Section 1.6 (locally free actions and orbifold charts).
* I. Moerdijk, _Orbifolds as groupoids: an introduction_, Section 2, for orbifold charts of locally
  free proper actions keeping the isotropy groups.
-/

public section

open Function Set Filter Manifold MulAction
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

/-! ### Slices at locally free points of proper actions -/

section Proper

variable [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]

variable [I'.Boundaryless] [T2Space M] [ProperSMul G M]

variable (I) in
/-- *Locally free points of proper actions have finite stabilizers.* If the isotropy algebra
$`\mathfrak{g}_x` is trivial, the stabilizer of {lean}`x` is discrete, and it is compact since the
action is proper, so it is finite. -/
theorem _root_.ProperSMul.finite_stabilizer_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    (stabilizer G x : Set G).Finite := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  exact (ProperSMul.isCompact_stabilizer x).finite (SetLike.isDiscrete_iff_discreteTopology.2
    (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot.2 hx))

variable (I) in
/-- *Slices with finite isotropy at locally free points.* Let {lean}`G` act properly, and let the
isotropy algebra $`\mathfrak{g}_x` of {lean}`x` be trivial, so that the stabilizer $`K = G_x` is
finite. There are a complement $`V` of the orbit tangent space $`\mathfrak{g} \cdot x` in $`T_x M`,
preserved by the tangent representation of $`K`, the restriction $`\rho` of that representation to
$`V`, so that $`\rho k` is the differential $`dk_x` on $`V`, a slice $`\sigma : V \to M` with
$`\sigma 0 = x` and derivative the inclusion of $`V` at $`0`, and an open neighbourhood $`U` of $`0`
in $`V`, such that

* $`\sigma` is smooth on $`U`, and the slice map $`(g, v) \mapsto g \cdot \sigma v` is a local
  diffeomorphism on $`G \times U`;
* each $`k \in K` maps $`U` to itself by $`\rho k`, and $`\sigma(\rho(k, v)) = k \cdot \sigma(v)`;
* for $`v, w \in U`, an element $`g` carries $`\sigma v` to $`\sigma w` exactly when $`g \in K` and
  $`\rho g v = w`.

So near the orbit of {lean}`x` the action is modelled on $`G \times_K U`, and the points of $`U` on
one orbit of {lean}`G` form one orbit of the finite group $`K`. -/
theorem _root_.ProperSMul.exists_slice_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V) (σ : V → M)
      (U : Set V),
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V ∧
      (∀ k v, (ρ k v : E') = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (v : E')) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ (∀ v : V, mfderiv 𝓘(ℝ, V) I' σ 0 v = (v : E')) ∧
      ContMDiffOn 𝓘(ℝ, V) I' ∞ σ U ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, V)) I' ∞ (fun p : G × V ↦ p.1 • σ p.2) (univ ×ˢ U) ∧
      (∀ k, ∀ v ∈ U, ρ k v ∈ U ∧ σ (ρ k v) = (k : G) • σ v) ∧
      ∀ g : G, ∀ v ∈ U, ∀ w ∈ U,
        g • σ v = σ w ↔ ∃ hg : g ∈ stabilizer G x, ρ ⟨g, hg⟩ v = w := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨V, e, hV, hxe, hex, -, hes, -, -, hVinv, htarget, hσL, -, -⟩ :=
    ProperSMul.exists_equivariant_slice (G := G) (I' := I') I x
  -- The slice `σ v = e.symm v` is smooth on the open set `t` of `v` in the target of the chart.
  set σ : V → M := fun v ↦ e.symm (v : E') with hσ_def
  set t : Set V := (↑) ⁻¹' e.target
  have ht : IsOpen t := e.open_target.preimage continuous_subtypeVal
  have h0t : (0 : V) ∈ t := by rw [mem_preimage, Submodule.coe_zero, ← hex]; exact e.map_source hxe
  have hσ0 : σ 0 = x := by rw [hσ_def]; dsimp only; rw [Submodule.coe_zero, ← hex, e.left_inv hxe]
  have hσt : ContMDiffOn 𝓘(ℝ, V) I' ∞ σ t := hes.comp V.subtypeL.contMDiff.contMDiffOn fun _ hv ↦ hv
  -- Since `𝔤_x = 0` and `σ` has derivative the inclusion of a complement `V` of `𝔤 · x`, the slice
  -- map is a local diffeomorphism at `(1, 0)`.
  have hdσ : (mfderiv 𝓘(ℝ, V) I' σ 0).toLinearMap = V.subtype := LinearMap.ext hσL
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, V) I' σ 0).toLinearMap = V := by
    rw [hdσ]; exact V.range_subtype
  have hloc1 := (isLocalDiffeomorphAt_smul_slice_iff (I := I) hσt ht h0t).2
    ⟨hσ0 ▸ hx, by rw [← ContinuousLinearMap.coe_coe, hdσ]; exact V.injective_subtype,
      by rw [hrange]; exact hσ0 ▸ hV⟩
  -- `K` acts on `V` by the restriction of its tangent representation, and `σ` is equivariant.
  have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g) x).mdifferentiableAt
      (by simp)
  let π : ContRepresentation ℝ (stabilizer G x) E' := tangentRepresentation hd
  have hπ (k : stabilizer G x) (v : E') : π k v = mfderiv I' I' (fun y : M ↦ (k : G) • y) x v :=
    DFunLike.congr_fun (tangentRepresentation_apply hd k) v
  let ρ : ContRepresentation ℝ (stabilizer G x) V :=
    π.subrepresentation V fun k v hv ↦ hπ k v ▸ hVinv k k.property v hv
  have hρ (k : stabilizer G x) (v : V) :
      (ρ k v : E') = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (v : E') :=
    (ContRepresentation.coe_subrepresentation_apply k v).trans (hπ k v)
  have hK := ProperSMul.finite_stabilizer_of_isotropy_eq_bot I hx
  have hρσ (k : stabilizer G x) (v : V) (hv : v ∈ t) : σ (ρ k v) = (k : G) • σ v := by
    rw [hσ_def]; dsimp only; rw [hρ]; exact (htarget k k.property v hv).2
  -- Properness makes the slice map injective modulo `K` on a small tube.
  obtain ⟨N, hN, hinjN⟩ := hloc1.exists_mem_nhds_injOn
  obtain ⟨U₀, hU₀, hiff⟩ := ProperSMul.exists_mem_nhds_smul_slice_eq_iff
    (hσt.contMDiffAt (ht.mem_nhds h0t)).continuousAt (hσ0 ▸ hK)
    (ρ := fun k : stabilizer G (σ 0) ↦ ρ ⟨k, by rw [← hσ0]; exact k.property⟩)
    (fun k ↦ by simpa only [map_zero] using (ρ _).continuous.tendsto 0)
    (fun k ↦ eventually_of_mem (ht.mem_nhds h0t) fun v hv ↦ hρσ _ v hv) hN hinjN
  -- Shrink to a `K`-invariant open set on whose tube the slice map is a local diffeomorphism.
  have : Finite (stabilizer G x) := hK.to_subtype
  obtain ⟨U, ⟨hU, -, h0U, hUinv⟩, hUsub⟩ := (ρ.nhds_basis_isOpen_convex_mapsTo
    (finite_range ρ).isBounded fun _ ↦ map_zero _).mem_iff.1
      (inter_mem (inter_mem hU₀ (ht.mem_nhds h0t)) hloc1.eventually_forall_smul_slice)
  refine ⟨V, ρ, σ, U, hV, hρ, hU, h0U, hσ0, hσL, hσt.mono fun v hv ↦ (hUsub hv).1.2,
    fun p ↦ (hUsub p.property.2).2 p.val.1,
    fun k v hv ↦ ⟨hUinv k hv, hρσ k v (hUsub hv).1.2⟩, fun g v hv w hw ↦ ?_⟩
  rw [hiff g v (hUsub hv).1.1 w (hUsub hw).1.1]
  exact ⟨fun ⟨hg, h⟩ ↦ ⟨hσ0 ▸ hg, h⟩, fun ⟨hg, h⟩ ↦ ⟨hσ0 ▸ hg, h⟩⟩

variable (I) in
/-- *Orbit-space charts at locally free points.* Let {lean}`G` act properly, and let the isotropy
algebra $`\mathfrak{g}_x` of {lean}`x` be trivial. There are a subspace $`V` of $`T_x M` on which
the finite stabilizer $`K` of {lean}`x` acts by a representation $`\rho`, through its differentials
$`dk_x`, a slice $`\sigma : V \to M` through $`\sigma 0 = x` and a $`K`-invariant open neighbourhood
$`U` of $`0` in $`V`, such that the map $`v \mapsto [\sigma v]` from $`U` to the orbit space
$`M / G` is continuous and open, and two points $`v, w \in U` lie on one orbit of {lean}`G` exactly
when $`w = \rho k v` for some $`k \in K`. So it identifies the quotient of $`U` by $`K` with an open
neighbourhood of the orbit of {lean}`x` in $`M / G`. -/
theorem _root_.ProperSMul.exists_isOpenMap_quotientMk_slice_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ (V : Submodule ℝ E') (ρ : ContRepresentation ℝ (stabilizer G x) V) (σ : V → M)
      (U : Set V),
      (∀ k v, (ρ k v : E') = mfderiv I' I' (fun y : M ↦ (k : G) • y) x (v : E')) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ (∀ k, ∀ v ∈ U, ρ k v ∈ U) ∧
      Continuous (fun v : U ↦ Quotient.mk (orbitRel G M) (σ v)) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (orbitRel G M) (σ v)) ∧
      ∀ v ∈ U, ∀ w ∈ U,
        Quotient.mk (orbitRel G M) (σ v) = Quotient.mk _ (σ w) ↔ ∃ k, ρ k v = w := by
  obtain ⟨V, ρ, σ, U, -, hρ, hU, h0U, hσ0, -, hσU, hloc, hUinv, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot I hx
  refine ⟨V, ρ, σ, U, hρ, hU, h0U, hσ0, fun k v hv ↦ (hUinv k v hv).1,
    continuous_quot_mk.comp hσU.continuousOn.domRestrict,
    TauCeti.MulAction.isOpenMap_quotientMk_slice hU hloc.isLocalHomeomorphOn,
    fun v hv w hw ↦ ⟨fun h ↦ ?_, fun ⟨k, hkw⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h.symm))
    obtain ⟨hg', hgw⟩ := (hiff g v hv w hw).1 hg
    exact ⟨⟨g, hg'⟩, hgw⟩
  · have hkσ : (k : G) • σ v = σ w := (hiff k v hv w hw).2 ⟨k.property, hkw⟩
    exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨k⁻¹, inv_smul_eq_iff.2 hkσ.symm⟩))

end Proper

end TauCeti
