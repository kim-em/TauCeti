/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
public import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Symplectic.Coadjoint.Transversal
import scripts.DocRoles

set_option doc.verso true

/-!
# The momentum level of the local model

Let a Lie group $`G` act smoothly and properly on a manifold $`M`, preserving a closed two-form
$`\sigma` with a coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`, and let $`p \in M`
be a point at which $`\sigma` is nondegenerate, with stabilizer $`K` and moment value
$`\nu = \mu(p)`. By the Marle–Guillemin–Sternberg normal form
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Basic")}`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`)
a $`G`-invariant neighbourhood of $`p` is equivariantly symplectomorphic to an open subset of the
local model $`Y = G \times_K (\mathfrak{m}^* \times V)`, carrying $`\mu` to the moment map
$`\mu_Y [g, a, v] = \operatorname{Ad}^*_g (\nu + a \circ P + \mu_V(v) \circ R)` of the model, where
$`V` is the symplectic slice at $`p` and $`\mu_V` its quadratic moment map.

This file computes the level of $`\mu_Y` at $`\nu`, and hence the level $`\mu^{-1}(\nu)` near the
orbit of $`p`, when $`\nu` is fixed by the whole coadjoint action,
$`\operatorname{Ad}^*_g \nu = \nu` for every $`g \in G`: for instance $`\nu = 0`, or any value of
the moment map of a commutative group such as a torus, whose coadjoint action is trivial
({name}`TauCeti.Lie.coadjointRepresentation_eq_one`). Then $`\mu_Y [g, a, v] = \nu` exactly when the
fibre map takes the value $`\nu` at $`(a, v)`, which happens exactly when $`a = 0` and
$`\mu_V(v) = 0` ({name}`TauCeti.CotangentBundle.localModelMap_eq_iff`). So the level of the model is

$`\mu_Y^{-1}(\nu) = G \times_K (\{0\} \times \mu_V^{-1}(0))`

({forward}`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`). Near the orbit of $`p`
the level $`\mu^{-1}(\nu)` is carried onto it by the normal form, which intertwines $`\mu` with
$`\mu_Y` on its source (the last conjunct of
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Basic")}`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`,
and of
{name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Basic")}`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap`
in the direction out of the model): rewriting it with
{forward}`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`, a point $`x` near $`p`
lies on $`\mu^{-1}(\nu)` exactly when its image in the model is a class $`[g, 0, v]` with
$`\mu_V(v) = 0`. The hypotheses of that lemma hold there: $`K` acts on $`V` by linear
symplectomorphisms because it preserves the fibre form
({name}`TauCeti.CotangentBundle.mpullback_smul_localModelForm_eq_iff`), and $`P` is onto because it
has the section $`j`. In particular the level is in general not a submanifold: its singularities
near the orbit are those of the zero level of the quadratic moment map $`\mu_V` of the slice, the
cone $`|z_0| = |z_1|` for the circle acting on $`\mathbb{C}^2` with weights $`1` and $`-1`
({module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OppositeWeights`). This local
description of the level is the input from which the orbit-type pieces of singular reduced spaces
are built.

For the level $`\mu^{-1}(\nu)` itself the coadjoint-fixed hypothesis cannot be dropped: if
$`\operatorname{Ad}^*_g \nu \ne \nu`, the point $`g \cdot p` of the orbit lies in every invariant
neighbourhood of $`p` and has image $`[g, 0, 0]` in the model, but its momentum value
$`\operatorname{Ad}^*_g \nu` is not $`\nu`. At an arbitrary value the invariant object is instead
the preimage $`\mu^{-1}(O)` of the coadjoint orbit $`O` of $`\nu`, and it has the same description
near the zero section of the model when $`O` is embedded, for instance when $`O` is locally closed
and $`G` is σ-compact
({forward (full := TauCeti.CotangentBundle.exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding)}`exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding`):
for $`(a, v)` near $`0`, the value $`\mu_Y [g, a, v]` lies in $`O` exactly when $`a = 0` and
$`\mu_V(v) = 0`. Since $`\mu_Y` is equivariant, $`\mu_Y [g, a, v] \in O` exactly when
$`f (a, v) \in O`. The values $`f (a, v) = \nu + a \circ P + \mu_V(v) \circ R` lie in an affine
subspace $`\nu + S` that meets the tangent space $`\mathfrak{g} \cdot \nu` of $`O` at $`\nu` only in
$`\nu`, because $`\mathfrak{k}` and the image of $`j` lie in $`\mathfrak{g}_{\nu}`
({forward (full := TauCeti.CotangentBundle.coe_mem_stabilizer_coadjointRepresentation)}`coe_mem_stabilizer_coadjointRepresentation`,
{name}`TauCeti.Lie.groupLieAlgebraMap_mem_lieAnnihilator`); an embedded orbit meets such a slice
near $`\nu` only at $`\nu`
({name}`Module.Dual.eventually_eq_of_mem_range_orbitMap_coadjointRepresentation_of_sub_mem`,
{forward (full := TauCeti.CotangentBundle.eventually_localModelMap_eq_of_mem_range_orbitMap)}`eventually_localModelMap_eq_of_mem_range_orbitMap`).
Bates and Lerman likewise work with a locally closed orbit $`O` (p. 8).

## Main results

All declarations are in the namespace {name}`TauCeti.CotangentBundle`.

* {forward (full := TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_eq_iff)}`balancedProductInducedMomentMap_mk_eq_iff`,
  {forward (full := TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff)}`balancedProductInducedMomentMap_eq_iff`:
  the level of the moment map of the local model at a coadjoint-fixed value $`\nu` is
  $`G \times_K (\{0\} \times \mu_V^{-1}(0))`.
* {forward (full := TauCeti.CotangentBundle.coe_mem_stabilizer_coadjointRepresentation)}`coe_mem_stabilizer_coadjointRepresentation`:
  $`K` fixes the base value $`\nu` of the fibre map.
* {forward (full := TauCeti.CotangentBundle.eventually_localModelMap_eq_of_mem_range_orbitMap)}`eventually_localModelMap_eq_of_mem_range_orbitMap`:
  near $`0`, the fibre map meets an embedded coadjoint orbit through $`\nu` only at $`\nu`.
* {forward (full := TauCeti.CotangentBundle.exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding)}`exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding`:
  near the zero section, the preimage under the momentum map of the local model of an embedded
  coadjoint orbit through $`\nu` is $`G \times_K (\{0\} \times \mu_V^{-1}(0))`.

## References

* L. Bates, E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific J. Math.
  181 (1997), 201–229, §2 (the zero level of the local model, and p. 8 for the preimage of a
  locally closed coadjoint orbit).
* R. Sjamaar, E. Lerman, _Stratified symplectic spaces and reduction_, Ann. of Math. 134 (1991),
  375–422 (the local model of the zero level of a compact group action).
-/

public section

noncomputable section

open Function Filter Topology
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

/-! ### The level of the local model -/

variable (hμ) in
include hμ in
/-- *The level of the moment map of the local model, one class at a time.* Let {lean}`K` act on
{lean}`V` by linear symplectomorphisms, let the restriction of the fibre map $`f` to $`\mathfrak{k}`
be a moment map of $`(\mathfrak{m}^* \times V, \operatorname{pr}_V^* \omega)`, let {lean}`P` be onto
and let $`g \in G` fix {lean}`ν`, $`\operatorname{Ad}^*_g \nu = \nu`. Then the moment map
$`[g, a, v] \mapsto \operatorname{Ad}^*_g (\nu + a \circ P + \mu_V(v) \circ R)` of
$`G \times_K (\mathfrak{m}^* \times V)` takes the value {lean}`ν` at $`[g, a, v]` exactly when
$`a = 0` and $`\mu_V(v) = 0`. -/
theorem balancedProductInducedMomentMap_mk_eq_iff
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hP : Surjective P) (g : G)
    (hν : Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (z : StrongDual ℝ 𝔪 × V) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) z) =
        (ν : E →ₗ[ℝ] ℝ) ↔
      z.1 = 0 ∧ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV z.2 = 0 := by
  rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g hν, localModelMap_eq_iff hω hμ hP z]

variable (hμ) in
include hμ in
/-- *The level of the moment map of the local model at a coadjoint-fixed value* is
$`G \times_K (\{0\} \times \mu_V^{-1}(0))`: under the hypotheses of
{name}`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_eq_iff`, with {lean}`ν` fixed by
the whole coadjoint action of {lean}`G`, a point of $`G \times_K (\mathfrak{m}^* \times V)` lies on
the level {lean}`ν` of the moment map exactly when it is a class $`[g, 0, v]` with $`\mu_V(v) = 0`.
-/
theorem balancedProductInducedMomentMap_eq_iff
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hP : Surjective P)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :
    balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ↔ ∃ (g : G) (v : V),
      SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
        y = BalancedProduct.mk K (K.toRightTranslation g) (0, v) := by
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g z =>
    rw [balancedProductInducedMomentMap_mk_eq_iff hμ hω hP g (hν g)]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨g, z.2, h₂, by rw [← h₁]⟩, fun ⟨g', v, hv, h⟩ ↦ ?_⟩
    -- The classes `[g, z]` and `[g', 0, v]` agree, so `z = k • (0, v)` for some `k ∈ K`, and
    -- `μ_V(k • v) = Ad*_k μ_V(v) = 0`.
    obtain ⟨k, -, rfl⟩ := BalancedProduct.mk_eq_mk_iff.1 h
    refine ⟨smul_zero k, ?_⟩
    rw [Prod.smul_snd, ((ωV.isEquivariantMomentMap_linearActionMomentMap
      (I := 𝓘(ℝ, F)) hω).apply_smul k v), hv, map_zero]

omit [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] [FiniteDimensional ℝ V]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)] in
variable (hfK) in
include hfK in
/-- *The stabilizer fixes the base value of the fibre map.* If the fibre map of the local model is
{lean}`K`-equivariant, $`f(k \cdot z) = f(z) \circ \operatorname{Ad}_{k^{-1}}`, then {lean}`K` fixes
its value $`f 0 = \nu` under the coadjoint action. -/
theorem coe_mem_stabilizer_coadjointRepresentation (k : K) :
    (k : G) ∈ (Lie.coadjointRepresentation ℝ I G).stabilizer (ν : E →ₗ[ℝ] ℝ) := by
  refine Representation.mem_stabilizer.2 (LinearMap.ext fun ζ ↦ ?_)
  have h := DFunLike.congr_fun (hfK k 0) ζ
  rw [smul_zero, localModelMap_zero] at h
  exact (Lie.coadjointRepresentation_apply (I := I) (k : G) (ν : E →ₗ[ℝ] ℝ) ζ).trans h.symm

variable (hfK hμ) in
include hfK hμ in
/-- *Near $`0`, the fibre map of the local model meets an embedded coadjoint orbit only at
{lean}`ν`.* Let {lean}`K` act on {lean}`V` by linear symplectomorphisms, let the restriction of the
fibre map $`f` to $`\mathfrak{k}` be a momentum map of
$`(\mathfrak{m}^* \times V, \operatorname{pr}_V^* \omega)`, let {lean}`P` have a section {lean}`j`
whose image lies in $`\mathfrak{g}_{\nu}`, and let the orbit map
$`[g] \mapsto \operatorname{Ad}^*_g \nu`, read in a basis {lean}`b` of $`\mathfrak{g}`, be a
topological embedding. Then for $`z` near $`0`, the value $`f(z)` lies in the coadjoint orbit $`O`
of {lean}`ν` only when $`f z = \nu`.

The values $`f (a, v) - \nu = a \circ P + \mu_V(v) \circ R` lie in the subspace $`S` of the
$`\lambda` with $`\lambda(\xi) = \lambda(\iota(R(\xi)))` whenever $`P \xi = 0`, which meets the
tangent space $`\mathfrak{g} \cdot \nu` of $`O` only in $`0`, because $`\mathfrak{k}` and
$`j(\mathfrak{m})` lie in $`\mathfrak{g}_{\nu}`. So near {lean}`ν` the slice $`\nu + S` meets $`O`
only at {lean}`ν`
({name}`Module.Dual.eventually_eq_of_mem_range_orbitMap_coadjointRepresentation_of_sub_mem`). -/
theorem eventually_localModelMap_eq_of_mem_range_orbitMap
    [I.Boundaryless] {κ : Type*} (b : Module.Basis κ ℝ (GroupLieAlgebra I G))
    (hO : IsEmbedding fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer
        (ν : E →ₗ[ℝ] ℝ) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) o (b i))
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} (hj : ∀ m, P (j m) = m)
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0) :
    ∀ᶠ z in 𝓝 (0 : StrongDual ℝ 𝔪 × V), (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∈
        Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) →
      localModelMap ωV ν P R z = ν := by
  set ι := K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have hKν := coe_mem_stabilizer_coadjointRepresentation hfK
  -- Read `ν`, `P`, `R` and the fibre map `f` on `𝔤`, which is `E` by definition.
  set ν' : Module.Dual ℝ (GroupLieAlgebra I G) := (ν : E →ₗ[ℝ] ℝ)
  let P' : GroupLieAlgebra I G →ₗ[ℝ] 𝔪 := (P : E →ₗ[ℝ] 𝔪)
  let R' : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K :=
    (R : E →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K)
  let φ : StrongDual ℝ 𝔪 × V → Module.Dual ℝ (GroupLieAlgebra I G) := fun z ↦
    (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ)
  have hj' : ∀ m, P' (j m) = m := hj
  have hjν' : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν' ⁅j m, ζ⁆ = 0 := hjν
  have hφ (z : StrongDual ℝ 𝔪 × V) (ξ : GroupLieAlgebra I G) :
      φ z ξ = ν' ξ + z.1 (P' ξ) + SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV z.2 (R' ξ) :=
    localModelMap_apply ωV ν P R z ξ
  have hφι (z : StrongDual ℝ 𝔪 × V) (r : GroupLieAlgebra 𝓘(ℝ, F) K) :
      φ z (ι r) = ν' (ι r) + SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV z.2 r :=
    LinearMap.congr_fun (localModelMap_comp_eq_add_linearActionMomentMap hω hμ z) r
  -- `K` fixes `ν`, so `𝔨` lies in `𝔤_ν`.
  have hι (r : GroupLieAlgebra 𝓘(ℝ, F) K) (ζ : GroupLieAlgebra I G) : ν' ⁅ι r, ζ⁆ = 0 := by
    simpa using LinearMap.congr_fun ((mem_lieAnnihilator _ _).1
      (Lie.groupLieAlgebraMap_mem_lieAnnihilator (φ := K.subtype) hKν r)) ζ
  -- The subspace `S` of the covectors `λ` with `λ ξ = λ (ι (R ξ))` whenever `P ξ = 0`: the
  -- annihilator of the vectors `ξ - ι (R ξ)` with `P ξ = 0`.
  let S := ((LinearMap.ker P').map (LinearMap.id - (ι : _ →ₗ[ℝ] _) ∘ₗ R')).dualAnnihilator
  have hS (l : Module.Dual ℝ (GroupLieAlgebra I G)) :
      l ∈ S ↔ ∀ ξ, P' ξ = 0 → l ξ = l (ι (R' ξ)) := by
    simp [S, Submodule.mem_dualAnnihilator, sub_eq_zero]
  -- It contains `f (a, v) - ν = a ∘ P + μ_V(v) ∘ R`, since `f (a, v) ∘ ι = ν ∘ ι + μ_V(v)`.
  have hfS (z : StrongDual ℝ 𝔪 × V) : φ z - ν' ∈ S := (hS _).2 fun ξ hξ ↦ by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hφι, hφ, hξ, map_zero, add_zero]
    ring
  -- The values of `f` tend to `f 0 = ν` at `0`.
  have hlim : Tendsto (fun z i ↦ φ z (b i)) (𝓝 0) (𝓝 fun i ↦ ν' (b i)) := by
    have hc : Continuous fun z i ↦ φ z (b i) :=
      continuous_pi fun i ↦ (contDiff_localModelMap ωV ν P R).continuous.clm_apply continuous_const
    simpa only [φ, localModelMap_zero] using hc.tendsto 0
  have hev := Module.Dual.eventually_eq_of_mem_range_orbitMap_coadjointRepresentation_of_sub_mem b
    hO (S := S) ?hS hlim
  case hS =>
    -- `S` meets `𝔤 · ν` only in `0`: `⁅ξ, ν⁆` vanishes on `𝔨` and on `j(𝔪)`.
    intro ξ h
    refine LinearMap.ext fun η ↦ ?_
    have hηP : P' (η - j (P' η)) = 0 := by rw [map_sub, hj', sub_self]
    rw [LinearMap.zero_apply, show η = j (P' η) + (η - j (P' η)) from (add_sub_cancel _ _).symm,
      map_add, (hS _).1 h _ hηP]
    simp only [Module.Dual.lie_apply_eq_apply_lie, hjν', hι, add_zero]
  filter_upwards [hev] with z hz hzO
  exact ContinuousLinearMap.coe_injective (hz hzO (hfS z))

variable (hμ) in
include hμ in
/-- *Near the zero section, the local model meets the preimage of an embedded coadjoint orbit along
$`G \times_K (\{0\} \times \mu_V^{-1}(0))`.* Under the hypotheses of
{name}`TauCeti.CotangentBundle.eventually_localModelMap_eq_of_mem_range_orbitMap`, the class
$`[1, 0, 0]` has a {lean}`G`-invariant open neighbourhood $`T` in
$`G \times_K (\mathfrak{m}^* \times V)` on which the momentum map
$`\mu_Y [g, a, v] = \operatorname{Ad}^*_g (\nu + a \circ P + \mu_V(v) \circ R)` takes its values in
the coadjoint orbit $`O` of {lean}`ν` exactly at the classes $`[g, 0, v]` with $`\mu_V(v) = 0`.
Since $`\mu_Y` is equivariant, $`\mu_Y [g, a, v]` lies in $`O` exactly when $`f(a, v)` does, hence
for $`(a, v)` near $`0` exactly when $`f (a, v) = \nu`, that is, when $`a = 0` and $`\mu_V(v) = 0`
({name}`TauCeti.CotangentBundle.localModelMap_eq_iff`). -/
theorem exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding
    [I.Boundaryless] {κ : Type*} (b : Module.Basis κ ℝ (GroupLieAlgebra I G))
    (hO : IsEmbedding fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer
        (ν : E →ₗ[ℝ] ℝ) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) o (b i))
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} (hj : ∀ m, P (j m) = m)
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0) :
    ∃ T : Set (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)), IsOpen T ∧
      BalancedProduct.mk K (K.toRightTranslation 1) 0 ∈ T ∧ (∀ g : G, ∀ y ∈ T, g • y ∈ T) ∧
      ∀ y ∈ T, balancedProductInducedMomentMap G hfK y ∈
          Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ↔
        ∃ (g : G) (v : V), SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
          y = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v) := by
  have hP : Surjective P := fun m ↦ ⟨j m, hj m⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  obtain ⟨W, hWf, hW, hW0⟩ := eventually_nhds_iff.1
    (eventually_localModelMap_eq_of_mem_range_orbitMap hfK hμ b hO hω hj hjν)
  -- `T` is the image of `G × W`, open since `(g, z) ↦ [g, z]` is an open map.
  refine ⟨(fun x : G × (StrongDual ℝ 𝔪 × V) ↦
      BalancedProduct.mk K (K.toRightTranslation x.1) x.2) '' (Set.univ ×ˢ W),
    BalancedProduct.isOpenQuotientMap_mk_toRightTranslation.isOpenMap _ (isOpen_univ.prod hW),
    ⟨(1, 0), ⟨trivial, hW0⟩, rfl⟩, fun g ↦ ?_, ?_⟩
  · rintro _ ⟨⟨g', z⟩, ⟨-, hz⟩, rfl⟩
    exact ⟨(g * g', z), ⟨trivial, hz⟩, rfl⟩
  rintro _ ⟨⟨g, z⟩, ⟨-, hz⟩, rfl⟩
  dsimp only
  refine ⟨fun ⟨o, ho⟩ ↦ ?_, fun ⟨g', v, hv, h⟩ ↦ ?_⟩
  · -- `Ad*_g (f z)` lies on the orbit, hence so does `f z`, which is then `ν`.
    have hfO : (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∈
        Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) := by
      refine ⟨g⁻¹ • o, (Representation.orbitMap_smul _ _ g⁻¹ o).trans ?_⟩
      rw [ho, balancedProductInducedMomentMap_mk]
      exact Representation.inv_self_apply _ g _
    obtain ⟨h₁, h₂⟩ := (localModelMap_eq_iff hω hμ hP z).1 (hWf z hz hfO)
    exact ⟨g, z.2, h₂, by rw [← h₁]⟩
  · -- `μ_Y [g', 0, v] = Ad*_g' ν` lies on the orbit.
    rw [h, balancedProductInducedMomentMap_mk, (localModelMap_eq_iff hω hμ hP _).2 ⟨rfl, hv⟩]
    exact ⟨(g' : G ⧸ _), Representation.orbitMap_mk _ _ g'⟩
end TauCeti.CotangentBundle
