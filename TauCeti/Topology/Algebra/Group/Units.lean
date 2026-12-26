/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Polish
import scripts.DocRoles

set_option doc.verso true

/-!
# Separation, neighbourhoods, σ-compactness, countability and connectedness in a group of units

The units $`M^x` of a topological monoid $`M` carry the topology induced by
$`u \mapsto (u, u^{-1})`. This file records consequences of that definition.

* The units of a $`T_1` monoid form a $`T_1` space, without a continuity assumption on
  multiplication.
* Inversion on $`M^x` is continuous for any topology on $`M`: its coordinates in $`M \times M^{mop}`
  are $`u \mapsto u^{-1}` and $`u \mapsto u`. Mathlib obtains this only through
  {name}`Units.instIsTopologicalGroupOfContinuousMul`, which needs continuous multiplication on
  $`M`.
* {forward}`Units.continuous_conj_apply` gives continuity of conjugation of a fixed element by a
  variable unit when multiplication is continuous.
* The neighbourhood filter of a unit $`u` is the meet of the pullbacks of the neighbourhood filters
  of $`u` and of $`u^{-1}` along the coercion and the inverse coercion.  Concretely, a set is a
  neighbourhood of $`u` in $`M^x` exactly when it contains every unit $`v` with $`v` in a prescribed
  neighbourhood of $`u` and $`v^{-1}` in a prescribed neighbourhood of $`u^{-1}`.
* In a $`T_1` monoid with continuous multiplication, $`u \mapsto (u, u^{-1})` is a closed embedding,
  so the units of a σ-compact monoid are σ-compact and the units of a Polish monoid are Polish.
* Since $`u \mapsto (u, u^{-1})` is an embedding, the units of a second-countable monoid are second
  countable.
* In a group with zero with continuous inversion away from zero, the coercion $`G_0^x \to G_0` is a
  topological embedding, so a preconnected set of nonzero elements pulls back to a preconnected
  set of units.
* Whenever the coercion $`M^x \to M` is a topological embedding onto
  $`\{m \in M \mid \operatorname{IsUnit}(m)\}`, the set of units is path-connected if and only if
  the topological group $`M^x` is.
* A homomorphism from a group with continuous inversion into $`M^x` is continuous exactly when its
  values in $`M` are, since its inverses are its values at inverses. With
  {forward}`Units.instContinuousInv` this applies to homomorphisms out of $`M^x` for any topological
  monoid $`M`, for instance out of $`\operatorname{GL}(n, R)` for a commutative semiring $`R` with
  an arbitrary topology.
* The continuous multiplicative isomorphism {name}`ContinuousMulEquiv.piUnits`, from
  $`(\prod_i M_i)^x` to $`\prod_i M_i^x`, acts on values.

## Main results

* {forward}`Units.instT1Space`: the $`T_1` separation property for units.
* {forward}`Units.instContinuousInv`: inversion on $`M^x` is continuous.
* {forward}`Units.nhds_eq_comap_inf`: the neighbourhood filter of a unit.
* {forward}`Units.mem_nhds_iff`: the resulting membership criterion for neighbourhoods of a unit.
* {forward}`Units.instSigmaCompactSpace`: the units of a σ-compact monoid are σ-compact.
* {forward}`Units.instSecondCountableTopology`: the units of a second-countable monoid are second
  countable.
* {forward}`Units.instPolishSpace`: the units of a Polish monoid with continuous multiplication are
  Polish.
* {forward}`IsPreconnected.preimage_units_val`: preconnected sets of nonzero elements pull back to
  preconnected sets of units.
* {forward}`Topology.IsEmbedding.isPathConnected_isUnit_iff`: when the coercion $`M^x \to M` is an
  embedding, $`\{m \in M \mid \operatorname{IsUnit}(m)\}` is path-connected if and only if $`M^x`
  is.
* {forward}`MonoidHom.continuous_iff_continuous_val`,
  {forward}`MonoidHom.continuous_iff_continuous_val_subgroup`: continuity of a homomorphism into the
  units, or into a subgroup of them.
* {forward}`ContinuousMulEquiv.val_piUnits_apply`,
  {forward}`ContinuousMulEquiv.val_piUnits_symm_apply`: the evaluation lemmas of
  {name}`ContinuousMulEquiv.piUnits` and its inverse.
-/

public section

open Filter Topology

namespace Units

variable {M : Type*} [Monoid M] [TopologicalSpace M]

/-- The units of a $`T_1` monoid form a $`T_1` space. -/
@[to_additive /-- The additive units of a $`T_1` additive monoid form a $`T_1` space. -/]
instance instT1Space [T1Space M] : T1Space Mˣ :=
  t1Space_of_injective_of_continuous val_injective continuous_val

/-- *Inversion on the units is continuous*, for any topology on the monoid: the coordinates of
$`u \mapsto u^{-1}` in $`M \times M^{mop}` are $`u \mapsto u^{-1}` and $`u \mapsto u`. -/
@[to_additive /-- *Negation on the additive units is continuous*, for any topology on the
additive monoid: the coordinates of $`u \mapsto -u` are $`u \mapsto -u` and $`u \mapsto u`. -/]
instance instContinuousInv : ContinuousInv Mˣ where
  continuous_inv := Units.continuous_iff.2 ⟨continuous_coe_inv, continuous_val⟩

/-- *The neighbourhood filter of a unit* is the meet of the pullbacks of the neighbourhood
filters of the unit and of its inverse along the two coercions to {lean}`M`. -/
@[to_additive /-- *The neighbourhood filter of an additive unit* is the meet of the pullbacks of
the neighbourhood filters of the additive unit and of its negation along the two coercions to
{lean}`M`. -/]
theorem nhds_eq_comap_inf (u : Mˣ) :
    𝓝 u = (𝓝 (u : M)).comap val ⊓ (𝓝 (↑u⁻¹ : M)).comap (fun v : Mˣ ↦ (↑v⁻¹ : M)) := by
  have h := @nhds_inf Mˣ (.induced (val : Mˣ → M) ‹_›) (.induced (fun v : Mˣ ↦ (↑v⁻¹ : M)) ‹_›) u
  rwa [nhds_induced, nhds_induced, ← topology_eq_inf] at h

/-- *Neighbourhoods of a unit.* A set is a neighbourhood of {lean}`u` in $`M^x` exactly when it
contains every unit $`v` with $`v` in a prescribed neighbourhood of {lean}`u` and $`v^{-1}` in a
prescribed neighbourhood of $`u^{-1}`. -/
@[to_additive /-- *Neighbourhoods of an additive unit.*  A set is a neighbourhood of {lean}`u` in
{lean}`AddUnits M` exactly when it contains every additive unit $`v` with $`v` in a prescribed
neighbourhood of {lean}`u` and $`-v` in a prescribed neighbourhood of $`-u`. -/]
theorem mem_nhds_iff {u : Mˣ} {s : Set Mˣ} :
    s ∈ 𝓝 u ↔ ∃ t ∈ 𝓝 (u : M), ∃ t' ∈ 𝓝 (↑u⁻¹ : M),
      ∀ v : Mˣ, (v : M) ∈ t → (↑v⁻¹ : M) ∈ t' → v ∈ s := by
  simp only [nhds_eq_comap_inf, mem_inf_iff_superset, mem_comap]
  constructor
  · rintro ⟨_, ⟨t, ht, hts⟩, _, ⟨t', ht', hts'⟩, h⟩
    exact ⟨t, ht, t', ht', fun v hv hv' ↦ h ⟨hts hv, hts' hv'⟩⟩
  · rintro ⟨t, ht, t', ht', h⟩
    exact ⟨_, ⟨t, ht, subset_rfl⟩, _, ⟨t', ht', subset_rfl⟩, fun v hv ↦ h v hv.1 hv.2⟩

/-- *The units of a σ-compact monoid are σ-compact.* In a $`T_1` monoid with continuous
multiplication, $`u \mapsto (u, u^{-1})` is a closed embedding of $`M^x` into the σ-compact space
$`M \times M`. -/
@[to_additive /-- The additive units of a σ-compact additive monoid are σ-compact. -/]
instance instSigmaCompactSpace [T1Space M] [ContinuousMul M] [SigmaCompactSpace M] :
    SigmaCompactSpace Mˣ :=
  ((Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    isClosedEmbedding_embedProduct |>.sigmaCompactSpace

/-- *The units of a second-countable monoid are second countable.* The map $`u \mapsto (u, u^{-1})`
is an embedding of $`M^x` into $`M \times M^{mop}`, which is homeomorphic to the second-countable
space $`M \times M`. -/
@[to_additive /-- The additive units of a second-countable additive monoid are second
countable. -/]
instance instSecondCountableTopology [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  ((Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm).isEmbedding.comp
    isEmbedding_embedProduct |>.secondCountableTopology

/-- *The units of a Polish monoid form a Polish space.* In a Polish monoid with continuous
multiplication, $`u \mapsto (u, u^{-1})` is a closed embedding of $`M^x` into the Polish space
$`M \times M`. -/
@[to_additive /-- The additive units of a Polish additive monoid with continuous addition form a
Polish space. -/]
instance instPolishSpace [ContinuousMul M] [PolishSpace M] : PolishSpace Mˣ :=
  ((Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    isClosedEmbedding_embedProduct |>.polishSpace

/-- Conjugation of a fixed element depends continuously on the unit. -/
theorem continuous_conj_apply [ContinuousMul M] (y : M) :
    Continuous fun a : Mˣ ↦ a.val * y * ↑(a⁻¹) :=
  (continuous_val.mul continuous_const).mul continuous_coe_inv

end Units

/-- *Continuity into the units of a topological monoid*: a homomorphism from a group with continuous
inversion into $`M^x` is continuous for the units topology exactly when its values in {lean}`M` are
continuous, since $`\rho(g)^{-1} = \rho(g^{-1})`. -/
@[to_additive /-- *Continuity into the additive units of a topological additive monoid*: a
homomorphism from an additive group with continuous negation into {lean}`AddUnits M` is continuous
exactly when its values in {lean}`M` are continuous, since $`-\rho(g) = \rho(-g)`. -/]
theorem MonoidHom.continuous_iff_continuous_val {G M : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] [Monoid M] [TopologicalSpace M] (ρ : G →* Mˣ) :
    Continuous ρ ↔ Continuous fun g => (ρ g : M) := by
  refine ⟨fun h => Units.continuous_val.comp h, fun h => Units.continuous_iff.2 ⟨h, ?_⟩⟩
  exact (h.comp continuous_inv).congr fun g => by rw [Function.comp_apply, map_inv]

/-- A homomorphism into a subgroup $`H \le M^x` is continuous exactly when its values in {lean}`M`
are. -/
theorem MonoidHom.continuous_iff_continuous_val_subgroup {G M : Type*} [Group G]
    [TopologicalSpace G] [ContinuousInv G] [Monoid M] [TopologicalSpace M] {H : Subgroup Mˣ}
    (ρ : G →* H) : Continuous ρ ↔ Continuous fun g => ((ρ g : Mˣ) : M) :=
  continuous_induced_rng.trans (H.subtype.comp ρ).continuous_iff_continuous_val

/-- *Preconnected sets of nonzero elements pull back to preconnected sets of units.*  In a group
with zero whose inversion is continuous away from zero, the coercion from the units is a
topological embedding, so the units lying over a preconnected set of nonzero elements form a
preconnected set. -/
theorem IsPreconnected.preimage_units_val {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀]
    [ContinuousInv₀ G₀] {s : Set G₀} (hs : IsPreconnected s) (h0 : 0 ∉ s) :
    IsPreconnected ((Units.val : G₀ˣ → G₀) ⁻¹' s) := by
  rwa [← Units.isEmbedding_val₀.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset
    fun x hx ↦ ⟨Units.mk0 x (ne_of_mem_of_not_mem hx h0), rfl⟩]

namespace Topology

/-- In a topological monoid {lean}`M` whose unit inclusion {lean}`Units.val : Mˣ → M` is an
embedding (for example, a normed ring with summable geometric series or a topological monoid with
open units), the set {lean}`{m : M | IsUnit m}` of invertible elements is path-connected if and only
if the topological group $`M^x` is path-connected. -/
theorem IsEmbedding.isPathConnected_isUnit_iff {M : Type*} [Monoid M] [TopologicalSpace M]
    (h : IsEmbedding (Units.val : Mˣ → M)) :
    IsPathConnected {m : M | IsUnit m} ↔ PathConnectedSpace Mˣ := by
  have hrange : (Units.val : Mˣ → M) '' Set.univ = {m : M | IsUnit m} := by
    ext m
    exact ⟨fun ⟨u, _, hu⟩ ↦ hu ▸ u.isUnit, fun hm ↦ ⟨hm.unit, Set.mem_univ _, hm.unit_spec⟩⟩
  rw [← hrange, ← h.isInducing.isPathConnected_iff, pathConnectedSpace_iff_univ]

end Topology

namespace ContinuousMulEquiv

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] [∀ i, TopologicalSpace (M i)]

/-- The coordinates of {lean}`ContinuousMulEquiv.piUnits x` are the coordinates of the unit
{lean}`x` of the product. -/
@[to_additive (attr := simp) /-- The coordinates of {lean}`ContinuousAddEquiv.piAddUnits x` are the
coordinates of the additive unit {lean}`x` of the product. -/]
theorem val_piUnits_apply (x : (Π i, M i)ˣ) (i : ι) :
    ((piUnits x i : (M i)ˣ) : M i) = (x : Π i, M i) i :=
  (rfl)

/-- The inverse of {name}`ContinuousMulEquiv.piUnits` assembles the values of a family of units. -/
@[to_additive (attr := simp) /-- The inverse of {name}`ContinuousAddEquiv.piAddUnits` assembles the
values of a family of additive units. -/]
theorem val_piUnits_symm_apply (y : Π i, (M i)ˣ) :
    ((piUnits.symm y : (Π i, M i)ˣ) : Π i, M i) = fun i ↦ (y i : M i) :=
  (rfl)

end ContinuousMulEquiv
