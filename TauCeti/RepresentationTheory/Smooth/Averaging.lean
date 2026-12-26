/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.RepresentationTheory.Invariants
import TauCeti.Algebra.Module.NatInt
import scripts.DocRoles

set_option doc.verso true

/-!
# The averaging projector onto the invariants of a compact group

Let $`K` be a compact group with separately continuous multiplication, $`A` a commutative ring in
which $`K` has invertible pro-order ({name}`TauCeti.HasUnitProOrder` for $`A` and $`K`: every open
subgroup has index invertible in $`A`), and $`\sigma` a smooth representation of $`K` on an
$`A`-module $`V`. Every vector $`v` has an open stabilizer, hence a finite orbit, and the *averaging
projector* {forward}`Representation.smoothAverage` σ hK sends $`v` to the barycentre
$`|K v|^{-1} \cdot \sum_{w \in K v} w` of its orbit. For every open subgroup $`H` fixing $`v` it is
given by the familiar formula $`[K : H]^{-1} \cdot \sum_{q \in K / H} \sigma q v`, so it agrees with
the average over any finite quotient through which $`v` sees the action, and with Mathlib's
{name}`Representation.averageMap` for a finite discrete group.

For a locally profinite group $`G`, a smooth representation $`\rho` and a compact open subgroup $`U`
of invertible pro-order, {name}`Representation.smoothAverage` applied to the restriction ρ.comp
U.subtype of $`\rho` to $`U` and hU is the projector $`e_U` of Bernstein's notes onto $`V^U`.

## Main definitions

* {forward}`Representation.smoothAverage` σ hK: the averaging projector $`e_K`, an $`A`-linear map
  from $`V` to $`V`.

## Main results

* {forward}`Representation.smoothAverage_apply_of_le`,
  {forward}`Representation.smoothAverage_apply_eq_relNorm`:
  $`e_K(v) = [K : H]^{-1} \cdot \sum_{q \in K / H} \sigma(q)(v) = [K : H]^{-1} \cdot \operatorname{relNorm}(\sigma, H, v)`
  for every open subgroup $`H` fixing $`v`.
* {forward}`Representation.isProj_smoothAverage`, {forward}`Representation.range_smoothAverage`:
  $`e_K` is a projection onto the invariants $`V^K`, and it is idempotent
  ({forward}`Representation.smoothAverage_smoothAverage`,
  {forward}`Representation.smoothAverage_comp_smoothAverage`).
* {forward}`Representation.smoothAverage_apply_apply`,
  {forward}`Representation.apply_smoothAverage_apply`: $`e_K(\sigma(k)(v)) = e_K(v)` and
  $`\sigma(k)(e_K(v)) = e_K(v)`, also as identities of linear maps
  ({forward}`Representation.smoothAverage_comp`, {forward}`Representation.comp_smoothAverage`).
* {forward}`Representation.ker_smoothAverage`: the kernel of $`e_K` is the span of the vectors
  $`\sigma k x - x`.
* {forward}`Representation.relNorm_apply_eq_zero_of_mem_coinvariantsKer`: so a vector of that span
  fixed by an open subgroup $`H` has zero relative norm over $`H`.
* {forward}`Representation.IntertwiningMap.map_smoothAverage`: $`e_K` commutes with intertwining
  maps, in particular with every linear endomorphism commuting with the action
  ({forward}`Representation.commute_smoothAverage`).
* {forward}`Representation.map_smoothAverage_of_forall_apply_eq`: a linear map constant on the orbit
  of $`v` does not see the average of $`v`.
* {forward}`Representation.map_apply_smoothAverage_of_factor`: for a $`C`-invariant linear map
  $`\varphi`, $`e_C` drops out of $`\varphi(\rho(t)(e_C(v)))` whenever every $`c \in C` factors as
  $`a \cdot b` with $`t a t^{-1} \in C` and $`\rho b v = v`.
* {forward}`Representation.isSelfAdjoint_smoothAverage`: $`e_K` is self-adjoint
  ({name}`LinearMap.IsSelfAdjoint`) for every $`\sigma`-invariant sesquilinear form.
* {forward}`Representation.IntertwiningMap.invariantsMap_surjective`: a surjective intertwining map
  out of a smooth representation is surjective on $`K`-invariants, so $`K`-invariants are exact.
* {forward}`Representation.smoothAverage_smoothAverage_subgroup`,
  {forward}`Representation.smoothAverage_subgroup_smoothAverage`,
  {forward}`Representation.smoothAverage_comp_smoothAverage_subgroup`,
  {forward}`Representation.smoothAverage_subgroup_comp_smoothAverage`: for a compact subgroup $`H`
  of invertible pro-order, $`e_K e_H = e_H e_K = e_K`.
* {forward}`Representation.smoothAverage_eq_averageMap`: for a finite group of invertible order
  (with any topology for which $`\sigma` is smooth), $`e_K` is Mathlib's
  {name}`Representation.averageMap`.
* {forward}`Representation.smoothAverage_apply_comm_of_mem_normalizer`,
  {forward}`Representation.smoothAverage_apply_comm_of_normal`: $`e_C` commutes with $`\rho g`
  whenever $`g` normalizes $`C` (in particular when $`C` is normal).

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, p. 11, and Proposition 6(1), p. 14.

{forward}`Representation.map_smoothAverage_of_forall_apply_eq` and
{forward}`Representation.isSelfAdjoint_smoothAverage` are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
[src/Lib/Adelic/Hecke/ClassSums.lean][ClassSums] (the source's lemma on the adjoint of the compact
mean). {forward}`Representation.map_apply_smoothAverage_of_factor` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC),
[src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
(averaging-invariance step in the source's theorem on the existence of sorted exponents).

[ClassSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Hecke/ClassSums.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Set

namespace Representation

variable {A K V W : Type*} [CommRing A] [Group K] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Compact

variable [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K]
  (σ : Representation A K V) [IsSmooth σ] (hK : TauCeti.HasUnitProOrder A K)

omit [IsSmooth σ] in
include hK in
/-- The barycentre of the orbit of {lean}`v` is given by the averaging formula over the cosets of
any open subgroup fixing {lean}`v`. -/
private theorem orbitAverage_eq {H : Subgroup K} (hH : IsOpen (H : Set K)) {v : V}
    (hv : H ≤ σ.stabilizer v) :
    Ring.inverse (Nat.card (range fun k : K ↦ σ k v) : A) • ∑ᶠ w ∈ range fun k : K ↦ σ k v, w =
      Ring.inverse (H.index : A) • ∑ᶠ q : K ⧸ H, σ q.out v := by
  have := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (σ.stabilizer v).FiniteIndex := Subgroup.finiteIndex_of_le hv
  rw [natCard_range_eq_index_stabilizer, finsum_mem_range_eq_finsum_out, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← relNorm_apply, ← relNorm_apply,
    inverse_index_smul_relNorm_apply_of_le σ hv (hK.isUnit_index hH) fun h ↦
      mem_stabilizer.1 h.property]

/-- *The averaging projector* of a smooth representation of a compact group whose pro-order is
invertible in {lean}`A`: it sends $`v` to the barycentre $`|K v|^{-1} \cdot \sum_{w \in K v} w` of
its orbit, which is finite since the stabilizer of $`v` is open. -/
noncomputable def smoothAverage : V →ₗ[A] V where
  toFun v :=
    Ring.inverse (Nat.card (range fun k : K ↦ σ k v) : A) • ∑ᶠ w ∈ range fun k : K ↦ σ k v, w
  map_add' v w := by
    have hH := (IsSmooth.isOpen_stabilizer (ρ := σ) v).inter
      (IsSmooth.isOpen_stabilizer (ρ := σ) w)
    let H := σ.stabilizer v ⊓ σ.stabilizer w
    have := H.quotient_finite_of_isOpen hH
    have hv : H ≤ σ.stabilizer v := inf_le_left
    have hw : H ≤ σ.stabilizer w := inf_le_right
    rw [orbitAverage_eq σ hK hH hv, orbitAverage_eq σ hK hH hw,
      orbitAverage_eq σ hK hH (H := H) (σ.le_stabilizer_add v w),
      ← smul_add, ← finsum_add_distrib (toFinite _) (toFinite _)]
    simp only [map_add]
  map_smul' c v := by
    have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
    simp only [RingHom.id_apply]
    rw [orbitAverage_eq σ hK hH le_rfl, orbitAverage_eq σ hK hH (σ.le_stabilizer_smul c v),
      smul_comm c]
    simp only [finsum_eq_sum_of_fintype, map_smul, Finset.smul_sum]

/-- The averaging projector sends {lean}`v` to the barycentre of its orbit. -/
theorem smoothAverage_apply (v : V) :
    σ.smoothAverage hK v =
      Ring.inverse (Nat.card (range fun k : K ↦ σ k v) : A) • ∑ᶠ w ∈ range fun k : K ↦ σ k v, w :=
  (rfl)

/-- *Independence of the subgroup.* For every open subgroup {lean}`H` fixing {lean}`v`, the average
of {lean}`v` is $`[K : H]^{-1} \cdot \sum_{q \in K / H} \sigma q v`. -/
theorem smoothAverage_apply_of_le {H : Subgroup K} (hH : IsOpen (H : Set K)) {v : V}
    (hv : H ≤ σ.stabilizer v) :
    σ.smoothAverage hK v = Ring.inverse (H.index : A) • ∑ᶠ q : K ⧸ H, σ q.out v :=
  orbitAverage_eq σ hK hH hv

/-- The averaging projector in terms of the relative norm: for every open subgroup {lean}`H` fixing
{lean}`v`, $`e_K(v) = [K : H]^{-1} \cdot \operatorname{relNorm}(\sigma, H, v)`. -/
theorem smoothAverage_apply_eq_relNorm {H : Subgroup K} [Fintype (K ⧸ H)]
    (hH : IsOpen (H : Set K)) {v : V} (hv : H ≤ σ.stabilizer v) :
    σ.smoothAverage hK v = Ring.inverse (H.index : A) • relNorm σ H v := by
  rw [σ.smoothAverage_apply_of_le hK hH hv, finsum_eq_sum_of_fintype, relNorm_apply]

/-- The average of a vector is invariant. -/
theorem smoothAverage_apply_mem_invariants (v : V) : σ.smoothAverage hK v ∈ invariants σ := by
  intro k
  rw [σ.smoothAverage_apply_eq_relNorm hK (IsSmooth.isOpen_stabilizer v) le_rfl, map_smul,
    relNorm_apply_eq_self σ (fun h ↦ mem_stabilizer.1 h.property) k]

/-- The group acts trivially on the average of a vector. -/
@[simp]
theorem apply_smoothAverage_apply (k : K) (v : V) :
    σ k (σ.smoothAverage hK v) = σ.smoothAverage hK v :=
  σ.smoothAverage_apply_mem_invariants hK v k

/-- The averaging projector fixes the invariant vectors. -/
theorem smoothAverage_apply_of_mem_invariants {v : V} (hv : v ∈ invariants σ) :
    σ.smoothAverage hK v = v := by
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  rw [σ.smoothAverage_apply_eq_relNorm hK hH le_rfl, relNorm_apply_of_forall_apply_eq σ hv,
    Ring.inverse_natCast_smul_nsmul (hK.isUnit_index hH)]

/-- The averaging projector is a projection onto the invariants. -/
theorem isProj_smoothAverage : LinearMap.IsProj (invariants σ) (σ.smoothAverage hK) :=
  ⟨σ.smoothAverage_apply_mem_invariants hK, fun _ ↦ σ.smoothAverage_apply_of_mem_invariants hK⟩

/-- The range of the averaging projector is the submodule of invariants. -/
@[simp]
theorem range_smoothAverage : LinearMap.range (σ.smoothAverage hK) = invariants σ :=
  (σ.isProj_smoothAverage hK).range

/-- The averaging projector is idempotent. -/
@[simp]
theorem smoothAverage_smoothAverage (v : V) :
    σ.smoothAverage hK (σ.smoothAverage hK v) = σ.smoothAverage hK v :=
  σ.smoothAverage_apply_of_mem_invariants hK (σ.smoothAverage_apply_mem_invariants hK v)

/-- The averaging projector is idempotent, as an identity of linear maps: $`e_K \circ e_K = e_K`. -/
@[simp]
theorem smoothAverage_comp_smoothAverage :
    σ.smoothAverage hK ∘ₗ σ.smoothAverage hK = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_smoothAverage hK)

/-- The averaging projector does not see the action: {lean}`v` and {lean}`σ k v` have the same
orbit. -/
@[simp]
theorem smoothAverage_apply_apply (k : K) (v : V) :
    σ.smoothAverage hK (σ k v) = σ.smoothAverage hK v := by
  have : (range fun g : K ↦ σ g (σ k v)) = range fun g : K ↦ σ g v := by
    conv_rhs => rw [← (Equiv.mulRight k).surjective.range_comp]
    congr 1
    funext g
    simp only [Function.comp_apply, Equiv.coe_mulRight, map_mul, mul_apply_eq_comp]
  rw [smoothAverage_apply, smoothAverage_apply, this]

/-- The difference between the average of a vector and the vector lies in the span of the
vectors $`\sigma k x - x`. -/
theorem smoothAverage_apply_sub_mem_ker (v : V) :
    σ.smoothAverage hK v - v ∈ Coinvariants.ker σ := by
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  have h := Submodule.smul_mem _ (Ring.inverse ((σ.stabilizer v).index : A))
    (relNorm_sub_index_nsmul_mem (ρ := σ) (H := σ.stabilizer v) v)
  rwa [smul_sub, Ring.inverse_natCast_smul_nsmul (hK.isUnit_index hH),
    ← σ.smoothAverage_apply_eq_relNorm hK hH le_rfl] at h

/-- The kernel of the averaging projector is the span of the vectors $`\sigma k x - x`. -/
@[simp]
theorem ker_smoothAverage : LinearMap.ker (σ.smoothAverage hK) = Coinvariants.ker σ := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.2 ?_)
  · simpa [LinearMap.mem_ker.1 hv] using
      Submodule.neg_mem _ (σ.smoothAverage_apply_sub_mem_ker hK v)
  · rintro _ ⟨⟨k, x⟩, rfl⟩
    simp

include hK in
/-- A vector fixed by an open subgroup {lean}`H` and lying in the span of the vectors
$`\sigma k x - x` has zero relative norm over {lean}`H`: the relative norm is $`[K : H]` times the
average, which vanishes. -/
theorem relNorm_apply_eq_zero_of_mem_coinvariantsKer {H : Subgroup K} [Fintype (K ⧸ H)]
    (hH : IsOpen (H : Set K)) {v : V} (hvH : H ≤ σ.stabilizer v) (hv : v ∈ Coinvariants.ker σ) :
    relNorm σ H v = 0 := by
  rw [← ker_smoothAverage σ hK, LinearMap.mem_ker,
    σ.smoothAverage_apply_eq_relNorm hK hH hvH] at hv
  exact (hK.isUnit_index hH).ringInverse.smul_eq_zero.1 hv

/-- The averaging projector commutes with intertwining maps between smooth representations. -/
theorem IntertwiningMap.map_smoothAverage {ρ : Representation A K W} [IsSmooth ρ]
    (f : σ.IntertwiningMap ρ) (v : V) :
    f (σ.smoothAverage hK v) = ρ.smoothAverage hK (f v) := by
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  rw [σ.smoothAverage_apply_eq_relNorm hK hH le_rfl,
    ρ.smoothAverage_apply_eq_relNorm hK hH (f.stabilizer_le v), map_smul, relNorm_apply,
    relNorm_apply, map_sum]
  simp only [f.isIntertwining]

/-- The averaging projector absorbs the action on the right, as an identity of linear maps:
$`e_K \circ \sigma k = e_K`. -/
@[simp]
theorem smoothAverage_comp (k : K) : σ.smoothAverage hK ∘ₗ σ k = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_apply_apply hK k)

/-- The averaging projector absorbs the action on the left, as an identity of linear maps:
$`\sigma k \circ e_K = e_K`. -/
@[simp]
theorem comp_smoothAverage (k : K) : σ k ∘ₗ σ.smoothAverage hK = σ.smoothAverage hK :=
  LinearMap.ext (σ.apply_smoothAverage_apply hK k)

/-- The averaging projector commutes with every linear endomorphism commuting with the action. -/
theorem commute_smoothAverage {f : Module.End A V} (hf : ∀ k, Commute f (σ k)) :
    Commute f (σ.smoothAverage hK) :=
  LinearMap.ext (IntertwiningMap.map_smoothAverage σ hK ⟨f, fun k ↦ (hf k).eq⟩)

variable {σ} in
include hK in
/-- *Invariants of invertible pro-order are exact on the right*: a surjective intertwining map
out of a smooth representation maps $`V^K` onto $`W^K`, since it commutes with the averaging
projector $`e_K`. -/
theorem IntertwiningMap.invariantsMap_surjective {ρ : Representation A K W}
    (f : σ.IntertwiningMap ρ) (hf : Function.Surjective f) :
    Function.Surjective f.invariantsMap := by
  have := IsSmooth.of_surjective f hf
  rintro ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := hf w
  refine ⟨⟨σ.smoothAverage hK v, σ.smoothAverage_apply_mem_invariants hK v⟩, Subtype.ext ?_⟩
  rw [coe_invariantsMap_apply, Subtype.coe_mk, Subtype.coe_mk, map_smoothAverage σ hK,
    ρ.smoothAverage_apply_of_mem_invariants hK hw]

/-- *Nested averages.* For a compact subgroup {lean}`H` of invertible pro-order, averaging over
{lean}`H` and then over {lean}`K` is averaging over {lean}`K`. -/
@[simp]
theorem smoothAverage_smoothAverage_subgroup (H : Subgroup K) [CompactSpace H]
    (hH : TauCeti.HasUnitProOrder A H) (v : V) :
    σ.smoothAverage hK (smoothAverage (σ.comp H.subtype) hH v) = σ.smoothAverage hK v := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_smoothAverage]
  exact σ.coinvariantsKer_comp_le H.subtype
    (smoothAverage_apply_sub_mem_ker (σ.comp H.subtype) hH v)

/-- *Nested averages.* For a compact subgroup {lean}`H` of invertible pro-order, averaging over
{lean}`K` and then over {lean}`H` is averaging over {lean}`K`. -/
@[simp]
theorem smoothAverage_subgroup_smoothAverage (H : Subgroup K) [CompactSpace H]
    (hH : TauCeti.HasUnitProOrder A H) (v : V) :
    smoothAverage (σ.comp H.subtype) hH (σ.smoothAverage hK v) = σ.smoothAverage hK v :=
  smoothAverage_apply_of_mem_invariants (σ.comp H.subtype) hH
    fun h ↦ σ.smoothAverage_apply_mem_invariants hK v h

/-- *Nested averages*, as an identity of linear maps: $`e_K \circ e_H = e_K`. -/
@[simp]
theorem smoothAverage_comp_smoothAverage_subgroup (H : Subgroup K) [CompactSpace H]
    (hH : TauCeti.HasUnitProOrder A H) :
    σ.smoothAverage hK ∘ₗ smoothAverage (σ.comp H.subtype) hH = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_smoothAverage_subgroup hK H hH)

/-- *Nested averages*, as an identity of linear maps: $`e_H \circ e_K = e_K`. -/
@[simp]
theorem smoothAverage_subgroup_comp_smoothAverage (H : Subgroup K) [CompactSpace H]
    (hH : TauCeti.HasUnitProOrder A H) :
    smoothAverage (σ.comp H.subtype) hH ∘ₗ σ.smoothAverage hK = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_subgroup_smoothAverage hK H hH)

/-- A linear map that is constant on the orbit of {lean}`v` takes the same value at {lean}`v` and at
its average. -/
theorem map_smoothAverage_of_forall_apply_eq {W' : Type*} [AddCommMonoid W'] [Module A W']
    (φ : V →ₗ[A] W') {v : V} (hφ : ∀ k, φ (σ k v) = φ v) :
    φ (σ.smoothAverage hK v) = φ v := by
  -- average over the cosets of the stabilizer `H` of `v`: each of the `[K : H]` terms is `φ v`
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  have := (σ.stabilizer v).quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (K ⧸ σ.stabilizer v)
  rw [smoothAverage_apply_of_le σ hK hH le_rfl, map_smul, finsum_eq_sum_of_fintype, map_sum]
  simp only [hφ, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Ring.inverse_natCast_smul_nsmul (hK.isUnit_index hH) _

/-- *The average is self-adjoint* for every {lean}`σ`-invariant sesquilinear form {lean}`B`:
$`B(e_K(x), y) = B(x, e_K(y))` for all $`x, y`, stated with {name}`LinearMap.IsSelfAdjoint` for
{lean}`B.flip`, which is linear in its first argument. No positivity of {lean}`B` is needed. -/
theorem isSelfAdjoint_smoothAverage [StarRing A] (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ k x y, B (σ k x) (σ k y) = B x y) : B.flip.IsSelfAdjoint (σ.smoothAverage hK) := by
  intro y x
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  symm
  -- Both sides are `B (e_K x) (e_K y)`: in each variable `B` against an invariant vector is
  -- constant on orbits. In the first variable pass to the linear map `x ↦ star (B x (e_K y))`.
  have h_right : B (σ.smoothAverage hK x) (σ.smoothAverage hK y) = B (σ.smoothAverage hK x) y :=
    σ.map_smoothAverage_of_forall_apply_eq hK (B (σ.smoothAverage hK x)) fun k ↦ by
      conv_lhs => rw [← σ.apply_smoothAverage_apply hK k x]
      exact hB k _ y
  let ψ : V →ₗ[A] A := (starLinearEquiv A).toLinearMap ∘ₛₗ B.flip (σ.smoothAverage hK y)
  have hψ (z : V) : ψ z = star (B z (σ.smoothAverage hK y)) := by simp [ψ]
  have h_left := σ.map_smoothAverage_of_forall_apply_eq hK ψ (v := x) fun k ↦ by
    rw [hψ, hψ]
    conv_lhs => rw [← σ.apply_smoothAverage_apply hK k y]
    rw [hB k x]
  rw [hψ, hψ, star_inj] at h_left
  rw [← h_right, h_left]

/-- Averaging a vector in a subrepresentation {lean}`W` over {lean}`K` remains in {lean}`W`. Adapted
from grh-lean ([src/Lib/LocalGL/Iwahori/ParahoricStructure.lean][ParahoricStructure], the source's
lemma that the compact mean lies in the cyclic span, Apache 2.0, Copyright 2026 Anthropic PBC).

[ParahoricStructure]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean
-/
theorem smoothAverage_apply_mem (W : Subrepresentation σ) {v : V} (hv : v ∈ W) :
    σ.smoothAverage hK v ∈ W := by
  have h0 : W.toSubmodule.mkQ (σ.smoothAverage hK v) = 0 := by
    rw [σ.map_smoothAverage_of_forall_apply_eq hK W.toSubmodule.mkQ fun k ↦ by
      simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact W.toSubmodule.sub_mem (W.apply_mem_toSubmodule k hv) hv]
    exact (Submodule.Quotient.mk_eq_zero W.toSubmodule).mpr hv
  exact (Submodule.Quotient.mk_eq_zero W.toSubmodule).mp h0

end Compact

/-- If {lean}`φ : V →ₗ[A] W'` is {lean}`C`-invariant, $`t : G`, and every $`c \in C` factors as
$`c = a \cdot b` with $`t \cdot a \cdot t^{-1} \in C` and $`\rho b v = v`, then the averaging
projector $`e_C` drops out of $`\varphi(\rho(t)(e_C(v)))`. -/
theorem map_apply_smoothAverage_of_factor {G W' : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [AddCommMonoid W'] [Module A W']
    (ρ : Representation A G V) [IsSmooth ρ] (C : Subgroup G) [CompactSpace C]
    (hC : TauCeti.HasUnitProOrder A C) (φ : V →ₗ[A] W')
    (hφ : ∀ c ∈ C, ∀ w : V, φ (ρ c w) = φ w) {t : G} {v : V}
    (ht : ∀ c ∈ C, ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ ρ b v = v) :
    φ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = φ (ρ t v) := by
  refine map_smoothAverage_of_forall_apply_eq (ρ.comp C.subtype) hC (φ ∘ₗ ρ t) fun c ↦ ?_
  obtain ⟨a, b, hcab, ha, hb⟩ := ht c.val c.property
  have hmul : t * c.val = (t * a * t⁻¹) * t * b := by
    rw [hcab]; group
  calc
    (φ ∘ₗ ρ t) ((ρ.comp C.subtype) c v)
        = φ (ρ (t * c.val) v) := by simp [map_mul]
    _ = φ (ρ (t * a * t⁻¹) (ρ t v)) := by simp [hmul, map_mul, hb]
    _ = (φ ∘ₗ ρ t) v := hφ _ ha (ρ t v)

/-- If {lean}`g` normalizes {lean}`C`, then the averaging projector $`e_C` commutes with
{lean}`ρ g`. -/
theorem smoothAverage_apply_comm_of_mem_normalizer {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (ρ : Representation A G V) [IsSmooth ρ] (C : Subgroup G)
    [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C) {g : G}
    (hg : g ∈ Subgroup.normalizer (C : Set G)) (v : V) :
    smoothAverage (ρ.comp C.subtype) hC (ρ g v) = ρ g (smoothAverage (ρ.comp C.subtype) hC v) := by
  have h1 := map_apply_smoothAverage_of_factor ρ C hC (smoothAverage (ρ.comp C.subtype) hC)
    (fun c hc w ↦ smoothAverage_apply_apply (ρ.comp C.subtype) hC ⟨c, hc⟩ w)
    (t := g) (v := v)
    (fun c hc ↦ ⟨c, 1, (mul_one c).symm, (Subgroup.mem_normalizer_iff.mp hg c).mp hc, by simp⟩)
  rw [← h1, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC
    (apply_mem_invariants_of_mem_normalizer hg
      (smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC v))]

/-- If {lean}`C` is normal in {lean}`G`, then the averaging projector $`e_C` commutes with
{lean}`ρ g` for every $`g : G`. -/
theorem smoothAverage_apply_comm_of_normal {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (ρ : Representation A G V) [IsSmooth ρ] (C : Subgroup G)
    [hC_norm : C.Normal] [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C) (g : G) (v : V) :
    smoothAverage (ρ.comp C.subtype) hC (ρ g v) = ρ g (smoothAverage (ρ.comp C.subtype) hC v) :=
  smoothAverage_apply_comm_of_mem_normalizer ρ C hC
    (by rw [Subgroup.normalizer_eq_top_iff.mpr hC_norm]; exact Subgroup.mem_top g) v

/-- For a finite group of order invertible in {lean}`A`, the averaging projector of a smooth
representation is Mathlib's {name}`Representation.averageMap`. The topology on the group need not be
discrete. -/
theorem smoothAverage_eq_averageMap [Fintype K] [TopologicalSpace K] [SeparatelyContinuousMul K]
    [Invertible (Fintype.card K : A)] (σ : Representation A K V) [IsSmooth σ]
    (hK : TauCeti.HasUnitProOrder A K) : σ.smoothAverage hK = σ.averageMap := by
  ext v
  have hu : IsUnit ((⊥ : Subgroup K).index : A) := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
    exact isUnit_of_invertible _
  have hbot : ∀ h : (⊥ : Subgroup K), σ h v = v := fun h ↦ by
    rw [Subgroup.mem_bot.1 h.property, map_one, one_apply_eq_self]
  rw [σ.smoothAverage_apply_eq_relNorm hK (IsSmooth.isOpen_stabilizer v) le_rfl,
    ← inverse_index_smul_relNorm_apply_of_le σ bot_le hu fun h ↦ mem_stabilizer.1 h.property,
    averageMap_apply, Subgroup.index_bot, Nat.card_eq_fintype_card, Ring.inverse_invertible,
    relNorm_apply]
  congr 1
  -- The cosets of `⊥` are the elements of `K`: reindex along `QuotientGroup.quotientBot.symm`,
  -- which sends `g` to its coset.
  refine (Fintype.sum_bijective _ QuotientGroup.quotientBot.symm.bijective _ _ fun g ↦ ?_).symm
  rw [QuotientGroup.quotientBot_symm_apply]
  exact σ.apply_eq_apply_of_quotientGroup_mk_eq hbot (QuotientGroup.out_eq' _).symm

end Representation
