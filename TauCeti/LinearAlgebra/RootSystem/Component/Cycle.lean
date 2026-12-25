/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Basic

import TauCeti.LinearAlgebra.FixedSubmodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Component cycles of a root-pairing automorphism and their return maps

An automorphism $`\sigma` of a finite root system $`P` over a field permutes its irreducible
components ({name}`RootPairing.Equiv.componentEquiv`). Let $`C` be a component and $`c` the length
of its cycle $`C, \sigma C, \ldots, \sigma^{c-1} C`, the minimal period of $`C`. Then $`\sigma^c`
maps $`C` to itself and restricts, by {name}`RootPairing.Equiv.componentPairingEquiv`, to an
automorphism $`\tau` of the component pairing of $`C`, the *return map*
{forward_lean}`RootPairing.Equiv.componentReturn σ C`. When $`\sigma` permutes the simple roots
of a base $`b`, so does $`\tau` for the base $`b` restricted to $`C` of the component.

The cycle sum $`D x = \sum_{r < c} \sigma^r x` ({forward}`RootPairing.Equiv.componentCycleSum`) is
the map through which folding by $`\sigma` is compared with folding the component $`C` by its return
map. It carries $`\tau`-fixed vectors of the component space of $`C` to $`\sigma`-fixed vectors, and
each $`\tau`-orbit sum of a root of $`C` to the corresponding $`\sigma`-orbit sum: the
$`\sigma`-orbit of a root of $`C` is the disjoint union of the images under $`\sigma^r`, $`r < c`,
of its $`\tau`-orbit, which lie in the distinct components $`\sigma^rC`. In particular a
$`\tau`-orbit of size $`d` gives a $`\sigma`-orbit of size $`c \cdot d`. Projection onto the
component space of $`C` is a left inverse of $`D` and carries $`\sigma`-fixed vectors to
$`\tau`-fixed vectors; applied after it, $`D` sends a $`\sigma`-fixed vector to the sum of its
projections onto the components of the cycle. Finally $`D` multiplies every $`\sigma`-invariant
invariant form, for instance the canonical root form, by $`c` on the component space of $`C`.

## Main definitions

* {forward}`RootPairing.Equiv.componentReturn`: the return map of a component under an automorphism.
* {forward}`RootPairing.Equiv.componentCycleSum`: the sum of the iterates $`\sigma^r`, $`r` below
  the length of the cycle of a component.
* {forward}`RootPairing.Equiv.componentCycleMap`: the cycle sum as a linear map from the fixed space
  of the return map to the fixed space of $`\sigma`.

## Main results

* {forward}`RootPairing.Base.indexEquiv_componentReturn_mem_support`: the return map of an
  automorphism permuting the simple roots of $`b` permutes the simple roots of the component base.
* {forward}`RootPairing.Equiv.orbitIndices_eq_biUnion`,
  {forward}`RootPairing.Equiv.card_orbitIndices_eq_mul`: the $`\sigma`-orbit of a root of $`C` is
  the disjoint union of the $`\sigma^r`-images of its orbit under the return map, so its size is
  $`c` times the size of that orbit.
* {forward}`RootPairing.Equiv.componentCycleSum_orbitSum`: the cycle sum carries orbit sums of the
  return map to orbit sums of $`\sigma`.
* {forward}`RootPairing.Equiv.componentProj_componentCycleSum`,
  {forward}`RootPairing.Equiv.componentProj_mem_fixedSubmodule_componentReturn`,
  {forward}`RootPairing.Equiv.componentCycleSum_componentProj`: projection onto the component space
  of $`C` is a left inverse of the cycle sum, carries $`\sigma`-fixed vectors to vectors fixed by
  the return map, and is followed by the cycle sum to the sum of the projections onto the components
  of the cycle.
* {forward}`RootPairing.Equiv.componentCycleMap_orbitSum`,
  {forward}`RootPairing.Equiv.componentCycleMap_injective`: the cycle sum on fixed vectors carries
  orbit sums to orbit sums and is injective.
* {forward}`RootPairing.Equiv.form_componentCycleSum`,
  {forward}`RootPairing.Equiv.rootForm_componentCycleSum`: the cycle sum multiplies a
  $`\sigma`-invariant invariant form by the length of the cycle.

## References

* J. R. Stembridge, _Folding by automorphisms_, note of 20 August 2008, p. 1.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4-6_, Ch. VI §1, no. 2.
-/

public section

namespace RootPairing

open Finset Function

/-! ### The cycle of a component -/

section Cycle

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

namespace Equiv

/-- The power $`\sigma^c`, for $`c` the length of the cycle of {lean}`C`, maps {lean}`C` to itself.
-/
theorem componentEquiv_pow_minimalPeriod (σ : P.Aut) (C : P.Component) :
    (σ ^ minimalPeriod σ.componentEquiv C).componentEquiv C = C := by
  rw [componentEquiv_pow, Equiv.Perm.coe_pow]
  exact isPeriodicPt_minimalPeriod _ _

/-- The cycle of a component has positive length. -/
theorem minimalPeriod_componentEquiv_pos [Finite ι] (σ : P.Aut) (C : P.Component) :
    0 < minimalPeriod σ.componentEquiv C :=
  minimalPeriod_pos_of_mem_periodicPts (σ.componentEquiv.injective.mem_periodicPts C)

/-- The components $`\sigma^rC`, $`r` below the length of the cycle of {lean}`C`, are distinct. -/
theorem componentEquiv_pow_injOn (σ : P.Aut) (C : P.Component) :
    (Set.Iio (minimalPeriod σ.componentEquiv C)).InjOn fun r ↦ (σ ^ r).componentEquiv C := by
  simpa only [componentEquiv_pow, Equiv.Perm.coe_pow] using iterate_injOn_Iio_minimalPeriod

end Equiv

end Cycle

/-! ### The cycle sum -/

section CycleSum

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

namespace Equiv

variable (σ : P.Aut) (C : P.Component)

/-- The *cycle sum* of the component {lean}`C` under {lean}`σ`: the linear map
$`x \mapsto \sum_{r < c} \sigma^r x`, where $`c` is the length of the cycle of {lean}`C` under the
permutation of the components induced by {lean}`σ`. -/
noncomputable def componentCycleSum : M →ₗ[R] M :=
  ∑ r ∈ range (minimalPeriod σ.componentEquiv C), (σ ^ r).toHom.weightMap

theorem componentCycleSum_apply (x : M) :
    σ.componentCycleSum C x =
      ∑ r ∈ range (minimalPeriod σ.componentEquiv C), (σ ^ r).toHom.weightMap x := by
  rw [componentCycleSum, LinearMap.sum_apply]

variable {σ C}

/-- The cycle sum of a vector fixed by $`\sigma^c` is fixed by {lean}`σ`. -/
theorem componentCycleSum_mem_fixedSubmodule {x : M}
    (hx : (σ ^ minimalPeriod σ.componentEquiv C).toHom.weightMap x = x) :
    σ.componentCycleSum C x ∈ LinearMap.fixedSubmodule σ.weightMap := by
  rw [LinearMap.mem_fixedSubmodule_iff, componentCycleSum_apply, map_sum]
  simp_rw [← weightMap_mul_apply, ← pow_succ']
  have h := sum_range_succ' (fun r ↦ (σ ^ r).toHom.weightMap x) (minimalPeriod σ.componentEquiv C)
  rw [sum_range_succ, hx, pow_zero, toHom_one, Hom.weightMap_one, LinearMap.id_apply] at h
  exact (add_right_cancel h).symm

/-- *Projection inverts the cycle sum on the component.* The projection onto the component space
of {lean}`C` of the cycle sum of a vector of that component space is the vector itself. -/
theorem componentProj_componentCycleSum [Finite ι] [P.IsRootSystem] {x : M}
    (hx : x ∈ P.componentSpace C) :
    P.componentProj C (σ.componentCycleSum C x) = ⟨x, hx⟩ := by
  rw [componentCycleSum_apply, map_sum,
    Finset.sum_eq_single_of_mem 0 (mem_range.mpr (minimalPeriod_componentEquiv_pos σ C))]
  · simp [componentProj_apply_of_mem hx]
  · intro r hr hr0
    refine componentProj_apply_of_ne (fun h ↦ hr0 ?_) (weightMap_mem_componentSpace _ hx)
    exact componentEquiv_pow_injOn σ C (mem_range.mp hr)
      (minimalPeriod_componentEquiv_pos σ C) (by simpa using h)

/-- *The cycle sum scales invariant forms by the length of the cycle.* For an invariant form
{lean}`B` preserved by {lean}`σ`, the cycle sums of two vectors of the component space of {lean}`C`
pair under {lean}`B` to $`c` times their pairing, where $`c` is the length of the cycle of
{lean}`C`. -/
theorem form_componentCycleSum [IsDomain R] [NeZero (2 : R)] (B : P.InvariantForm)
    (hB : ∀ x y, B.form (σ.weightMap x) (σ.weightMap y) = B.form x y) {x y : M}
    (hx : x ∈ P.componentSpace C) (hy : y ∈ P.componentSpace C) :
    B.form (σ.componentCycleSum C x) (σ.componentCycleSum C y) =
      minimalPeriod σ.componentEquiv C * B.form x y := by
  simp_rw [componentCycleSum_apply, map_sum, LinearMap.sum_apply]
  trans ∑ _r ∈ range (minimalPeriod σ.componentEquiv C), B.form x y
  · refine sum_congr rfl fun r hr ↦ ?_
    rw [sum_eq_single_of_mem r hr, InvariantForm.form_weightMap_pow hB]
    intro s hs hsr
    refine B.apply_eq_zero_of_mem_componentSpace (fun h ↦ hsr ?_)
      (weightMap_mem_componentSpace _ hx) (weightMap_mem_componentSpace _ hy)
    exact componentEquiv_pow_injOn σ C (mem_range.mp hs) (mem_range.mp hr) h
  · rw [sum_const, card_range, nsmul_eq_mul]

/-- The cycle sums of two vectors of the component space of {lean}`C` pair under the canonical root
form to $`c` times their pairing, where $`c` is the length of the cycle of {lean}`C`. -/
theorem rootForm_componentCycleSum [Fintype ι] [IsDomain R] [NeZero (2 : R)] [P.IsAnisotropic]
    {x y : M} (hx : x ∈ P.componentSpace C) (hy : y ∈ P.componentSpace C) :
    P.RootForm (σ.componentCycleSum C x) (σ.componentCycleSum C y) =
      minimalPeriod σ.componentEquiv C * P.RootForm x y :=
  form_componentCycleSum P.toInvariantForm (Hom.rootForm_weightMap σ.toHom) hx hy

end Equiv

end CycleSum

/-! ### The return map of a component cycle -/

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]

namespace Equiv

variable (σ : P.Aut) (C : P.Component)

/-- The *return map* of the component {lean}`C` under {lean}`σ`: the restriction to the component
pairing of {lean}`C` of $`\sigma^c`, where $`c` is the length of the cycle of {lean}`C` under the
permutation of the components induced by {lean}`σ`. -/
noncomputable def componentReturn : (P.componentPairing C).Aut :=
  (σ ^ minimalPeriod σ.componentEquiv C).componentPairingEquiv C
    (componentEquiv_pow_minimalPeriod σ C)

@[simp]
theorem coe_componentReturn_weightMap_apply (x : P.componentSpace C) :
    ((σ.componentReturn C).toHom.weightMap x : M) =
      (σ ^ minimalPeriod σ.componentEquiv C).toHom.weightMap x :=
  coe_componentPairingEquiv_weightMap_apply _ C _ x

@[simp]
theorem coe_componentReturn_coweightMap_apply (y : P.corootComponentSpace C) :
    ((σ.componentReturn C).toHom.coweightMap y : N) =
      (σ ^ minimalPeriod σ.componentEquiv C).toHom.coweightMap y :=
  coe_componentPairingEquiv_coweightMap_apply _ C _ y

@[simp]
theorem coe_componentReturn_indexEquiv_apply (i : C.supp) :
    ((σ.componentReturn C).indexEquiv i : ι) =
      (σ.indexEquiv ^ minimalPeriod σ.componentEquiv C) i := by
  rw [componentReturn, coe_componentPairingEquiv_indexEquiv_apply, indexEquiv_pow]

/-- The {lean}`k`-th power of the return map moves a root of {lean}`C` by $`\sigma^{ck}`. -/
theorem coe_componentReturn_indexEquiv_pow_apply (k : ℕ) (i : C.supp) :
    (((σ.componentReturn C).indexEquiv ^ k) i : ι) =
      (σ.indexEquiv ^ (minimalPeriod σ.componentEquiv C * k)) i := by
  rw [pow_mul, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow (σ.indexEquiv ^ _)]
  exact Semiconj.iterate_right (fun j ↦ coe_componentReturn_indexEquiv_apply σ C j) k i

/-- The members of the orbit of a root of {lean}`C` under the return map are the iterates
$`\sigma^{ck}` of that root. -/
theorem mem_orbitIndices_componentReturn_iff {i j : C.supp} :
    j ∈ (P.componentPairing C).orbitIndices (σ.componentReturn C) i ↔
      ∃ k : ℕ, (σ.indexEquiv ^ (minimalPeriod σ.componentEquiv C * k)) i = j := by
  rw [mem_orbitIndices_iff_exists_pow]
  exact exists_congr fun k ↦ by rw [← Subtype.coe_inj, coe_componentReturn_indexEquiv_pow_apply]

/-! ### Orbits and orbit sums along a component cycle -/

/-- The images under $`\sigma^r`, $`r` below the length of the cycle of {lean}`C`, of the orbit of a
root of {lean}`C` under the return map are pairwise disjoint: they lie in the distinct components
$`\sigma^rC`. -/
theorem pairwiseDisjoint_map_orbitIndices_componentReturn (i : C.supp) :
    (range (minimalPeriod σ.componentEquiv C) : Set ℕ).PairwiseDisjoint fun r ↦
      (((P.componentPairing C).orbitIndices (σ.componentReturn C) i).map
        (Embedding.subtype _)).map (σ ^ r).indexEquiv.toEmbedding := by
  intro r hr s hs hrs
  refine disjoint_left.mpr fun j hjr hjs ↦ hrs ?_
  simp only [mem_map, Embedding.coe_subtype, _root_.Equiv.coe_toEmbedding] at hjr hjs
  obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hjr
  obtain ⟨_, ⟨t', -, rfl⟩, ht'⟩ := hjs
  have hmem {u : C.supp} {n : ℕ} : (σ ^ n).indexEquiv u ∈ ((σ ^ n).componentEquiv C).supp :=
    (σ ^ n).indexEquiv_mem_supp_iff.mpr u.prop
  refine componentEquiv_pow_injOn σ C (mem_range.mp hr) (mem_range.mp hs) ?_
  dsimp only
  rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hmem (u := t) (n := r)), ← ht',
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hmem (u := t') (n := s))]

/-- *The {lean}`σ`-orbit of a root of {lean}`C` is the union of the $`\sigma^r`-images of its orbit
under the return map*, for $`r` below the length of the cycle of {lean}`C`; the union is disjoint by
{name}`RootPairing.Equiv.pairwiseDisjoint_map_orbitIndices_componentReturn`. -/
theorem orbitIndices_eq_biUnion [DecidableEq ι] (i : C.supp) :
    P.orbitIndices σ i = (range (minimalPeriod σ.componentEquiv C)).biUnion fun r ↦
      (((P.componentPairing C).orbitIndices (σ.componentReturn C) i).map
        (Embedding.subtype _)).map (σ ^ r).indexEquiv.toEmbedding := by
  ext j
  simp only [mem_biUnion, mem_range, mem_map, Embedding.coe_subtype,
    _root_.Equiv.coe_toEmbedding, indexEquiv_pow, mem_orbitIndices_iff_exists_pow]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n % minimalPeriod σ.componentEquiv C,
      Nat.mod_lt _ (minimalPeriod_componentEquiv_pos σ C), _,
      ⟨_, ⟨n / minimalPeriod σ.componentEquiv C, rfl⟩, rfl⟩, ?_⟩
    rw [coe_componentReturn_indexEquiv_pow_apply, ← Equiv.Perm.mul_apply, ← pow_add,
      Nat.mod_add_div]
  · rintro ⟨r, -, _, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨r + minimalPeriod σ.componentEquiv C * k, by
      rw [coe_componentReturn_indexEquiv_pow_apply, pow_add, Equiv.Perm.mul_apply]⟩

/-- *Orbit sizes along a component cycle.* The {lean}`σ`-orbit of a root of {lean}`C` has $`c` times
as many members as its orbit under the return map, where $`c` is the length of the cycle of
{lean}`C`. -/
theorem card_orbitIndices_eq_mul (i : C.supp) :
    #(P.orbitIndices σ i) = minimalPeriod σ.componentEquiv C *
      #((P.componentPairing C).orbitIndices (σ.componentReturn C) i) := by
  classical
  rw [orbitIndices_eq_biUnion,
    card_biUnion (pairwiseDisjoint_map_orbitIndices_componentReturn σ C i)]
  simp

/-- *The cycle sum carries orbit sums of the return map to orbit sums of {lean}`σ`.* For a root of
{lean}`C`, the cycle sum of its orbit sum under the return map is its orbit sum under {lean}`σ`. -/
theorem componentCycleSum_orbitSum (i : C.supp) :
    σ.componentCycleSum C ((P.componentPairing C).orbitSum (σ.componentReturn C) i) =
      P.orbitSum σ i := by
  classical
  rw [orbitSum_def P σ, orbitIndices_eq_biUnion,
    sum_biUnion (pairwiseDisjoint_map_orbitIndices_componentReturn σ C i), componentCycleSum_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_map, sum_map, orbitSum_def, Submodule.coe_sum, map_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [coe_componentPairing_root]
  exact Hom.root_weightMap_apply P P t (σ ^ r).toHom

/-- The cycle sum of a vector fixed by {lean}`σ` projected onto the component space of {lean}`C` is
the sum of the projections of that vector onto the component spaces $`\sigma^rC` of the cycle of
{lean}`C`. -/
theorem componentCycleSum_componentProj {x : M} (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    σ.componentCycleSum C (P.componentProj C x) =
      ∑ r ∈ range (minimalPeriod σ.componentEquiv C),
        (P.componentProj ((σ ^ r).componentEquiv C) x : M) := by
  rw [componentCycleSum_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← coe_componentPairingEquiv_weightMap_apply (σ ^ r) C rfl,
    componentPairingEquiv_weightMap_componentProj, weightMap_pow,
    LinearMap.pow_apply_of_mem_fixedSubmodule _ hx]

/-- The projection onto the component space of {lean}`C` of a vector fixed by {lean}`σ` is fixed by
the return map of {lean}`C`. -/
theorem componentProj_mem_fixedSubmodule_componentReturn {x : M}
    (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap) :
    P.componentProj C x ∈ LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap := by
  rw [LinearMap.mem_fixedSubmodule_iff, componentReturn,
    componentPairingEquiv_weightMap_componentProj, weightMap_pow,
    LinearMap.pow_apply_of_mem_fixedSubmodule _ hx]

/-! ### The cycle sum on fixed vectors -/

/-- The *cycle sum on fixed vectors*: the cycle sum $`x \mapsto \sum_{r < c} \sigma^r x` of the
component {lean}`C`, $`c` the length of its cycle, as a linear map from the vectors of the component
space of {lean}`C` fixed by the return map to the vectors fixed by {lean}`σ`. -/
noncomputable def componentCycleMap :
    LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap →ₗ[K]
      LinearMap.fixedSubmodule σ.toHom.weightMap :=
  ((σ.componentCycleSum C).comp ((P.componentSpace C).subtype.comp
    (LinearMap.fixedSubmodule _).subtype)).codRestrict _ fun u ↦
      componentCycleSum_mem_fixedSubmodule <| by
        simpa using congrArg Subtype.val (LinearMap.mem_fixedSubmodule_iff.mp u.prop)

@[simp]
theorem coe_componentCycleMap_apply
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap) :
    (σ.componentCycleMap C u : M) = σ.componentCycleSum C (u : P.componentSpace C) :=
  (rfl)

/-- The cycle sum on fixed vectors carries the orbit sum of a root of {lean}`C` under the return map
to its orbit sum under {lean}`σ`. -/
theorem componentCycleMap_orbitSum (i : C.supp) :
    σ.componentCycleMap C ⟨_, (P.componentPairing C).orbitSum_mem_fixedSubmodule _ i⟩ =
      ⟨_, P.orbitSum_mem_fixedSubmodule σ i⟩ :=
  Subtype.ext (componentCycleSum_orbitSum σ C i)

/-- Projection onto the component space of {lean}`C` is a left inverse of the cycle sum on fixed
vectors. -/
theorem componentProj_componentCycleMap
    (u : LinearMap.fixedSubmodule (σ.componentReturn C).toHom.weightMap) :
    P.componentProj C (σ.componentCycleMap C u) = u :=
  componentProj_componentCycleSum (u : P.componentSpace C).prop

/-- The cycle sum on fixed vectors is injective. -/
theorem componentCycleMap_injective : Injective (σ.componentCycleMap C) :=
  fun u v h ↦ Subtype.ext <| by
    rw [← componentProj_componentCycleMap σ C u, h, componentProj_componentCycleMap]

end Equiv

namespace Base

variable (b : P.Base) {σ : P.Aut} {C : P.Component}

/-- *The return map is based.* The return map of a component under an automorphism permuting the
simple roots of {lean}`b` permutes the simple roots of the base of the component. -/
theorem indexEquiv_componentReturn_mem_support
    (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support) {i : C.supp}
    (hi : i ∈ (b.componentBase C).support) :
    (σ.componentReturn C).indexEquiv i ∈ (b.componentBase C).support := by
  rw [mem_support_componentBase] at hi ⊢
  rw [Equiv.coe_componentReturn_indexEquiv_apply]
  exact (P.mem_support_iff_of_mem_orbitIndices hσ
    (mem_orbitIndices_iff_exists_pow.mpr ⟨_, rfl⟩)).mpr hi

end Base

end RootPairing
