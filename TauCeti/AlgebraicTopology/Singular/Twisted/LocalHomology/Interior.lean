/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Detection
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.OpenEmbedding
public import TauCeti.Geometry.Manifold.Boundary.Interior
import scripts.DocRoles

set_option doc.verso true

/-!
# Local homology with local coefficients along compact subsets of the interior

Let $`M` be a Hausdorff charted space modelled with corners, through $`I`, on a real normed space
$`E` of finite dimension $`n`, such as a manifold with boundary modelled on the half-space
$`\mathcal{R}\partial n`, and let $`L` be a local coefficient system of modules on $`M`. The
interior $`M^\circ` ({name}`ModelWithCorners.interior` of $`M` for $`I`) is an open subset of $`M`
and a manifold without boundary modelled on $`E`
({name}`ModelWithCorners.instChartedSpaceInterior`). For a set $`K` whose closure lies in
$`M^\circ`, excision identifies $`H_k(M^\circ, M^\circ \setminus K; L|_{M^\circ})` with
$`H_k(M, M \setminus K; L)`, compatibly with the restriction maps. So Hatcher's Lemma 3.27 with
twisted coefficients, known for manifolds without boundary
({name}`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact`,
{name}`TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_eq_of_isCompact`),
holds on $`M` for compact subsets $`K` of the interior:

* $`H_k(M, M \setminus K; L) = 0` for $`k > n`
  ({forward}`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_subset_interior`);
* a class of $`H_n(M, M \setminus K; L)` is determined by its restrictions to the local homology
  groups $`H_n(M, M \setminus \{x\}; L)` at the points $`x \in K`
  ({forward}`TauCeti.LocalCoefficientSystem.twistedLocalHomology_ext_of_subset_interior`);
* a family of local classes at the points of $`K` that is locally the family of restrictions of a
  single class is the family of restrictions of exactly one class of $`H_n(M, M \setminus K; L)` (in
  the namespace {name}`TauCeti.LocalCoefficientSystem`,
  {forward (full := TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_eq_of_subset_interior)}`existsUnique_twistedHomologyComplRestriction_eq_of_subset_interior`).

The excision isomorphisms used are
{name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyExcisionIso` with the open set $`M^\circ`,
and at the points of $`M^\circ`
{name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsOpenEmbedding` for its inclusion.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.3, Lemma 3.27 and the discussion of manifolds with
  boundary, and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology TauCeti

universe u' u

namespace TauCeti.LocalCoefficientSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

section Excision

variable {R : Type u'} [Ring R] (L : LocalCoefficientSystem.{u', u, u} R (TopCat.of M))

/-- The restriction of {lean}`L` to the interior of {lean}`M`. -/
private abbrev res : LocalCoefficientSystem.{u', u, u} R (TopCat.of (I.interior M)) :=
  (pullback (R := R)
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of (I.interior M), TopCat.of M))).obj L

end Excision

variable {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M)) {n : ℕ}

/-- The excision isomorphism
$`H_n(M^\circ, M^\circ \setminus \{y\}; L|_{M^\circ}) \cong H_n(M, M \setminus \{y\}; L)` at a point
{lean}`y` of the interior. -/
private abbrev pointIso (y : I.interior M) :
    (res I L).twistedLocalHomology {y} n ≅ L.twistedLocalHomology {(y : M)} n :=
  L.twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal y n

/-- At a point {lean}`y` of the interior over {lean}`T`, restricting a class of the interior to
$`\{y\}` and reading it in {lean}`M` is reading the class in {lean}`M` and restricting it to
$`\{y\}`. -/
private lemma pointIso_hom_twistedHomologyComplRestriction {T : Set M}
    (hT : closure T ⊆ I.interior M) (β : (res I L).twistedLocalHomology (Subtype.val ⁻¹' T) n)
    {y : I.interior M} (hy : y ∈ Subtype.val ⁻¹' T) :
    (pointIso I L y).hom
        ((res I L).twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β) =
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n
        ((L.twistedLocalHomologyExcisionIso (I.isOpen_interior_of_finiteDimensional M) hT n).hom
          β) := by
  rw [twistedLocalHomologyIsoOfIsOpenEmbedding_hom, twistedLocalHomologyExcisionIso_hom]
  -- Both sides are the map induced by the inclusion from the trace of `T` to `{y}`.
  exact ConcreteCategory.congr_hom
    ((twistedHomologyComplRestriction_comp_twistedLocalHomologyMap L
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (singleton_subset_iff.2 hy)
        (Function.Injective.preimage_singleton Subtype.val_injective y).subset n).trans
      (twistedLocalHomologyMap_comp_twistedHomologyComplRestriction L
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (singleton_subset_iff.2 hy)
        subset_rfl n).symm) β

/-- *Twisted local homology of a compact subset of the interior vanishes above the dimension.* Let
{lean}`M` be a Hausdorff charted space modelled with corners on a real normed space of finite
dimension {lean}`n`, such as a manifold with boundary, and {lean}`L` a local coefficient system of
modules on {lean}`M`. For every compact subset {lean}`K` of the interior of {lean}`M`,
$`H_k(M, M \setminus K; L) = 0` for $`k > n`. -/
theorem isZero_twistedHomology_ofSubset_compl_of_subset_interior (hn : finrank ℝ E = n)
    {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M) {k : ℕ} (hk : n < k) :
    IsZero (L.twistedLocalHomology K k) :=
  (isZero_twistedHomology_ofSubset_compl_of_isCompact (res I L) hn
    (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])) hk).of_iso
    (L.twistedLocalHomologyExcisionIso (I.isOpen_interior_of_finiteDimensional M)
      (by rwa [hK.isClosed.closure_eq]) k).symm

/-- *A twisted local homology class of a compact subset of the interior is detected at its points.*
Let {lean}`M` be a Hausdorff charted space modelled with corners on a real normed space of finite
dimension {lean}`n`, such as a manifold with boundary, {lean}`L` a local coefficient system of
modules on {lean}`M` and {lean}`K` a compact subset of the interior of {lean}`M`. A class of
$`H_n(M, M \setminus K; L)` whose restriction to $`H_n(M, M \setminus \{x\}; L)` vanishes for every
$`x \in K` is zero. -/
theorem eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero_of_subset_interior
    (hn : finrank ℝ E = n) {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (α : L.twistedLocalHomology K n)
    (hα : ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n α = 0) :
    α = 0 := by
  have hKc : closure K ⊆ I.interior M := by rwa [hK.isClosed.closure_eq]
  let e := L.twistedLocalHomologyExcisionIso (I.isOpen_interior_of_finiteDimensional M) hKc n
  -- Pull `α` back to the interior and detect it there, at the points of `K`.
  suffices e.inv α = 0 by
    rw [← e.inv_hom_id_apply α, this, map_zero]
  refine eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero (res I L) hn
    (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])) _ fun y hy ↦ ?_
  -- The restriction to `{y}` is read in `M` by excision at `y`.
  rw [← (pointIso I L y).hom_inv_id_apply (twistedHomologyComplRestriction _ _ _ _),
    pointIso_hom_twistedHomologyComplRestriction I L hKc _ hy, Iso.inv_hom_id_apply]
  exact (congrArg _ (hα _ hy)).trans (map_zero _)

/-- *Uniqueness of twisted local homology classes of a compact subset of the interior.* Let
{lean}`M` be a Hausdorff charted space modelled with corners on a real normed space of finite
dimension {lean}`n`, such as a manifold with boundary, {lean}`L` a local coefficient system of
modules on {lean}`M` and {lean}`K` a compact subset of the interior of {lean}`M`. Two classes of
$`H_n(M, M \setminus K; L)` with the same restrictions to $`H_n(M, M \setminus \{x\}; L)` for every
$`x \in K` are equal.
-/
theorem twistedLocalHomology_ext_of_subset_interior (hn : finrank ℝ E = n) {K : Set M}
    (hK : IsCompact K) (hKI : K ⊆ I.interior M) {α β : L.twistedLocalHomology K n}
    (h : ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n α =
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n β) :
    α = β :=
  sub_eq_zero.1 (eq_zero_of_forall_twistedHomologyComplRestriction_eq_zero_of_subset_interior I L
    hn hK hKI _ fun x hx ↦ by rw [map_sub, h x hx, sub_self])

/-- The local class at an interior point {lean}`y`, read in the interior: the local class
{lean}`α y` of {lean}`M`, pulled back to the interior by excision at {lean}`y`. -/
private def interiorLocalClass (α : ∀ x : M, L.twistedLocalHomology {x} n) (y : I.interior M) :
    (res I L).twistedLocalHomology {y} n :=
  (pointIso I L y).inv (α y)

/-- A class of the interior along the preimage of {lean}`T` restricts at a point {lean}`y` of the
preimage to the interior local class of {lean}`α`, if its image in {lean}`M` restricts to
{lean}`α y`. -/
private lemma twistedHomologyComplRestriction_eq_interiorLocalClass
    (α : ∀ x : M, L.twistedLocalHomology {x} n) {T : Set M} (hT : closure T ⊆ I.interior M)
    (β : (res I L).twistedLocalHomology (Subtype.val ⁻¹' T) n) {y : I.interior M}
    (hy : y ∈ Subtype.val ⁻¹' T)
    (hβ : L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n
      ((L.twistedLocalHomologyExcisionIso (I.isOpen_interior_of_finiteDimensional M) hT n).hom β) =
        α y) :
    (res I L).twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β =
      interiorLocalClass I L α y := by
  rw [interiorLocalClass, ← hβ, ← pointIso_hom_twistedHomologyComplRestriction I L hT β hy,
    Iso.hom_inv_id_apply]

/-- Near a point of a compact subset {lean}`K` of the interior, a family of local classes of
{lean}`M` that is locally the family of restrictions of a single class gives a family of local
classes of the interior with the same property along the preimage of {lean}`K`. -/
private lemma exists_interiorLocalClass (α : ∀ x : M, L.twistedLocalHomology {x} n)
    {K : Set M} (y : I.interior M)
    (hα : ∃ U ∈ 𝓝[K] (y : M), ∃ β : L.twistedLocalHomology U n, ∀ z (hz : z ∈ U), z ∈ K →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hz) n β = α z) :
    ∃ V ∈ 𝓝[Subtype.val ⁻¹' K] y, ∃ β : (res I L).twistedLocalHomology V n,
      ∀ z (hz : z ∈ V), z ∈ Subtype.val ⁻¹' K →
        (res I L).twistedHomologyComplRestriction (singleton_subset_iff.2 hz) n β =
          interiorLocalClass I L α z := by
  obtain ⟨U, hU, β, hβ⟩ := hα
  -- Shrink `U` into the image `C` of a compact neighbourhood of `y` in the interior, a closed
  -- neighbourhood of `y` in `M` inside the interior.
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  obtain ⟨C, hC, -, hCc⟩ := local_compact_nhds (x := y) Filter.univ_mem
  have hCn : Subtype.val '' C ∈ 𝓝 (y : M) :=
    (I.isOpen_interior_of_finiteDimensional M).isOpenMap_subtypeVal.image_mem_nhds hC
  have hWI : closure (U ∩ Subtype.val '' C) ⊆ I.interior M :=
    (closure_minimal inter_subset_right (hCc.image continuous_subtypeVal).isClosed).trans
      (image_subset_range _ _ |>.trans Subtype.range_coe.subset)
  refine ⟨Subtype.val ⁻¹' (U ∩ Subtype.val '' C), ?_,
    (L.twistedLocalHomologyExcisionIso (I.isOpen_interior_of_finiteDimensional M) hWI n).inv
      (L.twistedHomologyComplRestriction inter_subset_left n β),
    fun z hz hzK ↦ twistedHomologyComplRestriction_eq_interiorLocalClass I L α hWI _ hz ?_⟩
  · obtain ⟨V, hV, hVK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (Filter.inter_mem (inter_mem_nhdsWithin K hCn) hU)
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, continuous_subtypeVal.continuousAt hV,
      fun z hz ↦ ⟨(hVK hz).2, (hVK hz).1.2⟩⟩
  · rw [Iso.inv_hom_id_apply, twistedHomologyComplRestriction_comp_apply]
    exact hβ _ hz.1 hzK

/-- *Existence of twisted local homology classes of a compact subset of the interior.* Let {lean}`M`
be a Hausdorff charted space modelled with corners on a real normed space of finite dimension
{lean}`n`, such as a manifold with boundary, {lean}`L` a local coefficient system of modules on
{lean}`M` and {lean}`K` a compact subset of the interior of {lean}`M`, and let
$`\alpha(x) \in H_n(M, M \setminus \{x\}; L)` be local classes that are locally restrictions of a
single class: every $`x \in K` has a neighbourhood $`U` within {lean}`K` and a class of
$`H_n(M, M \setminus U; L)` restricting to $`\alpha y` at each point $`y \in U \cap K`. Then some
class of $`H_n(M, M \setminus K; L)` restricts to $`\alpha x` at every $`x \in K`. -/
theorem exists_twistedHomologyComplRestriction_eq_of_subset_interior (hn : finrank ℝ E = n)
    {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (α : ∀ x : M, L.twistedLocalHomology {x} n)
    (hα : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ β : L.twistedLocalHomology U n, ∀ y (hy : y ∈ U), y ∈ K →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β = α y) :
    ∃ γ : L.twistedLocalHomology K n,
      ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ =
        α x := by
  have hKc : closure K ⊆ I.interior M := by rwa [hK.isClosed.closure_eq]
  -- Glue the interior local classes along the preimage of `K` in the interior, and excise.
  obtain ⟨γ, hγ⟩ := exists_twistedHomologyComplRestriction_eq_of_isCompact (res I L) hn
    (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe]))
    (interiorLocalClass I L α) fun y hy ↦ exists_interiorLocalClass I L α y (hα y hy)
  refine ⟨(L.twistedLocalHomologyExcisionIso (I.isOpen_interior_of_finiteDimensional M) hKc n).hom
    γ, fun x hx ↦ ?_⟩
  -- At `x`, the restriction is read in the interior by excision at `x`.
  refine (pointIso_hom_twistedHomologyComplRestriction I L hKc γ (y := ⟨x, hKI hx⟩) hx).symm.trans
    ?_
  rw [hγ _ hx, interiorLocalClass, Iso.inv_hom_id_apply]

/-- *Twisted local homology classes of a compact subset of the interior are glued from local data.*
Let {lean}`M` be a Hausdorff charted space modelled with corners on a real normed space of finite
dimension {lean}`n`, such as a manifold with boundary, {lean}`L` a local coefficient system of
modules on {lean}`M` and {lean}`K` a compact subset of the interior of {lean}`M`, and let
$`\alpha(x) \in H_n(M, M \setminus \{x\}; L)` be local classes such that every $`x \in K` has a
neighbourhood $`U` within {lean}`K` and a class of $`H_n(M, M \setminus U; L)` restricting to
$`\alpha y` at each point $`y \in U \cap K`. Then exactly one class of $`H_n(M, M \setminus K; L)`
restricts to $`\alpha x` at every $`x \in K`. This is Hatcher's Lemma 3.27(a) with coefficients in a
local system, for compact subsets of the interior of a manifold with boundary. -/
theorem existsUnique_twistedHomologyComplRestriction_eq_of_subset_interior
    (hn : finrank ℝ E = n) {K : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (α : ∀ x : M, L.twistedLocalHomology {x} n)
    (hα : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ β : L.twistedLocalHomology U n, ∀ y (hy : y ∈ U), y ∈ K →
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) n β = α y) :
    ∃! γ : L.twistedLocalHomology K n,
      ∀ x (hx : x ∈ K), L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ =
        α x := by
  obtain ⟨γ, hγ⟩ := exists_twistedHomologyComplRestriction_eq_of_subset_interior I L hn hK hKI α hα
  exact ⟨γ, hγ, fun δ hδ ↦ twistedLocalHomology_ext_of_subset_interior I L hn hK hKI fun x hx ↦ by
    rw [hδ x hx, hγ x hx]⟩

end TauCeti.LocalCoefficientSystem
