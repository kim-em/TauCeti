/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.NormLeOneLipschitz
public import TauCeti.NumberTheory.NumberField.Global.Counting.RayFundamentalDomain.Basic
import TauCeti.Topology.Order.OrderClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# A Lipschitz parametrization of the frontier of the ray fundamental domain

{module -checked}`TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount` counts lattice points in
a dilated region with a power-saving error term, but only for regions whose frontier is Lipschitz
parametrizable in codimension one. the companion file NormLeOneLipschitz discharges that hypothesis
for Mathlib's $`\operatorname{normLeOne}(K)`, the norm-≤-one section of the fundamental cone. This
file lifts it to the section
$`\operatorname{rayFundamentalDomain}(\mathfrak{m}) \cap \{x \mid \operatorname{mixedEmbedding.norm}(x) \le 1\}`
of the ray fundamental domain of an arbitrary modulus, which is the region whose lattice points
count the algebraic integers in a fixed ray class.

{forward (full := TauCeti.GlobalNumberFields.rayFundamentalDomain_inter_normLeOne_eq)}`rayFundamentalDomain_inter_normLeOne_eq`
presents that section as $`\operatorname{posRegion}(\mathfrak{m}) \cap A`, where
$`A = \bigcup_q \operatorname{rayUnitRepresentative}(\mathfrak{m}, q) \cdot \operatorname{normLeOne}(K)`
is a _finite_ union of unit translates: the unit action preserves the mixed norm, so it commutes
with the norm condition.

The two factors are of opposite character. $`A` is bounded, with a complicated boundary;
$`\operatorname{posRegion}(\mathfrak{m})` is an unbounded finite intersection of open half spaces,
with a boundary made of hyperplanes. So the naive
$`\operatorname{frontier}(A \cap B) \subseteq \operatorname{frontier}(A) \cup \operatorname{frontier}(B)`
is useless here: the frontier of $`\operatorname{posRegion}(\mathfrak{m})` is unbounded, and a
Lipschitz-parametrizable set is a finite union of Lipschitz images of a compact cube, hence bounded
— so that union is parametrizable in no dimension whatsoever. Mathlib's sharp form
{name}`frontier_inter_subset` keeps each frontier paired with the closure of the _other_ factor, and
that pairing is what makes the argument work:

* $`\operatorname{frontier}(A) \cap \operatorname{closure}(\operatorname{posRegion}(\mathfrak{m}))`
  lies in $`\operatorname{frontier}(A)`, which lies in the union of the frontiers of the finitely
  many translates; each $`\operatorname{frontier}(u \cdot \operatorname{normLeOne}(K))` is a
  Lipschitz image of $`\operatorname{frontier}(\operatorname{normLeOne}(K))`, because a unit acts by
  a homeomorphism;
* $`\operatorname{closure}(A) \cap \operatorname{frontier}(\operatorname{posRegion}(\mathfrak{m}))`
  is a _bounded_ subset of finitely many coordinate hyperplanes, and a bounded subset of a
  hyperplane is Lipschitz parametrizable in codimension one
  ({name}`TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker`).

## Main results

* {forward}`TauCeti.GlobalNumberFields.isLipschitzParametrizable_frontier_rayFundamentalDomain`: the
  norm-≤-one section of the ray fundamental domain is bounded and measurable, and its frontier is
  Lipschitz parametrizable in dimension
  $`\operatorname{finrank}(\mathbb{R}, \operatorname{mixedSpace}(K)) - 1`, which is
  $`[K:\mathbb{Q}] - 1` by
  {name (full := NumberField.mixedEmbedding.finrank)}`mixedEmbedding.finrank`. These are exactly the
  three hypotheses the lattice-point count with a power-saving error consumes, so they are stated
  together;
* {forward}`TauCeti.GlobalNumberFields.isBounded_rayFundamentalDomain_inter_normLeOne` and
  {forward}`TauCeti.GlobalNumberFields.measurableSet_rayFundamentalDomain_inter_normLeOne`: the
  first two conclusions on their own, for callers that need only one of them;
* {forward}`TauCeti.GlobalNumberFields.rayFundamentalDomain_inter_normLeOne_eq`: that section is the
  positivity region cut by a finite union of unit translates of $`\operatorname{normLeOne}(K)`;
* {forward}`TauCeti.GlobalNumberFields.frontier_posRegion_subset`: the frontier of the positivity
  region lies in the coordinate hyperplanes prescribed by the infinite part of the modulus.

## References

* C. Birkbeck, [_AINTLIB_](https://github.com/CBirkbeck/AINTLIB) at commit
  [db14b34cc5e3d79603e67c205dfa86b7b989000c][AINTLIB-db14b34] (Apache-2.0),
  [projects/Chebotarev/CebotarevDensity/ForMathlib/IdealCongruenceCount.lean][IdealCongruenceCount],
  which carries out the same argument for a sign orthant cut out of a bounded region of
  $`\iota \to \mathbb{R}`:
  {forward (full := TauCeti.GlobalNumberFields.frontier_posRegion_subset)}`frontier_posRegion_subset`
  here is that file's lemma on the frontier of a sign orthant, and
  {forward (full := TauCeti.GlobalNumberFields.isLipschitzParametrizable_frontier_rayFundamentalDomain)}`isLipschitzParametrizable_frontier_rayFundamentalDomain`
  follows its lemma covering the frontier of the intersection with an orthant, including the use of
  {name}`frontier_inter_subset` to pair each frontier with the other factor's closure. The bounded
  hyperplane pieces are handled here by the general
  {name}`TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker` rather than by that file's
  explicit slab chart Lipschitz cube cover of a bounded hyperplane slab.

[AINTLIB-db14b34]: https://github.com/CBirkbeck/AINTLIB/tree/db14b34cc5e3d79603e67c205dfa86b7b989000c
[IdealCongruenceCount]: https://github.com/CBirkbeck/AINTLIB/blob/db14b34cc5e3d79603e67c205dfa86b7b989000c/projects/Chebotarev/CebotarevDensity/ForMathlib/IdealCongruenceCount.lean
-/

public section

open Module NumberField NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- *The frontier of the positivity region lies in the prescribed coordinate hyperplanes.* The
region is the finite intersection of the open half spaces $`0 < x_1(w)`, so this is the instance of
{name}`TauCeti.frontier_iInter_lt_subset_iUnion_eq` for the coordinates of the infinite part of
{lean}`𝔪`. -/
theorem frontier_posRegion_subset (𝔪 : Modulus K) :
    frontier (posRegion 𝔪) ⊆ ⋃ w ∈ 𝔪.infinitePart, {x : mixedSpace K | x.1 w = 0} := by
  have h : posRegion 𝔪 = ⋂ w : 𝔪.infinitePart, {x : mixedSpace K | 0 < x.1 w.val} := by
    ext x
    simp
  rw [h, ← Finset.set_biUnion_coe, Set.biUnion_eq_iUnion]
  exact (TauCeti.frontier_iInter_lt_subset_iUnion_eq (f := fun _ _ ↦ 0)
    (g := fun (w : 𝔪.infinitePart) (x : mixedSpace K) ↦ x.1 w.val) (fun _ ↦ continuous_const)
    fun w ↦ (continuous_apply w.val).comp continuous_fst).trans
    (Set.iUnion_mono fun _ _ hx ↦ hx.symm)

open scoped Classical in
/-- A bounded set of the mixed space on which one real coordinate vanishes is Lipschitz
parametrizable in codimension one: it lies in the kernel of the nonzero linear functional reading
that coordinate. -/
private theorem isLipschitzParametrizable_of_isBounded_of_fst_eq_zero
    (w : {w : InfinitePlace K // w.IsReal}) {S : Set (mixedSpace K)}
    (hS : Bornology.IsBounded S) (hSw : ∀ x ∈ S, x.1 w = 0) :
    TauCeti.IsLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1) S :=
  TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker
    (f := (LinearMap.proj w).comp (LinearMap.fst ℝ _ _))
    (DFunLike.ne_iff.2 ⟨(Pi.single w 1, 0), by simp⟩) hS
    fun x hx ↦ LinearMap.mem_ker.mpr (hSw x hx)

open scoped Classical in
/-- The piece the positivity region contributes to a frontier, when paired with the closure of a
bounded set: {name}`frontier_posRegion_subset` puts it inside finitely many coordinate hyperplanes,
and each of those slices is bounded, hence Lipschitz parametrizable in codimension one. -/
private theorem isLipschitzParametrizable_closure_inter_frontier_posRegion (𝔪 : Modulus K)
    {A : Set (mixedSpace K)} (hA : Bornology.IsBounded A) :
    TauCeti.IsLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1)
      (closure A ∩ frontier (posRegion 𝔪)) := by
  refine .mono (.biUnion_finset 𝔪.infinitePart
    (A := fun w ↦ closure A ∩ {x : mixedSpace K | x.1 w = 0}) fun w _ ↦
      isLipschitzParametrizable_of_isBounded_of_fst_eq_zero w
        (hA.closure.subset Set.inter_subset_left) fun x hx ↦ hx.2) ?_
  rintro x ⟨hx1, hx2⟩
  obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.1 (frontier_posRegion_subset 𝔪 hx2)
  exact Set.mem_iUnion₂.2 ⟨w, hw, hx1, hxw⟩

/-- *The norm-≤-one section of the ray fundamental domain*, as the positivity region cut by a
finite union of unit translates of Mathlib's norm-≤-one region. The unit action preserves the
mixed norm, so it commutes with the norm condition. -/
theorem rayFundamentalDomain_inter_normLeOne_eq (𝔪 : Modulus K) :
    rayFundamentalDomain 𝔪 ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1} =
      posRegion 𝔪 ∩ ⋃ q : (𝓞 K)ˣ ⧸ unitsCongruenceSubgroupSupTorsion 𝔪,
        rayUnitRepresentative 𝔪 q • normLeOne K := by
  ext x
  simp only [rayFundamentalDomain_eq_iUnion, Set.mem_inter_iff, Set.mem_iUnion,
    Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, norm_unit_smul]
  tauto

open scoped Classical in
/-- A unit translate of Mathlib's norm-≤-one region is bounded, because the unit acts by a
Lipschitz map. -/
private theorem isBounded_unitSMul_normLeOne (u : (𝓞 K)ˣ) :
    Bornology.IsBounded (u • normLeOne K) := by
  -- the unit action *is* multiplication by `mixedEmbedding K u`, so Mathlib's bound applies
  have hC : LipschitzWith ‖mixedEmbedding K (u : K)‖₊ fun x : mixedSpace K ↦ u • x :=
    lipschitzWith_smul _
  rw [← Set.image_smul]
  exact hC.isBounded_image (isBounded_normLeOne K)

open scoped Classical in
/-- The frontier of a unit translate of Mathlib's norm-≤-one region is Lipschitz parametrizable in
codimension one: a unit acts by a homeomorphism, so this frontier is the Lipschitz image of
{lean}`frontier (normLeOne K)`. -/
private theorem isLipschitzParametrizable_frontier_unitSMul_normLeOne (u : (𝓞 K)ˣ) :
    TauCeti.IsLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1)
      (frontier (u • normLeOne K)) := by
  have hC : LipschitzWith ‖mixedEmbedding K (u : K)‖₊ fun x : mixedSpace K ↦ u • x :=
    lipschitzWith_smul _
  refine .mono (.image hC (isLipschitzParametrizable_frontier_normLeOne K)) ?_
  rw [Set.image_smul]
  simp only [← Set.preimage_smul_inv]
  exact (continuous_const_mul _).frontier_preimage_subset _

open scoped Classical in
/-- *The norm-≤-one section of the ray fundamental domain is bounded.* It is carved out of a
finite union of unit translates of Mathlib's norm-≤-one region, and each translate is bounded
because the unit acts by a Lipschitz map. -/
theorem isBounded_rayFundamentalDomain_inter_normLeOne (𝔪 : Modulus K) :
    Bornology.IsBounded
      (rayFundamentalDomain 𝔪 ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) := by
  rw [rayFundamentalDomain_inter_normLeOne_eq]
  exact (Bornology.isBounded_iUnion.2 fun q ↦ isBounded_unitSMul_normLeOne _).subset
    Set.inter_subset_right

/-- *The norm-≤-one section of the ray fundamental domain is measurable*: the domain itself is
measurable and the mixed norm is continuous. -/
theorem measurableSet_rayFundamentalDomain_inter_normLeOne (𝔪 : Modulus K) :
    MeasurableSet (rayFundamentalDomain 𝔪 ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) :=
  (measurableSet_rayFundamentalDomain 𝔪).inter
    (measurableSet_le (mixedEmbedding.continuous_norm K).measurable measurable_const)

open scoped Classical in
/-- *The norm-≤-one section of the ray fundamental domain is bounded and measurable, and its
frontier is Lipschitz parametrizable in codimension one.* The first and third conclusions are
exactly the two hypotheses hDb and hDfr of
{name (scope := "TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount")}`TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le`,
the lattice-point count with a power-saving error, applied to the region counting the algebraic
integers of a fixed ray class; the second is what gives that region a measure at all. This is the
analogue, for an arbitrary modulus, of {name}`isLipschitzParametrizable_frontier_normLeOne` for the
trivial one, whose ray fundamental domain is Mathlib's fundamental cone.

The section is {lean}`posRegion 𝔪` intersected with finitely many unit translates of
{lean}`normLeOne K`. The translates are bounded and each has a frontier that is a Lipschitz image of
{lean}`frontier (normLeOne K)`; the positivity region is unbounded, but
{name}`frontier_inter_subset` pairs its frontier with the _closure of the translates_, so the piece
it contributes is a bounded subset of the finitely many coordinate hyperplanes prescribed by the
infinite part of {lean}`𝔪`. -/
theorem isLipschitzParametrizable_frontier_rayFundamentalDomain (𝔪 : Modulus K) :
    Bornology.IsBounded
        (rayFundamentalDomain 𝔪 ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) ∧
      MeasurableSet (rayFundamentalDomain 𝔪 ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) ∧
        TauCeti.IsLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1)
          (frontier (rayFundamentalDomain 𝔪 ∩
            {x : mixedSpace K | mixedEmbedding.norm x ≤ 1})) := by
  refine ⟨isBounded_rayFundamentalDomain_inter_normLeOne 𝔪,
    measurableSet_rayFundamentalDomain_inter_normLeOne 𝔪, ?_⟩
  rw [rayFundamentalDomain_inter_normLeOne_eq, Set.inter_comm]
  set A : Set (mixedSpace K) := ⋃ q : (𝓞 K)ˣ ⧸ unitsCongruenceSubgroupSupTorsion 𝔪,
    rayUnitRepresentative 𝔪 q • normLeOne K
  have hAbdd : Bornology.IsBounded A :=
    Bornology.isBounded_iUnion.2 fun q ↦ isBounded_unitSMul_normLeOne _
  have hAfr : TauCeti.IsLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1) (frontier A) :=
    .mono (.iUnion fun q ↦ isLipschitzParametrizable_frontier_unitSMul_normLeOne _)
      (by simpa using Set.finite_univ.frontier_biUnion_subset fun q ↦
            rayUnitRepresentative 𝔪 q • normLeOne K)
  exact .mono (.union (.mono hAfr Set.inter_subset_left)
    (isLipschitzParametrizable_closure_inter_frontier_posRegion 𝔪 hAbdd))
    (frontier_inter_subset A (posRegion 𝔪))

end TauCeti.GlobalNumberFields
