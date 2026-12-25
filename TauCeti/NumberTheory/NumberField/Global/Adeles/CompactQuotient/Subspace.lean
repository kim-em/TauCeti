/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.Topology.Algebra.GroupAction.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the adelic quotient of a rational subspace

Let $`K` be a number field with adele ring $`\mathbb{A}[K]`, let $`\iota` be a type and let $`Z` be
a $`K`-subspace of $`\iota \to K`. Its _adelic points_ $`Z(\mathbb{A})` are the
$`\mathbb{A}[K]`-span of the coordinatewise image of $`Z` in $`\iota \to \mathbb{A}[K]`, and its
_rational points_ $`Z(K)` are the image of $`Z` itself, an additive subgroup of $`Z(\mathbb{A})`.
When $`Z` is finite-dimensional, the quotient $`Z(\mathbb{A}) / Z(K)` is compact.

A basis $`b_1, \ldots, b_d` of $`Z` makes every adelic point a combination $`\sum_j a_j b_j` with
$`a_j \in \mathbb{A}[K]`. Translating each coefficient by an element of $`K` into the compact set of
representatives of $`\mathbb{A}[K] / K` moves the point by a rational point into the image of a
compact box $`D^d` under the continuous map $`a \mapsto \sum_j a_j b_j`. When $`\iota` is finite
every subspace is finite-dimensional, so the compactness holds for all subspaces of $`K^{\iota}`.

## Main definitions

* {forward}`Submodule.adelicPoints`: the adelic points $`Z(\mathbb{A})` of a subspace $`Z`.
* {forward}`Submodule.rationalPoints`: the rational points $`Z(K)` as a subgroup of
  $`Z(\mathbb{A})`.

## Main results

* {forward}`Submodule.adelicPoints_le_iff`: $`Z(\mathbb{A})` lies in an $`\mathbb{A}[K]`-submodule
  exactly when the images of the vectors of $`Z` do.
* {forward}`Submodule.adelicPoints_pi_bot`: the adelic points of the subspace of vectors vanishing
  on $`S \subseteq \iota` are the adelic vectors vanishing on $`S`, for $`\iota` finite.
* {forward}`Submodule.star_comp_dotProduct_mulVec_comp_eq_zero`: the sesquilinear pairing of a
  matrix over $`K` that vanishes on $`Z` vanishes, after mapping the matrix to $`R`, on the images
  of $`Z(\mathbb{A})` under a ring homomorphism $`F` from $`\mathbb{A}[K]` to $`R` whose composite
  $`F \circ \operatorname{algebraMap}(K, \mathbb{A}[K])` with the embedding of $`K` commutes with
  {name}`star`.
* {forward}`Submodule.adelicPoints_span`, {forward}`Submodule.mem_adelicPoints_span_range_iff`: the
  adelic points of the span of a set of vectors are the $`\mathbb{A}[K]`-span of their images, and
  for finitely many vectors their adelic combinations.
* {forward}`Submodule.mem_adelicPoints_iff_exists_sum_smul`: the adelic points of $`Z` are the
  $`\mathbb{A}[K]`-combinations of the images of a basis of $`Z`.
* {forward}`Submodule.exists_isCompact_forall_exists_sub_mem_rationalPoints`: a compact set of
  representatives for $`Z(\mathbb{A}) / Z(K)`.
* {forward}`Submodule.compactSpace_adelicPoints_quotient`: the quotient $`Z(\mathbb{A}) / Z(K)` is
  compact.

## References

* The statement is the compactness of $`Z(\mathbb{A})/Z(E)` used by the formal proof in the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (the
  source's definition of adelic points, ported here as {forward}`Submodule.adelicPoints`, the
  source's definition of rational points, the source's compactness instance, ported here as
  {forward}`Submodule.compactSpace_adelicPoints_quotient`).
* It extends {name}`TauCeti.GlobalNumberFields.compactSpace_quotient_principalSubgroup`, the case of
  the line.

## Provenance

{forward}`Submodule.adelicPoints_span` and {forward}`Submodule.mem_adelicPoints_span_range_iff` are
ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
https://github.com/lsernau/grh-lean), file
[src/Lib/Weil/DualPair/ShortIsotropicVectors.lean][ShortIsotropicVectors], lines 263-273 (the
source's membership lemma, ported here as {forward}`Submodule.mem_adelicPoints_span_range_iff`).
There the span identity is an intermediate step of the membership criterion; here it is stated
separately for any set of vectors.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[ShortIsotropicVectors]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Pointwise

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- The _adelic points_ $`Z(\mathbb{A})` of a {lean}`K`-subspace {lean}`Z` of $`\iota \to K`: the
$`\mathbb{A}[K]`-span in $`\iota \to \mathbb{A}[K]` of the coordinatewise images
$`i \mapsto \operatorname{algebraMap}(K, \mathbb{A}[K])(z(i))` of the vectors $`z \in Z`. -/
noncomputable def adelicPoints (Z : Submodule K (ι → K)) : Submodule 𝔸[K] (ι → 𝔸[K]) :=
  span 𝔸[K] (Z.map ((Algebra.linearMap K 𝔸[K]).compLeft ι))

/-- The _rational points_ $`Z(K)` of a {lean}`K`-subspace {lean}`Z` of $`\iota \to K`, as an
additive subgroup of its adelic points: the coordinatewise images of the vectors of {lean}`Z`. -/
noncomputable def rationalPoints (Z : Submodule K (ι → K)) : AddSubgroup Z.adelicPoints :=
  (Z.map ((Algebra.linearMap K 𝔸[K]).compLeft ι)).toAddSubgroup.comap
    Z.adelicPoints.subtype.toAddMonoidHom

/-- The coordinatewise image of a vector of {lean}`Z` is an adelic point of {lean}`Z`. -/
theorem algebraMap_comp_mem_adelicPoints {Z : Submodule K (ι → K)} {z : ι → K} (hz : z ∈ Z) :
    (fun i ↦ algebraMap K 𝔸[K] (z i)) ∈ Z.adelicPoints :=
  subset_span ⟨z, hz, rfl⟩

/-- The adelic points of {lean}`Z` lie in an $`\mathbb{A}[K]`-submodule {lean}`N` of
$`\iota \to \mathbb{A}[K]` if and only if the coordinatewise images of all vectors of {lean}`Z` do.
-/
theorem adelicPoints_le_iff {Z : Submodule K (ι → K)} {N : Submodule 𝔸[K] (ι → 𝔸[K])} :
    Z.adelicPoints ≤ N ↔ ∀ z ∈ Z, (fun i ↦ algebraMap K 𝔸[K] (z i)) ∈ N :=
  span_le.trans ⟨fun h z hz ↦ h ⟨z, hz, rfl⟩, fun h _ ⟨z, hz, hx⟩ ↦ hx ▸ h z hz⟩

/-- Taking adelic points is monotone in the subspace. -/
theorem adelicPoints_mono {Z W : Submodule K (ι → K)} (h : Z ≤ W) :
    Z.adelicPoints ≤ W.adelicPoints :=
  adelicPoints_le_iff.mpr fun _ hz ↦ algebraMap_comp_mem_adelicPoints (h hz)

/-- For {lean}`ι` finite, the adelic points of the subspace of the vectors vanishing on
$`S \subseteq \iota` are the adelic vectors vanishing on {lean}`S`. -/
theorem adelicPoints_pi_bot [Finite ι] (S : Set ι) :
    (pi S fun _ ↦ ⊥ : Submodule K (ι → K)).adelicPoints = pi S fun _ ↦ ⊥ := by
  rw [adelicPoints, map_coe]
  exact span_image_map_pi_bot (algebraMap K 𝔸[K]) S

/-- For {lean}`ι` finite, an adelic vector is an adelic point of the subspace of the vectors
vanishing on $`S \subseteq \iota` if and only if it vanishes on {lean}`S`. -/
theorem mem_adelicPoints_pi_bot_iff [Finite ι] {S : Set ι} {a : ι → 𝔸[K]} :
    a ∈ (pi S fun _ ↦ (⊥ : Submodule K K)).adelicPoints ↔ ∀ r ∈ S, a r = 0 := by
  simp [adelicPoints_pi_bot, mem_pi]

open Matrix in
/-- If the pairing {lean}`fun (u v : ι → K) ↦ star u ⬝ᵥ J *ᵥ v` of a matrix {lean}`J` over {lean}`K`
vanishes on {lean}`Z`, and the composite $`f` := {lean}`F.comp (algebraMap K 𝔸[K])` of a ring
homomorphism {lean}`F` out of the adeles with the embedding of {lean}`K` commutes with {name}`star`
($`f(\operatorname{star}(c)) = \operatorname{star}(f(c))` for $`c : K`), then the pairing of
$`\operatorname{map}(J, f)` vanishes on the images under {lean}`F` of the adelic points of
{lean}`Z`: $`\operatorname{star}(F \circ b) \cdot \operatorname{map}(J, f)\,(F \circ a) = 0` for
$`a, b \in Z(\mathbb{A})`. -/
theorem star_comp_dotProduct_mulVec_comp_eq_zero [Star K] [Fintype ι] (Z : Submodule K (ι → K))
    {R : Type*} [CommSemiring R] [StarRing R] (F : 𝔸[K] →+* R)
    (hF : ∀ c : K, F.comp (algebraMap K 𝔸[K]) (star c) = star (F.comp (algebraMap K 𝔸[K]) c))
    {J : Matrix ι ι K} (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ J *ᵥ η = 0)
    {a b : ι → 𝔸[K]} (ha : a ∈ Z.adelicPoints) (hb : b ∈ Z.adelicPoints) :
    star (F ∘ b) ⬝ᵥ J.map (F.comp (algebraMap K 𝔸[K])) *ᵥ (F ∘ a) = 0 := by
  -- `Z(𝔸)` maps under `F` into the `R`-span of the images of `Z`.
  have h_le : Z.adelicPoints ≤ (span R ((F.comp (algebraMap K 𝔸[K]) ∘ ·) '' Z)).comap
      (F.toSemilinearMap.compLeftSemilinear ι) :=
    adelicPoints_le_iff.2 fun z hz ↦ subset_span ⟨z, hz, by ext; simp⟩
  have h_map {c : ι → 𝔸[K]} (hc : c ∈ Z.adelicPoints) :
      F ∘ c ∈ span R ((F.comp (algebraMap K 𝔸[K]) ∘ ·) '' Z) := by
    convert mem_comap.1 (h_le hc) using 1
    ext; simp
  exact (F.comp (algebraMap K 𝔸[K])).star_dotProduct_map_mulVec_eq_zero_of_mem_span hF hZ
    (h_map ha) (h_map hb)

/-- An adelic point of {lean}`Z` is a rational point if and only if it is the coordinatewise image
of a vector of {lean}`Z`. -/
@[simp]
theorem mem_rationalPoints_iff {Z : Submodule K (ι → K)} {x : Z.adelicPoints} :
    x ∈ Z.rationalPoints ↔ ∃ z ∈ Z, (fun i ↦ algebraMap K 𝔸[K] (z i)) = (x : ι → 𝔸[K]) :=
  Iff.rfl

/-- The adelic points of the span of a set {lean}`S` of vectors are the $`\mathbb{A}[K]`-span of the
coordinatewise images of the vectors of {lean}`S`. -/
theorem adelicPoints_span {S : Set (ι → K)} :
    (span K S).adelicPoints = span 𝔸[K] ((fun z i ↦ algebraMap K 𝔸[K] (z i)) '' S) := by
  have h_map : ⇑((Algebra.linearMap K 𝔸[K]).compLeft ι) = fun z i ↦ algebraMap K 𝔸[K] (z i) := by
    ext z i
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply]
  rw [adelicPoints, map_span, span_span_of_tower, h_map]

/-- The adelic points of the span of finitely many vectors $`z(i)` are the adelic combinations
$`\sum_i c(i) \cdot z(i)` of the $`z(i)`. -/
theorem mem_adelicPoints_span_range_iff {κ : Type*} [Fintype κ] {z : κ → ι → K}
    {a : ι → 𝔸[K]} :
    a ∈ (span K (Set.range z)).adelicPoints ↔
      ∃ c : κ → 𝔸[K], ∑ i, c i • (fun k ↦ algebraMap K 𝔸[K] (z i k)) = a := by
  rw [adelicPoints_span, ← Set.range_comp, mem_span_range_iff_exists_fun]
  rfl

/-- The adelic points of {lean}`Z` are the $`\mathbb{A}[K]`-combinations of the coordinatewise
images of a basis {lean}`b` of {lean}`Z`. -/
theorem mem_adelicPoints_iff_exists_sum_smul {Z : Submodule K (ι → K)} {d : Type*}
    [Fintype d] (b : Module.Basis d K Z) {x : ι → 𝔸[K]} :
    x ∈ Z.adelicPoints ↔
      ∃ a : d → 𝔸[K], ∑ j, a j • (fun i ↦ algebraMap K 𝔸[K] ((b j : ι → K) i)) = x := by
  have h_span : span K (Set.range (Z.subtype ∘ b)) = Z := by
    rw [Set.range_comp, span_image, b.span_eq, map_subtype_top]
  simpa only [h_span, Function.comp_apply, Submodule.subtype_apply] using
    mem_adelicPoints_span_range_iff (z := Z.subtype ∘ b) (a := x)

/-- *A compact set of representatives for $`Z(\mathbb{A}) / Z(K)`.* For a finite-dimensional
subspace {lean}`Z` of $`\iota \to K` there is a compact set $`C` of adelic points of {lean}`Z` such
that every adelic point of {lean}`Z` is a rational point plus an element of $`C`. -/
theorem exists_isCompact_forall_exists_sub_mem_rationalPoints (Z : Submodule K (ι → K))
    [FiniteDimensional K Z] :
    ∃ C : Set Z.adelicPoints, IsCompact C ∧
      ∀ x : Z.adelicPoints, ∃ y ∈ Z.rationalPoints, x - y ∈ C := by
  classical
  obtain ⟨D, hD, hcover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  let b := Module.finBasis K Z
  let v : Fin (Module.finrank K Z) → ι → 𝔸[K] := fun j i ↦ algebraMap K 𝔸[K] ((b j : ι → K) i)
  let F : (Fin (Module.finrank K Z) → 𝔸[K]) → Z.adelicPoints := fun a ↦
    ⟨∑ j, a j • v j, (mem_adelicPoints_iff_exists_sum_smul b).mpr ⟨a, rfl⟩⟩
  have hF : Continuous F := (continuous_finsetSum _ fun j _ ↦
    (continuous_apply j).smul continuous_const).subtype_mk _
  refine ⟨F '' Set.univ.pi fun _ ↦ D, (isCompact_univ_pi fun _ ↦ hD).image hF, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mem_adelicPoints_iff_exists_sum_smul b).mp x.property
  choose k hk using fun j ↦ hcover (a j)
  -- The rational point to subtract is the image of `w = ∑ kⱼ bⱼ ∈ Z`.
  let w : ι → K := ∑ j, k j • (b j : ι → K)
  have hw : w ∈ Z := Z.sum_mem fun j _ ↦ Z.smul_mem _ (b j).property
  refine ⟨⟨_, algebraMap_comp_mem_adelicPoints hw⟩, mem_rationalPoints_iff.mpr ⟨w, hw, rfl⟩,
    fun j ↦ a j - algebraMap K 𝔸[K] (k j), fun j _ ↦ hk j, Subtype.ext ?_⟩
  -- Both sides are `∑ (aⱼ - kⱼ) • vⱼ`; the image of `w` is `∑ kⱼ • vⱼ`.
  have hwv : (fun i ↦ algebraMap K 𝔸[K] (w i)) = ∑ j, algebraMap K 𝔸[K] (k j) • v j := by
    ext i
    simp [w, v, Finset.sum_apply, Algebra.smul_def]
  simp only [F, v, AddSubgroupClass.coe_sub, hwv, ← ha, sub_smul, Finset.sum_sub_distrib]

/-- *The adelic quotient of a rational subspace is compact.* For a finite-dimensional subspace
{lean}`Z` of $`\iota \to K`, the quotient $`Z(\mathbb{A}) / Z(K)` of its adelic points by its
rational points is compact. -/
instance compactSpace_adelicPoints_quotient (Z : Submodule K (ι → K)) [FiniteDimensional K Z] :
    CompactSpace (Z.adelicPoints ⧸ Z.rationalPoints) := by
  obtain ⟨C, hC, hcover⟩ := Z.exists_isCompact_forall_exists_sub_mem_rationalPoints
  have hCZ : C + (Z.rationalPoints : Set Z.adelicPoints) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦
      let ⟨y, hy, hxy⟩ := hcover x
      ⟨x - y, hxy, y, hy, sub_add_cancel x y⟩
  exact QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ hC hCZ

end Submodule
