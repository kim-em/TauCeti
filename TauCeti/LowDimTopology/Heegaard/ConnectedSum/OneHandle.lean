/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CobordismDegree
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Flavor
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# The one-handle map and the absolute grading of connected sums with $`S^1 \times S^2`

Attaching a four-dimensional one-handle to $`Y \times [0, 1]` gives a cobordism $`W` from $`Y` to
$`Y \# (S^1 \times S^2)`. Its Heegaard Floer map sends a generator $`x` to $`x \times \theta^+`,
where $`\theta^+` is the top generator of $`S^1 \times S^2` (Ozsváth–Szabó, *Holomorphic triangles
and invariants for smooth four-manifolds*, §4.3). In the connected sum
{name}`TauCeti.HeegaardRegionSystem.sumCircleTimesSphere` of a pointed diagram with the genus-one
diagram of $`S^1 \times S^2`, the generators are the pairs $`(x, i)` of a generator $`x` of the
original diagram and one of the two new intersection points, $`p = 0` and $`q = 1`, and $`p` is the
top one: every Maslov grading is $`(x, i) \mapsto gr(x) - i` for a Maslov grading $`gr` of the
original diagram
({name}`TauCeti.HeegaardRegionSystem.isMaslovGrading_sumCircleTimesSphere_iff_exists`). So the
one-handle map is $`x \mapsto (x, p)` ({forward}`TauCeti.HeegaardRegionSystem.oneHandleMap`),
defined here with coefficients in any semiring. It is a chain map for the minus and infinity
differentials, and for the hat differential when $`r_0` contains a basepoint
({forward}`TauCeti.HeegaardRegionSystem.minusDifferential_comp_oneHandleMap`,
{forward}`TauCeti.HeegaardRegionSystem.infinityDifferential_comp_oneHandleMap`,
{forward}`TauCeti.HeegaardRegionSystem.hatDifferential_comp_oneHandleMap`), because these
differentials of the connected sum are two copies of those of the original diagram.

The relative gradings leave one constant free on each side. The absolute grading of Ozsváth and
Szabó fixes it by requiring every cobordism map to be homogeneous of degree
$`(c_1(\mathfrak{s})^2 - 2 \chi(W) - 3 \sigma(W)) / 4` ({name}`LinearMap.cobordismDegree`). For the
one-handle cobordism of a rational homology sphere, $`W` is homotopy equivalent to $`Y \lor S^1`, so
$`H^2(W, \partial W; \mathbb{Q}) \cong H_2(W; \mathbb{Q}) = H_2(Y; \mathbb{Q}) = 0`, and
$`\chi(W) = \chi(Y \times [0, 1]) - 1 = -1`. The degree is therefore $`(0 + 2 - 0) / 4 = 1 / 2`
({name}`LinearMap.cobordismDegree_of_subsingleton`). This file derives the absolute grading of the
connected sum from this one-handle model:

* *Homogeneity.* For gradings $`gr` of the original diagram and $`gr'` of the connected sum, the
  one-handle map on the hat complex, with nonzero coefficients, is homogeneous of degree $`\delta`
  exactly when $`gr'(x, p) = gr(x) + \delta` for every $`x`
  ({forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_oneHandleMap_hatGrading_iff`). It is then
  homogeneous of degree $`\delta` on the minus and infinity complexes as well
  ({forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_oneHandleMap_minusGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_oneHandleMap_infinityGrading`).
* *The normalization.* When $`gr'` is a Maslov grading, the one-handle map is homogeneous of degree
  $`\delta` exactly when $`gr'` is $`(x, i) \mapsto gr(x) + \delta - i`
  ({forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_oneHandleMap_iff_eq_addBasepointGrading`).
  With the degree $`1 / 2` of the one-handle cobordism, read off its rational cohomology
  ({forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_oneHandleMap_cobordismDegree_iff`), the two
  generators $`(x, p)` and $`(x, q)` lie in degrees $`\operatorname{gr}(x) + 1 / 2` and
  $`\operatorname{gr}(x) - 1 / 2`: the factor $`\widehat{HF}(S^1 \times S^2)` is graded
  symmetrically about $`0`.
* *Iterated sums.* In the $`k`-fold connected sum
  ({name}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere`), gradings of every stage for
  which each one-handle map is homogeneous of degree $`1 / 2` give the generator $`(x, \varepsilon)`
  the degree $`gr(x) + k / 2 - \#\{i \mid \varepsilon(i) = 1\}`
  ({forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_grading_eq`).
* *The standard generators of $`\#^k (S^1 \times S^2)`.* Starting from the genus-one diagram of
  $`S^3`, whose generator has degree $`0` (the zero-handle normalization), the generator
  $`\varepsilon` of the diagram of $`\#^k (S^1 \times S^2)` has degree
  $`k / 2 - \#\{i \mid \varepsilon(i) = 1\}`
  ({forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq`). These
  are the degrees of the exterior algebra $`\Lambda^* H^1(\#^k (S^1 \times S^2))` shifted down by
  $`k / 2`, symmetric about $`0`: the top generator $`0` has degree $`k / 2` and the bottom one
  degree $`-k / 2`
  ({forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_add_grading_rev`).

As in {module}`TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are counts of domains
rather than of holomorphic disks.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.oneHandleMap`: the one-handle map $`x \mapsto (x, p)`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.hatDifferential_comp_oneHandleMap`,
  {forward}`TauCeti.HeegaardRegionSystem.minusDifferential_comp_oneHandleMap`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityDifferential_comp_oneHandleMap`: it is a chain map
  (for the hat differential when $`r_0` contains a basepoint).
* {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_oneHandleMap_iff_eq_addBasepointGrading` and
  {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_oneHandleMap_cobordismDegree_iff`: the
  one-handle normalization of the grading of the connected sum.
* {forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_grading_eq` and
  {forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq`: the
  absolute degrees of the generators of the $`k`-fold connected sum and of $`\#^k (S^1 \times S^2)`.

## References

* P. Ozsváth and Z. Szabó, _Holomorphic triangles and invariants for smooth four-manifolds_,
  Adv. Math. *202* (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), §4.3 (the
  maps of one-handles) and Theorem 7.1 (the degree of the cobordism maps).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §3 ($`HF^+(\#^k (S^1 \times S^2))` with
  its absolute grading).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### The one-handle map -/

section Map

variable (R : Type*) [Semiring R] (r₀ : Region)

/-- The *one-handle map* $`x \mapsto (x, p)` from the chains of a diagram to those of its connected
sum with $`S^1 \times S^2` in the region {lean}`r₀`, with coefficients in {lean}`R`: the chain with
components $`c` at the generators $`(x, p)` and $`0` at the generators $`(x, q)`. -/
noncomputable def oneHandleMap :
    (H.Generator →₀ R) →ₗ[R] (H.sumCircleTimesSphere r₀).Generator →₀ R :=
  (H.addBasepointChainProdEquiv r₀).symm.toLinearMap ∘ₗ LinearMap.inl R _ _

variable {R r₀}

/-- The one-handle map is the inverse splitting of $`(c, 0)`. -/
theorem oneHandleMap_apply (c : H.Generator →₀ R) :
    H.oneHandleMap R r₀ c = (H.addBasepointChainProdEquiv r₀).symm (c, 0) :=
  (rfl)

/-- The splitting of the image of the one-handle map is $`(c, 0)`. -/
@[simp]
theorem addBasepointChainProdEquiv_oneHandleMap (c : H.Generator →₀ R) :
    H.addBasepointChainProdEquiv r₀ (H.oneHandleMap R r₀ c) = (c, 0) := by
  rw [oneHandleMap_apply, LinearEquiv.apply_symm_apply]

/-- The image of {lean}`c` under the one-handle map has coefficient {lean}`c x` at the generator
$`(x, p)`. -/
@[simp]
theorem oneHandleMap_apply_addBasepointGenerator_zero (c : H.Generator →₀ R) (x : H.Generator) :
    H.oneHandleMap R r₀ c (H.addBasepointGenerator r₀ x 0) = c x :=
  H.addBasepointChainProdEquiv_symm_apply_zero r₀ c 0 x

/-- The image of the one-handle map has no component at the generators $`(x, q)`. -/
@[simp]
theorem oneHandleMap_apply_addBasepointGenerator_one (c : H.Generator →₀ R) (x : H.Generator) :
    H.oneHandleMap R r₀ c (H.addBasepointGenerator r₀ x 1) = 0 :=
  H.addBasepointChainProdEquiv_symm_apply_one r₀ c 0 x

/-- The one-handle map sends the basis chain {lean}`Finsupp.single x a` to
$`\operatorname{single}((x, p), a)`. -/
@[simp]
theorem oneHandleMap_single (x : H.Generator) (a : R) :
    H.oneHandleMap R r₀ (Finsupp.single x a) =
      Finsupp.single (H.addBasepointGenerator r₀ x 0) a := by
  rw [oneHandleMap_apply, LinearEquiv.symm_apply_eq, addBasepointChainProdEquiv_single_zero]

/-- The one-handle map is injective. -/
theorem oneHandleMap_injective : Function.Injective (H.oneHandleMap R r₀) := fun c c' h => by
  simpa using congrArg (H.addBasepointChainProdEquiv r₀) h

/-- If a map {lean}`f` of the chains of the connected sum acts as {lean}`f'` on both components of
the splitting, then the one-handle map intertwines {lean}`f'` with {lean}`f`. -/
private theorem comp_oneHandleMap_of_prodMap {f' : (H.Generator →₀ R) →ₗ[R] H.Generator →₀ R}
    {f : ((H.sumCircleTimesSphere r₀).Generator →₀ R) →ₗ[R]
      (H.sumCircleTimesSphere r₀).Generator →₀ R}
    (hf : (H.addBasepointChainProdEquiv r₀).toLinearMap ∘ₗ f =
      f'.prodMap f' ∘ₗ (H.addBasepointChainProdEquiv r₀).toLinearMap) :
    f ∘ₗ H.oneHandleMap R r₀ = H.oneHandleMap R r₀ ∘ₗ f' := by
  refine LinearMap.ext fun c => (H.addBasepointChainProdEquiv r₀).injective ?_
  have h := LinearMap.congr_fun hf (H.oneHandleMap R r₀ c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    addBasepointChainProdEquiv_oneHandleMap, LinearMap.prodMap_apply, map_zero] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, addBasepointChainProdEquiv_oneHandleMap]

end Map

section Differential

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  {χ : Region → ℤ}

omit [Fintype Basepoint] in
/-- *The one-handle map is a chain map for the hat differentials* when {lean}`r₀` contains a
basepoint. -/
theorem hatDifferential_comp_oneHandleMap (hr₀ : r₀ ∈ Set.range H.basepoint) :
    (H.sumCircleTimesSphere r₀).hatDifferential (sumCircleTimesSphereEuler χ r₀) ∘ₗ
        H.oneHandleMap (ZMod 2) r₀ =
      H.oneHandleMap (ZMod 2) r₀ ∘ₗ H.hatDifferential χ := by
  refine H.comp_oneHandleMap_of_prodMap ?_
  rw [H.hatDifferential_sumCircleTimesSphere_eq_hatDifferential_addBasepoint r₀ hr₀]
  exact H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀

/-- *The one-handle map is a chain map for the minus differentials.* -/
theorem minusDifferential_comp_oneHandleMap :
    (H.sumCircleTimesSphere r₀).minusDifferential (sumCircleTimesSphereEuler χ r₀) ∘ₗ
        H.oneHandleMap (ZMod 2)[X] r₀ =
      H.oneHandleMap (ZMod 2)[X] r₀ ∘ₗ H.minusDifferential χ :=
  H.comp_oneHandleMap_of_prodMap
    (H.addBasepointChainProdEquiv_comp_minusDifferential_sumCircleTimesSphere r₀)

/-- *The one-handle map is a chain map for the infinity differentials.* -/
theorem infinityDifferential_comp_oneHandleMap :
    (H.sumCircleTimesSphere r₀).infinityDifferential (sumCircleTimesSphereEuler χ r₀) ∘ₗ
        H.oneHandleMap (ZMod 2)[T;T⁻¹] r₀ =
      H.oneHandleMap (ZMod 2)[T;T⁻¹] r₀ ∘ₗ H.infinityDifferential χ :=
  H.comp_oneHandleMap_of_prodMap
    (H.addBasepointChainProdEquiv_comp_infinityDifferential_sumCircleTimesSphere r₀)

end Differential

/-! ### Homogeneity of the one-handle map -/

section Grading

variable {H} (R : Type*) [CommRing R] {r₀ : Region} {gr : H.Generator → ℚ}
  {gr' : (H.sumCircleTimesSphere r₀).Generator → ℚ} {δ : ℚ}

/-- *The degree of the one-handle map on the hat complex.* With nonzero coefficients, the one-handle
map is homogeneous of degree {lean}`δ` for gradings {lean}`gr` of the original diagram and
{lean}`gr'` of the connected sum exactly when $`gr'(x, p) = gr(x) + \delta` for every generator
$`x`. -/
theorem isHomogeneous_oneHandleMap_hatGrading_iff [Nontrivial R] :
    LinearMap.IsHomogeneous (H.oneHandleMap R r₀) (H.hatGrading R gr).piece
        ((H.sumCircleTimesSphere r₀).hatGrading R gr').piece δ ↔
      ∀ x, gr' (H.addBasepointGenerator r₀ x 0) = gr x + δ := by
  refine ⟨fun h x => ?_, fun h => LinearMap.isHomogeneous_def.2 fun q c hc => ?_⟩
  · -- Test homogeneity on the basis chain `single x 1`, of degree `gr(x)`.
    have hx := h.map_mem (InternalGrading.single_mem_finsupp_piece (g := gr) x (1 : R))
    rw [oneHandleMap_single, InternalGrading.single_mem_finsupp_piece_iff] at hx
    exact hx.resolve_left one_ne_zero
  · rw [InternalGrading.mem_finsupp_piece_iff] at hc ⊢
    intro g hg
    obtain ⟨⟨y, k⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
    rw [addBasepointGeneratorEquiv_apply] at hg ⊢
    fin_cases k
    · rw [Fin.zero_eta, oneHandleMap_apply_addBasepointGenerator_zero] at hg
      rw [Fin.zero_eta, h, hc y hg]
    · exact absurd (oneHandleMap_apply_addBasepointGenerator_one H _ y) hg

/-- The step shared by the minus and infinity flavors: if every nonzero coefficient
$`\operatorname{coeff}(c(x), k)` of {lean}`c` has $`gr(x) - 2 f(k) = q`, then every nonzero
coefficient of its image under the one-handle map has $`gr'(g) - 2 f(k) = q + \delta`. -/
private theorem oneHandleMap_degree_of_coeff {S K T : Type*} [Semiring S] [Zero T]
    (coeff : S → K → T) (hcoeff : ∀ k, coeff 0 k = 0) (f : K → ℚ)
    (h : ∀ x, gr' (H.addBasepointGenerator r₀ x 0) = gr x + δ) {c : H.Generator →₀ S} {q : ℚ}
    (hc : ∀ x k, coeff (c x) k ≠ 0 → gr x - 2 * f k = q) :
    ∀ g k, coeff (H.oneHandleMap S r₀ c g) k ≠ 0 → gr' g - 2 * f k = q + δ := by
  intro g k hg
  obtain ⟨⟨y, i⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  rw [addBasepointGeneratorEquiv_apply] at hg ⊢
  fin_cases i
  · rw [Fin.zero_eta, oneHandleMap_apply_addBasepointGenerator_zero] at hg
    rw [Fin.zero_eta, h, ← hc y k hg]
    ring
  · simp [hcoeff] at hg

/-- *The degree of the one-handle map on the minus complex.* If $`gr'(x, p) = gr(x) + \delta` for
every generator {lean}`x`, then the one-handle map is homogeneous of degree {lean}`δ` from $`CF^-`
graded by {lean}`gr` to $`CF^-` of the connected sum graded by {lean}`gr'`. -/
theorem isHomogeneous_oneHandleMap_minusGrading
    (h : ∀ x, gr' (H.addBasepointGenerator r₀ x 0) = gr x + δ) :
    LinearMap.IsHomogeneous (H.oneHandleMap R[X] r₀) (H.minusGrading R gr).piece
      ((H.sumCircleTimesSphere r₀).minusGrading R gr').piece δ := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [minusGrading_piece, mem_minusGradedPiece_iff] at hc ⊢
  exact H.oneHandleMap_degree_of_coeff (fun (a : R[X]) k => a.coeff k) (fun _ => coeff_zero _)
    (fun k : ℕ => (k : ℚ)) h hc

/-- *The degree of the one-handle map on the infinity complex.* If $`gr'(x, p) = gr(x) + \delta` for
every generator {lean}`x`, then the one-handle map is homogeneous of degree {lean}`δ` from
$`CF^\infty` graded by {lean}`gr` to $`CF^\infty` of the connected sum graded by {lean}`gr'`. -/
theorem isHomogeneous_oneHandleMap_infinityGrading
    (h : ∀ x, gr' (H.addBasepointGenerator r₀ x 0) = gr x + δ) :
    LinearMap.IsHomogeneous (H.oneHandleMap R[T;T⁻¹] r₀) (H.infinityGrading R gr).piece
      ((H.sumCircleTimesSphere r₀).infinityGrading R gr').piece δ := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [infinityGrading_piece, mem_infinityGradedPiece_iff] at hc ⊢
  exact H.oneHandleMap_degree_of_coeff (fun (a : R[T;T⁻¹]) k => a.coeff k) (fun _ => rfl)
    (fun k : ℤ => (k : ℚ)) h hc

end Grading

/-! ### The one-handle normalization -/

section Normalization

variable {H} [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  (R : Type*) [CommRing R] [Nontrivial R] {r₀ : Region} {χ : Region → ℤ} {gr : H.Generator → ℚ}
  {gr' : (H.sumCircleTimesSphere r₀).Generator → ℚ}

/-- *The one-handle normalization of the grading of a connected sum with $`S^1 \times S^2`.* For a
Maslov grading {lean}`gr'` of the connected sum, the one-handle map on the hat complex is
homogeneous of degree {lean}`δ` exactly when {lean}`gr'` is $`(x, i) \mapsto gr(x) + \delta - i`. In
particular $`x \mapsto gr(x) + \delta` is then a Maslov grading of the original diagram. -/
theorem isHomogeneous_oneHandleMap_iff_eq_addBasepointGrading
    (hgr' : (H.sumCircleTimesSphere r₀).IsMaslovGrading (sumCircleTimesSphereEuler χ r₀) gr')
    (δ : ℚ) :
    LinearMap.IsHomogeneous (H.oneHandleMap R r₀) (H.hatGrading R gr).piece
        ((H.sumCircleTimesSphere r₀).hatGrading R gr').piece δ ↔
      gr' = H.addBasepointGrading r₀ fun x => gr x + δ := by
  rw [isHomogeneous_oneHandleMap_hatGrading_iff]
  refine ⟨fun h => funext fun g => ?_, fun h x => by simp [h]⟩
  obtain ⟨⟨x, k⟩, rfl⟩ := (H.addBasepointGeneratorEquiv r₀).surjective g
  rw [addBasepointGeneratorEquiv_apply, addBasepointGrading_addBasepointGenerator]
  fin_cases k
  · simp [h x]
  · simp [((isMaslovGrading_sumCircleTimesSphere_iff r₀).mp hgr').2 x, h x]

/-- *The one-handle normalization through the cobordism degree.* Let {lean}`A` and {lean}`B` be the
rational cohomology groups $`H^2(W, \partial W; \mathbb{Q})` and $`H^2(W; \mathbb{Q})` of the
one-handle cobordism $`W` from a rational homology sphere $`Y` to $`Y \# (S^1 \times S^2)`, with
{lean}`P` the cup product pairing, {lean}`j` the forgetful map and {lean}`c` the first Chern class
of a spinᶜ structure. Here $`A \cong H_2(W; \mathbb{Q}) = H_2(Y; \mathbb{Q})` vanishes and
$`\chi(W) = -1`. For a Maslov grading {lean}`gr'` of the connected sum, the one-handle map on the
hat complex is homogeneous of the cobordism degree $`(c^2 - 2 \chi(W) - 3 \sigma(W)) / 4` exactly
when {lean}`gr'` is $`(x, i) \mapsto gr(x) + 1 / 2 - i`. -/
theorem isHomogeneous_oneHandleMap_cobordismDegree_iff {A B : Type*} [AddCommGroup A]
    [Module ℚ A] [Subsingleton A] [AddCommGroup B] [Module ℚ B] (P : A →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (j : A →ₗ[ℚ] B) (c : B)
    (hgr' : (H.sumCircleTimesSphere r₀).IsMaslovGrading (sumCircleTimesSphereEuler χ r₀) gr') :
    LinearMap.IsHomogeneous (H.oneHandleMap R r₀) (H.hatGrading R gr).piece
        ((H.sumCircleTimesSphere r₀).hatGrading R gr').piece (P.cobordismDegree j c (-1)) ↔
      gr' = H.addBasepointGrading r₀ fun x => gr x + 1 / 2 := by
  rw [LinearMap.cobordismDegree_of_subsingleton,
    isHomogeneous_oneHandleMap_iff_eq_addBasepointGrading R hgr']
  norm_num

end Normalization

/-! ### Iterated connected sums and $`\#^k (S^1 \times S^2)` -/

section Iterate

variable {H} [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  (R : Type*) [CommRing R] [Nontrivial R] {r₀ : Region} {χ : Region → ℤ}

/-- *The absolute grading of the {lean}`k`-fold connected sum with $`S^1 \times S^2`.* Let
$`\operatorname{gr}(m)` be a grading of the $`m`-fold connected sum for every $`m`, a Maslov grading
for $`m > 0`, such that each one-handle map, from the $`m`-fold sum to the $`(m + 1)`-fold one, is
homogeneous on the hat complexes of the degree $`1 / 2` of the one-handle cobordism. Then the
generator $`(x, \varepsilon)` of the {lean}`k`-fold connected sum has degree
$`\operatorname{gr}(0)(x) + k / 2 - \#\{i \mid \varepsilon(i) = 1\}`. -/
theorem iterateSumCircleTimesSphere_grading_eq
    {gr : ∀ m, (H.iterateSumCircleTimesSphere r₀ m).Generator → ℚ}
    (hgr : ∀ m, (H.iterateSumCircleTimesSphere r₀ (m + 1)).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler χ r₀ (m + 1)) (gr (m + 1)))
    (h : ∀ m, LinearMap.IsHomogeneous
      ((H.iterateSumCircleTimesSphere r₀ m).oneHandleMap R (IteratedSum.inl r₀ m))
      ((H.iterateSumCircleTimesSphere r₀ m).hatGrading R (gr m)).piece
      ((H.iterateSumCircleTimesSphere r₀ (m + 1)).hatGrading R (gr (m + 1))).piece (1 / 2))
    (x : H.Generator) : ∀ (k : ℕ) (ε : Fin k → Fin 2),
      gr k (H.iterateSumCircleTimesSphereGenerator r₀ x k ε) =
        gr 0 x + k / 2 - ∑ i, (ε i : ℚ)
  | 0, ε => by simp
  | k + 1, ε => by
    have hgr' := hgr k
    rw [iterateSumCircleTimesSphereEuler_succ] at hgr'
    have hstep := (isHomogeneous_oneHandleMap_iff_eq_addBasepointGrading R hgr' _).mp (h k)
    rw [iterateSumCircleTimesSphereGenerator_succ, hstep, addBasepointGrading_addBasepointGenerator,
      iterateSumCircleTimesSphere_grading_eq hgr h x k, Fin.sum_univ_castSucc]
    simp only [Fin.init, Nat.cast_add, Nat.cast_one]
    ring

/-- *The absolute grading of $`\#^k (S^1 \times S^2)`.* In the {lean}`k`-fold connected sum of the
genus-one diagram of $`S^3` with $`S^1 \times S^2`, let $`\operatorname{gr}(m)` be gradings of every
stage, Maslov gradings after the first, such that the generator of $`S^3` has degree $`0` and each
one-handle map is homogeneous of degree $`1 / 2` on the hat complexes. Then the generator {lean}`ε`
has degree $`k / 2 - \#\{i \mid \varepsilon(i) = 1\}`: the top generator $`0` has degree $`k / 2`,
and the degrees are those of $`\Lambda^* H^1(\#^k (S^1 \times S^2))` shifted down by $`k / 2`. -/
theorem iterateSumCircleTimesSphere_lensSpace_grading_eq
    {gr : ∀ m, ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 m).Generator → ℚ}
    (hgr : ∀ m, ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 (m + 1)).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 (m + 1)) (gr (m + 1)))
    (h₀ : gr 0 (lensSpaceGenerator 1 1 0 0) = 0)
    (h : ∀ m, LinearMap.IsHomogeneous
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 m).oneHandleMap R (IteratedSum.inl 0 m))
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 m).hatGrading R (gr m)).piece
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 (m + 1)).hatGrading R
        (gr (m + 1))).piece (1 / 2))
    (k : ℕ) (ε : Fin k → Fin 2) :
    gr k ((lensSpace 1 1 0).iterateSumCircleTimesSphereGenerator 0
        (lensSpaceGenerator 1 1 0 0) k ε) =
      k / 2 - ∑ i, (ε i : ℚ) := by
  rw [iterateSumCircleTimesSphere_grading_eq R hgr h, h₀, zero_add]

/-- *The absolute grading of $`\#^k (S^1 \times S^2)` is symmetric about $`0`.* Under the hypotheses
of {name}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq`, exchanging
the two new points on every new $`\alpha`-curve negates the degree. In particular the bottom
generator, with $`\varepsilon i = 1` for every $`i`, has degree $`-k / 2`. -/
theorem iterateSumCircleTimesSphere_lensSpace_grading_add_grading_rev
    {gr : ∀ m, ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 m).Generator → ℚ}
    (hgr : ∀ m, ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 (m + 1)).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 (m + 1)) (gr (m + 1)))
    (h₀ : gr 0 (lensSpaceGenerator 1 1 0 0) = 0)
    (h : ∀ m, LinearMap.IsHomogeneous
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 m).oneHandleMap R (IteratedSum.inl 0 m))
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 m).hatGrading R (gr m)).piece
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 (m + 1)).hatGrading R
        (gr (m + 1))).piece (1 / 2))
    (k : ℕ) (ε : Fin k → Fin 2) :
    gr k ((lensSpace 1 1 0).iterateSumCircleTimesSphereGenerator 0
        (lensSpaceGenerator 1 1 0 0) k ε) +
      gr k ((lensSpace 1 1 0).iterateSumCircleTimesSphereGenerator 0
        (lensSpaceGenerator 1 1 0 0) k fun i => (ε i).rev) = 0 := by
  have hrev (i : Fin 2) : ((i.rev : Fin 2) : ℚ) = 1 - i := by fin_cases i <;> norm_num
  rw [iterateSumCircleTimesSphere_lensSpace_grading_eq R hgr h₀ h,
    iterateSumCircleTimesSphere_lensSpace_grading_eq R hgr h₀ h]
  simp only [hrev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

end Iterate

end HeegaardRegionSystem

end TauCeti
