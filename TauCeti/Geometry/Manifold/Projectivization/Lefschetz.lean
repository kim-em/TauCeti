/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Connectivity
public import TauCeti.Geometry.Manifold.RegularValue.Polynomial
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.Topology.Algebra.Projectivization

import TauCeti.Geometry.Manifold.Complex.ReciprocalExhaustion
import TauCeti.Topology.Algebra.Projectivization.AffineDistance
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# Lefschetz hyperplane theorems in homotopy and homology

Let $`X \subseteq \mathbb{C}\mathbb{P}^n` be a closed subset and $`H = \{x_i = 0\}` a coordinate
hyperplane, with complement the standard affine chart $`U_i =` {name}`Projectivization.affineOpen`
$`i \cong \mathbb{C}^n`. Suppose that the affine part
$`Z = \operatorname{affineChart}(i) '' (X \cap U_i) \subseteq \mathbb{C}^n` carries a complex
manifold structure of finite complex dimension $`d` for which the inclusion $`Z \to \mathbb{C}^n` is
a smooth holomorphic immersion; nothing is assumed about $`X` along the hyperplane section
$`X \cap H`, where $`X` may be singular.

For almost every centre $`c \in \mathbb{C}^n`, the squared Euclidean distance
$`\rho(z) = \lVert z - c \rVert^2` on $`Z` is a Morse function
({name}`TauCeti.ae_isMorse_norm_sq_sub_comp`). Because $`Z \to \mathbb{C}^n` is a holomorphic
immersion, $`\rho` is strictly plurisubharmonic, so its reciprocal transform $`(1 + \rho)^{-1}` is a
Morse function on $`Z` whose critical points all have real Morse index at least $`d`
({name}`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.le_manifoldMorseIndex_inv_one_add`). Read on
$`X`, this reciprocal transform extends by $`0` across $`X \cap H` to the continuous function $`F =`
{name}`Projectivization.affineChartInvOneAddDistSq` $`i\ c`, which takes values in $`[0, 1]` and is
strictly positive outside $`X \cap H`. The construction uses only that the affine coordinates give a
holomorphic immersion, so it applies to any compact space $`X` with a continuous map
$`P : X \to \mathbb{C}\mathbb{P}^n` and a map $`j : M \to X` from a complex manifold into
$`P^{-1}(U_i)` whose affine coordinates $`z \mapsto \operatorname{affineChart}(i, P(j(z)))` form a
holomorphic immersion, with $`F = \operatorname{affineChartInvOneAddDistSq}(i, c) \circ P`
({forward}`TauCeti.exists_isMorse_affineChartInvOneAddDistSq_comp`). Taking for $`P` a Veronese map
turns a hypersurface section into a hyperplane section.

Consequently, whenever $`X \cap H` admits a neighbourhood $`W` in $`X` whose inclusion
$`(X \cap H) \hookrightarrow W` is a weak homotopy equivalence (for example when $`W` deformation
retracts onto $`X \cap H`), compactness of $`X` places a positive sublevel $`\{F \le \delta\}`
inside $`W`, and reversed handle attachments of $`F` of index at least $`d` yield Milnor's relative
homotopy Lefschetz theorem (Theorem 7.4):

* the relative homotopy sets $`\pi_j(X, X \cap H, a_0)` vanish for $`1 \le j < d`
  ({forward}`TauCeti.subsingleton_relHomotopyGroup_notMem_affineOpen`);
* the inclusion $`X \cap H \hookrightarrow X` induces surjections
  $`\pi_j(X \cap H, a_0) \to \pi_j(X, a_0)` for $`j < d` and bijections for $`j + 1 < d`
  ({forward}`TauCeti.surjective_homotopyGroupMap_notMem_affineOpen`,
  {forward}`TauCeti.bijective_homotopyGroupMap_notMem_affineOpen`).

Directly from the cellular homology of the same high-index cell attachments — without passing
through Hurewicz or homotopy groups — if $`(X \cap H) \hookrightarrow W` induces isomorphisms on
singular homology in the relevant degrees with coefficients in an object $`R` of an abelian category
with small coproducts, then:

* the relative singular homology $`H_j(X, X \cap H; R)` vanishes for $`j < d`
  ({forward}`TauCeti.isZero_singularHomology_notMem_affineOpen`);
* the inclusion $`X \cap H \hookrightarrow X` induces epimorphisms on $`H_j(\cdot; R)` for $`j < d`
  and isomorphisms for $`j + 1 < d` ({forward}`TauCeti.epi_homologyMap_notMem_affineOpen`,
  {forward}`TauCeti.isIso_homologyMap_notMem_affineOpen`).

Specializing to {forward_lean (ns := TauCeti)}`X = complexProjectiveZeroLocus p` for a finite family
$`p` of homogeneous polynomials whose dehomogenizations in chart $`i` have surjective Jacobian at
every common zero yields the corresponding relative homotopy and homology Lefschetz theorems in
degrees below the affine complete-intersection dimension $`n - |\iota|`.

## Main results

* {forward}`TauCeti.exists_isMorse_affineChartInvOneAddDistSq_comp`: for a compact space $`X` with a
  map $`P : X \to \mathbb{C}\mathbb{P}^n` and a map $`j : M \to X` from a complex manifold whose
  affine coordinates under $`P` are a holomorphic immersion, a Morse function on $`M` with critical
  points of high index, nonpositive where $`P` meets $`H_i`.
* {forward}`TauCeti.exists_openEmbedding_isMorse_affineChartInvOneAddDistSq`: a Morse function on
  $`X \setminus H_i` with critical points of high index, nonpositive on $`X \cap H_i`.
* {forward}`TauCeti.subsingleton_relHomotopyGroup_notMem_affineOpen`,
  {forward}`TauCeti.surjective_homotopyGroupMap_notMem_affineOpen`,
  {forward}`TauCeti.bijective_homotopyGroupMap_notMem_affineOpen`: Milnor's Theorem 7.4 on relative
  homotopy and homotopy-group maps of $`(X, X \cap H)`.
* {forward}`TauCeti.isZero_singularHomology_notMem_affineOpen`,
  {forward}`TauCeti.epi_homologyMap_notMem_affineOpen`,
  {forward}`TauCeti.isIso_homologyMap_notMem_affineOpen`: direct cellular/Morse proof of the
  homological weak Lefschetz theorem for $`(X, X \cap H)` with arbitrary abelian-category
  coefficients.
* {forward}`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen`,
  {forward}`TauCeti.surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen`,
  {forward}`TauCeti.bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen`,
  {forward}`TauCeti.isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen`,
  {forward}`TauCeti.epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen`,
  {forward}`TauCeti.isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen`: specializations
  to projective zero loci with smooth complete-intersection affine complement.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7, Theorem 7.4.
* A. Andreotti and T. Frankel, _The Lefschetz theorem on hyperplane sections_, Annals of
  Mathematics (2) 69 (1959), 713–717.
-/

public section

noncomputable section

open CategoryTheory Limits Function MvPolynomial Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology.Homotopy

universe v w

namespace TauCeti

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

/-- *A high-index Morse function off the preimage of a hyperplane.* Let {name}`X` be a compact space
with a continuous map $`P : X \to \mathbb{C}\mathbb{P}^n`, and let $`j : M \to X` be a map from a
complex manifold of finite dimension into the part of {name}`X` sent into the standard affine chart
$`U_i`, such that $`z \mapsto \operatorname{affineChart}(i, P(j(z)))` is a holomorphic immersion
$`M \to \mathbb{C}^n`. Then there is a continuous function $`F : X \to \mathbb{R}`, bounded above,
nonpositive where {lean}`P` meets the hyperplane $`H_i`, positive elsewhere, with compact bands
$`F^{-1}([a, b])` for $`0 < a \le b`, such that $`F \circ j` is a Morse function all of whose
critical points have Morse index at least $`\dim_{\mathbb{C}} E`. The proof takes $`F` to be
$`\operatorname{affineChartInvOneAddDistSq}(i, c) \circ P` for a generic centre
$`c \in \mathbb{C}^n`. -/
theorem exists_isMorse_affineChartInvOneAddDistSq_comp {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {P : X → ℙ ℂ (Fin (n + 1) → ℂ)} (hP : Continuous P)
    (i : Fin (n + 1)) {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {j : M → X}
    (hj : ∀ z, P (j z) ∈ Projectivization.affineOpen i)
    (hψ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Projectivization.affineChart i ∘ P ∘ j))
    (hinj : ∀ z, Injective
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) (Projectivization.affineChart i ∘ P ∘ j) z)) :
    have : IsManifold 𝓘(ℝ, E) ∞ M := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M).restrictScalars ℝ
    ∃ F : X → ℝ, Continuous F ∧ IsMorse 𝓘(ℝ, E) (F ∘ j) ∧ BddAbove (range F) ∧
      (∀ x, P x ∉ Projectivization.affineOpen i → F x ≤ 0) ∧
      (∀ x, P x ∈ Projectivization.affineOpen i → 0 < F x) ∧
      (∀ a b, 0 < a → a ≤ b → IsCompact (F ⁻¹' Icc a b)) ∧
      ∀ p ∈ criticalPoints 𝓘(ℝ, E) (F ∘ j),
        Module.finrank ℂ E ≤ manifoldMorseIndex 𝓘(ℝ, E) (F ∘ j) p := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M).restrictScalars ℝ
  -- Read on `X`, the reciprocal squared distance from a generic centre `c` in the affine chart is
  -- `affineChartInvOneAddDistSq i c ∘ P`.
  obtain ⟨c, hf, hindex⟩ := exists_isMorse_inv_one_add_dist_sq hψ hinj
  let F : X → ℝ := fun x ↦ Projectivization.affineChartInvOneAddDistSq i c (P x)
  have hF : Continuous F := (Projectivization.continuous_affineChartInvOneAddDistSq i c).comp hP
  have hFj : F ∘ j = fun z ↦
      (1 + dist (WithLp.toLp 2 ((Projectivization.affineChart i ∘ P ∘ j) z)) c ^ 2)⁻¹ :=
    funext fun z ↦ Projectivization.affineChartInvOneAddDistSq_of_mem (hj z)
  exact ⟨F, hF, hFj ▸ hf,
    ⟨1, forall_mem_range.2 fun x ↦ Projectivization.affineChartInvOneAddDistSq_le_one i c (P x)⟩,
    fun x hx ↦ (Projectivization.affineChartInvOneAddDistSq_of_notMem hx).le,
    fun x hx ↦ (Projectivization.affineChartInvOneAddDistSq_pos_iff i c).2 hx,
    fun _ _ _ _ ↦ (isClosed_Icc.preimage hF).isCompact, hFj ▸ hindex⟩

/-- *A high-index Morse function off a hyperplane section.* Let
$`X \subseteq \mathbb{C}\mathbb{P}^n` be closed, with affine part $`Z \subseteq \mathbb{C}^n` in
chart {lean}`i` a holomorphically immersed finite-dimensional complex manifold. Then there are an
open embedding $`j : Z \to X` onto $`X \setminus H_i` and a continuous function
$`F : X \to \mathbb{R}`, bounded above, nonpositive off the range of $`j` and on $`X \cap H_i`,
positive off $`X \cap H_i`, with compact bands $`F^{-1}([a, b])` for $`0 < a \le b`, such that
$`F \circ j` is a Morse function all of whose critical points have Morse index at least
$`\dim_{\mathbb{C}} E`. The proof constructs $`F` as
$`\operatorname{affineChartInvOneAddDistSq}(i, c)` for a generic centre $`c \in \mathbb{C}^n`. -/
theorem exists_openEmbedding_isMorse_affineChartInvOneAddDistSq
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X) (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z)) :
    have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
    ∃ (j : Z → X) (F : X → ℝ),
      IsOpenEmbedding j ∧ Continuous F ∧ IsMorse 𝓘(ℝ, E) (F ∘ j) ∧ BddAbove (range F) ∧
      (∀ x ∉ range j, F x ≤ 0) ∧
      (∀ x ∈ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}, F x ≤ 0) ∧
      (∀ x ∉ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}, 0 < F x) ∧
      (∀ a b, 0 < a → a ≤ b → IsCompact (F ⁻¹' Icc a b)) ∧
      (∀ p ∈ criticalPoints 𝓘(ℝ, E) (F ∘ j),
        Module.finrank ℂ E ≤ manifoldMorseIndex 𝓘(ℝ, E) (F ∘ j) p) := by
  -- Restrict `(affineChart i).symm` to an open embedding `j : Z → X` onto `X \ H_i`, along which
  -- the affine chart reads `Z → ℂⁿ` as the inclusion.
  have hpre : (Projectivization.affineChart i).symm ⁻¹' X = Z := by
    simpa [Projectivization.affineChart_source, Projectivization.affineChart_target, inter_comm,
      hZ] using ((Projectivization.affineChart i).image_source_inter_eq' X).symm
  subst hpre
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  let j := X.restrictPreimage (Projectivization.affineChart i).symm
  have hj : IsOpenEmbedding j :=
    X.restrictPreimage_isOpenEmbedding (Projectivization.isOpenEmbedding_affineChart_symm i)
  have hψ : Projectivization.affineChart i ∘ ((↑) : X → ℙ ℂ (Fin (n + 1) → ℂ)) ∘ j =
      Subtype.val :=
    funext fun z ↦ (Projectivization.affineChart i).right_inv (by simp)
  obtain ⟨F, hF, hf, hbdd, hAF, hpos, hcpt, hindex⟩ :=
    exists_isMorse_affineChartInvOneAddDistSq_comp continuous_subtypeVal i (j := j)
      (fun z ↦ by simp [j]) (hψ ▸ hZval) (hψ ▸ hinj)
  refine ⟨j, F, hj, hF, hf, hbdd, fun x hx ↦ hAF x fun hx' ↦ hx ?_, hAF,
    fun x hx ↦ hpos x (not_not.1 hx), hcpt, hindex⟩
  -- A point of `X` in the affine open is in the range of `j`.
  have hl : (Projectivization.affineChart i).symm
      (Projectivization.affineChart i (x : ℙ ℂ (Fin (n + 1) → ℂ))) = x :=
    (Projectivization.affineChart i).left_inv (by rwa [Projectivization.affineChart_source])
  exact ⟨⟨Projectivization.affineChart i (x : ℙ ℂ (Fin (n + 1) → ℂ)), by
    rw [mem_preimage, hl]; exact x.property⟩, Subtype.ext hl⟩

/-- *Path-component surjectivity of a hyperplane section.* If $`X \subseteq \mathbb{C}\mathbb{P}^n`
is closed, $`X \setminus H_i` is a holomorphically immersed complex manifold of positive finite
complex dimension, and $`X \cap H_i` admits a neighbourhood {lean}`W` in {name}`X` whose inclusion
$`(X \cap H_i) \hookrightarrow W` is a weak homotopy equivalence, then every point of {name}`X` can
be joined by a path in {name}`X` to a point of $`X \cap H_i`. -/
theorem exists_joined_notMem_affineOpen {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X)
    (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hd : 0 < Module.finrank ℂ E) (x : X) :
    ∃ a : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i},
      Joined (a : X) x := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos hd
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.exists_joined_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex hW
    (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hd x

/-- *Path-component injectivity of a hyperplane section.* When the affine complement has finite
complex dimension at least $`2`, two points of $`X \cap H_i` are joined by a path in {name}`X` if
and only if they are joined by a path in $`X \cap H_i`. -/
theorem joined_notMem_affineOpen_iff {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X)
    (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hd : 1 < Module.finrank ℂ E)
    {a₀ a₁ : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}} :
    Joined (a₀ : X) (a₁ : X) ↔ Joined a₀ a₁ := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (zero_lt_one.trans hd)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.joined_subtypeVal_iff_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex hW
    (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hd

/-- *Lefschetz hyperplane surjectivity on homotopy groups (Milnor, Theorem 7.4).* The inclusion
$`X \cap H_i \hookrightarrow X` induces a surjection $`\pi_k(X \cap H_i, a_0) \to \pi_k(X, a_0)`
when {lean}`Z` has finite complex dimension greater than $`k`. -/
theorem surjective_homotopyGroupMap_notMem_affineOpen {J : Type v} [Finite J]
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X) (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hJ : Nat.card J < Module.finrank ℂ E)
    (a₀ : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Surjective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal
        {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : X) = (a₀ : X))) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (pos_of_gt hJ)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.surjective_homotopyGroupMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    hW (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hJ a₀

/-- *Lefschetz hyperplane bijectivity on homotopy groups (Milnor, Theorem 7.4).* The inclusion
$`X \cap H_i \hookrightarrow X` induces a bijection $`\pi_k(X \cap H_i, a_0) \to \pi_k(X, a_0)` when
{lean}`Z` has finite complex dimension greater than $`k + 1`. -/
theorem bijective_homotopyGroupMap_notMem_affineOpen {J : Type v} [Finite J]
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X) (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hJ : Nat.card J + 1 < Module.finrank ℂ E)
    (a₀ : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Bijective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal
        {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : X) = (a₀ : X))) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (pos_of_gt hJ)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.bijective_homotopyGroupMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    hW (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hJ a₀

/-- *Relative homotopy Lefschetz theorem (Milnor, Theorem 7.4).* Let
$`X \subseteq \mathbb{C}\mathbb{P}^n` be closed, with affine part $`X \setminus H_i \cong Z` a
holomorphically immersed complex manifold of finite complex dimension $`d`, and let {lean}`W` be a
neighbourhood of $`X \cap H_i` in {name}`X` whose inclusion $`(X \cap H_i) \hookrightarrow W` is a
weak homotopy equivalence. Then $`\pi_{k+1}(X, X \cap H_i, a_0) = 0` whenever $`k + 1 < d`. No
smoothness of {name}`X` is assumed along $`X \cap H_i`. -/
theorem subsingleton_relHomotopyGroup_notMem_affineOpen {J : Type v} [Finite J]
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X) (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hJ : Nat.card J + 1 < Module.finrank ℂ E)
    (a₀ : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Subsingleton (RelHomotopyGroup J
      ⟨TopPair.ofSubset (X := TopCat.of X)
        {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}, a₀⟩) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (pos_of_gt hJ)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.subsingleton_relHomotopyGroup_ofSubset_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    hW (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hJ a₀

section Homology

variable {A_cat : Type v} [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat]

/-- *Homological Lefschetz epimorphism.* If $`(X \cap H_i) \hookrightarrow W` induces a singular
homology isomorphism in degree {lean}`k` on a neighbourhood {lean}`W` of $`X \cap H_i` in {name}`X`,
then $`(X \cap H_i) \hookrightarrow X` induces an epimorphism $`H_k(X \cap H_i; R) \to H_k(X; R)`
when {lean}`Z` has finite complex dimension greater than {lean}`k`. -/
theorem epi_homologyMap_notMem_affineOpen {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X)
    (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    (R : A_cat) {k : ℕ} {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion hAW))) R k))
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hk : k < Module.finrank ℂ E) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (pos_of_gt hk)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.epi_homologyMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R hW
    (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hk

/-- *Homological Lefschetz isomorphism.* If $`(X \cap H_i) \hookrightarrow W` induces a singular
homology isomorphism in degree {lean}`k` on a neighbourhood {lean}`W` of $`X \cap H_i` in {name}`X`,
then $`(X \cap H_i) \hookrightarrow X` induces an isomorphism $`H_k(X \cap H_i; R) \cong H_k(X; R)`
when {lean}`Z` has finite complex dimension greater than $`k + 1`. -/
theorem isIso_homologyMap_notMem_affineOpen {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsClosed X)
    (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    (R : A_cat) {k : ℕ} {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion hAW))) R k))
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hk : k + 1 < Module.finrank ℂ E) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (pos_of_gt hk)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.isIso_homologyMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R hW
    (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hk

/-- *Homological weak Lefschetz theorem.* If $`(X \cap H_i) \hookrightarrow W` induces singular
homology isomorphisms in degree {lean}`k` and (when $`k > 0`) degree $`k - 1` on a neighbourhood
{lean}`W` of $`X \cap H_i` in {name}`X`, then the relative singular homology
$`H_k(X, X \cap H_i; R)` vanishes when {lean}`Z` has finite complex dimension greater than
{lean}`k`, proved directly from high-index Morse cell attachments on $`X \setminus H_i`. -/
theorem isZero_singularHomology_notMem_affineOpen {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hX : IsClosed X) (i : Fin (n + 1)) {Z : Set (Fin n → ℂ)}
    (hZ : Projectivization.affineChart i '' (X ∩ Projectivization.affineOpen i) = Z)
    [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]
    (hZval : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (Subtype.val : Z → Fin n → ℂ))
    (hinj : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Subtype.val z))
    (R : A_cat) {k : ℕ} {W : Set X}
    {hAW : {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : ∀ m, m = k ∨ m + 1 = k → IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion hAW))) R m))
    (hW_nhds : W ∈ 𝓝ˢ {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hk : k < Module.finrank ℂ E) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X)
      {x : X | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}).singularHomology
      R k) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (pos_of_gt hk)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX.isCompact
  have : IsManifold 𝓘(ℝ, E) ∞ Z := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Z).restrictScalars ℝ
  obtain ⟨j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq hX i hZ hZval hinj
  exact hf.isZero_singularHomology_ofSubset_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R hW
    (exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos hW_nhds) hk

end Homology

end General

section ZeroLocus

variable {n : ℕ} {ι : Type*} [Fintype ι] {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}

/-- *Path-component surjectivity for a hyperplane section of a projective zero locus.* -/
theorem exists_joined_complexProjectiveZeroLocus_notMem_affineOpen
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hd : 0 < n - Fintype.card ι) (x : complexProjectiveZeroLocus p) :
    ∃ a : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i},
      Joined (a : complexProjectiveZeroLocus p) x := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact exists_joined_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    hW hW_nhds (by simpa [Module.finrank_fin_fun] using hd) x

/-- *Path-component injectivity for a hyperplane section of a projective zero locus.* -/
theorem joined_complexProjectiveZeroLocus_notMem_affineOpen_iff
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hd : 1 < n - Fintype.card ι)
    {a₀ a₁ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}} :
    Joined (a₀ : complexProjectiveZeroLocus p) (a₁ : complexProjectiveZeroLocus p) ↔
      Joined a₀ a₁ := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact joined_notMem_affineOpen_iff (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    hW hW_nhds (by simpa [Module.finrank_fin_fun] using hd)

/-- *Relative homotopy Lefschetz theorem for a projective zero locus.* Let {name}`X` be the zero
locus in $`\mathbb{C}\mathbb{P}^n` of a finite family of homogeneous polynomials whose
dehomogenizations in chart {lean}`i` have surjective Jacobian at every common zero, so
$`X \setminus H_i` is a smooth affine complete intersection of dimension $`n - |\iota|`. If
{lean}`W` is a neighbourhood of $`X \cap H_i` in {name}`X` whose inclusion
$`(X \cap H_i) \hookrightarrow W` is a weak homotopy equivalence, then
$`\pi_{k+1}(X, X \cap H_i, a_0) = 0` for $`k + 1 < n - |\iota|`. -/
theorem subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen
    {J : Type v} [Finite J] (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Subsingleton (RelHomotopyGroup J
      ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}, a₀⟩) := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact subsingleton_relHomotopyGroup_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    hW hW_nhds (by simpa [Module.finrank_fin_fun] using hJ) a₀

/-- *Homotopy-group surjectivity for a hyperplane section of a projective zero locus.* Under the
same hypotheses, $`(X \cap H_i) \hookrightarrow X` induces a surjection
$`\pi_k(X \cap H_i, a_0) \to \pi_k(X, a_0)` for $`k < n - |\iota|`. -/
theorem surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen
    {J : Type v} [Finite J] (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hJ : Nat.card J < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Surjective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact surjective_homotopyGroupMap_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    hW hW_nhds (by simpa [Module.finrank_fin_fun] using hJ) a₀

/-- *Homotopy-group bijectivity for a hyperplane section of a projective zero locus.* Under the same
hypotheses, $`(X \cap H_i) \hookrightarrow X` induces a bijection
$`\pi_k(X \cap H_i, a_0) \to \pi_k(X, a_0)` for $`k + 1 < n - |\iota|`. -/
theorem bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen
    {J : Type v} [Finite J] (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : (ContinuousMap.inclusion hAW).IsWeakHomotopyEquivalence)
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Bijective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact bijective_homotopyGroupMap_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    hW hW_nhds (by simpa [Module.finrank_fin_fun] using hJ) a₀

section ZeroLocusHomology

variable {A_cat : Type v} [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat]

/-- *Homological Lefschetz epimorphism for a projective zero locus.* -/
theorem epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    (R : A_cat) {k : ℕ} {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion hAW))) R k))
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hk : k < n - Fintype.card ι) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact epi_homologyMap_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    R hW hW_nhds (by simpa [Module.finrank_fin_fun] using hk)

/-- *Homological Lefschetz isomorphism for a projective zero locus.* -/
theorem isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    (R : A_cat) {k : ℕ} {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion hAW))) R k))
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hk : k + 1 < n - Fintype.card ι) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact isIso_homologyMap_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    R hW hW_nhds (by simpa [Module.finrank_fin_fun] using hk)

/-- *Homological weak Lefschetz theorem for a projective zero locus.* -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    (R : A_cat) {k : ℕ} {W : Set (complexProjectiveZeroLocus p)}
    {hAW : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W}
    (hW : ∀ m, m = k ∨ m + 1 = k → IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion hAW))) R m))
    (hW_nhds : W ∈ 𝓝ˢ {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
    (hk : k < n - Fintype.card ι) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}).singularHomology R k) := by
  let _ := affineZeroLocusChartedSpace hrank
  have := isManifold_affineZeroLocus hrank ∞
  exact isZero_singularHomology_notMem_affineOpen (isClosed_complexProjectiveZeroLocus p) i
    (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp i)
    (contMDiff_coe_affineZeroLocus hrank ∞) (injective_mfderiv_coe_affineZeroLocus hrank)
    R hW hW_nhds (by simpa [Module.finrank_fin_fun] using hk)

end ZeroLocusHomology

end ZeroLocus

end TauCeti
