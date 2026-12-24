/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Geometry.Manifold.Morse.Cell.Homology
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cells of the height function on the sphere

The height function $`h(x) = \langle x, v\rangle` on the unit sphere $`S^n` of an
$`(n + 1)`-dimensional real inner product space has two critical points, the south pole $`-v` of
index $`0` and the north pole $`v` of index $`n`. Milnor's cell attachment theorem therefore builds
$`S^n` from a $`0`-cell by attaching one $`n`-cell. This file proves the resulting statements about
the homology of the sublevels of the height.

* Every sublevel $`\{h \le a\}` with $`-1 \le a < 1` is contractible
  ({forward}`TauCeti.contractibleSpace_sublevel_sphereHeight`). It misses the north pole, and
  stereographic projection from the north pole carries it onto a closed ball about the origin. So,
  up to homotopy, the lower sublevel is the $`0`-cell at the south pole; in particular it is path
  connected. For $`-1 < a < 1` the sublevel is moreover homeomorphic to the closed disc
  $`\mathbb{D} n`, by a homeomorphism carrying the level $`\{h = a\}` onto the boundary sphere
  ({forward}`TauCeti.exists_homeomorph_sublevel_sphereHeight_disk`): the rescaled stereographic
  projection.
* For $`-1 < a < 1 < b`, the relative homology of the sublevel pair $`(\{h \le b\}, \{h \le a\})` is
  one copy of the coefficients in degree $`n` and vanishes in every other degree
  ({forward}`TauCeti.nonempty_singularHomology_sublevelPair_sphereHeight_iso` and
  {forward}`TauCeti.isZero_singularHomology_sublevelPair_sphereHeight`): the band contains the
  single critical point $`v`, of index $`n`.
* For $`-1 \le a < 1` and $`a \le b`, the quotient map
  $`H_{k+1}(\{h \le b\}) \to H_{k+1}(\{h \le b\}, \{h \le a\})` is an isomorphism
  ({forward}`TauCeti.isIso_singularHomologyπ_sublevelPair_sphereHeight`), since the lower sublevel
  is contractible. For $`b \ge 1` the subspace $`\{h \le b\}` is the whole sphere, so in positive
  degrees the homology of $`S^n` is the relative homology across the maximum
  ({name (scope := "TauCeti.AlgebraicTopology.Singular.Sublevel")}`TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace`).
  With the previous item, for $`n \ge 1` the homology $`H_n(S^n)` is one copy of the coefficients,
  carried by the cell at the north pole, and $`H_k(S^n)` vanishes for $`0 < k \ne n`: this is the
  cell-structure reading of the homology of the sphere, and of
  $`H_1(S^1; \mathbb{Z}) \cong \mathbb{Z}` for the circle with integer coefficients. The homology of
  spheres is also computed, independently of Morse theory, by the Mayer–Vietoris sequence in
  {name}`TauCeti.reducedSingularHomologySphereIso`.
* Consequently, the connecting morphism $`H_{k+1}(\{h \le b\}, \{h \le a\}) \to H_k(\{h \le a\})`
  vanishes ({forward}`TauCeti.singularHomologyδ_sublevelPair_sphereHeight_eq_zero`): the top cell is
  a cycle. For the circle, $`n = 1`, the cell at the maximum is made of two descending arcs, whose
  ends are the two points of the attaching sphere $`S^0`; the vanishing of
  $`H_1(\{h \le b\}, \{h \le a\}) \to H_0(\{h \le a\})` says that both ends attach to the same
  component of the lower sublevel, the one of the minimum. This is the opposite of the double well
  $`(x^2 - 1)^2` on $`\mathbb{R}`, whose two attaching points lie in different components of the
  lower sublevel.

## Main results

* {forward}`TauCeti.contractibleSpace_sublevel_sphereHeight`: the lower sublevels of the height are
  contractible.
* {forward}`TauCeti.exists_homeomorph_sublevel_sphereHeight_disk`: the lower sublevels of the height
  below the maximum are closed discs, with the level as boundary sphere.
* {forward}`TauCeti.nonempty_singularHomology_sublevelPair_sphereHeight_iso`,
  {forward}`TauCeti.isZero_singularHomology_sublevelPair_sphereHeight`: the relative homology of the
  band across the maximum.
* {forward}`TauCeti.isIso_singularHomologyπ_sublevelPair_sphereHeight`: the homology of an upper
  sublevel maps isomorphically to the relative homology of the band across the maximum.
* {forward}`TauCeti.singularHomologyδ_sublevelPair_sphereHeight_eq_zero`: the top cell is a cycle.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Theorems 3.1, 3.2 and 3.5.
-/

public section

open CategoryTheory Limits Module Set Metric
open scoped Manifold InnerProductSpace RealInnerProductSpace

universe u v w

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *The lower sublevels of the height are contractible.* For $`-1 \le a < 1`, the sublevel
$`\{x \mid \langle x, v\rangle \le a\}` of the unit sphere is contractible: it misses the north pole
{lean}`v`, and the stereographic projection from {lean}`v` carries it onto a closed ball about the
origin. -/
theorem contractibleSpace_sublevel_sphereHeight (v : sphere (0 : E) 1) {a : ℝ} (ha : -1 ≤ a)
    (ha' : a < 1) : ContractibleSpace {x | sphereHeight v x ≤ a} := by
  set e := stereographic (norm_eq_of_mem_sphere v)
  set s := {x | sphereHeight v x ≤ a}
  have hs := sublevel_sphereHeight_subset_source v ha'
  have himage := image_stereographic_sublevel_sphereHeight v ha'
  -- The image is star-convex about the origin, since the height decreases with `‖w‖`.
  have hstar : StarConvex ℝ 0 (e '' s) := by
    rw [himage]
    intro w hw b c hb hc hbc
    simp only [mem_ofPred_eq, smul_zero, zero_add] at hw ⊢
    have hc1 : c ≤ 1 := by linarith
    have : ‖c • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_of_le_one_left (norm_nonneg w) hc1
    linarith [stereographicHeight_le_stereographicHeight this]
  have hne : (e '' s).Nonempty := ⟨0, by
    rw [himage, mem_ofPred_eq, stereographicHeight_apply]
    norm_num
    linarith⟩
  have := hstar.contractibleSpace hne
  exact (e.homeomorphOfImageSubsetSource hs rfl).contractibleSpace

/-- The subspace $`\{h \le a\}` of the sublevel pair of the height is contractible for
$`-1 \le a < 1`. -/
private theorem contractibleSpace_sublevelPair_snd_sphereHeight (v : sphere (0 : E) 1) {a b : ℝ}
    (ha : -1 ≤ a) (ha' : a < 1) (hab : a ≤ b) :
    ContractibleSpace (sublevelPair (sphereHeight v) hab).snd :=
  -- The subspace of `sublevelPair` is `TopCat.of {x | sphereHeight v x ≤ a}` by definition.
  contractibleSpace_sublevel_sphereHeight v ha ha'

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- *The lower sublevels of the height are closed discs.* For $`-1 < a < 1`, the sublevel
$`\{x \mid \langle x, v\rangle \le a\}` of the unit sphere $`S^n` is homeomorphic to the closed disc
$`\mathbb{D} n`, by a homeomorphism carrying the level $`\{x \mid \langle x, v\rangle = a\}` onto
the boundary sphere of the disc. It is the stereographic projection from the north pole {lean}`v`,
which carries the sublevel onto a closed ball about the origin, rescaled to the unit ball. -/
theorem exists_homeomorph_sublevel_sphereHeight_disk (v : sphere (0 : E) 1) {a : ℝ}
    (ha : -1 < a) (ha' : a < 1) :
    ∃ e : {x | sphereHeight v x ≤ a} ≃ₜ TopCat.disk.{w} n,
      ∀ x : {x | sphereHeight v x ≤ a},
        sphereHeight v x = a ↔ ‖((e x).down : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  set R := √(4 * (1 + a) / (1 - a))
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have himage := image_stereographic_sublevel_sphereHeight_eq_closedBall v ha.le ha'
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  set e₀ := (stereographic (norm_eq_of_mem_sphere v)).homeomorphOfImageSubsetSource
    (sublevel_sphereHeight_subset_source v ha') himage
  -- `e₀` is the stereographic projection, restricted to the sublevel and the ball.
  have he₀ : ∀ x, (e₀ x : (ℝ ∙ (v : E))ᗮ) = stereographic (norm_eq_of_mem_sphere v) x :=
    fun _ ↦ rfl
  -- Rescale the ball of radius `R` to the unit ball; the boundary spheres correspond.
  obtain ⟨S, hS⟩ := exists_homeomorph_closedBall_one_norm_eq (V := (ℝ ∙ (v : E))ᗮ) hR
  refine ⟨(e₀.trans S).trans U.closedBallHomeomorphDisk, fun x ↦ ?_⟩
  have hx := sublevel_sphereHeight_subset_source v ha' x.property
  rw [← (stereographic (norm_eq_of_mem_sphere v)).left_inv hx,
    sphereHeight_stereographic_symm_apply, neg_stereographicHeight_eq_iff ha.le ha', ← he₀,
    Homeomorph.trans_apply, Homeomorph.trans_apply,
    LinearIsometryEquiv.coe_closedBallHomeomorphDisk_apply_down,
    LinearIsometryEquiv.norm_map, hS]

variable {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A)

/-- For $`-1 < a < 1 < b`, the north pole {lean}`v` is the only critical point of the height whose
value lies in $`[a, b]`, so the band $`\{a \le h \le b\}` crosses the single critical level $`1`. -/
private theorem sphereHeight_eq_one_of_mem_criticalPoints (v : sphere (0 : E) 1) {a b : ℝ}
    (ha : -1 < a) {x : sphere (0 : E) 1} (hx : x ∈ criticalPoints (𝓡 n) (sphereHeight v))
    (hxab : sphereHeight v x ∈ Icc a b) : sphereHeight v x = 1 := by
  rw [criticalPoints_sphereHeight, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact sphereHeight_self x
  · rw [sphereHeight_neg_self] at hxab
    linarith [hxab.1]

/-- For $`-1 < a < 1 < b`, the relative homology of the sublevel pair $`(\{h \le b\}, \{h \le a\})`
of the height in degree {lean}`k` is free on the critical points of level $`1` and Morse index
{lean}`k`; the only such point, when $`k = n`, is the north pole. -/
private theorem nonempty_singularHomology_sublevelPair_sphereHeight_iso_sigma
    (v : sphere (0 : E) 1) {a b : ℝ} (ha : -1 < a) (ha' : a < 1) (hb : 1 < b) (k : ℕ) :
    Nonempty ((sublevelPair (sphereHeight v) (ha'.trans hb).le).singularHomology R k ≅
      ∐ fun _ : {p : ↥(criticalPoints (𝓡 n) (sphereHeight v) ∩ sphereHeight v ⁻¹' {1}) //
        manifoldMorseIndex (𝓡 n) (sphereHeight v) p = k} ↦ R) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hf := isMorse_sphereHeight (n := n) v
  exact hf.nonempty_singularHomology_sublevelPair_iso_sigma ha' hb
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (fun x hx hxab ↦ sphereHeight_eq_one_of_mem_criticalPoints v ha hx hxab) R k

/-- *The relative homology across the maximum in degree {lean}`n` is one copy of the coefficients.*
For $`-1 < a < 1 < b`, the relative homology $`H_n(\{h \le b\}, \{h \le a\})` of the sublevel pair
of the height on $`S^n` is one copy of the coefficients: the band contains the single critical point
{lean}`v`, of index {lean}`n`. -/
theorem nonempty_singularHomology_sublevelPair_sphereHeight_iso (v : sphere (0 : E) 1) {a b : ℝ}
    (ha : -1 < a) (ha' : a < 1) (hb : 1 < b) :
    Nonempty ((sublevelPair (sphereHeight v) (ha'.trans hb).le).singularHomology R n ≅ R) := by
  obtain ⟨e⟩ :=
    nonempty_singularHomology_sublevelPair_sphereHeight_iso_sigma (n := n) R v ha ha' hb n
  let p : {p : ↥(criticalPoints (𝓡 n) (sphereHeight v) ∩ sphereHeight v ⁻¹' {1}) //
      manifoldMorseIndex (𝓡 n) (sphereHeight v) p = n} :=
    ⟨⟨v, by simp, sphereHeight_self v⟩, manifoldMorseIndex_sphereHeight_self v⟩
  have : Unique {p : ↥(criticalPoints (𝓡 n) (sphereHeight v) ∩ sphereHeight v ⁻¹' {1}) //
      manifoldMorseIndex (𝓡 n) (sphereHeight v) p = n} :=
    { default := p
      uniq q := Subtype.ext <| Subtype.ext <| sphereHeight_eq_one_iff.1 q.val.property.2 }
  exact ⟨e ≪≫ coproductUniqueIso _⟩

/-- For $`-1 < a < 1 < b`, the relative homology $`H_k(\{h \le b\}, \{h \le a\})` of the sublevel
pair of the height on $`S^n` vanishes in every degree $`k \ne n`. -/
theorem isZero_singularHomology_sublevelPair_sphereHeight (v : sphere (0 : E) 1) {a b : ℝ}
    (ha : -1 < a) (ha' : a < 1) (hb : 1 < b) {k : ℕ} (hk : k ≠ n) :
    IsZero ((sublevelPair (sphereHeight v) (ha'.trans hb).le).singularHomology R k) := by
  obtain ⟨e⟩ :=
    nonempty_singularHomology_sublevelPair_sphereHeight_iso_sigma (n := n) R v ha ha' hb k
  have : IsEmpty {p : ↥(criticalPoints (𝓡 n) (sphereHeight v) ∩ sphereHeight v ⁻¹' {1}) //
      manifoldMorseIndex (𝓡 n) (sphereHeight v) p = k} := ⟨fun q ↦ by
    have hq := q.property
    rw [sphereHeight_eq_one_iff.1 q.val.property.2, manifoldMorseIndex_sphereHeight_self] at hq
    exact hk hq.symm⟩
  exact ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun q ↦ isEmptyElim q)).of_iso e

/-- *The homology of an upper sublevel is carried by the top cell of the height.* For
$`-1 \le a < 1` and $`a \le b`, the quotient map
$`H_{k+1}(\{h \le b\}) \to H_{k+1}(\{h \le b\}, \{h \le a\})` is an isomorphism, since the lower
sublevel is contractible. The source is the homology of the subspace $`\{h \le b\}`, which is the
whole sphere as a set when $`b \ge 1`; then the homology of $`S^n` is the target
({name (scope := "TauCeti.AlgebraicTopology.Singular.Sublevel")}`TauCeti.singularHomologyIsoSublevelPairOfContractibleSpace`).
For $`a > -1`, $`b > 1` and $`k + 1 = n` the target is one copy of the coefficients
({name}`TauCeti.nonempty_singularHomology_sublevelPair_sphereHeight_iso`). -/
theorem isIso_singularHomologyπ_sublevelPair_sphereHeight (v : sphere (0 : E) 1) {a b : ℝ}
    (ha : -1 ≤ a) (ha' : a < 1) (hab : a ≤ b) (k : ℕ) :
    IsIso ((sublevelPair (sphereHeight v) hab).singularHomologyπ R (k + 1)) := by
  have := contractibleSpace_sublevelPair_snd_sphereHeight v ha ha' hab
  exact TopPair.isIso_singularHomologyπ_of_contractibleSpace _ R k

/-- *The top cell of the height is a cycle.* For $`-1 \le a < 1` and $`a \le b`, the connecting
morphism $`H_{k+1}(\{h \le b\}, \{h \le a\}) \to H_k(\{h \le a\})` of the sublevel pair of the
height vanishes. On the circle, in degree $`0`, this says that the two ends of the cell at the
maximum attach to the same component of the lower sublevel. -/
theorem singularHomologyδ_sublevelPair_sphereHeight_eq_zero (v : sphere (0 : E) 1) {a b : ℝ}
    (ha : -1 ≤ a) (ha' : a < 1) (hab : a ≤ b) (k : ℕ) :
    (sublevelPair (sphereHeight v) hab).singularHomologyδ R (k + 1) k = 0 := by
  have := contractibleSpace_sublevelPair_snd_sphereHeight v ha ha' hab
  exact TopPair.singularHomologyδ_eq_zero_of_contractibleSpace _ R k

end TauCeti
