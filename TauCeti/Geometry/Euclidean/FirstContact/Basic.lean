/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.FirstContact.Translate
import scripts.DocRoles

set_option doc.verso true

/-!
# The first-contact lemma for translated graphs

Let $`e` be a unit vector of a proper real inner product space $`F`, $`P` the orthogonal projection
onto $`e^\perp`, $`\Omega` a closed subset of $`e^\perp` and $`g : e^\perp \to \mathbb{R}`
continuous on $`\Omega`. The barrier $`S_t = \{k + (g(k) + t) e : k \in \Omega\}` is the graph of
$`g` translated by $`t e`, and its boundary $`\partial S_t` is the part over the frontier of
$`\Omega`. A point $`y` lies on $`S_t` exactly when $`P y \in \Omega` and its height
$`\langle e, y\rangle - g(P y)` above the graph of $`g` is $`t`.

Let $`f : \Sigma \to F` be a proper map with $`S_T \cap f(\Sigma) = \emptyset` and
$`S_0 \cap f(\Sigma) \ne \emptyset`, such that no $`\partial S_t` with $`t \in [0, T]` meets
$`f(\Sigma)` and $`\bigcup_{t \in [0, T]} S_t \cap f(\Sigma)` is bounded. Then there is a largest
contact time $`t_0 \in [0, T)`. At every contact point at time $`t_0`, the projection lies in the
interior of $`\Omega` and $`f` stays below $`S_{t_0}` nearby. For tangency, closed image suffices in
place of properness. If $`\Sigma` is a manifold with corners and the translated graphs avoid
$`f(\partial\Sigma)`, every contact occurs in its interior. If $`f` and $`g` are differentiable at
the possible contacts and their projections, the height has a local maximum there, so $`df` takes
values in the tangent space $`\{k + dg(k) e\}` of $`S_{t_0}`. For a boundaryless manifold, avoidance
of $`f(\partial\Sigma)` is automatic.

## Main declarations

* {name}`TauCeti.translatedGraph`: the barrier $`S_t`.
* {name}`TauCeti.mem_translatedGraph_iff`:
  $`y \in S_t \iff P y \in \Omega \land \langle e, y\rangle - g(P y) = t`.
* {forward}`TauCeti.exists_firstContact`: the largest contact time, and $`f` lies on one side of
  $`S_{t_0}` near each of its contact points.
* {forward}`IsClosed.exists_firstContact_tangent_of_disjoint_boundary`: with closed image and
  avoidance of the source-boundary image, every contact is interior and $`f` is tangent to
  $`S_{t_0}` there.
* {forward}`IsClosed.exists_firstContact_tangent`: the boundaryless specialization.

## References

* Adapted from Giada Franz’s
  [formalization](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/fde0487c6fe0a19b628b05a2708d65e20ef239c9).
* O. Chodosh, _Introduction to minimal surfaces_, proof of Theorem 20.1.
-/

public noncomputable section

open Filter Function Manifold Set Submodule Topology
open scoped InnerProductSpace Pointwise

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e : F}
  [ProperSpace F] {M : Type*} [TopologicalSpace M] {f : M → F}
  {Ω : Set (ℝ ∙ e)ᗮ} {g : (ℝ ∙ e)ᗮ → ℝ} {T : ℝ}

/-- *The first-contact lemma.* Let {lean}`f` be a proper map and $`S_t` the graph of {lean}`g` over
the closed set {lean}`Ω` translated by $`t e`. If $`S_T` misses {lean}`f`, $`S_0` meets it, no
boundary $`\partial S_t` with $`t \in [0, T]` meets it and the contact set
$`\bigcup_{t \in [0, T]} S_t \cap f(\Sigma)` is bounded, then there is a largest contact time
$`t_0 \in [0, T)`. At every point $`x` with $`f(x) \in S_{t_0}`, the projection of $`f(x)` lies in
the interior of {lean}`Ω` and, near $`x`, {lean}`f` lies below $`S_{t_0}`. -/
theorem exists_firstContact (hf : IsProperMap f) (he : ‖e‖ = 1) (hΩ : IsClosed Ω)
    (hg : ContinuousOn g Ω) (hT₀ : 0 ≤ T) (hT : Disjoint (translatedGraph e Ω g T) (range f))
    (h0 : (translatedGraph e Ω g 0 ∩ range f).Nonempty)
    (hbdry : ∀ t ∈ Icc 0 T, Disjoint (translatedGraph e (frontier Ω) g t) (range f))
    (hbdd : Bornology.IsBounded (⋃ t ∈ Icc 0 T, translatedGraph e Ω g t ∩ range f)) :
    ∃ t₀ ∈ Ico 0 T, (translatedGraph e Ω g t₀ ∩ range f).Nonempty ∧
      (∀ t ∈ Icc 0 T, (translatedGraph e Ω g t ∩ range f).Nonempty → t ≤ t₀) ∧
      ∀ x, f x ∈ translatedGraph e Ω g t₀ →
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f x) ∈ interior Ω ∧
        ∀ᶠ y in 𝓝 x, (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f y) ∈ interior Ω ∧
          heightAboveGraph e g (f y) ≤ t₀ := by
  let P := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  have hS : IsClosed (translatedGraph e Ω g 0) := by
    have hclosed := (continuousOn_heightAboveGraph hg).preimage_isClosed_of_isClosed
      (hΩ.preimage P.continuous) (isClosed_singleton (x := (0 : ℝ)))
    convert hclosed using 1
    ext y
    simp only [mem_translatedGraph_iff he, mem_inter_iff, mem_preimage, mem_singleton_iff]
  obtain ⟨t₀, ht₀, hne, hmax, hside⟩ := hf.isClosed_range.exists_firstContact_translate
    he hS (by simpa using hT)
    ⟨0, ⟨le_rfl, hT₀⟩, by simpa using h0⟩ hbdd.isCompact_closure
    (fun t ht y hy ↦ subset_closure (mem_iUnion₂.2 ⟨t, ht, by simpa using hy⟩))
  refine ⟨t₀, ht₀, by simpa using hne, ?_, ?_⟩
  · intro t ht h
    exact hmax t ht (by simpa using h)
  · intro x hx
    obtain ⟨hxΩ, hxh⟩ := (mem_translatedGraph_iff he).1 hx
    have hint : P (f x) ∈ interior Ω := by
      rw [← self_sdiff_frontier]
      refine ⟨hxΩ, fun hfr ↦ ?_⟩
      exact disjoint_left.1 (hbdry t₀ ⟨ht₀.1, ht₀.2.le⟩)
        ((mem_translatedGraph_iff he).2 ⟨hfr, hxh⟩) (mem_range_self x)
    have hev := (P.continuous.continuousAt.comp hf.continuous.continuousAt).eventually
      (isOpen_interior.mem_nhds hint)
    have hle := hside x g (hg.continuousAt (mem_of_superset
      (isOpen_interior.mem_nhds hint) interior_subset))
      ((isOpen_interior.eventually_mem hint).mono fun k hk ↦
        by simpa only [add_zero] using
          (add_smul_mem_translatedGraph (e := e) (g := g) (t := 0) (interior_subset hk)))
      hxh hf.continuous.continuousAt
    exact ⟨hint, hev.and hle⟩

section Tangency

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- *First contact away from the source boundary.* Under the barrier and contact hypotheses of
{name}`TauCeti.exists_firstContact`, closed image suffices in place of properness of {lean}`f`.
Suppose also that the translated graphs avoid $`f(\partial\Sigma)`, and that {lean}`f` and {lean}`g`
are differentiable at every possible contact in $`t \in [0, T]` and its projection, respectively. At
the largest contact time every contact occurs at an interior point, the image lies locally below the
translated graph, and the differential takes values in its tangent space. -/
theorem _root_.IsClosed.exists_firstContact_tangent_of_disjoint_boundary
    (hf : IsClosed (range f)) (he : ‖e‖ = 1)
    (hΩ : IsClosed Ω) (hg : ContinuousOn g Ω) (hT₀ : 0 ≤ T)
    (hT : Disjoint (translatedGraph e Ω g T) (range f))
    (h0 : (translatedGraph e Ω g 0 ∩ range f).Nonempty)
    (hbdry : ∀ t ∈ Icc 0 T, Disjoint (translatedGraph e (frontier Ω) g t) (range f))
    (hbdd : Bornology.IsBounded (⋃ t ∈ Icc 0 T, translatedGraph e Ω g t ∩ range f))
    (hbdryM : ∀ t ∈ Icc 0 T, Disjoint (translatedGraph e Ω g t) (f '' I.boundary M))
    (hfd : ∀ t ∈ Icc 0 T, ∀ x, f x ∈ translatedGraph e Ω g t →
      I.IsInteriorPoint x → MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hgd : ∀ t ∈ Icc 0 T, ∀ x, f x ∈ translatedGraph e Ω g t →
      DifferentiableAt ℝ g ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f x))) :
    ∃ t₀ ∈ Ico 0 T, (translatedGraph e Ω g t₀ ∩ range f).Nonempty ∧
      (∀ t ∈ Icc 0 T, (translatedGraph e Ω g t ∩ range f).Nonempty → t ≤ t₀) ∧
      ∀ x, f x ∈ translatedGraph e Ω g t₀ →
        I.IsInteriorPoint x ∧ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f x) ∈ interior Ω ∧
        (∀ᶠ y in 𝓝 x, heightAboveGraph e g (f y) ≤ t₀) ∧
        ∀ v : TangentSpace I x, ⟪e, mvfderiv I f x v⟫_ℝ =
          fderiv ℝ g ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f x))
            ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (mvfderiv I f x v)) := by
  have hR : range (Subtype.val : range f → F) = range f := Subtype.range_coe
  obtain ⟨t₀, ht₀, hne, hmax, hside⟩ := exists_firstContact hf.isProperMap_subtypeVal he hΩ hg hT₀
    (by rwa [hR]) (by rwa [hR]) (by simpa only [hR] using hbdry) (by rwa [hR])
  rw [hR] at hne hmax
  have ht₀' : t₀ ∈ Icc 0 T := ⟨ht₀.1, ht₀.2.le⟩
  refine ⟨t₀, ht₀, hne, hmax, fun x hx ↦ ?_⟩
  have hxI : I.IsInteriorPoint x := by
    rw [I.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb ↦ (hbdryM t₀ ht₀').ne_of_mem hx (mem_image_of_mem f hb) rfl
  obtain ⟨hint, hev⟩ := hside (rangeFactorization f x) (by rwa [subtypeVal_rangeFactorization])
  have hfx := hfd t₀ ht₀' x hx hxI
  have hcont : ContinuousAt (rangeFactorization f) x := hfx.continuousAt.codRestrict _
  have hev' : ∀ᶠ y in 𝓝 x, heightAboveGraph e g (f y) ≤ t₀ := by
    simpa only [subtypeVal_rangeFactorization] using hcont.eventually (hev.mono fun _ hy ↦ hy.2)
  have hxt : heightAboveGraph e g (f x) = t₀ := ((mem_translatedGraph_iff he).1 hx).2
  have hlocal : IsLocalMax (fun y ↦ heightAboveGraph e g (f y)) x := by
    simpa only [IsLocalMax, IsMaxFilter, hxt] using hev'
  exact ⟨hxI, hint, hev', fun v ↦ inner_mvfderiv_eq_fderiv_of_isLocalExtr
    hxI (Or.inr hlocal) hfx (hgd t₀ ht₀' x hx) v⟩

/-- *The first-contact lemma with tangency.* Under the barrier and contact hypotheses of
{name}`TauCeti.exists_firstContact`, closed image suffices in place of properness of {lean}`f`. If
moreover $`\Sigma` is a manifold without boundary and {lean}`f` and {lean}`g` are differentiable at
every possible contact in $`t \in [0, T]` and its projection, respectively, then at every contact
point $`x` at the largest contact time $`t_0`, {lean}`f` lies below $`S_{t_0}` near $`x` and $`df_x`
takes values in its tangent space. -/
theorem _root_.IsClosed.exists_firstContact_tangent [BoundarylessManifold I M]
    (hf : IsClosed (range f)) (he : ‖e‖ = 1) (hΩ : IsClosed Ω)
    (hg : ContinuousOn g Ω) (hT₀ : 0 ≤ T) (hT : Disjoint (translatedGraph e Ω g T) (range f))
    (h0 : (translatedGraph e Ω g 0 ∩ range f).Nonempty)
    (hbdry : ∀ t ∈ Icc 0 T, Disjoint (translatedGraph e (frontier Ω) g t) (range f))
    (hbdd : Bornology.IsBounded (⋃ t ∈ Icc 0 T, translatedGraph e Ω g t ∩ range f))
    (hfd : ∀ t ∈ Icc 0 T, ∀ x, f x ∈ translatedGraph e Ω g t →
      MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hgd : ∀ t ∈ Icc 0 T, ∀ x, f x ∈ translatedGraph e Ω g t →
      DifferentiableAt ℝ g ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f x))) :
    ∃ t₀ ∈ Ico 0 T, (translatedGraph e Ω g t₀ ∩ range f).Nonempty ∧
      (∀ t ∈ Icc 0 T, (translatedGraph e Ω g t ∩ range f).Nonempty → t ≤ t₀) ∧
      ∀ x, f x ∈ translatedGraph e Ω g t₀ →
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f x) ∈ interior Ω ∧
        (∀ᶠ y in 𝓝 x, heightAboveGraph e g (f y) ≤ t₀) ∧
        ∀ v : TangentSpace I x, ⟪e, mvfderiv I f x v⟫_ℝ =
          fderiv ℝ g ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f x))
            ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (mvfderiv I f x v)) := by
  obtain ⟨t, ht, hne, hmax, hcontact⟩ := hf.exists_firstContact_tangent_of_disjoint_boundary
    he hΩ hg hT₀ hT h0 hbdry hbdd (I := I) (fun _ _ ↦ by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) (fun t ht x hx _ ↦ hfd t ht x hx) hgd
  exact ⟨t, ht, hne, hmax, fun x hx ↦ (hcontact x hx).2⟩

end Tangency

end TauCeti
