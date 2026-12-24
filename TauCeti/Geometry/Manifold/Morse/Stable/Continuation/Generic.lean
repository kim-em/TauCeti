/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost every map in a submersive family is Morse–Smale

Let $`f_0` and $`f_1` be Morse functions on compact boundaryless manifolds $`M` and $`M'`, with
adapted pseudo-gradients $`X_0` and $`X_1`, and let $`\Phi : M \times S \to M'` be a $`C^n` family
of maps parametrized by a finite-dimensional boundaryless manifold $`S`, with $`n \ge \dim M + 1`.
Suppose that the family moves every point in all directions: for each $`x`, the derivative of
$`s \mapsto \Phi (x, s)` is onto. Then for all parameters $`s` outside a null set of $`S`
({name}`TauCeti.IsNullSet`) the map $`\Phi (\cdot, s)` is Morse–Smale for $`(X_0, X_1)`
({forward}`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap`): it carries each
unstable manifold $`W^u_{X_0}(a)` transversally to each stable manifold $`W^s_{X_1}(b)`. In
particular such parameters are dense.

For a family of diffeomorphisms $`\Psi s : M \to M'`, being Morse–Smale for $`\Psi s` is the
Morse–Smale condition for the pair $`(X_0, (\Psi s)^* X_1)` on $`M`
({name}`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_diffeomorph_iff`), so for almost every $`s`
this pair is a Morse–Smale pair
({forward}`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmalePair_mpullback`). With
$`M' = M`, $`X_1 = X_0` and such a family with $`\Psi s_0` the identity, the parameters $`s` for
which $`(X_0, (\Psi s)^* X_0)` is a Morse–Smale pair are dense
({name}`TauCeti.IsNullSet.dense_compl`), so they come arbitrarily close to $`s_0`; this file does
not construct such a family. These are the transversality hypotheses of the spaces of continuation
trajectories along a map and of the pair maps between Morse complexes.

The proof is the parametric transversality theorem
({name}`ContMDiff.isNullSet_setOf_exists_not_transverse`). For critical points $`a` of $`f_0` and
$`b` of $`f_1`, the unstable manifold $`W^u_{X_0}(a)` is the image of a smooth embedding $`\iota_a`
of a vector space of dimension $`\operatorname{ind}(a)`, and the stable manifold $`W^s_{X_1}(b)` the
image of a smooth embedding $`\iota_b` of a vector space of dimension
$`\dim M' - \operatorname{ind}(b)`
({name}`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_unstableSet`,
{name}`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet`). The family
$`(u, s) \mapsto \Phi (\iota_a u, s)` is a submersion, since its derivative in $`s` is onto, so it
is transverse to $`\iota_b`, and its slices are transverse to $`\iota_b` for almost every $`s`; the
needed regularity is $`\operatorname{ind}(a) - \operatorname{ind}(b) + 1 \le \dim M + 1`. The
derivative of a map is tangent to its range
({name}`HasMFDerivAt.range_le_span_mtangentConeAt_range`), so transversality of the slice
$`\Phi (\cdot, s) \circ \iota_a` to $`\iota_b` gives the Morse–Smale condition at the points of
$`W^u_{X_0}(a) \cap \Phi (\cdot, s)^{-1} W^s_{X_1}(b)`. There are finitely many pairs of critical
points, and a finite union of null sets is null.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap)}`isNullSet_setOf_not_isMorseSmaleMap`:
  for a family of maps whose derivative in the parameter is onto, almost every map of the family is
  Morse–Smale.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmalePair_mpullback)}`isNullSet_setOf_not_isMorseSmalePair_mpullback`:
  for such a family of diffeomorphisms $`\Psi s`, the pair $`(X_0, (\Psi s)^* X_1)` is Morse–Smale
  for almost every $`s`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap_const)}`isNullSet_setOf_not_isMorseSmaleMap_const`:
  almost every constant map is Morse–Smale, so for almost every point its inclusion is Morse–Smale.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
* V. Guillemin and A. Pollack, _Differential Topology_, Prentice-Hall, 1974, Chapter 2, §3 (the
  transversality theorem, for a family of maps that is a submersion).
-/

public section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [MeasurableSpace ES] [BorelSpace ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] {n : ℕ∞} [IsManifold IS n S]
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

namespace IsAdaptedPseudoGradient

/-- For critical points {lean}`a` of {lean}`f₀` and {lean}`b` of {lean}`f₁`, the parameters $`s` for
which $`\Phi (\cdot, s)` fails the Morse–Smale condition at some point of
$`W^u_{X_0}(a) \cap \Phi (\cdot, s)^{-1} W^s_{X_1}(b)` form a null set. -/
private theorem isNullSet_setOf_exists_sup_ne_top (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {Φ : M × S → M'}
    (hΦ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E') n Φ) (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ x s, Surjective (mfderiv IS 𝓘(ℝ, E') (fun s ↦ Φ (x, s)) s)) {a : M} {b : M'}
    (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ a = 0) (hb : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ b = 0) :
    IsNullSet IS {s | ∃ y ∈ hX₀.flow.unstableSet a ∩ (fun x ↦ Φ (x, s)) ⁻¹' hX₁.flow.stableSet b,
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, s)) y).toLinearMap : E →ₗ[ℝ] E') :
            Submodule ℝ E') ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (Φ (y, s))) ≠ ⊤} := by
  obtain ⟨La, -, ιa, hιa, hra, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf₀ ha
  obtain ⟨Lb, -, ιb, hιb, hrb, -, -⟩ := hX₁.exists_isSmoothEmbedding_stableSet hb
  have hle : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hn1 : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
    exact_mod_cast this
  have : IsManifold 𝓘(ℝ, E') n M' := IsManifold.of_le hle
  -- The family `F (u, s) = Φ (ι_a u, s)` on `La × S`.
  have hF : ContMDiff (𝓘(ℝ, La).prod IS) 𝓘(ℝ, E') n fun p : La × S ↦ Φ (ιa p.1, p.2) :=
    hΦ.comp ((hιa.contMDiff.of_le hle).prodMap contMDiff_id)
  -- The derivative of `F (u, ·)` is that of `Φ (ι_a u, ·)`, which is onto, so `F` is a submersion.
  have hFsurj (p : La × S) : (mfderiv (𝓘(ℝ, La).prod IS) 𝓘(ℝ, E')
      (fun p : La × S ↦ Φ (ιa p.1, p.2)) p).range = ⊤ := by
    refine eq_top_iff.2 fun v _ ↦ ?_
    obtain ⟨w, rfl⟩ := hsurj (ιa p.1) p.2 v
    have h := mfderiv_comp p.2 ((hF p).mdifferentiableAt hn1)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    simp only [Function.comp_def, id_eq, mfderiv_prod_right] at h
    rw [h]
    exact ⟨_, rfl⟩
  have hk : ((finrank ℝ La + finrank ℝ Lb - finrank ℝ E' + 1 : ℕ) : ℕ∞ω) ≤ n := by
    have h₁ := Submodule.finrank_le La
    have h₂ := Submodule.finrank_le Lb
    refine le_trans ?_ (show ((finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ n by exact_mod_cast hn)
    exact_mod_cast (by omega : finrank ℝ La + finrank ℝ Lb - finrank ℝ E' + 1 ≤ finrank ℝ E + 1)
  refine (hF.isNullSet_setOf_exists_not_transverse (hιb.contMDiff.of_le hle)
    hιb.isEmbedding hk fun p _ ↦ by rw [hFsurj, top_sup_eq]).mono ?_
  rintro s ⟨y, ⟨hya, hyb⟩, hne⟩
  obtain ⟨u, rfl⟩ : y ∈ range ιa := hra ▸ hya
  obtain ⟨z, hz⟩ : Φ (ιa u, s) ∈ range ιb := hrb ▸ hyb
  refine ⟨(u, z), hz.symm, fun htop ↦ hne (eq_top_iff.2 (htop.symm.le.trans (sup_le_sup ?_ ?_)))⟩
  · -- The slice `Φ (·, s) ∘ ι_a` has derivative `dΦ (·, s) ∘ dι_a`, whose range lies in the image
    -- of the tangent space of `W^u_{X₀}(a)`.
    have hcomp := mfderiv_comp u (((hΦ.comp (contMDiff_id.prodMk (contMDiff_const (c := s)))) (ιa u)
      ).mdifferentiableAt hn1) ((hιa.contMDiff u).mdifferentiableAt (by simp))
    simp only [Function.comp_def, id_eq] at hcomp
    dsimp only
    rw [hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    refine Submodule.map_mono ?_
    rw [← hra]
    exact ((hιa.contMDiff u).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.range_le_span_mtangentConeAt_range
  · -- The range of `dι_b` lies in the tangent space of `W^s_{X₁}(b)`.
    rintro _ ⟨v, rfl⟩
    have h := ((hιb.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.range_le_span_mtangentConeAt_range ⟨v, rfl⟩
    rw [hrb, hz] at h
    exact h

/-- *Almost every map in a submersive family is Morse–Smale.* Let {lean}`f₀` and {lean}`f₁` be Morse
functions on compact boundaryless manifolds {lean}`M` and {lean}`M'`, with adapted pseudo-gradients
{lean}`X₀` and {lean}`X₁`, and let $`\Phi : M \times S \to M'` be a $`C^n` family of maps over a
boundaryless finite-dimensional manifold {lean}`S`, with $`n \ge \dim M + 1`, whose derivative in
the parameter is onto at every point. Then the parameters $`s` for which $`\Phi (\cdot, s)` is not a
Morse–Smale map for $`(X_0, X_1)` form a null set of {lean}`S`. -/
theorem isNullSet_setOf_not_isMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {Φ : M × S → M'} (hΦ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E') n Φ) (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ x s, Surjective (mfderiv IS 𝓘(ℝ, E') (fun s ↦ Φ (x, s)) s)) :
    IsNullSet IS {s | ¬ IsMorseSmaleMap hX₀ hX₁ fun x ↦ Φ (x, s)} := by
  -- A failure of the condition happens at a pair of critical points, of which there are finitely
  -- many.
  refine (IsNullSet.biUnion (hf₀.finite_setOf_mfderiv_eq_zero.prod
    hf₁.finite_setOf_mfderiv_eq_zero).countable fun p hp ↦
      isNullSet_setOf_exists_sup_ne_top hX₀ hX₁ hf₀ hΦ hn hsurj hp.1 hp.2).mono fun s hs ↦ ?_
  simp only [mem_ofPred_eq, isMorseSmaleMap_iff, not_forall] at hs
  obtain ⟨a, b, y, hy, hne⟩ := hs
  exact mem_biUnion (x := (a, b))
    ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1, hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2⟩
    ⟨y, hy, hne⟩

/-- *Almost every diffeomorphism in a submersive family gives a Morse–Smale pair.* Let {lean}`f₀`
and {lean}`g` be Morse functions on compact boundaryless manifolds {lean}`M` and {lean}`N` modelled
on {lean}`E`, with adapted pseudo-gradients {lean}`X₀` and {lean}`Y`, and let $`\Psi s : M \to N` be
a family of diffeomorphisms over a boundaryless finite-dimensional manifold {lean}`S`, of class
$`C^n` jointly in $`(x, s)` with $`n \ge \dim M + 1`, whose derivative in the parameter is onto at
every point. Then the parameters $`s` for which $`(X_0, (\Psi s)^* Y)` is not a Morse–Smale pair
form a null set of {lean}`S`. -/
theorem isNullSet_setOf_not_isMorseSmalePair_mpullback {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N] {g : N → ℝ}
    {Y : (x : N) → TangentSpace 𝓘(ℝ, E) x} (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hY : IsAdaptedPseudoGradient g Y) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g)
    {Ψ : S → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N}
    (hΨ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ p.2 p.1)
    (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ x s, Surjective (mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ s x) s)) :
    IsNullSet IS {s | ¬ IsMorseSmalePair hX₀ (hY.mpullback (Ψ s))} := by
  refine (isNullSet_setOf_not_isMorseSmaleMap hX₀ hY hf₀ hg hΨ hn hsurj).mono fun s hs ↦ ?_
  rw [mem_ofPred_eq, ← isMorseSmaleMap_diffeomorph_iff] at hs
  exact hs

/-- *Almost every constant map is Morse–Smale.* Let {lean}`f₀` and {lean}`f₁` be Morse functions on
compact boundaryless manifolds {lean}`M` and {lean}`M'`, with adapted pseudo-gradients {lean}`X₀`
and {lean}`X₁`. Then the points $`b` of {lean}`M'` for which the constant map $`M \to M'` at $`b` is
not a Morse–Smale map for $`(X_0, X_1)` form a null set of {lean}`M'`. For {lean}`M` a point this is
the inclusion of the point $`b`, so for almost every basepoint its inclusion carries the Morse data
of a direct and an Umkehr map. -/
theorem isNullSet_setOf_not_isMorseSmaleMap_const [MeasurableSpace E'] [BorelSpace E']
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) :
    IsNullSet 𝓘(ℝ, E') {b : M' | ¬ IsMorseSmaleMap hX₀ hX₁ fun _ : M ↦ b} :=
  -- The constant maps form the family `(x, b) ↦ b`, whose derivative in `b` is the identity.
  isNullSet_setOf_not_isMorseSmaleMap hX₀ hX₁ hf₀ hf₁ (Φ := Prod.snd) (n := ⊤) contMDiff_snd
    le_top fun _ b ↦ by
      rw [← Function.id_def, mfderiv_id]
      exact surjective_id

end IsAdaptedPseudoGradient

end TauCeti
