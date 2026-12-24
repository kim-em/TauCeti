/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Smoothing
import TauCeti.Analysis.Normed.Group.ScaleBootstrap
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognising classical operators between bundles from remainders gaining Sobolev orders

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E`, $`F` smooth complex vector bundles over
$`M` with finite-dimensional model fibres. Read the Sobolev spaces $`H^s(M; E)` and $`H^s(M; F)`
through finitely many charts, trivializations, cutoffs and bases
({name}`TauCeti.sectionChartReading`), those of $`F` (and, for the second result below, those of
$`E`) forming partitions: the chart cutoffs read on $`M` add up to $`1`, which forces $`M` to be
compact, and the frame cutoffs equal $`1` over them. An operator $`\Gamma(E) \to \Gamma(F)` that
gains every Sobolev order, from $`H^{-s}(M; E)` to $`H^s(M; F)` for every $`s`, has order $`-\infty`
({name}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le`).
Constructions such as Seeley's description of the powers of an elliptic operator on a bundle only
give remainders gaining every order from *one fixed* Sobolev space $`H^{s_0}(M; E)`. This file shows
how to recognise such operators as pseudodifferential. It is the bundle form of
{name}`TauCeti.mem_classicalPseudodifferentialOperators_of_comp_comp_eq` for functions; the first
result is deduced from the scalar one, and the second follows the scalar proof of
{module}`TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder`, through the norm estimates
of {module}`TauCeti.Analysis.Normed.Group.ScaleBootstrap` that both proofs share.

* *Classical remainders.* A classical pseudodifferential operator $`R : \Gamma(E) \to \Gamma(F)` of
  order $`m` which maps $`H^{s_0}(M; E)` into every $`H^s(M; F)` has order $`-\infty`
  ({forward (full := TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le)}`mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le`,
  in the namespace TauCeti). Its matrix entries
  $`f \mapsto \chi_0 \ell(t'_0(R(f \psi_0 t_0^{-1} v)))` in cut-off frames are scalar classical
  operators of order $`m` which inherit these estimates
  ({name}`TauCeti.exists_norm_chartReading_sectionEntry_apply_le`), so they have order $`-\infty` by
  the scalar theorem
  {name}`TauCeti.mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le`,
  and so does $`R`
  ({name}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`). Only the data
  of $`F` need to form a partition here.
* *Remainders of operators commuting with an elliptic operator.* Let $`T : \Gamma(E) \to \Gamma(F)`
  be a linear map and $`Q : \Gamma(E) \to \Gamma(F)` a classical operator of order $`m` such that
  $`T - Q` maps $`H^{s_0}(M; E)` into every $`H^s(M; F)`. If $`T = L T G` for classical operators
  $`L : \Gamma(F) \to \Gamma(F)` and $`G : \Gamma(E) \to \Gamma(E)` of orders $`d` and $`-d`,
  $`d > 0`, for instance an invertible elliptic operator $`L` on $`F = E` commuting with $`T` and
  its inverse $`G`, then $`T - Q` has order $`-\infty`
  ({forward}`TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`), so $`T`
  is a classical pseudodifferential operator of order $`m`
  ({forward}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq`). Indeed, with
  $`R = T - Q`,

  $`R = L R G + (L Q G - Q)`.

  The classical operator $`L Q G - Q` of order $`m` is $`R - L R G`, which maps $`H^{s_0}(M; E)`
  into every $`H^s(M; F)`, so it has order $`-\infty` by the first item. Since $`G` gains $`d`
  orders and $`L` loses them, if $`R` maps $`H^{s_0 - k d}(M; E)` into every $`H^s(M; F)`, then so
  does $`L R G` from $`H^{s_0 - (k + 1) d}(M; E)`, and hence so does $`R`. By induction $`R` gains
  every order ({name}`TauCeti.forall_exists_norm_le_of_eq_comp_comp_add`).

The second item applies to the spectral powers $`A^{\sigma}` of an operator $`P` of Laplace type on
a bundle, with $`L = P` and $`G` its Green operator, a classical operator of order $`-2`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Green")}`TauCeti.IsSectionClassicalElliptic.mem_sectionClassicalPseudodifferentialOperators_of_toLp_eq_greenOperator`
in the namespace
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol")}`TauCeti.IsSectionClassicalElliptic`):
the powers commute with $`P` and $`G`, and Seeley's construction describes them as chart
quantizations of symbols modulo remainders that are only controlled from the fixed space
$`L^2(E, \mu)`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`).

## Main results

* {forward (full := TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le)}`mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le`
  (in the namespace TauCeti): a classical operator between bundles gaining every order from one
  Sobolev space has order $`-\infty`.
* {forward}`TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`,
  {forward}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq`: an operator
  $`T = L T G` which agrees with a classical operator $`Q` modulo a remainder gaining every order
  from one Sobolev space is $`Q` modulo an operator of order $`-\infty`, hence classical.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §11 (the complex powers of an elliptic operator are classical).
-/

public section

open Bundle
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- *Classical operators between bundles gaining every order from one Sobolev space have order
$`-\infty`.* Let the chart and frame data $`(e'_j, \varphi_j, t'_j, \chi_j, b')` defining the
Sobolev norms of {lean}`F` form a partition: the chart cutoffs $`\varphi_j` read on {lean}`M` add up
to $`1`, and the frame cutoffs $`\chi_j` equal $`1` over them. Let $`R : \Gamma(E) \to \Gamma(F)` be
a classical pseudodifferential operator of order {lean}`m`, and {lean}`s₀` a real number such that
for every real $`s` there is a constant $`C` with $`\|R u\|_{H^s(M; F)} \le C \|u\|_{H^{s_0}(M; E)}`
in the chart readings for every smooth section $`u`, where the Sobolev norms of {lean}`E` are those
of any finite chart and frame data. Then {lean}`R` has order $`-\infty`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (R u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    R ∈ sectionSmoothingPseudodifferentialOperators := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' φ hφ
  -- Every matrix entry is classical of order `m` and gains every order from `H^{s₀}(M)`.
  exact mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨.of_compactSpace R, fun t₀ _ ψ₀ hψ₀ v t'₀ _ χ₀ hχ₀ ℓ ↦
      mem_smoothingPseudodifferentialOperators_of_mem_of_forall_norm_chartReading_le hφ
        ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hR).2 t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ)
        fun s ↦
          exists_norm_chartReading_sectionEntry_apply_le hφ hχφ (h s) t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ⟩

/-- *Operators between bundles commuting with an elliptic operator.* Let the chart and frame data of
{lean}`E` and of {lean}`F` form partitions: their chart cutoffs read on {lean}`M` add up to $`1`,
and their frame cutoffs equal $`1` over them. Let $`T : \Gamma(E) \to \Gamma(F)` be a linear map and
$`Q : \Gamma(E) \to \Gamma(F)` a classical pseudodifferential operator of order {lean}`m`, such that
$`T - Q` maps $`H^{s_0}(M; E)` into every $`H^s(M; F)` for some real {lean}`s₀`. If $`T = L T G` for
classical pseudodifferential operators $`L : \Gamma(F) \to \Gamma(F)` and
$`G : \Gamma(E) \to \Gamma(E)` of orders {lean}`d` and $`-d`, with $`d > 0`, then $`T - Q` has order
$`-\infty`. -/
theorem sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {T Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m d : ℝ} (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hL : L ∈ sectionClassicalPseudodifferentialOperators d)
    (hG : G ∈ sectionClassicalPseudodifferentialOperators (-d)) (hd : 0 < d)
    (hT : L ∘ₗ T ∘ₗ G = T) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s ((T - Q) u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    T - Q ∈ sectionSmoothingPseudodifferentialOperators := by
  set R := T - Q with hRdef
  -- `R = L R G + (L Q G - Q)`.
  have hsplit : R = L ∘ₗ R ∘ₗ G + (L ∘ₗ Q ∘ₗ G - Q) := by
    rw [hRdef, LinearMap.sub_comp, LinearMap.comp_sub, hT]
    abel
  have hsplit_apply (u) : R u = L (R (G u)) + (L ∘ₗ Q ∘ₗ G - Q) u := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply] using LinearMap.congr_fun hsplit u
  -- The classical operator `L Q G - Q` of order `m` is `R - L R G`, which gains every order from
  -- `H^{s₀}`, so it has order `-∞`.
  have hR' : L ∘ₗ Q ∘ₗ G - Q ∈ sectionSmoothingPseudodifferentialOperators := by
    have hmem : L ∘ₗ Q ∘ₗ G - Q ∈ sectionClassicalPseudodifferentialOperators m := by
      refine sub_mem ?_ hQ
      have := comp_mem_sectionClassicalPseudodifferentialOperators hL
        (comp_mem_sectionClassicalPseudodifferentialOperators hQ hG)
      convert this using 2
      ring
    refine
      mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le
        (he := he) (ψ := ψ) (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hφ hχφ
        hmem (s₀ := s₀) fun s ↦ ?_
    obtain ⟨C, hC⟩ := exists_norm_sub_comp_comp_le (sectionChartReading he ψ t ρ hρ b)
      (sectionChartReading he' φ t' χ hχ b')
      (fun s ↦ exists_norm_sectionChartReading_apply_le (t := t') (hρ := hχ) (b := b') hL hφ hχφ
        (by linarith))
      (exists_norm_sectionChartReading_apply_le (t' := t) (hχ := hρ) (b' := b) hG hψ hρψ
        (s := s₀) (q := s₀) (by linarith)) h s
    refine ⟨C, fun u ↦ ?_⟩
    convert hC u using 3
    rw [hsplit_apply u]
    abel
  -- `R` gains every order from `H^{s₀ - k d}` for every `k`, hence from every `H^{-s}`.
  refine mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le
    (he := he) (ψ := ψ) (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hφ hχφ
    fun s ↦ forall_exists_norm_le_of_eq_comp_comp_add (sectionChartReading he ψ t ρ hρ b)
      (sectionChartReading he' φ t' χ hχ b')
      (fun u _ _ hrs ↦ norm_sectionChartReading_le_of_le he ψ t ρ hρ b hrs u)
      (fun s ↦ exists_norm_sectionChartReading_apply_le (t := t') (hρ := hχ) (b := b') hL hφ hχφ
        (by linarith))
      (fun r ↦ exists_norm_sectionChartReading_apply_le (t' := t) (hχ := hρ) (b' := b) hG hψ hρψ
        (by linarith))
      (fun r s ↦ exists_norm_sectionChartReading_apply_le
        (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
          (r - s) hR') hψ hρψ (by linarith))
      hd hsplit_apply h (-s) s

/-- *Operators between bundles commuting with an elliptic operator are classical.* Let the chart and
frame data of {lean}`E` and of {lean}`F` form partitions: their chart cutoffs read on {lean}`M` add
up to $`1`, and their frame cutoffs equal $`1` over them. Let $`T : \Gamma(E) \to \Gamma(F)` be a
linear map and $`Q : \Gamma(E) \to \Gamma(F)` a classical pseudodifferential operator of order
{lean}`m`, such that $`T - Q` maps $`H^{s_0}(M; E)` into every $`H^s(M; F)` for some real
{lean}`s₀`. If $`T = L T G` for classical pseudodifferential operators
$`L : \Gamma(F) \to \Gamma(F)` and $`G : \Gamma(E) \to \Gamma(E)` of orders {lean}`d` and $`-d`,
with $`d > 0`, then {lean}`T` is a classical pseudodifferential operator of order {lean}`m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_comp_comp_eq
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {T Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m d : ℝ} (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hL : L ∈ sectionClassicalPseudodifferentialOperators d)
    (hG : G ∈ sectionClassicalPseudodifferentialOperators (-d)) (hd : 0 < d)
    (hT : L ∘ₗ T ∘ₗ G = T) {s₀ : ℝ}
    (h : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s ((T - Q) u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s₀ u‖) :
    T ∈ sectionClassicalPseudodifferentialOperators m := by
  have := add_mem hQ
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
      (sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq hψ hρψ hφ hχφ hQ hL hG
        hd hT h))
  rwa [add_sub_cancel] at this

end TauCeti
