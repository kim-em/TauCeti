/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
public import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Normed.Module.DiamFrontier
import TauCeti.Analysis.Sobolev.W1p.AddHaar
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev embedding on bounded Lipschitz domains

For a bounded Lipschitz domain $`\Omega \subseteq \mathbb{R} \times E` of dimension $`n`, an
exponent $`1 \le p < n` and the Sobolev conjugate $`p^\star = np/(n - p)`, so that
$`1/p^\star + 1/n = 1/p`, the inclusion $`W^{1,p}(\Omega) \to L^{p^\star}(\Omega)` is a continuous
linear map, and so $`\|u\|_{L^q(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}` for every $`q \le p^\star`.
Unlike {name}`TauCeti.W1p0.sobolevEmbeddingL`, this concerns the whole Sobolev space, with no
vanishing boundary values; unlike the interior form
{name}`TauCeti.W1p.exists_sobolevEmbeddingL_of_isCompact_closure`, the estimate reaches the
boundary.

The boundary regularity enters only through the extension operator
{name}`TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith`: the inclusion factors as extension
to $`W^{1,p}(\mathbb{R} \times E)`, the whole-space embedding
{name}`TauCeti.W1p.sobolevEmbeddingTopL`, and restriction to $`\Omega`, for every extension operator
$`T` ({name}`TauCeti.W1p.exists_sobolevEmbeddingL_of_restrictL_comp_eq_id`). In particular
$`\|u\|_{L^{p^\star}(\Omega)} \le C \|T\| \|u\|_{W^{1,p}(\Omega)}` with the whole-space constant
$`C` ({name}`TauCeti.W1p.eLpNorm_value_le_of_restrictL_comp_eq_id`). Some regularity of
$`\partial\Omega` is genuinely needed: on a bounded domain with a sufficiently sharp outward cusp,
$`W^{1,p}(\Omega)` is not contained in $`L^{p^\star}(\Omega)`.

The same estimates hold on a bounded Lipschitz domain $`\Omega` of a finite-dimensional real inner
product space $`F`, such as {forward_lean}`EuclideanSpace ℝ (Fin n)`, in the sense of the intrinsic
predicate {name}`Set.IsLipschitzDomain`, and for every additive Haar measure $`\mu` on $`F`. A
boundary chart is an affine isometry $`g` (an affine isometric equivalence over $`\mathbb{R}` from
$`F` onto $`\mathbb{R} \times E`) carrying $`\Omega` onto a bounded Lipschitz domain of the model
space ({name}`Set.IsLipschitzDomain.exists_isLipschitzDomainWith_image`). Precomposition with
$`g^{-1}` ({name}`TauCeti.W1p.compAffineIsometryEquivL`) does not increase the $`W^{1,p}` norm and
preserves $`L^s` norms ({name}`TauCeti.W1p.eLpNorm_value_le_of_affineIsometryEquiv`), and $`\mu` is
a constant multiple of Lebesgue measure, whose Sobolev space is the same
({name}`TauCeti.W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure`).

## Main declarations

* {forward}`TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith`: the embedding
  as a continuous $`\mathbb{R}`-linear map from $`W^{1,p}(\Omega)` to $`L^{p^\star}(\Omega)`.
* {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith`: the estimate
  $`\|u\|_{L^q(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}` for $`q \le p^\star`.
* {forward}`TauCeti.W1p.memLp_value_of_isLipschitzDomainWith`: every $`u \in W^{1,p}(\Omega)` lies
  in $`L^q(\Omega)` for $`q \le p^\star`.
* {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith`: the
  estimate $`\|u\|_{L^s(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}` for every finite $`s` with
  $`1/p - 1/s < 1/n`, including $`p \ge n`, where there is no Sobolev conjugate.
* {forward}`TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain`,
  {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomain`,
  {forward}`TauCeti.W1p.memLp_value_of_isLipschitzDomain` and
  {forward}`TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain`: the same
  on bounded Lipschitz domains of a Euclidean space, for every additive Haar measure.
* {forward}`TauCeti.W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain`: on such a domain, a
  function of $`W^{1,p}(\Omega)` whose gradient lies in $`L^q(\Omega)`, $`q < \infty`, has its value
  in $`L^q(\Omega)`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.6.1, Theorem 2.
* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 4.12, Part I, Case B.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The Sobolev embedding on bounded Lipschitz domains.* If $`\Omega \subseteq \mathbb{R} \times E`
is a bounded Lipschitz domain of dimension $`n`, $`1 \le p` and $`1/p^\star + 1/n = 1/p` with
$`p^\star < \infty`, then inclusion is a continuous linear map
$`W^{1,p}(\Omega) \to L^{p^\star}(\Omega)`. -/
theorem W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p volume Ω p →L[ℝ] Lp ℝ pstar (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
      ∀ u, S u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  obtain ⟨S, -, hS⟩ := W1p.exists_sobolevEmbeddingL_of_restrictL_comp_eq_id hpstar hexp hT
  exact ⟨S, hS⟩

/-- *The Sobolev inequality on bounded Lipschitz domains.* If
$`\Omega \subseteq \mathbb{R} \times E` is a bounded Lipschitz domain of dimension $`n`, $`1 \le p`
and $`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, then for every $`q \le p^\star` there is a
constant $`C` with $`\|u\|_{L^q(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}` for all
$`u \in W^{1,p}(\Omega)`. -/
theorem W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {q : ℝ≥0∞} (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      eLpNorm (W1p.value u) q (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith hpstar hexp hΩ hb
  exact W1p.exists_eLpNorm_value_le_of_ae_eq hb.measure_lt_top.ne hq S hS

/-- *Integrability on bounded Lipschitz domains.* If $`\Omega \subseteq \mathbb{R} \times E` is a
bounded Lipschitz domain of dimension $`n`, every $`u \in W^{1,p}(\Omega)` lies in $`L^q(\Omega)`
for every $`q \le p^\star`, where $`1/p^\star + 1/n = 1/p` and $`p^\star < \infty`. -/
theorem W1p.memLp_value_of_isLipschitzDomainWith (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {q : ℝ≥0∞} (hq : q ≤ pstar)
    (u : W1p volume Ω p) :
    MemLp (W1p.value u) q (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith hpstar hexp hΩ hb hq
  have hfin : C * ‖u‖ₑ < ∞ := by finiteness
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt hfin)

/-- *The Sobolev inequality on bounded Lipschitz domains for subcritical exponents.* If
$`\Omega \subseteq \mathbb{R} \times E` is a bounded Lipschitz domain of dimension $`n` and
$`1 \le p`, then for every finite {lean}`s` with $`1/p - 1/s < 1/n` there is a constant $`C` with
$`\|u\|_{L^s(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}` for all $`u \in W^{1,p}(\Omega)`. For $`p < n`
this is every $`s < p^\star`; for $`p \ge n` it is every finite {lean}`s`. -/
theorem W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith {s : ℝ≥0∞}
    (hs : s ≠ ∞) (hps : p⁻¹ < s⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      eLpNorm (W1p.value u) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  rcases le_total s p with hsp | hps'
  · -- Below `p`, Hölder's inequality on the set `Ω` of finite measure suffices.
    exact W1p.exists_eLpNorm_value_le_of_ae_eq hb.measure_lt_top.ne hsp W1p.value
      fun _ => .rfl
  -- Above `p`, extend to the whole space and use the interior estimate on `Ω`.
  have hC : ∃ C : ℝ≥0, ∀ v : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p,
      eLpNorm (W1p.value v) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖v‖ₑ := by
    have hn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Module.finrank_pos.ne'
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hs0 : s ≠ 0 := (zero_lt_one.trans_le ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans hps')).ne'
    have hgap : p.toReal⁻¹ - s.toReal⁻¹ < (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ)⁻¹ := by
      have h := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.2 hp0)
        (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hs0, ENNReal.inv_ne_top.2 hn⟩)).2 hps
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hs0) (ENNReal.inv_ne_top.2 hn)] at h
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
      linarith
    have hp : p ≠ ∞ := ne_top_of_le_ne_top hs hps'
    lift p to ℝ≥0 using hp
    lift s to ℝ≥0 using hs
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal] at hgap
    exact W1p.exists_eLpNorm_value_le_of_subcritical_gain (Ω := ⊤)
      (by exact_mod_cast hps') hgap hb.isCompact_closure (subset_univ _)
  obtain ⟨C, hC⟩ := hC
  obtain ⟨T, hT, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  refine ⟨(C * ‖T‖ₑ).toNNReal, fun u => ?_⟩
  have hu : W1p.restrictL le_top (T u) = u := by
    simpa using congrArg (· u) hT
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)]
  calc eLpNorm (W1p.value u) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))
      = eLpNorm (W1p.value (W1p.restrictL le_top (T u))) s
          (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by rw [hu]
    _ = eLpNorm (W1p.value (T u)) s (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
        eLpNorm_congr_ae (W1p.value_restrictL_ae le_top (T u))
    _ ≤ C * ‖T u‖ₑ := hC (T u)
    _ ≤ C * (‖T‖ₑ * ‖u‖ₑ) := by gcongr; exact T.le_opENorm u
    _ = C * ‖T‖ₑ * ‖u‖ₑ := (mul_assoc _ _ _).symm

end ModelSpace

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

universe u

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An $`L^s` bound on the values that holds on every bounded Lipschitz domain of every model space
$`\mathbb{R} \times E_0` holds, for Lebesgue measure, on a bounded Lipschitz domain {lean}`Ω` of
{lean}`F`: a boundary chart carries {lean}`Ω` onto such a domain, and the tangential model {lean}`E`
inherits an inner product from {lean}`F`. -/
private theorem exists_eLpNorm_value_le_volume_of_isLipschitzDomain [Nontrivial F]
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {s : ℝ≥0∞}
    (H : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [MeasurableSpace E₀] [BorelSpace E₀] (W : Opens (WithLp 2 (ℝ × E₀))) (L : ℝ≥0),
      (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L →
      IsBounded (W : Set (WithLp 2 (ℝ × E₀))) → finrank ℝ (WithLp 2 (ℝ × E₀)) = finrank ℝ F →
      ∃ C : ℝ≥0, ∀ v : W1p volume W p,
        eLpNorm (W1p.value v) s (volume.restrict (W : Set (WithLp 2 (ℝ × E₀)))) ≤ C * ‖v‖ₑ) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      eLpNorm (W1p.value u) s (volume.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  rcases (frontier (Ω : Set F)).eq_empty_or_nonempty with hfr | hne
  · -- A bounded open set with empty frontier is empty.
    exact ⟨0, fun u => by simp [hb.eq_empty_of_frontier_eq_empty hfr]⟩
  obtain ⟨g, L, hL⟩ := hΩ.exists_isLipschitzDomainWith_image hb hne
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E := e.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨C, hC⟩ := H E ⟨g '' (Ω : Set F), ((isLipschitzDomainWith_iff _ _).1 hL).1⟩ L hL
    (g.lipschitzWith.isBounded_image hb) e.toLinearEquiv.finrank_eq.symm
  exact ⟨C, W1p.eLpNorm_value_le_of_affineIsometryEquiv g (g.toHomeomorph.preimage_image _).symm hC⟩

/-- *The Sobolev inequality on bounded Lipschitz domains of a Euclidean space.* Let {lean}`Ω` be a
bounded Lipschitz domain in a finite-dimensional real inner product space {lean}`F` of dimension
$`n`, such as {forward_lean}`EuclideanSpace ℝ (Fin n)`, and let $`\mu` be an additive Haar measure
on {lean}`F`. If $`1 \le p` and $`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, then for every
$`q \le p^\star` there is a constant $`C` with $`\|u\|_{L^q(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}`
for all $`u \in W^{1,p}(\Omega)`. -/
theorem W1p.exists_eLpNorm_value_le_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {q : ℝ≥0∞} (hq : q ≤ pstar) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Ω p,
      eLpNorm (W1p.value u) q (mu.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  -- The exponent relation forces `n ≥ 1`, since `p ≠ 0`.
  have : Nontrivial F := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero fun h => ?_)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    simp only [h, CharP.cast_eq_zero, ENNReal.inv_zero, add_top] at hexp
    exact hp0 (ENNReal.inv_eq_top.1 hexp.symm)
  exact W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure volume mu
    (exists_eLpNorm_value_le_volume_of_isLipschitzDomain hΩ hb fun _ _ _ _ _ _ _ _ hL hbW hn =>
      W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith hpstar (by rwa [hn]) hL hbW hq)

/-- *The Sobolev embedding on bounded Lipschitz domains of a Euclidean space.* Let {lean}`Ω` be a
bounded Lipschitz domain in a finite-dimensional real inner product space {lean}`F` of dimension
$`n` and let $`\mu` be an additive Haar measure on {lean}`F`. If $`1 \le p` and
$`1/p^\star + 1/n = 1/p` with $`p^\star < \infty`, then inclusion is a continuous linear map
$`W^{1,p}(\Omega) \to L^{p^\star}(\Omega)`. -/
theorem W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ S : W1p mu Ω p →L[ℝ] Lp ℝ pstar (mu.restrict (Ω : Set F)),
      ∀ u, S u =ᵐ[mu.restrict (Ω : Set F)] W1p.value u :=
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
    (W1p.exists_eLpNorm_value_le_of_isLipschitzDomain hpstar hexp hΩ hb le_rfl)

/-- *Integrability on bounded Lipschitz domains of a Euclidean space.* If {lean}`Ω` is a bounded
Lipschitz domain in a finite-dimensional real inner product space of dimension $`n` with an additive
Haar measure, every $`u \in W^{1,p}(\Omega)` lies in $`L^q(\Omega)` for every $`q \le p^\star`,
where $`1/p^\star + 1/n = 1/p` and $`p^\star < \infty`. -/
theorem W1p.memLp_value_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {q : ℝ≥0∞} (hq : q ≤ pstar) (u : W1p mu Ω p) :
    MemLp (W1p.value u) q (mu.restrict (Ω : Set F)) := by
  obtain ⟨C, hC⟩ :=
    W1p.exists_eLpNorm_value_le_of_isLipschitzDomain (mu := mu) hpstar hexp hΩ hb hq
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt (by finiteness))

/-- *The Sobolev inequality on bounded Lipschitz domains of a Euclidean space for subcritical
exponents.* If {lean}`Ω` is a bounded Lipschitz domain in a nontrivial finite-dimensional real inner
product space {lean}`F` of dimension $`n`, $`\mu` is an additive Haar measure on {lean}`F` and
$`1 \le p`, then for every finite {lean}`s` with $`1/p - 1/s < 1/n` there is a constant $`C` with
$`\|u\|_{L^s(\Omega)} \le C \|u\|_{W^{1,p}(\Omega)}` for all $`u \in W^{1,p}(\Omega)`. For $`p < n`
this is every $`s < p^\star`; for $`p \ge n` it is every finite {lean}`s`. -/
theorem W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain [Nontrivial F]
    {s : ℝ≥0∞} (hs : s ≠ ∞) (hps : p⁻¹ < s⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Ω p,
      eLpNorm (W1p.value u) s (mu.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  exact W1p.exists_eLpNorm_value_le_of_isAddHaarMeasure volume mu
    (exists_eLpNorm_value_le_volume_of_isLipschitzDomain hΩ hb fun _ _ _ _ _ _ _ _ hL hbW hn =>
      W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith hs (by rwa [hn]) hL
        hbW)

/-- The bootstrap behind {forward}`TauCeti.W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain`,
by induction on the number {lean}`k` of steps: each step raises the exponent {lean}`p` to $`t` with
$`1/t = 1/p - 1/(2n)`, a subcritical gain, until the gain from {lean}`p` to {lean}`q` is itself
subcritical. -/
private theorem memLp_value_of_memLp_gradient_of_isLipschitzDomain_aux [Nontrivial F]
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (k : ℕ) : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Ω p),
      p⁻¹ < q⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ + k * ((finrank ℝ F : ℝ≥0∞)⁻¹ / 2) →
      MemLp (W1p.gradient u) q (mu.restrict (Ω : Set F)) →
      MemLp (W1p.value u) q (mu.restrict (Ω : Set F)) := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set d : ℝ≥0∞ := (finrank ℝ F : ℝ≥0∞)⁻¹
  have hd0 : d ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hdtop : d ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 finrank_pos.ne')
  have hhalf : d / 2 < d := ENNReal.half_lt_self hd0 hdtop
  -- A subcritical gain gives `Lˢ` integrability of the value directly.
  have direct {s p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Ω p) (hs : s ≠ ∞) (hps : p⁻¹ < s⁻¹ + d) :
      MemLp (W1p.value u) s (mu.restrict (Ω : Set F)) := by
    obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain
      (mu := mu) hs hps hΩ hb
    exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt (by finiteness))
  induction k with
  | zero =>
    intro p _ u hp _
    exact direct u hq (by simpa using hp)
  | succ k ih =>
    intro p _ u hp hu
    by_cases hdir : p⁻¹ < q⁻¹ + d
    · exact direct u hq hdir
    rw [not_lt] at hdir
    -- Raise the exponent to `t`, with `1/t = 1/p - 1/(2n)`.
    have hdp : d ≤ p⁻¹ := le_add_self.trans hdir
    set t : ℝ≥0∞ := (p⁻¹ - d / 2)⁻¹
    have htinv : t⁻¹ = p⁻¹ - d / 2 := inv_inv _
    have hpt : p ≤ t := ENNReal.inv_le_inv.1 (htinv ▸ tsub_le_self)
    have : Fact (1 ≤ t) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans hpt⟩
    have htq : t ≤ q := ENNReal.inv_le_inv.1 <| by
      rw [htinv]
      exact ENNReal.le_sub_of_add_le_right (ne_top_of_lt hhalf)
        ((add_le_add le_rfl hhalf.le).trans hdir)
    have httop : t ≠ ∞ := by
      rw [← ENNReal.inv_ne_zero, htinv]
      exact (tsub_pos_of_lt (hhalf.trans_le hdp)).ne'
    have hpinv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
    have hgain : p⁻¹ < t⁻¹ + d := by
      rw [htinv]
      calc p⁻¹ = p⁻¹ - d / 2 + d / 2 := (tsub_add_cancel_of_le (hhalf.le.trans hdp)).symm
        _ < p⁻¹ - d / 2 + d :=
          ENNReal.add_lt_add_left (ne_top_of_le_ne_top hpinv tsub_le_self) hhalf
    -- The value of `u` lies in `Lᵗ`, and so does its gradient, so `u ∈ W^{1,t}(Ω)`.
    obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_memLp u (direct u httop hgain)
      (hu.mono_exponent htq)
    refine (ih w ?_ ((memLp_congr_ae hwg).2 hu)).ae_eq hwv
    rw [htinv]
    refine ENNReal.sub_lt_of_lt_add (hhalf.le.trans hdp) ?_
    rwa [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hp

/-- *Integrability of the gradient gives integrability of the value on bounded Lipschitz domains.*
Let {lean}`Ω` be a bounded Lipschitz domain in a finite-dimensional real inner product space
{lean}`F`, let $`\mu` be an additive Haar measure on {lean}`F` and let $`1 \le p` and $`q < \infty`.
If $`u \in W^{1,p}(\Omega)` has its weak gradient in $`L^q(\Omega)`, then its value lies in
$`L^q(\Omega)`, so that $`u \in W^{1,q}(\Omega)`
({name}`TauCeti.W1p.exists_value_gradient_ae_eq_of_memLp`). -/
theorem W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    {u : W1p mu Ω p} (hu : MemLp (W1p.gradient u) q (mu.restrict (Ω : Set F))) :
    MemLp (W1p.value u) q (mu.restrict (Ω : Set F)) := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- On the zero space every function is constant, and `Ω` has finite measure.
    have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
      isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    rw [show ⇑(W1p.value u) = fun _ => W1p.value u 0 from
      funext fun x => by rw [Subsingleton.elim x 0]]
    exact memLp_const _
  -- The number of steps of the bootstrap.
  have hd0 : (finrank ℝ F : ℝ≥0∞)⁻¹ / 2 ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _), ENNReal.ofNat_ne_top⟩
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hd0 ENNReal.one_ne_top
  refine memLp_value_of_memLp_gradient_of_isLipschitzDomain_aux hq hΩ hb k u ?_ hu
  exact (ENNReal.inv_le_one.2 Fact.out).trans_lt (hk.trans_le le_add_self)

end Intrinsic

end TauCeti

end
