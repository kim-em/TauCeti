/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.MeasureTheory.Function.LpSection.WithDensity
public import TauCeti.Topology.Algebra.Module.LinearPMap.Conj
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the density of the realization of an operator on a vector bundle

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`E` a smooth complex vector bundle over
$`M` with Hermitian fibres, and $`\mu` a finite measure on $`M` with a smooth positive density. Read
the Sobolev spaces $`H^s(M; E)` through chart and frame data whose chart cutoffs add up to $`1`. An
operator $`P : \Gamma(E) \to \Gamma(E)` of order $`m \ge 0` has a realization in $`L^2(E, \mu)` with
domain $`H^m(M; E)` ({name}`TauCeti.sectionChartSobolevRealization`), and when it is self-adjoint
with compact resolvent, spectral powers $`A^{-s}` ({name}`LinearPMap.negPow`). These depend on the
density: an operator that is formally self-adjoint for one density is in general not formally
self-adjoint for another, so in general the same operator $`P` does not have self-adjoint
realizations for both.

This file compares the realizations for two densities $`\nu = |g|^2 \mu` related by a nowhere
vanishing complex smooth function $`g`, that is a unit of the ring of complex smooth functions. Any
two smooth positive densities are so related, with $`g = \sqrt{w}` for the smooth positive ratio
$`w = \nu / \mu` ({name}`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`). Multiplication by
$`g` is a unitary $`U : L^2(E, \nu) \simeq L^2(E, \mu)`
({name}`TauCeti.LpSection.smulWithDensityEquiv`). If $`Q` is the conjugate operator $`g P g^{-1}`,
characterized by $`Q(g u) = g(P(u))` on smooth sections, then:

* $`U` conjugates the realization $`A` of $`P` in $`L^2(E, \nu)` to the realization $`B` of $`Q` in
  $`L^2(E, \mu)`, $`U A U^{-1} = B`, both with domain $`H^m(M; E)`
  ({forward}`TauCeti.sectionChartSobolevRealization_conj_smulWithDensityEquiv`). It follows from a
  general intertwining statement for bounded maps acting on smooth sections as multiplication by a
  smooth function
  ({forward}`TauCeti.intertwines_sectionChartSobolevRealization_of_apply_toLp_eq_smul`).
* So $`B` is self-adjoint, has compact resolvent, is nonnegative and injective when $`A` is
  ({forward}`TauCeti.isSelfAdjoint_sectionChartSobolevRealization_of_eq_withDensity` and the
  following lemmas). For self-adjoint realizations with compact resolvent, $`U` carries the Green
  powers of $`A` to those of $`B`, even with nontrivial kernel, giving $`U A^{-s} = B^{-s} U`
  ({forward}`TauCeti.smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization`). On smooth
  sections, $`A^{-s} u = v` gives $`B^{-s} (g u) = g v`
  ({forward}`TauCeti.toLp_smul_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow`).
* On the Sobolev scale, the extension of $`A^{-s}` to $`H^r(M; E) \to H^{r + s m}(M; E)` is the
  extension of $`B^{-s}` conjugated by the multiplications by $`g` and $`g^{-1}`
  ({forward (full := TauCeti.comp_comp_sectionChartSobolevExtension_smul_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow)}`comp_comp_sectionChartSobolevExtension_smul_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`
  in the namespace TauCeti).

The last point reduces the spectral powers for a density $`\nu` to those of a conjugate operator for
a fixed reference density $`\mu`. Along a family of densities $`\nu_y = |g_y|^2 \mu`, it reduces the
dependence of the powers on the density to the dependence of the operators $`g_y P_y g_y^{-1}` on
$`y`, for which the reference density stays fixed.

The measure $`\nu` enters through its smooth positive density, which $`|g|^2 \mu` has whenever
$`\mu` has ({name}`TauCeti.HasSmoothPositiveDensity.withDensity`).

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} {hm : 0 ≤ m}

/-! ### Multiplication operators intertwine realizations -/

section Intertwines

variable {μ₁ μ₂ : Measure M} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
  (hμ₁ : HasSmoothPositiveDensity (CoordinateSpace n) μ₁)
  (hμ₂ : HasSmoothPositiveDensity (CoordinateSpace n) μ₂)
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
  {Y : LpSection ℂ V E 2 μ₁ →L[ℂ] LpSection ℂ V E 2 μ₂}

include hψ hρψ in
/-- A bounded map $`Y : L^2(E, \mu_1) \to L^2(E, \mu_2)` acting on smooth sections as multiplication
by a smooth function {lean}`f` acts on the image of $`H^s(M; E)`, $`s \ge 0`, as the extension of
the multiplication by {lean}`f`. -/
private theorem comp_sectionChartSobolevToLpSection_eq
    (hY : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Y (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (f • u))
    {s : ℝ} (hs : 0 ≤ s) :
    Y ∘L sectionChartSobolevToLpSection μ₁ he ψ t ρ hρ b hμ₁ hψ hρψ hs =
      sectionChartSobolevToLpSection μ₂ he ψ t ρ hρ b hμ₂ hψ hρψ hs ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (f • LinearMap.id) s s := by
  have hf := smul_mem_sectionClassicalPseudodifferentialOperators
    (id_mem_sectionClassicalPseudodifferentialOperators (V := V) (E := E)) f
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hY,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hf hψ hρψ (by linarith) u,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, LinearMap.smul_apply,
    LinearMap.id_apply]

/-- *Multiplication operators intertwine realizations.* Let $`Y : L^2(E, \mu_1) \to L^2(E, \mu_2)`
be a bounded map, between the $`L^2` spaces of two measures with smooth positive densities, acting
on smooth sections as multiplication by a complex smooth function {lean}`f`. Let {lean}`P` and
{lean}`Q` be classical pseudodifferential operators of order $`m \ge 0` on the smooth sections of
{lean}`E` with $`Q(f u) = f(P(u))`. Then {lean}`Y` intertwines the realizations of {lean}`P` in
$`L^2(E, \mu_1)` and of {lean}`Q` in $`L^2(E, \mu_2)`, both with domain $`H^m(M; E)`: it maps the
domain of the first into that of the second, and $`Y(A(x)) = B(Y(x))` there. -/
theorem intertwines_sectionChartSobolevRealization_of_apply_toLp_eq_smul
    (hY : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Y (ContMDiffSection.toLp 2 μ₁ u) = ContMDiffSection.toLp 2 μ₂ (f • u))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hPQ : ∀ u, Q (f • u) = f • P u) :
    (sectionChartSobolevRealization hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).Intertwines
      (sectionChartSobolevRealization hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm) Y := by
  have hf := smul_mem_sectionClassicalPseudodifferentialOperators
    (id_mem_sectionClassicalPseudodifferentialOperators (V := V) (E := E)) f
  have hm' := comp_sectionChartSobolevToLpSection_eq hμ₁ hμ₂ f hY hm (he := he) (ψ := ψ) (t := t)
    (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ)
  have h0 := comp_sectionChartSobolevToLpSection_eq hμ₁ hμ₂ f hY le_rfl (he := he) (ψ := ψ) (t := t)
    (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ)
  rw [sectionChartSobolevToLpSection_zero, sectionChartSobolevToLpSection_zero] at h0
  -- On `H^m(M; E)`, the extensions of `f P` and of `Q f` agree, since `f P = Q f`.
  have hcomm : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (f • LinearMap.id) 0 0 ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0 =
      sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Q m 0 ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (f • LinearMap.id) m m := by
    rw [sectionChartSobolevExtension_comp_of_mem hP hf hψ hρψ hψ hρψ (by linarith) (by linarith),
      sectionChartSobolevExtension_comp_of_mem hf hQ hψ hρψ hψ hρψ (by linarith) (by linarith)]
    congr 1
    ext u : 1
    simp [hPQ]
  have hmem (x : sectionChartSobolevSpace he ψ t ρ hρ b m) :
      Y (sectionChartSobolevToLpSection μ₁ he ψ t ρ hρ b hμ₁ hψ hρψ hm x) =
        sectionChartSobolevToLpSection μ₂ he ψ t ρ hρ b hμ₂ hψ hρψ hm
          (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (f • LinearMap.id) m m x) :=
    congr($hm' x)
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ₁ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ P hm).1 y.property
    rw [← hx, hmem]
    exact sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ₂ he ψ t ρ hρ
      b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm _
  · obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ₁ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ P hm).1 y.property
    rw [sectionChartSobolevRealization_apply hμ₁ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hx,
      sectionChartSobolevRealization_apply hμ₂ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm
        (x := sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (f • LinearMap.id) m m x)
        (by rw [← hmem, hx])]
    exact congr($h0 _).trans congr(sectionChartSobolevSpaceZeroEquivLpSection μ₂ he ψ t ρ hρ b
      hμ₂ hψ hρψ ($hcomm x))

end Intertwines

/-! ### Change of density -/

variable {μ ν : Measure M} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {hν : HasSmoothPositiveDensity (CoordinateSpace n) ν}
  (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ)
  (hgν : ν = μ.withDensity fun x ↦
    ENNReal.ofReal (‖(g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x‖ ^ 2))
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
  (hPQ : ∀ u, Q ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • u) =
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • P u)
include hgν hP hQ hPQ

/-- The inverse unitary intertwines the realization of {lean}`Q` in $`L^2(E, \mu)` with that of
{lean}`P` in $`L^2(E, \nu)`. -/
private theorem intertwines_sectionChartSobolevRealization_smulWithDensityEquiv_symm :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hm).Intertwines
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)
      ((LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν).symm.toContinuousLinearEquiv :
        LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 ν) := by
  set g' := ((g⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
  -- `P (g⁻¹ u) = g⁻¹ (Q u)`, from `Q (g (g⁻¹ u)) = g (P (g⁻¹ u))`.
  refine intertwines_sectionChartSobolevRealization_of_apply_toLp_eq_smul hμ hν g' (fun u ↦ ?_) hQ
    hP fun u ↦ ?_
  · exact LpSection.smulWithDensityEquiv_symm_toLp g hgν u
  · have h := congrArg (g' • ·) (hPQ (g' • u))
    simp only [g', smul_smul, Units.inv_mul, Units.mul_inv, one_smul] at h
    exact h.symm

/-- *Change of density.* For a unit {lean}`g` of the ring of complex smooth functions and the
density $`\nu = |g|^2 \mu`, let {lean}`P` and {lean}`Q` be classical pseudodifferential operators of
order $`m \ge 0` on the smooth sections of {lean}`E` with $`Q(g u) = g(P(u))`, that is
$`Q = g P g^{-1}`. Then multiplication by {lean}`g`, the unitary
$`U : L^2(E, \nu) \simeq L^2(E, \mu)`, conjugates the realization $`A` of {lean}`P` in
$`L^2(E, \nu)` to the realization $`B` of {lean}`Q` in $`L^2(E, \mu)`: $`U A U^{-1} = B`. -/
theorem sectionChartSobolevRealization_conj_smulWithDensityEquiv :
    (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).conj
        ((LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν :
            LpSection ℂ V E 2 ν ≃L[ℂ] LpSection ℂ V E 2 μ) :
          LpSection ℂ V E 2 ν ≃ₗ[ℂ] LpSection ℂ V E 2 μ) =
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm :=
  (LinearPMap.conj_eq_iff_intertwines _).2
    ⟨intertwines_sectionChartSobolevRealization_of_apply_toLp_eq_smul hν hμ _
      (LpSection.smulWithDensityEquiv_toLp g hgν) hP hQ hPQ,
    intertwines_sectionChartSobolevRealization_smulWithDensityEquiv_symm g hgν hP hQ hPQ⟩

/-! ### Transport of self-adjointness, positivity and the spectral powers -/

/-- Under a change of density, the realization of $`Q = g P g^{-1}` in $`L^2(E, \mu)` is
self-adjoint when the realization of {lean}`P` in $`L^2(E, |g|^2 \mu)` is. -/
theorem isSelfAdjoint_sectionChartSobolevRealization_of_eq_withDensity
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)) :
    IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm) := by
  rw [← sectionChartSobolevRealization_conj_smulWithDensityEquiv g hgν hP hQ hPQ (hν := hν)]
  exact hA.conj _

/-- Under a change of density, the realization of $`Q = g P g^{-1}` in $`L^2(E, \mu)` has compact
resolvent when the realization of {lean}`P` in $`L^2(E, |g|^2 \mu)` has. -/
theorem hasCompactResolvent_sectionChartSobolevRealization_of_eq_withDensity
    (h : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hm).HasCompactResolvent := by
  rw [← sectionChartSobolevRealization_conj_smulWithDensityEquiv g hgν hP hQ hPQ (hν := hν)]
  exact (LinearPMap.hasCompactResolvent_conj_iff _).2 h

/-- Under a change of density, the realization of $`Q = g P g^{-1}` in $`L^2(E, \mu)` is injective
when the realization of {lean}`P` in $`L^2(E, |g|^2 \mu)` is. -/
theorem ker_sectionChartSobolevRealization_eq_bot_of_eq_withDensity
    (hker : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm).ker = ⊥ := by
  rw [← sectionChartSobolevRealization_conj_smulWithDensityEquiv g hgν hP hQ hPQ (hν := hν)]
  exact LinearPMap.ker_conj_eq_bot_iff.2 hker

/-- Under a change of density, the realization of $`Q = g P g^{-1}` in $`L^2(E, \mu)` has
nonnegative quadratic form when the realization of {lean}`P` in $`L^2(E, |g|^2 \mu)` has, since $`U`
is unitary. -/
theorem re_inner_sectionChartSobolevRealization_nonneg_of_eq_withDensity
    (hpos : ∀ u : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).domain, 0 ≤ RCLike.re ⟪(sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ
        hρ b hψ hρψ P hm) u, (u : LpSection ℂ V E 2 ν)⟫_ℂ)
    (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hm).domain) :
    0 ≤ RCLike.re ⟪(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hm) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ := by
  revert u
  rw [← sectionChartSobolevRealization_conj_smulWithDensityEquiv g hgν hP hQ hPQ (hν := hν)]
  exact LinearPMap.re_inner_conj_nonneg _ hpos

variable {hA : IsSelfAdjoint
    (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm)}
  {h : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent}
  {hB : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm)}
  {h' : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hm).HasCompactResolvent}

/-- *The spectral powers under a change of density.* For a unit {lean}`g` of the ring of complex
smooth functions and the density $`\nu = |g|^2 \mu`, let {lean}`P` and $`Q = g P g^{-1}` be
classical pseudodifferential operators of order $`m \ge 0`. Suppose their realizations $`A` in
$`L^2(E, \nu)` and $`B` in $`L^2(E, \mu)` are self-adjoint with compact resolvent. The hypotheses on
$`B` follow from those on $`A` by
{name}`TauCeti.isSelfAdjoint_sectionChartSobolevRealization_of_eq_withDensity` and
{name}`TauCeti.hasCompactResolvent_sectionChartSobolevRealization_of_eq_withDensity`; they are
arguments of the statement because $`B^{-s}` depends on them. Then multiplication by {lean}`g`, the
unitary $`U : L^2(E, \nu) \simeq L^2(E, \mu)`, carries the spectral powers of $`A` to those of $`B`:
$`U A^{-s} = B^{-s} U` for every real $`s \ge 0`. Unitary conjugation preserves nonnegativity, so
either both Green operators are nonnegative or both Green powers vanish by convention. -/
theorem smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization (s : ℝ≥0) :
    ((LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν).toContinuousLinearEquiv :
        LpSection ℂ V E 2 ν →L[ℂ] LpSection ℂ V E 2 μ) ∘L
        (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).negPow hA h s =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
          hm).negPow hB h' s ∘L
        ((LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν).toContinuousLinearEquiv :
          LpSection ℂ V E 2 ν →L[ℂ] LpSection ℂ V E 2 μ) := by
  refine (intertwines_sectionChartSobolevRealization_of_apply_toLp_eq_smul hν hμ _
    (LpSection.smulWithDensityEquiv_toLp g hgν) hP hQ hPQ).comp_negPow ?_ s
  rw [LinearPMap.greenOperator_nonneg_iff, LinearPMap.greenOperator_nonneg_iff]
  refine ⟨re_inner_sectionChartSobolevRealization_nonneg_of_eq_withDensity g hgν hP hQ hPQ,
    fun hpos ↦ ?_⟩
  rw [LinearPMap.conj_eq_iff_eq_conj_symm.mp
    (sectionChartSobolevRealization_conj_smulWithDensityEquiv g hgν hP hQ hPQ
      (hν := hν) (hμ := hμ))]
  exact LinearPMap.re_inner_conj_nonneg
    (LpSection.smulWithDensityEquiv (F := V) (E := E) g hgν).symm hpos

/-- *The spectral powers under a change of density, on smooth sections.* In the setting of
{name}`TauCeti.smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization`, if smooth sections
{lean}`u` and {lean}`v` satisfy $`A^{-s} u = v` in $`L^2(E, \nu)`, then $`B^{-s} (g u) = g v` in
$`L^2(E, \mu)`. -/
theorem toLp_smul_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow (s : ℝ≥0)
    {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ContMDiffSection.toLp 2 ν v =
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s (ContMDiffSection.toLp 2 ν u)) :
    ContMDiffSection.toLp 2 μ ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • v) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hm).negPow hB h' s
        (ContMDiffSection.toLp 2 μ ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • u)) := by
  have := congr($(smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization g hgν hP hQ hPQ
    (hA := hA) (h := h) (hB := hB) (h' := h') s) (ContMDiffSection.toLp 2 ν u))
  simpa [← huv] using this

/-- *The powers on the Sobolev scale under a change of density.* In the setting of
{name}`TauCeti.smulWithDensityEquiv_comp_negPow_sectionChartSobolevRealization`, let
$`L : H^r(M; E) \to H^{r + s m}(M; E)` extend the power $`B^{-s}` of the realization of
$`Q = g P g^{-1}` in $`L^2(E, \mu)` from smooth sections. Then the conjugate of {lean}`L` by the
extensions of the multiplications by {lean}`g` and $`g^{-1}` extends the power $`A^{-s}` of the
realization of {lean}`P` in $`L^2(E, |g|^2 \mu)`: if smooth sections {lean}`u` and {lean}`v` satisfy
$`A^{-s} u = v`, then $`g^{-1} L(g u) = v`. Such extensions {lean}`L` exist and are unique when
{lean}`Q` is moreover elliptic, $`m > 0`, and $`B` is nonnegative and injective
({name (full := TauCeti.IsSectionClassicalElliptic.existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow)}`existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`, applied to {lean}`Q` and the density
{lean}`μ`). -/
theorem comp_comp_sectionChartSobolevExtension_smul_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (s : ℝ≥0) (r : ℝ)
    (L : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
            hm).negPow hB h' s (ContMDiffSection.toLp 2 μ u) →
        L (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v)
    {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ContMDiffSection.toLp 2 ν v =
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s (ContMDiffSection.toLp 2 ν u)) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
        (((g⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id) (r + s * m) (r + s * m) ∘L
      L ∘L sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
        ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id) r r)
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v := by
  have hid := id_mem_sectionClassicalPseudodifferentialOperators (V := V) (E := E)
    (n := n) (M := M)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (smul_mem_sectionClassicalPseudodifferentialOperators hid _) hψ hρψ (by linarith) u,
    LinearMap.smul_apply, LinearMap.id_apply,
    hL _ _ (toLp_smul_eq_negPow_sectionChartSobolevRealization_of_toLp_eq_negPow g hgν hP hQ hPQ
      s huv),
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (smul_mem_sectionClassicalPseudodifferentialOperators hid _) hψ hρψ (by linarith),
    LinearMap.smul_apply, LinearMap.id_apply, smul_smul, Units.inv_mul, one_smul]

end TauCeti
