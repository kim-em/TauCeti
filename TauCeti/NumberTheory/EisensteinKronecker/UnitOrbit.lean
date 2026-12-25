/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
import TauCeti.Algebra.Module.Torsion.Free.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.Topology.Algebra.InfiniteSum.SubgroupOrbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Eisenstein series over unit orbits

Let $`K` be a number field, $`\Lambda \subseteq K` an $`\mathcal{O} K`-submodule (fractional, i.e. a
lattice, in the convergence results), $`t \in K` and $`\Gamma \le (\mathcal{O} K)^x` a group of
units of $`\mathcal{O} K`. Units preserve $`\Lambda`, so $`\Gamma` acts on the nonzero elements of
the set $`\Lambda + \Gamma t`. For an algebraic infinity type $`\mu` of $`K`, with monomial
$`\lambda \mapsto \lambda^{\mu} = \prod_{\sigma} \sigma(\lambda)^{\mu(\sigma)}`, the *Eisenstein
series over unit orbits* is

$`E^{\mu}(t, s; \Lambda, \Gamma) = \sum'_{\lambda \in \Gamma \backslash (\Lambda + \Gamma t),\ \lambda \ne 0} \lambda^{\mu} / |N(\lambda)|^{s}`,

a sum over one representative of each $`\Gamma`-orbit. When $`\mu` is trivial on $`\Gamma` the
summand is constant on $`\Gamma`-orbits, because units have norm $`\pm 1`, so the series does not
depend on the representatives. When $`K` is totally imaginary of degree $`2d` and
$`\mu = \beta - \alpha` is critical for a CM type $`\Sigma`, with $`\alpha \ge 1` on $`\Sigma` and
$`\beta \ge 0` on its complement, the monomial is
$`\lambda^{\mu} = \operatorname{conj}(\lambda)^{\beta} / \lambda^{\alpha}`
({name (scope := "TauCeti.NumberTheory.NumberField.Global.InfinityType.Critical")}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.IsCriticalFor.coe_embeddingCharacter_apply`)
and $`|N(\lambda)| = \prod_{\sigma \in \Sigma} |\sigma(\lambda)|^{2}`, so this is Kings and Sprang's
series
$`E^{(\beta, \alpha)}(t, s; \Lambda, \Gamma) = \sum' \operatorname{conj}(\lambda)^{\beta} / (\lambda^{\alpha} N(\lambda)^{s})`.
Kings and Sprang write the partial Hecke $`L`-functions of critical algebraic Hecke characters as
such series, with $`t = 1` and $`\Gamma` the units congruent to $`1` modulo the conductor (Lemma
4.2); that identification is not made here.

## Main definitions

* {forward}`TauCeti.EisensteinKronecker.unitOrbitTerm` μ s λ: the summand
  $`\lambda^{\mu} |N(\lambda)|^{-s}` at a nonzero $`\lambda`.
* {forward}`TauCeti.EisensteinKronecker.unitOrbitSupport` Γ Λ t: the nonzero elements of
  $`\Lambda + \Gamma t`.
* {forward}`TauCeti.EisensteinKronecker.unitOrbitSeries` μ Γ Λ t s: the sum of the summand over one
  representative of each $`\Gamma`-orbit of nonzero elements of $`\Lambda + \Gamma t`.

## Main results

* {forward}`TauCeti.EisensteinKronecker.unitOrbitTerm_smul`: a unit $`u` multiplies the summand by
  $`u^{\mu}`.
* {forward}`TauCeti.EisensteinKronecker.unitOrbitSeries_eq_tsum`: for $`\mu` trivial on $`\Gamma`,
  the series is the sum over any choice of orbit representatives.
* {forward}`TauCeti.EisensteinKronecker.summable_norm_indicator_unitOrbitTerm`: if $`\Gamma` has
  finite index, $`\Lambda` is fractional and $`\mu` has constant conjugate sum $`w`, the series
  converges absolutely for $`\operatorname{Re} s > 1 + w / 2`.
* {forward}`TauCeti.EisensteinKronecker.unitOrbitSeries_add_of_mem`,
  {forward}`TauCeti.EisensteinKronecker.unitOrbitSeries_smul_of_mem`: the series depends only on the
  $`\Gamma`-orbit of $`t` modulo $`\Lambda`.
* {forward}`TauCeti.EisensteinKronecker.unitOrbitSeries_map_mulLeft`: homothety,
  $`E^{\mu}(c t, s; c \Lambda, \Gamma) = c^{\mu} |N(c)|^{-s} E^{\mu}(t, s; \Lambda, \Gamma)`.
* {forward}`TauCeti.EisensteinKronecker.sum_unitOrbitSeries_of_le`: change of unit group. If the
  $`t'_i` represent the $`\Gamma'`-orbits of $`\Gamma t` modulo $`\Lambda`, then
  $`\sum_i E^{\mu}(t'_i, s; \Lambda, \Gamma') = [\Gamma : \Gamma'] E^{\mu}(t, s; \Lambda, \Gamma)`.
* {forward}`TauCeti.EisensteinKronecker.unitOrbitSeries_of_le`: if $`\Gamma` fixes $`t` modulo
  $`\Lambda`, then
  $`E^{\mu}(t, s; \Lambda, \Gamma') = [\Gamma : \Gamma'] E^{\mu}(t, s; \Lambda, \Gamma)`.

## Implementation notes

The nonzero elements of $`K` are the units $`K^x`, on which $`(\mathcal{O} K)^x` acts freely by
multiplication; every unit group $`\Gamma` acts through this action, and the series sums the
indicator of $`\Lambda + \Gamma t` over the $`\Gamma`-orbits of $`K^x`. Absolute convergence reduces
to the convergence of $`\sum_I N(I)^{-\sigma}` over the nonzero ideals for $`\sigma > 1`
({name}`TauCeti.summable_absNorm_rpow_ideal_iff`): after clearing a denominator $`d`, the orbit of
the full unit group through $`\lambda` is determined by the ideal $`(d \lambda)`
({name}`TauCeti.summable_indicator_isInteger_abs_norm_rpow_of_one_lt`), and each orbit of the full
unit group is the union of $`[\mathcal{O}^x : \Gamma]` orbits of $`\Gamma`
({name}`TauCeti.MulAction.hasSum_orbitRelQuotient_of_le`).

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, Definition 3.24 and Lemma 3.25.
-/

public section

noncomputable section

open NumberField NumberField.ComplexEmbedding TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.EisensteinKronecker

variable {K : Type*} [Field K]

/-! ### The support -/

/-- The nonzero elements of $`\Lambda + \Gamma t \subseteq K`, the points summed over by the
Eisenstein series over unit orbits. -/
def unitOrbitSupport (Γ : Subgroup (𝓞 K)ˣ) (Λ : Submodule (𝓞 K) K) (t : K) : Set Kˣ :=
  {x | ∃ γ ∈ Γ, (x : K) - γ • t ∈ Λ}

variable {Γ : Subgroup (𝓞 K)ˣ} {Λ : Submodule (𝓞 K) K} {t : K}

@[simp]
theorem mem_unitOrbitSupport {x : Kˣ} :
    x ∈ unitOrbitSupport Γ Λ t ↔ ∃ γ ∈ Γ, (x : K) - γ • t ∈ Λ :=
  Iff.rfl

/-- For $`t \in \Lambda`, the support is the set of nonzero elements of {lean}`Λ`. -/
theorem unitOrbitSupport_of_mem (ht : t ∈ Λ) :
    unitOrbitSupport Γ Λ t = {x : Kˣ | (x : K) ∈ Λ} := by
  ext x
  refine ⟨fun ⟨γ, _, hγ⟩ ↦ ?_, fun hx ↦ ⟨1, Γ.one_mem, by simpa using Λ.sub_mem hx ht⟩⟩
  simpa using Λ.add_mem hγ (Λ.smul_of_tower_mem γ ht)

/-- The support is stable under {lean}`Γ`. -/
theorem smul_mem_unitOrbitSupport_iff {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) {x : Kˣ} :
    γ • x ∈ unitOrbitSupport Γ Λ t ↔ x ∈ unitOrbitSupport Γ Λ t := by
  have key {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) {x : Kˣ} (hx : x ∈ unitOrbitSupport Γ Λ t) :
      γ • x ∈ unitOrbitSupport Γ Λ t := by
    obtain ⟨γ', hγ', h⟩ := hx
    refine ⟨γ * γ', Γ.mul_mem hγ hγ', ?_⟩
    simpa [mul_smul, smul_sub, Units.smul_def] using Λ.smul_of_tower_mem γ h
  exact ⟨fun h ↦ by simpa using key (Γ.inv_mem hγ) h, key hγ⟩

/-- Translating {lean}`t` by an element of {lean}`Λ` does not change the support. -/
theorem unitOrbitSupport_add_of_mem {l : K} (hl : l ∈ Λ) :
    unitOrbitSupport Γ Λ (t + l) = unitOrbitSupport Γ Λ t := by
  ext x
  simp only [mem_unitOrbitSupport]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
  rw [smul_add, ← sub_sub]
  exact Λ.sub_mem_iff_left (Λ.smul_of_tower_mem γ hl)

/-- Moving {lean}`t` within its {lean}`Γ`-orbit does not change the support. -/
theorem unitOrbitSupport_smul_of_mem {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) :
    unitOrbitSupport Γ Λ (γ • t) = unitOrbitSupport Γ Λ t := by
  ext x
  refine ⟨fun ⟨γ', hγ', h⟩ ↦ ⟨γ' * γ, Γ.mul_mem hγ' hγ, by rwa [mul_smul]⟩,
    fun ⟨γ', hγ', h⟩ ↦ ⟨γ' * γ⁻¹, Γ.mul_mem hγ' (Γ.inv_mem hγ), by simpa [mul_smul] using h⟩⟩

variable [NumberField K]

/-! ### The summand -/

/-- The summand $`\lambda^{\mu} |N(\lambda)|^{-s}` of the Eisenstein series over unit orbits at a
nonzero $`\lambda \in K`, where $`\lambda^{\mu} = \prod_{\sigma} \sigma(\lambda)^{\mu(\sigma)}` is
the monomial of the algebraic infinity type {lean}`μ`.
-/
def unitOrbitTerm (μ : AlgebraicInfinityType K) (s : ℂ) (x : Kˣ) : ℂ :=
  μ.embeddingCharacter x * ((|(Algebra.norm ℚ (x : K) : ℝ)| : ℝ) : ℂ) ^ (-s)

theorem unitOrbitTerm_def (μ : AlgebraicInfinityType K) (s : ℂ) (x : Kˣ) :
    unitOrbitTerm μ s x =
      μ.embeddingCharacter x * ((|(Algebra.norm ℚ (x : K) : ℝ)| : ℝ) : ℂ) ^ (-s) :=
  (rfl)

/-- *The summand under units.* Multiplying $`\lambda` by a unit {lean}`u` multiplies the summand by
$`u^{\mu}`, since $`|N(u)| = 1`. -/
theorem unitOrbitTerm_smul (μ : AlgebraicInfinityType K) (s : ℂ) (u : (𝓞 K)ˣ) (x : Kˣ) :
    unitOrbitTerm μ s (u • x) =
      μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) *
        unitOrbitTerm μ s x := by
  have hux : u • x = Units.map (algebraMap (𝓞 K) K).toMonoidHom u * x :=
    Units.ext (by simp [Units.smul_def, Algebra.smul_def])
  rw [unitOrbitTerm, unitOrbitTerm, Units.abs_norm_val_smul, hux, map_mul, Units.val_mul,
    mul_assoc]

/-- If {lean}`μ` is trivial on {lean}`Γ`, the summand is constant on {lean}`Γ`-orbits. -/
theorem unitOrbitTerm_smul_of_le_ker {μ : AlgebraicInfinityType K} {Γ : Subgroup (𝓞 K)ˣ}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) (x : Kˣ) :
    unitOrbitTerm μ s (γ • x) = unitOrbitTerm μ s x := by
  have h1 : μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom γ) = 1 :=
    (MonoidHom.comp_apply _ _ γ).symm.trans (MonoidHom.mem_ker.mp (hμ hγ))
  rw [unitOrbitTerm_smul, h1, Units.val_one, one_mul]

/-- *The absolute value of the summand.* If {lean}`μ` has constant conjugate sum {lean}`w`, the
summand at $`\lambda` has absolute value $`|N(\lambda)|^{w / 2 - \operatorname{Re} s}`. -/
theorem norm_unitOrbitTerm {μ : AlgebraicInfinityType K} {w : ℤ}
    (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w) (s : ℂ) (x : Kˣ) :
    ‖unitOrbitTerm μ s x‖ = |(Algebra.norm ℚ (x : K) : ℝ)| ^ ((w : ℝ) / 2 - s.re) := by
  have hN : 0 < |(Algebra.norm ℚ (x : K) : ℝ)| := abs_pos.mpr (by simp)
  rw [unitOrbitTerm, norm_mul,
    AlgebraicInfinityType.norm_embeddingCharacter_of_forall_add_apply_conjugate_eq μ hw,
    Complex.norm_cpow_eq_rpow_re_of_pos hN, Complex.neg_re, ← Real.rpow_add hN, sub_eq_add_neg]

/-- If {lean}`μ` is trivial on {lean}`Γ`, the summand restricted to the support is constant on
{lean}`Γ`-orbits. -/
theorem indicator_unitOrbitTerm_smul {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) {γ : (𝓞 K)ˣ} (hγ : γ ∈ Γ) (x : Kˣ) :
    (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) (γ • x) =
      (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) x := by
  classical
  simp only [Set.indicator_apply, smul_mem_unitOrbitSupport_iff hγ,
    unitOrbitTerm_smul_of_le_ker hμ s hγ]

/-! ### The series -/

/-- The *Eisenstein series over unit orbits* $`E^{\mu}(t, s; \Lambda, \Gamma)`: the sum of
$`\lambda^{\mu} |N(\lambda)|^{-s}` over one representative $`\lambda` of each {lean}`Γ`-orbit of
nonzero elements of $`\Lambda + \Gamma t`. The representatives are the chosen {name}`Quotient.out`;
when {lean}`μ` is trivial on {lean}`Γ` the value does not depend on that choice
({forward}`TauCeti.EisensteinKronecker.unitOrbitSeries_eq_tsum`). As a {name}`tsum`, it is the
series' value only where the series converges
({forward}`TauCeti.EisensteinKronecker.summable_norm_indicator_unitOrbitTerm`). -/
def unitOrbitSeries (μ : AlgebraicInfinityType K) (Γ : Subgroup (𝓞 K)ˣ) (Λ : Submodule (𝓞 K) K)
    (t : K) (s : ℂ) : ℂ :=
  ∑' q : MulAction.orbitRel.Quotient Γ Kˣ,
    (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out

theorem unitOrbitSeries_def (μ : AlgebraicInfinityType K) (s : ℂ) :
    unitOrbitSeries μ Γ Λ t s = ∑' q : MulAction.orbitRel.Quotient Γ Kˣ,
      (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out :=
  (rfl)

/-- If {lean}`μ` is trivial on {lean}`Γ`, any point of a {lean}`Γ`-orbit may replace the chosen
representative. -/
theorem indicator_unitOrbitTerm_out_eq {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) {q : MulAction.orbitRel.Quotient Γ Kˣ} {x : Kˣ} (hx : Quotient.mk'' x = q) :
    (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out =
      (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) x := by
  obtain ⟨γ, rfl⟩ := TauCeti.MulAction.exists_smul_out_eq hx
  exact (indicator_unitOrbitTerm_smul hμ s γ.property _).symm

/-- *Independence of the representatives.* If {lean}`μ` is trivial on {lean}`Γ`, the series is the
sum of $`\lambda^{\mu} |N(\lambda)|^{-s}` over any choice of representatives of the
{lean}`Γ`-orbits. -/
theorem unitOrbitSeries_eq_tsum {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) (r : MulAction.orbitRel.Quotient Γ Kˣ → Kˣ) (hr : ∀ q, Quotient.mk'' (r q) = q) :
    unitOrbitSeries μ Γ Λ t s =
      ∑' q, (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) (r q) :=
  tsum_congr fun q ↦ indicator_unitOrbitTerm_out_eq hμ s (hr q)

/-- *Changing the representative of {lean}`t` modulo {lean}`Λ`.* -/
theorem unitOrbitSeries_add_of_mem (μ : AlgebraicInfinityType K) (s : ℂ) {l : K} (hl : l ∈ Λ) :
    unitOrbitSeries μ Γ Λ (t + l) s = unitOrbitSeries μ Γ Λ t s := by
  rw [unitOrbitSeries, unitOrbitSupport_add_of_mem hl, unitOrbitSeries]

/-- *Changing the representative of {lean}`t` within its {lean}`Γ`-orbit.* -/
theorem unitOrbitSeries_smul_of_mem (μ : AlgebraicInfinityType K) (s : ℂ) {γ : (𝓞 K)ˣ}
    (hγ : γ ∈ Γ) : unitOrbitSeries μ Γ Λ (γ • t) s = unitOrbitSeries μ Γ Λ t s := by
  rw [unitOrbitSeries, unitOrbitSupport_smul_of_mem hγ, unitOrbitSeries]

/-! ### Absolute convergence -/

/-- A common denominator for $`\Lambda + \Gamma t`: for fractional {lean}`Λ` there is a nonzero
$`d \in \mathcal{O} K` with $`d \lambda` integral for every $`\lambda \in \Lambda + \Gamma t`. -/
private theorem exists_isInteger_mul_of_mem_unitOrbitSupport (hΛ : IsFractional (𝓞 K)⁰ Λ) :
    ∃ d : 𝓞 K, d ≠ 0 ∧
      ∀ x ∈ unitOrbitSupport Γ Λ t, IsLocalization.IsInteger (𝓞 K) ((d : K) * x) := by
  obtain ⟨a, ha, hΛa⟩ := hΛ
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.surj (𝓞 K)⁰ t
  refine ⟨a * c, mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero c.property),
    fun x ⟨γ, _, hx⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := hΛa _ hx
  refine ⟨c * r + a * γ * b, ?_⟩
  simp only [Algebra.smul_def, Units.smul_def] at hr hbc
  simp only [map_add, map_mul, hr, ← hbc]
  ring

/-- *Absolute convergence.* Let {lean}`Γ` have finite index in the units, {lean}`Λ` be fractional
and {lean}`μ` have constant conjugate sum
$`\mu(\sigma) + \mu(\operatorname{conj} \circ \sigma) = w`. Then the Eisenstein series over unit
orbits converges absolutely for $`\operatorname{Re} s > 1 + w / 2`. -/
theorem summable_norm_indicator_unitOrbitTerm [Γ.FiniteIndex] (hΛ : IsFractional (𝓞 K)⁰ Λ)
    {μ : AlgebraicInfinityType K} {w : ℤ} (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w)
    {s : ℂ} (hs : 1 + (w : ℝ) / 2 < s.re) :
    Summable fun q : MulAction.orbitRel.Quotient Γ Kˣ ↦
      ‖(unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out‖ := by
  obtain ⟨d, hd, hdS⟩ := exists_isInteger_mul_of_mem_unitOrbitSupport (Γ := Γ) (t := t) hΛ
  set σ := s.re - (w : ℝ) / 2
  have hσ : 1 < σ := by simp only [σ]; linarith
  set B := {x : Kˣ | IsLocalization.IsInteger (𝓞 K) ((d : K) * x)}
  set g : Kˣ → ℝ := B.indicator fun x ↦ |(Algebra.norm ℚ (x : K) : ℝ)| ^ (-σ)
  -- `g` is invariant under all units, since `B` is and `|N(u)| = 1`.
  have hg (u : (𝓞 K)ˣ) (x : Kˣ) : g (u • x) = g x := by
    have hB : u • x ∈ B ↔ x ∈ B := by
      simp only [B, Set.mem_ofPred_eq, Units.val_smul, mul_smul_comm]
      exact ⟨fun h ↦ by
        simpa [← Units.smul_def] using
          IsLocalization.isInteger_smul (a := ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) h,
        fun h ↦ IsLocalization.isInteger_smul h⟩
    classical
    simp only [g, Set.indicator_apply, hB, Units.abs_norm_val_smul]
  have : Γ.IsFiniteRelIndex ⊤ :=
    ⟨by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero⟩
  have hgΓ : Summable fun q : MulAction.orbitRel.Quotient Γ Kˣ ↦ g q.out :=
    (TauCeti.MulAction.hasSum_orbitRelQuotient_of_le le_top (fun u _ x ↦ hg u x)
      ((summable_indicator_isInteger_abs_norm_rpow_of_one_lt hd hσ).congr fun ω ↦
        (Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)).symm)).summable
  refine hgΓ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ ?_
  simp only [g]
  by_cases hq : q.out ∈ unitOrbitSupport Γ Λ t
  · rw [Set.indicator_of_mem hq, norm_unitOrbitTerm hw,
      Set.indicator_of_mem (by simpa [B] using hdS _ hq)]
    simp only [σ, neg_sub]
    exact le_rfl
  · rw [Set.indicator_of_notMem hq, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _

/-! ### Homothety -/

/-- *Homothety.* For $`c \in K^x` and {lean}`μ` trivial on {lean}`Γ`,
$`E^{\mu}(c t, s; c \Lambda, \Gamma) = c^{\mu} |N(c)|^{-s} E^{\mu}(t, s; \Lambda, \Gamma)`. -/
theorem unitOrbitSeries_map_mulLeft {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (s : ℂ) (c : Kˣ) :
    unitOrbitSeries μ Γ (Λ.map (LinearMap.mulLeft (𝓞 K) (c : K))) ((c : K) * t) s =
      μ.embeddingCharacter c * ((|(Algebra.norm ℚ (c : K) : ℝ)| : ℝ) : ℂ) ^ (-s) *
        unitOrbitSeries μ Γ Λ t s := by
  set Λ' := Λ.map (LinearMap.mulLeft (𝓞 K) (c : K))
  -- Multiplication by `c` commutes with the units, so it permutes the `Γ`-orbits.
  have he (γ : Γ) (x : Kˣ) : Equiv.mulLeft c (γ • x) = MulEquiv.refl Γ γ • Equiv.mulLeft c x :=
    Units.ext (by simp [Subgroup.smul_def, Units.smul_def, Algebra.smul_def, mul_left_comm])
  set E := TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl Γ) (Equiv.mulLeft c) he
  have hmem (x : Kˣ) :
      c * x ∈ unitOrbitSupport Γ Λ' ((c : K) * t) ↔ x ∈ unitOrbitSupport Γ Λ t := by
    refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
    have : ((c * x : Kˣ) : K) - γ • ((c : K) * t) = (c : K) * ((x : K) - γ • t) := by
      simp only [Units.val_mul, Units.smul_def, Algebra.smul_def]
      ring
    rw [this, Submodule.mem_map]
    refine ⟨fun ⟨z, hz, hcz⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
    rwa [← mul_left_cancel₀ c.ne_zero hcz]
  have hterm (x : Kˣ) : unitOrbitTerm μ s (c * x) =
      μ.embeddingCharacter c * ((|(Algebra.norm ℚ (c : K) : ℝ)| : ℝ) : ℂ) ^ (-s) *
        unitOrbitTerm μ s x := by
    simp only [unitOrbitTerm, map_mul, Units.val_mul, Rat.cast_mul, abs_mul, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (abs_nonneg _)]
    ring
  rw [unitOrbitSeries, ← E.tsum_eq, unitOrbitSeries, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hEq : Quotient.mk'' (c * q.out) = E q := by
    conv_rhs => rw [← Quotient.out_eq' q]
    rw [TauCeti.MulAction.orbitRelQuotientCongr_mk, Equiv.coe_mulLeft]
  rw [indicator_unitOrbitTerm_out_eq hμ s hEq]
  by_cases hq : q.out ∈ unitOrbitSupport Γ Λ t
  · rw [Set.indicator_of_mem ((hmem _).mpr hq), Set.indicator_of_mem hq, hterm]
  · rw [Set.indicator_of_notMem (fun h ↦ hq ((hmem _).mp h)), Set.indicator_of_notMem hq,
      mul_zero]

/-! ### Change of unit group -/

/-- *Change of unit group.* Let $`\Gamma' \le \Gamma` with {lean}`Γ` of finite index and
$`[\Gamma : \Gamma']` finite, and let $`t'_i` represent the {lean}`Γ'`-orbits of $`\Gamma t` modulo
{lean}`Λ`: each $`t'_i` lies in $`\Gamma t + \Lambda`, every point of $`\Gamma t` is congruent
modulo {lean}`Λ` to a point of some $`\Gamma' t'_i`, and distinct $`t'_i` lie in distinct
{lean}`Γ'`-orbits modulo {lean}`Λ`. If {lean}`μ` is trivial on {lean}`Γ`, then in the half-plane of
absolute convergence
$`\sum_i E^{\mu}(t'_i, s; \Lambda, \Gamma') = [\Gamma : \Gamma'] E^{\mu}(t, s; \Lambda, \Gamma)`. -/
theorem sum_unitOrbitSeries_of_le {Γ' : Subgroup (𝓞 K)ˣ} (hΓ' : Γ' ≤ Γ) [Γ.FiniteIndex]
    [Γ'.IsFiniteRelIndex Γ] {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (hΛ : IsFractional (𝓞 K)⁰ Λ) {w : ℤ} (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w)
    {s : ℂ} (hs : 1 + (w : ℝ) / 2 < s.re) {ι : Type*} [Fintype ι] (t' : ι → K)
    (h₁ : ∀ i, ∃ γ ∈ Γ, t' i - γ • t ∈ Λ)
    (h₂ : ∀ γ ∈ Γ, ∃ i, ∃ γ' ∈ Γ', γ • t - γ' • t' i ∈ Λ)
    (h₃ : ∀ i j, ∀ γ' ∈ Γ', t' i - γ' • t' j ∈ Λ → i = j) :
    ∑ i, unitOrbitSeries μ Γ' Λ (t' i) s = Γ'.relIndex Γ * unitOrbitSeries μ Γ Λ t s := by
  have : Γ'.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index hΓ']
    exact mul_ne_zero Subgroup.relIndex_ne_zero Subgroup.index_ne_zero⟩
  -- The support of `t` is the disjoint union of the supports of the `t'_i`.
  have hsub (i : ι) : unitOrbitSupport Γ' Λ (t' i) ⊆ unitOrbitSupport Γ Λ t := by
    rintro x ⟨γ', hγ', hx⟩
    obtain ⟨γ, hγ, hi⟩ := h₁ i
    refine ⟨γ' * γ, Γ.mul_mem (hΓ' hγ') hγ, ?_⟩
    simpa [mul_smul, smul_sub] using Λ.add_mem hx (Λ.smul_of_tower_mem γ' hi)
  have hcover (x : Kˣ) (hx : x ∈ unitOrbitSupport Γ Λ t) :
      ∃ i, x ∈ unitOrbitSupport Γ' Λ (t' i) := by
    obtain ⟨γ, hγ, hx⟩ := hx
    obtain ⟨i, γ', hγ', hi⟩ := h₂ γ hγ
    exact ⟨i, γ', hγ', by simpa using Λ.add_mem hx hi⟩
  have hdisj (x : Kˣ) {i j : ι} (hi : x ∈ unitOrbitSupport Γ' Λ (t' i))
      (hj : x ∈ unitOrbitSupport Γ' Λ (t' j)) : i = j := by
    obtain ⟨γ₁, hγ₁, h₁'⟩ := hi
    obtain ⟨γ₂, hγ₂, h₂'⟩ := hj
    refine h₃ i j (γ₁⁻¹ * γ₂) (Γ'.mul_mem (Γ'.inv_mem hγ₁) hγ₂) ?_
    have := Λ.smul_of_tower_mem γ₁⁻¹ (Λ.sub_mem h₂' h₁')
    simpa [mul_smul, smul_sub] using this
  have hpoint (q : MulAction.orbitRel.Quotient Γ' Kˣ) :
      ∑ i, (unitOrbitSupport Γ' Λ (t' i)).indicator (unitOrbitTerm μ s) q.out =
        (unitOrbitSupport Γ Λ t).indicator (unitOrbitTerm μ s) q.out := by
    by_cases hq : q.out ∈ unitOrbitSupport Γ Λ t
    · obtain ⟨i, hi⟩ := hcover _ hq
      rw [Finset.sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem
        (fun hj ↦ hji (hdisj _ hj hi)) _) (by simp), Set.indicator_of_mem hi,
        Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun h ↦ hq (hsub i h)) _
  rw [Finset.sum_congr rfl fun i _ ↦ unitOrbitSeries_def (Γ := Γ') (t := t' i) μ s,
    ← Summable.tsum_finsetSum fun i _ ↦ (summable_norm_indicator_unitOrbitTerm hΛ hw hs).of_norm,
    tsum_congr hpoint, unitOrbitSeries, ← nsmul_eq_mul]
  exact (TauCeti.MulAction.hasSum_orbitRelQuotient_of_le hΓ'
    (fun γ hγ x ↦ indicator_unitOrbitTerm_smul hμ s hγ x)
    (summable_norm_indicator_unitOrbitTerm hΛ hw hs)).tsum_eq

/-- *Change of unit group when {lean}`Γ` fixes {lean}`t` modulo {lean}`Λ`.* If $`\gamma t \equiv t`
modulo {lean}`Λ` for every $`\gamma \in \Gamma`, then for $`\Gamma' \le \Gamma` of finite index and
{lean}`μ` trivial on {lean}`Γ`, in the half-plane of absolute convergence
$`E^{\mu}(t, s; \Lambda, \Gamma') = [\Gamma : \Gamma'] E^{\mu}(t, s; \Lambda, \Gamma)`. -/
theorem unitOrbitSeries_of_le {Γ' : Subgroup (𝓞 K)ˣ} (hΓ' : Γ' ≤ Γ) [Γ.FiniteIndex]
    [Γ'.IsFiniteRelIndex Γ] {μ : AlgebraicInfinityType K}
    (hμ : Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker)
    (hΛ : IsFractional (𝓞 K)⁰ Λ) {w : ℤ} (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w)
    {s : ℂ} (hs : 1 + (w : ℝ) / 2 < s.re) (ht : ∀ γ ∈ Γ, γ • t - t ∈ Λ) :
    unitOrbitSeries μ Γ' Λ t s = Γ'.relIndex Γ * unitOrbitSeries μ Γ Λ t s := by
  simpa using sum_unitOrbitSeries_of_le hΓ' hμ hΛ hw hs (fun _ : Unit ↦ t)
    (fun _ ↦ ⟨1, Γ.one_mem, by simp⟩) (fun γ hγ ↦ ⟨(), 1, Γ'.one_mem, by simpa using ht γ hγ⟩)
    (fun _ _ _ _ _ ↦ rfl)

end TauCeti.EisensteinKronecker
