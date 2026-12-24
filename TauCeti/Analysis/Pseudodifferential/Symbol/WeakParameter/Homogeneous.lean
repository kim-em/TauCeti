/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Resolvent
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-homogeneous weakly parameter-dependent symbols

A weakly parameter-dependent symbol $`a(x, \xi, r)` of anisotropy $`d`
({name}`TauCeti.WeakParameterSymbol`) depends on the reciprocal spectral parameter
$`r = 1 / \lambda`, which counts as $`d` frequency orders. The natural dilations are therefore
$`(\xi, r) \mapsto (t \xi, t^{-d} r)`, that is $`(\xi, \lambda) \mapsto (t \xi, t^{d} \lambda)`. If
$`p` is a symbol of order $`d` homogeneous of degree $`d` at large frequencies, as the principal
part of a classical elliptic operator of order $`d` cut off near $`\xi = 0`, then
$`1 - (t^{-d} r) p(x, t \xi) = 1 - r p(x, \xi)` there. So the normalized resolvent $`(1 - r p)^{-1}`
is invariant under these dilations at large frequencies, and the resolvent $`r (1 - r p)^{-1}` is
multiplied by $`t^{-d}`.

This file records this _quasi-homogeneity at large frequencies_
({forward}`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove`) and its behaviour under the
operations of the calculus. Along the negative real axis of spectral parameters, a dilation of $`r`
is a rescaling of the integration variable, so the Balakrishnan integral of a quasi-homogeneous
symbol is homogeneous in the frequency
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan")}`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral`),
and the integral of an expansion into quasi-homogeneous terms is a classical symbol
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan")}`TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`):
this is how the symbols of the negative powers of elliptic operators acquire their classical
expansions.

This is the weakly parametric counterpart of the quasi-homogeneity of strongly parameter-dependent
symbols,
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Homogeneous")}`TauCeti.ParameterSymbol.IsQuasiHomogeneousAbove`
({module -checked}`TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Homogeneous`), whose API it
follows.

## Main declarations

* {forward_lean}`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove a μ ρ`:
  $`a(x, t \xi, t^{-d} r) = t^{\mu} a(x, \xi, r)` for $`t \ge 1` and $`\|\xi\| \ge \rho`, whenever
  $`r` and $`t^{-d} r` are reciprocal parameters.
* It is preserved by the linear operations, finite sums and the inclusions between frequency
  orders, and pointwise compositions add the degrees
  ({forward}`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.comp`).
* {forward}`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.spatialDeriv`,
  {forward}`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.frequencyDeriv`: a position
  derivative keeps the degree, and a frequency derivative lowers it by $`1` above every larger
  radius.
* {forward}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_ofSymbol`: a parameter-independent
  symbol homogeneous of degree $`\mu` at large frequencies is quasi-homogeneous of degree $`\mu`.
* {forward}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_normalizedResolvent`,
  {forward}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_resolvent`: for $`p` homogeneous of
  degree $`d` above $`\rho`, the normalized resolvent $`(1 - r p)^{-1}` and the resolvent
  $`r (1 - r p)^{-1}` are quasi-homogeneous of degrees $`0` and $`-d` above $`\rho`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1 (the weakly homogeneous terms
  of weakly parametric symbols).
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §9 (quasi-homogeneity of the resolvent parametrix).
-/

public section

noncomputable section

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {d m m' μ μ' ρ ρ' : ℝ}

/-- A weakly parameter-dependent symbol of anisotropy {lean}`d` is *quasi-homogeneous of degree
{lean}`μ` above the radius {lean}`ρ`* if $`a(x, t \xi, t^{-d} r) = t^{\mu} a(x, \xi, r)` for every
$`t \ge 1` and every frequency $`\xi` of norm at least {lean}`ρ` such that both $`r` and $`t^{-d} r`
lie in the set {lean}`R` of reciprocal parameters. In the spectral parameter $`\lambda = r^{-1}` the
dilation is $`(\xi, \lambda) \mapsto (t \xi, t^{d} \lambda)`, under which the normalized resolvent
of a symbol homogeneous of degree {lean}`d` is invariant
({forward}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_normalizedResolvent`). -/
def IsQuasiHomogeneousAbove (a : WeakParameterSymbol n R V W d m) (μ ρ : ℝ) : Prop :=
  ∀ x ξ, ρ ≤ ‖ξ‖ → ∀ r ∈ R, ∀ t : ℝ, 1 ≤ t → ((t ^ d)⁻¹ : ℝ) • r ∈ R →
    a.coefficient (x, t • ξ) (((t ^ d)⁻¹ : ℝ) • r) = t ^ μ • a.coefficient (x, ξ) r

theorem isQuasiHomogeneousAbove_iff {a : WeakParameterSymbol n R V W d m} :
    a.IsQuasiHomogeneousAbove μ ρ ↔ ∀ x ξ, ρ ≤ ‖ξ‖ → ∀ r ∈ R, ∀ t : ℝ, 1 ≤ t →
      ((t ^ d)⁻¹ : ℝ) • r ∈ R →
        a.coefficient (x, t • ξ) (((t ^ d)⁻¹ : ℝ) • r) = t ^ μ • a.coefficient (x, ξ) r :=
  Iff.rfl

theorem IsQuasiHomogeneousAbove.mono {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (h : ρ ≤ ρ') : a.IsQuasiHomogeneousAbove μ ρ' :=
  fun x ξ hξ => ha x ξ (h.trans hξ)

theorem IsQuasiHomogeneousAbove.congr_degree {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (h : μ = μ') : a.IsQuasiHomogeneousAbove μ' ρ :=
  h ▸ ha

@[simp]
theorem isQuasiHomogeneousAbove_zero :
    (0 : WeakParameterSymbol n R V W d m).IsQuasiHomogeneousAbove μ ρ :=
  fun _ _ _ _ _ _ _ _ => by simp

theorem IsQuasiHomogeneousAbove.add {a b : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hb : b.IsQuasiHomogeneousAbove μ ρ) :
    (a + b).IsQuasiHomogeneousAbove μ ρ := fun x ξ hξ r hr t ht htr => by
  rw [coefficient_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    ha x ξ hξ r hr t ht htr, hb x ξ hξ r hr t ht htr, smul_add]

theorem IsQuasiHomogeneousAbove.smul {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (c : ℂ) : (c • a).IsQuasiHomogeneousAbove μ ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      ha x ξ hξ r hr t ht htr, smul_comm]

@[simp]
theorem isQuasiHomogeneousAbove_neg_iff {a : WeakParameterSymbol n R V W d m} :
    (-a).IsQuasiHomogeneousAbove μ ρ ↔ a.IsQuasiHomogeneousAbove μ ρ := by
  simp only [isQuasiHomogeneousAbove_iff, coefficient_neg, Pi.neg_apply, smul_neg, neg_inj]

theorem IsQuasiHomogeneousAbove.neg {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) : (-a).IsQuasiHomogeneousAbove μ ρ :=
  isQuasiHomogeneousAbove_neg_iff.2 ha

theorem IsQuasiHomogeneousAbove.sub {a b : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hb : b.IsQuasiHomogeneousAbove μ ρ) :
    (a - b).IsQuasiHomogeneousAbove μ ρ := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem IsQuasiHomogeneousAbove.sum {ι : Type*} {s : Finset ι}
    {f : ι → WeakParameterSymbol n R V W d m} (hf : ∀ i ∈ s, (f i).IsQuasiHomogeneousAbove μ ρ) :
    (∑ i ∈ s, f i).IsQuasiHomogeneousAbove μ ρ :=
  fun x ξ hξ r hr t ht htr => by
    simp only [coefficient_sum, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => hf i hi x ξ hξ r hr t ht htr

/-- Raising the frequency order does not change the coefficients, hence not quasi-homogeneity.
(Raising the anisotropy changes the dilations, so only the frequency order is raised here.) -/
@[simp]
theorem isQuasiHomogeneousAbove_inclusion_iff {a : WeakParameterSymbol n R V W d m}
    (h : m ≤ m') :
    (inclusion h le_rfl a).IsQuasiHomogeneousAbove μ ρ ↔ a.IsQuasiHomogeneousAbove μ ρ := by
  simp only [isQuasiHomogeneousAbove_iff, coefficient_inclusion]

theorem IsQuasiHomogeneousAbove.inclusion {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (h : m ≤ m') :
    (inclusion h le_rfl a).IsQuasiHomogeneousAbove μ ρ :=
  (isQuasiHomogeneousAbove_inclusion_iff h).2 ha

/-- The pointwise composition of symbols quasi-homogeneous of degrees {lean}`μ'` and {lean}`μ` above
the radius {lean}`ρ` is quasi-homogeneous of degree $`\mu' + \mu` above {lean}`ρ`. -/
theorem IsQuasiHomogeneousAbove.comp {b : WeakParameterSymbol n R W U d m'}
    {a : WeakParameterSymbol n R V W d m} (hb : b.IsQuasiHomogeneousAbove μ' ρ)
    (ha : a.IsQuasiHomogeneousAbove μ ρ) : (b.comp a).IsQuasiHomogeneousAbove (μ' + μ) ρ :=
  fun x ξ hξ r hr t ht htr => by
    simp only [coefficient_comp, hb x ξ hξ r hr t ht htr, ha x ξ hξ r hr t ht htr,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      Real.rpow_add (zero_lt_one.trans_le ht), mul_comm]

/-- A parameter-independent symbol homogeneous of degree {lean}`μ` above the radius {lean}`ρ` is
quasi-homogeneous of degree {lean}`μ` above {lean}`ρ`, for every anisotropy. -/
theorem isQuasiHomogeneousAbove_ofSymbol {b : Symbol n V W m} (hb : b.IsHomogeneousAbove μ ρ) :
    (ofSymbol b : WeakParameterSymbol n R V W d m).IsQuasiHomogeneousAbove μ ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_ofSymbol b _ htr, coefficient_ofSymbol b _ hr,
      Symbol.isHomogeneousAbove_iff.1 hb x ξ hξ t ht]

section Deriv

variable [CompleteSpace W]

/-- A position derivative of a symbol quasi-homogeneous above the radius {lean}`ρ` is
quasi-homogeneous of the same degree above {lean}`ρ`. -/
theorem IsQuasiHomogeneousAbove.spatialDeriv {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (l : Fin n) :
    (spatialDeriv l a).IsQuasiHomogeneousAbove μ ρ := by
  intro x ξ hξ r hr t ht htr
  have h : (fun y ↦ a.coefficient (y, t • ξ) (((t ^ d)⁻¹ : ℝ) • r)) =
      t ^ μ • fun y ↦ a.coefficient (y, ξ) r :=
    funext fun y ↦ ha y ξ hξ r hr t ht htr
  simp only [coefficient_spatialDeriv, h, coordinateDeriv_const_smul, Pi.smul_apply]

/-- A frequency derivative of a symbol quasi-homogeneous of degree {lean}`μ` above the radius
{lean}`ρ` is quasi-homogeneous of degree $`\mu - 1` above every larger radius {lean}`ρ'`. -/
theorem IsQuasiHomogeneousAbove.frequencyDeriv {a : WeakParameterSymbol n R V W d m}
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hρ : ρ < ρ') (l : Fin n) :
    (frequencyDeriv l a).IsQuasiHomogeneousAbove (μ - 1) ρ' := by
  intro x ξ hξ r hr t ht htr
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set g : CoordinateSpace n → V →L[ℂ] W := fun η ↦ a.coefficient (x, η) r
  have hg : HasFDerivAt g (fderiv ℝ g ξ) (t⁻¹ • t • ξ) := by
    rw [inv_smul_smul₀ ht0.ne']
    exact (((a.contDiff_coefficient_apply hr).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) ξ).hasFDerivAt
  have hdil : HasFDerivAt (fun η : CoordinateSpace n ↦ t ^ μ • g (t⁻¹ • η))
      (t ^ μ • (fderiv ℝ g ξ).comp (t⁻¹ • ContinuousLinearMap.id ℝ (CoordinateSpace n))) (t • ξ) :=
    (hg.comp (t • ξ) ((hasFDerivAt_id _).const_smul t⁻¹)).const_smul (t ^ μ)
  have heq : (fun η ↦ a.coefficient (x, η) (((t ^ d)⁻¹ : ℝ) • r)) =ᶠ[nhds (t • ξ)]
      fun η ↦ t ^ μ • g (t⁻¹ • η) := by
    have hlt : ρ < ‖t⁻¹ • t • ξ‖ := by
      rw [inv_smul_smul₀ ht0.ne']
      exact hρ.trans_le hξ
    filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun η : CoordinateSpace n ↦ ‖t⁻¹ • η‖)).mem_nhds hlt] with η hη
    have h := ha x (t⁻¹ • η) (le_of_lt hη) r hr t ht htr
    rwa [smul_inv_smul₀ ht0.ne'] at h
  simp only [coefficient_frequencyDeriv, coordinateDeriv_singleton, heq.fderiv_eq, hdil.fderiv]
  simp [g, smul_smul, Real.rpow_sub_one ht0.ne', div_eq_mul_inv]

end Deriv

section Resolvent

variable {p : Symbol n V V d}

/-- Dilating {lean}`r` by $`t^{-d}` cancels the dilation of a symbol homogeneous of degree
{lean}`d`: $`1 - (t^{-d} r) p(x, t \xi) = 1 - r p(x, \xi)` for $`t \ge 1` and $`\|\xi\| \ge \rho`.
-/
private theorem one_sub_smul_coefficient_smul (hpd : p.IsHomogeneousAbove d ρ)
    {x ξ : CoordinateSpace n} (hξ : ρ ≤ ‖ξ‖) (r : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    1 - (((t ^ d)⁻¹ : ℝ) • r) • p.coefficient (x, t • ξ) = 1 - r • p.coefficient (x, ξ) := by
  have htd : t ^ d ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) d).ne'
  rw [Symbol.isHomogeneousAbove_iff.1 hpd x ξ hξ t ht, smul_assoc, smul_comm r, smul_smul,
    inv_mul_cancel₀ htd, one_smul]

variable [CompleteSpace V] {hp : p.IsParameterElliptic R}

/-- For a symbol {lean}`p` homogeneous of degree {lean}`d` above the radius {lean}`ρ`, the
normalized resolvent $`(1 - r p)^{-1}` is quasi-homogeneous of degree $`0` above {lean}`ρ`. -/
theorem isQuasiHomogeneousAbove_normalizedResolvent (hpd : p.IsHomogeneousAbove d ρ) :
    (normalizedResolvent p hp).IsQuasiHomogeneousAbove 0 ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_normalizedResolvent _ htr, coefficient_normalizedResolvent _ hr,
      one_sub_smul_coefficient_smul hpd hξ r ht, Real.rpow_zero, one_smul]

/-- For a symbol {lean}`p` homogeneous of degree {lean}`d` above the radius {lean}`ρ`, the resolvent
$`r (1 - r p)^{-1} = (\lambda - p)^{-1}` is quasi-homogeneous of degree $`-d` above {lean}`ρ`. -/
theorem isQuasiHomogeneousAbove_resolvent (hpd : p.IsHomogeneousAbove d ρ) :
    (resolvent p hp).IsQuasiHomogeneousAbove (-d) ρ :=
  fun x ξ hξ r hr t ht htr => by
    rw [coefficient_resolvent _ htr, coefficient_resolvent _ hr,
      one_sub_smul_coefficient_smul hpd hξ r ht, smul_assoc,
      Real.rpow_neg (zero_le_one.trans ht)]

end Resolvent

end WeakParameterSymbol

end TauCeti
