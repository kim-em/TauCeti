/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.Perfectoid.IsAlgClosed
public import TauCeti.RingTheory.WittVector.PadicInt

import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.Perfectoid.UniformTilt.IsAlgClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Perfectoid properties of $`\mathbb{C}_p` and $`\mathbb{Q}_p`, the pre-tilt of
$`{\mathcal{O}_{\mathbb{C}}}_p`, and Fontaine's $`\theta`

The $`p`-adic complex numbers $`\mathbb{C}_p` form a perfectoid Tate ring, being a complete
algebraically closed nonarchimedean field with $`\|p\| < 1`
({name}`TauCeti.Perfectoid.isPerfectoidTateRing_of_isAlgClosed`). The $`p`-adic numbers
$`\mathbb{Q}_p` do not, even though Frobenius on $`\mathbb{Z}_p / p = \mathbb{F}_p` is bijective: no
pseudouniformiser $`\varpi` of $`\mathbb{Q}_p` has $`\varpi^p \mid p` in $`\mathbb{Z}_p`. In
particular $`\mathbb{Q}_p` has no pseudouniformiser with compatible $`p`-power roots.

We also record two basic structural properties of the ring of integers
$`{\mathcal{O}_{\mathbb{C}}}_p` of $`\mathbb{C}_p`: its pre-tilt
$`\operatorname{PreTilt}({\mathcal{O}_{\mathbb{C}}}_p, p)` is absolutely integrally closed
({forward}`PadicComplexInt.instIsAbsolutelyIntegrallyClosedPreTilt`), and composing Fontaine's
$`\theta` with the canonical Witt-vector map {name}`TauCeti.WittVector.padicIntHom` recovers
{name}`PadicComplex.integralCoefficientMap`
({forward}`PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap`).

## Main results

* {forward}`TauCeti.Perfectoid.isPseudoUniformizer_natCast_padicComplex`: $`p` is a
  pseudouniformiser of $`\mathbb{C}_p`.
* {forward}`TauCeti.Perfectoid.isPerfectoidTateRing_padicComplex`: $`\mathbb{C}_p` is a perfectoid
  Tate ring.
* {forward}`TauCeti.Perfectoid.isPerfectoidField_padicComplex`: hence $`\mathbb{C}_p` is a
  perfectoid field.
* {forward}`TauCeti.Perfectoid.not_pow_dvd_padic`: no pseudouniformiser $`\varpi` of $`\mathbb{Q}_p`
  has $`\varpi^p \mid p` in $`\mathbb{Z}_p`.
* {forward}`TauCeti.Perfectoid.not_isPerfectoidTateRing_padic`: $`\mathbb{Q}_p` is not perfectoid.
* {forward}`TauCeti.Perfectoid.isEmpty_pseudoUniformizerRoots_padic`: $`\mathbb{Q}_p` has no
  pseudouniformiser with compatible $`p`-power roots.
* {forward}`TauCeti.Perfectoid.not_isPerfectoidTateRing_padicComplex_prod_padic`: nor is
  $`\mathbb{C}_p \times \mathbb{Q}_p`, a factor of a perfectoid product being perfectoid.
* {forward}`PadicComplexInt.instIsAbsolutelyIntegrallyClosedPreTilt`:
  $`\operatorname{PreTilt}({\mathcal{O}_{\mathbb{C}}}_p, p)` is absolutely integrally closed.
* {forward}`PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap`: Fontaine's
  $`\theta` along {name}`TauCeti.WittVector.padicIntHom` agrees with
  {name}`PadicComplex.integralCoefficientMap`.

## References

* P. Scholze, _Étale cohomology of diamonds_, Remark 3.3.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime]

/-- {lean}`p` is a pseudouniformiser of $`\mathbb{C}_p`, as $`0 < \|p\| < 1`. -/
theorem isPseudoUniformizer_natCast_padicComplex : IsPseudoUniformizer (p : ℂ_[p]) :=
  isPseudoUniformizer_iff_norm_lt_one.mpr
    ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, PadicComplex.norm_p_lt_one p⟩

/-- *$`\mathbb{C}_p` is a perfectoid Tate ring*: it is complete and algebraically closed, and
$`\|p\| = p^{-1} < 1`. -/
instance isPerfectoidTateRing_padicComplex : IsPerfectoidTateRing p ℂ_[p] :=
  isPerfectoidTateRing_of_isAlgClosed (PadicComplex.norm_p_lt_one p)

/-- *$`\mathbb{C}_p` is a perfectoid field.* -/
instance isPerfectoidField_padicComplex : IsPerfectoidField p ℂ_[p] :=
  isPerfectoidField_iff_isPerfectoidTateRing.mpr inferInstance

/-- *No pseudouniformiser {lean}`ϖ` of $`\mathbb{Q}_p` has $`\varpi^p \mid p` in $`\mathbb{Z}_p`*: a
pseudouniformiser has $`\|\varpi\| \le p^{-1}`, so $`\|\varpi^p\| < \|p\|` (Scholze, _Étale
cohomology of diamonds_, Remark 3.3). -/
theorem not_pow_dvd_padic (ϖ : powerBoundedSubring ℚ_[p]) (hϖ : IsPseudoUniformizer (ϖ : ℚ_[p])) :
    ¬ ϖ ^ p ∣ (p : powerBoundedSubring ℚ_[p]) := by
  rintro ⟨c, hc⟩
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hϖ1 : ‖(ϖ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (ϖ : ℚ_[p]) (-1)).mpr
      (by simpa using (isPseudoUniformizer_iff_norm_lt_one.mp hϖ).2)
    simpa using this
  have hc1 : ‖(c : ℚ_[p])‖ ≤ 1 := isPowerBounded_iff_norm_le_one.mp
      (mem_powerBoundedSubring.mp c.property)
  have hceq : (p : ℚ_[p]) = (ϖ : ℚ_[p]) ^ p * c := by
    simpa using congrArg Subtype.val hc
  have : (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ ^ p := by
    calc (p : ℝ)⁻¹ = ‖(p : ℚ_[p])‖ := Padic.norm_p.symm
      _ = ‖(ϖ : ℚ_[p])‖ ^ p * ‖(c : ℚ_[p])‖ := by rw [hceq, norm_mul, norm_pow]
      _ ≤ (p : ℝ)⁻¹ ^ p * 1 := by gcongr
      _ = (p : ℝ)⁻¹ ^ p := mul_one _
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  exact absurd this (not_le.mpr (pow_lt_self_of_lt_one₀ (by positivity)
    (inv_lt_one_of_one_lt₀ hp) hp2))

/-- *$`\mathbb{Q}_p` is not a perfectoid Tate ring*, although Frobenius on
$`\mathbb{Z}_p / p = \mathbb{F}_p` is bijective: no pseudouniformiser $`\varpi` of $`\mathbb{Q}_p`
has $`\varpi^p \mid p` in $`\mathbb{Z}_p` (Scholze, *Étale cohomology of diamonds*, Remark 3.3). -/
theorem not_isPerfectoidTateRing_padic : ¬ IsPerfectoidTateRing p ℚ_[p] := by
  rintro ⟨-, ϖ, hϖ, h, -⟩
  exact not_pow_dvd_padic p ϖ hϖ h

/-- *$`\mathbb{Q}_p` has no pseudouniformiser with compatible {lean}`p`-power roots*: already no
pseudouniformiser $`\varpi` of $`\mathbb{Q}_p` has $`\varpi^p \mid p` in $`\mathbb{Z}_p`. -/
instance isEmpty_pseudoUniformizerRoots_padic : IsEmpty (PseudoUniformizerRoots p ℚ_[p]) :=
  ⟨fun ϖ ↦ not_pow_dvd_padic p _ ϖ.isPseudoUniformizer ϖ.pow_dvd⟩

/-- *$`\mathbb{C}_p \times \mathbb{Q}_p` is not a perfectoid Tate ring*: its factor $`\mathbb{Q}_p`
is not, and both factors of a perfectoid product are perfectoid. -/
theorem not_isPerfectoidTateRing_padicComplex_prod_padic :
    ¬ IsPerfectoidTateRing p (ℂ_[p] × ℚ_[p]) :=
  fun h ↦ not_isPerfectoidTateRing_padic p (isPerfectoidTateRing_prod_iff.mp h).2

/-- The tilt {lean}`PreTilt 𝓞_ℂ_[p] p` of $`{\mathcal{O}_{\mathbb{C}}}_p` is absolutely integrally
closed. -/
instance _root_.PadicComplexInt.instIsAbsolutelyIntegrallyClosedPreTilt :
    TauCeti.IsAbsolutelyIntegrallyClosed (PreTilt 𝓞_ℂ_[p] p) := by
  let e : (NormedField.valuation (K := ℂ_[p])).integer ≃+* 𝓞_ℂ_[p] :=
    (PadicComplexInt.integerEquiv p).symm
  have : Fact ¬IsUnit (p : (NormedField.valuation (K := ℂ_[p])).integer) :=
    ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p]))
      (by simpa only [map_natCast] using h.map e.toRingHom)⟩
  have : TauCeti.IsAbsolutelyIntegrallyClosed
      (PreTilt (NormedField.valuation (K := ℂ_[p])).integer p) :=
    PreTilt.instIsAbsolutelyIntegrallyClosed (C := ℂ_[p]) (p := p)
  exact .of_surjective (PreTilt.mapEquiv p e).toRingHom (PreTilt.mapEquiv p e).surjective

/-- Fontaine's $`\theta` restricted along {name}`TauCeti.WittVector.padicIntHom` agrees with
{lean}`PadicComplex.integralCoefficientMap : ℤ_[p] →+* 𝓞_ℂ_[p]`. -/
@[simp]
theorem _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap (x : ℤ_[p]) :
    WittVector.fontaineTheta 𝓞_ℂ_[p] p (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p) x) =
      PadicComplex.integralCoefficientMap p x :=
  DFunLike.congr_fun
    (PadicInt.ringHom_eq_of_isHausdorff
      ((WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp
        (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)))
      (PadicComplex.integralCoefficientMap p)) x

end TauCeti.Perfectoid
