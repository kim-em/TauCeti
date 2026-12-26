/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RingTheory.Huber.Padic.Basic
public import TauCeti.RingTheory.WittVector.IntervalRing.Subinterval
public import TauCeti.RingTheory.WittVector.PadicInt
import scripts.DocRoles

set_option doc.verso true

/-!
# The interval rings $`B^I` are $`\mathbb{Q}_p`-algebras

Let $`O` be the ring of integers of a valuation
$`v \colon \operatorname{Valuation}(K, \mathbb{R}_{\ge 0})` on a field $`K`, perfect of
characteristic $`p`, let $`\varpi \in O` be a pseudouniformiser, and let $`B^I` be the interval ring
of radii $`\rho_1, \rho_2 \in (0, 1)`, the completion of $`\mathbb{W} O[1/(p [\varpi])]` for the
interval norm ({name}`TauCeti.WittVector.IntervalRing`); for $`O = \mathcal{O}_F` these rings are
the coordinate rings of the affinoid charts of the period domain
$`\mathcal{Y} = D(p) \cap D([\varpi])` of the Fargues–Fontaine curve.

The structure map $`\mathbb{Z}_p \to \mathbb{W} O` ({name}`TauCeti.WittVector.padicIntHom`) followed
by $`\mathbb{W} O \to B^I` sends $`p` to a unit, so it extends uniquely to
$`\mathbb{Q}_p = \mathbb{Z}_p[1/p]`. This file makes $`\mathbb{W} O[1/(p [\varpi])]`, and hence its
completion $`B^I`, a $`\mathbb{Q}_p`-algebra in this way, and shows:

* the map $`\mathbb{Q}_p \to B^I` is continuous, and it is the only continuous ring homomorphism
  $`\mathbb{Q}_p \to B^I`;
* it carries $`\mathbb{Z}_p` into the unit ball $`B^{I,+}`, the power-bounded subring of $`B^I`, and
  sends $`p^{-1}` to the inverse of $`p` in $`B^I`;
* restriction $`B^I \to B^J` to a subinterval is $`\mathbb{Q}_p`-linear.

So $`(\mathbb{Q}_p, \mathbb{Z}_p) \to (B^I, B^{I,+})` is a continuous map of pairs of rings,
compatible with restriction; this file builds no morphism of adic spaces
$`\operatorname{Spa}(B^I, B^{I,+}) \to \operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`. Together
with {name}`TauCeti.WittVector.frobenius_comp_padicIntHom`, which says that Frobenius on
$`\mathbb{W} O` is a map over $`\mathbb{Z}_p`, these are the ring-level inputs to the structure maps
of the charts $`\operatorname{Spa}(B^I, B^{I,+})` to
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` and to the factorisation of the structure maps
$`\mathcal{Y} \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` and
$`\mathcal{X} \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` through
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.

## Main results

* {forward}`TauCeti.WittVector.algebraMap_padic_coe_intervalRing`: on $`\mathbb{Z}_p`, the map
  $`\mathbb{Q}_p \to B^I` is $`\mathbb{Z}_p \to \mathbb{W} O \to B^I`.
* {forward}`TauCeti.WittVector.continuous_algebraMap_padic_intervalRing` and
  {forward}`TauCeti.WittVector.eq_algebraMap_padic_intervalRing_of_continuous`: the map
  $`\mathbb{Q}_p \to B^I` is the unique continuous ring homomorphism.
* {forward}`TauCeti.WittVector.algebraMap_padic_coe_mem_powerBoundedSubring_intervalRing`: it
  carries $`\mathbb{Z}_p` into $`B^{I,+}`.
* {forward}`TauCeti.WittVector.algebraMap_padic_inv_natCast_intervalRing`: it sends $`p^{-1}` to the
  inverse of $`p` in $`B^I`.
* {forward}`TauCeti.WittVector.intervalRingRestrict_algebraMap_padic`: restriction to a subinterval
  is $`\mathbb{Q}_p`-linear.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_, §II.1.1.
* K. S. Kedlaya, _Noetherian properties of Fargues–Fontaine curves_, IMRN 2016, no. 8,
  2544–2567, for the rings $`B^I`.
-/

public section

open scoped NNReal

namespace TauCeti.WittVector

open _root_.WittVector UniformSpace TauCeti.Huber

variable {p : ℕ} [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K]
  [CharP O p] {v : Valuation K ℝ≥0} {ϖ : O}
  {hv : v.Integers O} {hϖ : ϖ ≠ 0} {hϖ' : v (algebraMap O K ϖ) < 1} {ρ₁ ρ₂ : ℝ≥0}
  {hρ₁ : ρ₁ ∈ Set.Ioo 0 1} {hρ₂ : ρ₂ ∈ Set.Ioo 0 1}

local notation "𝕎" => _root_.WittVector p

namespace IntervalLocalization

/-- *$`\mathbb{W} O[1/(p [\varpi])]` is a $`\mathbb{Q}_p`-algebra*: the structure map
$`\mathbb{Z}_p \to \mathbb{W} O \to \mathbb{W} O[1/(p [\varpi])]` sends {lean}`p` to a unit, so it
extends uniquely to $`\mathbb{Q}_p`, the fraction field of $`\mathbb{Z}_p`. -/
noncomputable instance : Algebra ℚ_[p] (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) :=
  (IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (S := ℚ_[p])
    (g := (algebraMap (𝕎 O) (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂)).comp (padicIntHom p O))
    fun y ↦ PadicInt.isUnit_map_of_ne_zero _ (isUnit_natCast p hv hϖ hϖ' hρ₁ hρ₂)
      (nonZeroDivisors.coe_ne_zero y)).toAlgebra

/-- On $`\mathbb{Z}_p`, the structure map $`\mathbb{Q}_p \to \mathbb{W} O[1/(p [\varpi])]` is
$`\mathbb{Z}_p \to \mathbb{W} O \to \mathbb{W} O[1/(p [\varpi])]`. -/
@[simp]
theorem algebraMap_padic_coe (x : ℤ_[p]) :
    algebraMap ℚ_[p] (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) x =
      algebraMap (𝕎 O) (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) (padicIntHom p O x) := by
  rw [← PadicInt.algebraMap_apply, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq,
    RingHom.comp_apply]

variable [PerfectRing O p]

/-- Scalar multiplication by $`\mathbb{Q}_p` is uniformly continuous, so that the
$`\mathbb{Q}_p`-algebra structure extends to the completion $`B^I`. -/
instance : UniformContinuousConstSMul ℚ_[p] (IntervalLocalization p hv hϖ hϖ' hρ₁ hρ₂) :=
  ⟨fun c ↦ by
    simp_rw [Algebra.smul_def]
    exact (Ring.uniformContinuousConstSMul _).uniformContinuous_const_smul _⟩

end IntervalLocalization

variable [PerfectRing O p]

/-- On $`\mathbb{Z}_p`, the structure map $`\mathbb{Q}_p \to B^I` is
$`\mathbb{Z}_p \to \mathbb{W} O \to B^I`. -/
@[simp]
theorem algebraMap_padic_coe_intervalRing (x : ℤ_[p]) :
    algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) x =
      algebraMap (𝕎 O) (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) (padicIntHom p O x) := by
  rw [Completion.algebraMap_def, Completion.algebraMap_def,
    IntervalLocalization.algebraMap_padic_coe]

/-- *The structure map $`\mathbb{Q}_p \to B^I` is continuous.* Its restriction to the open subring
$`\mathbb{Z}_p` is the composite of the continuous maps $`\mathbb{Z}_p \to \mathbb{W} O` and
$`\mathbb{W} O \to B^I`, for the $`(p, [\varpi])`-adic topology on $`\mathbb{W} O`. -/
theorem continuous_algebraMap_padic_intervalRing :
    Continuous (algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)) := by
  let : TopologicalSpace (𝕎 O) := (Ideal.span {(p : 𝕎 O), teichmuller p ϖ}).adicTopology
  have hI : IsAdic (Ideal.span {(p : 𝕎 O), teichmuller p ϖ}) := rfl
  rw [Padic.continuous_iff_continuous_comp_coe]
  have h := (continuous_algebraMap_intervalRing p hv hϖ hϖ' hρ₁ hρ₂ hI).comp
    (PadicInt.continuous_of_isAdic hI (Ideal.subset_span (by simp)) (padicIntHom p O))
  exact h.congr fun x ↦ (algebraMap_padic_coe_intervalRing x).symm

/-- *The structure map is the unique continuous ring homomorphism $`\mathbb{Q}_p \to B^I`.* -/
theorem eq_algebraMap_padic_intervalRing_of_continuous
    (f : ℚ_[p] →+* IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) (hf : Continuous f) :
    f = algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) :=
  Padic.ringHom_ext_of_continuous hf continuous_algebraMap_padic_intervalRing

/-- *The structure map carries $`\mathbb{Z}_p` into the unit ball of $`B^I`*, since $`\mathbb{Z}_p`
lands in $`\mathbb{W} O`, on which every Gauss valuation is at most $`1`. -/
theorem norm_algebraMap_padic_coe_intervalRing_le_one (x : ℤ_[p]) :
    ‖algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) x‖ ≤ 1 := by
  rw [algebraMap_padic_coe_intervalRing]
  exact norm_algebraMap_intervalRing_le_one p hv hϖ hϖ' hρ₁ hρ₂ _

/-- *The structure map carries $`\mathbb{Z}_p` into $`B^{I,+}`*, the power-bounded subring of
$`B^I`, so that $`(\mathbb{Q}_p, \mathbb{Z}_p) \to (B^I, B^{I,+})` is a morphism of Huber pairs. -/
theorem algebraMap_padic_coe_mem_powerBoundedSubring_intervalRing (x : ℤ_[p]) :
    algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) x ∈
      powerBoundedSubring (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) := by
  rw [algebraMap_padic_coe_intervalRing]
  exact algebraMap_mem_powerBoundedSubring_intervalRing p hv hϖ hϖ' hρ₁ hρ₂ _

/-- *The structure map sends $`p^{-1}` to the inverse of {lean}`p` in $`B^I`.* -/
@[simp]
theorem algebraMap_padic_inv_natCast_intervalRing :
    algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) (p : ℚ_[p])⁻¹ =
      Ring.inverse (p : IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) := by
  have hp : IsUnit (p : ℚ_[p]) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [← Ring.inverse_eq_inv, hp.map_ringInverse, map_natCast]

/-- *Restriction to a subinterval is $`\mathbb{Q}_p`-linear*: the restriction
$`B^{[\rho_1, \rho_2]} \to B^{[\rho_1', \rho_2']}` commutes with the structure maps from
$`\mathbb{Q}_p`, since it commutes with those from $`\mathbb{W} O`. -/
@[simp]
theorem intervalRingRestrict_algebraMap_padic {ρ₁' ρ₂' : ℝ≥0} {hρ₁' : ρ₁' ∈ Set.Ioo 0 1}
    {hρ₂' : ρ₂' ∈ Set.Ioo 0 1} (h₁ : ρ₁ ≤ ρ₁') (h₁₂ : ρ₁' ≤ ρ₂') (h₂ : ρ₂' ≤ ρ₂) (x : ℚ_[p]) :
    intervalRingRestrict p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂
        (algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂) x) =
      algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁' hρ₂') x := by
  have h := IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
    (j := (intervalRingRestrict p hv hϖ hϖ' hρ₁ hρ₂ hρ₁' hρ₂' h₁ h₁₂ h₂ : _ →+* _).comp
      (algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁ hρ₂)))
    (k := algebraMap ℚ_[p] (IntervalRing p hv hϖ hϖ' hρ₁' hρ₂')) <| by
      ext y
      simp
  exact congr($h x)

end TauCeti.WittVector
