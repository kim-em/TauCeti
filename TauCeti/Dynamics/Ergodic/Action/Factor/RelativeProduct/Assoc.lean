/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Associativity of the relatively independent product

Let $`\pi : X \to Z` and $`q : Y \to Z` carry finite measures $`\mu` and $`\nu` to $`\rho`, and let
$`r : W \to Z` and $`\xi` be a finite measure on $`W`. The relatively independent product
$`\operatorname{relativeIndependentJoining}(\pi, q, \mu, \nu)` is carried to $`\rho` by
$`p \mapsto \pi(p_1)` ({name}`TauCeti.measurePreserving_comp_fst_relativeIndependentJoining`), and
its disintegration over this map is the fibrewise product $`\mu_z \times \nu_z`
({name}`TauCeti.factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq`). So the relative
product of $`\mu \otimes_Z \nu` with $`\xi` is
$`\int (\mu_z \times \nu_z) \times \xi_z \, d\rho(z)`, and the relative product of $`\mu` with
$`\nu \otimes_Z \xi` is $`\int \mu_z \times (\nu_z \times \xi_z) \, d\rho(z)`. Reassociating the
triple products gives $`(\mu \otimes_Z \nu) \otimes_Z \xi = \mu \otimes_Z (\nu \otimes_Z \xi)` up to
{name}`MeasurableEquiv.prodAssoc` ({forward}`TauCeti.relativeIndependentJoining_assoc`).

## Main results

* {forward}`TauCeti.relativeIndependentJoining_assoc`: associativity of relatively independent
  products.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Y W Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
  {ξ : Measure W} [IsFiniteMeasure ξ] {ρ : Measure Z} {π : X → Z} {q : Y → Z} {r : W → Z}

variable [MeasurableEq Z]

/-- *Associativity of relatively independent products.* If {lean}`π` and {lean}`q` carry {lean}`μ`
and {lean}`ν` to {lean}`ρ`, then for any $`r : W \to Z`, reassociating $`(X \times Y) \times W` to
$`X \times (Y \times W)` carries the relative product of {lean}`relativeIndependentJoining π q μ ν`
with {lean}`ξ`, over $`p \mapsto \pi(p_1)` and {lean}`r`, to the relative product of {lean}`μ` with
{lean}`relativeIndependentJoining q r ν ξ`, over {lean}`π` and {lean}`fun p : Y × W ↦ q p.1`. -/
theorem relativeIndependentJoining_assoc (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) :
    (relativeIndependentJoining (fun p : X × Y ↦ π p.1) r (relativeIndependentJoining π q μ ν)
        ξ).map MeasurableEquiv.prodAssoc =
      relativeIndependentJoining π (fun p : Y × W ↦ q p.1) μ
        (relativeIndependentJoining q r ν ξ) := by
  rw [relativeIndependentJoining_eq_comp
      (measurePreserving_comp_fst_relativeIndependentJoining (ν := ν) hπ),
    Measure.map_comp _ _ MeasurableEquiv.prodAssoc.measurable]
  conv_rhs => rw [relativeIndependentJoining_eq_comp hπ]
  refine Measure.comp_congr ?_
  filter_upwards [factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq (ν := ν) hπ,
    factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq (ν := ξ) (q := r) hq]
    with z h₁ h₂
  rw [Kernel.prod_apply] at h₁ h₂
  rw [Kernel.map_apply _ MeasurableEquiv.prodAssoc.measurable, Kernel.prod_apply,
    Kernel.prod_apply, h₁, h₂, Measure.prodAssoc_prod]

end TauCeti
