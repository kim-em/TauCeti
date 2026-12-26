/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ChoquetDeny
public import TauCeti.Probability.Renewal.Lattice.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Harmonic measures of a nonlattice law are multiples of Lebesgue measure

Let $`F` be a probability law on $`\mathbb{R}\ge0` and write $`F` also for its image on
$`\mathbb{R}`. A measure $`\eta` on $`\mathbb{R}` is $`F`-harmonic if $`F * \eta = \eta`. This file
proves the rigidity theorem of renewal theory: if $`F` is nonlattice and $`\eta` is uniformly
locally bounded, that is $`\eta [a, a + 1] \le C` for every $`a : \mathbb{R}`, then $`\eta` is a
multiple of Lebesgue measure, namely $`\eta = \eta(0, 1] \cdot \operatorname{volume}`
({forward}`MeasureTheory.Measure.eq_smul_volume_of_map_coe_conv_eq_self`).

Limits of translates of the renewal measure are harmonic and uniformly locally bounded, so this
theorem identifies them with multiples of Lebesgue measure. It is the step of Feller's proof of
Blackwell's renewal theorem for nonlattice laws that uses the nonlattice hypothesis.

Since $`F` is nonlattice, the support of its image in $`\mathbb{R}` generates a dense subgroup of
$`\mathbb{R}` ({name}`MeasureTheory.Measure.dense_addSubgroupClosure_support_map_coe_iff`). The
theorem is then the Choquet–Deny theorem on $`\mathbb{R}`,
{name}`MeasureTheory.Measure.eq_smul_volume_of_conv_eq_self`, which holds for every real law whose
support generates a dense subgroup. No mean or moment assumption is made on $`F`, and $`\eta` may
have atoms a priori.

## References

* William Feller, _An Introduction to Probability Theory and Its Applications_, vol. II,
  2nd edition, Wiley, 1971, §XI.2.
* G. Choquet and J. Deny, _Sur l'équation de convolution μ = μ ⋆ σ_, C. R. Acad. Sci. Paris
  250 (1960), 799–801.
-/

public section

open Set
open scoped NNReal

namespace MeasureTheory.Measure

/-- *Rigidity of harmonic measures.* Let {lean}`μ` be a nonlattice probability law on
$`\mathbb{R}\ge0`. A measure {lean}`η` on $`\mathbb{R}` with $`\mu * \eta = \eta`, the law {lean}`μ`
being taken on $`\mathbb{R}`, and with uniformly bounded mass on the unit windows $`[a, a + 1]`, is
the multiple $`\eta(0, 1] \cdot \operatorname{volume}` of Lebesgue measure. -/
theorem eq_smul_volume_of_map_coe_conv_eq_self {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    {η : Measure ℝ} {C : ℝ≥0} (hμ : ¬ μ.IsLattice) (hC : ∀ a : ℝ, η (Icc a (a + 1)) ≤ C)
    (hη : μ.map ((↑) : ℝ≥0 → ℝ) ∗ η = η) :
    η = η (Ioc 0 1) • volume :=
  eq_smul_volume_of_conv_eq_self (dense_addSubgroupClosure_support_map_coe_iff.2 hμ) hC hη

end MeasureTheory.Measure
