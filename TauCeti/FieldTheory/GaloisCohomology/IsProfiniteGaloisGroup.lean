/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.FieldTheory.Galois.IsProfiniteGaloisGroup
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert 90 for a profinite Galois group

Let $`\Gamma` act on a field $`\Omega` as the Galois group of $`\Omega / K`, with open point
stabilizers ({name}`TauCeti.IsProfiniteGaloisGroup` for $`\Gamma`, $`K` and $`\Omega`). Then
$`\Gamma` acts on the units $`\Omega^x`, through Mathlib's {name}`Units.mulDistribMulActionRight`,
which is not a global instance; it is a local instance here, of low priority so that
$`\operatorname{Gal}(\Omega/K)` keeps Mathlib's action on $`\Omega^x`. Every locally constant
multiplicative $`1`-cocycle $`f : \Gamma \to \Omega^x`, that is
$`f(g \cdot h) = g(f(h)) \cdot f(g)`, is a coboundary: $`f(g) = g(x) / x` for some
$`x : \Omega^x`. A cocycle is locally constant exactly when it is continuous for the discrete
topology on $`\Omega^x`, so this is the vanishing of the continuous $`H^1(\Gamma, \Omega^x)`.

For $`\Gamma = \operatorname{Gal}(\Omega/K)` with its Krull topology this is
{name}`TauCeti.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`. The general case is carried
to that one along the isomorphism of topological groups
$`\Gamma \simeq_{t*} \operatorname{Gal}(\Omega/K)`
({name}`TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv`), which is compatible with the
two actions on $`\Omega^x`
({name}`TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv_smul_units`).

## Main results

* {forward}`TauCeti.IsProfiniteGaloisGroup.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`:
  Hilbert 90 for $`\Gamma`, for explicit locally constant cocycles.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.2.1).
* The statement follows the source's Hilbert 90 lemma for the units representation in the folder grh
  of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (Lib/ClassField/GaloisCohomology/KummerCyclicClasses, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.IsProfiniteGaloisGroup

open groupCohomology

attribute [local instance low] Units.mulDistribMulActionRight

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProfiniteGaloisGroup Γ K Ω]

variable (K) in
include K in
/-- *Hilbert 90 for a profinite Galois group.* Let {lean}`Γ` act on {lean}`Ω` as the Galois group of
$`\Omega / K`, with open point stabilizers. Every locally constant multiplicative $`1`-cocycle
$`f : \Gamma \to \Omega^x`, that is $`f(g \cdot h) = g(f(h)) \cdot f(g)`, is a coboundary:
$`f(g) = g(x) / x` for some $`x : \Omega^x`. -/
theorem isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant {f : Γ → Ωˣ}
    (hf : IsMulCocycle₁ f) (hc : IsLocallyConstant f) : IsMulCoboundary₁ f := by
  let e := continuousMulEquivAlgEquiv Γ K Ω
  have hf' : IsMulCocycle₁ (f ∘ e.symm) := fun σ τ ↦ by
    simp only [Function.comp_apply, map_mul]
    rw [hf, ← continuousMulEquivAlgEquiv_smul_units (K := K),
      ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := TauCeti.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant hf'
    (hc.comp_continuous e.symm.continuous)
  refine ⟨x, fun g ↦ ?_⟩
  rw [← continuousMulEquivAlgEquiv_smul_units (K := K)]
  simpa only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply] using hx (e g)

end TauCeti.IsProfiniteGaloisGroup
