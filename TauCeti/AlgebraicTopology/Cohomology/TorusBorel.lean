/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Inclusion
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Pi
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilization of the finite Borel constructions of a torus space

Let $`T = (S^1)^{\iota}` be the torus of a finite type $`\iota`, and let $`M` be a space with a
continuous action of $`T`. Its finite Borel constructions
$`ET_n \times_T M \to (\mathbb{CP}^n)^{\iota}` ({name}`TauCeti.ComplexProjectiveSpace.TorusBorel`)
are related by the stage inclusions $`ET_n \times_T M \to ET_{n+1} \times_T M`,
$`[x, v] \mapsto [x, v]` ({name}`TauCeti.ComplexProjectiveSpace.torusBorelInclusion`). This file
proves that these inclusions are $`(2n + 1)`-connected
({forward}`TauCeti.ComplexProjectiveSpace.isNConnected_torusBorelInclusion`).

The stage inclusion is the inclusion of the part of $`ET_{n+1} \times_T M` over
$`(CP^n)^{\iota} \subseteq (CP^{n+1})^{\iota}`
({name}`TauCeti.ComplexProjectiveSpace.range_torusBorelInclusion`). The projection
$`ET_{n+1} \times_T M \to (CP^{n+1})^{\iota}` is a fibre bundle, hence a Serre fibration, and the
coordinatewise inclusion $`(CP^n)^{\iota} \to (CP^{n+1})^{\iota}` is $`(2n + 1)`-connected, as a
product of the $`(2n + 1)`-connected inclusions $`CP^n \to CP^{n+1}`
({name}`TauCeti.ComplexProjectiveSpace.isNConnected_inclusion`,
{name}`ContinuousMap.IsNConnected.piMap`). Restricting a Serre fibration over an $`n`-connected
inclusion of subspaces gives an $`n`-connected inclusion of total spaces
({name}`TauCeti.TopCat.isNConnected_inclusion_preimage`).

Consequently, for every ring $`R` and every module $`A` of coefficients, restriction along the stage
inclusion is an isomorphism $`H^m(ET_{n+1} \times_T M; A) \cong H^m(ET_n \times_T M; A)` for
$`m \le 2n`
({forward}`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_torusBorelInclusion`), and
injective for $`m = 2n + 1`
({forward}`TauCeti.ComplexProjectiveSpace.mono_singularCohomologyMap_torusBorelInclusion`). So in
each degree $`m` the cohomology of the finite Borel constructions is constant from the stage $`n`
with $`m \le 2n` on. This common value is the standard model of the equivariant cohomology
$`H_T^m(M; A)` of $`M`; this file neither defines $`H_T^*` nor compares it with the cohomology of a
colimit or of $`ET \times_T M`. Every $`M` is allowed, with no hypothesis on its cohomology or on
the action.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.isNConnected_torusBorelInclusion`: the stage inclusion
  $`ET_n \times_T M \to ET_{n+1} \times_T M` is $`(2n + 1)`-connected.
* {forward}`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_torusBorelInclusion`: it
  induces isomorphisms on cohomology in degrees $`m \le 2n`.
* {forward}`TauCeti.ComplexProjectiveSpace.mono_singularCohomologyMap_torusBorelInclusion`: it
  induces injections on cohomology in degrees $`m \le 2n + 1`.

## References

* A. Borel, _Seminar on Transformation Groups_, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set Topology

universe u

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type u} [Finite ι] {n : ℕ} {M : Type u} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

omit [Finite ι] in
/-- The coordinatewise inclusion $`(CP^n)^{\iota} \to (CP^{n+1})^{\iota}` is $`(2n + 1)`-connected,
as the inclusion of its range. -/
private theorem isNConnected_inclusion_range_piMap_inclusion :
    (ContinuousMap.inclusion (subset_univ (range
      (ContinuousMap.piMap fun _ : ι ↦ inclusion n)))).IsNConnected (2 * n + 1) := by
  refine (ContinuousMap.isNConnected_iff_isNConnected_inclusion
    (IsClosedEmbedding.piMap fun _ : ι ↦ isClosedEmbedding_inclusion n).isEmbedding rfl _ rfl).1 ?_
  exact ContinuousMap.IsNConnected.piMap fun _ ↦ isNConnected_inclusion n

variable (ι n M) in
/-- *The stage inclusions of the finite Borel constructions are $`(2n + 1)`-connected.* The
inclusion $`ET_n \times_T M \to ET_{n+1} \times_T M`, $`[x, v] \mapsto [x, v]`, of the {lean}`n`-th
finite Borel construction of a torus space {lean}`M` into the next one is a $`(2n + 1)`-connected
map. -/
theorem isNConnected_torusBorelInclusion :
    (⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩ :
      C(TotalSpace M (TorusBorel ι n M), TotalSpace M (TorusBorel ι (n + 1) M))).IsNConnected
        (2 * n + 1) := by
  let S := range (ContinuousMap.piMap fun _ : ι ↦ inclusion n)
  have hp := TauCeti.TopCat.mem_serreFibrations_proj M (TorusBorel ι (n + 1) M)
  -- The part of `ETₙ₊₁ ×_T M` over `S` is `(2n + 1)`-connected in the whole Borel construction.
  have h := TauCeti.TopCat.isNConnected_inclusion_preimage hp (subset_univ S)
    isNConnected_inclusion_range_piMap_inclusion
  -- The stage inclusion is an embedding onto the part over `S`.
  exact (ContinuousMap.isNConnected_iff_isNConnected_inclusion
    isClosedEmbedding_torusBorelInclusion.isEmbedding range_torusBorelInclusion _
    preimage_univ).2 h

variable {R : Type u} [Ring R] {k : Type*} [Ring k] [Linear k (ModuleCat.{u} R)]
  {A : ModuleCat.{u} R}

variable (R k A) in
/-- *The cohomology of the finite Borel constructions stabilizes.* Restriction along the stage
inclusion $`ET_n \times_T M \to ET_{n+1} \times_T M` is an isomorphism
$`H^m(ET_{n+1} \times_T M; A) \cong H^m(ET_n \times_T M; A)` in every degree $`m \le 2n`, for every
coefficient ring {lean}`R` and every {lean}`R`-module {lean}`A`.
-/
theorem isIso_singularCohomologyMap_torusBorelInclusion {m : ℕ} (hm : m ≤ 2 * n) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) m) :=
  (isNConnected_torusBorelInclusion ι n M).isIso_singularCohomologyMap R k A (by omega)

variable (R k A) in
/-- Restriction along the stage inclusion $`ET_n \times_T M \to ET_{n+1} \times_T M` is injective on
cohomology in every degree $`m \le 2n + 1`. -/
theorem mono_singularCohomologyMap_torusBorelInclusion {m : ℕ} (hm : m ≤ 2 * n + 1) :
    Mono (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) m) :=
  (isNConnected_torusBorelInclusion ι n M).mono_singularCohomologyMap R k A hm

end TauCeti.ComplexProjectiveSpace
