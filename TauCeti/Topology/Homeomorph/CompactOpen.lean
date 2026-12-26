/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.CompactOpen
import scripts.DocRoles

set_option doc.verso true

/-!
# The compact-open topology on homeomorphisms

Give $`X \simeq_{t} Y` the topology induced by $`f \mapsto (f, f^{-1})` into
$`C(X, Y) \times C(Y, X)`, with the compact-open topology on each factor. Inversion
$`(X \simeq_{t} Y) \to (Y \simeq_{t} X)` is continuous because it swaps the two factors, and
composition $`(X \simeq_{t} Y) \times (Y \simeq_{t} Z) \to (X \simeq_{t} Z)` is continuous for
locally compact $`Y` because composition is continuous on $`C(X, Y) \times C(Y, Z)`
({name}`ContinuousMap.continuous_comp'`). So for locally compact $`X` the homeomorphism group
$`X \simeq_{t} X` is a topological group ({forward}`TauCeti.instIsTopologicalGroupHomeomorph`).

## Main definitions

* {forward}`TauCeti.instTopologicalSpaceHomeomorph`: the topology on $`X \simeq_{t} Y` induced by
  $`f \mapsto (f, f^{-1})`.

## Main results

* {forward}`TauCeti.continuous_homeomorph_iff`: a map into $`X \simeq_{t} Y` is continuous exactly
  when it and its pointwise inverse are continuous into $`C(X, Y)` and $`C(Y, X)`.
* {forward}`TauCeti.continuous_homeomorph_symm`, {forward}`TauCeti.continuous_homeomorph_trans`:
  inversion, and composition through a locally compact space, are continuous;
  {forward}`Continuous.homeomorph_trans` is the pointwise form, for {tactic}`fun_prop`.
* {forward}`TauCeti.instContinuousEvalHomeomorph`: the exponential law, evaluation
  $`(X \simeq_{t} Y) \times X \to Y` is jointly continuous for locally compact $`X`, so Mathlib's
  {name}`Continuous.eval` applies to families of homeomorphisms;
  {forward}`TauCeti.instContinuousEvalConstHomeomorph` is its hypothesis-free version at a fixed
  point.
* {forward}`TauCeti.instIsTopologicalGroupHomeomorph`: for locally compact $`X`, $`X \simeq_{t} X`
  is a topological group.

## References

* B. Farb and D. Margalit, _A Primer on Mapping Class Groups_, Princeton University Press (2012),
  Ch. 1, §1.4.
-/

public section

namespace TauCeti

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The *compact-open topology on homeomorphisms* {lean}`X ≃ₜ Y`: the topology induced by
$`f \mapsto (f, f^{-1})` into $`C(X, Y) \times C(Y, X)`, each factor with the compact-open topology.
-/
instance instTopologicalSpaceHomeomorph : TopologicalSpace (X ≃ₜ Y) :=
  .induced (fun f ↦ (f.toContinuousMap, f.symm.toContinuousMap)) inferInstance

/-- The topology on {lean}`X ≃ₜ Y` is induced by $`f \mapsto (f, f^{-1})`. -/
theorem isInducing_homeomorph_toContinuousMap_prod :
    Topology.IsInducing fun f : X ≃ₜ Y ↦ (f.toContinuousMap, f.symm.toContinuousMap) :=
  ⟨rfl⟩

/-- A map into {lean}`X ≃ₜ Y` is continuous exactly when it and its pointwise inverse are continuous
into $`C(X, Y)` and $`C(Y, X)`. -/
theorem continuous_homeomorph_iff {g : Z → X ≃ₜ Y} :
    Continuous g ↔
      Continuous (fun z ↦ (g z).toContinuousMap) ∧
        Continuous (fun z ↦ (g z).symm.toContinuousMap) := by
  rw [isInducing_homeomorph_toContinuousMap_prod.continuous_iff, continuous_prodMk]
  rfl

/-- The inclusion {lean}`X ≃ₜ Y → C(X, Y)` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_toContinuousMap :
    Continuous fun f : X ≃ₜ Y ↦ f.toContinuousMap :=
  (continuous_homeomorph_iff.1 continuous_id).1

/-- Inversion followed by the inclusion {lean}`Y ≃ₜ X → C(Y, X)` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_symm_toContinuousMap :
    Continuous fun f : X ≃ₜ Y ↦ f.symm.toContinuousMap :=
  (continuous_homeomorph_iff.1 continuous_id).2

/-- Inversion {lean}`X ≃ₜ Y → Y ≃ₜ X` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_symm : Continuous fun f : X ≃ₜ Y ↦ f.symm :=
  continuous_homeomorph_iff.2
    ⟨continuous_homeomorph_symm_toContinuousMap, continuous_homeomorph_toContinuousMap⟩

/-- Pointwise composition {lean}`fun z ↦ (f z).trans (g z)` of continuous families of homeomorphisms
is continuous when {lean}`Y` is locally compact (relative to {lean}`Z` and to {lean}`X`). -/
@[fun_prop]
theorem _root_.Continuous.homeomorph_trans [LocallyCompactPair Y Z] [LocallyCompactPair Y X]
    {T : Type*} [TopologicalSpace T] {f : T → X ≃ₜ Y} {g : T → Y ≃ₜ Z} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun t ↦ (f t).trans (g t) :=
  continuous_homeomorph_iff.2
    ⟨(continuous_homeomorph_toContinuousMap.comp hg).compCM
        (continuous_homeomorph_toContinuousMap.comp hf),
      (continuous_homeomorph_symm_toContinuousMap.comp hf).compCM
        (continuous_homeomorph_symm_toContinuousMap.comp hg)⟩

/-- Composition {lean}`(X ≃ₜ Y) × (Y ≃ₜ Z) → X ≃ₜ Z` is continuous when {lean}`Y` is locally compact
(relative to {lean}`Z` and to {lean}`X`). -/
theorem continuous_homeomorph_trans [LocallyCompactPair Y Z] [LocallyCompactPair Y X] :
    Continuous fun p : (X ≃ₜ Y) × (Y ≃ₜ Z) ↦ p.1.trans p.2 :=
  continuous_fst.homeomorph_trans continuous_snd

/-- Evaluation {lean}`X ≃ₜ Y → Y` at a fixed point is continuous, as it factors through $`C(X, Y)`.
-/
instance instContinuousEvalConstHomeomorph : ContinuousEvalConst (X ≃ₜ Y) X Y :=
  .of_continuous_forget continuous_homeomorph_toContinuousMap

/-- *Exponential law*: for {lean}`X` locally compact (relative to {lean}`Y`), evaluation
{lean}`(X ≃ₜ Y) × X → Y` is jointly continuous, as it factors through $`C(X, Y)`. This gives
{name}`Continuous.eval` (for {tactic}`fun_prop`) on families of homeomorphisms. -/
instance instContinuousEvalHomeomorph [LocallyCompactPair X Y] : ContinuousEval (X ≃ₜ Y) X Y :=
  .of_continuous_forget continuous_homeomorph_toContinuousMap

/-- *The homeomorphism group of a locally compact space is a topological group* for the
compact-open topology of $`f \mapsto (f, f^{-1})`. -/
instance instIsTopologicalGroupHomeomorph [LocallyCompactSpace X] :
    IsTopologicalGroup (X ≃ₜ X) where
  continuous_mul := continuous_homeomorph_trans.comp continuous_swap
  continuous_inv := continuous_homeomorph_symm

end TauCeti
