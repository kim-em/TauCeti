/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Kaehler.Lift
public import TauCeti.RingTheory.Huber.NoetherianType.Basic

import TauCeti.RingTheory.Huber.NoetherianType.ModuleTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Universal lift into finite modules

When $`B` is a complete Hausdorff Huber ring of noetherian type and $`A \to B` is adic, every finite
$`B`-module $`N` carrying its natural $`B`-module topology is complete, Hausdorff, and
nonarchimedean
({name (full := TauCeti.Huber.IsNoetherianType.complete_t2_nonarchimedean_of_isModuleTopology)}`IsNoetherianType.complete_t2_nonarchimedean_of_isModuleTopology`).
Specializing {name}`Derivation.liftContinuousKaehlerDifferential` yields
{forward}`Derivation.liftContinuousKaehlerDifferentialOfFinite`, lifting any continuous
$`A`-derivation $`\delta : B \to N` to a $`B`-linear map $`\Omega^{c}_{B/A} \to N`.

## References

* R. Huber, _Étale cohomology of rigid analytic varieties and adic spaces_, Aspects of
  Mathematics E30 (1996), §1.6, Definition 1.6.1 and (1.6.2)(ii).
-/

public section

namespace Derivation

open TauCeti.Huber ContinuousKaehlerDifferential

section FiniteTarget

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace A]
  [IsTopologicalRing A] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
  [CompleteSpace B] [T0Space B] [IsAdicHom (algebraMap A B)]
  [IsHuberRing B] [IsNoetherianType B]
  {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [Module.Finite B N] [TopologicalSpace N] [IsModuleTopology B N]

private noncomputable def liftContinuousKaehlerDifferentialOfFiniteAux
    (δ : Derivation A B N) (hδ : Continuous δ) :
    {l : ContinuousKaehlerDifferential A B →ₗ[B] N // ∀ b, l (D A B b) = δ b} := by
  letI := IsModuleTopology.isTopologicalAddGroup B N
  letI := IsTopologicalAddGroup.rightUniformSpace N
  obtain ⟨_, _, _, _⟩ :=
    IsNoetherianType.complete_t2_nonarchimedean_of_isModuleTopology (A := B) (M := N)
  exact ⟨(δ.liftContinuousKaehlerDifferential hδ).toLinearMap,
    δ.liftContinuousKaehlerDifferential_comp_D hδ⟩

/-- *Universal lift into a finite {lean}`B`-module with its natural topology* (Huber 1996, §1.6,
Definition 1.6.1 and (1.6.2)(ii)): any continuous {lean}`A`-derivation $`\delta : B \to N` lifts to
$`\Omega^{c}_{B/A} \to N`. -/
noncomputable def liftContinuousKaehlerDifferentialOfFinite
    (δ : Derivation A B N) (hδ : Continuous δ) :
    ContinuousKaehlerDifferential A B →ₗ[B] N :=
  (liftContinuousKaehlerDifferentialOfFiniteAux δ hδ).val

/-- Evaluating {lean}`δ.liftContinuousKaehlerDifferentialOfFinite hδ` on $`d(b)` ({lean}`D A B b`)
recovers {lean}`δ b`.
-/
@[simp] theorem liftContinuousKaehlerDifferentialOfFinite_comp_D
    (δ : Derivation A B N) (hδ : Continuous δ) (b : B) :
    δ.liftContinuousKaehlerDifferentialOfFinite hδ (D A B b) = δ b :=
  (liftContinuousKaehlerDifferentialOfFiniteAux δ hδ).property b

/-- Precomposing {lean}`δ.liftContinuousKaehlerDifferentialOfFinite hδ` with {lean}`D A B` recovers
{lean}`δ`. -/
@[simp] theorem liftContinuousKaehlerDifferentialOfFinite_comp
    (δ : Derivation A B N) (hδ : Continuous δ) :
    (δ.liftContinuousKaehlerDifferentialOfFinite hδ).compDer (D A B) = δ := by
  ext b; exact δ.liftContinuousKaehlerDifferentialOfFinite_comp_D hδ b

end FiniteTarget

end Derivation
