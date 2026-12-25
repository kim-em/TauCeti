/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import scripts.DocRoles

set_option doc.verso true

/-!
# Conductor ideal of a finite adele

For any number field $`K` and finite adele $`b \in \mathbb{A}_f`, the conductor ideal
{forward}`TauCeti.finiteAdeleConductor`
$`I(b) = \{v \in \hat{O} : \forall r \in \hat{O},\ \psi_f(b v r) = 1\}` is the largest ideal of
the integral finite adeles $`\hat{O} = \operatorname{integralAdeles}(\mathcal{O}_K, K)` on which
$`v \mapsto \psi_f(b v)` is trivial. It is open in {forward_lean}`Ô`
({forward}`TauCeti.isOpen_finiteAdeleConductor`) and therefore has finite index in {forward_lean}`Ô`
({forward}`TauCeti.cardQuot_finiteAdeleConductor_ne_zero`).

## Main definitions and results

* {forward}`TauCeti.finiteAdeleConductor`: the conductor ideal $`I(b)` of $`b : \mathbb{A}^f[K]` in
  {forward_lean}`Ô`.
* {forward}`TauCeti.mem_finiteAdeleConductor_iff`: membership characterization of
  {forward_lean (ns := TauCeti)}`finiteAdeleConductor K b`.
* {forward}`TauCeti.isOpen_finiteAdeleConductor`: {forward}`TauCeti.finiteAdeleConductor` of $`K`
  and $`b` is open in {forward_lean}`Ô`.
* {forward}`TauCeti.cardQuot_finiteAdeleConductor_ne_zero`: {forward}`TauCeti.finiteAdeleConductor`
  of $`K` and $`b` has nonzero finite quotient cardinality {name}`Submodule.cardQuot`.

## Provenance

Adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
Anthropic PBC), grh/src/Lib/SiegelWeil/Mass.lean, generalized here to arbitrary number fields $`K`
and arbitrary finite adeles $`b : \mathbb{A}^f[K]`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K]

/-- The largest ideal of $`\hat{O} = \operatorname{integralAdeles}(\mathcal{O}_K, K)` on which
$`v \mapsto \psi_f(b v)` is trivial:
$`v \in \operatorname{finiteAdeleConductor}(K, b) \iff \forall r \in \hat{O}, \psi_f(b(v r)) = 1`.
-/
def finiteAdeleConductor (b : 𝔸ᶠ[K]) : Ideal (integralAdeles (𝓞 K) K) :=
  ((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).characterAnnihilator
    (finiteAdeleAddChar K) (LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K])).comap
    ((LinearMap.mulLeft (integralAdeles (𝓞 K) K) b).comp
      (Algebra.linearMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]))

variable {K}

/-- Membership in {lean}`finiteAdeleConductor K b`. -/
@[simp]
theorem mem_finiteAdeleConductor_iff {b : 𝔸ᶠ[K]} {v : integralAdeles (𝓞 K) K} :
    v ∈ finiteAdeleConductor K b ↔
      ∀ r : integralAdeles (𝓞 K) K,
        finiteAdeleAddChar K (b * ((v : 𝔸ᶠ[K]) * (r : 𝔸ᶠ[K]))) = 1 := by
  simp only [finiteAdeleConductor, Submodule.mem_comap, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Algebra.linearMap_apply, Submodule.mem_characterAnnihilator,
    Submodule.mem_one, LinearMap.mul_apply', Subalgebra.algebraMap_apply]
  constructor
  · intro h r
    convert h (r : 𝔸ᶠ[K]) ⟨r, rfl⟩ using 2
    ring
  · rintro h _ ⟨r, rfl⟩
    convert h r using 2
    ring

/-- The conductor ideal {lean}`finiteAdeleConductor K b` is open in {forward_lean}`Ô`. -/
theorem isOpen_finiteAdeleConductor (b : 𝔸ᶠ[K]) :
    IsOpen (finiteAdeleConductor K b : Set (integralAdeles (𝓞 K) K)) := by
  have h1 : ((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).toAddSubgroup : Set 𝔸ᶠ[K]) =
      (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
    ext x
    simp [Submodule.mem_one]
  have hA : IsOpen (((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).characterAnnihilator
      (finiteAdeleAddChar K) (LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K]) : Set 𝔸ᶠ[K])) := by
    rw [Submodule.coe_characterAnnihilator]
    have hA' := AddSubgroup.isOpen_characterAnnihilator
      (U := (1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).toAddSubgroup)
      (ψ := finiteAdeleAddChar K) (L := LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K])
      (h1.symm ▸ isCompact_integralAdeles)
      ((continuous_finiteAdeleAddChar.comp continuous_mul).congr fun _ ↦ by simp)
    rwa [AddSubgroup.coe_characterAnnihilator] at hA'
  exact hA.preimage (continuous_const.mul continuous_subtypeVal)

/-- The conductor ideal {lean}`finiteAdeleConductor K b` has finite (nonzero) index in
{forward_lean}`Ô`. -/
theorem cardQuot_finiteAdeleConductor_ne_zero (b : 𝔸ᶠ[K]) :
    (finiteAdeleConductor K b).cardQuot ≠ 0 := by
  have : CompactSpace (integralAdeles (𝓞 K) K) :=
    isCompact_iff_compactSpace.mp isCompact_integralAdeles
  have : Finite (integralAdeles (𝓞 K) K ⧸ finiteAdeleConductor K b) :=
    AddSubgroup.quotient_finite_of_isOpen (finiteAdeleConductor K b).toAddSubgroup
      (isOpen_finiteAdeleConductor b)
  rw [Submodule.cardQuot_apply]
  exact Nat.card_pos.ne'

end TauCeti
