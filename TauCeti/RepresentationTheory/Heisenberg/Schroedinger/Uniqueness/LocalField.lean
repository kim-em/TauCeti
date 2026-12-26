/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.CharacterReflexive
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Uniqueness.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness of the smooth Schrödinger model over a nonarchimedean local field

Let $`B` be a nondegenerate bilinear form on a finite-dimensional vector space $`V` over a
nonarchimedean local field $`K` with $`2` invertible, and $`\psi` a nontrivial locally constant
character of $`K` with values in a field of characteristic zero. Lattices of $`V` and their dual
lattices give $`B` enough character-reflexive subgroups
({name}`LinearMap.BilinForm.Nondegenerate.hasCharacterReflexiveSubgroups`), so the abstract smooth
Stone–von Neumann theorem ({name}`LinearMap.nonempty_equiv_schroedingerCompactlySupported`) and its
Schur lemma
({name}`LinearMap.HasCharacterReflexiveSubgroups.exists_toLinearMap_eq_smul_id_of_isIrreducible`)
apply to the Heisenberg group of the polarization $`V \times V`.

## Main results

* {forward}`LinearMap.BilinForm.Nondegenerate.nonempty_equiv_schroedingerCompactlySupported`: an
  irreducible smooth representation with central character $`\psi` is isomorphic to the Schrödinger
  model on $`S(V)`.
* {forward}`LinearMap.BilinForm.Nondegenerate.heisenberg_exists_toLinearMap_eq_smul_id_of_isIrreducible`:
  its intertwining endomorphisms are scalars.

## References

* C. Mœglin, M.-F. Vignéras and J.-L. Waldspurger, *Correspondances de Howe sur un corps
  p-adique*, Lecture Notes in Math. 1291, Springer, 1987, Chapitre 2, I.2.
* S. Kudla, _Notes on the local theta correspondence_ (1996), I.1, Theorem 1.1.
-/

public section

noncomputable section

open Multiplicative TauCeti Representation

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

section LocalField

open ValuativeRel

variable {K V k E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [TopologicalSpace V] [ContinuousAdd V] [IsModuleTopology K V]
  [Field k] [CharZero k]
  [AddCommGroup E] [Module k E] {B : LinearMap.BilinForm K V} {ψ : AddChar K k}

/-- *Smooth Stone–von Neumann theorem over a nonarchimedean local field.* Let {lean}`B` be a
nondegenerate bilinear form on a finite-dimensional vector space {lean}`V` over a nonarchimedean
local field {lean}`K` with $`2` invertible, and {lean}`ψ` a nontrivial locally constant character of
{lean}`K` with values in a field of characteristic zero. Every irreducible smooth representation of
the Heisenberg group of the polarization $`V \times V` on which each central element $`(t, 0)` acts
by $`\psi t` is isomorphic to the Schrödinger representation on the locally constant compactly
supported functions $`V \to k`. -/
theorem BilinForm.Nondegenerate.nonempty_equiv_schroedingerCompactlySupported
    (hB : B.Nondegenerate) (hψ : IsLocallyConstant ψ) (h1 : ψ ≠ 1)
    (ρ : Representation k
      (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : K) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    Nonempty (ρ.Equiv (B.schroedingerCompactlySupported ψ k hψ
      fun y ↦ IsModuleTopology.continuous_of_linearMap (B.flip y))) := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  have : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis K V)
  exact LinearMap.nonempty_equiv_schroedingerCompactlySupported hψ _
    (hB.hasCharacterReflexiveSubgroups ((hψ.isOpen_fiber 1).mem_nhds ψ.map_zero_eq_one) h1)
    ρ hρ

omit [ContinuousAdd V] in
/-- *Schur's lemma for the Heisenberg group over a nonarchimedean local field.* Under the hypotheses
of {name}`LinearMap.BilinForm.Nondegenerate.nonempty_equiv_schroedingerCompactlySupported`, every
intertwining endomorphism of an irreducible smooth representation with central character {lean}`ψ`
is a scalar. -/
theorem BilinForm.Nondegenerate.heisenberg_exists_toLinearMap_eq_smul_id_of_isIrreducible
    (hB : B.Nondegenerate) (hψ : IsLocallyConstant ψ) (h1 : ψ ≠ 1)
    (ρ : Representation k
      (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : K) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (T : IntertwiningMap ρ ρ) : ∃ c : k, T.toLinearMap = c • LinearMap.id := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  exact (hB.hasCharacterReflexiveSubgroups ((hψ.isOpen_fiber 1).mem_nhds ψ.map_zero_eq_one)
    h1).exists_toLinearMap_eq_smul_id_of_isIrreducible ρ hρ T

end LocalField

end LinearMap
