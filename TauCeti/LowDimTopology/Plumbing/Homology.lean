/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Plumbing.Differential
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Finsupp.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattice homology over $`\mathbb{F}_2[U]`

This file packages the characteristic-two plumbing-lattice differential as a short complex and
defines its homology. For a plumbing graph $`P` and characteristic covector $`k`, the same weighted
differential occurs on both sides of the short complex

{forward_lean (ns := TauCeti.PlumbingGraph)}`PlumbingChain V → PlumbingChain V → PlumbingChain V`.

The relation $`\partial^2 = 0` proved in {module}`TauCeti.LowDimTopology.Plumbing.Differential`
makes this a short complex. Its homology is therefore the kernel of the differential modulo its
range, with coefficients in $`\mathbb{F}_2[U]`.

The construction deliberately uses Mathlib's {name}`CategoryTheory.ShortComplex` homology API. Thus
its existing {name}`CategoryTheory.ShortComplex.cycles`,
{name}`CategoryTheory.ShortComplex.homologyπ`, and homology-map interfaces apply directly, without a
parallel plumbing-specific quotient API.

This is the ungraded total module obtained from all cubical dimensions; the cubical and weight
gradings, integral signs, the $`\mathbb{H}^0` variant, and invariance under Neumann moves are not
treated here. For the zero-vertex plumbing the differential is zero, so its homology is canonically
isomorphic to its whole chain module.

## Main definitions

* {forward}`TauCeti.PlumbingGraph.latticeShortComplex`: the short complex with the lattice
  differential in both positions.
* {forward}`TauCeti.PlumbingGraph.latticeShortComplex_exact_iff_range_eq_ker`: that short complex is
  exact exactly when the boundaries of the lattice differential are all of its cycles.
* {forward}`TauCeti.PlumbingGraph.latticeShortComplex_eq_shortComplex`: it is the short complex
  {name}`LinearMap.shortComplex` of the lattice differential, so {name}`LinearMap.homologyIso`
  identifies its homology with the concrete homology $`\ker \partial / im \partial`.
* {forward}`TauCeti.PlumbingGraph.latticeHomology`: its canonical $`\mathbb{F}_2[U]`-module
  homology.
* {forward}`TauCeti.PlumbingGraph.latticeHomologyCycleMap`: the map taking a coefficient to the
  homology class of its multiple of a fixed cycle.
* {forward}`TauCeti.PlumbingGraph.latticeHomologyCycleMap_surjective`: that map is surjective as
  soon as every cycle differs from a multiple of the fixed cycle by a boundary.
* {forward}`TauCeti.PlumbingGraph.latticeHomologyIsoChainOfIsEmpty`: the homology of a zero-vertex
  plumbing is its full chain module.
* {forward}`TauCeti.PlumbingGraph.latticeHomologyIsoCoefficientOfIsEmpty`: that chain module has one
  generator, so the homology is a universe-lifted copy of $`\mathbb{F}_2[U]`.

## References

The weighted cubical differential is the characteristic-two reduction of that of A. Némethi,
[arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Section 3.
-/

public section

namespace TauCeti

open CategoryTheory

namespace PlumbingGraph

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The short complex whose two maps are the characteristic-two lattice differential.

The three objects are the total plumbing-chain module on all cubical dimensions. The short-complex
condition is exactly {name}`latticeDifferential_comp_self`. -/
noncomputable def latticeShortComplex
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    ShortComplex (ModuleCat PlumbingCoefficient) :=
  ShortComplex.moduleCatMk (P.latticeDifferential k) (P.latticeDifferential k)
    (P.latticeDifferential_comp_self k)

/-- The left object of the lattice short complex is the plumbing-chain module. -/
@[simp]
theorem latticeShortComplex_X₁ (P : PlumbingGraph V) (k : P.characteristicVectors) :
    (P.latticeShortComplex k).X₁ =
      ModuleCat.of PlumbingCoefficient (PlumbingChain V) := (rfl)

/-- The middle object of the lattice short complex is the plumbing-chain module. -/
@[simp]
theorem latticeShortComplex_X₂ (P : PlumbingGraph V) (k : P.characteristicVectors) :
    (P.latticeShortComplex k).X₂ =
      ModuleCat.of PlumbingCoefficient (PlumbingChain V) := (rfl)

/-- The right object of the lattice short complex is the plumbing-chain module. -/
@[simp]
theorem latticeShortComplex_X₃ (P : PlumbingGraph V) (k : P.characteristicVectors) :
    (P.latticeShortComplex k).X₃ =
      ModuleCat.of PlumbingCoefficient (PlumbingChain V) := (rfl)

/-- The left map of the lattice short complex is the lattice differential. -/
@[simp]
theorem latticeShortComplex_f (P : PlumbingGraph V) (k : P.characteristicVectors) :
    HEq (P.latticeShortComplex k).f
      (ModuleCat.ofHom (P.latticeDifferential k)) := (HEq.rfl)

/-- The right map of the lattice short complex is the lattice differential. -/
@[simp]
theorem latticeShortComplex_g (P : PlumbingGraph V) (k : P.characteristicVectors) :
    HEq (P.latticeShortComplex k).g
      (ModuleCat.ofHom (P.latticeDifferential k)) := (HEq.rfl)

/-- Exactness of the lattice short complex says exactly that the boundaries of the lattice
differential are all of its cycles.

This is the chain-level reading of the vanishing of lattice homology. It has to be stated here: the
body of {name}`latticeShortComplex` is not exposed, so a downstream file cannot see that its three
objects and two maps are the plumbing-chain module and the lattice differential, and hence cannot
apply {name}`ShortComplex.moduleCat_exact_iff_range_eq_ker` to it. -/
theorem latticeShortComplex_exact_iff_range_eq_ker (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    (P.latticeShortComplex k).Exact ↔
      LinearMap.range (P.latticeDifferential k) = LinearMap.ker (P.latticeDifferential k) :=
  ShortComplex.moduleCat_exact_iff_range_eq_ker _

/-- The lattice short complex is the short complex {name}`LinearMap.shortComplex` of the square-zero
lattice differential. So {name}`LinearMap.homologyIso` identifies lattice homology with the concrete
homology $`\ker \partial / im \partial` ({name}`LinearMap.homology`) of the differential. -/
theorem latticeShortComplex_eq_shortComplex (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.latticeShortComplex k =
      (P.latticeDifferential k).shortComplex (P.latticeDifferential_comp_self k) :=
  (rfl)

/-- The characteristic-two lattice homology module: the homology of the weighted
plumbing-lattice short complex.

This is Mathlib's canonical homology object, so the generic {name}`ShortComplex.cycles`,
{name}`ShortComplex.homologyπ`, and homology-map API can be used directly via
{forward}`latticeHomology_def`. -/
noncomputable def latticeHomology
    (P : PlumbingGraph V) (k : P.characteristicVectors) : ModuleCat PlumbingCoefficient :=
  (P.latticeShortComplex k).homology

/-- Lattice homology is the canonical homology object of the lattice short complex. -/
@[simp]
theorem latticeHomology_def (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.latticeHomology k = (P.latticeShortComplex k).homology := by
  unfold latticeHomology
  rfl

/-- The linear map sending $`a : \mathbb{F}_2[U]` to the homology class of $`a \cdot c`, for a
lattice cycle {lean}`c`. -/
noncomputable def latticeHomologyCycleMap (P : PlumbingGraph V) (k : P.characteristicVectors)
    (c : PlumbingChain V) (hc : P.latticeDifferential k c = 0) :
    PlumbingCoefficient →ₗ[PlumbingCoefficient] P.latticeHomology k :=
  (P.latticeShortComplex k).moduleCatCycleMap ⟨c, hc⟩

/-- A coefficient maps to zero under {name}`latticeHomologyCycleMap` exactly when its multiple of
the cycle is a boundary. -/
@[simp]
theorem latticeHomologyCycleMap_apply_eq_zero_iff (P : PlumbingGraph V)
    (k : P.characteristicVectors) (c : PlumbingChain V)
    (hc : P.latticeDifferential k c = 0) (a : PlumbingCoefficient) :
    P.latticeHomologyCycleMap k c hc a = 0 ↔
      a • c ∈ LinearMap.range (P.latticeDifferential k) :=
  (P.latticeShortComplex k).moduleCatCycleMap_apply_eq_zero_iff ⟨c, hc⟩ a

/-- A cycle whose class generates lattice homology: if every cycle differs from a multiple of
{lean}`c` by a boundary, then {name}`latticeHomologyCycleMap` is surjective.

Like {name}`latticeHomologyCycleMap_apply_eq_zero_iff`, this has to be stated here: the body of
{name}`latticeShortComplex` is not exposed, so a downstream file cannot see that it is the lattice
differential in both positions, and hence cannot apply
{name}`CategoryTheory.ShortComplex.moduleCatCycleMap_surjective` to it. -/
theorem latticeHomologyCycleMap_surjective (P : PlumbingGraph V)
    (k : P.characteristicVectors) (c : PlumbingChain V)
    (hc : P.latticeDifferential k c = 0)
    (hgen : ∀ z : PlumbingChain V, P.latticeDifferential k z = 0 →
      ∃ a : PlumbingCoefficient, z - a • c ∈ LinearMap.range (P.latticeDifferential k)) :
    Function.Surjective (P.latticeHomologyCycleMap k c hc) :=
  (P.latticeShortComplex k).moduleCatCycleMap_surjective ⟨c, hc⟩
    fun z => hgen z.val z.property

/-- The characteristic-two lattice homology of a zero-vertex plumbing is canonically isomorphic
to its whole plumbing-chain module. -/
noncomputable def latticeHomologyIsoChainOfIsEmpty [IsEmpty V]
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.latticeHomology k ≅ ModuleCat.of PlumbingCoefficient (PlumbingChain V) := by
  let S := P.latticeShortComplex k
  have hf : S.f = 0 := by
    have h := P.latticeShortComplex_f k
    rw [P.latticeDifferential_eq_zero_of_isEmpty k] at h
    exact eq_of_heq h
  have hg : S.g = 0 := by
    have h := P.latticeShortComplex_g k
    rw [P.latticeDifferential_eq_zero_of_isEmpty k] at h
    exact eq_of_heq h
  exact (S.asIsoHomologyπ hf).symm ≪≫ S.cyclesIsoX₂ hg

/-- The characteristic-two lattice homology of a zero-vertex plumbing is a universe-lifted copy
of the coefficient module $`\mathbb{F}_2[U]`. -/
noncomputable def latticeHomologyIsoCoefficientOfIsEmpty [IsEmpty V]
    (P : PlumbingGraph V) (k : P.characteristicVectors) :
    P.latticeHomology k ≅
      ModuleCat.of PlumbingCoefficient (ULift.{u} PlumbingCoefficient) := by
  let C : PlumbingCube V := { base := isEmptyElim, directions := ∅ }
  letI : Subsingleton (PlumbingCube V) :=
    ⟨fun A B => PlumbingCube.ext (Subsingleton.elim A.base B.base)
      (Subsingleton.elim A.directions B.directions)⟩
  exact P.latticeHomologyIsoChainOfIsEmpty k ≪≫
    ((Finsupp.uniqueLinearEquiv PlumbingCoefficient PlumbingCoefficient C).trans
      ULift.moduleEquiv.symm).toModuleIso

end PlumbingGraph

end TauCeti
