/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.External
public import TauCeti.RepresentationTheory.RepresentationRing.LinearCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# The representation ring of the cyclic group of order two

Let {forward_lean}`C₂ = Multiplicative (ZMod 2)`, a finite discrete group, and let $`\sigma` be the
class in its representation ring $`R(C_2) = `
{lean}`TauCeti.contRepRing ℂ (Multiplicative (ZMod 2))` of the sign line, on which the generator
acts by $`-1` ({name}`TauCeti.cyclicTwoSign`). This file computes
$`R(C_2) \simeq_{+*} \mathbb{Z}[X] / (X^2 - 1)`, with $`\sigma` corresponding to the root $`X`
({forward}`TauCeti.contRepRingCyclicTwoEquiv`). The representation ring is the integral group ring
of the character group of $`C_2` ({name}`TauCeti.repRingLinearCharacterEquiv`), the character group
is isomorphic to $`C_2` itself with the sign character as generator
({name}`TauCeti.cyclicTwoSignPowEquiv`), and $`\mathbb{Z}[C_2] \cong \mathbb{Z}[X] / (X^2 - 1)`
({name}`TauCeti.RootsOfUnityGroup.adjoinRootEquiv`). In particular $`R(C_2)` has rank $`2`
({forward}`TauCeti.finrank_contRepRing_cyclicTwo`).

Its external product with itself lands in $`R(C_2 \times C_2)`, of rank $`4`
({forward}`TauCeti.finrank_contRepRing_cyclicTwo_prod`), and the four external products
$`\sigma^i \boxtimes \sigma^j`, $`i, j < 2`, form a $`\mathbb{Z}`-basis of it
({forward}`TauCeti.contRepRingCyclicTwoProdBasis`).

## Main definitions

* {forward}`TauCeti.contRepRingCyclicTwoEquiv`: the ring isomorphism
  $`R(C_2) \simeq_{+*} \mathbb{Z}[X] / (X^2 - 1)`.
* {forward}`TauCeti.contRepRingCyclicTwoProdBasis`: the basis $`\sigma^i \boxtimes \sigma^j` of
  $`R(C_2 \times C_2)`.

## Main statements

* {forward}`TauCeti.contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign` and
  {forward}`TauCeti.contRepRingCyclicTwoEquiv_symm_root`: the class of the sign line corresponds to
  the root $`X`.
* {forward}`TauCeti.finrank_contRepRing_cyclicTwo` and
  {forward}`TauCeti.finrank_contRepRing_cyclicTwo_prod`: the ranks $`2` and $`4`.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Springer GTM 42 (1977), §3.1 and §9.1.
* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS 34 (1968), §2, for the representation ring as
  the coefficient ring of equivariant K-theory.
-/

public section

open Polynomial

namespace TauCeti

/-- The two linear characters of $`C_2` are $`\operatorname{sign}^0 = 1` and
$`\operatorname{sign}^1 = \operatorname{sign}`. -/
private noncomputable def finTwoEquiv : Fin 2 ≃ (Multiplicative (ZMod 2) →* ℂˣ) :=
  (ZMod.finEquiv 2).toEquiv.trans
    (Multiplicative.ofAdd.trans (cyclicTwoSignPowEquiv ℂ).toEquiv)

private theorem finTwoEquiv_apply (i : Fin 2) : finTwoEquiv i = cyclicTwoSign ℂˣ ^ (i : ℕ) := by
  fin_cases i <;> ext <;> simp [finTwoEquiv]

/-- *The representation ring of the cyclic group of order two is
$`\mathbb{Z}[\sigma] / (\sigma^2 - 1)`.* The representation ring $`R(C_2)` of continuous
finite-dimensional complex representations of the discrete group {lean}`Multiplicative (ZMod 2)` is
isomorphic to $`\mathbb{Z}[X] / (X^2 - 1)`, the class of the sign line corresponding to the root
{name}`X` ({forward}`TauCeti.contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign`). -/
noncomputable def contRepRingCyclicTwoEquiv :
    contRepRing ℂ (Multiplicative (ZMod 2)) ≃+* AdjoinRoot (X ^ 2 - 1 : ℤ[X]) :=
  ((contRepRingEquivRepRing ℂ _).trans (repRingLinearCharacterEquiv ℂ _).symm).trans
    ((MonoidAlgebra.mapDomainRingEquiv (M := Multiplicative (ZMod 2) →* ℂˣ) ℤ
        (cyclicTwoSignPowEquiv ℂ).symm).trans
      (RootsOfUnityGroup.adjoinRootEquiv 2).symm.toRingEquiv)

/-- {name}`TauCeti.contRepRingCyclicTwoEquiv` sends the class of the sign line
{lean}`FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ)` to the root {name}`X`. -/
@[simp]
theorem contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign :
    contRepRingCyclicTwoEquiv (SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
        FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2)))) =
      AdjoinRoot.root _ := by
  simp [contRepRingCyclicTwoEquiv]

/-- The inverse of {name}`TauCeti.contRepRingCyclicTwoEquiv` sends the root {name}`X` to the class
of the sign line {lean}`FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ)`. -/
@[simp]
theorem contRepRingCyclicTwoEquiv_symm_root :
    contRepRingCyclicTwoEquiv.symm (AdjoinRoot.root _) =
      SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
        FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2))) := by
  rw [RingEquiv.symm_apply_eq, contRepRingCyclicTwoEquiv_of_ofLinearCharacter_cyclicTwoSign]

/-- *$`R(C_2)` has rank $`2`.* -/
theorem finrank_contRepRing_cyclicTwo :
    Module.finrank ℤ (contRepRing ℂ (Multiplicative (ZMod 2))) = 2 := by
  simp [finrank_contRepRing_eq_natCard]

/-- *$`R(C_2 \times C_2)` has rank $`4`.* -/
theorem finrank_contRepRing_cyclicTwo_prod :
    Module.finrank ℤ
      (contRepRing ℂ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 4 := by
  simp [finrank_contRepRing_eq_natCard]

/-- *The external products $`\sigma^i \boxtimes \sigma^j` form a $`\mathbb{Z}`-basis of
$`R(C_2 \times C_2)`*, where $`\sigma` is the class of the sign line and $`i, j < 2`
({forward}`TauCeti.contRepRingCyclicTwoProdBasis_apply`). -/
noncomputable def contRepRingCyclicTwoProdBasis :
    Module.Basis (Fin 2 × Fin 2) ℤ
      (contRepRing ℂ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
  ((repRingLinearCharacterProdBasis ℂ _ _).reindex
    (finTwoEquiv.prodCongr finTwoEquiv).symm).map
      (contRepRingEquivRepRing ℂ _).symm.toAddEquiv.toIntLinearEquiv

@[simp]
theorem contRepRingCyclicTwoProdBasis_apply (i j : Fin 2) :
    contRepRingCyclicTwoProdBasis (i, j) =
      contRepRingExternalTensor ℂ _ _
        (SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
          FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2))) ^
            (i : ℕ))
        (SplitK0.of (⟨FDRep.ofLinearCharacter (cyclicTwoSign ℂˣ),
          FDRep.isContinuous_of_discreteTopology _⟩ : ContFDRep ℂ (Multiplicative (ZMod 2))) ^
            (j : ℕ)) := by
  apply (contRepRingEquivRepRing ℂ _).injective
  simp [contRepRingCyclicTwoProdBasis, contRepRingToRepRing_contRepRingExternalTensor,
    contRepRingToRepRing_of, finTwoEquiv_apply, ← of_ofLinearCharacter_pow,
    repRingExternalTensor_of_ofLinearCharacter, -repRingExternalTensor_of_of]

end TauCeti
