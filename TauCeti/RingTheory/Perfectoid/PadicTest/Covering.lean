/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
public import TauCeti.RingTheory.TestRing.SolutionClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Covering points for $`p`-adic tests

Every commutative $`R`-algebra $`B` that admits at least one $`R`-algebra homomorphism to the ring
of a $`p`-adic test over $`R` admits a weakly universal covering $`p`-adic test
$`c_0 =` {forward}`TauCeti.PadicTest.coveringTest` applied to $`p`, $`R` and hne, and a map
$`y =` {forward}`TauCeti.PadicTest.coveringMap` applied to
$`p`, $`R` and hne, an $`R`-algebra homomorphism from $`B` to the product ring of $`c_0` through
which every $`R`-algebra map from $`B` to any $`p`-adic test over $`R` factors (factorizations exist
but need not be unique).

The construction combines {name}`TauCeti.TestRing.exists_isSolutionClosed` with descent of
{forward_lean (ns := TauCeti.TestRing.IsSolutionClosed)}`IsCell` along solution-closed homomorphisms
({forward}`TauCeti.TestRing.IsSolutionClosed.isCell`): every ring homomorphism from $`B` into a cell
extends to the polynomial ring over $`B` in the variables {name}`TauCeti.TestRing.SolutionName` of
$`B` ({name}`MvPolynomial`), whose quotient by the kernel is a cell living in the same universe as
$`B`. Taking the product of all cell quotients of this polynomial ring produces the covering
$`p`-adic test {forward}`TauCeti.PadicTest.coveringTest`.

## Main definitions and results

* {forward}`TauCeti.TestRing.IsSolutionClosed.isCell`: being a cell ({name}`TauCeti.IsCell` at
  $`p`) descends along a solution-closed ring homomorphism.
* {forward}`TauCeti.PadicTest.CoveringCellIndex`: the $`u`-small family of ideals of
  the polynomial ring {name}`MvPolynomial` over $`B` in the variables
  {name}`TauCeti.TestRing.SolutionName` of $`B` whose quotients are cells at $`p`.
* {forward}`TauCeti.PadicTest.nonempty_coveringCellIndex_of_ringHom`: any ring homomorphism from
  $`B` to a cell witnesses that {forward}`TauCeti.PadicTest.CoveringCellIndex` at $`p` and $`B` is
  nonempty.
* {forward}`TauCeti.PadicTest.coveringRingHom`, {forward}`TauCeti.PadicTest.coveringTest`
  ({forward}`TauCeti.PadicTest.coveringTest_structureMap`), and
  {forward}`TauCeti.PadicTest.coveringMap`: the canonical product ring homomorphism, product
  $`p`-adic test over {forward}`TauCeti.PadicTest.CoveringCellIndex` at $`p` and $`B`, and
  canonical $`R`-algebra map from $`B`.
* {forward}`TauCeti.PadicTest.exists_comp_coveringMap`: every $`R`-algebra homomorphism
  from $`B` to the product ring {name}`TauCeti.PadicTest.ProdRing` of a $`p`-adic test $`c`
  factors through {forward (full := TauCeti.PadicTest.coveringMap)}`coveringMap` via a morphism
  $`\operatorname{coveringTest} \longrightarrow c`.
* {forward}`TauCeti.PadicTest.exists_coveringPoint`: covering-points property for $`p`-adic tests
  over $`R` ({name}`TauCeti.PadicTest`).

## Provenance

Adapted from [grh-lean](https://github.com/lsernau/grh-lean) (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Descent/TestCovers.lean][TestCovers] (the source's lemma that
being a cell descends along solution-closed maps, the source's cell-point construction, the source's
covering-points theorem for $`p`-adic tests).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TestCovers]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Descent/TestCovers.lean
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti

/-- Being a cell at {lean}`p` ({lean}`IsCell p`) descends along a solution-closed ring homomorphism.
-/
theorem TestRing.IsSolutionClosed.isCell {p : ℕ} [Fact p.Prime] {W : Type v} {V : Type w}
    [CommRing W] [CommRing V] {g : W →+* V} (h : TestRing.IsSolutionClosed g) [IsCell p V] :
    IsCell p W := by
  have : IsDomain V := IsCell.toIsDomain (p := p)
  have : ValuationRing V := IsCell.toValuationRing (p := p)
  have : IsAbsolutelyIntegrallyClosed V := IsCell.toIsAbsolutelyIntegrallyClosed (p := p)
  have : IsAdicComplete (Ideal.span {g (p : W)}) V := by
    rw [map_natCast]
    exact IsCell.toIsAdicComplete (p := p)
  have : IsDomain W := h.injective.isDomain
  exact
    { toIsDomain := inferInstance
      toValuationRing := h.valuationRing
      toIsAdicComplete := h.isAdicComplete (a := (p : W))
      toIsAbsolutelyIntegrallyClosed := h.isAbsolutelyIntegrallyClosed
      p_ne_zero := fun hp ↦ IsCell.p_ne_zero (p := p) (V := V)
        (by rw [← map_natCast g, hp, map_zero]) }

namespace PadicTest

/-- The $`u`-small family of ideals $`I` of {lean}`MvPolynomial (TestRing.SolutionName B) B` whose
quotient is a cell at {lean}`p`. -/
abbrev CoveringCellIndex (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] : Type u :=
  { I : Ideal (MvPolynomial (TestRing.SolutionName B) B) //
    IsCell p (MvPolynomial (TestRing.SolutionName B) B ⧸ I) }

/-- Any ring homomorphism from {lean}`B` to a cell {lean}`V` (in an arbitrary universe $`w`)
witnesses that {lean}`CoveringCellIndex p B` is nonempty. -/
theorem nonempty_coveringCellIndex_of_ringHom {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B]
    {V : Type w} [CommRing V] [IsCell p V] (φ : B →+* V) :
    Nonempty (CoveringCellIndex p B) := by
  obtain ⟨g, -, hg⟩ := TestRing.exists_isSolutionClosed φ
  exact ⟨⟨RingHom.ker g, hg.isCell⟩⟩

/-- The canonical ring homomorphism from {lean}`B` into the product of all quotient cells indexed by
{lean}`CoveringCellIndex p B`. -/
noncomputable def coveringRingHom (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] :
    B →+* ∀ I : CoveringCellIndex p B, MvPolynomial (TestRing.SolutionName B) B ⧸ I.val :=
  RingHom.pi fun I ↦ (Ideal.Quotient.mk I.val).comp MvPolynomial.C

/-- Evaluation of {lean}`coveringRingHom p B` at a coordinate {lean}`I : CoveringCellIndex p B`. -/
@[simp]
theorem coveringRingHom_apply (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] (b : B)
    (I : CoveringCellIndex p B) :
    coveringRingHom p B b I = Ideal.Quotient.mk I.val (MvPolynomial.C b) := by
  simp [coveringRingHom]

/-- The covering {lean}`p`-adic test of an {lean}`R`-algebra {lean}`B`, formed as the product of all
cell quotients of {lean}`MvPolynomial (TestRing.SolutionName B) B`. -/
@[expose]
noncomputable def coveringTest (p : ℕ) [Fact p.Prime] (R : Type u) {B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] (hne : Nonempty (CoveringCellIndex p B)) : PadicTest p R where
  Index := CoveringCellIndex p B
  Cell I := MvPolynomial (TestRing.SolutionName B) B ⧸ I.val
  nonempty := hne
  isCell I := I.property
  structureMap := (coveringRingHom p B).comp (algebraMap R B)

/-- The structure map of {lean}`coveringTest p R hne` is the composition of
{lean}`coveringRingHom p B` with {lean}`algebraMap R B`. -/
@[simp]
theorem coveringTest_structureMap (p : ℕ) [Fact p.Prime] (R : Type u) {B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] (hne : Nonempty (CoveringCellIndex p B)) :
    (coveringTest p R hne).structureMap = (coveringRingHom p B).comp (algebraMap R B) :=
  (rfl)

/-- The canonical {lean}`R`-algebra homomorphism from {lean}`B` into the ring of
{lean}`coveringTest p R hne`. -/
noncomputable def coveringMap (p : ℕ) [Fact p.Prime] (R : Type u) {B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] (hne : Nonempty (CoveringCellIndex p B)) :
    B →ₐ[R] (coveringTest p R hne).ProdRing where
  toRingHom := coveringRingHom p B
  commutes' r := by
    rw [PadicTest.algebraMap_prodRing, coveringTest_structureMap]
    exact (RingHom.comp_apply (coveringRingHom p B) (algebraMap R B) r).symm

/-- Evaluation of {lean}`coveringMap p R hne` at a coordinate {lean}`I : CoveringCellIndex p B`. -/
@[simp]
theorem coveringMap_apply (p : ℕ) [Fact p.Prime] (R : Type u) {B : Type u} [CommRing R]
    [CommRing B] [Algebra R B] (hne : Nonempty (CoveringCellIndex p B)) (b : B)
    (I : CoveringCellIndex p B) :
    coveringMap p R hne b I = Ideal.Quotient.mk I.val (MvPolynomial.C b) :=
  coveringRingHom_apply p B b I

/-- Every {lean}`R`-algebra homomorphism {lean}`φ : B →ₐ[R] c.ProdRing` into a {lean}`p`-adic test
{lean}`c` factors through {lean}`coveringMap p R hne` via a morphism of {lean}`p`-adic tests
{lean}`coveringTest p R hne ⟶ c`. -/
theorem exists_comp_coveringMap (p : ℕ) [Fact p.Prime] {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (hne : Nonempty (CoveringCellIndex p B)) (c : PadicTest p R)
    (φ : B →ₐ[R] c.ProdRing) :
    ∃ f : coveringTest p R hne ⟶ c, f.comp (coveringMap p R hne) = φ := by
  choose g hg_comp hg_closed using fun i : c.Index ↦
    TestRing.exists_isSolutionClosed ((Pi.evalRingHom c.Cell i).comp φ.toRingHom)
  let fRing :=
    RingHom.pi fun i ↦ (g i).kerLift.comp
      (Pi.evalRingHom
        (fun J : CoveringCellIndex p B ↦ MvPolynomial (TestRing.SolutionName B) B ⧸ J.val)
        ⟨RingHom.ker (g i), (hg_closed i).isCell⟩)
  have hf_eval (b : B) (i : c.Index) : fRing (coveringRingHom p B b) i = φ b i := by
    dsimp only [fRing]
    rw [RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, coveringRingHom_apply,
      RingHom.kerLift_mk]
    exact RingHom.congr_fun (hg_comp i) b
  let f : coveringTest p R hne ⟶ c :=
    { toRingHom := fRing
      commutes' r := funext fun i ↦ by
        rw [RingHom.toFun_eq_coe, PadicTest.algebraMap_prodRing, coveringTest_structureMap]
        exact (hf_eval (algebraMap R B r) i).trans (congrFun (φ.commutes r) i) }
  exact ⟨f, AlgHom.ext fun b ↦ funext fun i ↦ hf_eval b i⟩

/-- *Covering points for {lean}`p`-adic tests.* If an {lean}`R`-algebra {lean}`B` admits an
{lean}`R`-algebra map to the ring of some {lean}`p`-adic test over {lean}`R`, then there exist a
{lean}`p`-adic test $`c_0` and an {lean}`R`-algebra map $`y` from {lean}`B` to the ring of $`c_0`
through which every {lean}`R`-algebra map from $`B` to the ring of $`c` factors via a morphism
$`c_0 \longrightarrow c`. -/
theorem exists_coveringPoint (p : ℕ) [Fact p.Prime] {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (h : ∃ c : PadicTest p R, Nonempty (B →ₐ[R] c.ProdRing)) :
    ∃ (c₀ : PadicTest p R) (y : B →ₐ[R] c₀.ProdRing),
      ∀ (c : PadicTest p R) (φ : B →ₐ[R] c.ProdRing), ∃ f : c₀ ⟶ c, f.comp y = φ := by
  obtain ⟨c, ⟨φ⟩⟩ := h
  obtain ⟨i⟩ := c.nonempty
  have hne : Nonempty (CoveringCellIndex p B) :=
    nonempty_coveringCellIndex_of_ringHom ((Pi.evalRingHom c.Cell i).comp φ.toRingHom)
  exact ⟨coveringTest p R hne, coveringMap p R hne, exists_comp_coveringMap p hne⟩

end PadicTest

end TauCeti
