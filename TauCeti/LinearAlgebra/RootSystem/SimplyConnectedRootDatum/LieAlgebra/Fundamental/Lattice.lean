/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Lattice
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.KostantForm
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The admissible lattices of the fundamental modules

For a valid Dynkin type $`t` and a Bourbaki node $`i`, the *fundamental lattice*
{forward}`TauCeti.DynkinType.fundamentalLattice` applied to $`t`, $`ht` and $`i` is the orbit
$`U_{\mathbb{Z}} \cdot v^+_i` of the highest weight vector of the fundamental module $`L(\varpi_i)`
under the simple-generator Kostant form {name}`TauCeti.DynkinType.kostantForm` of the pinned
rational Lie algebra. It is the integral structure on $`L(\varpi_i)` from which the root subgroups
and the torus of the simply connected Chevalley group act over every commutative ring.

This file proves the properties that make it an admissible lattice in the sense of Steinberg,
Chapter 2, and Humphreys, §27:

* it is stable under the Kostant form, by construction;
* it is the $`\mathbb{Z}`-span of the lowering words $`f_{j1}^{(n1)} \cdots f_{jk}^{(nk)} v^+_i`
  (Steinberg's $`U_{\mathbb{Z}} v = U^-_{\mathbb{Z}} v`);
* it is a full lattice: finitely generated over $`\mathbb{Z}`, and spanning $`L(\varpi_i)` over
  $`\mathbb{Q}`;
* it lies in the span of the integral weight spaces of the Cartan generators.

The last two are exactly the inputs of
{name}`TauCeti.UniversalEnvelopingAlgebra.kostantWeightBasis`, which therefore gives
{forward}`TauCeti.DynkinType.fundamentalLattice` applied to $`t`, $`ht` and $`i` a basis of weight
vectors.

## Main declarations

* {forward}`TauCeti.DynkinType.fundamentalLattice`: the orbit $`U_{\mathbb{Z}} \cdot v^+_i` in
  $`L(\varpi_i)`.
* {forward}`TauCeti.DynkinType.representation_mem_fundamentalLattice`: its stability under the
  Kostant form.
* {forward}`TauCeti.DynkinType.fundamentalLattice_eq_span_loweringWord`: its description by lowering
  words.
* {forward}`TauCeti.DynkinType.instIsFullLatticeFundamentalLattice`: it is a full lattice in
  $`L(\varpi_i)`.
* {forward}`TauCeti.DynkinType.iSup_jointWeightSpace_eq_top`: the integral weight spaces span it.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, AMS University Lecture Series 66 (2016),
  Chapter 2, Corollary 1 to Theorem 2.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §27.1.
-/

public section

namespace TauCeti.DynkinType

open Set _root_.TauCeti.UniversalEnvelopingAlgebra

noncomputable section

variable (t : DynkinType) (ht : t.Valid)

/-- *The fundamental lattice* $`U_{\mathbb{Z}} \cdot v^+_i`: the integral orbit of the highest
weight vector of the fundamental module $`L(\varpi_i)` under the simple-generator Kostant form of
the pinned rational Lie algebra, acting through the enveloping-algebra representation of
$`L(\varpi_i)`. -/
def fundamentalLattice (i : Fin t.rank) : Submodule ℤ (t.fundamentalModule ht i) :=
  (t.lieBasis ht).highestWeightLattice (t.fundamentalWeight ht i)

/-- The fundamental lattice is the represented orbit of the highest weight vector. -/
theorem fundamentalLattice_def (i : Fin t.rank) :
    t.fundamentalLattice ht i = Subring.orbitOfRep (t.kostantForm ht)
      (representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i))
      {t.fundamentalModuleGenerator ht i} := by
  rw [fundamentalLattice, LieAlgebra.Basis.highestWeightLattice_def, t.kostantForm_def ht]

/-- The highest weight vector $`v^+_i` lies in the fundamental lattice. -/
theorem fundamentalModuleGenerator_mem_fundamentalLattice (i : Fin t.rank) :
    t.fundamentalModuleGenerator ht i ∈ t.fundamentalLattice ht i := by
  rw [fundamentalLattice]
  exact (t.lieBasis ht).irreducibleQuotientGenerator_mem_highestWeightLattice _

/-- *The fundamental lattice is stable under the Kostant form.* -/
theorem representation_mem_fundamentalLattice {i : Fin t.rank}
    {u : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht)} (hu : u ∈ t.kostantForm ht)
    {x : t.fundamentalModule ht i} (hx : x ∈ t.fundamentalLattice ht i) :
    representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i) u x ∈
      t.fundamentalLattice ht i := by
  rw [fundamentalLattice] at hx ⊢
  exact (t.lieBasis ht).representation_mem_highestWeightLattice _
    (by rwa [← t.kostantForm_def ht]) hx

/-- Each simple raising or lowering operator preserves the fundamental lattice. -/
theorem lie_rootGenerator_mem_fundamentalLattice (i : Fin t.rank)
    (j : Fin t.rank ⊕ Fin t.rank) {x : t.fundamentalModule ht i}
    (hx : x ∈ t.fundamentalLattice ht i) :
    ⁅(t.lieBasis ht).rootGenerator j, x⁆ ∈ t.fundamentalLattice ht i := by
  have hj := t.dividedPower_mem_kostantForm ht j 1
  rw [Associative.dividedPower_one] at hj
  simpa only [representation_ι_apply] using
    t.representation_mem_fundamentalLattice ht hj hx

/-- The first lowering of the highest weight vector belongs to the fundamental lattice. -/
theorem lie_lieBasis_f_fundamentalModuleGenerator_mem_fundamentalLattice (i : Fin t.rank) :
    ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ ∈ t.fundamentalLattice ht i := by
  simpa only [LieAlgebra.Basis.rootGenerator_inr] using
    t.lie_rootGenerator_mem_fundamentalLattice ht i (.inr i)
      (t.fundamentalModuleGenerator_mem_fundamentalLattice ht i)

/-- $`v^+_i` is a weight vector of weight {lean}`(Pi.single i 1 : Fin t.rank → ℤ)`, that is
$`(\delta_{ij})_j`, for the Cartan generators $`h_j`:
in the coordinates $`\mu \mapsto (\mu(h_j))_j`, the fundamental weight $`\varpi_i` is the
{lean}`i`-th standard basis vector. -/
theorem isCartanWeightVector_fundamentalModuleGenerator (i : Fin t.rank) :
    IsCartanWeightVector (t.lieBasis ht).h
      (representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i))
      (Pi.single i 1) (t.fundamentalModuleGenerator ht i) := by
  refine (isCartanWeightVector_iff _ _).2 fun j => ?_
  rw [representation_ι_apply]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- *The fundamental lattice is spanned by the lowering words applied to $`v^+_i`*: it is the
$`\mathbb{Z}`-span of the vectors $`f_{j1}^{(n1)} \cdots f_{jk}^{(nk)} v^+_i` (Steinberg's
$`U_{\mathbb{Z}} v^+ = U^-_{\mathbb{Z}} v^+`). -/
theorem fundamentalLattice_eq_span_loweringWord (i : Fin t.rank) :
    t.fundamentalLattice ht i = Submodule.span ℤ (range fun l =>
      representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i)
        ((t.lieBasis ht).loweringWord l) (t.fundamentalModuleGenerator ht i)) := by
  rw [fundamentalLattice]
  exact (t.lieBasis ht).highestWeightLattice_eq_span_loweringWord _
    (t.isDominantIntegral_fundamentalWeight ht i).isIntegralWeight

/-- *The fundamental lattice is a full lattice in $`L(\varpi_i)`*: it is finitely generated over
$`\mathbb{Z}` and spans $`L(\varpi_i)` over $`\mathbb{Q}`. Finite generation comes from
finite-dimensionality of $`L(\varpi_i)`: only lowering words of bounded degree survive on $`v^+_i`.
-/
instance instIsFullLatticeFundamentalLattice (i : Fin t.rank) :
    Submodule.IsFullLattice ℚ (t.fundamentalLattice ht i) := by
  rw [fundamentalLattice]
  exact (t.lieBasis ht).isFullLattice_highestWeightLattice _
    (t.isDominantIntegral_fundamentalWeight ht i)

/-- *The integral weight spaces of the Cartan generators span $`L(\varpi_i)`*, since they contain
the fundamental lattice, which spans it. With finite generation and stability under the Kostant form
of the lattice, this is what {name}`TauCeti.UniversalEnvelopingAlgebra.kostantWeightBasis` needs to
give the fundamental lattice a basis of weight vectors. -/
@[simp]
theorem iSup_jointWeightSpace_eq_top (i : Fin t.rank) :
    (⨆ μ : Fin t.rank → ℤ, jointWeightSpace (t.lieBasis ht).h
      (representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i)) μ) = ⊤ := by
  rw [eq_top_iff, ← Submodule.IsFullLattice.span_eq_top (A := ℚ) (M := t.fundamentalLattice ht i)]
  refine Submodule.span_le.2 fun x hx => ?_
  rw [fundamentalLattice] at hx
  exact (t.lieBasis ht).mem_iSup_jointWeightSpace_of_mem_highestWeightLattice _
    (t.isDominantIntegral_fundamentalWeight ht i).isIntegralWeight hx

end

end TauCeti.DynkinType
