/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Basis
public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Chevalley
-- Non-public: these supply the inputs of the proofs, never the vocabulary of a statement.
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental modules of the pinned rational Lie algebra

For a valid Dynkin type $`t`, the pinned Lie algebra {name}`TauCeti.DynkinType.lieAlgebra` of $`t`
and $`ht` over $`\mathbb{Q}` carries the Bourbaki-numbered Chevalley generators
{name}`TauCeti.DynkinType.lieBasis`, whose Cartan generators $`h_i` are the simple coroots of the
pinned base of this basis ({name}`LieAlgebra.Basis.base`). This file names the
fundamental weights $`\varpi_i`, the basis of the dual of the Cartan subalgebra dual to the $`h_i`,
and the fundamental modules $`L(\varpi_i)`, the irreducible highest weight modules of these weights.

Over $`\mathbb{Q}` no algebraic closure is needed: the Cartan action is triangularizable over
$`\mathbb{Q}` ({name}`TauCeti.DynkinType.instIsTriangularizableLieAlgebra`), and
finite-dimensionality of $`L(\lambda)` for a dominant integral $`\lambda` holds over any field of
characteristic zero with a splitting Cartan subalgebra
({name}`TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral`). The fundamental
modules are therefore finite-dimensional, nonzero and irreducible rational representations, and the
line through the highest weight vector $`v^+_i` is their whole $`\varpi_i`-weight space. They are
the input of the simply connected Chevalley group: since each $`\varpi_i` is a weight of
$`L(\varpi_i)`, the weights of the direct sum of the fundamental modules span the full weight
lattice (Steinberg, Chapter 3, the remark after Lemma 27).

## Main declarations

* {forward}`TauCeti.DynkinType.fundamentalWeight`: the basis of fundamental weights $`\varpi_i`.
* {forward}`TauCeti.DynkinType.isDominantIntegral_fundamentalWeight`: each $`\varpi_i` is dominant
  integral for the pinned base.
* {forward}`TauCeti.DynkinType.span_fundamentalWeight_eq_integralWeightLattice`: the $`\varpi_i`
  span the integral weight lattice over $`\mathbb{Z}`.
* {forward}`TauCeti.DynkinType.fundamentalModule`: the fundamental module $`L(\varpi_i)` over
  $`\mathbb{Q}`.
* {forward}`TauCeti.DynkinType.fundamentalModuleGenerator`: its highest weight vector $`v^+_i`.
* {forward}`TauCeti.DynkinType.instFiniteDimensionalFundamentalModule` and
  {forward}`TauCeti.DynkinType.instNontrivialFundamentalModule`: $`L(\varpi_i)` is
  finite-dimensional and nonzero.
* {forward}`TauCeti.DynkinType.genWeightSpace_fundamentalModule_fundamentalWeight`: the
  $`\varpi_i`-weight space of $`L(\varpi_i)` is the line through $`v^+_i`.
* {forward}`TauCeti.DynkinType.lie_lieBasis_e_fundamentalModuleGenerator`,
  {forward}`TauCeti.DynkinType.lie_lieBasis_h_fundamentalModuleGenerator_self` and
  {forward}`TauCeti.DynkinType.lie_lieBasis_f_fundamentalModuleGenerator_of_ne`: the pinned
  generators act on $`v^+_i` by $`e_j v^+_i = 0`, $`h_j v^+_i = \delta_{ij} v^+_i`, and
  $`f_j v^+_i = 0` for $`j \ne i`.
* {forward}`TauCeti.DynkinType.lie_lieBasis_f_fundamentalModuleGenerator_ne_zero` and
  {forward}`TauCeti.DynkinType.lie_lieBasis_f_lie_lieBasis_f_fundamentalModuleGenerator`:
  $`f_i v^+_i \ne 0` and $`f_i^2 v^+_i = 0`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, AMS University Lecture Series 66 (2016),
  Chapter 2 and Chapter 3, the remark after Lemma 27.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §13.1 and
  §21.2.
-/

public section

namespace TauCeti.DynkinType

open _root_.LieAlgebra LieModule Module

noncomputable section

variable (t : DynkinType) (ht : t.Valid)

/-! ### The fundamental weights -/

/-- *The fundamental weights of the pinned Lie algebra*, as a basis of the dual of its Cartan
subalgebra: $`\varpi_i` is the vector of the basis dual to the Bourbaki-numbered Cartan generators
$`h_i`, the simple coroots of the pinned base, so that $`\varpi_i(h_j) = \delta_{ij}`
({forward}`TauCeti.DynkinType.fundamentalWeight_apply_coroot`). -/
def fundamentalWeight : Basis (Fin t.rank) ℚ (Dual ℚ (t.cartanSubalgebra ht)) :=
  (t.lieBasis ht).cartanBasis.dualBasis

/-- The fundamental weight $`\varpi_i` takes the value $`\delta_{ij}` on the Cartan generator
$`h_j`. -/
@[simp] theorem fundamentalWeight_apply_h' (i j : Fin t.rank) :
    t.fundamentalWeight ht i ((t.lieBasis ht).h' j) = if j = i then 1 else 0 := by
  rw [fundamentalWeight, ← LieAlgebra.Basis.cartanBasis_apply, Basis.dualBasis_apply_self]

/-- *The fundamental weights are dual to the simple coroots.* The fundamental weight $`\varpi_i`
takes the value $`\delta_{ij}` on the coroot of the {lean}`j`-th simple root of the pinned base. -/
theorem fundamentalWeight_apply_coroot (i j : Fin t.rank) :
    t.fundamentalWeight ht i
        ((IsKilling.rootSystem (t.cartanSubalgebra ht)).coroot
          ((t.lieBasis ht).baseSupportEquiv j)) =
      if j = i then 1 else 0 := by
  rw [IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h',
    fundamentalWeight_apply_h']

/-- Each fundamental weight is dominant integral for the pinned base. -/
theorem isDominantIntegral_fundamentalWeight (i : Fin t.rank) :
    IsDominantIntegral (t.lieBasis ht).base (t.fundamentalWeight ht i) :=
  (t.lieBasis ht).isDominantIntegral_cartanBasis_dualBasis i

/-- *The fundamental weights span the weight lattice*: over $`\mathbb{Z}`, the $`\varpi_i` span the
lattice of integral weights of the pinned Lie algebra. -/
theorem span_fundamentalWeight_eq_integralWeightLattice :
    Submodule.span ℤ (Set.range (t.fundamentalWeight ht)) =
      integralWeightLattice (t.cartanSubalgebra ht) :=
  (t.lieBasis ht).span_cartanBasis_dualBasis_eq_integralWeightLattice

/-! ### The fundamental modules -/

/-- *The {lean}`i`-th fundamental module* $`L(\varpi_i)` of the pinned Lie algebra over
$`\mathbb{Q}`: the irreducible quotient {name}`TauCeti.irreducibleQuotient` of the Verma module of
the fundamental weight $`\varpi_i` for the pinned base. It is an abbreviation, so the API of
$`L(\lambda)` applies to it directly; in particular it is irreducible
({name}`TauCeti.isIrreducible_irreducibleQuotient`). -/
abbrev fundamentalModule (i : Fin t.rank) : Type :=
  irreducibleQuotient (t.lieBasis ht).base (t.fundamentalWeight ht i)

/-- The highest weight vector $`v^+_i` of the fundamental module $`L(\varpi_i)`, its canonical
generator {name}`TauCeti.irreducibleQuotientGenerator`. -/
abbrev fundamentalModuleGenerator (i : Fin t.rank) : t.fundamentalModule ht i :=
  irreducibleQuotientGenerator (t.lieBasis ht).base (t.fundamentalWeight ht i)

/-- $`v^+_i` is a highest weight vector of weight $`\varpi_i` for the pinned base. -/
theorem isHighestWeightVector_fundamentalModuleGenerator (i : Fin t.rank) :
    IsHighestWeightVector (t.lieBasis ht).base (t.fundamentalWeight ht i)
      (t.fundamentalModuleGenerator ht i) :=
  isHighestWeightVector_irreducibleQuotientGenerator _ _

/-- The highest weight vector $`v^+_i` of $`L(\varpi_i)` is nonzero. -/
theorem fundamentalModuleGenerator_ne_zero (i : Fin t.rank) :
    t.fundamentalModuleGenerator ht i ≠ 0 :=
  (t.isHighestWeightVector_fundamentalModuleGenerator ht i).ne_zero

/-- *The fundamental modules are nonzero.* -/
instance instNontrivialFundamentalModule (i : Fin t.rank) :
    Nontrivial (t.fundamentalModule ht i) :=
  ⟨⟨_, 0, t.fundamentalModuleGenerator_ne_zero ht i⟩⟩

/-- *The fundamental modules are finite-dimensional over $`\mathbb{Q}`*, their highest weights being
dominant integral. -/
instance instFiniteDimensionalFundamentalModule (i : Fin t.rank) :
    FiniteDimensional ℚ (t.fundamentalModule ht i) :=
  finiteDimensional_irreducibleQuotient_of_isDominantIntegral
    (t.isDominantIntegral_fundamentalWeight ht i)

/-- The rational fundamental module is torsion-free over $`\mathbb{Z}`. -/
instance instIsTorsionFreeFundamentalModule (i : Fin t.rank) :
    Module.IsTorsionFree ℤ (t.fundamentalModule ht i) :=
  Module.IsTorsionFree.trans ℚ

/-- *The highest weight space of $`L(\varpi_i)` is a line*: its $`\varpi_i`-weight space is spanned
by the highest weight vector $`v^+_i`. -/
theorem genWeightSpace_fundamentalModule_fundamentalWeight (i : Fin t.rank) :
    (genWeightSpace (t.fundamentalModule ht i)
        (t.fundamentalWeight ht i : t.cartanSubalgebra ht → ℚ) : Submodule ℚ _) =
      ℚ ∙ t.fundamentalModuleGenerator ht i :=
  genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top
    (t.isHighestWeightVector_fundamentalModuleGenerator ht i)
    (lieSpan_irreducibleQuotientGenerator_eq_top _ _)

/-! ### The pinned generators on the highest weight vector -/

/-- $`h_i v^+_i = v^+_i`. -/
@[simp]
theorem lie_lieBasis_h_fundamentalModuleGenerator_self (i : Fin t.rank) :
    ⁅(t.lieBasis ht).h i, t.fundamentalModuleGenerator ht i⁆ =
      t.fundamentalModuleGenerator ht i := by
  -- `LieAlgebra.Basis.h'` is the subtype element with value `hᵢ`, so its coercion is `hᵢ`.
  have h := (t.isHighestWeightVector_fundamentalModuleGenerator ht i).lie_eq_smul
    ((t.lieBasis ht).h' i)
  simp only [fundamentalWeight_apply_h', ↓reduceIte, one_smul] at h
  exact h

/-- $`h_j v^+_i = 0` for $`j \ne i`. -/
@[simp]
theorem lie_lieBasis_h_fundamentalModuleGenerator_of_ne {i j : Fin t.rank} (hji : j ≠ i) :
    ⁅(t.lieBasis ht).h j, t.fundamentalModuleGenerator ht i⁆ = 0 := by
  -- `LieAlgebra.Basis.h'` is the subtype element with value `hⱼ`, so its coercion is `hⱼ`.
  have h := (t.isHighestWeightVector_fundamentalModuleGenerator ht i).lie_eq_smul
    ((t.lieBasis ht).h' j)
  simp only [fundamentalWeight_apply_h', hji, ↓reduceIte, zero_smul] at h
  exact h

/-- $`e_j v^+_i = 0` for every {lean}`j`. -/
@[simp]
theorem lie_lieBasis_e_fundamentalModuleGenerator (i j : Fin t.rank) :
    ⁅(t.lieBasis ht).e j, t.fundamentalModuleGenerator ht i⁆ = 0 :=
  (t.isHighestWeightVector_fundamentalModuleGenerator ht i).lie_eq_zero_of_mem_positiveNilradical
    (mem_positiveNilradical_of_mem_rootSpace _ _
      (support_subset_posRoots _ _ ((t.lieBasis ht).baseSupportEquiv j).property)
      (lieBasis_e_mem_rootSpace (t.lieBasis ht) j))

/-- $`e_i(f_i(v^+_i)) = v^+_i`: raising the first lowering recovers the highest vector. -/
@[simp]
theorem lie_lieBasis_e_lie_lieBasis_f_fundamentalModuleGenerator (i : Fin t.rank) :
    ⁅(t.lieBasis ht).e i, ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆⁆ =
      t.fundamentalModuleGenerator ht i := by
  rw [leibniz_lie, ((t.lieBasis ht).sl2 i).lie_e_f]
  simp

/-- $`f_j^{k+1} v^+_i = 0` whenever $`\varpi_i (h_j) = k`: the integrability relation on the highest
weight vector, read on the pinned generators. -/
private theorem pow_toEnd_lieBasis_f_fundamentalModuleGenerator {i j : Fin t.rank} {k : ℕ}
    (hk : t.fundamentalWeight ht i ((t.lieBasis ht).h' j) = k) :
    ((toEnd ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i) ((t.lieBasis ht).f j)) ^ (k + 1))
      (t.fundamentalModuleGenerator ht i) = 0 :=
  pow_toEnd_eq_zero_of_isHighestWeightVector_of_isIrreducible
    (t.isHighestWeightVector_fundamentalModuleGenerator ht i)
    ((t.lieBasis ht).baseSupportEquiv j).property
    (by rwa [IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h'])
    (lieBasis_f_mem_rootSpace (t.lieBasis ht) j)

/-- $`f_j v^+_i = 0` for $`j \ne i`. -/
@[simp]
theorem lie_lieBasis_f_fundamentalModuleGenerator_of_ne {i j : Fin t.rank} (hji : j ≠ i) :
    ⁅(t.lieBasis ht).f j, t.fundamentalModuleGenerator ht i⁆ = 0 := by
  simpa using t.pow_toEnd_lieBasis_f_fundamentalModuleGenerator ht (k := 0) (by simp [hji])

/-- $`f_i^2 v^+_i = 0`. -/
@[simp]
theorem lie_lieBasis_f_lie_lieBasis_f_fundamentalModuleGenerator (i : Fin t.rank) :
    ⁅(t.lieBasis ht).f i, ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆⁆ = 0 := by
  simpa [pow_two] using t.pow_toEnd_lieBasis_f_fundamentalModuleGenerator ht (k := 1) (by simp)

/-- $`f_i v^+_i \ne 0`: lowering the highest weight vector of $`L(\varpi_i)` by its own simple root
does not give zero, since $`v^+_i` is a primitive vector of weight $`1` for the $`sl_2`-triple
$`(h_i, e_i, f_i)`. -/
theorem lie_lieBasis_f_fundamentalModuleGenerator_ne_zero (i : Fin t.rank) :
    ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ ≠ 0 := by
  have hv : ((t.lieBasis ht).sl2 i).HasPrimitiveVectorWith (t.fundamentalModuleGenerator ht i)
      (1 : ℚ) :=
    ⟨t.fundamentalModuleGenerator_ne_zero ht i, by simp, by simp⟩
  simpa using hv.pow_toEnd_f_ne_zero_of_eq_nat Nat.cast_one.symm le_rfl

end

end TauCeti.DynkinType
