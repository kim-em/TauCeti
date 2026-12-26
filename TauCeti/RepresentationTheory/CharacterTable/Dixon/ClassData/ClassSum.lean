/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Executable class sums for Dixon class data

The class numbering comes from
{module}`TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Basic`.
{forward}`TauCeti.ClassData.classSumCoeff` uses {name}`TauCeti.ClassData.index` to compute
individual coefficients. {forward}`TauCeti.ClassData.classSum` packages them using
{name}`TauCeti.ClassData.classFinset` and agrees with the abstract {name}`TauCeti.classSum`.
-/

public section

namespace TauCeti.ClassData

open scoped BigOperators

variable {G : Type*} [Group G] [DecidableRel (IsConj : G → G → Prop)] (d : ClassData G)

/-- The coefficient function of the {lean}`i`-th class sum, computed by looking up the class of
{lean}`g`. -/
def classSumCoeff (k : Type*) [Zero k] [One k] (i : Fin d.numClasses) (g : G) : k :=
  if d.index g = i then 1 else 0

/-- {name}`classSumCoeff` is the indicator of the {lean}`i`-th numbered class, with values $`1` and
$`0`. -/
@[simp]
theorem classSumCoeff_apply (k : Type*) [Zero k] [One k] (i : Fin d.numClasses) (g : G) :
    d.classSumCoeff k i g = if d.index g = i then 1 else 0 := by
  rw [classSumCoeff]

variable (k : Type*) [Semiring k] [Decidable ((1 : k) = 0)] [Fintype G]

/-- The {lean}`i`-th numbered class sum in {lean}`MonoidAlgebra k G`, constructed from its
coefficients and exact support. The test $`1 = 0` also handles the zero semiring. -/
def classSum (i : Fin d.numClasses) : MonoidAlgebra k G :=
  MonoidAlgebra.ofCoeff
    { support := if (1 : k) = 0 then ∅ else d.classFinset i
      toFun := d.classSumCoeff k i
      mem_support_toFun := by
        intro g
        by_cases h : (1 : k) = 0
        · simp [classSumCoeff_apply, h]
        · by_cases hg : d.index g = i <;> simp [classSumCoeff_apply, h, hg] }

/-- The support of the numbered class sum is empty exactly in the zero semiring. -/
@[simp]
theorem classSum_support (i : Fin d.numClasses) :
    (d.classSum k i).coeff.support = if (1 : k) = 0 then ∅ else d.classFinset i := by
  rw [classSum, MonoidAlgebra.coeff_ofCoeff]

/-- The coefficient of {lean}`g` in the numbered class sum is computed by {name}`classSumCoeff`. -/
@[simp]
theorem classSum_coeff (i : Fin d.numClasses) (g : G) :
    (d.classSum k i).coeff g = d.classSumCoeff k i g := by
  rw [classSum, MonoidAlgebra.coeff_ofCoeff, Finsupp.coe_mk]

/-- The numbered class sum is the sum of the basis elements over {name}`classFinset`. -/
theorem classSum_eq_sum (i : Fin d.numClasses) :
    d.classSum k i = ∑ g ∈ d.classFinset i, MonoidAlgebra.of k G g := by
  classical
  ext g
  simp only [classSum_coeff, classSumCoeff_apply, MonoidAlgebra.coeff_sum,
    sum_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finset.sum_ite_eq, d.mem_classFinset]

/-- The numbered class sum agrees with {name}`TauCeti.classSum` for the conjugacy class it names. -/
theorem classSum_eq_classSum [DecidableEq G] (i : Fin d.numClasses) :
    d.classSum k i = TauCeti.classSum k (d.classOf i) := by
  rw [d.classSum_eq_sum, TauCeti.classSum_eq_sum]
  have hcarrier (g : G) : g ∈ d.classFinset i ↔ g ∈ (d.classOf i).carrier := by
    exact Set.ext_iff.mp (d.coe_classFinset i) g
  exact Finset.sum_subtype _ hcarrier (MonoidAlgebra.of k G)

end TauCeti.ClassData
