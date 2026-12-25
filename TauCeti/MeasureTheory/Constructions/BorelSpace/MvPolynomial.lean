/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.SignSets

set_option doc.verso true

/-!
# Measurability of the sign sets and zero sets of multivariate polynomials

When open sets of $`\sigma \to R` are measurable, the sign sets {name}`MvPolynomial.posSet` of $`f`
and $`\operatorname{negSet}(f)` of a multivariate polynomial $`f` are measurable, being open, and so
is its zero set {name}`MvPolynomial.zeroSet` of $`f`, being closed.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [MeasurableSpace (σ → R)] [OpensMeasurableSpace (σ → R)]

@[simp, measurability]
theorem measurableSet_posSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    MeasurableSet (posSet f) :=
  (isOpen_posSet f).measurableSet

@[simp, measurability]
theorem measurableSet_negSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    MeasurableSet (negSet f) :=
  (isOpen_negSet f).measurableSet

@[simp, measurability]
theorem measurableSet_zeroSet [T1Space R] (f : MvPolynomial σ R) : MeasurableSet (zeroSet f) :=
  (isClosed_zeroSet f).measurableSet

end MvPolynomial
