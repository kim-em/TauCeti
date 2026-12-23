/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling.FunctionField
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational $`q`-difference connections on the projective line

Over a field $`K` (for example $`K = \mathbb{C}`), the automorphism
{name (full := TauCeti.AlgebraicGeometry.projectiveLine.qShift)}`projectiveLine.qShift` applied to
$`K` and $`q` ($`z \mapsto q z`) induces on $`k(\mathbb{P}^1_K) \simeq_{K\text{-alg}} K(X)` the
rescaling $`\operatorname{rescale}(q) : K(X) \simeq_{K\text{-alg}} K(X)`
({name (full := TauCeti.AlgebraicGeometry.projectiveLine.functionFieldEquiv_intertwines_qShift)}`projectiveLine.functionFieldEquiv_intertwines_qShift`).
Composing
{name (full := TauCeti.AlgebraicGeometry.RationalDifferenceConnection.genericFiberEquivalence)}`RationalDifferenceConnection.genericFiberEquivalence`
with scalar extension along $`\operatorname{functionFieldEquiv}(K)` yields an equivalence
{forward (full := TauCeti.AlgebraicGeometry.projectiveLine.qDifferenceEquivalence)}`projectiveLine.qDifferenceEquivalence`
from rational $`q`-difference connections on $`(\mathbb{P}^1_K, z \mapsto q z)` to
finite-dimensional $`q`-difference modules over $`K(X)`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

section Equivalence

variable (K : Type u) [Field K]

/-- *Generic fiber equivalence for {lean}`q`-difference connections on $`\mathbb{P}^1_K`.* Rational
difference connections with rational horizontal morphisms on $`(\mathbb{P}^1_K, z \mapsto q z)` (in
particular for $`K = \mathbb{C}`) are equivalent to finite-dimensional {lean}`q`-difference modules
over $`(K(X), z \mapsto q z)`. -/
def qDifferenceEquivalence (q : Kˣ) :
    RationalDifferenceConnection.WithRationalHom (qShift K q) ≌
      (FrobeniusModuleCat.isFiniteProjective
        (TauCeti.RatFunc.rescale q).toRingHom).FullSubcategory :=
  (RationalDifferenceConnection.genericFiberEquivalence (qShift K q)).trans
    (FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence
      (functionFieldEquiv K).toRingEquiv (functionFieldEquiv_intertwines_qShift K q))

/-- The forward functor of {name}`qDifferenceEquivalence` takes the generic fiber and transports
scalars along {lean}`functionFieldEquiv K`. -/
@[simp]
theorem qDifferenceEquivalence_functor (q : Kˣ) :
    (qDifferenceEquivalence K q).functor =
      RationalDifferenceConnection.genericFiberFunctor (qShift K q) ⋙
        FrobeniusModuleCat.extendScalarsFiniteProjective
          (functionFieldEquiv K).toRingEquiv.toRingHom
          (functionFieldEquiv_intertwines_qShift K q) := by
  rw [qDifferenceEquivalence, Equivalence.trans_functor,
    RationalDifferenceConnection.genericFiberEquivalence_functor,
    FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence_functor]

/-- The quasi-inverse of {name}`qDifferenceEquivalence` extends scalars back to $`k(\mathbb{P}^1_K)`
and applies the trivial-bundle realization. -/
@[simp]
theorem qDifferenceEquivalence_inverse (q : Kˣ) :
    (qDifferenceEquivalence K q).inverse =
      FrobeniusModuleCat.extendScalarsFiniteProjective
          (functionFieldEquiv K).toRingEquiv.symm.toRingHom
          (RingHom.comp_symm_eq_symm_comp (σ := (functionFieldEquiv K).toRingEquiv)
            (τ := (functionFieldEquiv K).toRingEquiv)
            (functionFieldEquiv_intertwines_qShift K q).symm).symm ⋙
        (RationalDifferenceConnection.genericFiberEquivalence (qShift K q)).inverse := by
  rw [qDifferenceEquivalence, Equivalence.trans_inverse,
    FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence_inverse]

end Equivalence

end

end TauCeti.AlgebraicGeometry.projectiveLine
