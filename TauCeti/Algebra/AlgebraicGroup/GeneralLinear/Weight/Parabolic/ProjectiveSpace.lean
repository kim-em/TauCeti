/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.ProjectiveOrbit
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Functoriality
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{GL}_{n+2}/P_{\{0\}^c}` is projective space

For the first standard basis vector $`e_0` of $`k^{n+2}`, the scheme-theoretic stabilizer of the
line $`k e_0` is the maximal standard parabolic $`P_J` of $`\operatorname{GL}_{n+2}` whose Levi
label $`J = \{0\}^c` omits only the first simple reflection
({name (full := TauCeti.GeneralLinear.stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero)}`stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero`).
Over an algebraically closed field the orbit scheme of $`[e_0]` represents the homogeneous quotient
of $`\operatorname{GL}_{n+2}` by the stabilizer of $`k e_0`, and it is the whole projective space
$`\mathbb{P}^{n+1} = P(k^{n+2})`
({name (full := TauCeti.GeneralLinear.isIso_projectiveOrbitι)}`isIso_projectiveOrbitι`). So
$`\operatorname{GL}_{n+2}/P_{\{0\}^c}` is represented by $`\mathbb{P}^{n+1}` and is proper over
$`k`, as is $`\operatorname{GL}_{n+2}/H` for every closed subgroup $`H \supseteq P_{\{0\}^c}`.

This follows the special-linear construction of
{module -checked}`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine`, which
identifies $`\operatorname{SL}_2/B` with the projective line; here $`\operatorname{GL}_{n+2}` and
the maximal parabolic $`P_{\{0\}^c}` take the places of $`\operatorname{SL}_2` and its Borel
subgroup.

## Main declarations

All declarations below are in the TauCeti.GeneralLinear namespace.

* {forward (full := TauCeti.GeneralLinear.standardWeightComplZeroIsoProjectiveOrbitPoints)}`standardWeightComplZeroIsoProjectiveOrbitPoints`:
  $`\operatorname{GL}_{n+2}/P_{\{0\}^c}` is represented by the orbit scheme of $`[e_0]`, which is
  all of $`\mathbb{P}^{n+1}`.
* {forward (full := TauCeti.GeneralLinear.projectiveOrbitQuotientProjection_standardWeightComplZeroIsoProjectiveOrbitPoints)}`projectiveOrbitQuotientProjection_standardWeightComplZeroIsoProjectiveOrbitPoints`:
  the associated quotient projection of schemes is the orbit map of $`[e_0]`.
* {forward (full := TauCeti.GeneralLinear.isProper_overHom_of_le_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero)}`isProper_overHom_of_le_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero`:
  given a scheme representing $`\operatorname{GL}_{n+2}/H` for a closed subgroup
  $`H \supseteq P_{\{0\}^c}`, that scheme is proper over $`k`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Example 7.19 and Example 17.18.
* J. E. Humphreys, _Linear Algebraic Groups_, GTM 21, §21.3 and §30.1.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.GeneralLinear

universe u

attribute [local instance] standardComodule

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

variable (k n) in
/-- *$`\operatorname{GL}_{n+2}/P_{\{0\}^c}` is represented by projective space.* Over an
algebraically closed field, the fppf homogeneous quotient of $`\operatorname{GL}_{n+2}` by the
maximal standard parabolic omitting the first simple reflection is isomorphic to the sheaf of points
of the projective orbit scheme of $`[e_0]`, which is all of $`\mathbb{P}^{n+1} = P(k^{n+2})` by
{name}`isIso_projectiveOrbitι`. It is the line-stabilizer isomorphism
{name}`Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints`, transported along
{name}`stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero`.
-/
noncomputable def standardWeightComplZeroIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 2))
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1))))) ≅
      Comodule.projectiveOrbitPointsSheaf (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) :=
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  eqToIso (congrArg (CommHopfAlgCat.fppfHomogeneousQuotient _)
      (stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero
        k).symm) ≪≫
    Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints _
      (IsUnit.isUnimodular_pi (i := 0) isUnit_one)

variable (k n) in
/-- The representing isomorphism of $`\operatorname{GL}_{n+2}/P_{\{0\}^c}` restricts to the orbit
map of $`[e_0]` along the projection
$`\operatorname{GL}_{n+2} \longrightarrow \operatorname{GL}_{n+2}/P_{\{0\}^c}`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_standardWeightComplZeroIsoProjectiveOrbitPoints_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (coordinateHopfAlgebra k (n + 2))
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1))))) ≫
        (standardWeightComplZeroIsoProjectiveOrbitPoints k n).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  rw [standardWeightComplZeroIsoProjectiveOrbitPoints,
    CommHopfAlgCat.fppfHomogeneousQuotientProjection_comp_eqToIso_trans_hom _
      (stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero
        k).symm,
    Comodule.fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoLineOrbitPoints_hom]

variable (k n) in
/-- The quotient projection of schemes $`\operatorname{GL}_{n+2} \longrightarrow \mathbb{P}^{n+1}`
attached to the representing isomorphism of $`\operatorname{GL}_{n+2}/P_{\{0\}^c}` is the orbit map
of $`[e_0]`. -/
@[simp]
theorem projectiveOrbitQuotientProjection_standardWeightComplZeroIsoProjectiveOrbitPoints :
    Comodule.projectiveOrbitQuotientProjection
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1)))))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
        (standardWeightComplZeroIsoProjectiveOrbitPoints k n) =
      Comodule.toProjectiveOrbit (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) :=
  Comodule.projectiveOrbitQuotientProjection_eq_of_comp_hom _ _ _ _
    (fppfHomogeneousQuotientProjection_comp_standardWeightComplZeroIsoProjectiveOrbitPoints_hom k n)

/-- *Quotients of $`\operatorname{GL}_{n+2}` by overgroups of $`P_{\{0\}^c}` are proper.* Over an
algebraically closed field, let the closed subgroup $`H` cut out by {lean}`I` contain the maximal
standard parabolic omitting the first simple reflection. Every scheme representing the fppf quotient
$`\operatorname{GL}_{n+2}/H` is proper over {lean}`k`. -/
theorem
    isProper_overHom_of_le_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 2))}
    (hI : I ≤ weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1)))))
    {X : Over (Spec (CommRingCat.of k))}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 2)) I ≅
      CommAlgCat.pointsSheaf X) : IsProper X.hom := by
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  obtain ⟨M, _, _, _, _, m, hm, ⟨e'⟩⟩ :=
    I.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  have := isProper_projectiveOrbitToSpec (k := k) (Pi.single 0 1 : Fin (n + 2) → k)
    (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
  have hproper := Comodule.isProper_projectiveOrbitToSpec_of_le hI
    (standardWeightComplZeroIsoProjectiveOrbitPoints k n) e'
  exact (CommHopfAlgCat.isProper_overHom_iff_of_fppfHomogeneousQuotient_iso _ I e' e).mp hproper

end TauCeti.GeneralLinear
