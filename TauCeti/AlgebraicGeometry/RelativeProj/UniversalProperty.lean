/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.RelativeProj.ProjectiveBundle
import TauCeti.AlgebraicGeometry.ProjectiveBundle.UniversalProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible quotients and maps to relative Proj

Let $`A` be a graded quasi-coherent algebra on $`S` generated in degree one, and let
$`f : T \longrightarrow S`. An invertible quotient of $`f^* A_1` determines a classifying map
$`T \longrightarrow P(A_1)`. The theorem
{forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.existsUnique_relativeProj_iff_ker_le)}`existsUnique_relativeProj_iff_ker_le`
specializes
{name (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.existsUnique_lift_classifyingMap_iff_ker_le)}`projectiveBundle.existsUnique_lift_classifyingMap_iff_ker_le`
to the canonical closed immersion
{forward_lean (ns := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra)}`relativeProjToProjectiveBundle`.
Writing $`i` for this immersion and $`b` for the classifying map, the quotient comes from a unique
map to $`\operatorname{Proj}_S(A)` over $`f` precisely when $`\ker i \le \ker b` as ideal sheaves on
$`P(A_1)`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry ProjectiveBundles projectiveBundle

variable {S T : Scheme.{u}} (A : GradedQuasicoherentAlgebra S) (h : A.obj.IsGeneratedInDegreeOne)

/-- An invertible quotient $`q : f^* A_1 \longrightarrow L` comes from a unique map to
$`\operatorname{Proj}_S(A)` over {lean}`f` if and only if its classifying map kills the ideal sheaf
of $`\operatorname{Proj}_S(A)` in $`P(A_1)`. The isomorphism of quotient lines must identify the
pulled-back tautological quotient with {lean}`q`. -/
theorem existsUnique_relativeProj_iff_ker_le {f : T ⟶ S} (L : InvertibleSheaf T)
    (q : ((QuasicoherentSheaf.pullback f).obj (degreeOne.obj A)).obj ⟶ L.obj) [Epi q] :
    (∃! a : {a : T ⟶ A.obj.relativeProj // a ≫ A.obj.relativeProjToBase = f},
      ∃ e : (quotientLine (degreeOne.obj A)
          (a.val ≫ A.relativeProjToProjectiveBundle h)).obj ≅ L.obj,
        quotientOfMap (degreeOne.obj A) (f := f) (a := a.val ≫ A.relativeProjToProjectiveBundle h)
          (by rw [Category.assoc, relativeProjToProjectiveBundle_projection, a.property]) ≫ e.hom =
          (QuasicoherentSheaf.pullbackCompιIso f).inv.app (degreeOne.obj A) ≫ q) ↔
      (A.relativeProjToProjectiveBundle h).ker ≤ (classifyingMap f (degreeOne.obj A) L q).ker :=
  existsUnique_lift_classifyingMap_iff_ker_le (degreeOne.obj A) (A.relativeProjToProjectiveBundle h)
    (A.relativeProjToProjectiveBundle_projection h) L q

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
