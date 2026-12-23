/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Unit
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample
import scripts.DocRoles

set_option doc.verso true

/-!
# The integer twists of a projective bundle

For a quasi-coherent module $`E` on a scheme $`S`, the projective bundle
$`P(E) = \operatorname{Proj}_S(\operatorname{Sym} E)` carries twisting sheaves $`\mathcal{O}(m)` for
every $`m \in \mathbb{Z}`
({name}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf`). Since
$`\operatorname{Sym} E` is generated in degree one, they are invertible, and this file provides the
comparisons that make them the integer powers of $`\mathcal{O}(1)`:

* $`\mathcal{O}(0) \cong \mathcal{O}`, from the identification of $`\mathcal{O}(0)` with the
  structure sheaf on every relative $`\operatorname{Proj}`;
* $`\mathcal{O}(m) \otimes \mathcal{O}(n) \cong \mathcal{O}(m + n)`, by multiplication of sections,
  which is an isomorphism because the standard opens of the sections of $`E` cover every chart of
  $`P(E)`.

No finiteness or flatness hypothesis on $`E` is needed. In particular
$`\mathcal{O}(1) \otimes \mathcal{O}(-1) \cong \mathcal{O}`, and in the group of line-bundle classes
of $`P(E)` the class of $`\mathcal{O}(m)` is the $`m`-th power of the class of $`\mathcal{O}(1)`.

## Main definitions

In the namespace {name}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`:

* {forward}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.unitIsoTwistingSheafZero`
  applied to $`S` and $`E`: the isomorphism $`\mathcal{O} \cong \mathcal{O}(0)` on $`P(E)`, the one
  of the relative $`\operatorname{Proj}` of $`\operatorname{Sym} E`
  ({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.unitIsoTwistingSheafZero_def)}`unitIsoTwistingSheafZero_def`).
* {forward}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheafTensorProductIso`
  applied to $`S`, $`E`, $`m` and $`n`: the isomorphism
  $`\mathcal{O}(m) \otimes \mathcal{O}(n) \cong \mathcal{O}(m + n)` on $`P(E)`, given by
  multiplication of sections
  ({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheafTensorProductIso_hom_tmul)}`twistingSheafTensorProductIso_hom_tmul`).

When $`E` is of finite type, the projection $`P(E) \longrightarrow S` is proper, in particular
quasi-compact, so the positive twists $`\mathcal{O}(n)` are relatively ample for it.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.lineBundleClass_twistingSheaf_eq_zpow)}`lineBundleClass_twistingSheaf_eq_zpow`:
  the class of $`\mathcal{O}(m)` is the $`m`-th power of the class of $`\mathcal{O}(1)`.
* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isRelativelyAmple_twistingSheaf)}`isRelativelyAmple_twistingSheaf`:
  for $`E` of finite type and $`n > 0`, the twist $`\mathcal{O}(n)` is relatively ample for the
  projection $`P(E) \longrightarrow S`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* [The Stacks Project, Lemma 27.16.11](https://stacks.math.columbia.edu/tag/01O4)
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TensorProduct

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles

open _root_.AlgebraicGeometry

universe u

variable (S : Scheme.{u}) (E : S.Modules) [E.IsQuasicoherent]

namespace projectiveBundle

/-- *The twisting sheaf $`\mathcal{O}(0)` of a projective bundle is the structure sheaf.* -/
def unitIsoTwistingSheafZero :
    SheafOfModules.unit (projectiveBundle S E).ringCatSheaf ≅ (twistingSheaf S E 0).obj :=
  ((gradedSymmetricAlgebra S).obj ⟨E, inferInstance⟩).obj.relativeProjUnitIsoTwistingSheafZero

/-- The isomorphism $`\mathcal{O} \cong \mathcal{O}(0)` on $`P(E)` is the isomorphism
$`\mathcal{O} \cong \mathcal{O}(0)` of the relative {name}`Proj` of $`\operatorname{Sym} E`,
described in the charts by
{name}`CategoryTheory.CommMon.π_app_relativeProjUnitIsoTwistingSheafZero_hom_app`. -/
theorem unitIsoTwistingSheafZero_def :
    unitIsoTwistingSheafZero S E =
      CommMon.relativeProjUnitIsoTwistingSheafZero
        ((gradedSymmetricAlgebra S).obj ⟨E, inferInstance⟩).obj :=
  (rfl)

/-- *Multiplication identifies $`\mathcal{O}(m) \otimes \mathcal{O}(n)` with $`\mathcal{O}(m + n)`
on a projective bundle.* -/
@[stacks 01O4 "for projective bundles"]
def twistingSheafTensorProductIso (m n : ℤ) :
    TauCeti.SheafOfModules.tensorProduct (projectiveBundle S E).sheaf (twistingSheaf S E m).obj
      (twistingSheaf S E n).obj ≅ (twistingSheaf S E (m + n)).obj :=
  CommMon.relativeProjTwistingSheafTensorProductIso _ m n fun U hU ↦
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) U hU)

/-- On a pure tensor $`s \otimes t` of sections over {lean}`W`, sent into
$`\mathcal{O}(m) \otimes \mathcal{O}(n)` by the unit of sheafification, the isomorphism
$`\mathcal{O}(m) \otimes \mathcal{O}(n) \cong \mathcal{O}(m + n)` is multiplication of sections. -/
theorem twistingSheafTensorProductIso_hom_tmul (m n : ℤ) (W : (projectiveBundle S E).Opens)
    (s : Γ((twistingSheaf S E m).obj, W)) (t : Γ((twistingSheaf S E n).obj, W)) :
    Scheme.Modules.Hom.app
      ((TauCeti.SheafOfModules.tensorProductIso (projectiveBundle S E).sheaf
        (twistingSheaf S E m).obj (twistingSheaf S E n).obj).inv ≫
          (twistingSheafTensorProductIso S E m n).hom) W
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (projectiveBundle S E).ringCatSheaf.obj)).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj
          (R := (projectiveBundle S E).sheaf.obj)
          (twistingSheaf S E m).obj.val (twistingSheaf S E n).obj.val)).app (op W) (s ⊗ₜ t)) =
      ((gradedSymmetricAlgebra S).obj ⟨E, inferInstance⟩).obj.relativeProjTwistingSheafMul W m n
        s t :=
  CommMon.relativeProjTwistingSheafTensorProductIso_hom_tmul _ m n _ W s t

/-- *$`\mathcal{O}(m) \cong \mathcal{O}(1)^{\otimes m}` on a projective bundle*: in the group of
line-bundle classes of $`P(E)`, the class of $`\mathcal{O}(m)` is the {lean}`m`-th power of the
class of $`\mathcal{O}(1)`, for every $`m \in \mathbb{Z}`. -/
theorem lineBundleClass_twistingSheaf_eq_zpow (m : ℤ) :
    LineBundleClass.mk (twistingSheaf S E m) = LineBundleClass.mk (twistingSheaf S E 1) ^ m :=
  CommMon.lineBundleClass_relativeProjTwistingSheaf_eq_zpow _
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) m

/-- *The positive twists of the projective bundle of a finite-type module are relatively ample.* For
{lean}`E` of finite type and $`n > 0`, the twisting sheaf $`\mathcal{O}(n)` of $`P(E)` is relatively
ample for the projection $`P(E) \longrightarrow S`. -/
theorem isRelativelyAmple_twistingSheaf [E.IsFiniteType] {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.mk (twistingSheaf S E n)).IsRelativelyAmple (projection S E) :=
  -- `Sym E` is generated in degree one, and the projection is proper, so quasi-compact.
  (CommMon.isRelativelyAmple_relativeProjTwistingSheaf_iff _
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) hn).mpr <|
    have : IsProper (projection S E) :=
      isProper_relativeProjToBase_gradedSymmetricAlgebra ⟨E, inferInstance⟩
    inferInstance

end projectiveBundle

end TauCeti.AlgebraicGeometry.ProjectiveBundles
