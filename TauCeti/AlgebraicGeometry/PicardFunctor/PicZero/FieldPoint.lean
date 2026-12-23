/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Pic}^0_{X/S}` at field-valued points, and its torsion

Let $`f : X \longrightarrow S` be a morphism of schemes and
$`g : \operatorname{Spec} L \longrightarrow S` a point with values in a field $`L`, with fibre
$`X_L = \operatorname{Spec} L \times_S X`. The value of the relative Picard presheaf at $`g` is
$`\operatorname{Pic}(X_L) / \operatorname{Pic}(\operatorname{Spec} L) = \operatorname{Pic}(X_L)`,
because every line bundle on the spectrum of a field is trivial
({name}`TauCeti.AlgebraicGeometry.relativePicardPresheafObjMulEquiv`). This file identifies the
value of the degree-zero subfunctor $`\operatorname{Pic}^0_{X/S}` at $`g` inside it.

When $`f` is quasi-compact and quasi-separated, a geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} L` only extends the ground field of
$`X_L`, which does not change the Euler-characteristic degree of a line bundle
({name}`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback`). So the fibre degree of a
class on $`X_L` at every geometric point is its degree over $`L`
({name}`TauCeti.AlgebraicGeometry.relativePicardFiberDegree_mk_eq_eulerDegree`, in
{module}`TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange`), and the class lies in
$`\operatorname{Pic}^0_{X/S}` at $`g` exactly when its degree over $`L` is zero. The field $`L` is
arbitrary; it need not be perfect or algebraically closed.

For a smooth proper geometrically connected family of curves, the $`n`-torsion of
$`\operatorname{Pic}^0_{X/S}(T)` is the $`n`-torsion of
$`\operatorname{Pic}(X_T) / \operatorname{Pic}(T)` for every nonzero integer $`n`
({name}`TauCeti.AlgebraicGeometry.relativePicardDegreeZeroTorsionMulEquiv`). When
$`\operatorname{Pic}(T)` is trivial, as for $`T = \operatorname{Spec} L`, it is therefore the
$`n`-torsion $`\operatorname{Pic}(X_T)[n]` of the Picard group of $`X_T`
({name}`TauCeti.AlgebraicGeometry.relativePicardDegreeZeroTorsionLineBundleClassMulEquiv`, also in
{module}`TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Basic`). No rational point and no
hypothesis on the characteristic is needed. This is the form in which torsion of a scheme
representing $`\operatorname{Pic}^0_{X/S}` is compared with torsion line bundles on the curve
$`X_L`: the points of the representing scheme with values in $`L` are the sections of
$`\operatorname{Pic}^0_{X/S}` at $`\operatorname{Spec} L`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.mem_relativePicardDegreeZeroSubfunctor_obj_iff_eulerDegree_eq_zero`:
  a section at $`\operatorname{Spec} L` lies in $`\operatorname{Pic}^0_{X/S}` exactly when its class
  on $`X_L` has degree zero.

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Sections 9.2 and 9.5.
* The Stacks Project, [Tag 0CDN](https://stacks.math.columbia.edu/tag/0CDN), where the
  $`\mathcal{l}`-torsion of the Picard group of a curve is made rational over a finite separable
  extension.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

section FieldPoint

variable [QuasiCompact f] [QuasiSeparated f] {L : Type u} [Field L]
  (g : Spec (.of L) ⟶ S)

/-- *$`\operatorname{Pic}^0_{X/S}` at a field-valued point.* For {lean}`f` quasi-compact and
quasi-separated and a point $`g : \operatorname{Spec} L \longrightarrow S`, a section of
$`\operatorname{Pic}(X_L) / \operatorname{Pic}(\operatorname{Spec} L) = \operatorname{Pic}(X_L)` at
{lean}`g`, with $`X_L = \operatorname{Spec} L \times_S X`, lies in $`\operatorname{Pic}^0_{X/S}`
exactly when its line-bundle class on $`X_L` has degree zero over {lean}`L`. -/
theorem mem_relativePicardDegreeZeroSubfunctor_obj_iff_eulerDegree_eq_zero
    (c : (relativePicardPresheaf f).obj (op (Over.mk g))) :
    c ∈ (relativePicardDegreeZeroSubfunctor f).obj (op (Over.mk g)) ↔
      letI : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
      haveI : Subsingleton (LineBundleClass (op (Over.mk g)).unop.left) :=
        inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of L))))
      LineBundleClass.eulerDegree L (X := pullback g f)
        (relativePicardPresheafObjMulEquiv f (op (Over.mk g)) c) = 0 := by
  -- `X_L` is quasi-compact and quasi-separated, as a base change of `f`.
  have : CompactSpace ↥(pullback g f) :=
    (quasiCompact_iff_compactSpace (pullback.fst g f)).mp inferInstance
  have : QuasiSeparatedSpace ↥(pullback g f) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
  have : Subsingleton (LineBundleClass (op (Over.mk g)).unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of L))))
  obtain ⟨a, rfl⟩ := (relativePicardPresheafObjMulEquiv f (op (Over.mk g))).symm.surjective c
  rw [mem_relativePicardDegreeZeroSubfunctor_obj_iff, MulEquiv.apply_symm_apply,
    relativePicardPresheafObjMulEquiv_symm_apply]
  exact forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq f g a

end FieldPoint

end

end AlgebraicGeometry

end TauCeti
