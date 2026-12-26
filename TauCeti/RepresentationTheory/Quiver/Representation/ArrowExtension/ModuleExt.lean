/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.HomDifferentialExt
public import TauCeti.Algebra.Homology.Ext.Equivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hom cokernel computes $`\operatorname{Ext}^1` over the path algebra

Let $`Q` be a quiver with finitely many vertices over a field $`k`, whose path algebra $`kQ` is
small in the universe of the vertex spaces, and write $`F` for the forward functor of
{name}`TauCeti.quiverRepEquivalence`, from representations to $`kQ`-modules. For representations
$`M` and $`N`, the cokernel of the Hom differential $`f_i \mapsto N(a) f_i - f_j M(a)` is
$`k`-linearly isomorphic to native $`\operatorname{Ext}^1_{kQ}(F(M), F(N))`:

```
(⨁_{a : i ⟶ j} Hom_k(Mᵢ, Nⱼ)) ⧸ range (homDifferential M N) ≃ₗ[k] Ext¹_{kQ}(F M, F N).
```

The class of an arrow family $`c` goes to the extension class of the image in $`kQ`-modules of the
upper triangular extension
$`0 \longrightarrow N \longrightarrow \operatorname{arrowExtension}(M, N, c) \longrightarrow M \longrightarrow 0`
with corner $`c` ({forward}`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk`). The
comparison is natural in both variables, and for pointwise finite-dimensional representations it
turns the Euler form into
$`\dim \operatorname{Hom}(M, N) - \dim \operatorname{Ext}^1_{kQ}(F(M), F(N))`.

Neither acyclicity of $`Q`, nor finiteness of the arrows, nor finite-dimensionality of the vertex
spaces is needed for the comparison. It is the representation-category comparison
{name}`TauCeti.QuiverRep.homDifferentialCokerEquivExt`, whose enough-projectives hypothesis is
supplied by {name}`TauCeti.QuiverRep.enoughProjectives`, followed by the action of the equivalence
on $`\operatorname{Ext}` groups, {name}`TauCeti.extLinearEquivOfEquivalence`.

## Main definitions

* {forward}`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt`: the comparison of the Hom
  cokernel with $`\operatorname{Ext}^1` over the path algebra.

## Main results

* {forward}`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk`: its value on an arrow family.
* {forward}`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_apply`: it is the image of the
  comparison in the representation category, for any choice of $`\operatorname{Ext}` groups there.
* {forward}`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk_comp_mk₀` and
  {forward}`TauCeti.QuiverRep.mk₀_comp_homDifferentialCokerEquivModuleExt_mk`: naturality in the
  second and first variable.
* {forward}`TauCeti.QuiverRep.nonempty_homDifferential_coker_linearEquiv_ext`: the Hom cokernel and
  $`\operatorname{Ext}^1` over the path algebra are isomorphic vector spaces.
* {forward}`TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext`: the Euler form of the
  dimension vectors is $`\dim \operatorname{Hom} - \dim \operatorname{Ext}^1`.

## References

* W. Crawley-Boevey, _Lectures on Representations of Quivers_, §1, the exact sequence in the proof
  of consequence (3), and consequence (3) itself for the Euler form.
* H. Derksen and J. Weyman, _An Introduction to Quiver Representations_, Chapter 1.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Abelian

universe u v w t e e'

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]

section Comparison

variable [Finite Q] [Small.{t} (pathAlgebra k Q)]
  [HasExt.{e} (ModuleCat.{t} (pathAlgebra k Q))]

/-- *The Hom cokernel computes $`\operatorname{Ext}^1` over the path algebra.* For representations
{lean}`M` and {lean}`N` of a quiver with finitely many vertices, the cokernel of the Hom
differential is {lean}`k`-linearly isomorphic to $`\operatorname{Ext}^1` between the corresponding
modules over the path algebra. The class of an arrow family goes to the class of its upper
triangular extension ({forward}`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk`). -/
noncomputable def homDifferentialCokerEquivModuleExt (M N : QuiverRep.{u, v, w, t} k Q) :
    (HomArrow M N ⧸ (homDifferential M N).range) ≃ₗ[k]
      Ext.{e} ((quiverRepEquivalence k Q).functor.obj M)
        ((quiverRepEquivalence k Q).functor.obj N) 1 :=
  letI := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  (homDifferentialCokerEquivExt M N).trans
    (extLinearEquivOfEquivalence k (quiverRepEquivalence k Q) M N 1)

variable {M N : QuiverRep.{u, v, w, t} k Q}

/-- The comparison sends the class of an arrow family {lean}`c` to the extension class of the image
in path-algebra modules of the upper triangular extension with corner {lean}`c`. -/
@[simp]
theorem homDifferentialCokerEquivModuleExt_mk (c : HomArrow M N) :
    homDifferentialCokerEquivModuleExt M N (Submodule.Quotient.mk c) =
      ((arrowExtensionComplex_shortExact M N c).map_of_exact
        (quiverRepEquivalence k Q).functor).extClass := by
  let := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  rw [homDifferentialCokerEquivModuleExt, LinearEquiv.trans_apply,
    homDifferentialCokerEquivExt_mk M N c]
  -- The extension class is typed by the end terms of the arrow extension, which are `M` and `N`
  -- by `arrowExtensionComplex_X₃` and `arrowExtensionComplex_X₁`; naming `M` and `N` lets the
  -- application lemma match it.
  exact (extLinearEquivOfEquivalence_apply (X := M) (Y := N) k _ _).trans
    (Ext.mapExactFunctor_extClass _ (arrowExtensionComplex_shortExact M N c))

/-- The comparison is the image under {name}`TauCeti.quiverRepEquivalence` of the comparison
{name}`TauCeti.QuiverRep.homDifferentialCokerEquivExt` in the representation category, whichever
{name}`Ext` groups are chosen there. -/
theorem homDifferentialCokerEquivModuleExt_apply [HasExt.{e'} (QuiverRep.{u, v, w, t} k Q)]
    (x : HomArrow M N ⧸ (homDifferential M N).range) :
    homDifferentialCokerEquivModuleExt M N x =
      (homDifferentialCokerEquivExt.{u, v, w, t, e'} M N x).mapExactFunctor
        (quiverRepEquivalence k Q).functor := by
  induction x using Submodule.Quotient.induction_on with
  | _ c =>
    rw [homDifferentialCokerEquivModuleExt_mk, homDifferentialCokerEquivExt_mk]
    exact (Ext.mapExactFunctor_extClass _ _).symm

/-- *Naturality in the second variable*: pushing the class of an arrow family forward along a
morphism $`g : N \longrightarrow N'` gives the class of the arrow family postcomposed with
{lean}`g`. -/
theorem homDifferentialCokerEquivModuleExt_mk_comp_mk₀ {N' : QuiverRep.{u, v, w, t} k Q}
    (c : HomArrow M N) (g : N ⟶ N') :
    (homDifferentialCokerEquivModuleExt M N (Submodule.Quotient.mk c)).comp
        (Ext.mk₀ ((quiverRepEquivalence k Q).functor.map g)) (add_zero 1) =
      homDifferentialCokerEquivModuleExt M N'
        (Submodule.Quotient.mk fun i j a ↦ (homVertex N N' g j).comp (c i j a)) := by
  let := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  rw [homDifferentialCokerEquivModuleExt_apply, homDifferentialCokerEquivModuleExt_apply,
    ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp]
  congr 1
  rw [homDifferentialCokerEquivExt_mk, homDifferentialCokerEquivExt_mk]
  exact arrowExtension_extClass_comp_mk₀ c _ g fun _ _ _ ↦ rfl

/-- *Naturality in the first variable*: pulling the class of an arrow family back along a morphism
$`f : M' \longrightarrow M` gives the class of the arrow family precomposed with {lean}`f`. -/
theorem mk₀_comp_homDifferentialCokerEquivModuleExt_mk {M' : QuiverRep.{u, v, w, t} k Q}
    (f : M' ⟶ M) (c : HomArrow M N) :
    (Ext.mk₀ ((quiverRepEquivalence k Q).functor.map f)).comp
        (homDifferentialCokerEquivModuleExt M N (Submodule.Quotient.mk c)) (zero_add 1) =
      homDifferentialCokerEquivModuleExt M' N
        (Submodule.Quotient.mk fun i j a ↦ (c i j a).comp (homVertex M' M f i)) := by
  let := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  rw [homDifferentialCokerEquivModuleExt_apply, homDifferentialCokerEquivModuleExt_apply,
    ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp]
  congr 1
  rw [homDifferentialCokerEquivExt_mk, homDifferentialCokerEquivExt_mk]
  exact (arrowExtension_extClass_naturality _ c f (𝟙 N) fun _ _ _ ↦ by
    rw [homVertex_id, LinearMap.id_comp]).symm.trans (Ext.comp_mk₀_id _)

variable (M N)

/-- *The cokernel of the Hom differential is $`\operatorname{Ext}^1` over the path algebra*, as
vector spaces. Neither acyclicity of the quiver nor finiteness of its arrows or of the vertex spaces
is needed. -/
theorem nonempty_homDifferential_coker_linearEquiv_ext :
    Nonempty ((HomArrow M N ⧸ (homDifferential M N).range) ≃ₗ[k]
      Ext.{e} ((quiverRepEquivalence k Q).functor.obj M)
        ((quiverRepEquivalence k Q).functor.obj N) 1) :=
  ⟨homDifferentialCokerEquivModuleExt M N⟩

end Comparison

/-- *The Euler form is $`\dim \operatorname{Hom} - \dim \operatorname{Ext}^1`.* For pointwise
finite-dimensional representations of a quiver with finitely many vertices and arrows, the Euler
form of the dimension vectors is the dimension of the morphism space minus the dimension of
$`\operatorname{Ext}^1` between the corresponding modules over the path algebra, both cast to
$`\mathbb{Z}` before subtracting. -/
theorem eulerForm_eq_finrank_hom_sub_finrank_ext [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] [HasExt.{e} (ModuleCat.{t} (pathAlgebra k Q))]
    (M N : QuiverRep.{u, v, w, t} k Q)
    (hM : ∀ i : Q, FiniteDimensional k (M.obj i)) (hN : ∀ i : Q, FiniteDimensional k (N.obj i)) :
    eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector N i : ℤ)) =
      (Module.finrank k (M ⟶ N) : ℤ) -
        Module.finrank k (Ext.{e} ((quiverRepEquivalence k Q).functor.obj M)
          ((quiverRepEquivalence k Q).functor.obj N) 1) := by
  rw [eulerForm_eq_finrank_hom_sub_finrank_coker M N hM hN,
    (homDifferentialCokerEquivModuleExt M N).finrank_eq]

end TauCeti.QuiverRep
