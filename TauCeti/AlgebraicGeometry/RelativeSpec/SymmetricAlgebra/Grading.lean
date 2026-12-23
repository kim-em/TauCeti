/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GlobalSectionsSmul
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero section and scalar multiplication of $`\operatorname{Spec}_X(\operatorname{Sym} F)` on
homogeneous functions

For a quasicoherent sheaf $`F` on a scheme $`X`, the regular functions of
$`\mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` form the graded algebra
$`\operatorname{Sym} F = \bigoplus_n \operatorname{Sym}^n F`. A point
$`t : T \longrightarrow \mathbb{V}(F)` over $`X`, for a scheme $`q : T \longrightarrow X`, pulls
regular functions back along an algebra map
$`\operatorname{Sym} F \longrightarrow q_* \mathcal{O}_T`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecHomIso`), and this algebra map extends
the module map $`F \longrightarrow q_* \mathcal{O}_T` of $`t`
({name (full := TauCeti.AlgebraicGeometry.relativeSpecHomIso_hom_app_app_eq_symmetricAlgebraLift)}`relativeSpecHomIso_hom_app_app_eq_symmetricAlgebraLift`).
This file computes the zero section and the scalar multiplication of $`\mathbb{V}(F)`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`addGrpObjRelativeSpecSymmetricAlgebra`,
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`modObjRelativeSpecSymmetricAlgebra`) on the
homogeneous summands $`\operatorname{Sym}^n F`:

* pulling back along the scalar multiple $`a \cdot t` of $`t` by a function
  $`a : T \longrightarrow \mathbb{A}^1_X` is, on $`\operatorname{Sym}^n F`, pulling back along $`t`
  and then multiplying by $`a^n`
  ({forward (full := TauCeti.AlgebraicGeometry.ιTotal_relativeSpecHomIso_lift_comp_smul)}`ιTotal_relativeSpecHomIso_lift_comp_smul`);
* pulling back along the zero point $`T \longrightarrow X \longrightarrow \mathbb{V}(F)` vanishes on
  $`\operatorname{Sym}^n F` for every $`n \ge 1`
  ({forward (full := TauCeti.AlgebraicGeometry.ιTotal_relativeSpecHomIso_zero)}`ιTotal_relativeSpecHomIso_zero`).

Over an affine open $`\operatorname{Spec} R \subseteq X` with $`F = \widetilde{M}`, these are the
classical formulas for the comorphisms of the zero section and of the scalar multiplication of
$`\operatorname{Spec}(\operatorname{Sym}_R M)`: the augmentation $`\operatorname{Sym}_R M \to R`,
which kills the elements of positive degree, and the coaction
$`\operatorname{Sym}_R M \to R[t] \otimes_R \operatorname{Sym}_R M` sending a homogeneous element
$`s` of degree $`n` to $`t^n \otimes s`. In particular, scalar multiplication by $`\mathbb{A}^1_X`
determines the grading of the regular functions of $`\mathbb{V}(F)`.

Both computations come from the algebra-level statement
{name (full := TauCeti.AlgebraicGeometry.ιTotal_symmetricAlgebraLift_comp_globalSectionsSmul)}`ιTotal_symmetricAlgebraLift_comp_globalSectionsSmul`:
multiplying a module map $`\varphi : F \longrightarrow q_* \mathcal{O}_T` by a global function $`c`
on $`T` multiplies the algebra map $`\operatorname{Sym} F \longrightarrow q_* \mathcal{O}_T`
extending it by $`c^n` on $`\operatorname{Sym}^n F`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.ιTotal_relativeSpecHomIso_lift_comp_smul`: scalar
  multiplication acts on regular functions of degree $`n` by the $`n`-th power of the scalar;
* {forward}`TauCeti.AlgebraicGeometry.ιTotal_relativeSpecHomIso_zero`: the zero section kills
  regular functions of positive degree;
* {forward}`TauCeti.AlgebraicGeometry.gradedRelativeSpecVertex_gradedSymmetricAlgebra`: hence the
  zero section is the vertex of $`\operatorname{Spec}_X(\operatorname{Sym} F)` as the relative
  spectrum of a graded algebra.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra

universe u

noncomputable section

variable {X : Scheme.{u}} {F : QuasicoherentSheaf X}

/-- *Scalar multiplication on homogeneous functions.* For a scheme $`q : T \longrightarrow X` over
{lean}`X`, a function $`a : T \longrightarrow \mathbb{A}^1_X` and a point
$`t : T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)`, pulling a regular function of
degree {lean}`n`, that is a section of $`\operatorname{Sym}^n F`, back along the scalar multiple
$`a \cdot t` is pulling it back along {lean}`t` and multiplying by $`a^n`. -/
theorem ιTotal_relativeSpecHomIso_lift_comp_smul {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) (n : ℕ) :
    ιTotal ((gradedSymmetricAlgebra X).obj F) n ≫
        (((relativeSpecHomIso X).hom.app (op ((symmetricAlgebra X).obj F))).app (op T)
          (lift a t ≫ relativeSpecSymmetricAlgebraSMul F)).hom.hom =
      ιTotal ((gradedSymmetricAlgebra X).obj F) n ≫
        (((relativeSpecHomIso X).hom.app (op ((symmetricAlgebra X).obj F))).app (op T)
          t).hom.hom ≫
          (Scheme.Modules.pushforward T.hom).map (Scheme.Modules.globalSectionsSmul _
            (AffineSpace.homAsOverEquiv T a .unit ^ n)) := by
  rw [relativeSpecHomIso_hom_app_app_eq_symmetricAlgebraLift,
    relativeSpecHomIso_hom_app_app_eq_symmetricAlgebraLift,
    relativeSpecSymmetricAlgebraHomEquiv_lift_comp_smul]
  exact ιTotal_symmetricAlgebraLift_comp_globalSectionsSmul T.hom _ _ n

open scoped AddMonObj in
/-- *The zero section on homogeneous functions.* For a scheme $`q : T \longrightarrow X` over
{lean}`X`, pulling a regular function of positive degree $`n + 1`, that is a section of
$`\operatorname{Sym}^{n+1} F`, back along the zero point
$`T \longrightarrow X \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)` gives zero. -/
theorem ιTotal_relativeSpecHomIso_zero (T : Over X) (n : ℕ) :
    ιTotal ((gradedSymmetricAlgebra X).obj F) (n + 1) ≫
        (((relativeSpecHomIso X).hom.app (op ((symmetricAlgebra X).obj F))).app (op T)
          (0 : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
            ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))).hom.hom = 0 := by
  -- The module map of the zero point is zero, so it is unchanged by multiplication by the
  -- function `0`, which acts by `0ⁿ⁺¹ = 0` in degree `n + 1`.
  have h : relativeSpecSymmetricAlgebraHomEquiv F T 0 =
      relativeSpecSymmetricAlgebraHomEquiv F T 0 ≫ (Scheme.Modules.pushforward T.hom).map
        (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) 0) := by
    rw [T.hom.pushforward_map_globalSectionsSmul_of_eq_zero _ rfl,
      ← relativeSpecSymmetricAlgebraHomAddEquiv_apply, map_zero]
    -- the zero of the group of module maps `F ⟶ q_* 𝒪_T` is the zero morphism of `X.Modules`
    exact (zero_comp (C := X.Modules)).symm
  rw [relativeSpecHomIso_hom_app_app_eq_symmetricAlgebraLift]
  refine ((congrArg (fun φ ↦ ιTotal ((gradedSymmetricAlgebra X).obj F) (n + 1) ≫
    (symmetricAlgebraLift (B := T.hom.pushforwardStructureAlgebra) φ).hom.hom) h).trans
      (ιTotal_symmetricAlgebraLift_comp_globalSectionsSmul T.hom _ 0 (n + 1))).trans ?_
  -- `rw` cannot build its motive here, as the goal mixes the `X.Modules` and
  -- `SheafOfModules` category instances, so the vanishing is applied as a term
  exact (congrArg (fun f ↦ ιTotal ((gradedSymmetricAlgebra X).obj F) (n + 1) ≫
    (symmetricAlgebraLift (B := T.hom.pushforwardStructureAlgebra)
      (relativeSpecSymmetricAlgebraHomEquiv F T 0)).hom.hom ≫ f)
        (T.hom.pushforward_map_globalSectionsSmul_of_eq_zero _ (zero_pow n.succ_ne_zero))).trans
        ((congrArg (ιTotal ((gradedSymmetricAlgebra X).obj F) (n + 1) ≫ ·)
          (comp_zero (C := X.Modules))).trans (comp_zero (C := X.Modules)))

open scoped AddMonObj in
/-- *The vertex of $`\operatorname{Spec}_X(\operatorname{Sym} F)` is its zero section.* The vertex
of the relative spectrum of the graded algebra $`\operatorname{Sym} F`, given by the augmentation
$`\operatorname{Sym} F \longrightarrow \operatorname{Sym}^0 F = \mathcal{O}_X`, is the zero section
of the additive group scheme $`\operatorname{Spec}_X(\operatorname{Sym} F)`. -/
@[simp]
theorem gradedRelativeSpecVertex_gradedSymmetricAlgebra :
    gradedRelativeSpecVertex ((gradedSymmetricAlgebra X).obj F) =
      (0 : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) := by
  apply relativeSpecHomIso_hom_app_app_injective
  rw [relativeSpecHomIso_hom_app_app_gradedRelativeSpecVertex]
  exact ((eq_augmentation_iff _ _).2 (ιTotal_relativeSpecHomIso_zero _)).symm

end

end TauCeti.AlgebraicGeometry
