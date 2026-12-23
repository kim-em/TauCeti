/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational points of a vector bundle over a point

Let $`E` be a finite locally free sheaf on a scheme $`X` and $`x` a point of $`X`, with residue
field $`\kappa(x)` and canonical morphism
$`\iota : \operatorname{Spec} \kappa(x) \longrightarrow X`. The $`\kappa(x)`-rational points of the
total space $`\mathbb{V}(E) = \operatorname{Spec}_X(\operatorname{Sym} E^\vee)` lying over $`x`,
that is the morphisms $`\operatorname{Spec} \kappa(x) \longrightarrow \mathbb{V}(E)` over $`X`, are
the vectors of the fibre $`E_x \otimes_{\mathcal{O}_{X,x}} \kappa(x)` of $`E` at $`x`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceResidueFieldHomEquiv)}`totalSpaceResidueFieldHomEquiv`).

This combines three identifications: points of $`\mathbb{V}(E)` over $`\iota` are sections
$`\mathcal{O} \longrightarrow \iota^* E`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv`), such sections are the global
sections of $`\iota^* E` ({name}`AlgebraicGeometry.Scheme.Modules.unitHomEquivTop`), and these are
the fibre $`\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x`
({name}`AlgebraicGeometry.Scheme.Modules.residueFieldPullbackSectionsEquiv`). The vector
$`c \otimes s_x` given by the germ of a section $`s` of $`E` near $`x` corresponds to the point
whose section is $`c` times the pullback of $`s`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceResidueFieldHomEquiv_symm_tmul_germ)}`totalSpaceResidueFieldHomEquiv_symm_tmul_germ`).

Here $`\mathbb{V}(E)` means $`\operatorname{Spec}_X(\operatorname{Sym} E^\vee)`, covariantly in
$`E`; see the module docstring of {module}`TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace` for
the comparison with the convention $`V(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` of the
references.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (x : X)

/-- *Rational points of a vector bundle over a point are the vectors of its fibre.* For a finite
locally free sheaf {lean}`E` on {lean}`X` and a point {lean}`x` of {lean}`X`, the morphisms
$`\operatorname{Spec} \kappa(x) \longrightarrow \mathbb{V}(E) = \operatorname{Spec}_X(\operatorname{Sym} E^\vee)`
over {lean}`X` correspond to the vectors of the fibre $`\kappa(x) \otimes_{\mathcal{O}_{X,x}} E_x`
of {lean}`E` at {lean}`x`. -/
def totalSpaceResidueFieldHomEquiv :
    (Over.mk (X.fromSpecResidueField x) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) ≃
        X.residueField x ⊗[X.presheaf.stalk x] E.obj.presheaf.stalk x :=
  (totalSpaceHomEquiv E (Over.mk (X.fromSpecResidueField x))).trans <|
    (Scheme.Modules.unitHomEquivTop _).trans
      (Scheme.Modules.residueFieldPullbackSectionsEquiv x E.obj).symm.toEquiv

/-- A point of $`\mathbb{V}(E)` over {lean}`x` is sent to the vector of the fibre corresponding to
the global section of $`\iota^* E` given by its section $`\mathcal{O} \longrightarrow \iota^* E`. -/
theorem totalSpaceResidueFieldHomEquiv_apply
    (f : Over.mk (X.fromSpecResidueField x) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceResidueFieldHomEquiv E x f =
      (Scheme.Modules.residueFieldPullbackSectionsEquiv x E.obj).symm
        (Scheme.Modules.unitHomEquivTop _
          (totalSpaceHomEquiv E (Over.mk (X.fromSpecResidueField x)) f)) :=
  (rfl)

/-- A vector {lean}`v` of the fibre is sent to the point of $`\mathbb{V}(E)` over {lean}`x` whose
section $`\mathcal{O} \longrightarrow \iota^* E` is the global section of $`\iota^* E` corresponding
to {lean}`v`. -/
theorem totalSpaceResidueFieldHomEquiv_symm_apply
    (v : X.residueField x ⊗[X.presheaf.stalk x] E.obj.presheaf.stalk x) :
    (totalSpaceResidueFieldHomEquiv E x).symm v =
      (totalSpaceHomEquiv E (Over.mk (X.fromSpecResidueField x))).symm
        ((Scheme.Modules.unitHomEquivTop _).symm
          (Scheme.Modules.residueFieldPullbackSectionsEquiv x E.obj v)) :=
  (rfl)

/-- The point of $`\mathbb{V}(E)` over {lean}`x` given by the vector $`c \otimes s_x`, for a section
{lean}`s` of {lean}`E` over an open $`V \ni x`, is the point whose section of $`\iota^* E` is
{lean}`c` times the pullback of {lean}`s` along
$`\iota : \operatorname{Spec} \kappa(x) \longrightarrow X`. -/
@[simp]
theorem totalSpaceResidueFieldHomEquiv_symm_tmul_germ {V : X.Opens} (hx : x ∈ V)
    (c : X.residueField x) (s : Γ(E.obj, V)) :
    (totalSpaceResidueFieldHomEquiv E x).symm (c ⊗ₜ E.obj.presheaf.germ V x hx s) =
      (totalSpaceHomEquiv E (Over.mk (X.fromSpecResidueField x))).symm
        ((Scheme.Modules.unitHomEquivTop _).symm
          (c • Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField x) E.obj V ⊤
            (Scheme.fromSpecResidueField_preimage_eq_top x hx).ge s)) :=
  -- The inverse of the composite equivalence applies the three inverses in turn.
  congrArg (fun t ↦ (totalSpaceHomEquiv E (Over.mk (X.fromSpecResidueField x))).symm
      ((Scheme.Modules.unitHomEquivTop _).symm t))
    (Scheme.Modules.residueFieldPullbackSectionsEquiv_tmul_germ x E.obj hx c s)

end

end TauCeti.AlgebraicGeometry
