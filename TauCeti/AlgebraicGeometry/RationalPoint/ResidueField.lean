/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational points over residue fields

A point $`x` of a scheme $`X` over a field $`k` is a $`\kappa(x)`-rational point of $`X`: the
canonical morphism $`\operatorname{Spec} \kappa(x) \longrightarrow X` lies over
$`\operatorname{Spec} k`. Equivalently, the base change $`X \times_k \kappa(x)` has a section over
$`\operatorname{Spec} \kappa(x)`. This is how a point of $`X` with finite separable residue field
becomes a rational point after a finite separable extension of $`k`.

More generally, the field-valued points with image $`x` over $`\operatorname{Spec} k` correspond to
$`k`-algebra embeddings of $`\kappa(x)` into the field of values.

## Main results

* {forward}`AlgebraicGeometry.Scheme.exists_section_pullback_residueField`: the base change of $`X`
  to the residue field $`\kappa(x)` of a point $`x` has a section over
  $`\operatorname{Spec} \kappa(x)`.
* {forward}`AlgebraicGeometry.Scheme.residueFieldPointEquiv`: embeddings of $`\kappa(x)` over $`k`
  parameterize the points lying over $`x`. Its inverse is characterized by
  {forward}`AlgebraicGeometry.Scheme.residueFieldPointEquiv_symm_eq_iff`.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

universe u

section Field

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- *A point is a rational point over its residue field.* For a point {lean}`x` of a scheme
{lean}`X` over {lean}`k`, the base change $`X \times_k \kappa(x)` has a section over
$`\operatorname{Spec} \kappa(x)`, induced by the canonical morphism
$`\operatorname{Spec} \kappa(x) \longrightarrow X`. -/
theorem exists_section_pullback_residueField (x : X) :
    ∃ s : Spec (.of (X.residueField x)) ⟶ pullback (X ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x)))),
      s ≫ pullback.snd _ _ = 𝟙 _ := by
  refine ⟨pullback.lift (X.fromSpecResidueField x) (𝟙 _) ?_, pullback.lift_snd _ _ _⟩
  rw [X.fromSpecResidueField_comp_over (k := k), Category.id_comp]

end Field

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The {lean}`k`-algebra embeddings of $`\kappa(x)` into {lean}`L` correspond to the
{lean}`L`-valued points over $`\operatorname{Spec} k` with image {lean}`x`. This is the relative
form of {name}`Scheme.SpecToEquivOfField` at {lean}`x`. -/
noncomputable def residueFieldPointEquiv (x : X) :
    (X.residueField x →ₐ[k] L) ≃
      {p : {p : Spec (.of L) ⟶ X // p ≫ (X ↘ Spec (.of k)) = Spec.algebraMap k L} //
        p.val (IsLocalRing.closedPoint L) = x} := by
  have image (y : X) (p : Spec (.of L) ⟶ Spec (X.residueField y)) :
      (p ≫ X.fromSpecResidueField y) (IsLocalRing.closedPoint L) = y :=
    (Scheme.Hom.comp_apply p (X.fromSpecResidueField y) (IsLocalRing.closedPoint L)).trans
      (X.fromSpecResidueField_apply y (p (IsLocalRing.closedPoint L)))
  exact Spec.homEquivAlgHom.symm.trans <| Equiv.ofBijective
    (fun p ↦ ⟨⟨p.val ≫ X.fromSpecResidueField x, by
      rw [Category.assoc, X.fromSpecResidueField_comp_over (k := k)]
      exact p.property⟩, image x p.val⟩)
    ⟨fun p q h ↦ Subtype.ext <| (cancel_mono (X.fromSpecResidueField x)).mp
      (congrArg (fun z ↦ z.val.val) h), by
      rintro ⟨⟨p, hp⟩, hx⟩
      obtain ⟨⟨y, φ⟩, rfl⟩ := (X.SpecToEquivOfField L).symm.surjective p
      simp only [SpecToEquivOfField_symm_apply] at hp hx ⊢
      have hy := (image y (Spec.map φ)).symm.trans hx
      subst y
      refine ⟨⟨Spec.map φ, ?_⟩, rfl⟩
      rwa [Category.assoc, X.fromSpecResidueField_comp_over (k := k)] at hp⟩

/-- The point associated to an embedding of the residue field is obtained by precomposition
with its spectrum map. -/
@[simp]
theorem residueFieldPointEquiv_apply_val (x : X) (φ : X.residueField x →ₐ[k] L) :
    (X.residueFieldPointEquiv x φ).val.val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecResidueField x := by
  rw [residueFieldPointEquiv, Equiv.trans_apply]
  -- The forward function of `Equiv.ofBijective` composes with the residue-field map.
  -- The two subtype projections discard the proofs that the composite lies over the base and x.
  change (Spec.homEquivAlgHom.symm φ).val ≫ X.fromSpecResidueField x = _
  rw [Spec.homEquivAlgHom_symm_apply_val]

/-- The inverse sends a point over {lean}`x` to the embedding whose spectrum map induces that point.
-/
@[simp]
theorem residueFieldPointEquiv_symm_eq_iff (x : X)
    (p : {p : {p : Spec (.of L) ⟶ X // p ≫ (X ↘ Spec (.of k)) = Spec.algebraMap k L} //
      p.val (IsLocalRing.closedPoint L) = x}) (φ : X.residueField x →ₐ[k] L) :
    (X.residueFieldPointEquiv x).symm p = φ ↔
      p.val.val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecResidueField x := by
  rw [Equiv.symm_apply_eq, ← X.residueFieldPointEquiv_apply_val x φ]
  exact ⟨fun h ↦ congrArg (fun q ↦ q.val.val) h, fun h ↦ Subtype.ext (Subtype.ext h)⟩

end AlgebraicGeometry.Scheme
