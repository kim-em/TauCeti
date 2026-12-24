/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Jacobi.ContactLine
public import TauCeti.Geometry.Manifold.Distribution.Preserving.Opens
public import TauCeti.Geometry.Manifold.Distribution.Quotient.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the Jacobi Lie algebra of a contact structure to an open subset

Let $`\xi` be a smooth contact structure on a nonempty Hausdorff manifold $`M`, with contact line
$`L = TM / \xi`, and let $`U` be a nonempty open subset of $`M`. The restriction
$`\xi|_U : x \mapsto (d\iota_x)^{-1}(\xi(x))` of $`\xi` along the inclusion $`\iota : U \to M` is a
contact structure on $`U` ({name}`TauCeti.IsContactDistribution.comap_mfderiv_subtypeVal`), whose
contact line is the part of $`L` over $`U` ({name}`TauCeti.quotientOpensEquiv`). This file shows
that restricting sections of the contact line to $`U` is a morphism of Lie algebras

$`s \mapsto s|_U : \operatorname{JacobiLieAlgebra}(\xi) \to \operatorname{JacobiLieAlgebra}(\xi|_U)`

({forward}`TauCeti.IsContactDistribution.jacobiLieAlgebraRestrict`), so the Jacobi bracket of $`\xi`
is local. The bracket of the Jacobi Lie algebra is transported from the Lie bracket of contact
vector fields, so the restriction is built from them: restriction of vector fields is a morphism of
Lie algebras ({name}`TopologicalSpace.Opens.restrictVectorFieldLieHom`) sending contact vector
fields of $`\xi` to contact vector fields of $`\xi|_U`
({name}`TopologicalSpace.Opens.restrictPreservesDistributionLieHom`). The contact vector field of
$`s|_U` is then the restriction of the contact vector field of $`s`
({forward}`TauCeti.IsContactDistribution.contactVectorFieldLieEquiv_jacobiLieAlgebraRestrict`), the
section $`[X]` of a smooth vector field restricts to the section of its restriction $`X|_U`
({forward}`TauCeti.IsContactDistribution.jacobiLieAlgebraRestrict_mkQ`), and the restriction of any
section $`s` takes the values of $`s`
({forward}`TauCeti.IsContactDistribution.jacobiLieAlgebraRestrict_apply`).

Locality makes the bracket computable in contact forms defined only on open subsets. A contact
structure need not be the kernel of a global one-form, but near every point it is the kernel of a
contact form on an open neighbourhood. If $`\alpha` is a one-form on an open subset $`U` whose
kernel is $`\xi` near $`x \in U`, then for smooth vector fields $`V` and $`W` on $`M`

$`[[V], [W]](x) = [z] \iff \alpha_x(z) = \{\alpha(V), \alpha(W)\}_\alpha(x)`

({forward}`TauCeti.IsContactDistribution.lie_mkQ_apply_eq_mkQ_iff_of_opens`), where the right side
is the Jacobi bracket of $`\alpha` on $`U` of the functions representing the restricted sections. So
the Jacobi bracket of sections of the contact line is glued from the Jacobi brackets of local
contact forms, without a coorientation. A section is determined by its restrictions to the members
of an open cover
({forward}`TauCeti.IsContactDistribution.JacobiLieAlgebra.ext_of_jacobiLieAlgebraRestrict`).

## Main definitions

* {forward}`TauCeti.IsContactDistribution.jacobiLieAlgebraRestrict`: restriction of sections of the
  contact line to an open subset, as a morphism of Lie algebras.

## Main results

* {forward}`TauCeti.IsContactDistribution.jacobiLieAlgebraRestrict_apply`: $`s|_U` takes the values
  of $`s`.
* {forward}`TauCeti.IsContactDistribution.jacobiLieAlgebraRestrict_mkQ`: $`[X]|_U = [X|_U]`.
* {forward}`TauCeti.IsContactDistribution.contactVectorFieldLieEquiv_jacobiLieAlgebraRestrict`: the
  contact vector field of $`s|_U` is the restriction of the contact vector field of $`s`.
* {forward}`TauCeti.IsContactDistribution.lie_mkQ_apply_eq_mkQ_iff_of_opens`: the bracket of
  sections in a contact form defined on an open subset.

## References

* P. Libermann, C.-M. Marle, _Symplectic Geometry and Analytical Mechanics_, D. Reidel, 1987,
  Chapter V, Sections 13–14 (infinitesimal automorphisms of a contact structure and the Lie
  algebra of sections of the contact line).
* A. A. Kirillov, _Local Lie algebras_, Russian Math. Surveys 31 (1976), 55–75 (Lie brackets on
  sections of line bundles are local).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}

namespace IsContactDistribution

variable [Nonempty M] (hD : IsContactDistribution I ∞ D) (U : Opens M) [Nonempty U]

/-! ### Restriction of sections of the contact line -/

/-- At a point {lean}`x` of {lean}`U`, the section $`[X|_U]` of the restriction $`X|_U` of a smooth
vector field {lean}`X` takes the value $`[X](x)`, read in the contact line of $`\xi|_U`. -/
theorem mkQ_restrictVectorFieldLieHom_apply (X : (LieAlgebroid.tangent I M).Sections) (x : U) :
    (hD.comap_mfderiv_subtypeVal (by simp) U).mkQ (U.restrictVectorFieldLieHom X) x =
      (quotientOpensEquiv D x).symm (hD.mkQ X x) := by
  simp [Manifold.tangentSpaceOpenEquiv_symm_apply]
  -- The two classes agree: `T_x U` and `T_x M` are the same space `E` by definition.
  rfl

variable [T2Space M]

/-- *Restriction of the Jacobi Lie algebra to an open subset.* The restriction $`s \mapsto s|_U` of
smooth sections of the contact line of a contact structure $`\xi` to an open subset {lean}`U`, with
values read in the contact line of the restricted contact structure $`\xi|_U`
({forward}`TauCeti.IsContactDistribution.jacobiLieAlgebraRestrict_apply`), is a morphism of Lie
algebras from the Jacobi Lie algebra of $`\xi` to that of $`\xi|_U`: the Jacobi bracket is local.

It is the restriction of contact vector fields, transported along the isomorphisms $`s \mapsto X_s`
of the Jacobi Lie algebras with the Lie algebras of contact vector fields. -/
def jacobiLieAlgebraRestrict :
    hD.JacobiLieAlgebra →ₗ⁅ℝ⁆ (hD.comap_mfderiv_subtypeVal (by simp) U).JacobiLieAlgebra :=
  (hD.comap_mfderiv_subtypeVal (by simp) U).contactVectorFieldLieEquiv.symm.toLieHom.comp
    (U.restrictPreservesDistributionLieHom.comp hD.contactVectorFieldLieEquiv.toLieHom)

/-- The restriction of a section {lean}`s` of the contact line is the section of the restriction
$`(X_s)|_U` of its contact vector field. -/
theorem jacobiLieAlgebraRestrict_eq_mkQ (s : hD.JacobiLieAlgebra) :
    hD.jacobiLieAlgebraRestrict U s = (hD.comap_mfderiv_subtypeVal (by simp) U).mkQ
      (U.restrictVectorFieldLieHom (hD.contactVectorFieldLieEquiv s)) := by
  simp [jacobiLieAlgebraRestrict]

/-- The restriction of a section {lean}`s` of the contact line to an open subset {lean}`U` takes, at
$`x \in U`, the value {lean}`s x`, read in the contact line of $`\xi|_U`. -/
@[simp]
theorem jacobiLieAlgebraRestrict_apply (s : hD.JacobiLieAlgebra) (x : U) :
    hD.jacobiLieAlgebraRestrict U s x = (quotientOpensEquiv D x).symm (s x) := by
  conv_rhs => rw [← mkQ_contactVectorFieldLieEquiv hD s]
  rw [jacobiLieAlgebraRestrict_eq_mkQ, mkQ_restrictVectorFieldLieHom_apply]

/-- *The restriction of the section of a vector field is the section of its restriction*:
$`[X]|_U = [X|_U]`. -/
@[simp]
theorem jacobiLieAlgebraRestrict_mkQ (X : (LieAlgebroid.tangent I M).Sections) :
    hD.jacobiLieAlgebraRestrict U (hD.mkQ X) =
      (hD.comap_mfderiv_subtypeVal (by simp) U).mkQ (U.restrictVectorFieldLieHom X) :=
  JacobiLieAlgebra.ext fun x ↦ by
    rw [jacobiLieAlgebraRestrict_apply, mkQ_restrictVectorFieldLieHom_apply]

/-- *The contact vector field of a restricted section is the restricted contact vector field.* For a
section {lean}`s` of the contact line of $`\xi`, the contact vector field $`X_{s|_U}` of $`\xi|_U`
in the class of $`s|_U` is the restriction $`(X_s)|_U` of the contact vector field of {lean}`s`. -/
@[simp]
theorem contactVectorFieldLieEquiv_jacobiLieAlgebraRestrict (s : hD.JacobiLieAlgebra) :
    ((hD.comap_mfderiv_subtypeVal (by simp) U).contactVectorFieldLieEquiv
        (hD.jacobiLieAlgebraRestrict U s) : (LieAlgebroid.tangent I U).Sections) =
      U.restrictVectorFieldLieHom (hD.contactVectorFieldLieEquiv s) := by
  simp only [jacobiLieAlgebraRestrict, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    LieEquiv.apply_symm_apply, TopologicalSpace.Opens.coe_restrictPreservesDistributionLieHom_apply]

variable {hD} in
/-- *A section of the contact line is determined by its restrictions to an open cover.* If two
sections of the contact line of $`\xi` have the same restriction to every member of a family of
nonempty open subsets covering {lean}`M`, they are equal. -/
theorem JacobiLieAlgebra.ext_of_jacobiLieAlgebraRestrict {ι : Type*} {V : ι → Opens M}
    [∀ i, Nonempty (V i)] (hV : ⋃ i, (V i : Set M) = univ) {s t : hD.JacobiLieAlgebra}
    (h : ∀ i, hD.jacobiLieAlgebraRestrict (V i) s = hD.jacobiLieAlgebraRestrict (V i) t) :
    s = t := by
  refine JacobiLieAlgebra.ext fun x ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hV ▸ mem_univ x)
  have hx := congrArg (· ⟨x, hi⟩) (h i)
  simpa using hx

/-! ### The bracket in a contact form on an open subset -/

open SmoothForm in
/-- *The bracket of sections of the contact line in a contact form on an open subset.* Let {lean}`α`
be a smooth one-form on an open subset {lean}`U` of {lean}`M` whose kernel is $`\xi` near a point
{lean}`x` of {lean}`U`. Then $`\alpha_x` identifies the fibre of the contact line at {lean}`x` with
$`\mathbb{R}`, and the bracket of the sections $`[V]` and $`[W]` of smooth vector fields on
{lean}`M` is read in this trivialization as the Jacobi bracket on {lean}`U` of their
representatives: $`[[V], [W]](x) = [z]` exactly when
$`\alpha_x(z) = \{\alpha(V), \alpha(W)\}_\alpha(x)`. No contact form defined on all of {lean}`M` is
needed. -/
theorem lie_mkQ_apply_eq_mkQ_iff_of_opens {U : Opens M} {α : SmoothForm I U ℝ 1} {x : U}
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) (V W : (LieAlgebroid.tangent I M).Sections)
    (z : TangentSpace I (x : M)) :
    ⁅hD.mkQ V, hD.mkQ W⁆ x = (D x).mkQ z ↔
      α.val x ![(Manifold.tangentSpaceOpenEquiv x).symm z] = α.jacobiBracket
        (fun y ↦ α.val y ![(Manifold.tangentSpaceOpenEquiv y).symm
          ((LieAlgebroid.tangent I M).sectionsEquiv V y)])
        (fun y ↦ α.val y ![(Manifold.tangentSpaceOpenEquiv y).symm
          ((LieAlgebroid.tangent I M).sectionsEquiv W y)]) x := by
  have : Nonempty U := ⟨x⟩
  set hU := hD.comap_mfderiv_subtypeVal (by simp) U
  -- Read the bracket at `x` in the contact line of `ξ|_U`, where `α` is defined.
  have hαD' : ∀ᶠ y in 𝓝 x, α.kerDistribution y =
      (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap :=
    hαD.mono fun y hy ↦ by rw [hy, Submodule.comap_mfderiv_subtype_val]
  have h := hU.lie_mkQ_apply_eq_mkQ_iff hαD' (U.restrictVectorFieldLieHom V)
    (U.restrictVectorFieldLieHom W) ((Manifold.tangentSpaceOpenEquiv (I := I) x).symm z)
  simp only [TopologicalSpace.Opens.sectionsEquiv_restrictVectorFieldLieHom_apply] at h
  rw [← hD.jacobiLieAlgebraRestrict_mkQ U V, ← hD.jacobiLieAlgebraRestrict_mkQ U W,
    ← LieHom.map_lie, jacobiLieAlgebraRestrict_apply, Submodule.mkQ_apply,
    LinearEquiv.symm_apply_eq, quotientOpensEquiv_mk] at h
  rw [Submodule.mkQ_apply]
  convert h using 2
  -- Both sides now say that the bracket at `x` is the class of `z`; they differ only in reading `z`
  -- in `T_x U` or in `T_x M`, which are the same space `E` by definition of `TangentSpace`.
  rw [Manifold.tangentSpaceOpenEquiv_symm_apply]
  exact Iff.rfl

end IsContactDistribution

end TauCeti
