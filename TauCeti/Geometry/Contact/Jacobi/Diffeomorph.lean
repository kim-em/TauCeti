/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Jacobi.ContactLine
public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.Preserving.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi Lie algebra under contactomorphisms

Let $`\xi` and $`\xi'` be smooth contact structures on nonempty Hausdorff manifolds $`M` and $`N`,
and let $`h : M \to N` be a contactomorphism: a smooth diffeomorphism whose differential carries
$`\xi` onto $`\xi'`, so that $`v \in \xi_x` exactly when $`dh_x v \in \xi'_{h x}`. No contact form
or coorientation is chosen. The Jacobi Lie algebra of $`\xi`
({name}`TauCeti.IsContactDistribution.JacobiLieAlgebra`) consists of the smooth sections of the
contact line $`TM / \xi`, with the bracket transported from the contact vector fields. This file
shows that $`h` induces an isomorphism of Lie algebras

$`h^* : \operatorname{JacobiLieAlgebra}(\xi') \simeq \operatorname{JacobiLieAlgebra}(\xi)`

({forward}`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv`): a section $`s` of $`TN / \xi'` goes to
the section of $`TM / \xi` represented by the pullback $`h^* X_s` of its contact vector field
$`X_s`, which is again a contact vector field ({name}`Diffeomorph.preservesDistributionLieEquiv`).

* *The class of a vector field.* For every smooth vector field $`V` on $`N`, $`h^* [V] = [h^* V]`
  ({forward}`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_mkQ`): the pullback of contact vector
  fields respects congruence modulo the contact structures.
* *Pointwise description.* The differential $`dh_x` induces an isomorphism
  $`T_x M / \xi_x \simeq T_{h x} N / \xi'_{h x}` of the fibres of the contact lines
  ({name}`IsLocalDiffeomorphAt.mfderivQuotientEquiv`), and it sends $`(h^* s)(x)` to $`s(h(x))`
  ({forward}`Diffeomorph.mfderivQuotientEquiv_jacobiLieAlgebraPullbackLieEquiv_apply`). So $`h^*` is
  the pullback of sections of the contact line along the bundle isomorphism induced by $`dh`.
* *Functoriality.* The identity induces the identity, a composite induces the composite in the
  opposite order, and $`h^{-1}` induces the inverse
  ({forward}`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_refl`,
  {forward}`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_trans`,
  {forward}`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_symm`).
* *Contact forms.* If $`\xi = \ker \alpha`, $`\xi' = \ker \alpha'` and $`h^* \alpha' = g \alpha`,
  then reading sections of the contact lines as contact Hamiltonians through $`\alpha` and
  $`\alpha'` ({name}`TauCeti.IsContactDistribution.jacobiLieAlgebraLieEquiv`), the pullback of the
  section with Hamiltonian $`H'` has Hamiltonian $`(H' \circ h) / g` (the {name}`Diffeomorph` lemma
  {forward (full := Diffeomorph.mul_jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_jacobiLieAlgebraPullbackLieEquiv_apply)}`mul_jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_jacobiLieAlgebraPullbackLieEquiv_apply`).
  This is the transformation law $`h^* X_{H'} = X_{(H' \circ h) / g}` of contact Hamiltonian vector
  fields under contactomorphisms, which the line-valued formulation makes independent of the forms.

## Main definitions

* {forward}`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv`: the isomorphism of Jacobi Lie algebras
  induced by a contactomorphism.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 2.3 (contact vector fields and contact Hamiltonians).
* S. Courte and S. Guillermou, _Introduction to symplectic and contact geometry_, course notes,
  Université Grenoble Alpes (2018), Remark 3.8, p. 36 (contact vector fields as sections of the
  contact line).
-/

public section

noncomputable section

open Set VectorField TauCeti
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Nonempty M] [T2Space M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [Nonempty N] [T2Space N] {D' : Π y : N, Submodule ℝ (TangentSpace J y)}

namespace Diffeomorph

variable (h : M ≃ₘ⟮I, J⟯ N) (hD : IsContactDistribution I ∞ D)
  (hD' : IsContactDistribution J ∞ D') (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x))

/-- *The isomorphism of Jacobi Lie algebras induced by a contactomorphism.* A diffeomorphism
$`h : M \to N` whose differential carries the contact structure $`\xi` onto $`\xi'` pulls a section
$`s` of the contact line $`TN / \xi'` back to the section $`[h^* X_s]` of $`TM / \xi`, where $`X_s`
is the contact vector field of $`s`. Pointwise, $`(h^* s)(x)` corresponds to $`s(h(x))` under the
isomorphism of fibres induced by $`dh_x`
({forward}`Diffeomorph.mfderivQuotientEquiv_jacobiLieAlgebraPullbackLieEquiv_apply`). -/
def jacobiLieAlgebraPullbackLieEquiv : hD'.JacobiLieAlgebra ≃ₗ⁅ℝ⁆ hD.JacobiLieAlgebra :=
  (hD'.contactVectorFieldLieEquiv.trans (h.preservesDistributionLieEquiv hDD')).trans
    hD.contactVectorFieldLieEquiv.symm

/-- The contact vector field of the pullback of a section {lean}`s` of the contact line of $`\xi'`
is the pullback $`h^* X_s` of the contact vector field $`X_s` of {lean}`s`. -/
@[simp]
theorem contactVectorFieldLieEquiv_jacobiLieAlgebraPullbackLieEquiv (s : hD'.JacobiLieAlgebra) :
    hD.contactVectorFieldLieEquiv (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' s) =
      h.preservesDistributionLieEquiv hDD' (hD'.contactVectorFieldLieEquiv s) := by
  simp only [jacobiLieAlgebraPullbackLieEquiv, LieEquiv.trans_apply, LieEquiv.apply_symm_apply]

/-- *The pullback of the class of a vector field is the class of its pullback*:
$`h^* [V] = [h^* V]` for every smooth vector field {lean}`V` on {lean}`N`. -/
@[simp]
theorem jacobiLieAlgebraPullbackLieEquiv_mkQ (V : (LieAlgebroid.tangent J N).Sections) :
    h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' (hD'.mkQ V) =
      hD.mkQ (h.vectorFieldPullbackLieEquiv V) := by
  simp only [jacobiLieAlgebraPullbackLieEquiv, LieEquiv.trans_apply,
    IsContactDistribution.contactVectorFieldLieEquiv_symm_apply,
    IsContactDistribution.mkQ_eq_mkQ_iff]
  intro x
  simp only [coe_sectionsEquiv_preservesDistributionLieEquiv,
    coe_sectionsEquiv_vectorFieldPullbackLieEquiv, VectorField.mpullback_apply, ← map_sub]
  -- The contact vector field `X_V` of `[V]` is congruent to `V` modulo `ξ'`.
  exact h.inverse_mfderiv_apply_mem (by simp) hDD'
    (hD'.mkQ_eq_mkQ_iff.1 (hD'.mkQ_contactVectorFieldLieEquiv (hD'.mkQ V)) (h x))

/-- The value at {lean}`x` of the pullback of a section {lean}`s` of the contact line of $`\xi'` is
{lean}`s (h x)`, read in $`T_x M / \xi_x` through the isomorphism induced by $`dh_x`. -/
@[simp]
theorem mfderivQuotientEquiv_jacobiLieAlgebraPullbackLieEquiv_apply (s : hD'.JacobiLieAlgebra)
    (x : M) :
    (h.isLocalDiffeomorph x).mfderivQuotientEquiv (by simp)
        (Submodule.ext fun v ↦ (hDD' x v).trans Submodule.mem_comap.symm)
        (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' s x) = s (h x) := by
  obtain ⟨V, rfl⟩ := hD'.mkQ_surjective s
  simp

/-- Pulling sections of the contact line back along the identity is the identity. -/
@[simp]
theorem jacobiLieAlgebraPullbackLieEquiv_refl
    (hDD : ∀ x v, v ∈ D x ↔
      mfderiv I I (Diffeomorph.refl I M ∞) x v ∈ D (Diffeomorph.refl I M ∞ x)) :
    (Diffeomorph.refl I M ∞).jacobiLieAlgebraPullbackLieEquiv hD hD hDD = LieEquiv.refl := by
  ext s : 1
  obtain ⟨V, rfl⟩ := hD.mkQ_surjective s
  simp

/-- Pulling sections of the contact line back along a composite of contactomorphisms is pulling
back along the second and then along the first. -/
theorem jacobiLieAlgebraPullbackLieEquiv_trans {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    [Nonempty P] [T2Space P] {D'' : Π z : P, Submodule ℝ (TangentSpace K z)}
    (hD'' : IsContactDistribution K ∞ D'') (h' : N ≃ₘ⟮J, K⟯ P)
    (hD'D'' : ∀ y w, w ∈ D' y ↔ mfderiv J K h' y w ∈ D'' (h' y))
    (hDD'' : ∀ x v, v ∈ D x ↔ mfderiv I K (h.trans h') x v ∈ D'' (h.trans h' x)) :
    (h.trans h').jacobiLieAlgebraPullbackLieEquiv hD hD'' hDD'' =
      (h'.jacobiLieAlgebraPullbackLieEquiv hD' hD'' hD'D'').trans
        (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD') := by
  ext s : 1
  obtain ⟨V, rfl⟩ := hD''.mkQ_surjective s
  simp [vectorFieldPullbackLieEquiv_trans]

/-- The inverse of the pullback of sections of the contact line along a contactomorphism {lean}`h`
is the pullback along $`h^{-1}`. -/
theorem jacobiLieAlgebraPullbackLieEquiv_symm
    (hD'D : ∀ y w, w ∈ D' y ↔ mfderiv J I h.symm y w ∈ D (h.symm y)) :
    (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD').symm =
      h.symm.jacobiLieAlgebraPullbackLieEquiv hD' hD hD'D := by
  ext t : 1
  obtain ⟨V, rfl⟩ := hD.mkQ_surjective t
  simp [LieEquiv.symm_apply_eq]

/-- *Contact Hamiltonians under contactomorphisms.* Let {lean}`α` and {lean}`α'` be contact forms
defining $`\xi` and $`\xi'`, and let $`h^* \alpha' = g \alpha`. If a section {lean}`s` of the
contact line of $`\xi'` has contact Hamiltonian $`H' = \alpha'(s)`, then its pullback along
{lean}`h` has contact Hamiltonian $`(H' \circ h) / g`. -/
theorem mul_jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_jacobiLieAlgebraPullbackLieEquiv_apply
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (hαD : α.kerDistribution = D)
    {α' : SmoothForm J N ℝ 1} (hα' : α'.IsContactForm) (hα'D' : α'.kerDistribution = D')
    {g : M → ℝ} (hg : ∀ x v, α'.val (h x) ![mfderiv I J h x v] = g x * α.val x ![v])
    (s : hD'.JacobiLieAlgebra) (x : M) :
    g x * α.jacobiLieAlgebraEquiv hα
        (hD.jacobiLieAlgebraLieEquiv hα hαD (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' s)) x =
      α'.jacobiLieAlgebraEquiv hα' (hD'.jacobiLieAlgebraLieEquiv hα' hα'D' s) (h x) := by
  obtain ⟨V, rfl⟩ := hD'.mkQ_surjective s
  simp [← hg]

end Diffeomorph
