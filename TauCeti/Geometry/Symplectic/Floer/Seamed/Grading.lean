/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Seamed.ConleyZehnder
import scripts.DocRoles

set_option doc.verso true

/-!
# The recapped Conley–Zehnder index on the reference-cylinder cover of seamed paths

Let $`\varphi` be a diffeomorphism of a manifold $`M` preserving a nondegenerate two-form $`\sigma`,
and $`C` the path component of a reference $`\varphi^{-1}`-seamed path $`\gamma_0`. The generators
of the Floer complex of $`\varphi` are the points of the *reference-cylinder cover* of $`C`
({name}`TauCeti.Floer.ReferenceCylinderCover` applied to γ₀, Iω and Ic) lying over the fixed points
of $`\varphi`, the lifts of the constant seamed paths; the other points of the cover are lifts of
arbitrary seamed paths. The cover is attached to the joint kernel of two transgressions
$`I_\omega : H_2(Y_\varphi; \mathbb{Z}) \to \mathbb{R}` and
$`I_c : H_2(Y_\varphi; \mathbb{Z}) \to \mathbb{Z}` on the tori swept out by loops of seamed paths.
Its fibres are torsors under the period group $`\Gamma \subseteq \mathbb{R} \times \mathbb{Z}`, the
image of the two transgressions. This file recaps the Conley–Zehnder index through one reference
cylinder along any fibre of this cover, and grades every point of the fibre by it; at a
nondegenerate seamed orbit the recapped index is an integer, and the grading is that integer.

*The recapped index.* Given a smooth reference cylinder $`u` from $`\gamma` to $`\gamma_0`, a point
$`e` of the fibre over $`\gamma` gets the Conley–Zehnder index through $`u`
({name}`TauCeti.Floer.IsSmoothReferenceCylinder.conleyZehnderIndex`) plus twice the second
coordinate of the class of $`\Gamma` by which $`e` differs from the point of $`u`
({forward}`TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex`). At the point of
$`u` itself it is the index through $`u`
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_toReferenceCylinderCover_self)}`recappedConleyZehnderIndex_toReferenceCylinderCover_self`),
and translating a point by a class $`g` of $`\Gamma` raises it by $`2 g_2`
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_vadd)}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_vadd`).

For an arbitrary $`I_c` the recapped index is not the Conley–Zehnder index of the points of the
fibre, and it depends on $`u`. Its discrepancy is measured exactly, with no hypothesis on $`I_c`.
When the seam map is $`D = d\varphi^{-1}`, at the point of another reference cylinder $`u'` it is
the index through $`u'` plus twice the difference between $`I_c` on the torus swept out by the loop
that $`u` and $`u'` bound and the Chern transgression $`\psi_c` of that loop
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_toReferenceCylinderCover)}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_toReferenceCylinderCover`).
Likewise, at the image of a point of the universal cover of $`C` it is the index on the universal
cover
({name (full := TauCeti.Floer.IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex)}`IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex`)
plus twice the same difference for the deck transformation involved
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_fiberMk)}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_fiberMk`).
So the recapped index is the Conley–Zehnder index, and does not depend on $`u`, exactly when $`I_c`
reads the Chern transgression on the swept tori. The vertical Chern number $`\psi_c` =
{name}`TauCeti.SmoothMappingTorus.verticalChernNumberHom`, the clutching class of the vertical
tangent bundle of $`Y_{\varphi}` on $`H_2`, is such a homomorphism
({name}`TauCeti.Floer.seamedChernTransgression_eq_verticalChernNumberHom`). With $`I_c = \psi_c` the
index recapped from $`u` at the point of $`u'` is the index through $`u'`
({name (full := TauCeti.Floer.IsSmoothReferenceCylinder)}`IsSmoothReferenceCylinder`.
{forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_toReferenceCylinderCover_verticalChernNumberHom)}`recappedConleyZehnderIndex_toReferenceCylinderCover_verticalChernNumberHom`),
at the image of a point of the universal cover it is the index there
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_fiberMk_verticalChernNumberHom)}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_fiberMk_verticalChernNumberHom`),
and the recapped index and the grading do not depend on the reference cylinder
({name (full := TauCeti.Floer.IsSmoothReferenceCylinder)}`IsSmoothReferenceCylinder`.
{forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_verticalChernNumberHom_eq_recappedConleyZehnderIndex)}`recappedConleyZehnderIndex_verticalChernNumberHom_eq_recappedConleyZehnderIndex`,
{forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading_verticalChernNumberHom_eq_recappedGrading)}`IsSmoothReferenceCylinder.recappedGrading_verticalChernNumberHom_eq_recappedGrading`).

Two points of a fibre differ by a class $`g \in \Gamma`; their actions differ by the area $`g_1`
({name (full := TauCeti.Floer.IsSmoothReferenceCylinder.referenceCylinderCoverAction_vadd)}`IsSmoothReferenceCylinder.referenceCylinderCoverAction_vadd`)
and their recapped indices by $`2 g_2`. So when $`I_\omega` is the area transgression, a point of a
fibre is determined by its action and its recapped index
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.eq_iff_referenceCylinderCoverAction_eq_and_recappedConleyZehnderIndex_eq)}`eq_iff_referenceCylinderCoverAction_eq_and_recappedConleyZehnderIndex_eq`),
as the joint kernel defining the cover requires.

*The grading.* The grading of a point of the fibre
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading)}`IsSmoothReferenceCylinder.recappedGrading`)
is the nearest integer to its recapped index, which is that index itself at a nondegenerate seamed
orbit
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading_eq)}`IsSmoothReferenceCylinder.recappedGrading_eq`).
Translating by $`g \in \Gamma` raises it by $`2 g_2`. So for a fixed reference cylinder $`u` the
grading on the fibre over $`\gamma` is well defined modulo the subgroup
$`2 I_c(\Gamma) \subseteq \mathbb{Z}` of index shifts
({forward}`TauCeti.Floer.seamedIndexPeriodGroup`): its residue in $`\mathbb{Z} / 2 I_c(\Gamma)` is
the same at every point of the fibre
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.mk_recappedGrading_eq)}`IsSmoothReferenceCylinder.mk_recappedGrading_eq`).
This residue is defined through $`u`. When $`I_c` vanishes on $`\Gamma` the subgroup is trivial
({forward}`TauCeti.Floer.seamedIndexPeriodGroup_eq_bot_iff`), and for a fixed $`u` the grading is
the same at every point of a fibre
({forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading_eq_recappedGrading_iff)}`IsSmoothReferenceCylinder.recappedGrading_eq_recappedGrading_iff`).

## Main definitions

* {forward}`TauCeti.Floer.seamedIndexPeriodGroup`: the subgroup $`2 I_c(\Gamma)` of index shifts.
* {forward}`TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex`: the Conley–Zehnder
  index through a reference cylinder, recapped along a fibre of the reference-cylinder cover by
  $`I_c`.
* {forward}`TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading`: the grading of a point of a
  fibre of the reference-cylinder cover, through a reference cylinder.

## Main results

* {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_vadd)}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_vadd`:
  the recapping law $`\operatorname{CZ}(g +_v e) = \operatorname{CZ}(e) + 2 g_2`.
* {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_toReferenceCylinderCover)}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_toReferenceCylinderCover`:
  at the point of another reference cylinder the recapped index is the index through it, up to twice
  the discrepancy between $`I_c` and the Chern transgression.
* {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_fiberMk)}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_fiberMk`:
  at the image of a point of the universal cover it is the index on the universal cover, up to the
  same discrepancy.
* {name (full := TauCeti.Floer.IsSmoothReferenceCylinder)}`IsSmoothReferenceCylinder`.
  {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_verticalChernNumberHom_eq_recappedConleyZehnderIndex)}`recappedConleyZehnderIndex_verticalChernNumberHom_eq_recappedConleyZehnderIndex`,
  {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading_verticalChernNumberHom_eq_recappedGrading)}`IsSmoothReferenceCylinder.recappedGrading_verticalChernNumberHom_eq_recappedGrading`:
  with the vertical Chern number as $`I_c`, the recapped index and the grading do not depend on the
  reference cylinder.
* {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.eq_iff_referenceCylinderCoverAction_eq_and_recappedConleyZehnderIndex_eq)}`eq_iff_referenceCylinderCoverAction_eq_and_recappedConleyZehnderIndex_eq`:
  a point of a fibre is determined by its action and its recapped index.
* {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.exists_int_recappedConleyZehnderIndex_eq)}`IsSmoothReferenceCylinder.exists_int_recappedConleyZehnderIndex_eq`,
  {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading_eq)}`IsSmoothReferenceCylinder.recappedGrading_eq`:
  at a nondegenerate seamed orbit the recapped index is an integer, the grading.
* {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.recappedGrading_vadd)}`IsSmoothReferenceCylinder.recappedGrading_vadd`,
  {forward (full := TauCeti.Floer.IsSmoothReferenceCylinder.mk_recappedGrading_eq)}`IsSmoothReferenceCylinder.mk_recappedGrading_eq`:
  the recapping law of the grading and its residue modulo $`2 I_c(\Gamma)` on a fibre, for a fixed
  reference cylinder.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. *3* (2005), 221–311, §3.1 (the covers of the space of sections of the
  mapping torus and their grading).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (the Conley–Zehnder index and its change under
  recapping).
-/

public section

noncomputable section

open Set Function Module AlgebraicTopology TauCeti.UniversalCover TauCeti.SmoothTwoForm
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

/-! ### The index shifts of the period group -/

section IndexPeriodGroup

variable {F : Type} [TopologicalSpace F] {φ : F ≃ₜ F} (γ₀ : SeamedPath φ)
  (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ)) →+ ℤ)

/-- *The index shifts of the period group*, the subgroup $`2 I_c(\Gamma) \subseteq \mathbb{Z}` of
twice the second coordinates of the classes of the period group $`\Gamma` of the path component of
{lean}`γ₀`. Translating a point of the reference-cylinder cover by a class $`g \in \Gamma` shifts
its recapped Conley–Zehnder index by $`2 g_2`
({forward}`TauCeti.Floer.IsSmoothReferenceCylinder.recappedConleyZehnderIndex_vadd`), so on a fibre
the grading defined through one reference cylinder is well defined modulo this subgroup. -/
def seamedIndexPeriodGroup : AddSubgroup ℤ :=
  (seamedPeriodGroup γ₀ Iω Ic).map (2 • AddMonoidHom.snd ℝ ℤ)

variable {γ₀ Iω Ic} in
/-- An integer is an index shift of the period group exactly when it is twice the second
coordinate of a class of the period group. -/
theorem mem_seamedIndexPeriodGroup_iff {k : ℤ} :
    k ∈ seamedIndexPeriodGroup γ₀ Iω Ic ↔ ∃ g ∈ seamedPeriodGroup γ₀ Iω Ic, 2 * g.2 = k := by
  simp [seamedIndexPeriodGroup, two_mul]

/-- *The index shifts are trivial exactly when {lean}`Ic` vanishes on the period group*, the case of
an integer grading. -/
theorem seamedIndexPeriodGroup_eq_bot_iff :
    seamedIndexPeriodGroup γ₀ Iω Ic = ⊥ ↔ ∀ g ∈ seamedPeriodGroup γ₀ Iω Ic, g.2 = 0 := by
  simp only [AddSubgroup.eq_bot_iff_forall, mem_seamedIndexPeriodGroup_iff]
  refine ⟨fun h g hg ↦ ?_, ?_⟩
  · simpa using h _ ⟨g, hg, rfl⟩
  · rintro h k ⟨g, hg, rfl⟩
    rw [h g hg, mul_zero]

end IndexPeriodGroup

namespace IsSmoothReferenceCylinder

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The index on a fibre of the reference-cylinder cover -/

section Index

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  (Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

include h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ in
/-- *The Conley–Zehnder index through {lean}`u`, recapped along the fibre over {lean}`γ` of the
reference-cylinder cover.* Given one reference cylinder {lean}`u` from {lean}`γ` to {lean}`γ₀`, a
point {lean}`e` of the fibre over {lean}`γ` gets the index of {lean}`Φ` through {lean}`u` plus twice
the second coordinate of the class of the period group by which {lean}`e` differs from the point of
{lean}`u`. For an arbitrary {lean}`Ic` this depends on {lean}`u`. At the point of another reference
cylinder $`u'` it is the index of {lean}`Φ` through $`u'` up to twice the discrepancy between
{lean}`Ic` and the Chern transgression on the torus that {lean}`u` and $`u'` bound
({forward}`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_toReferenceCylinderCover`). -/
def recappedConleyZehnderIndex
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) : ℝ :=
  hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
    2 * ((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2

/-- The defining formula of the recapped index on a fibre of the reference-cylinder cover. -/
theorem recappedConleyZehnderIndex_def
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
        2 * ((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 :=
  (rfl)

/-- The recapped index at the point of the reference cylinder {lean}`u` used to define it is the
index of {lean}`Φ` through {lean}`u`. -/
@[simp]
theorem recappedConleyZehnderIndex_toReferenceCylinderCover_self
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (hu.toReferenceCylinderCover Iω Ic) =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  rw [recappedConleyZehnderIndex_def, vsub_self]
  simp

/-- *The recapping law on the reference-cylinder cover.* Translating a point of a fibre by a
class {lean}`g` of the period group raises its index by $`2 g_2`, twice the second transgression of
{lean}`g`. -/
@[simp]
theorem recappedConleyZehnderIndex_vadd
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (g : seamedPeriodGroup γ₀ Iω Ic)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic (g +ᵥ e) =
      hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e +
        2 * (g : ℝ × ℤ).2 := by
  rw [recappedConleyZehnderIndex_def, recappedConleyZehnderIndex_def,
    vadd_vsub_assoc, AddSubgroup.coe_add, Prod.snd_add]
  push_cast
  ring

/-- *Two points of a fibre differ by a class of the period group*: their indices differ by twice
its second coordinate. -/
theorem recappedConleyZehnderIndex_sub_recappedConleyZehnderIndex
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' -
        hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e =
      2 * ((e' -ᵥ e : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 := by
  conv_lhs => rw [← vsub_vadd e' e, recappedConleyZehnderIndex_vadd]
  ring

/-- Two points of a fibre have the same index exactly when the class of the period group by which
they differ has second coordinate zero. -/
theorem recappedConleyZehnderIndex_eq_recappedConleyZehnderIndex_iff
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    {e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}} :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' =
        hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e ↔
      ((e' -ᵥ e : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 = 0 := by
  rw [← sub_eq_zero,
    recappedConleyZehnderIndex_sub_recappedConleyZehnderIndex]
  simp

/-- *The index on the reference-cylinder cover at a nondegenerate seamed orbit is an integer.* If
{lean}`Φ` starts at the identity and $`\Phi(1)` agrees with the seam map $`D (\gamma 0)` on no
nonzero vector, as the linearized flow along a nondegenerate seamed orbit does, the index of every
point of the fibre over {lean}`γ` is an integer. -/
theorem exists_int_recappedConleyZehnderIndex_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = D (γ.val 0) v → v = 0)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    ∃ k : ℤ, hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e = k := by
  obtain ⟨k, hk⟩ := hu.exists_int_conleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hΦ₀ hΦ₁
  exact ⟨k + 2 * ((e -ᵥ hu.toReferenceCylinderCover Iω Ic : seamedPeriodGroup γ₀ Iω Ic) :
    ℝ × ℤ).2, by rw [recappedConleyZehnderIndex_def, hk]; push_cast; ring⟩

/-! ### The grading -/

/-- *The grading of a point of the reference-cylinder cover through {lean}`u`*: the nearest integer
to its recapped Conley–Zehnder index, which is that index itself at a nondegenerate seamed orbit
({forward}`IsSmoothReferenceCylinder.recappedGrading_eq`). -/
def recappedGrading (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) : ℤ :=
  round (hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e)

/-- The defining formula of the grading of a point of the reference-cylinder cover. -/
theorem recappedGrading_def
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e =
      round (hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e) :=
  (rfl)

/-- The grading at the point of the reference cylinder {lean}`u` used to define it is the nearest
integer to the index of {lean}`Φ` through {lean}`u`. -/
@[simp]
theorem recappedGrading_toReferenceCylinderCover_self
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) :
    hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (hu.toReferenceCylinderCover Iω Ic) =
      round (hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ) := by
  rw [recappedGrading_def,
    recappedConleyZehnderIndex_toReferenceCylinderCover_self]

/-- At a nondegenerate seamed orbit the grading of a point of the reference-cylinder cover is its
recapped Conley–Zehnder index. -/
theorem recappedGrading_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = D (γ.val 0) v → v = 0)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    (hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e : ℝ) =
      hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e := by
  obtain ⟨k, hk⟩ :=
    hu.exists_int_recappedConleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic hΦ₀
      hΦ₁ e
  rw [recappedGrading_def, hk, round_intCast]

/-- *The recapping law of the grading.* Translating a point of a fibre by a class {lean}`g` of the
period group raises its grading by $`2 g_2`. -/
@[simp]
theorem recappedGrading_vadd
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (g : seamedPeriodGroup γ₀ Iω Ic)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic (g +ᵥ e) =
      hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e + 2 * (g : ℝ × ℤ).2 := by
  rw [recappedGrading_def, recappedGrading_def,
    recappedConleyZehnderIndex_vadd, ← round_add_intCast, Int.cast_mul,
    Int.cast_ofNat]

/-- *Two points of a fibre have the same grading exactly when the class of the period group by
which they differ has second coordinate zero.* In particular, when {lean}`Ic` vanishes on the period
group the grading is the same at every point of a fibre. -/
theorem recappedGrading_eq_recappedGrading_iff
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    {e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}} :
    hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' =
        hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e ↔
      ((e' -ᵥ e : seamedPeriodGroup γ₀ Iω Ic) : ℝ × ℤ).2 = 0 := by
  conv_lhs => rw [← vsub_vadd e' e, recappedGrading_vadd]
  omega

/-- *The residue grading on a fibre.* For a fixed reference cylinder {lean}`u`, the gradings of the
points of the fibre over {lean}`γ` of the reference-cylinder cover agree modulo the index shifts
$`2 I_c(\Gamma)` of the period group, so they have a common residue in
$`\mathbb{Z} / 2 I_c(\Gamma)`. This residue is defined through {lean}`u`; for an arbitrary
{lean}`Ic` it may depend on {lean}`u`. -/
theorem mk_recappedGrading_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e' e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    (hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e' :
        ℤ ⧸ seamedIndexPeriodGroup γ₀ Iω Ic) =
      hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e := by
  rw [QuotientAddGroup.eq_iff_sub_mem, ← vsub_vadd e' e, recappedGrading_vadd,
    add_sub_cancel_left, mem_seamedIndexPeriodGroup_iff]
  exact ⟨_, (e' -ᵥ e).property, rfl⟩

end Index

/-! ### Comparison with the Conley–Zehnder index and with the universal cover -/

section Chern

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  {Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ}
  {Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ}
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

include hσ G in
/-- *The recapped index at the point of another reference cylinder.* Let $`D = d\varphi^{-1}`, and
{lean}`u`, {lean}`u'` two reference cylinders from {lean}`γ` to {lean}`γ₀`, bounding the loop
$`\mathcal{l}` of seamed paths that runs from {lean}`γ₀` backwards through {lean}`u` to {lean}`γ`
and forwards through {lean}`u'` back to {lean}`γ₀`. At the point of {lean}`u'` the index recapped
from {lean}`u` is the Conley–Zehnder index of {lean}`Φ` through {lean}`u'` plus twice the difference
between {lean}`Ic` on the torus swept out by $`\mathcal{l}` and the Chern transgression of
$`\mathcal{l}`. So it is the index through {lean}`u'` exactly when {lean}`Ic` reads the Chern
transgression on that torus. -/
theorem recappedConleyZehnderIndex_toReferenceCylinderCover
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (hu'.toReferenceCylinderCover Iω Ic) =
      hu'.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ +
        2 * ((Ic (seamedTorusClassHom γ₀ (Additive.ofMul
            (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm)))))) :
            ℝ) -
          seamedChernTransgression hσ h G γ₀ (Additive.ofMul (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (hu.componentPath.trans hu'.componentPath.symm))))) := by
  rw [recappedConleyZehnderIndex_def, toReferenceCylinderCover_vsub_toReferenceCylinderCover,
    coe_seamedPeriodClass, seamedPeriodHom_eq_comp,
    conleyZehnderIndex_eq_add_two_mul_seamedChernTransgression hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hDφ
      hu hu']
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply]
  ring

/-- *The recapped index at the image of a point of the universal cover.* Let {lean}`e` be a point of
the fibre over {lean}`γ` of the universal cover, the image of the point of {lean}`u` under a loop
{lean}`g` of seamed paths at {lean}`γ₀`. At the image of {lean}`e` in the reference-cylinder cover
the index recapped from {lean}`u` is the index on the universal cover at {lean}`e` plus twice the
difference between {lean}`Ic` on the torus swept out by {lean}`g` and the Chern transgression of
{lean}`g`. So it is the index on the universal cover exactly when {lean}`Ic` reads the Chern
transgression on that torus. -/
theorem recappedConleyZehnderIndex_fiberMk
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩})
    (hg : g • hu.toUniversalCover = e) :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic
        (ReferenceCylinderCover.fiberMk γ₀ Iω Ic e) =
      hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ e +
        2 * ((Ic (seamedTorusClassHom γ₀
            (Additive.ofMul (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g))) : ℝ) -
          seamedChernTransgression hσ h G γ₀ (Additive.ofMul g)) := by
  rw [recappedConleyZehnderIndex_def, universalCoverConleyZehnderIndex_def,
    toReferenceCylinderCover_eq_fiberMk,
    ReferenceCylinderCover.fiberMk_vsub_fiberMk_of_eq_smul γ₀
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm g)
      (by rw [MulEquiv.apply_symm_apply]; exact hg.symm),
    coe_seamedPeriodClass, seamedPeriodHom_eq_comp, ← hg, fiberShift_smul_self]
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply]
  ring

end Chern

/-! ### The vertical Chern number as the second transgression -/

section VerticalChern

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u u' : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  {Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ}
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

include hσ G in
/-- *With the vertical Chern number, the index recapped from {lean}`u` at the point of {lean}`u'` is
the index through {lean}`u'`.* Let $`D = d\varphi^{-1}`, and take for the second transgression
$`I_c` of the reference-cylinder cover the vertical Chern number $`\psi_c`. For two reference
cylinders {lean}`u`, {lean}`u'` from {lean}`γ` to {lean}`γ₀`, the index recapped from {lean}`u` at
the point of {lean}`u'` is the Conley–Zehnder index of {lean}`Φ` through {lean}`u'`. -/
theorem recappedConleyZehnderIndex_toReferenceCylinderCover_verticalChernNumberHom
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω
        (SmoothMappingTorus.verticalChernNumberHom hσ h G)
        (hu'.toReferenceCylinderCover Iω (SmoothMappingTorus.verticalChernNumberHom hσ h G)) =
      hu'.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  rw [recappedConleyZehnderIndex_toReferenceCylinderCover hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hDφ hu
      hu', seamedChernTransgression_eq_verticalChernNumberHom, sub_self, mul_zero, add_zero]

/-- *With the vertical Chern number, the recapped index is the index on the universal cover.* Taking
for $`I_c` the vertical Chern number $`\psi_c`, the index recapped from {lean}`u` at the image of a
point {lean}`e` of the universal cover is the Conley–Zehnder index on the universal cover at
{lean}`e`. -/
theorem recappedConleyZehnderIndex_fiberMk_verticalChernNumberHom
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (g : FundamentalGroup (pathComponent γ₀) (pathComponentSelf γ₀))
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf γ₀) → pathComponent γ₀) ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩})
    (hg : g • hu.toUniversalCover = e) :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω
        (SmoothMappingTorus.verticalChernNumberHom hσ h G)
        (ReferenceCylinderCover.fiberMk γ₀ Iω
          (SmoothMappingTorus.verticalChernNumberHom hσ h G) e) =
      hu.universalCoverConleyZehnderIndex hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ e := by
  rw [recappedConleyZehnderIndex_fiberMk hσ h G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hu g e hg,
    seamedChernTransgression_eq_verticalChernNumberHom, sub_self, mul_zero, add_zero]

include hσ G in
/-- *With the vertical Chern number, the recapped index does not depend on the reference cylinder.*
Let $`D = d\varphi^{-1}` and take for $`I_c` the vertical Chern number $`\psi_c`. For two reference
cylinders {lean}`u`, {lean}`u'` from {lean}`γ` to {lean}`γ₀`, the indices recapped from {lean}`u`
and from {lean}`u'` agree at every point of the fibre over {lean}`γ` of the reference-cylinder
cover. -/
theorem recappedConleyZehnderIndex_verticalChernNumberHom_eq_recappedConleyZehnderIndex
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω
        (SmoothMappingTorus.verticalChernNumberHom hσ h G) =
      hu'.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω
        (SmoothMappingTorus.verticalChernNumberHom hσ h G) := by
  funext e
  -- Recap both from the point of `u'`, where the index recapped from `u` is the index through `u'`.
  rw [← vsub_vadd e
      (hu'.toReferenceCylinderCover Iω (SmoothMappingTorus.verticalChernNumberHom hσ h G)),
    recappedConleyZehnderIndex_vadd, recappedConleyZehnderIndex_vadd,
    recappedConleyZehnderIndex_toReferenceCylinderCover_verticalChernNumberHom hσ h G hD hDσ hφ₀
      hφ₀₁ hΦ hΦσ hDφ hu hu',
    recappedConleyZehnderIndex_toReferenceCylinderCover_self]

include hσ G in
/-- *With the vertical Chern number, the grading does not depend on the reference cylinder.* Let
$`D = d\varphi^{-1}` and take for $`I_c` the vertical Chern number $`\psi_c`. For two reference
cylinders {lean}`u`, {lean}`u'` from {lean}`γ` to {lean}`γ₀`, the gradings through {lean}`u` and
through {lean}`u'` agree at every point of the fibre over {lean}`γ` of the reference-cylinder cover.
-/
theorem recappedGrading_verticalChernNumberHom_eq_recappedGrading
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hu' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u') :
    hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω
        (SmoothMappingTorus.verticalChernNumberHom hσ h G) =
      hu'.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω
        (SmoothMappingTorus.verticalChernNumberHom hσ h G) := by
  funext e
  rw [recappedGrading_def, recappedGrading_def,
    recappedConleyZehnderIndex_verticalChernNumberHom_eq_recappedConleyZehnderIndex hσ h G hD hDσ
      hφ₀ hφ₀₁ hΦ hΦσ hDφ hu hu']

end VerticalChern

/-! ### Separation of the points of a fibre by the action and the index -/

section Action

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed) (h : σ.IsNondegenerate)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  (Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ)
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]

/-- *A point of a fibre of the reference-cylinder cover is determined by its action and its recapped
Conley–Zehnder index.* For the area transgression and any {lean}`Ic`, two points of the fibre over
{lean}`γ` differ by a class $`g` of the period group, which lowers the action by $`g_1` and raises
the recapped index by $`2 g_2`; so they are equal exactly when they have the same action, for any
Hamiltonian {lean}`Ham`, and the same recapped index. -/
theorem eq_iff_referenceCylinderCoverAction_eq_and_recappedConleyZehnderIndex_eq
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) (Ham : ℝ → M → ℝ)
    {e' e : referenceCylinderCoverProj γ₀ (SmoothMappingTorus.areaTransgression hσ hσc) Ic ⁻¹'
      {⟨γ, hu.mem_pathComponent⟩}} :
    e' = e ↔ hu.referenceCylinderCoverAction hσ hσc Ic Ham e' =
        hu.referenceCylinderCoverAction hσ hσc Ic Ham e ∧
      hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ
          (SmoothMappingTorus.areaTransgression hσ hσc) Ic e' =
        hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ
          (SmoothMappingTorus.areaTransgression hσ hσc) Ic e := by
  refine ⟨fun he ↦ he ▸ ⟨rfl, rfl⟩, fun ⟨hA, hCZ⟩ ↦ ?_⟩
  rw [recappedConleyZehnderIndex_eq_recappedConleyZehnderIndex_iff]
    at hCZ
  rw [← vsub_vadd e' e, referenceCylinderCoverAction_vadd, sub_eq_self] at hA
  rw [← vsub_eq_zero_iff_eq]
  exact Subtype.ext (Prod.ext hA hCZ)

end Action

end IsSmoothReferenceCylinder

end TauCeti.Floer
