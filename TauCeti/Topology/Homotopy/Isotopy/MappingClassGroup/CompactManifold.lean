/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Compact
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
import scripts.DocRoles

set_option doc.verso true

/-!
# Ambient and topological mapping classes of compact manifolds

Every ambient isotopy is an isotopy, so $`\operatorname{Homeo}_0(X)`, the final homeomorphisms of
ambient isotopies, lies in the subgroup of homeomorphisms isotopic to the identity
({name}`TauCeti.ambientIsotopicToIdSubgroup_le_isotopicToIdSubgroup`), and the identity of
$`X \cong X` induces a surjective homomorphism $`\operatorname{Mod}^{\pm}(X) \to`
{name}`TauCeti.MappingClassGroupFull` $`X`
({name}`TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_surjective`); both hold for every
space and live in {module}`TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient`. For a
compact connected Hausdorff space charted on a finite-dimensional real normed space, every isotopy
of a homeomorphism is ambient ({name}`TauCeti.isotopic_iff_ambientIsotopic`), so the two subgroups
agree ({forward}`TauCeti.ambientIsotopicToIdSubgroup_eq_isotopicToIdSubgroup`) and the homomorphism
is an isomorphism ({forward}`TauCeti.ambientMappingClassGroupEquivMappingClassGroupFull`). This
applies to closed surfaces and to the circle.

## Main definitions

* {forward}`TauCeti.ambientMappingClassGroupEquivMappingClassGroupFull`:
  $`\operatorname{Mod}^{\pm}(X) \simeq_{*}` {name}`TauCeti.MappingClassGroupFull` $`X` for a compact
  connected Hausdorff manifold without boundary.

## Main results

* {forward}`TauCeti.ambientIsotopicToIdSubgroup_eq_isotopicToIdSubgroup`: for a compact connected
  Hausdorff manifold, isotopy to the identity is ambient.
* {forward}`TauCeti.AmbientMappingClassGroup.toMappingClassGroupFull_bijective`: the comparison map
  is bijective.
-/

public section

noncomputable section

namespace TauCeti

variable (X : Type*) [TopologicalSpace X]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [CompactSpace X] [T2Space X] [ConnectedSpace X]

include E

/-- *Isotopy to the identity is ambient on a compact connected manifold.* If {lean}`X` is a compact
connected Hausdorff space charted on a finite-dimensional real normed space {lean}`E`, a
homeomorphism isotopic to the identity is the final homeomorphism of an ambient isotopy. -/
theorem isotopicToIdSubgroup_le_ambientIsotopicToIdSubgroup :
    isotopicToIdSubgroup X ≤ ambientIsotopicToIdSubgroup X := fun f hf ↦ by
  have hiso : Isotopic (Homeomorph.refl X).toContinuousMap f.toContinuousMap := by
    simpa using (mem_isotopicToIdSubgroup.1 hf).symm
  obtain ⟨Φ, hΦ⟩ := ambientIsotopic_def.1 ((isotopic_iff_ambientIsotopic (E := E) _ _).1 hiso)
  exact mem_ambientIsotopicToIdSubgroup.2 ⟨Φ, Homeomorph.ext fun x ↦ by
    simpa [AmbientIsotopy.finalHomeomorph_apply] using DFunLike.congr_fun hΦ x⟩

/-- On a compact connected Hausdorff manifold, $`\operatorname{Homeo}_0(X)` is the subgroup of
homeomorphisms isotopic to the identity. -/
theorem ambientIsotopicToIdSubgroup_eq_isotopicToIdSubgroup :
    ambientIsotopicToIdSubgroup X = isotopicToIdSubgroup X :=
  le_antisymm ambientIsotopicToIdSubgroup_le_isotopicToIdSubgroup
    (isotopicToIdSubgroup_le_ambientIsotopicToIdSubgroup X E)

/-- On a compact connected Hausdorff manifold, the comparison map from ambient mapping classes to
topological mapping classes is bijective. -/
theorem AmbientMappingClassGroup.toMappingClassGroupFull_bijective :
    Function.Bijective (AmbientMappingClassGroup.toMappingClassGroupFull X) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha ↦ ?_, toMappingClassGroupFull_surjective⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  rw [toMappingClassGroupFull_mk, ← MonoidHom.mem_ker, MappingClassGroupFull.ker_mk] at ha
  exact (QuotientGroup.eq_one_iff f).2 (isotopicToIdSubgroup_le_ambientIsotopicToIdSubgroup X E ha)

/-- *$`\operatorname{Mod}^{\pm}(X) \simeq_{*}` {name}`TauCeti.MappingClassGroupFull` $`X`* for a
compact connected Hausdorff space {lean}`X` charted on a finite-dimensional real normed space
{lean}`E`: ambient isotopy classes of homeomorphisms are isotopy classes. -/
def ambientMappingClassGroupEquivMappingClassGroupFull :
    AmbientMappingClassGroup X ≃* MappingClassGroupFull X :=
  MulEquiv.ofBijective _ (AmbientMappingClassGroup.toMappingClassGroupFull_bijective X E)

/-- The equivalence sends an ambient mapping class to the isotopy class of the same
homeomorphism. -/
@[simp]
theorem ambientMappingClassGroupEquivMappingClassGroupFull_mk (f : X ≃ₜ X) :
    ambientMappingClassGroupEquivMappingClassGroupFull X E (QuotientGroup.mk f) =
      MappingClassGroupFull.mk X f :=
  AmbientMappingClassGroup.toMappingClassGroupFull_mk f

/-- The inverse equivalence sends the isotopy class of a homeomorphism to its ambient mapping
class. -/
@[simp]
theorem ambientMappingClassGroupEquivMappingClassGroupFull_symm_mk (f : X ≃ₜ X) :
    (ambientMappingClassGroupEquivMappingClassGroupFull X E).symm (MappingClassGroupFull.mk X f) =
      QuotientGroup.mk f :=
  (MulEquiv.symm_apply_eq _).2 (ambientMappingClassGroupEquivMappingClassGroupFull_mk X E f).symm

end TauCeti
