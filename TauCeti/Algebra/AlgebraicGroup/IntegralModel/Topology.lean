/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.PointTopology.Functoriality
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.IntegralPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral points of smooth models are compact open

Let $`E` be a nonarchimedean local field with valuation ring $`\mathcal{O}[E]`. For a commutative
Hopf $`\mathcal{O}[E]`-algebra $`A`, the integral points
({name}`TauCeti.IntegralModel.integralPoints`) are a compact subgroup of the points of the base
change $`E \otimes_{\mathcal{O}[E}] A` for the point topology. The base-change adjunction
{name (full := TauCeti.PointTopology.baseChangeConvHomeomorph)}`PointTopology.baseChangeConvHomeomorph`
identifies these points with $`\operatorname{Hom}(A, E)`, carrying the integral points to the image
of $`\operatorname{Hom}(A, \mathcal{O}[E])`, which is compact
({name (full := TauCeti.PointTopology.isCompact_range_mapValue_integer)}`PointTopology.isCompact_range_mapValue_integer`).
Openness holds more generally: over any ring $`E` with a valuative topology, the integral points of
a Hopf $`\mathcal{O}[E]`-algebra of finite type are open, since the image of
$`\operatorname{Hom}(A, \mathcal{O}[E])` is then open
({name (full := TauCeti.PointTopology.isOpenEmbedding_mapValue_integer)}`PointTopology.isOpenEmbedding_mapValue_integer`).

For a smooth model $`\mathcal{G}` of an affine $`E`-group $`G`, the integral points
$`\mathcal{G}(\mathcal{O}[E])` are therefore a compact open subgroup of $`G(E)` for the point
topology.

## Main results

* {forward}`TauCeti.IntegralModel.isCompact_integralPoints`,
  {forward}`TauCeti.IntegralModel.isOpen_integralPoints`: the integral points of a Hopf algebra over
  $`\mathcal{O}[E]` are compact, and open for finite type.
* {forward}`TauCeti.IntegralModel.SmoothModel.isCompact_integralPoints`,
  {forward}`TauCeti.IntegralModel.SmoothModel.isOpen_integralPoints`: the integral points of a
  smooth model are compact and open in $`G(E)`.
* {forward}`TauCeti.IntegralModel.SmoothModel.integralPointsCompactOpenSubgroup`: the integral
  points bundled as a {name}`TauCeti.CompactOpenSubgroup` of $`G(E)`.
* {forward}`TauCeti.IntegralModel.SmoothModel.integralPointsCompactOpenSubgroup_toSubgroup`:
  the underlying subgroup is the integral points of $`\mathcal{G}`.
-/

public section

open TensorProduct ValuativeRel WithConv

namespace TauCeti.IntegralModel

open scoped TauCeti.PointTopology

section Valuative

variable {E : Type*} [CommRing E] [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
  (A : Type*) [Semiring A] [HopfAlgebra 𝒪[E] A]

/-- The integral points are the preimage, under the base-change adjunction, of the points of
{lean}`A` with values in $`\mathcal{O}[E]`. -/
private theorem coe_integralPoints_eq_preimage :
    (integralPoints 𝒪[E] E A : Set (WithConv (E ⊗[𝒪[E]] A →ₐ[E] E))) =
      PointTopology.baseChangeConvHomeomorph 𝒪[E] E A E ⁻¹'
        Set.range (AlgHom.mapValue (H := A) (Algebra.ofId 𝒪[E] E)) := by
  rw [← Homeomorph.image_symm, PointTopology.coe_baseChangeConvHomeomorph_symm]
  simp [integralPoints_def, AlgHom.pointsBaseChange_def, ← Set.range_comp]

/-- *The integral points are open.* For a Hopf algebra {lean}`A` of finite type over the valuation
ring of a ring {lean}`E` with a valuative topology, the integral points form an open subgroup of the
points of $`E \otimes_{\mathcal{O}[E}] A`. -/
theorem isOpen_integralPoints [Algebra.FiniteType 𝒪[E] A] :
    IsOpen (integralPoints 𝒪[E] E A : Set (WithConv (E ⊗[𝒪[E]] A →ₐ[E] E))) := by
  rw [coe_integralPoints_eq_preimage]
  exact PointTopology.isOpenEmbedding_mapValue_integer.isOpen_range.preimage
    (PointTopology.baseChangeConvHomeomorph 𝒪[E] E A E).continuous

end Valuative

section LocalField

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (A : Type*) [CommRing A] [HopfAlgebra 𝒪[E] A]

/-- *The integral points are compact.* For a commutative Hopf algebra {lean}`A` over the valuation
ring of a nonarchimedean local field {lean}`E`, the integral points form a compact subgroup of the
points of $`E \otimes_{\mathcal{O}[E}] A`. -/
theorem isCompact_integralPoints :
    IsCompact (integralPoints 𝒪[E] E A : Set (WithConv (E ⊗[𝒪[E]] A →ₐ[E] E))) := by
  rw [coe_integralPoints_eq_preimage, Homeomorph.isCompact_preimage]
  exact PointTopology.isCompact_range_mapValue_integer

end LocalField

namespace SmoothModel

universe u

section Valuative

variable {E : Type u} [CommRing E] [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
  {H : FiniteTypeCommHopfAlgCat.{u, u} E} (𝒢 : SmoothModel 𝒪[E] E H)

/-- *The integral points of a smooth model are open.* For a smooth model {lean}`𝒢` over the
valuation ring of a ring {lean}`E` with a valuative topology, $`\mathcal{G}(\mathcal{O}[E])` is an
open subgroup of $`G(E)`. -/
theorem isOpen_integralPoints : IsOpen (𝒢.integralPoints : Set (WithConv (H →ₐ[E] E))) := by
  rw [integralPoints_def, Subgroup.coe_comap]
  exact (IntegralModel.isOpen_integralPoints 𝒢.coord).preimage (BialgHom.continuous_mapDomain _)

end Valuative

section LocalField

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : FiniteTypeCommHopfAlgCat.{u, u} E}
  (𝒢 : SmoothModel 𝒪[E] E H)

/-- *The integral points of a smooth model are compact.* For a smooth model {lean}`𝒢` over the
valuation ring of a nonarchimedean local field {lean}`E`, $`\mathcal{G}(\mathcal{O}[E])` is a
compact subgroup of $`G(E)`. -/
theorem isCompact_integralPoints :
    IsCompact (𝒢.integralPoints : Set (WithConv (H →ₐ[E] E))) := by
  let i := CommHopfAlgCat.ofIso ((CategoryTheory.ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)
  rw [integralPoints_def, Subgroup.coe_comap, ← FiniteTypeCommHopfAlgCat.toBialgHom_ofIso_ι_mapIso,
    ← BialgEquiv.coe_mapDomainContinuousMulEquiv]
  exact (i.mapDomainContinuousMulEquiv.toHomeomorph.isCompact_preimage).2
    (IntegralModel.isCompact_integralPoints 𝒢.coord)

/-- The compact open subgroup of generic-fibre points of a smooth model {lean}`𝒢` over the valuation
ring $`\mathcal{O}[E]` of a nonarchimedean local field {lean}`E` that extend to $`\mathcal{O}[E]`.
-/
noncomputable def integralPointsCompactOpenSubgroup : CompactOpenSubgroup (WithConv (H →ₐ[E] E)) :=
  { toSubgroup := 𝒢.integralPoints
    isOpen' := 𝒢.isOpen_integralPoints
    isCompact' := 𝒢.isCompact_integralPoints }

/-- The underlying subgroup of the compact open bundle is {lean}`𝒢.integralPoints`. -/
@[simp]
theorem integralPointsCompactOpenSubgroup_toSubgroup :
    𝒢.integralPointsCompactOpenSubgroup.toSubgroup = 𝒢.integralPoints :=
  (rfl)

/-- Membership in the compact open bundle is membership in {lean}`𝒢.integralPoints`. -/
@[simp]
theorem mem_integralPointsCompactOpenSubgroup {x : WithConv (H →ₐ[E] E)} :
    x ∈ 𝒢.integralPointsCompactOpenSubgroup ↔ x ∈ 𝒢.integralPoints :=
  Iff.rfl

/-- The compact open bundle and {lean}`𝒢.integralPoints` have the same carrier. -/
@[simp]
theorem coe_integralPointsCompactOpenSubgroup :
    (𝒢.integralPointsCompactOpenSubgroup : Set (WithConv (H →ₐ[E] E))) = 𝒢.integralPoints := by
  rw [← 𝒢.integralPointsCompactOpenSubgroup_toSubgroup, OpenSubgroup.coe_toSubgroup,
    CompactOpenSubgroup.coe_toOpenSubgroup]

end LocalField

end SmoothModel

end TauCeti.IntegralModel
