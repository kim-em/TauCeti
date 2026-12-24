/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting a distribution, as a vector bundle, to an open subset

Let $`D` be a $`C^n` distribution of rank $`k` on a manifold $`M`, and let $`U` be an open subset of
$`M`, with inclusion $`\iota : U \to M`. The restriction of $`D` to $`U` is its pullback
$`D|_U : x \mapsto (d\iota_x)^{-1}(D x)`, a $`C^n` distribution of the same rank
({name}`TauCeti.IsContMDiffDistribution.comap_mfderiv_subtypeVal`), so it is a vector bundle over
$`U` in its own right ({name}`TauCeti.IsContMDiffDistribution.fiberBundle`). As $`d\iota_x` is the
identity of the common tangent space, it restricts to an identification of each fibre $`D|_U x` with
$`D x` ({forward}`TauCeti.distributionOpensEquiv`), sending a vector to the same vector. This file
shows that these identifications match the smooth structures: the bundle $`D|_U` is the part of the
bundle $`D` over $`U`.

A map into the total space of $`D|_U` is $`C^n` at a point exactly when the same map, read in the
total space of $`D`, is
({forward}`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_opens_iff`). Indeed, a map into
the total space of either distribution is $`C^n` exactly when it is so as a map into the tangent
bundle ({name}`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_mk` and
{name}`TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_inclusion`), and a map into the tangent
bundle of $`U` is $`C^n` exactly when it is as a map into that of $`M`
({name}`TauCeti.Manifold.contMDiffAt_tangentBundle_opens_iff`).

Consequently the fibrewise identifications form a $`C^n` diffeomorphism from the total space of
$`D|_U` onto the open subset of the total space of $`D` lying over $`U`
({forward}`TauCeti.IsContMDiffDistribution.distributionOpensDiffeomorph`). This is the counterpart,
for the distribution itself, of the restriction of its quotient bundle $`TM / D`
({name (scope := "TauCeti.Geometry.Manifold.Distribution.Quotient.Opens")}`TauCeti.IsContMDiffDistribution.quotientOpensDiffeomorph`).
The Levi form $`D \to \operatorname{Hom}(D, TM / D)` restricts along the same fibre identifications
({name (scope := "TauCeti.Geometry.Manifold.Distribution.Levi.Opens")}`TauCeti.distributionLeviForm_distributionOpensEquiv`).

## Main definitions

* {forward}`TauCeti.distributionOpensEquiv` applied to $`D` and $`x`: the identification
  $`D|_U x \simeq D x`.
* {forward}`TauCeti.IsContMDiffDistribution.distributionOpens`: the part of the total space of $`D`
  over $`U`, as an open subset.
* {forward}`TauCeti.IsContMDiffDistribution.distributionOpensDiffeomorph`: the diffeomorphism from
  the total space of $`D|_U` onto the part of the total space of $`D` over $`U`.

## Main results

* {forward}`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_opens_iff`: a map into the total
  space of $`D|_U` is $`C^n` exactly when it is as a map into that of $`D`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (restrictions of vector bundles) and Chapter 19 (distributions).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

section Fibre

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (D : Π x : M, Submodule 𝕜 (TangentSpace I x)) {U : Opens M}

/-- *The fibres of a restriction.* At a point {lean}`x` of an open subset {lean}`U` of {lean}`M`,
the fibre $`(d\iota_x)^{-1}(D x)` of the restriction of {lean}`D` to {lean}`U`, the pullback of
{lean}`D` along the inclusion $`\iota : U \to M`, is identified with the fibre {lean}`D x` by
$`d\iota_x`, which is the identity of the common tangent space. -/
def distributionOpensEquiv (x : U) :
    (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap ≃ₗ[𝕜] D x :=
  (isLocalDiffeomorph_subtype_val (n := 1) x).mfderivRestrictEquiv one_ne_zero
    (D := fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) (D' := D) rfl

/-- The identification of the fibres of a restriction sends a vector to the same vector. -/
@[simp]
theorem coe_distributionOpensEquiv_apply (x : U)
    (u : (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    (distributionOpensEquiv D x u : TangentSpace I (x : M)) = (u : TangentSpace I x) := by
  rw [distributionOpensEquiv, IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply]
  exact Manifold.mfderiv_subtype_val_apply x (u : TangentSpace I x)

/-- The inverse identification of the fibres of a restriction sends a vector to the same
vector. -/
@[simp]
theorem coe_distributionOpensEquiv_symm_apply (x : U) (u : D x) :
    ((distributionOpensEquiv D x).symm u : TangentSpace I x) = (u : TangentSpace I (x : M)) := by
  conv_rhs => rw [← (distributionOpensEquiv D x).apply_symm_apply u]
  rw [coe_distributionOpensEquiv_apply]

end Fibre

namespace IsContMDiffDistribution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  [IsManifold I (n + 1) M] {k : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsContMDiffDistribution I n k D) (U : Opens M)

section Regularity

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- *Regularity in the restriction of a distribution.* For an open subset {lean}`U` of {lean}`M`, a
map $`q \mapsto (g q, a q)` into the total space of the restriction $`D|_U` of {lean}`D` to
{lean}`U` is $`C^n` at a point exactly when the same map, read in the total space of {lean}`D`
through the identification of fibres {name}`TauCeti.distributionOpensEquiv`, is. -/
theorem contMDiffAt_totalSpace_opens_iff {g : N → U}
    {a : Π q, (D (g q)).comap (mfderiv I I (Subtype.val : U → M) (g q)).toLinearMap} {q : N} :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    ContMDiffAt J (I.prod 𝓘(𝕜, Fin k → 𝕜)) n
        (fun q ↦ (⟨g q, a q⟩ : TotalSpace (Fin k → 𝕜) fun x : U ↦
          (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap)) q ↔
      ContMDiffAt J (I.prod 𝓘(𝕜, Fin k → 𝕜)) n
        (fun q ↦ (⟨(g q : M), distributionOpensEquiv D (g q) (a q)⟩ :
          TotalSpace (Fin k → 𝕜) fun x : M ↦ D x)) q := by
  let := (hD.comap_mfderiv_subtypeVal U).fiberBundle
  let := hD.fiberBundle
  -- Both sides are equivalent to the regularity of `q ↦ (g q, a q)` in the tangent bundle, of `U`
  -- or of `M`, which agree by `Manifold.contMDiffAt_tangentBundle_opens_iff`.
  constructor
  · intro h
    have hT := Manifold.contMDiffAt_tangentBundle_opens_iff.1
      ((hD.comap_mfderiv_subtypeVal U).contMDiff_totalSpace_inclusion.contMDiffAt.comp q h)
    refine (hD.contMDiffAt_totalSpace_mk hT
      (fun q ↦ by simpa using (distributionOpensEquiv D (g q) (a q)).property)
      ).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
    exact congrArg (TotalSpace.mk (g q : M)) (Subtype.ext (coe_distributionOpensEquiv_apply D _ _))
  · intro h
    have hT := Manifold.contMDiffAt_tangentBundle_opens_iff.2
      (hD.contMDiff_totalSpace_inclusion.contMDiffAt.comp q h)
    refine ((hD.comap_mfderiv_subtypeVal U).contMDiffAt_totalSpace_mk hT
      (fun q ↦ by simpa using (a q).property)).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
    exact congrArg (TotalSpace.mk (g q)) (Subtype.ext (by simp))

end Regularity

/-! ### The restriction of the bundle -/

section Diffeomorph

/-- The part of the total space of a distribution {lean}`D` lying over an open subset {lean}`U` of
{lean}`M`, as an open subset. -/
def distributionOpens :
    letI := hD.fiberBundle
    Opens (TotalSpace (Fin k → 𝕜) fun x : M ↦ D x) :=
  letI := hD.fiberBundle
  ⟨TotalSpace.proj ⁻¹' (U : Set M), U.isOpen.preimage (FiberBundle.continuous_proj _ _)⟩

omit [IsManifold I (n + 1) M] in
/-- A vector of {lean}`D` lies over {lean}`U` exactly when its base point does. -/
@[simp]
theorem mem_distributionOpens {p : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x} :
    p ∈ hD.distributionOpens U ↔ p.proj ∈ U :=
  Iff.rfl

/-- *The restriction of a distribution is the restriction of its bundle.* For an open subset
{lean}`U` of {lean}`M`, the identification of fibres {name}`TauCeti.distributionOpensEquiv` is a
$`C^n` diffeomorphism from the total space of the restriction $`D|_U` of {lean}`D` to {lean}`U` onto
the part of the total space of {lean}`D` lying over {lean}`U`, covering the inclusion of {lean}`U`.
-/
def distributionOpensDiffeomorph :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    TotalSpace (Fin k → 𝕜) (fun x : U ↦
        (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) ≃ₘ^n⟮
      I.prod 𝓘(𝕜, Fin k → 𝕜), I.prod 𝓘(𝕜, Fin k → 𝕜)⟯ hD.distributionOpens U :=
  letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
  letI := hD.fiberBundle
  { toFun p := ⟨⟨p.proj, distributionOpensEquiv D p.proj p.snd⟩, p.proj.property⟩
    invFun p := ⟨⟨p.val.proj, p.property⟩,
      (distributionOpensEquiv D ⟨p.val.proj, p.property⟩).symm p.val.snd⟩
    left_inv p :=
      congrArg (TotalSpace.mk p.proj) ((distributionOpensEquiv D p.proj).symm_apply_apply _)
    right_inv p := Subtype.ext <| congrArg (TotalSpace.mk p.val.proj)
      ((distributionOpensEquiv D ⟨p.val.proj, p.property⟩).apply_symm_apply _)
    contMDiff_toFun := by
      intro p
      refine (ContMDiffAt.subtypeVal_comp_iff _ _ p).1 ?_
      exact (hD.contMDiffAt_totalSpace_opens_iff U
        (J := I.prod 𝓘(𝕜, Fin k → 𝕜)) (g := TotalSpace.proj) (a := TotalSpace.snd) (q := p)).1
        contMDiffAt_id
    contMDiff_invFun := by
      intro p
      refine (hD.contMDiffAt_totalSpace_opens_iff U).2 ?_
      refine contMDiff_subtypeVal.contMDiffAt.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
      exact congrArg (TotalSpace.mk p.val.proj)
        ((distributionOpensEquiv D ⟨p.val.proj, p.property⟩).apply_symm_apply _) }

variable {hD U}

/-- The diffeomorphism from the total space of $`D|_U` onto the part of {lean}`D` over {lean}`U`
covers the inclusion of {lean}`U` and is {name}`TauCeti.distributionOpensEquiv` on each fibre. -/
theorem coe_distributionOpensDiffeomorph_apply
    (p : TotalSpace (Fin k → 𝕜) fun x : U ↦
      (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U p : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x) =
      ⟨p.proj, distributionOpensEquiv D p.proj p.snd⟩ :=
  (rfl)

/-- The diffeomorphism from the total space of $`D|_U` onto the part of {lean}`D` over {lean}`U`
covers the inclusion of {lean}`U`. -/
@[simp]
theorem proj_distributionOpensDiffeomorph
    (p : TotalSpace (Fin k → 𝕜) fun x : U ↦
      (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U p : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x).proj =
      p.proj :=
  (rfl)

/-- The inverse of the diffeomorphism from the total space of $`D|_U` onto the part of {lean}`D`
over {lean}`U` is the inverse of {name}`TauCeti.distributionOpensEquiv` on each fibre. -/
theorem distributionOpensDiffeomorph_symm_apply :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    ∀ p : hD.distributionOpens U, (hD.distributionOpensDiffeomorph U).symm p =
      ⟨⟨p.val.proj, (hD.mem_distributionOpens U).1 p.property⟩,
        (distributionOpensEquiv D ⟨p.val.proj, (hD.mem_distributionOpens U).1 p.property⟩).symm
          p.val.snd⟩ :=
  fun _ ↦ rfl

/-- The inverse of the diffeomorphism from the total space of $`D|_U` onto the part of {lean}`D`
over {lean}`U` covers the inverse of the inclusion of {lean}`U`. -/
theorem proj_distributionOpensDiffeomorph_symm :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    ∀ p : hD.distributionOpens U,
      ((hD.distributionOpensDiffeomorph U).symm p).proj =
        ⟨p.val.proj, (hD.mem_distributionOpens U).1 p.property⟩ :=
  fun _ ↦ rfl

/-- The diffeomorphism from the total space of $`D|_U` onto the part of {lean}`D` over {lean}`U`
sends a vector {lean}`u` of $`D|_U` over $`x \in U` to its image under
{name}`TauCeti.distributionOpensEquiv`. -/
@[simp]
theorem coe_distributionOpensDiffeomorph_mk (x : U)
    (u : (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U ⟨x, u⟩ : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x) =
      ⟨x, distributionOpensEquiv D x u⟩ :=
  coe_distributionOpensDiffeomorph_apply _

/-- The inverse of the diffeomorphism from the total space of $`D|_U` onto the part of {lean}`D`
over {lean}`U` sends a vector {lean}`u` of {lean}`D` over $`x \in U` to its preimage under
{name}`TauCeti.distributionOpensEquiv`. -/
@[simp]
theorem distributionOpensDiffeomorph_symm_mk (x : U) (u : D x) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U).symm ⟨⟨x, u⟩, (hD.mem_distributionOpens U).2 x.property⟩ =
      ⟨x, (distributionOpensEquiv D x).symm u⟩ :=
  distributionOpensDiffeomorph_symm_apply _

end Diffeomorph

end IsContMDiffDistribution

end TauCeti
