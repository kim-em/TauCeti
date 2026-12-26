/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.Homological.FinitenessConditions.Basic
import TauCeti.Algebra.Module.PseudoCoherent.RestrictScalars
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.RepresentationTheory.AsAlgebraHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness types and subgroups of finite index

Let $`H` be a subgroup of finite index of a group $`G`, and $`R` a commutative ring. Then $`G` is of
type $`\mathrm{FP}_n` over $`R` exactly when $`H` is, and types $`\mathrm{FP}` and $`\mathrm{FL}`
pass from $`G` to $`H`.

The group ring $`R[G]` is a free $`R[H]`-module of rank $`[G : H]`, with basis the inverses of
representatives of the left cosets of $`H` ({name}`TauCeti.MonoidAlgebra.basisCosets`), and
restricting the trivial $`R[G]`-module $`R` to $`R[H]` gives the trivial $`R[H]`-module
({name}`Representation.trivialAsModuleCompHomEquiv`). So pseudocoherence of $`R` can be tested over
$`R[H]` instead of $`R[G]` ({name}`TauCeti.Huber.isPseudoCoherentOver_restrictScalars_iff`), and a
finite projective or free resolution of $`R` over $`R[G]` is one over $`R[H]`
({name}`TauCeti.Module.IsFPD.trans`, {name}`TauCeti.Module.HasFiniteFreeResolutionLE.trans`).

Type $`\mathrm{FP}` does not pass from $`H` up to $`G` in general: over $`\mathbb{Z}`, the group
$`\mathbb{Z}/2 \times \mathbb{Z}` is not of type $`\mathrm{FP}`, since a group of type
$`\mathrm{FP}` over $`\mathbb{Z}` is torsion-free, while its subgroup $`0 \times \mathbb{Z}` of
index $`2` is of type $`\mathrm{FL}`.

## Main results

* {forward}`TauCeti.isOfTypeFPn_subgroup_iff`: for $`H` of finite index, $`H` is of type
  $`\mathrm{FP}_n` over $`R` exactly when $`G` is.
* {forward}`TauCeti.IsOfTypeFP.subgroup`, {forward}`TauCeti.IsOfTypeFL.subgroup`: if $`G` is of type
  $`\mathrm{FP}` ($`\mathrm{FL}`) over $`R`, so is every subgroup of finite index.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, §5.
-/

public section

open MonoidAlgebra

namespace TauCeti

universe u

variable {R G : Type u} [CommRing R] [Group G] {n : ℕ∞}

variable (R) in
/-- *Type $`\mathrm{FP}_n` and subgroups of finite index.* For a subgroup {lean}`H` of finite index
in {lean}`G`, {lean}`H` is of type $`\mathrm{FP}_n` over {lean}`R` exactly when {lean}`G` is (Brown,
_Cohomology of Groups_, VIII.5). -/
theorem isOfTypeFPn_subgroup_iff (H : Subgroup G) [H.FiniteIndex] :
    IsOfTypeFPn R H n ↔ IsOfTypeFPn R G n := by
  let _ : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  let _ := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
  obtain ⟨_, _, _⟩ := H.restrictSubgroup_finite_free (R := R)
  have : IsScalarTower R[H] R[G] (Representation.trivial R G R).asModule :=
    ⟨fun _ y z ↦ mul_smul _ y z⟩
  -- `R[G]` is finite free, hence `⊤`-pseudocoherent, over `R[H]`.
  have hG : Huber.IsPseudoCoherentOver R[H] R[G] n := .mono .of_projective le_top
  rw [isOfTypeFPn_iff, isOfTypeFPn_iff, ← Huber.isPseudoCoherentOver_restrictScalars_iff hG]
  let e := Representation.trivialAsModuleCompHomEquiv R R H.subtype
  exact ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- *Type $`\mathrm{FP}` passes to subgroups of finite index*: a resolution of finite length by
finitely generated projective $`R[G]`-modules is one by finitely generated projective
$`R[H]`-modules (Brown, _Cohomology of Groups_, VIII.5). -/
theorem IsOfTypeFP.subgroup (h : IsOfTypeFP R G) (H : Subgroup G) [H.FiniteIndex] :
    IsOfTypeFP R H := by
  let _ : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  let _ := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
  obtain ⟨_, _, _⟩ := H.restrictSubgroup_finite_free (R := R)
  have : IsScalarTower R[H] R[G] (Representation.trivial R G R).asModule :=
    ⟨fun _ y z ↦ mul_smul _ y z⟩
  obtain ⟨m, hm⟩ := (isOfTypeFP_iff R G).mp h
  exact (isOfTypeFP_iff R H).mpr
    ⟨m, hm.trans.of_equiv (Representation.trivialAsModuleCompHomEquiv R R H.subtype).symm⟩

/-- *Type $`\mathrm{FL}` passes to subgroups of finite index*: a resolution of finite length by
finitely generated free $`R[G]`-modules is one by finitely generated free $`R[H]`-modules (Brown,
_Cohomology of Groups_, VIII.5). -/
theorem IsOfTypeFL.subgroup (h : IsOfTypeFL R G) (H : Subgroup G) [H.FiniteIndex] :
    IsOfTypeFL R H := by
  let _ : Module R[H] R[G] := (mapDomainRingHom R H.subtype).toModule
  let _ := Module.compHom (Representation.trivial R G R).asModule (mapDomainRingHom R H.subtype)
  obtain ⟨_, _, _⟩ := H.restrictSubgroup_finite_free (R := R)
  have : IsScalarTower R[H] R[G] (Representation.trivial R G R).asModule :=
    ⟨fun _ y z ↦ mul_smul _ y z⟩
  exact (isOfTypeFL_iff R H).mpr <| ((isOfTypeFL_iff R G).mp h).trans.of_equiv
    (Representation.trivialAsModuleCompHomEquiv R R H.subtype).symm

end TauCeti
