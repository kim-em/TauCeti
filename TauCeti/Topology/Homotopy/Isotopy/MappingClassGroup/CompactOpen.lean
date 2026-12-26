/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Homeomorph.CompactOpen
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
import scripts.DocRoles

set_option doc.verso true

/-!
# The identity path component of the homeomorphism group

Give the homeomorphism group $`X \simeq_{t} X` the compact-open topology of
{name}`TauCeti.instTopologicalSpaceHomeomorph`. By the exponential law for locally compact $`X`, a
path $`t \mapsto f_t` in $`X \simeq_{t} X` uncurries to the continuous maps $`(t, x) \mapsto f_t x`
and $`(t, x) \mapsto f_t^{-1} x`, which are the total map of an ambient isotopy and its inverse;
conversely the slices of an ambient isotopy form such a path. So $`\operatorname{Homeo}_0(X)`, the
final homeomorphisms of ambient isotopies, is the path component of the identity
({forward}`TauCeti.pathComponent_one_eq_ambientIsotopicToIdSubgroup`).

## Main definitions

* {forward}`TauCeti.AmbientIsotopy.pathHomeomorph`: the path of slices of an ambient isotopy.
* {forward}`TauCeti.AmbientIsotopy.ofPathHomeomorph`: the ambient isotopy of a path from $`1` in
  $`X \simeq_{t} X`.

## Main results

* {forward}`TauCeti.AmbientIsotopy.ofPathHomeomorph_pathHomeomorph`: the two constructions are
  inverse.
* {forward}`TauCeti.joined_one_iff_mem_ambientIsotopicToIdSubgroup`,
  {forward}`TauCeti.pathComponent_one_eq_ambientIsotopicToIdSubgroup`: for locally compact $`X`,
  $`\operatorname{Homeo}_0(X)` is the path component of the identity.

## References

* B. Farb and D. Margalit, _A Primer on Mapping Class Groups_, Princeton University Press (2012),
  Ch. 1, §1.4.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

namespace AmbientIsotopy

/-- The *path of slices* $`t \mapsto \Phi_t` of an ambient isotopy, from the identity to its final
homeomorphism, in the homeomorphism group with the compact-open topology. -/
def pathHomeomorph (Φ : AmbientIsotopy X) : Path (1 : X ≃ₜ X) Φ.finalHomeomorph where
  toFun := Φ.homeomorph
  continuous_toFun := by
    have h (Ψ : AmbientIsotopy X) : Continuous fun t ↦ (Ψ.homeomorph t).toContinuousMap :=
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        simpa [Function.uncurry_def] using Ψ.toContinuousMap.continuous)
    exact continuous_homeomorph_iff.2 ⟨h Φ, by simpa using h Φ.symm⟩
  source' := Homeomorph.ext fun y ↦ by simp
  target' := Homeomorph.ext fun y ↦ by simp

@[simp]
theorem pathHomeomorph_apply (Φ : AmbientIsotopy X) (t : I) :
    Φ.pathHomeomorph t = Φ.homeomorph t := by
  simp [pathHomeomorph]

variable [LocallyCompactSpace X]

/-- The *ambient isotopy of a path* {lean}`γ` from the identity in the homeomorphism group of a
locally compact space: $`(t, x) \mapsto \gamma t x`, whose total map has the continuous inverse
$`(t, x) \mapsto (t, (\gamma t)^{-1} x)` by the exponential law. -/
def ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) : AmbientIsotopy X where
  toFun p := γ p.1 p.2
  continuous_toFun := (γ.continuous.comp continuous_fst).eval continuous_snd
  isHomeomorph_total' := Homeomorph.isHomeomorph <| .mk
    { toFun := fun p : I × X ↦ (p.1, γ p.1 p.2)
      invFun := fun p ↦ (p.1, (γ p.1).symm p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
    (continuous_fst.prodMk ((γ.continuous.comp continuous_fst).eval continuous_snd))
    (continuous_fst.prodMk
      ((continuous_homeomorph_symm.comp (γ.continuous.comp continuous_fst)).eval continuous_snd))
  map_zero_left' y := by simp

@[simp]
theorem ofPathHomeomorph_apply {f : X ≃ₜ X} (γ : Path 1 f) (p : I × X) :
    (ofPathHomeomorph γ).toContinuousMap p = γ p.1 p.2 :=
  (rfl)

/-- The time-{lean}`t` slice of the ambient isotopy of a path {lean}`γ` is {lean}`γ t`. -/
@[simp]
theorem homeomorph_ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) (t : I) :
    (ofPathHomeomorph γ).homeomorph t = γ t :=
  Homeomorph.ext fun y ↦ by simp

/-- The final homeomorphism of the ambient isotopy of a path from $`1` to {lean}`f` is {lean}`f`. -/
@[simp]
theorem finalHomeomorph_ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) :
    (ofPathHomeomorph γ).finalHomeomorph = f :=
  Homeomorph.ext fun y ↦ by simp

/-- The ambient isotopy of the path of slices of {lean}`Φ` is {lean}`Φ`. -/
@[simp]
theorem ofPathHomeomorph_pathHomeomorph (Φ : AmbientIsotopy X) :
    ofPathHomeomorph Φ.pathHomeomorph = Φ :=
  AmbientIsotopy.ext fun p ↦ by simp

/-- The path of slices of the ambient isotopy of a path {lean}`γ` is {lean}`γ`. -/
theorem coe_pathHomeomorph_ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) :
    ⇑(ofPathHomeomorph γ).pathHomeomorph = ⇑γ :=
  funext fun t ↦ by simp

end AmbientIsotopy

variable [LocallyCompactSpace X]

/-- *$`\operatorname{Homeo}_0(X)` is the path component of the identity.* For a locally compact
space {lean}`X`, a homeomorphism is joined to the identity in the compact-open topology exactly when
it is the final homeomorphism of an ambient isotopy. -/
theorem joined_one_iff_mem_ambientIsotopicToIdSubgroup {f : X ≃ₜ X} :
    Joined 1 f ↔ f ∈ ambientIsotopicToIdSubgroup X :=
  ⟨fun h ↦ mem_ambientIsotopicToIdSubgroup.2
      ⟨AmbientIsotopy.ofPathHomeomorph h.somePath,
        AmbientIsotopy.finalHomeomorph_ofPathHomeomorph _⟩,
    fun h ↦ by
      obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 h
      exact ⟨Φ.pathHomeomorph⟩⟩

/-- *$`\operatorname{Homeo}_0(X)` is the path component of the identity* of {lean}`X ≃ₜ X`, for
locally compact {lean}`X`. -/
theorem pathComponent_one_eq_ambientIsotopicToIdSubgroup :
    pathComponent (1 : X ≃ₜ X) = ambientIsotopicToIdSubgroup X := by
  ext f
  exact joined_one_iff_mem_ambientIsotopicToIdSubgroup

end TauCeti
