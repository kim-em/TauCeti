/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.RepresentationTheory.AsAlgebraHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Character components and character projectors of continuous representations

Let $`\pi` be a continuous representation of a monoid $`G` on a topological module $`V` over a
commutative ring $`k`, let $`\iota` from $`\Delta` to $`G` be a homomorphism and $`\omega` from
$`\Delta` to the units $`k^\times` a character. The $`\omega`-component of $`\pi` along $`\iota` is
the joint eigenspace $`\operatorname{charEigenspace}(\pi \circ \iota, \omega)` of the vectors $`v`
with $`\pi(\iota(d))(v) = \omega(d) v` for every $`d \in \Delta`.

This file shows that the $`\omega`-component is closed when $`V` is T₀. For a finite group $`\Delta`
it defines the *character projector*
$`e_{\omega} = (\#\Delta)^{-1} \sum_{d \in \Delta} \omega(d)^{-1} \pi(\iota(d))` as a continuous
$`k`-linear map ({forward}`ContRepresentation.charProjector`), through which the character
idempotent {name}`TauCeti.charIdempotent` ω acts. It is idempotent, takes values in the
$`\omega`-component, has image the $`\omega`-component and fixes it as soon as $`\#\Delta` is a unit
of $`k`, kills the components of the other characters when $`k` is a domain, and commutes with every
element of $`G` commuting with the image of $`\iota`. Here $`(\#\Delta)^{-1}` is
{name}`Ring.inverse` applied to $`\#\Delta` (the {name}`Nat.card` of $`\Delta` in $`k`), so
$`e_{\omega}` is $`0` unless $`\#\Delta` is a unit.

## Main definitions

* {forward}`ContRepresentation.charProjector`: the character projector $`e_{\omega}` of a continuous
  representation, as a continuous linear map.

## Main results

* {forward}`ContRepresentation.isClosed_charEigenspace`: the $`\omega`-component is closed.
* {forward}`ContRepresentation.coe_charProjector`: $`e_{\omega}` is the action of
  {name}`TauCeti.charIdempotent` ω.
* {forward}`ContRepresentation.charProjector_charProjector` and
  {forward}`ContRepresentation.range_charProjector`: $`e_{\omega}` is an idempotent with image the
  $`\omega`-component.
* {forward}`ContRepresentation.charProjector_apply_of_forall_commute`: $`e_{\omega}` commutes with
  the elements commuting with the image of $`\iota`.
-/

public section

noncomputable section

open TauCeti

namespace ContRepresentation

variable {k G Δ V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module k V] [ContinuousConstSMul k V] (π : ContRepresentation k G V)

/-- *Character components are closed.* On a T₀ space, the {lean}`ω`-component of a continuous
representation along {lean}`ι` is closed. -/
theorem isClosed_charEigenspace [T0Space V] [Monoid Δ] (ι : Δ →* G) (ω : Δ →* kˣ) :
    IsClosed (Representation.charEigenspace (π.toRepresentation.comp ι) ω : Set V) := by
  rw [Representation.charEigenspace_def, Submodule.coe_iInf]
  exact isClosed_iInter fun d ↦ ContinuousLinearMap.isClosed_eigenspace (π (ι d)) (ω d)

variable [Group Δ] [Fintype Δ] (ι : Δ →* G) (ω : Δ →* kˣ)

/-- *The character projector*
$`e_{\omega} = (\#\Delta)^{-1} \sum_{d \in \Delta} \omega(d)^{-1} \pi(\iota(d))` of a continuous
representation {lean}`π` along {lean}`ι : Δ →* G`, as a continuous linear map. It is the action of
the character idempotent {lean}`TauCeti.charIdempotent ω`
({forward}`ContRepresentation.coe_charProjector`). Here $`(\#\Delta)^{-1}` is
{lean}`Ring.inverse (Nat.card Δ : k)`, so $`e_{\omega}` is $`0` unless $`\#\Delta` is a
unit of {lean}`k`. -/
def charProjector : V →L[k] V :=
  Ring.inverse (Nat.card Δ : k) • ∑ d : Δ, (((ω d)⁻¹ : kˣ) : k) • π (ι d)

/-- The character projector maps {lean}`v` to
$`(\#\Delta)^{-1} \sum_{d \in \Delta} \omega(d)^{-1} \pi(\iota(d))(v)`. -/
theorem charProjector_apply (v : V) :
    π.charProjector ι ω v =
      Ring.inverse (Nat.card Δ : k) • ∑ d : Δ, (((ω d)⁻¹ : kˣ) : k) • π (ι d) v := by
  simp [charProjector]

/-- The character projector is the action of the character idempotent $`e_{\omega} \in k[\Delta]`
through the restriction of {lean}`π` along {lean}`ι`. -/
theorem coe_charProjector :
    (π.charProjector ι ω : V →ₗ[k] V) =
      Representation.asAlgebraHom (π.toRepresentation.comp ι) (charIdempotent ω) := by
  rw [Representation.asAlgebraHom_charIdempotent]
  ext v
  simp [charProjector_apply, toMonoidHom_apply]

/-- The character projector takes values in the {lean}`ω`-component. -/
theorem charProjector_apply_mem (v : V) :
    π.charProjector ι ω v ∈ Representation.charEigenspace (π.toRepresentation.comp ι) ω := by
  rw [← ContinuousLinearMap.coe_coe, coe_charProjector]
  exact Representation.asAlgebraHom_charIdempotent_apply_mem _ ω v

/-- When $`\#\Delta` is a unit of {lean}`k`, the character projector fixes the {lean}`ω`-component.
-/
theorem charProjector_apply_of_mem (hΔ : IsUnit (Nat.card Δ : k)) {v : V}
    (hv : v ∈ Representation.charEigenspace (π.toRepresentation.comp ι) ω) :
    π.charProjector ι ω v = v := by
  rw [← ContinuousLinearMap.coe_coe, coe_charProjector]
  exact Representation.asAlgebraHom_charIdempotent_apply_of_mem _ hΔ hv

/-- *The character projector is idempotent.* This needs no hypothesis on $`\#\Delta`: when
$`\#\Delta` is not a unit of {lean}`k`, the projector is $`0`. -/
@[simp]
theorem charProjector_charProjector (v : V) :
    π.charProjector ι ω (π.charProjector ι ω v) = π.charProjector ι ω v := by
  simp only [← ContinuousLinearMap.coe_coe, coe_charProjector]
  rw [← mul_apply_eq_comp, ← map_mul, (isIdempotentElem_charIdempotent ω).eq]

/-- When $`\#\Delta` is a unit of {lean}`k`, the image of the character projector is the
{lean}`ω`-component. -/
theorem range_charProjector (hΔ : IsUnit (Nat.card Δ : k)) :
    LinearMap.range (π.charProjector ι ω).toLinearMap =
      Representation.charEigenspace (π.toRepresentation.comp ι) ω := by
  rw [coe_charProjector]
  exact Representation.range_asAlgebraHom_charIdempotent _ hΔ ω

/-- *Character projectors of distinct characters kill each other's components.* Over a domain, the
character projector of {lean}`ω` vanishes on the {lean}`η`-component of every character
$`\eta \ne \omega`. -/
theorem charProjector_apply_of_mem_of_ne [IsDomain k] {ω η : Δ →* kˣ} (hωη : ω ≠ η) {v : V}
    (hv : v ∈ Representation.charEigenspace (π.toRepresentation.comp ι) η) :
    π.charProjector ι ω v = 0 := by
  rw [← ContinuousLinearMap.coe_coe, coe_charProjector]
  exact Representation.asAlgebraHom_charIdempotent_apply_of_mem_of_ne _ hωη hv

/-- *The character projector commutes with the elements commuting with {lean}`Δ`.* If {lean}`g`
commutes with every $`\iota d`, then $`e_{\omega}(\pi(g)(v)) = \pi(g)(e_{\omega}(v))`; for
commutative {lean}`G` this is every {lean}`g`. -/
theorem charProjector_apply_of_forall_commute {g : G} (hg : ∀ d, Commute g (ι d)) (v : V) :
    π.charProjector ι ω (π g v) = π g (π.charProjector ι ω v) := by
  have h := Representation.commute_asAlgebraHom_of_forall_commute (π.toRepresentation.comp ι)
    (fun d ↦ (hg d).map π.toRepresentation) (charIdempotent ω)
  rw [← coe_charProjector] at h
  exact (LinearMap.congr_fun h.eq v).symm

end ContRepresentation
