/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Continuous.Restriction
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous
public import TauCeti.RepresentationTheory.RepresentationRing.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of continuous representations along continuous homomorphisms

Let a continuous monoid homomorphism $`\varphi` from $`G` to $`H` be a continuous homomorphism of
topological monoids and $`k` a topological field. Restriction along $`\varphi` is a functor
{name}`TauCeti.ContFDRep.res`, applied to $`k` and $`\varphi`, from
{name}`TauCeti.ContFDRep` over $`H` to {name}`TauCeti.ContFDRep` over $`G`, between the categories
of continuous finite-dimensional representations
({module}`TauCeti.RepresentationTheory.FDRep.Continuous.Restriction`). Like restriction of all
finite-dimensional representations, it preserves biproducts and tensor products on the nose, so it
induces a ring homomorphism of the representation rings of continuous representations,

{name}`TauCeti.contRepRingRes`, applied to $`k` and $`\varphi`, a ring homomorphism
$`R(H) \to R(G)`.

Restriction is contravariantly functorial in $`\varphi`, and forgetting continuity intertwines it
with the restriction {name}`TauCeti.repRingRes` of all finite-dimensional representations
({forward}`TauCeti.contRepRingToRepRing_contRepRingRes`). For a closed subgroup of a compact Lie
group, restriction along its inclusion is the restriction map of equivariant K-theory at a point.

## Main definitions

* {forward}`TauCeti.contRepRingRes`: the ring homomorphism of representation rings induced by
  restriction.

## Main statements

* {forward}`TauCeti.contRepRingRes_of`, {forward}`TauCeti.contRepRingRes_id` and
  {forward}`TauCeti.contRepRingRes_comp`: the value on classes and the functoriality of restriction.
* {forward}`TauCeti.contRepRingToRepRing_contRepRingRes`: forgetting continuity commutes with
  restriction.
* {forward}`TauCeti.contRepRingRes_of_ofContRepresentation`: on the class of a concrete continuous
  representation $`\pi`, restriction is the class of its restriction
  {name}`ContRepresentation.restrict` along $`\varphi`.

## References

* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS 34 (1968), §2, for the representation ring
  $`R(G)` of continuous representations and its restriction homomorphisms.
-/

public section

open CategoryTheory

universe u v v' v'' w

namespace TauCeti

variable {k : Type u} [Field k] [TopologicalSpace k] {G : Type v} {H : Type v'} {K : Type v''}
  [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H] [Monoid K] [TopologicalSpace K]
  [ContinuousAdd k] [ContinuousMul k]

variable (k) in
/-- *Restriction of continuous representations, on the representation ring*: the ring homomorphism
from $`R(H)` to $`R(G)` induced by a continuous homomorphism {lean}`φ : G →ₜ* H`, sending the class
of a continuous representation of {lean}`H` to the class of its restriction along {lean}`φ`. It is a
ring homomorphism because the restriction functor {name}`TauCeti.ContFDRep.res` is monoidal, with
the comparison isomorphisms of
{name (scope := "Mathlib.CategoryTheory.Action.Basic")}`CategoryTheory.Action.res`. -/
noncomputable def contRepRingRes (φ : G →ₜ* H) : contRepRing k H →+* contRepRing k G :=
  SplitK0.mapRingHom (ContFDRep.res k φ)

/-- Restriction sends the class of a continuous representation to the class of its restriction. -/
@[simp]
theorem contRepRingRes_of (φ : G →ₜ* H) (V : ContFDRep k H) :
    contRepRingRes k φ (SplitK0.of V) = SplitK0.of ((ContFDRep.res k φ).obj V) :=
  SplitK0.mapRingHom_of _ V

/-- *Restricting along the identity does nothing.* -/
@[simp]
theorem contRepRingRes_id : contRepRingRes k (ContinuousMonoidHom.id G) = RingHom.id _ :=
  SplitK0.ringHom_ext fun V ↦ by
    rw [contRepRingRes_of, RingHom.id_apply]
    refine SplitK0.of_congr ((FDRep.isContinuous k G).isoMk ?_)
    rw [ContFDRep.res_obj_obj]
    exact (Action.resId _).app V.obj

/-- *Restriction is contravariantly functorial*: restricting along a composite is restricting
twice over. -/
@[simp]
theorem contRepRingRes_comp (φ : G →ₜ* H) (ψ : H →ₜ* K) :
    contRepRingRes k (ψ.comp φ) = (contRepRingRes k φ).comp (contRepRingRes k ψ) :=
  SplitK0.ringHom_ext fun V ↦ by
    rw [RingHom.comp_apply, contRepRingRes_of, contRepRingRes_of, contRepRingRes_of]
    refine SplitK0.of_congr ((FDRep.isContinuous k G).isoMk ?_)
    rw [ContFDRep.res_obj_obj, ContFDRep.res_obj_obj, ContFDRep.res_obj_obj]
    exact ((Action.resComp _ φ.toMonoidHom ψ.toMonoidHom).app V.obj).symm

/-- *Forgetting continuity commutes with restriction*: the square formed by the restrictions of
continuous and of all finite-dimensional representations and the two forgetful homomorphisms
commutes. -/
theorem contRepRingToRepRing_comp_contRepRingRes (φ : G →ₜ* H) :
    (contRepRingToRepRing k G).comp (contRepRingRes k φ) =
      (repRingRes k φ.toMonoidHom).comp (contRepRingToRepRing k H) :=
  SplitK0.ringHom_ext fun V ↦ by
    simp only [RingHom.comp_apply, contRepRingRes_of, contRepRingToRepRing_of, repRingRes_of,
      ContFDRep.res_obj_obj]

/-- *Forgetting continuity commutes with restriction*, elementwise. -/
@[simp]
theorem contRepRingToRepRing_contRepRingRes (φ : G →ₜ* H) (x : contRepRing k H) :
    contRepRingToRepRing k G (contRepRingRes k φ x) =
      repRingRes k φ.toMonoidHom (contRepRingToRepRing k H x) :=
  RingHom.congr_fun (contRepRingToRepRing_comp_contRepRingRes φ) x

/-- *Restriction of a concrete continuous representation*: restricting along {lean}`φ` the class of
a continuous representation {lean}`π` on a finite-dimensional normed space is the class of the
restricted representation {lean}`π.restrict φ.toMonoidHom`. -/
@[simp high]
theorem contRepRingRes_of_ofContRepresentation {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {V : Type w} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (φ : G →ₜ* H) (π : ContRepresentation 𝕜 H V) (hπ : Continuous π) :
    contRepRingRes 𝕜 φ (SplitK0.of (ContFDRep.ofContRepresentation π hπ)) =
      SplitK0.of (ContFDRep.ofContRepresentation (π.restrict φ.toMonoidHom)
        (hπ.comp φ.continuous)) := by
  rw [contRepRingRes_of]
  exact SplitK0.of_congr (ContFDRep.resObjOfContRepresentationIso φ π hπ)

end TauCeti
