/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Huber.Restricted.Noetherian
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` and
$`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`

This file sets up the affinoid pre-adic spaces $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` and
$`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`, for the pairs of definition
$`(\mathbb{Z}_p, (p))` of $`\mathbb{Q}_p` and of $`\mathbb{Z}_p`, and the morphism
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`
induced by the inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p`. In both cases the plus ring is the
power-bounded subring, which is $`\mathbb{Z}_p`
({name}`TauCeti.Huber.isPowerBounded_iff_norm_le_one`,
{name}`TauCeti.Huber.powerBoundedSubring_eq_top`). The space
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` is an adic space, since $`\mathbb{Q}_p` is a
strongly noetherian Tate ring. Up to the canonical isomorphism changing the pair of definition
({name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic")}`TauCeti.AdicSpace.ofPairIsoOfPresentation`)
it is
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.NormedField")}`TauCeti.AdicSpace.ofNormedField`
applied to $`\mathbb{Q}_p`; the pair of definition is fixed here so that the
global-sections maps {name}`TauCeti.ValuationSpectrum.presentationLimitAppTop` of morphisms into it
apply.

Morphisms into these spaces from a sheafy pre-adic space $`X` are unique. Such a morphism is
determined by its global-sections map out of $`\mathbb{Q}_p`, respectively $`\mathbb{Z}_p`
({name}`TauCeti.ValuationSpectrum.presentationLimitAppTop_injective`), which is a continuous ring
homomorphism into the Hausdorff ring $`\mathcal{O}_X(X)`; and $`\mathbb{Q}` is dense in
$`\mathbb{Q}_p`, $`\mathbb{Z}` in $`\mathbb{Z}_p`. Hence a morphism
$`X \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` factors through
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` as soon as $`X` has some morphism to
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, and then uniquely; and over
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` the prime $`p` is a unit in $`\mathcal{O}_X(X)`.

## Main definitions

* {forward}`TauCeti.PreAdicSpace.spaPadic`: the pre-adic space
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.PreAdicSpace.spaPadicInt`: the pre-adic space
  $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.PreAdicSpace.spaPadicToSpaPadicInt`: the morphism
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`.

## Main results

* {forward}`TauCeti.PreAdicSpace.isAdic_spaPadic`: $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`
  is an adic space.
* {forward}`TauCeti.PreAdicSpace.presentationLimitHomRingHom_spaPadicToSpaPadicInt`: the
  global-sections map of
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`
  is the inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p`.
* {forward}`TauCeti.PreAdicSpace.subsingleton_hom_spaPadic`,
  {forward}`TauCeti.PreAdicSpace.subsingleton_hom_spaPadicInt`: a sheafy pre-adic space has at most
  one morphism to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, and at most one to
  $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.PreAdicSpace.existsUnique_comp_spaPadicToSpaPadicInt_eq`: over
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, every morphism to
  $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` factors uniquely through
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`.
* {forward}`TauCeti.PreAdicSpace.isUnit_natCast_of_hom_spaPadic`: over
  $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, $`p` is a unit in the ring of global sections.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217
  (1994), 513–551, §2.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §8.1.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

namespace TauCeti.PreAdicSpace

open Huber ValuationSpectrum

variable (p : ℕ) [Fact p.Prime]

-- The bodies are exposed: the spaces must unfold to presentation-limit pre-adic spaces for the
-- global-sections maps of morphisms into them to typecheck.
@[expose] public section SpaPadicDef

/-- *The pre-adic space $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*, presented by the pair of
definition $`(\mathbb{Z}_p, (p))` of $`\mathbb{Q}_p`, with the power-bounded subring $`\mathbb{Z}_p`
as plus ring. It is an adic space ({forward}`isAdic_spaPadic`). -/
noncomputable abbrev spaPadic : PreAdicSpace.{0} :=
  presentationLimitPreAdicSpace (Padic.pairOfDefinition (p := p)) (powerBoundedSubring ℚ_[p])
    (fun _ ha ↦ mem_powerBoundedSubring.mp ha) Padic.pairOfDefinition.le_powerBoundedSubring

/-- *The pre-adic space $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`*, presented by the pair of
definition $`(\mathbb{Z}_p, (p))` of $`\mathbb{Z}_p`, with the power-bounded subring, which is all
of $`\mathbb{Z}_p`, as plus ring.
-/
noncomputable abbrev spaPadicInt : PreAdicSpace.{0} :=
  presentationLimitPreAdicSpace
    (PairOfDefinition.adic (maximalIdeal ℤ_[p]) PadicInt.isAdic_maximalIdeal
      (IsNoetherian.noetherian _))
    (powerBoundedSubring ℤ_[p]) (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
    (PairOfDefinition.le_powerBoundedSubring _)

end SpaPadicDef

/-- The structure presheaf of $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` is a sheaf, as
$`\mathbb{Q}_p` is a strongly noetherian Tate ring. -/
theorem isSheaf_presentationLimitPresheaf_padic :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (powerBoundedSubring ℚ_[p])))
      (presentationLimitPresheaf (Padic.pairOfDefinition (p := p)) (powerBoundedSubring ℚ_[p])) :=
  isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian _
    Padic.pairOfDefinition.le_powerBoundedSubring fun _ ha ↦ mem_powerBoundedSubring.mp ha

/-- *$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` is an adic space.* -/
theorem isAdic_spaPadic : isAdic (spaPadic p) :=
  isAdic_presentationLimitPreAdicSpace _ _ _ _ (isSheaf_presentationLimitPresheaf_padic p)

/-- *The morphism
$`\operatorname{Spa}(\mathbb{Q}_p,\mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p,\mathbb{Z}_p)`*
induced by the inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p`, which is continuous and carries
$`\mathbb{Z}_p` into the power-bounded elements of $`\mathbb{Q}_p`. -/
noncomputable def spaPadicToSpaPadicInt : spaPadic p ⟶ spaPadicInt p :=
  presentationLimitPreAdicSpaceComap
    (P := PairOfDefinition.adic (maximalIdeal ℤ_[p]) PadicInt.isAdic_maximalIdeal
      (IsNoetherian.noetherian _))
    (Aplus := powerBoundedSubring ℤ_[p]) (P' := Padic.pairOfDefinition)
    (Bplus := powerBoundedSubring ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p])
    PadicInt.isOpenEmbedding_coe.continuous
    (fun x _ ↦ mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr x.norm_le_one))
    (fun _ ha ↦ mem_powerBoundedSubring.mp ha) (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
    (PairOfDefinition.le_powerBoundedSubring _) Padic.pairOfDefinition.le_powerBoundedSubring
    (isSheaf_presentationLimitPresheaf_padic p)

/-- *The global-sections map of
$`\operatorname{Spa}(\mathbb{Q}_p,\mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p,\mathbb{Z}_p)`*
is the inclusion $`\mathbb{Z}_p \to \mathbb{Q}_p`. -/
@[simp]
theorem presentationLimitHomRingHom_spaPadicToSpaPadicInt :
    presentationLimitHomRingHom _ _ _ _ _ _ _ _ (spaPadicToSpaPadicInt p) =
      algebraMap ℤ_[p] ℚ_[p] :=
  presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap ..

variable {p} {X : PreAdicSpace.{0}}

/-- *Morphisms to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)` are unique*: a sheafy pre-adic
space {lean}`X` has at most one morphism to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`. Its
global-sections map $`\mathbb{Q}_p \to \mathcal{O}_X(X)` determines it and is a continuous ring
homomorphism into a Hausdorff ring, so it is determined on the dense subfield $`\mathbb{Q}`, where
every ring homomorphism agrees. -/
theorem subsingleton_hom_spaPadic (hX : isSheafy X) : Subsingleton (X ⟶ spaPadic p) :=
  ⟨fun f g ↦ presentationLimitPreAdicSpace_hom_ext_of_denseRange _ _ _ _
    (Padic.denseRange_ratCast p) hX <| RingHom.congr_fun <|
      RingHom.ext_rat ((presentationLimitAppTop _ _ _ _ f).comp (Rat.castHom ℚ_[p]))
        ((presentationLimitAppTop _ _ _ _ g).comp (Rat.castHom ℚ_[p]))⟩

/-- *Morphisms to $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` are unique*: a sheafy pre-adic
space {lean}`X` has at most one morphism to $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`, since
$`\mathbb{Z}` is dense in $`\mathbb{Z}_p`. -/
theorem subsingleton_hom_spaPadicInt (hX : isSheafy X) : Subsingleton (X ⟶ spaPadicInt p) :=
  subsingleton_hom_presentationLimitPreAdicSpace_of_denseRange_intCast _ _ _ _
    PadicInt.denseRange_intCast hX

/-- *The factorisation through $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: if a sheafy
pre-adic space {lean}`X` has a morphism to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, then
every morphism $`X \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)` factors uniquely through
$`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p) \to \operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`.
-/
theorem existsUnique_comp_spaPadicToSpaPadicInt_eq (hX : isSheafy X)
    (g : X ⟶ spaPadic p) (f : X ⟶ spaPadicInt p) :
    ∃! g' : X ⟶ spaPadic p, g' ≫ spaPadicToSpaPadicInt p = f :=
  ⟨g, (subsingleton_hom_spaPadicInt hX).elim _ _,
    fun _ _ ↦ (subsingleton_hom_spaPadic hX).elim _ _⟩

/-- *{lean}`p` is invertible over $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`*: if a pre-adic
space {lean}`X` has a morphism to $`\operatorname{Spa}(\mathbb{Q}_p, \mathbb{Z}_p)`, then {lean}`p`
is a unit in the ring $`\mathcal{O}_X(X)` of global sections, as the image of {lean}`p` under the
global-sections map $`\mathbb{Q}_p \to \mathcal{O}_X(X)`. -/
theorem isUnit_natCast_of_hom_spaPadic (f : X ⟶ spaPadic p) :
    IsUnit (p : (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj) := by
  have hp : IsUnit (p : ℚ_[p]) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  simpa using hp.map (presentationLimitAppTop _ _ _ _ f)

end TauCeti.PreAdicSpace
