/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.FilteredColimit

import TauCeti.Topology.LocallyConstant.Connected
import TauCeti.Topology.LocallyConstant.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally constant functions on prime spectra

For an abelian group $`\Lambda`, {forward_lean}`CommRingCat.locallyConstantSpec Λ` is the functor
from commutative rings to abelian groups that sends $`A` to the group
$`\operatorname{LC}_\Lambda(A)` of locally constant functions $`\operatorname{Spec} A \to \Lambda`,
a ring map $`f : A \longrightarrow B` acting by pulling back along
$`\operatorname{Spec} B \to \operatorname{Spec} A`. Restricted to test rings
({name (scope := "TauCeti.Algebra.Category.Ring.TestRing")}`TauCeti.TestRingCat`) it is the
coefficient functor of the cohomology of functors on test rings with locally constant coefficients,
and restricted to test algebras over a ring it is
{name (scope := "TauCeti.Algebra.Category.CommAlgCat.TestRing")}`TauCeti.TestRingOver.locallyConstant`.

Two properties of this functor are read off the topology of the spectra:

* it splits along products: if two ring maps $`A \longrightarrow B_1` and $`A \longrightarrow B_2`
  identify $`A` with $`B_1 \times B_2`, they identify $`\operatorname{LC}_\Lambda(A)` with
  $`\operatorname{LC}_\Lambda(B_1) \times \operatorname{LC}_\Lambda(B_2)`, because
  $`\operatorname{Spec} (B_1 \times B_2)` is the disjoint union of $`\operatorname{Spec} B_1` and
  $`\operatorname{Spec} B_2` ({forward}`CommRingCat.locallyConstantSpec_map_prod_bijective`);
* over rings with connected spectra, for instance domains, its values are the constants $`\Lambda`,
  so every ring map between two such rings induces a bijection
  ({forward}`CommRingCat.locallyConstantSpec_map_bijective`).

## Main definitions

* {forward_lean}`CommRingCat.locallyConstantSpec Λ`: the functor
  $`A \mapsto \operatorname{LC}_\Lambda(A)`, whose underlying functor to types is
  {forward_lean}`PrimeSpectrum.locallyConstantFunctor Λ`
  ({forward}`CommRingCat.locallyConstantSpec_comp_forget`).

## Main results

* {forward}`CommRingCat.locallyConstantSpec_map_prod_bijective`: $`\operatorname{LC}_\Lambda` sends
  a product decomposition of a ring to a product decomposition of groups.
* {forward}`CommRingCat.locallyConstantSpec_map_bijective`: $`\operatorname{LC}_\Lambda` sends a
  ring map between rings with connected spectra to a bijection.

## References

* grh-lean, https://github.com/lsernau/grh-lean, files src/Lib/Cohomology/Etale/Basic.lean
  (declaration New.Variety.locConstCoeff), src/Lib/Cohomology/Etale/DenseSubfunctors.lean
  (New.Variety.hasPartitions_locConstCoeff) and src/Lib/Cohomology/Etale/FilteredLimits.lean
  (New.Variety.bijective_const_of_isDomain); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  coefficient functor and its two properties are adapted from these declarations.
-/

public section

open CategoryTheory

universe w u

namespace CommRingCat

variable (Λ : Type w) [AddCommGroup Λ]

/-- The functor sending a commutative ring $`A` to the group of locally constant functions
$`\operatorname{Spec} A \to \Lambda`; a ring map $`f : A \longrightarrow B` acts by pulling back
along $`\operatorname{Spec} B \to \operatorname{Spec} A`. -/
-- Implicit-reducible so that the values of its restrictions, such as
-- `TauCeti.TestRingOver.locallyConstant`, are seen as groups of locally constant functions when
-- synthesizing instances.
@[expose, implicit_reducible]
def locallyConstantSpec : CommRingCat.{u} ⥤ AddCommGrpCat.{max u w} where
  obj A := .of (LocallyConstant (PrimeSpectrum A) Λ)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom
    ⟨PrimeSpectrum.comap f.hom, PrimeSpectrum.continuous_comap _⟩)

/-- The underlying functor to types of {lean}`CommRingCat.locallyConstantSpec Λ` is
{lean}`PrimeSpectrum.locallyConstantFunctor Λ`. -/
lemma locallyConstantSpec_comp_forget :
    locallyConstantSpec.{w, u} Λ ⋙ forget AddCommGrpCat = PrimeSpectrum.locallyConstantFunctor Λ :=
  rfl

variable {Λ}

/-- A ring map acts on locally constant functions on spectra by pulling back along the induced
map of spectra. -/
@[simp]
lemma locallyConstantSpec_map_apply {A B : CommRingCat.{u}} (f : A ⟶ B)
    (g : LocallyConstant (PrimeSpectrum A) Λ) :
    (locallyConstantSpec Λ).map f g =
      g.comap ⟨PrimeSpectrum.comap f.hom, PrimeSpectrum.continuous_comap _⟩ :=
  (rfl)

/-- If two ring maps $`\pi_1 : A \longrightarrow B_1` and $`\pi_2 : A \longrightarrow B_2` identify
{lean}`A` with $`B_1 \times B_2`, they identify the locally constant functions on
$`\operatorname{Spec} A` with pairs of locally constant functions on $`\operatorname{Spec} B_1` and
on $`\operatorname{Spec} B_2`: the spectrum of {lean}`A` is the disjoint union of the spectra of
{lean}`B₁` and {lean}`B₂`. -/
theorem locallyConstantSpec_map_prod_bijective {A B₁ B₂ : CommRingCat.{u}} (π₁ : A ⟶ B₁)
    (π₂ : A ⟶ B₂) (h : Function.Bijective fun x : A ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun g : LocallyConstant (PrimeSpectrum A) Λ ↦
      (((locallyConstantSpec Λ).map π₁ g : LocallyConstant (PrimeSpectrum B₁) Λ),
        ((locallyConstantSpec Λ).map π₂ g : LocallyConstant (PrimeSpectrum B₂) Λ)) := by
  let H : PrimeSpectrum A ≃ₜ PrimeSpectrum B₁ ⊕ PrimeSpectrum B₂ :=
    (PrimeSpectrum.homeomorphOfRingEquiv (RingEquiv.ofBijective (π₁.hom.prod π₂.hom) h)).trans
      PrimeSpectrum.primeSpectrumProdHomeo
  -- `H⁻¹` pulls a prime of `B₁ × B₂` back along `A ≃+* B₁ × B₂`, and sends a prime of `Bᵢ` to its
  -- pull-back along the projection `B₁ × B₂ ⟶ Bᵢ`; the composite ring map is `πᵢ`.
  have hH (x : PrimeSpectrum B₁ ⊕ PrimeSpectrum B₂) :
      H.symm x = Sum.elim (PrimeSpectrum.comap π₁.hom) (PrimeSpectrum.comap π₂.hom) x := by
    change PrimeSpectrum.comap (π₁.hom.prod π₂.hom)
      ((PrimeSpectrum.primeSpectrumProd B₁ B₂).symm x) = _
    rcases x with p | p <;>
      simp only [PrimeSpectrum.primeSpectrumProd_symm_inl, PrimeSpectrum.primeSpectrumProd_symm_inr,
        ← PrimeSpectrum.comap_comp_apply, RingHom.fst_comp_prod, RingHom.snd_comp_prod,
        Sum.elim_inl, Sum.elim_inr]
  -- The map in question restricts along `H⁻¹ : Spec B₁ ⊕ Spec B₂ ≃ₜ Spec A` and then to the two
  -- summands.
  have key (g : LocallyConstant (PrimeSpectrum A) Λ) :
      LocallyConstant.sumEquiv (LocallyConstant.congrLeft H g) =
        ((locallyConstantSpec Λ).map π₁ g, (locallyConstantSpec Λ).map π₂ g) := by
    rw [LocallyConstant.sumEquiv_apply]
    exact Prod.ext (LocallyConstant.ext fun p ↦ congrArg g (hH (.inl p)))
      (LocallyConstant.ext fun p ↦ congrArg g (hH (.inr p)))
  exact funext key ▸
    ((LocallyConstant.congrLeft (Z := Λ) H).trans LocallyConstant.sumEquiv).bijective

/-- A ring map between two rings with connected spectra, for instance two domains, induces a
bijection on locally constant functions on the spectra: on both sides they are the constant
functions. -/
theorem locallyConstantSpec_map_bijective {A B : CommRingCat.{u}} (f : A ⟶ B)
    [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)] :
    Function.Bijective ((locallyConstantSpec Λ).map f) :=
  LocallyConstant.comap_bijective_of_connectedSpace _

end CommRingCat
