/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.TateTwist
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{Z}_{\mathcal{l}}(1)` as the Tate module of roots of unity

Let $`F` be a field and $`\mathcal{l}` a prime. Tau Ceti's
$`\operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` is the inverse limit of the groups
$`\mu_{\ell^n}(F^{\mathrm{alg}})` of roots of unity, with its inverse-limit topology, and $`G_F`
acts on it componentwise ({name}`TauCeti.PadicTateTwist.galoisRepresentation`), jointly
continuously. This file packages this action as a continuous representation
$`\operatorname{padicTateTwist}(\ell, F)` of $`G_F` over $`\mathbb{Z}_{\mathcal{l}}`, and compares
it with the line $`\operatorname{cyclotomicLine}(\ell, F) = \mathbb{Z}_\ell(\chi_\ell)`.

Since $`G_F` acts on $`\operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` by multiplication by
the cyclotomic character, every $`\mathbb{Z}_{\mathcal{l}}`-linear equivalence
$`\mathbb{Z}_\ell \simeq \operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` is
$`G_F`-equivariant. It is also a homeomorphism, as a finitely generated Hausdorff topological module
over the compact ring $`\mathbb{Z}_{\mathcal{l}}` carries the module topology
({name}`TauCeti.isModuleTopology_of_finite_of_compactSpace`), so it is an isomorphism of continuous
representations ({name}`TauCeti.ContinuousRep.Iso.ofEquiv`)
({forward}`TauCeti.ContinuousRep.cyclotomicLineIsoPadicTateTwist`). Such an equivalence is the
choice of a compatible system of primitive $`\mathcal{l}^n`-th roots of unity, the levels of the
generator. When $`\mathcal{l} \ne \operatorname{char} F` such equivalences exist, so
$`\mathbb{Z}_\ell(1) \cong \operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})`
({forward}`TauCeti.ContinuousRep.nonempty_iso_cyclotomicLine_padicTateTwist`).

The hypothesis $`\mathcal{l} \ne \operatorname{char} F` is needed: in characteristic $`\mathcal{l}`
there are no nontrivial $`\mathcal{l}`-th roots of unity, so
$`\operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}}) = 0`
({name}`TauCeti.PadicTateTwist.subsingleton_of_expChar`), while $`\mathbb{Z}_{\mathcal{l}}(1)` is a
nonzero line.

## Main definitions

* $`\operatorname{padicTateTwist}(\ell, F)`:
  $`\operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` as a continuous representation of $`G_F`
  over $`\mathbb{Z}_{\mathcal{l}}`.
* {forward}`TauCeti.ContinuousRep.cyclotomicLineIsoPadicTateTwist` applied to $`e`: the isomorphism
  $`\mathbb{Z}_\ell(1) \cong \operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` given by a
  $`\mathbb{Z}_{\mathcal{l}}`-linear equivalence $`e`.

## Main results

* {forward}`TauCeti.ContinuousRep.padicTateTwist_apply`: $`G_F` acts by $`\chi_{\mathcal{l}}`.
* {forward}`TauCeti.ContinuousRep.nonempty_iso_cyclotomicLine_padicTateTwist`: for
  $`\mathcal{l} \ne \operatorname{char} F`,
  $`\mathbb{Z}_\ell(1) \cong \operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` as continuous
  representations.

## References

* H. Darmon, F. Diamond, R. Taylor, _Fermat's Last Theorem_, revised version (2007) of Current
  Developments in Mathematics 1995, §2.1, p. 50.
-/

public section

noncomputable section

namespace TauCeti

variable (ℓ : ℕ) [Fact ℓ.Prime] (F : Type*) [Field F]

namespace ContinuousRep

/-- *$`\mathbb{Z}_{\mathcal{l}}(1)` as roots of unity*: the {lean}`ℓ`-adic Tate module
$`\operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` of the roots of unity of
$`F^{\mathrm{alg}}`, with the componentwise action of $`G_F`, as a continuous representation over
$`\mathbb{Z}_{\mathcal{l}}`. -/
def padicTateTwist :
    ContinuousRep (Field.absoluteGaloisGroup F) ℤ_[ℓ] (PadicTateTwist ℓ (AlgebraicClosure F)) where
  toRepresentation := PadicTateTwist.galoisRepresentation (F := F)
  continuous_action := PadicTateTwist.continuous_galoisRepresentation

/-- The underlying representation of {lean}`padicTateTwist ℓ F` is the componentwise action
{name}`PadicTateTwist.galoisRepresentation`. -/
theorem toRepresentation_padicTateTwist :
    (padicTateTwist ℓ F).toRepresentation = PadicTateTwist.galoisRepresentation (F := F) :=
  (rfl)

/-- *$`G_F` acts on $`\operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})` by the cyclotomic
character.* -/
@[simp]
theorem padicTateTwist_apply (σ : Field.absoluteGaloisGroup F)
    (x : PadicTateTwist ℓ (AlgebraicClosure F)) :
    padicTateTwist ℓ F σ x = (localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]) • x := by
  rw [← coe_toRepresentation, toRepresentation_padicTateTwist, localCyclotomicCharacter_apply]
  exact PadicTateTwist.galoisRepresentation_apply_eq_smul σ x

variable {ℓ F}

/-- *$`\mathbb{Z}_\ell(1) \cong \operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})`* through a
$`\mathbb{Z}_{\mathcal{l}}`-linear equivalence {lean}`e`, that is, through the compatible system of
primitive $`\mathcal{l}^n`-th roots of unity given by the levels of {lean}`e 1`. Every such
{lean}`e` is equivariant, both sides being acted on by $`\chi_{\mathcal{l}}`, and it is a
homeomorphism. -/
def cyclotomicLineIsoPadicTateTwist (e : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] PadicTateTwist ℓ (AlgebraicClosure F)) :
    Iso (cyclotomicLine ℓ F) (padicTateTwist ℓ F) :=
  have : Module.Finite ℤ_[ℓ] (PadicTateTwist ℓ (AlgebraicClosure F)) := .equiv e
  have := isModuleTopology_of_finite_of_compactSpace (R := ℤ_[ℓ])
    (M := PadicTateTwist ℓ (AlgebraicClosure F))
  Iso.ofEquiv (.mk e fun σ ↦ LinearMap.ext fun a ↦ by simp [← smul_eq_mul])

@[simp]
theorem cyclotomicLineIsoPadicTateTwist_apply
    (e : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] PadicTateTwist ℓ (AlgebraicClosure F)) (a : ℤ_[ℓ]) :
    cyclotomicLineIsoPadicTateTwist e a = e a := by
  simp [cyclotomicLineIsoPadicTateTwist]

@[simp]
theorem cyclotomicLineIsoPadicTateTwist_symm_apply
    (e : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] PadicTateTwist ℓ (AlgebraicClosure F))
    (x : PadicTateTwist ℓ (AlgebraicClosure F)) :
    (cyclotomicLineIsoPadicTateTwist e).symm x = e.symm x :=
  (cyclotomicLineIsoPadicTateTwist e).injective <| by simp

variable (ℓ F) in
/-- *$`\mathbb{Z}_\ell(1) \cong \operatorname{PadicTateTwist}(\ell, F^{\mathrm{alg}})`* as
continuous representations of $`G_F` over $`\mathbb{Z}_{\mathcal{l}}`, when
$`\mathcal{l} \ne \operatorname{char} F`. -/
theorem nonempty_iso_cyclotomicLine_padicTateTwist [NeZero (ℓ : F)] :
    Nonempty (Iso (cyclotomicLine ℓ F) (padicTateTwist ℓ F)) :=
  ⟨cyclotomicLineIsoPadicTateTwist (PadicTateTwist.nonempty_linearEquiv ℓ _).some.symm⟩

end ContinuousRep

end TauCeti
