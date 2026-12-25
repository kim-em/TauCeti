/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The linear Weyl action on the group algebra of a weight space

The Weyl group of a root pairing acts on the integral group algebra $`\mathbb{Z}[M]` of the weight
space by ring automorphisms through the exponents, $`w \cdot e^x = e^{w x}`. This is Mathlib's
{name}`AddMonoidAlgebra.comapMulSemiringAction` for the linear action of the Weyl group
{name}`RootPairing.weylGroup` on $`M`, which Mathlib leaves a definition; this file registers it
as an instance, so that
{name}`AddMonoidAlgebra.coeff_comapSMul` and {name}`AddMonoidAlgebra.comapSMul_single` compute it
and its fixed points form the subring {name}`FixedPoints.subring`.

## Main definitions

* {forward}`RootPairing.weylGroupMulSemiringAction`: the {name}`MulSemiringAction` instance of
  {name}`RootPairing.weylGroup` on {name}`AddMonoidAlgebra` $`\mathbb{Z}` $`M`.
* {forward}`TauCeti.twistedWeylReindex`: the action twisted by a translation,
  $`f \mapsto e^c \cdot (w \cdot f)`, as a $`\mathbb{Z}`-linear map. With $`c = w\rho - \rho` it is
  the reindexing along the dot action.

## Main results

* {forward}`RootPairing.weylGroup_ofIdx_smul_eq_mapDomainRingEquiv`: the reflection at a root index
  $`i` acts by the domain reindexing along {name}`RootPairing.reflection` $`i` of $`P`, the form
  used by the Demazure operators.
* {forward}`RootPairing.mapDomainRingEquiv_reflection_mapDomain_smul`: over any coefficient
  semiring, reindexing along $`w` and then along the reflection $`s_i` is reindexing along $`s_i w`.
* {forward}`TauCeti.twistedWeylReindex_mul_of_smul_eq`: the twisted reindexing at $`w` is linear
  over the elements fixed by $`w`.
-/

public section

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

namespace RootPairing

/-- The Weyl group acts on $`\mathbb{Z}[M]` by ring automorphisms through the exponents,
$`w \cdot e^x = e^{w x}`: this is Mathlib's {name}`AddMonoidAlgebra.comapMulSemiringAction` for the
linear action of {lean}`P.weylGroup` on {lean}`M`, registered here as the global instance.

Mathlib does not make {name}`AddMonoidAlgebra.comapMulSemiringAction` an instance because a group
that also acts on the coefficients would give a second, coefficientwise action on the group algebra.
A competing coefficientwise instance here would need an action of {lean}`P.weylGroup` on
$`\mathbb{Z}`, which no instance provides. -/
noncomputable instance weylGroupMulSemiringAction :
    MulSemiringAction P.weylGroup (AddMonoidAlgebra ℤ M) :=
  AddMonoidAlgebra.comapMulSemiringAction

/-- The reflection at a root index {lean}`i` (not necessarily simple) acts on $`\mathbb{Z}[M]` by
the domain reindexing along {lean}`P.reflection i`, the form used by the Demazure operators. -/
lemma weylGroup_ofIdx_smul_eq_mapDomainRingEquiv (i : ι) (f : AddMonoidAlgebra ℤ M) :
    weylGroup.ofIdx P i • f =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
  rw [AddMonoidAlgebra.comapSMul_eq_mapDomain, AddMonoidAlgebra.mapDomainRingEquiv_eq_mapDomain]
  refine congrArg (AddMonoidAlgebra.mapDomain · f) (funext fun m ↦ ?_)
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply]

variable {P} in
/-- Reindexing along {lean}`w` and then along $`s_i` is reindexing along $`s_i w`, for the domain
reindexings of a group algebra over any coefficient semiring. -/
@[simp]
theorem mapDomainRingEquiv_reflection_mapDomain_smul {S : Type*} [Semiring S]
    (i : ι) (w : P.weylGroup) (f : AddMonoidAlgebra S M) :
    AddMonoidAlgebra.mapDomainRingEquiv S (P.reflection i).toAddEquiv
        (AddMonoidAlgebra.mapDomain (w • ·) f) =
      AddMonoidAlgebra.mapDomain ((weylGroup.ofIdx P i * w) • ·) f := by
  rw [AddMonoidAlgebra.mapDomainRingEquiv_eq_mapDomain, AddMonoidAlgebra.mapDomain_mapDomain]
  refine congrArg (AddMonoidAlgebra.mapDomain · f) (funext fun m ↦ ?_)
  rw [Function.comp_apply, mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

end RootPairing

namespace TauCeti

/-- The Weyl action $`w \cdot` twisted by the translation $`e^c`,
$`f \mapsto e^c \cdot (w \cdot f)`. With $`c = w\rho - \rho` it is the reindexing of
$`\mathbb{Z}[M]` along the dot action $`w \cdot x = w(x + \rho) - \rho`, under which the alternating
elements transform by the sign. The translation is a parameter so that the same map serves a root
datum, where $`\rho` need not be a weight but $`\rho - w\rho` is. -/
noncomputable def twistedWeylReindex (c : M) (w : P.weylGroup) :
    AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  LinearMap.mulLeft ℤ (AddMonoidAlgebra.single c 1) ∘ₗ
    (AddMonoidAlgebra.comapDomAlgAut ℤ M P.weylGroup w).toLinearMap

/-- The defining formula of {name}`TauCeti.twistedWeylReindex`. -/
lemma twistedWeylReindex_apply (c : M) (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    twistedWeylReindex P c w f = AddMonoidAlgebra.single c 1 * (w • f) := by
  simp [twistedWeylReindex, AddMonoidAlgebra.comapSMul_def]

/-- The coefficient of $`e^c \cdot (w \cdot f)` at {lean}`y` is the coefficient of {lean}`f` at
$`w^{-1} (y - c)`. -/
@[simp]
lemma coeff_twistedWeylReindex (c : M) (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) (y : M) :
    (twistedWeylReindex P c w f).coeff y = f.coeff (w⁻¹ • (y - c)) := by
  rw [twistedWeylReindex_apply, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    AddMonoidAlgebra.coeff_comapSMul, sub_eq_neg_add]

variable {P} in
/-- *The twisted reindexing at {lean}`w` is linear over the elements fixed by {lean}`w`*:
$`e^c \cdot (w \cdot (g f)) = g \cdot e^c \cdot (w \cdot f)` when $`w \cdot g = g`. -/
theorem twistedWeylReindex_mul_of_smul_eq {g : AddMonoidAlgebra ℤ M} {w : P.weylGroup}
    (hg : w • g = g) (c : M) (f : AddMonoidAlgebra ℤ M) :
    twistedWeylReindex P c w (g * f) = g * twistedWeylReindex P c w f := by
  rw [twistedWeylReindex_apply, twistedWeylReindex_apply, smul_mul', hg, mul_left_comm]

end TauCeti
