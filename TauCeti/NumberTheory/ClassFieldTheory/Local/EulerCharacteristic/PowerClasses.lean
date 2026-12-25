/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.LatticeDefect
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Power classes as reductions of the multiplicative group

The unit calculation used in the local Euler characteristic is phrased in terms of the additive
reduction $`L^\times / nL^\times`, while Kummer theory is phrased in terms of the multiplicative
quotient $`L^x / (L^x)^n`. The two quotients are identified $`\operatorname{Gal}(L/K)`-equivariantly
by {name}`TauCeti.quotSMulTopUnitsPowerClassRepresentationEquiv` (built on the group-level
{name}`TauCeti.quotSMulTopPowerClassEquiv`), and this file transports the reduction-class
calculation along that identification. It is the bridge through which the power-class
Grothendieck-group calculation enters equivariant Kummer theory.

## Main results

* {forward}`TauCeti.exactK0_powerClassRepresentation_of_isUnit` and
  {forward}`TauCeti.exactK0_powerClassRepresentation_eq_add_finrank_smul`: the class of the
  power-class representation of a finite extension of local fields in
  $`G_0(\mathbb{F}_{\mathcal{l}}[\operatorname{Gal}(L/K)])` is $`1 + [\mu_{\mathcal{l}}(L)]`, plus
  $`[K : \mathbb{Q}_p] [\mathbb{F}_p[\operatorname{Gal}(L/K)]]` when $`\mathcal{l} = p`.
-/

public noncomputable section

open ValuativeRel
open scoped MonoidAlgebra

namespace TauCeti

/-! ### The class of the power-class representation -/

section LocalField

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  (ℓ : ℕ) [Fact ℓ.Prime]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension K L] [Module.Finite K L] in
/-- The class of the power-class representation is the reduction class of
$`L^\times / \ell L^\times`. -/
private theorem exactK0_powerClassRepresentation_eq_reductionK0 [NeZero (ℓ : L)] :
    haveI : Module.Finite (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    ExactK0.of (FGModuleCat.of (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule) =
      reductionK0 (ZMod ℓ)
        ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).quotSMulTop ℓ) := by
  have : Module.Finite (ZMod ℓ)[Gal(L/K)]
      (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
  have : Module.Finite (ZMod ℓ) (TensorProduct ℤ (ZMod ℓ) (Additive (powerClassQuotient Lˣ ℓ))) :=
    Module.Finite.equiv
      ((powerClassRepresentation (K := K) (L := L) ℓ).baseChangeRestrictScalarsIntEquiv
        ).toLinearEquiv.symm
  rw [← reductionK0_restrictScalars]
  exact (reductionK0_congr (ZMod ℓ) (quotSMulTopUnitsPowerClassRepresentationEquiv ℓ)).symm

/-- *The class of $`L^x / (L^x)^{\mathcal{l}}` away from the residue characteristic*: if {lean}`ℓ`
is a unit of $`\mathcal{O}[L]`, the power-class representation of $`\operatorname{Gal}(L/K)` has
class $`1 + [\mu_{\mathcal{l}}(L)]` in $`G_0(\mathbb{F}_{\mathcal{l}}[\operatorname{Gal}(L/K)])`,
where $`\mu_{\mathcal{l}}(L)` is the {lean}`ℓ`-torsion of $`L^x`. -/
theorem exactK0_powerClassRepresentation_of_isUnit (hℓ : IsUnit (ℓ : 𝒪[L])) :
    haveI : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
    haveI : Module.Finite (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    ExactK0.of (FGModuleCat.of (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule) =
      1 + reductionK0 (ZMod ℓ)
        ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy ℓ) := by
  have : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
  rw [exactK0_powerClassRepresentation_eq_reductionK0,
    reductionK0_quotSMulTop_units_of_isUnit K L (ZMod ℓ) ℓ hℓ]

/-- *The class of $`L^x / (L^x)^p` at the residue characteristic*: for $`L/K` a finite Galois
extension of finite extensions of $`\mathbb{Q}_p`, the power-class representation of
$`\operatorname{Gal}(L/K)` has class
$`1 + [\mu_p(L)] + [K : \mathbb{Q}_p] [\mathbb{F}_p[\operatorname{Gal}(L/K)]]` in
$`G_0(\mathbb{F}_p[\operatorname{Gal}(L/K)])`. -/
theorem exactK0_powerClassRepresentation_eq_add_finrank_smul [FinitePadicExtension L ℓ]
    [FinitePadicExtension K ℓ] [IsGalois K L] :
    haveI : CharZero L := FinitePadicExtension.charZero L ℓ
    haveI : NeZero (ℓ : L) := ⟨Nat.cast_ne_zero.2 (NeZero.ne ℓ)⟩
    haveI : Module.Finite (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    ExactK0.of (FGModuleCat.of (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule) =
      1 + reductionK0 (ZMod ℓ)
          ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy ℓ) +
        Module.finrank ℚ_[ℓ] K • permK0 (ZMod ℓ) (L ≃ₐ[K] L) (L ≃ₐ[K] L) := by
  have : CharZero L := FinitePadicExtension.charZero L ℓ
  have : NeZero (ℓ : L) := ⟨Nat.cast_ne_zero.2 (NeZero.ne ℓ)⟩
  rw [exactK0_powerClassRepresentation_eq_reductionK0,
    reductionK0_quotSMulTop_units_eq_add_finrank_smul K L (ZMod ℓ) ℓ]

end LocalField

end TauCeti
