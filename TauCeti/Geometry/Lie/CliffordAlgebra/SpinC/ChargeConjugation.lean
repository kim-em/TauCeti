/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.HalfSpin
import scripts.DocRoles

set_option doc.verso true

/-!
# The charge-conjugate half-spin representation of the Spinᶜ quotient

Charge conjugation of $`\operatorname{Spin}^c(4)` is the smooth involutive automorphism
$`\chi : [s, z] \mapsto [s, z^{-1}]` ({name}`CliffordAlgebra.spinCGroup.chargeConj`, smooth by
{name}`CliffordAlgebra.spinCGroup.contMDiff_realChargeConj`). The charge conjugate of a
$`\operatorname{Spin}^c` structure with principal bundle $`P` has the spinors associated with $`P`
through the half-spin representation composed with $`\chi`. This file sets up that representation as
a model fibre and the charge conjugation of spinors into it.

* {forward}`Orientation.SpinCConjHalfSpinor` applied to o, hQ, b, ρ and ε is the
  $`\varepsilon`-eigenspace of the chirality element on the Clifford module $`W`, as for
  {name}`Orientation.SpinCHalfSpinor`, with $`\operatorname{Spin}^c(4)` acting by
  $`g \cdot \psi = \rho(\chi g) \psi` ({forward}`Orientation.SpinCConjHalfSpinor.linearEquiv_smul`).
  The action is smooth. The central circle acts on it with weight $`-1`,
  $`[1, z] \cdot \psi = z^{-1} \psi` ({forward}`Orientation.SpinCConjHalfSpinor.ofCircle_smul`), so
  the derivative $`\zeta_t` of the central circle at the identity acts by $`-t i`
  ({forward}`Orientation.SpinCConjHalfSpinor.fundamentalLinearMap_realCentralLift`), the opposite of
  its action $`t i` on {name}`Orientation.SpinCHalfSpinor`.
* For a conjugate-linear map $`j : W \to W'` of Clifford modules commuting with Clifford
  multiplication, $`j(c(v) w) = c(v) (j(w))`, such as the quaternionic structure of the spinors,
  $`j` maps the $`\varepsilon`-eigenspace of $`W` to the
  $`\operatorname{conj}(\varepsilon)`-eigenspace of $`W'`. This restriction
  ({forward}`Orientation.SpinCHalfSpinor.chargeConjCLM`) is real-linear and conjugate-linear over
  $`\mathbb{C}` ({forward}`Orientation.SpinCHalfSpinor.chargeConjCLM_smul_complex`), and it
  intertwines the half-spin representation with the charge-conjugate one,
  $`j (g \cdot \psi) = g \cdot j \psi` ({forward}`Orientation.SpinCHalfSpinor.chargeConjCLM_smul`):
  at $`g = [s, z]` both sides are $`z^{-1} \rho'(s) (j \psi)`, since
  $`j(z(w)) = \operatorname{conj}(z, j(w))` and $`\operatorname{conj}(z) = z^{-1}` on the circle
  ({name}`CliffordAlgebra.map_coe_spinCGroupHalfSpinRep_apply`).

So $`j` descends to a real-linear map of associated bundles, from the spinor bundle of a principal
$`\operatorname{Spin}^c(4)`-bundle to the bundle associated with it through the charge-conjugate
representation. That map, and its compatibility with induced connections and gauge transformations,
are in {module -checked}`TauCeti.Geometry.Manifold.VectorBundle.SpinC.ChargeConjugation`.

## Main definitions

* {forward}`Orientation.SpinCConjHalfSpinor`: the charge-conjugate half-spin representation.
* {forward}`Orientation.SpinCHalfSpinor.chargeConjCLM`: charge conjugation of half-spinors by $`j`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §6.8.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Appendix D.
-/

public section

noncomputable section

namespace Orientation

open Module Module.End Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
open scoped Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) (ε : ℂ)

local notation "S" => eigenspace (ρ (chirality Q o)) ε

/-- The {lean}`ε`-eigenspace of the chirality element on the Clifford module {lean}`W`, on which
$`\operatorname{Spin}^c(4)` acts by the half-spin representation composed with charge conjugation
$`\chi [s, z] = [s, z^{-1}]` ({name}`CliffordAlgebra.spinCGroup.chargeConj`):
$`g \cdot \psi = \rho(\chi g) \psi`. It is the model fibre of the spinor bundle $`W^{\varepsilon}`
of the charge conjugate of a $`\operatorname{Spin}^c` structure, read on the principal bundle of the
structure itself. -/
def SpinCConjHalfSpinor (_o : Orientation ℝ V (Fin 4)) (_hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (_b : OrthonormalBasis (Fin 4) ℝ V) (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) (ε : ℂ) :
    Type _ :=
  eigenspace (ρ (chirality Q _o)) ε

namespace SpinCConjHalfSpinor

instance : NormedAddCommGroup (SpinCConjHalfSpinor o hQ b ρ ε) :=
  inferInstanceAs (NormedAddCommGroup S)

instance : NormedSpace ℂ (SpinCConjHalfSpinor o hQ b ρ ε) :=
  inferInstanceAs (NormedSpace ℂ S)

instance : FiniteDimensional ℂ (SpinCConjHalfSpinor o hQ b ρ ε) :=
  inferInstanceAs (FiniteDimensional ℂ S)

/-- The charge-conjugate half-spinor model is the {lean}`ε`-eigenspace of the chirality element. -/
def linearEquiv : SpinCConjHalfSpinor o hQ b ρ ε ≃ₗ[ℂ] S :=
  LinearEquiv.refl ℂ _

omit [FiniteDimensional ℂ W] in
/-- The identification of the charge-conjugate half-spinor model with the chirality eigenspace of
{lean}`W` preserves norms. -/
@[simp]
theorem norm_linearEquiv (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    ‖(linearEquiv o hQ b ρ ε ψ : W)‖ = ‖ψ‖ :=
  (rfl)

/-- $`\operatorname{Spin}^c(4)` acts on the charge-conjugate half-spinor model by the half-spin
representation composed with charge conjugation. -/
instance : DistribMulAction SpinC (SpinCConjHalfSpinor o hQ b ρ ε) :=
  letI : DistribMulAction SpinC S := DistribMulAction.compHom S
    ((realSpinCHalfSpinSmoothHom o hQ b ρ ε).toMonoidHom.comp
      (spinCGroup.chargeConj (realCliffordForm 4 0) hpos).toMonoidHom)
  inferInstanceAs (DistribMulAction SpinC S)

/-- Under the identification with the chirality eigenspace, {lean}`g` acts on the charge-conjugate
model by the half-spin representation of $`\chi g`, $`\chi [s, z] = [s, z^{-1}]`. -/
@[simp]
theorem linearEquiv_smul (g : SpinC) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    linearEquiv o hQ b ρ ε (g • ψ) =
      realSpinCHalfSpinSmoothHom o hQ b ρ ε (spinCGroup.chargeConj (realCliffordForm 4 0) hpos g)
        (linearEquiv o hQ b ρ ε ψ) :=
  (rfl)

/-- The action of $`\operatorname{Spin}^c(4)` on the charge-conjugate model, transported from the
chirality eigenspace. -/
theorem smul_def (g : SpinC) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    g • ψ = (linearEquiv o hQ b ρ ε).symm
      (realSpinCHalfSpinSmoothHom o hQ b ρ ε (spinCGroup.chargeConj (realCliffordForm 4 0) hpos g)
        (linearEquiv o hQ b ρ ε ψ)) := by
  rw [LinearEquiv.eq_symm_apply, linearEquiv_smul]

/-- *The central circle acts on charge-conjugate half-spinors with weight $`-1`*,
$`[1, z] \cdot \psi = z^{-1} \psi`, since $`\chi [1, z] = [1, z^{-1}]`. -/
@[simp]
theorem ofCircle_smul (z : Circle) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    spinCGroup.ofCircle _ hpos z • ψ = (z : ℂ)⁻¹ • ψ :=
  (linearEquiv o hQ b ρ ε).injective <| by
    rw [linearEquiv_smul, spinCGroup.chargeConj_ofCircle, realSpinCHalfSpinSmoothHom_ofCircle,
      Circle.coe_inv, map_smul]
    simp

instance : SMulCommClass SpinC ℂ (SpinCConjHalfSpinor o hQ b ρ ε) where
  smul_comm g c ψ := (linearEquiv o hQ b ρ ε).injective <| by
    simp only [linearEquiv_smul, map_smul]

instance : SMulCommClass SpinC ℝ (SpinCConjHalfSpinor o hQ b ρ ε) where
  smul_comm g c ψ := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

/-- The charge-conjugate half-spin action is smooth, since charge conjugation of
$`\operatorname{Spin}^c(4)` and the half-spin representation are. -/
instance : ContMDiffSMul I 𝓘(ℝ, SpinCConjHalfSpinor o hQ b ρ ε) ∞ SpinC
    (SpinCConjHalfSpinor o hQ b ρ ε) where
  contMDiff_smul := by
    let e : SpinCConjHalfSpinor o hQ b ρ ε ≃L[ℝ] S :=
      ((linearEquiv o hQ b ρ ε).toContinuousLinearEquiv).restrictScalars ℝ
    have he : ContMDiff (ModelWithCorners.prod I 𝓘(ℝ, SpinCConjHalfSpinor o hQ b ρ ε))
        (ModelWithCorners.prod I 𝓘(ℝ, S)) ∞
        (fun p : SpinC × SpinCConjHalfSpinor o hQ b ρ ε ↦
          (spinCGroup.chargeConj (realCliffordForm 4 0) hpos p.1, e p.2)) :=
      ((spinCGroup.contMDiff_realChargeConj 4 hpos).comp contMDiff_fst).prodMk
        (e.contDiff.contMDiff.comp contMDiff_snd)
    simp only [smul_def]
    exact e.symm.contDiff.contMDiff.comp
      ((contMDiff_realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε).comp he)

instance : ContinuousSMul SpinC (SpinCConjHalfSpinor o hQ b ρ ε) :=
  ContMDiffSMul.continuousSMul («I» := I) (I' := 𝓘(ℝ, SpinCConjHalfSpinor o hQ b ρ ε)) ∞

/-- *The central lift acts on charge-conjugate half-spinors by $`-t i`*: the central circle acts
with weight $`-1`. -/
@[simp]
theorem fundamentalLinearMap_realCentralLift (t : ℝ) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    TauCeti.fundamentalLinearMap I SpinC (SpinCConjHalfSpinor o hQ b ρ ε)
      (spinCGroup.realCentralLift 4 hpos t) ψ = (-((t : ℂ) * Complex.I)) • ψ := by
  rw [spinCGroup.fundamentalLinearMap_realCentralLift 4 hpos (-1)
      (fun z ψ ↦ by rw [ofCircle_smul, zpow_neg_one]) t ψ]
  congr 1
  push_cast
  ring

end SpinCConjHalfSpinor

/-! ### Charge conjugation of half-spinors -/

namespace SpinCHalfSpinor

variable {o hQ b ρ ε}
variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'} {ε' : ℂ} (j : W →ₛₗ[starRingEnd ℂ] W')
  (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε')

/-- *Charge conjugation of half-spinors*: a conjugate-linear map $`j : W \to W'` of Clifford modules
commuting with Clifford multiplication restricts to a real-linear map from the half-spinor model
$`W^{\varepsilon}` to the charge-conjugate half-spinor model $`W'^{\varepsilon'}`,
$`\varepsilon' = \operatorname{conj}(\varepsilon)`. It is {lean}`j` on the underlying vectors
({forward}`Orientation.SpinCHalfSpinor.coe_linearEquiv_chargeConjCLM`). -/
def chargeConjCLM : SpinCHalfSpinor o hQ b ρ ε →L[ℝ] SpinCConjHalfSpinor o hQ b ρ' ε' :=
  LinearMap.toContinuousLinearMap
    { toFun ψ := (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε').symm
        ⟨j (linearEquiv o hQ b ρ ε ψ), hε ▸
          map_mem_eigenspace_chirality (fun r ↦ Complex.conj_ofReal r) hj
            (linearEquiv o hQ b ρ ε ψ).property⟩
      map_add' ψ φ := by
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp)
      map_smul' c ψ := by
        -- A real scalar is a complex one, which `j` fixes since it is real.
        refine (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε').injective <| Subtype.ext ?_
        simp [map_smulₛₗ, ← Complex.coe_smul] }

omit [FiniteDimensional ℂ W'] in
/-- Charge conjugation of half-spinors is {lean}`j` on the underlying vectors of the Clifford
modules. -/
@[simp]
theorem coe_linearEquiv_chargeConjCLM (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε' (chargeConjCLM j hj hε ψ) : W') =
      j (linearEquiv o hQ b ρ ε ψ) :=
  (rfl)

omit [FiniteDimensional ℂ W'] in
/-- *Charge conjugation of half-spinors is conjugate-linear*:
$`j(c(\psi)) = \operatorname{conj}(c, j(\psi))`. -/
@[simp]
theorem chargeConjCLM_smul_complex (c : ℂ) (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    chargeConjCLM j hj hε (c • ψ) = starRingEnd ℂ c • chargeConjCLM j hj hε ψ :=
  (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε').injective <| Subtype.ext <| by
    simp [map_smulₛₗ]

/-- *Charge conjugation of half-spinors intertwines the half-spin representation with its charge
conjugate*: $`j (g \cdot \psi) = g \cdot j \psi`, where {lean}`g` acts on the target through charge
conjugation of $`\operatorname{Spin}^c(4)`, $`g \cdot j \psi = \rho'(\chi g) (j \psi)`. At
$`g = [s, z]` both sides are $`z^{-1} \rho'(s) (j \psi)`. -/
@[simp]
theorem chargeConjCLM_smul (g : SpinC) (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    chargeConjCLM j hj hε (g • ψ) = g • chargeConjCLM j hj hε ψ := by
  apply (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε').injective
  apply Subtype.ext
  rw [SpinCConjHalfSpinor.linearEquiv_smul, coe_linearEquiv_chargeConjCLM, linearEquiv_smul,
    realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε (b.ne_zero_of_neg_norm_sq hQ),
    realSpinCHalfSpinSmoothHom_apply o hQ b ρ' ε' (b.ne_zero_of_neg_norm_sq hQ),
    OrthonormalBasis.realSpinCGroupHom_chargeConj]
  exact map_coe_spinCGroupHalfSpinRep_apply o ρ ε (b.ne_zero_of_neg_norm_sq hQ) hj _
    (ψ' := SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε' (chargeConjCLM j hj hε ψ)) rfl

end SpinCHalfSpinor

end Orientation
