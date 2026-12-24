/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Clutching
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number of complex projective space

A fiberwise nondegenerate two-form $`\sigma` on a manifold has a first Chern number
$`c_1 : \pi_2(M, x) \to \mathbb{Z}` ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom`),
the clutching number of the tangent bundle made complex by any almost complex structure tamed by
$`\sigma`. This file evaluates it for the Fubini–Study form $`\omega_{\mathrm{FS}}` of complex
projective space $`\mathrm{CP}^n`.

Since $`\omega_{\mathrm{FS}}` is compatible with the standard complex structure of $`\mathrm{CP}^n`,
multiplication by $`i` on its tangent spaces
({name}`TauCeti.ComplexProjectiveSpace.compatible_fubiniStudyForm`), its first Chern number is the
clutching number homomorphism of the holomorphic tangent bundle of $`\mathrm{CP}^n`
({forward}`TauCeti.ComplexProjectiveSpace.firstChernHom_fubiniStudyForm_eq_clutchingNumberHom_tangentSpace`).
On the class of the coordinate line {forward_lean}`TauCeti.ComplexProjectiveSpace.lineSquare n` of
$`\mathrm{CP}^{n+1}` that clutching number is $`n + 2`
({name}`TauCeti.ComplexProjectiveSpace.clutchingNumberHom_tangentSpace_lineSquare`), so the first
Chern number of $`\omega_{\mathrm{FS}}` on a line of $`\mathrm{CP}^m` is $`m + 1`
({forward}`TauCeti.ComplexProjectiveSpace.firstChernHom_fubiniStudyForm_apply_mk_lineSquare`). This
is the Chern number of the line class with which the grading of capped Hamiltonian Floer theory on
$`(\mathrm{CP}^m, \omega_{\mathrm{FS}})` changes under recapping, and which gives the quantum
variable of the line class its degree $`2(m + 1)`. For $`m = 1` it is the value $`2` of
{name (scope := "TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Chern")}`TauCeti.OnePoint.firstChernHom_fubiniStudyForm_apply_mk_riemannSphereSquare`
on the Riemann sphere.

The line class generates $`\pi_2(\mathrm{CP}^{n+1}) \cong \mathbb{Z}`, so at every base point $`[v]`
the first Chern number of a class is $`n + 2` times its image under the isomorphism
{forward_lean}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt v` of the Hopf fibration
({forward}`TauCeti.ComplexProjectiveSpace.clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt`).
At $`[e_1]` every class is a power of the line class; at another base point, carrying the class to
$`[e_1]` along a path changes neither its clutching number nor its Fubini–Study area, which is its
degree
({name}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt`).

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.firstChernHom_fubiniStudyForm_eq_clutchingNumberHom_tangentSpace`:
  the first Chern number of the Fubini–Study form is the clutching number homomorphism of the
  holomorphic tangent bundle.
* {forward}`TauCeti.ComplexProjectiveSpace.firstChernHom_fubiniStudyForm_apply_mk_lineSquare`: it
  takes the value $`n + 2` on the class of a line of $`\mathrm{CP}^{n+1}`.
* {forward}`TauCeti.ComplexProjectiveSpace.clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt`,
  {forward}`TauCeti.ComplexProjectiveSpace.firstChernHom_fubiniStudyForm_eq_mul_toAdd_pi2MulEquivInt`:
  at every base point, the first Chern number of a class of $`\pi_2(\mathrm{CP}^{n+1})` is $`n + 2`
  times its degree.

## References

* J. W. Milnor and J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the first Chern class of the tangent bundle of complex projective space).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number by clutching).
-/

public section

open scoped Manifold Topology

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- *The first Chern number of the Fubini–Study form* of $`\mathrm{CP}^n` at any base point is the
clutching number homomorphism of the holomorphic tangent bundle of $`\mathrm{CP}^n`, since the
Fubini–Study form tames the standard complex structure. -/
theorem firstChernHom_fubiniStudyForm_eq_clutchingNumberHom_tangentSpace
    (x : ComplexProjectiveSpace n) :
    (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.firstChernHom x =
      clutchingNumberHom (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ)) x :=
  isSymplectic_fubiniStudyForm.isNondegenerate.firstChernHom_eq_clutchingNumberHom_tangentSpace
    compatible_fubiniStudyForm.tames x

/-- *The first Chern number of $`\mathrm{CP}^m` on a line is $`m + 1`.* The first Chern number of
the Fubini–Study form of $`\mathrm{CP}^{n+1}` takes the value $`n + 2` on the class of the
coordinate line {lean}`lineSquare n`. -/
theorem firstChernHom_fubiniStudyForm_apply_mk_lineSquare :
    (isSymplectic_fubiniStudyForm (n := n + 1)).isNondegenerate.firstChernHom (affineParam 1 0)
      (Additive.ofMul (Quotient.mk _ (lineSquare n))) = n + 2 := by
  rw [firstChernHom_fubiniStudyForm_eq_clutchingNumberHom_tangentSpace,
    clutchingNumberHom_tangentSpace_lineSquare]

/-- *The generator of $`\pi_2(\mathrm{CP}^{n+1})` has first Chern number $`n + 2`* for the
Fubini–Study form: it is the class of the coordinate line
({name}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt_symm_ofAdd_one`). -/
@[simp]
theorem firstChernHom_fubiniStudyForm_apply_pi2MulEquivInt_symm_ofAdd_one :
    (isSymplectic_fubiniStudyForm (n := n + 1)).isNondegenerate.firstChernHom
      (mk (n + 1) (affineUnitVector 1 0))
      (Additive.ofMul ((pi2MulEquivInt (affineUnitVector 1 0) n.add_one_ne_zero).symm
        (Multiplicative.ofAdd 1))) = n + 2 := by
  rw [pi2MulEquivInt_symm_ofAdd_one]
  exact (apply_lineClass n fun y a ↦ isSymplectic_fubiniStudyForm.isNondegenerate.firstChernHom y
    (Additive.ofMul a)).trans firstChernHom_fubiniStudyForm_apply_mk_lineSquare

/-- *The first Chern number of a sphere class of $`\mathrm{CP}^{n+1}` is $`n + 2` times its degree.*
At every base point $`[v]`, for a unit vector {lean}`v` of $`\mathbb{C}^{n+2}`, the clutching number
of the holomorphic tangent bundle of $`\mathrm{CP}^{n+1}` on a class of
$`\pi_2(\mathrm{CP}^{n+1}, [v])` is $`n + 2` times its image in $`\mathbb{Z}` under the isomorphism
{lean}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt v` of the Hopf fibration. -/
theorem clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) (mk (n + 1) v)) :
    clutchingNumberHom (Fin (n + 1) → ℂ) (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ)) (mk (n + 1) v)
        (Additive.ofMul a) =
      (n + 2) * Multiplicative.toAdd (pi2MulEquivInt v n.add_one_ne_zero a) := by
  -- Carry `a` along a path to `[e₁]`, where it is a power `k` of the line class. The transport
  -- changes neither the clutching number nor the Fubini–Study area, which is the degree.
  let γ : Path (mk (n + 1) v) (mk (n + 1) (affineUnitVector 1 0)) := PathConnectedSpace.somePath _ _
  set k := Multiplicative.toAdd
    (pi2MulEquivInt (affineUnitVector 1 0) n.add_one_ne_zero (homotopyGroupTransport γ a))
  have hb : homotopyGroupTransport γ a = lineClass n ^ k := by
    simp [k, ← pi2MulEquivInt_symm_ofAdd_one, ← map_zpow, ← ofAdd_zsmul]
  have hk : Multiplicative.toAdd (pi2MulEquivInt v n.add_one_ne_zero a) = k := by
    have h := sphereIntegral_homotopyGroupTransport (isSmoothForm_fubiniStudyForm (n + 1))
      (mextDeriv_fubiniStudyForm (n + 1)) γ a
    rw [sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt,
      sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt] at h
    exact_mod_cast h.symm
  have hline : clutchingNumberHom (Fin (n + 1) → ℂ) (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))
      (mk (n + 1) (affineUnitVector 1 0)) (Additive.ofMul (lineClass n)) = n + 2 :=
    (apply_lineClass n fun y a ↦ clutchingNumberHom (Fin (n + 1) → ℂ)
      (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ)) y (Additive.ofMul a)).trans
      clutchingNumberHom_tangentSpace_lineSquare
  rw [← clutchingNumberHom_homotopyGroupTransport γ, hb, ofMul_zpow, map_zsmul, hline, hk,
    smul_eq_mul, mul_comm]

/-- *The first Chern number of a sphere class of $`\mathrm{CP}^{n+1}` is $`n + 2` times its degree*,
for the Fubini–Study form: at every base point $`[v]`, its value on a class of
$`\pi_2(\mathrm{CP}^{n+1}, [v])` is $`n + 2` times the image of the class under
{lean}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt v`. -/
theorem firstChernHom_fubiniStudyForm_eq_mul_toAdd_pi2MulEquivInt
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) (mk (n + 1) v)) :
    (isSymplectic_fubiniStudyForm (n := n + 1)).isNondegenerate.firstChernHom (mk (n + 1) v)
        (Additive.ofMul a) =
      (n + 2) * Multiplicative.toAdd (pi2MulEquivInt v n.add_one_ne_zero a) := by
  rw [firstChernHom_fubiniStudyForm_eq_clutchingNumberHom_tangentSpace,
    clutchingNumberHom_tangentSpace_eq_mul_toAdd_pi2MulEquivInt]

end TauCeti.ComplexProjectiveSpace
