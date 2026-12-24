/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.Continuous.OneParameter.Smooth
public import TauCeti.Geometry.Lie.Exponential.RealLine
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Derived actions of characters of the real line: checks

Checks for the derived action $`d\pi(X)` of {name}`ContRepresentation.lieDerivative` and its
complex-linear extension {name}`ContRepresentation.lieSmoothVectorsBaseChangeDerivedAction`, for
characters of $`G = (\mathbb{R}, +)` on $`\mathbb{C}` and the generator $`X = d/dt`
({name}`TauCeti.realLineExpGenerator`).

* For $`\pi(t)v = e^tv` the operators $`\pi(t)` are unbounded in $`t`, but every vector is smooth
  and $`d\pi(X) = 1`.
* For the character $`\pi(t)v = e^{it}v`, the real generator acts by $`d\pi(X) = i`, while the
  complexified element $`i \otimes X` of $`\operatorname{Lie}(G) \otimes \mathbb{C}` acts by
  $`d\pi(i \otimes X) = i \cdot d\pi(X) = -1`. So the complex-linear extension is not a second real
  generator.

## Main declarations

* {forward}`TauCeti.OneParameterSmoothChecks.lieDerivative_expRep`: $`d\pi(X) v = v` for
  $`\pi(t)v = e^tv`.
* {forward}`TauCeti.OneParameterSmoothChecks.charRep`: the character $`\pi(t)v = e^{it}v` of
  $`\mathbb{R}` on $`\mathbb{C}`.
* {forward}`TauCeti.OneParameterSmoothChecks.lieDerivative_charRep`: $`d\pi(X) v = i v` for it.
* {forward}`TauCeti.OneParameterSmoothChecks.coe_lieSmoothVectorsBaseChangeDerivedAction_I_tmul_charRep`:
  $`d\pi(i \otimes X) v = -v` for it.

## References

* J. Bernstein and B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, Israel J.
  Math. 199 (2014), §2.
-/

public noncomputable section

open ContRepresentation TauCeti
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.OneParameterSmoothChecks

/-! ### $`\pi(t)v = e^tv` -/

/-- *$`d\pi(X) = 1` for $`\pi(t)v = e^tv`.* The derivative of $`t \mapsto e^tv` at $`0` is
{lean}`v`.
-/
theorem lieDerivative_expRep (v : ℂ) : lieDerivative expRep realLineExpGenerator v = v := by
  rw [lieDerivative_def]
  simp only [lieExp_smul_realLineExpGenerator, expRep_apply, toAdd_ofAdd]
  have h := ((Real.hasDerivAt_exp 0).ofReal_comp).mul_const v
  simpa only [Real.exp_zero, Complex.ofReal_one, one_mul] using h.deriv

/-- $`d\pi(X) = 1` on the smooth vectors of $`\pi(t)v = e^tv`, all of $`\mathbb{C}`. -/
theorem lieSmoothVectorsDerivative_expRep :
    lieSmoothVectorsDerivative 𝓘(ℝ) expRep realLineExpGenerator = 1 :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [coe_lieSmoothVectorsDerivative_apply, lieDerivative_expRep, one_apply_eq_self]

/-! ### The character $`\pi(t)v = e^{it}v` -/

/-- The character $`\pi(t)v = e^{it}v` of $`(\mathbb{R}, +)` on $`\mathbb{C}`. -/
def charRep : ContRepresentation ℂ (Multiplicative ℝ) ℂ :=
  .ofMonoidHom
    { toFun g := algebraMap ℂ (ℂ →L[ℂ] ℂ) (Complex.exp (g.toAdd * Complex.I))
      map_one' := by simp
      map_mul' g h := by
        rw [toAdd_mul, Complex.ofReal_add, add_mul, Complex.exp_add, map_mul] }

/-- The character $`\pi(t)v = e^{it}v` multiplies by $`e^{it}`. -/
theorem charRep_apply (g : Multiplicative ℝ) (v : ℂ) :
    charRep g v = Complex.exp (g.toAdd * Complex.I) * v :=
  (rfl)

/-- The derivative of $`t \mapsto e^{it}v` is $`i e^{it}v`. -/
private theorem hasDerivAt_charRep_orbit (v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I) * v)
      (Complex.exp (t * Complex.I) * Complex.I * v) t := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp.mul_const v
  simpa only [Function.comp_def, id_eq, Complex.ofReal_one, one_mul] using h

/-- Every vector is Lie-smooth for the character $`\pi(t)v = e^{it}v`. -/
theorem isLieSmoothVector_charRep (v : ℂ) : IsLieSmoothVector 𝓘(ℝ) charRep v := by
  rw [isLieSmoothVector_iff_contDiff]
  simp only [charRep_apply, toAdd_ofAdd]
  exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).mul contDiff_const

/-- *The real generator acts by $`i`* on the character $`\pi(t)v = e^{it}v`. -/
theorem lieDerivative_charRep (v : ℂ) :
    lieDerivative charRep realLineExpGenerator v = Complex.I * v := by
  rw [lieDerivative_def]
  simp only [lieExp_smul_realLineExpGenerator, charRep_apply, toAdd_ofAdd]
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
    (hasDerivAt_charRep_orbit v 0).deriv

/-- *The complexified element $`i \otimes X` acts by $`-1`* on the character $`\pi(t)v = e^{it}v`:
$`d\pi(i \otimes X) = i \cdot d\pi(X) = i \cdot i = -1`. -/
theorem coe_lieSmoothVectorsBaseChangeDerivedAction_I_tmul_charRep
    (v : lieSmoothVectors 𝓘(ℝ) charRep) :
    (lieSmoothVectorsBaseChangeDerivedAction 𝓘(ℝ) charRep
      (Complex.I ⊗ₜ[ℝ] realLineExpGenerator) v : ℂ) = -v := by
  rw [lieSmoothVectorsBaseChangeDerivedAction_tmul, LinearMap.smul_apply, Submodule.coe_smul,
    coe_lieSmoothVectorsDerivative_apply, lieDerivative_charRep]
  simp [smul_eq_mul, ← mul_assoc]

end TauCeti.OneParameterSmoothChecks
