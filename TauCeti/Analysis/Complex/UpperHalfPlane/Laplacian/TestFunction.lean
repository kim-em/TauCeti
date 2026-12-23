/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic Laplacian of test functions on the upper half-plane

A test function $`\varphi \in \mathcal{D}(\mathbb{H}, \mathbb{C})`, a smooth function on
$`\mathbb{C}` with compact support in the upper half-plane, restricts to a compactly supported
continuous function on $`\mathbb{H}`, and so does its hyperbolic Laplacian
$`\Delta \varphi = -y^2 (\partial_x^2 + \partial_y^2) \varphi`. This file packages both as linear
maps $`\mathcal{D}(\mathbb{H}, \mathbb{C}) \to C_c(\mathbb{H}, \mathbb{C})`.

## Main declarations

* {forward}`TauCeti.UpperHalfPlane.restrictTestFunction`: a test function on $`\mathbb{H}` as a
  compactly supported continuous function on $`\mathbb{H}`.
* {forward}`TauCeti.UpperHalfPlane.hyperbolicLaplacianTestFunction`: the hyperbolic Laplacian of a
  test function, as a compactly supported continuous function on $`\mathbb{H}`.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §1.2.
-/

public section

noncomputable section

open Set
open UpperHalfPlane hiding I
open scoped Distributions CompactlySupported

namespace TauCeti.UpperHalfPlane

variable {n : ℕ∞}

/-- *A test function on $`\mathbb{H}` as a compactly supported continuous function on
$`\mathbb{H}`*: the restriction $`z \mapsto \varphi z` of a test function
$`\varphi \in \mathcal{D}^n(\mathbb{H}, \mathbb{C})`, whose support is a compact subset of the upper
half-plane. It is {name}`TestFunction.toCompactlySupportedContinuousMap` read on $`\mathbb{H}`
through {name}`TauCeti.homeomorphUpperHalfPlaneOpens`. -/
def restrictTestFunction : 𝓓^{n}(upperHalfPlaneOpens, ℂ) →ₗ[ℂ] C_c(ℍ, ℂ) where
  toFun φ := φ.toCompactlySupportedContinuousMap.comp homeomorphUpperHalfPlaneOpens.toCocompactMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- {name}`TauCeti.UpperHalfPlane.restrictTestFunction` is the restriction to
{name}`TauCeti.upperHalfPlaneOpens` given by {name}`TestFunction.toCompactlySupportedContinuousMap`,
transported to $`\mathbb{H}` along {name}`TauCeti.homeomorphUpperHalfPlaneOpens`. -/
theorem restrictTestFunction_eq_comp (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) :
    restrictTestFunction φ =
      φ.toCompactlySupportedContinuousMap.comp homeomorphUpperHalfPlaneOpens.toCocompactMap :=
  (rfl)

@[simp]
theorem restrictTestFunction_apply (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) (z : ℍ) :
    restrictTestFunction φ z = φ z := by
  simp [restrictTestFunction_eq_comp]

/-- The restriction of a test function of class $`C^n` on $`\mathbb{H}` is of class $`C^n` on
$`\mathbb{H}`: read through {name}`ofComplex`, it is the test function itself on the upper
half-plane. -/
theorem contDiffOn_restrictTestFunction_comp_ofComplex (φ : 𝓓^{n}(upperHalfPlaneOpens, ℂ)) :
    ContDiffOn ℝ n (restrictTestFunction φ ∘ ofComplex) upperHalfPlaneSet :=
  φ.contDiff.contDiffOn.congr fun w hw ↦ by
    simp [ofComplex_apply_of_im_pos (show 0 < w.im from hw)]

/-- The restriction of a smooth test function on $`\mathbb{H}` is of class $`C^2` on $`\mathbb{H}`.
-/
theorem contDiffOn_two_restrictTestFunction_comp_ofComplex
    (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ContDiffOn ℝ 2 (restrictTestFunction φ ∘ ofComplex) upperHalfPlaneSet :=
  (contDiffOn_restrictTestFunction_comp_ofComplex φ).of_le (by simp)

/-- *The hyperbolic Laplacian of a test function on $`\mathbb{H}`*, as a compactly supported
continuous function on $`\mathbb{H}`: $`\Delta \varphi = -y^2 (\partial_x^2 + \partial_y^2) \varphi`
for a smooth $`\varphi` with compact support in $`\mathbb{H}`. -/
def hyperbolicLaplacianTestFunction : 𝓓(upperHalfPlaneOpens, ℂ) →ₗ[ℂ] C_c(ℍ, ℂ) where
  toFun φ :=
    ⟨⟨hyperbolicLaplacian (restrictTestFunction φ),
      continuous_hyperbolicLaplacian (contDiffOn_two_restrictTestFunction_comp_ofComplex φ)⟩,
      (restrictTestFunction φ).hasCompactSupport.hyperbolicLaplacian⟩
  map_add' φ ψ := by
    ext z
    rw [CompactlySupportedContinuousMap.add_apply]
    simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, map_add,
      CompactlySupportedContinuousMap.coe_add]
    exact hyperbolicLaplacian_add
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex φ).contDiffAt_coe_upperHalfPlane z)
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex ψ).contDiffAt_coe_upperHalfPlane z)
  map_smul' c φ := by
    ext z
    rw [CompactlySupportedContinuousMap.smul_apply]
    simp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, map_smul,
      CompactlySupportedContinuousMap.coe_smul, RingHom.id_apply, smul_eq_mul]
    exact hyperbolicLaplacian_const_smul c
      ((contDiffOn_two_restrictTestFunction_comp_ofComplex φ).contDiffAt_coe_upperHalfPlane z)

@[simp]
theorem hyperbolicLaplacianTestFunction_apply (φ : 𝓓(upperHalfPlaneOpens, ℂ)) (z : ℍ) :
    hyperbolicLaplacianTestFunction φ z = hyperbolicLaplacian (restrictTestFunction φ) z :=
  (rfl)

theorem coe_hyperbolicLaplacianTestFunction (φ : 𝓓(upperHalfPlaneOpens, ℂ)) :
    ⇑(hyperbolicLaplacianTestFunction φ) = hyperbolicLaplacian (restrictTestFunction φ) :=
  (rfl)

end TauCeti.UpperHalfPlane
