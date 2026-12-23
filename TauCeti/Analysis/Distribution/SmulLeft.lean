/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Distribution.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication of distributions by smooth functions

For a $`C^n` function $`g : E \to \mathbb{R}` and a distribution $`T` of order at most $`n` on an
open set $`\Omega`, the product $`g T` is the distribution $`\varphi \mapsto T(g \varphi)`. It is
the transpose of multiplication of test functions by $`g` (Mathlib's
{name}`TestFunction.smulLeftCLM`), and on a locally integrable function $`f` it is the pointwise
product $`g f`. Mathlib packages it as a continuous linear map {name}`Distribution.smulLeftCLM` on
$`\mathcal{D}'^n(\Omega, F)`; this file develops its API.

In a finite-dimensional space the multiplier only needs to be $`C^n` on $`\Omega`
({forward}`Distribution.smulLeftCLMOfContDiffOn`), the transpose of
{name}`TestFunction.smulLeftCLMOfContDiffOn`, so a distribution on $`\Omega` can be multiplied by
any function smooth on $`\Omega`.

A complex multiplier $`g + i h` acts on a complex distribution as $`g T + i (h T)`; on complex test
functions the product pairs as $`(g T)(\psi) = T(g \psi)`
({forward}`Distribution.complexPairing_smulLeftCLM`).

When the support of $`g` meets an open set $`\Omega'` only inside $`\Omega`, multiplication by $`g`
sends tests on $`\Omega'` to tests on $`\Omega` ({name}`TestFunction.cutoffCLM`), and its transpose
{forward}`Distribution.cutoffCLM` sends a distribution $`T` on $`\Omega` to the distribution
$`\varphi \mapsto T(g \varphi)` on $`\Omega'`, supported in the support of $`g`. For a test function
$`g` on $`\Omega` and $`\Omega' = \top` this is the extension by zero of the compactly supported
distribution $`g T` from $`\Omega` to the whole space.

## Main declarations

* {forward}`Distribution.coe_smulLeftCLM`: Mathlib's product $`g T` is $`T` composed with
  multiplication by $`g`.
* {forward}`Distribution.smulLeftCLM_const`: a constant $`c` acts as the scalar $`c`.
* {forward}`Distribution.mapCLM_smulLeftCLM`: multiplying by $`g` commutes with a linear map of the
  values.
* {forward}`Distribution.dsupport_smulLeftCLM_subset_inter`: the support of $`g T` lies in the
  supports of $`g` and of $`T`.
* {forward}`Distribution.complexPairing_eq_of_coe_eq_comp`: a multiplication operator pairs with
  complex test functions through multiplication of complex test functions.
* {forward}`Distribution.complexPairing_smulLeftCLM`: the pairing of $`g T` with a complex test
  function.
* {forward}`Distribution.smulLeftCLMOfContDiffOn`: the product $`g T` for a function $`g` that is
  $`C^n` on $`\Omega` only, with {forward}`Distribution.smulLeftCLMOfContDiffOn_eq_smulLeftCLM`,
  {forward}`Distribution.smulLeftCLMOfContDiffOn_congr`,
  {forward}`Distribution.smulLeftCLMOfContDiffOn_smulLeftCLMOfContDiffOn`,
  {forward}`Distribution.mapCLM_smulLeftCLMOfContDiffOn`,
  {forward}`Distribution.dsupport_smulLeftCLMOfContDiffOn_subset_inter` and
  {forward}`Distribution.complexPairing_smulLeftCLMOfContDiffOn`.
* {forward}`Distribution.cutoffCLM`: the distribution $`\varphi \mapsto T(g \varphi)` on $`\Omega'`,
  with {forward}`Distribution.cutoffCLM_apply`,
  {forward}`Distribution.dsupport_cutoffCLM_subset_inter` and
  {forward}`Distribution.complexPairing_cutoffCLM`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, §2.1.
-/

public section

noncomputable section

open Complex Set TopologicalSpace
open scoped Distributions

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {g h : E → ℝ}

/-- Let $`S = T \circ P` for a map {lean}`P` of real test functions on {lean}`Ω'` to real test
functions on {lean}`Ω` acting as multiplication by {lean}`g`. Then the complex-linear extension of
{lean}`S` pairs with a complex test function {lean}`ψ` as that of {lean}`T` with the complex test
function $`g \psi`. Every multiplication operator on distributions pairs with complex test functions
this way. -/
theorem complexPairing_eq_of_coe_eq_comp {Ω' : Opens E} {S : 𝓓'^{n}(Ω', ℂ)}
    {T : 𝓓'^{n}(Ω, ℂ)} {P : 𝓓^{n}(Ω', ℝ) → 𝓓^{n}(Ω, ℝ)} (hS : ⇑S = ⇑T ∘ P)
    (hP : ∀ φ x, P φ x = g x • φ x) {ψ : 𝓓^{n}(Ω', ℂ)} {ψ' : 𝓓^{n}(Ω, ℂ)}
    (hψ : ∀ x, ψ' x = g x • ψ x) : S.complexPairing ψ = T.complexPairing ψ' := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      TestFunction.postcompCLM (𝕜 := ℝ) L ψ' = P (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) := by
    ext x
    simp [hP, hψ, -real_smul]
  simp [complexPairing_apply, hS, hpart]

/-- As a function on test functions, $`g T` (Mathlib's {name}`Distribution.smulLeftCLM`) is
{lean}`T` composed with multiplication by {lean}`g`. -/
theorem coe_smulLeftCLM (g : E → ℝ) (T : 𝓓'^{n}(Ω, F)) :
    ⇑(smulLeftCLM Ω F n g T) = ⇑T ∘ ⇑(TestFunction.smulLeftCLM Ω ℝ n g) :=
  (rfl)

/-- Multiplying a distribution by the constant function {lean}`c` is scalar multiplication by
{lean}`c`. -/
@[simp]
theorem smulLeftCLM_const (c : ℝ) (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLM Ω F n (fun _ ↦ c) T = c • T := by
  ext φ
  simp

/-- Multiplication by a smooth function commutes with applying a continuous linear map to the
values. -/
theorem mapCLM_smulLeftCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] (A : F →L[ℝ] F') (g : E → ℝ)
    (T : 𝓓'^{n}(Ω, F)) :
    mapCLM A (smulLeftCLM Ω F n g T) = smulLeftCLM Ω F' n g (mapCLM A T) := by
  ext φ
  simp

/-- The support of $`g T` lies both in the support of {lean}`g` and in the support of {lean}`T`. -/
theorem dsupport_smulLeftCLM_subset_inter (g : E → ℝ) (T : 𝓓'^{n}(Ω, F)) :
    dsupport (smulLeftCLM Ω F n g T) ⊆ tsupport g ∩ dsupport T := by
  rw [coe_smulLeftCLM]
  exact dsupport_comp_smulLeftCLM_subset T g

/-- The complex-linear extension of $`g T` to complex test functions pairs $`g T` with {lean}`ψ` as
{lean}`T` with $`g \psi`. -/
@[simp]
theorem complexPairing_smulLeftCLM (hg : ContDiff ℝ n g) (T : 𝓓'^{n}(Ω, ℂ))
    (ψ : 𝓓^{n}(Ω, ℂ)) :
    (smulLeftCLM Ω ℂ n g T).complexPairing ψ =
      T.complexPairing (TestFunction.smulLeftCLM Ω ℂ n g ψ) :=
  complexPairing_eq_of_coe_eq_comp (coe_smulLeftCLM g T)
    (TestFunction.smulLeftCLM_apply_apply hg) (TestFunction.smulLeftCLM_apply_apply hg ψ)

section SmulLeftOfContDiffOn

variable [FiniteDimensional ℝ E]

/-- The product $`g T` of a distribution $`T` on {lean}`Ω` with a function {lean}`g` that is $`C^n`
on {lean}`Ω` only, defined by $`(g T)(\varphi) = T(g \varphi)`, as a continuous linear map on
distributions of order at most {lean}`n`. Nothing is required of {lean}`g` off {lean}`Ω`. -/
def smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F) :=
  (TestFunction.smulLeftCLMOfContDiffOn hg).precompCompactConvergenceCLM F

@[simp]
theorem smulLeftCLMOfContDiffOn_apply (hg : ContDiffOn ℝ n g Ω) (T : 𝓓'^{n}(Ω, F))
    (φ : 𝓓^{n}(Ω, ℝ)) :
    smulLeftCLMOfContDiffOn hg T φ = T (TestFunction.smulLeftCLMOfContDiffOn hg φ) :=
  (rfl)

/-- As a function on test functions, $`g T` is {lean}`T` composed with multiplication by {lean}`g`.
-/
theorem coe_smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) (T : 𝓓'^{n}(Ω, F)) :
    ⇑(smulLeftCLMOfContDiffOn hg T) = ⇑T ∘ ⇑(TestFunction.smulLeftCLMOfContDiffOn hg) :=
  (rfl)

/-- For a globally $`C^n` multiplier {lean}`g`, {name}`Distribution.smulLeftCLMOfContDiffOn` is
{name}`Distribution.smulLeftCLM`. -/
theorem smulLeftCLMOfContDiffOn_eq_smulLeftCLM (hg : ContDiff ℝ n g) :
    (smulLeftCLMOfContDiffOn hg.contDiffOn : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) =
      smulLeftCLM Ω F n g := by
  ext T φ
  rw [smulLeftCLMOfContDiffOn_apply, smulLeftCLM_apply_apply,
    TestFunction.smulLeftCLMOfContDiffOn_eq_smulLeftCLM hg]

/-- Multiplication of distributions by a function $`C^n` on {lean}`Ω` depends only on the values of
the multiplier on {lean}`Ω`. -/
theorem smulLeftCLMOfContDiffOn_congr (hg : ContDiffOn ℝ n g Ω) (hh : ContDiffOn ℝ n h Ω)
    (hgh : EqOn g h Ω) :
    (smulLeftCLMOfContDiffOn hg : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω, F)) =
      smulLeftCLMOfContDiffOn hh := by
  ext T φ
  rw [smulLeftCLMOfContDiffOn_apply, smulLeftCLMOfContDiffOn_apply,
    TestFunction.smulLeftCLMOfContDiffOn_congr hg hh hgh]

/-- Multiplying a distribution by {lean}`h` and then by {lean}`g`, both $`C^n` on {lean}`Ω`, is
multiplying it by $`g h`. -/
@[simp]
theorem smulLeftCLMOfContDiffOn_smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω)
    (hh : ContDiffOn ℝ n h Ω) (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLMOfContDiffOn hg (smulLeftCLMOfContDiffOn hh T) =
      smulLeftCLMOfContDiffOn (hg.mul hh) T := by
  ext φ
  simp only [smulLeftCLMOfContDiffOn_apply,
    TestFunction.smulLeftCLMOfContDiffOn_smulLeftCLMOfContDiffOn]
  congr 1
  ext x
  simp [mul_comm]

/-- Multiplication by a function $`C^n` on {lean}`Ω` commutes with applying a continuous linear map
to the values. -/
theorem mapCLM_smulLeftCLMOfContDiffOn {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    [TopologicalSpace F'] [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] (A : F →L[ℝ] F')
    (hg : ContDiffOn ℝ n g Ω) (T : 𝓓'^{n}(Ω, F)) :
    mapCLM A (smulLeftCLMOfContDiffOn hg T) = smulLeftCLMOfContDiffOn hg (mapCLM A T) := by
  ext φ
  simp

/-- The support of $`g T` lies both in the support of {lean}`g` and in the support of {lean}`T`. -/
theorem dsupport_smulLeftCLMOfContDiffOn_subset_inter (hg : ContDiffOn ℝ n g Ω)
    (T : 𝓓'^{n}(Ω, F)) : dsupport (smulLeftCLMOfContDiffOn hg T) ⊆ tsupport g ∩ dsupport T := by
  rw [coe_smulLeftCLMOfContDiffOn]
  exact dsupport_comp_smulLeftCLMOfContDiffOn_subset T hg

/-- The complex-linear extension of $`g T` to complex test functions pairs $`g T` with {lean}`ψ` as
{lean}`T` with $`g \psi`. -/
@[simp]
theorem complexPairing_smulLeftCLMOfContDiffOn (hg : ContDiffOn ℝ n g Ω) (T : 𝓓'^{n}(Ω, ℂ))
    (ψ : 𝓓^{n}(Ω, ℂ)) :
    (smulLeftCLMOfContDiffOn hg T).complexPairing ψ =
      T.complexPairing (TestFunction.smulLeftCLMOfContDiffOn hg ψ) :=
  complexPairing_eq_of_coe_eq_comp (coe_smulLeftCLMOfContDiffOn hg T)
    (TestFunction.smulLeftCLMOfContDiffOn_apply hg)
    (TestFunction.smulLeftCLMOfContDiffOn_apply hg ψ)

end SmulLeftOfContDiffOn

section Cutoff

variable {Ω' : Opens E} (hg : ContDiff ℝ n g) (hgΩ : tsupport g ∩ Ω' ⊆ Ω)

/-- For a $`C^n` function {lean}`g` whose support meets {lean}`Ω'` only inside {lean}`Ω`, the
distribution $`\varphi \mapsto T(g \varphi)` on {lean}`Ω'` defined by a distribution $`T` on
{lean}`Ω`, as a continuous linear map on distributions of order at most {lean}`n`. For a test
function {lean}`g` on {lean}`Ω` and $`\Omega' = \top` it is the extension by zero of $`g T` from
{lean}`Ω` to the whole space. -/
def cutoffCLM : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω', F) :=
  (TestFunction.cutoffCLM hg hgΩ).precompCompactConvergenceCLM F

@[simp]
theorem cutoffCLM_apply (T : 𝓓'^{n}(Ω, F)) (φ : 𝓓^{n}(Ω', ℝ)) :
    cutoffCLM hg hgΩ T φ = T (TestFunction.cutoffCLM hg hgΩ φ) :=
  (rfl)

/-- As a function on test functions, {lean}`cutoffCLM hg hgΩ T` is {lean}`T` composed with
multiplication by {lean}`g`. -/
theorem coe_cutoffCLM (T : 𝓓'^{n}(Ω, F)) :
    ⇑(cutoffCLM hg hgΩ T) = ⇑T ∘ ⇑(TestFunction.cutoffCLM hg hgΩ) :=
  (rfl)

/-- The support of $`\varphi \mapsto T(g \varphi)` lies both in the support of {lean}`g` and in the
support of {lean}`T`. -/
theorem dsupport_cutoffCLM_subset_inter (T : 𝓓'^{n}(Ω, F)) :
    dsupport (cutoffCLM hg hgΩ T) ⊆ tsupport g ∩ dsupport T := by
  rw [coe_cutoffCLM]
  exact dsupport_comp_cutoffCLM_subset T hg hgΩ

/-- The complex-linear extension of $`\varphi \mapsto T(g \varphi)` to complex test functions pairs
it with {lean}`ψ` as {lean}`T` with $`g \psi`. -/
@[simp]
theorem complexPairing_cutoffCLM (T : 𝓓'^{n}(Ω, ℂ)) (ψ : 𝓓^{n}(Ω', ℂ)) :
    (cutoffCLM hg hgΩ T).complexPairing ψ =
      T.complexPairing (TestFunction.cutoffCLM hg hgΩ ψ) :=
  complexPairing_eq_of_coe_eq_comp (coe_cutoffCLM hg hgΩ T) (TestFunction.cutoffCLM_apply hg hgΩ)
    (TestFunction.cutoffCLM_apply hg hgΩ ψ)

end Cutoff

end Distribution
