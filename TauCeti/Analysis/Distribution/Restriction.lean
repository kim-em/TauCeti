/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of distributions to open subsets

A test function on an open set $`\Omega' \subseteq \Omega`, extended by zero, is a test function on
$`\Omega` ({name}`TestFunction.monoCLM`). Transposing, a distribution $`T` on $`\Omega` restricts to
the distribution $`T|_{\Omega'} : \varphi \mapsto T \varphi` on $`\Omega'`. This file packages the
restriction as a continuous linear map {forward}`Distribution.restrictCLM`, which, like
{name}`TestFunction.monoCLM`, is zero when $`\Omega'` is not contained in $`\Omega`. Restriction is
what makes distributions a sheaf on open sets; the gluing half of the sheaf property is
{name (scope := "TauCeti.Analysis.Distribution.Gluing")}`Distribution.existsUnique_gluing`.

## Main declarations

* {forward}`Distribution.restrictCLM`: the restriction $`T|_{\Omega'}`, with
  {forward}`Distribution.restrictCLM_apply`.
* {forward}`Distribution.restrictCLM_self`, {forward}`Distribution.restrictCLM_restrictCLM`:
  restriction to $`\Omega` itself is the identity, and restrictions compose.
* {forward}`Distribution.restrictCLM_smul`: restriction commutes with scalars acting on the values,
  such as complex scalars on complex-valued distributions.
* {forward}`Distribution.restrictCLM_smulLeftCLM`,
  {forward}`Distribution.restrictCLM_smulLeftCLMOfContDiffOn`,
  {forward}`Distribution.mapCLM_restrictCLM`: restriction commutes with multiplication by smooth
  functions, also by functions smooth on $`\Omega` only, and with continuous linear maps of the
  values.
* {forward}`Distribution.restrictCLM_cutoffCLM_of_eqOn_one`: the distribution
  $`\varphi \mapsto T(g \varphi)` agrees with $`T` on an open set where $`g = 1`.
* {forward}`Distribution.complexPairing_restrictCLM`: the pairing of $`T|_{\Omega'}` with a complex
  test function.
* {forward}`Distribution.exists_opens_le_mem_restrictCLM_eq_zero_of_notMem_dsupport`: a distribution
  restricts to zero on a neighbourhood of each point outside its support.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, §2.2.
-/

public section

noncomputable section

open Complex Set TopologicalSpace
open scoped Distributions

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' Ω'' : Opens E} {n : ℕ∞}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- The *restriction* $`T|_{\Omega'}` of a distribution $`T` on {lean}`Ω` to an open set {lean}`Ω'`,
defined by $`T|_{\Omega'} \varphi = T \varphi` for test functions $`\varphi` on {lean}`Ω'` extended
by zero. It is zero unless $`\Omega' \le \Omega`. -/
def restrictCLM : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω', F) :=
  (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', ℝ) →L[ℝ] 𝓓^{n}(Ω, ℝ)).precompCompactConvergenceCLM F

@[simp]
theorem restrictCLM_apply (T : 𝓓'^{n}(Ω, F)) (φ : 𝓓^{n}(Ω', ℝ)) :
    restrictCLM T φ = T (TestFunction.monoCLM ℝ φ) :=
  (rfl)

/-- Restricting a distribution on {lean}`Ω` to {lean}`Ω` itself does nothing. -/
@[simp]
theorem restrictCLM_self (T : 𝓓'^{n}(Ω, F)) : (restrictCLM T : 𝓓'^{n}(Ω, F)) = T := by
  ext φ
  rw [restrictCLM_apply]
  congr 1
  ext x
  simp

/-- Restricting from {lean}`Ω` to {lean}`Ω'` and then to $`\Omega'' \le \Omega'` is restricting from
{lean}`Ω` to {lean}`Ω''`. -/
theorem restrictCLM_restrictCLM (h₁ : Ω'' ≤ Ω') (h₂ : Ω' ≤ Ω) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (restrictCLM T : 𝓓'^{n}(Ω', F)) : 𝓓'^{n}(Ω'', F)) = restrictCLM T := by
  ext φ
  simp only [restrictCLM_apply]
  congr 1
  ext x
  simp [h₁, h₂, h₁.trans h₂]

/-- Restriction commutes with multiplication by scalars acting on the values. -/
@[simp]
theorem restrictCLM_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [ContinuousConstSMul 𝕜 F] (c : 𝕜) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (c • T) : 𝓓'^{n}(Ω', F)) = c • restrictCLM T := by
  ext φ
  simp

/-- Restriction commutes with multiplication by a smooth function. -/
@[simp]
theorem restrictCLM_smulLeftCLM (g : E → ℝ) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (smulLeftCLM Ω F n g T) : 𝓓'^{n}(Ω', F)) =
      smulLeftCLM Ω' F n g (restrictCLM T) := by
  ext φ
  simp

/-- Restriction to $`\Omega' \le \Omega` commutes with multiplication by a function $`C^n` on
{lean}`Ω`. -/
@[simp]
theorem restrictCLM_smulLeftCLMOfContDiffOn [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ContDiffOn ℝ n g Ω) (h : Ω' ≤ Ω) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (smulLeftCLMOfContDiffOn hg T) : 𝓓'^{n}(Ω', F)) =
      smulLeftCLMOfContDiffOn (hg.mono h) (restrictCLM T) := by
  ext φ
  simp [h]

/-- If {lean}`g` is one on an open set $`V \le \Omega'`, the distribution
$`\varphi \mapsto T(g \varphi)` on {lean}`Ω'` ({name}`Distribution.cutoffCLM`) restricts to
{lean}`V` as {lean}`T` does. For a test function {lean}`g` on {lean}`Ω` and $`\Omega' = \top`: the
extension by zero of $`g T` agrees with {lean}`T` on every open set where $`g = 1`. -/
theorem restrictCLM_cutoffCLM_of_eqOn_one {V : Opens E} {g : E → ℝ} (hg : ContDiff ℝ n g)
    (hgΩ : tsupport g ∩ Ω' ⊆ Ω) (hgV : EqOn g 1 V) (hVΩ' : V ≤ Ω') (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (cutoffCLM hg hgΩ T) : 𝓓'^{n}(V, F)) = restrictCLM T := by
  -- `V` lies in the support of `g`, hence in `Ω`.
  have hVΩ : V ≤ Ω := fun x hx ↦
    hgΩ ⟨subset_tsupport g (by simp [hgV hx]), hVΩ' hx⟩
  ext φ
  simp only [restrictCLM_apply, cutoffCLM_apply]
  congr 1
  ext x
  by_cases hx : x ∈ V
  · simp [hVΩ, hVΩ', hgV hx]
  · simp [hVΩ, hVΩ', image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]

/-- Restriction commutes with applying a continuous linear map to the values. -/
@[simp]
theorem mapCLM_restrictCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] (A : F →L[ℝ] F') (T : 𝓓'^{n}(Ω, F)) :
    mapCLM A (restrictCLM T : 𝓓'^{n}(Ω', F)) = restrictCLM (mapCLM A T) := by
  ext φ
  simp

/-- The complex-linear extension of $`T|_{\Omega'}` pairs it with a complex test function {lean}`ψ`
on {lean}`Ω'` as {lean}`T` with the extension of {lean}`ψ` by zero. -/
@[simp]
theorem complexPairing_restrictCLM (T : 𝓓'^{n}(Ω, ℂ)) (ψ : 𝓓^{n}(Ω', ℂ)) :
    (restrictCLM T).complexPairing ψ = T.complexPairing (TestFunction.monoCLM ℝ ψ) := by
  simp [complexPairing_apply, TestFunction.postcompCLM_monoCLM]

/-- A distribution restricts to zero on an open neighbourhood $`\Omega' \le \Omega` of each point of
{lean}`Ω` outside its support. -/
theorem exists_opens_le_mem_restrictCLM_eq_zero_of_notMem_dsupport {T : 𝓓'^{n}(Ω, F)} {x : E}
    (hx : x ∈ Ω) (hxT : x ∉ dsupport T) :
    ∃ Ω' ≤ Ω, x ∈ Ω' ∧ (restrictCLM T : 𝓓'^{n}(Ω', F)) = 0 := by
  obtain ⟨U, hTU, hU, hxU⟩ := (notMem_dsupport_iff x).1 hxT
  refine ⟨⟨U, hU⟩ ⊓ Ω, inf_le_right, ⟨hxU, hx⟩, ?_⟩
  ext φ
  rw [restrictCLM_apply, zero_apply]
  refine hTU _ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl inf_le_right]
  exact φ.tsupport_subset.trans inf_le_left

end Distribution
