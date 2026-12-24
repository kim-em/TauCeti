/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.StandardAddChar
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.CompactInduction
public import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear
public import TauCeti.Topology.LocallyConstant.CompactSupport
public import TauCeti.Topology.MetricSpace.Ultra.CompactOpens
import scripts.DocRoles

set_option doc.verso true

/-!
# The induced Schrödinger model over $`\mathbb{Q}_p` and the indicator of $`\mathbb{Z}_p`

Checks on the induced and compactly induced models of the Schrödinger representation
({name}`LinearMap.inducedSchroedingerSubgroupEquiv`,
{name}`LinearMap.compactInductionSchroedingerEquiv`) for the pairing $`B(u, y) = u y` on
$`\mathbb{Q}_p \times \mathbb{Q}_p` and a locally constant character $`\psi` of $`\mathbb{Q}_p`
(every continuous unitary character of $`\mathbb{Q}_p` is one). The Heisenberg group
$`H(\mathbb{Q}_p^2)` is a topological group
({name}`LinearMap.isTopologicalGroup_extension_halfForm`), so the compact induction from
$`(H(Y), \psi_Y)` is defined.

* The covariant function attached to $`\varphi` takes the value $`\varphi 0` at the identity
  $`(0, (0, 0))`.
* The indicator $`1_{\mathbb{Z}_p}` lies in $`S(\mathbb{Q}_p)`; its covariant inverse is
  $`(t, (x, y)) \mapsto \psi(t + \tfrac{1}{2} x y) 1_{\mathbb{Z}_p}(x)`, and evaluation on the
  section $`u \mapsto (0, (u, 0))` recovers $`1_{\mathbb{Z}_p}`. That the inverse lies in the
  compact induction, that is, is smooth with compact support modulo $`H(Y)`, is a separate
  assertion: it uses that $`\mathbb{Z}_p` is compact and open.
* An additive character of $`\mathbb{Q}` taking $`1 / 2` to $`-1` is nontrivial and trivial at $`1`;
  it does not take $`1 / 2` to $`1`.
* The conductor data over $`\mathbb{Q}_2` come from the standard character
  {forward_lean}`ψ₂ = TauCeti.padicAddChar 2`: $`\psi_2 (1 / 2) = -1`,
  {forward (full := TauCeti.SchroedingerDyadicExamples.ψ₂)}`ψ₂` is locally constant, and the
  annihilator of $`\mathbb{Z}_2` under $`(x, y) \mapsto \psi_2(x y)` is $`\mathbb{Z}_2`. So the
  compact induction from $`(H(Y), \psi_2)` is defined, and the covariant function attached to
  $`1_{\mathbb{Z}_2}` takes the value $`-1` at the central element $`(1 / 2, (0, 0))`.
-/

public section

noncomputable section

open Multiplicative Metric TopologicalSpace

attribute [local instance] TauCeti.trivialMulDistribMulAction

namespace TauCeti.SchroedingerPadicExamples

variable {p : ℕ} [Fact p.Prime]

/-- The pairing $`B(u, y) = u y` on $`\mathbb{Q}_p \times \mathbb{Q}_p`. -/
abbrev B (p : ℕ) [Fact p.Prime] : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] := LinearMap.mul ℚ_[p] ℚ_[p]

/-- The Heisenberg group of $`\mathbb{Q}_p^2`, in the half-form convention. -/
abbrev H (p : ℕ) [Fact p.Prime] :=
  (⅟(2 : ℚ_[p]) • ((B p).polarizedForm - (B p).polarizedForm.flip)).bilinearFactorSet.Extension

/-- The pairing $`B(u, y) = u y` is jointly continuous. -/
theorem continuous_B : Continuous fun q : ℚ_[p] × ℚ_[p] ↦ B p q.1 q.2 := by
  simpa using continuous_mul

/-- $`H(\mathbb{Q}_p^2)` is a topological group. -/
instance instIsTopologicalGroupH : IsTopologicalGroup (H p) :=
  LinearMap.isTopologicalGroup_extension_halfForm continuous_B

/-- The indicator $`1_{\mathbb{Z}_p}` as an element of the Schwartz–Bruhat space $`S(\mathbb{Q}_p)`.
-/
def indicatorZp (p : ℕ) [Fact p.Prime] : LocallyConstant.compactlySupported ℂ ℚ_[p] ℂ :=
  ⟨LocallyConstant.compactOpenIndicator (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero) 1,
    LocallyConstant.compactOpenIndicator_mem_compactlySupported
      (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero) 1⟩

variable (ψ : AddChar ℚ_[p] ℂ)

/-- *Check: value at the identity.* The covariant function attached to any
$`\varphi : \mathbb{Q}_p \to \mathbb{C}` takes the value {lean}`φ 0` at $`(0, (0, 0))`. -/
theorem inducedSchroedingerSubgroupEquiv_symm_apply_one (φ : ℚ_[p] → ℂ) :
    (((B p).inducedSchroedingerSubgroupEquiv ψ ℂ).symm φ).val 1 = φ 0 := by
  simp [FactorSet.Extension.one_left, FactorSet.Extension.one_right]

/-- *Check: the covariant inverse of $`1_{\mathbb{Z}_p}`.* It is
$`(t, (x, y)) \mapsto \psi(t + \tfrac{1}{2} x y) 1_{\mathbb{Z}_p}(x)`. -/
theorem compactInductionSchroedingerEquiv_symm_indicatorZp_apply (hψ : IsLocallyConstant ψ)
    (h : H p) :
    (((B p).compactInductionSchroedingerEquiv ψ ℂ hψ continuous_B).symm
        (indicatorZp p)).val.val h =
      ψ (h.left.toAdd + ⅟(2 : ℚ_[p]) * (h.right.toAdd.1 * h.right.toAdd.2)) *
        (closedBall (0 : ℚ_[p]) 1).indicator 1 h.right.toAdd.1 := by
  simp [indicatorZp, Pi.one_def]

/-- *Check: evaluation recovers the indicator.* Evaluating the covariant inverse of
$`1_{\mathbb{Z}_p}` on the section $`u \mapsto (0, (u, 0))` gives back $`1_{\mathbb{Z}_p}`. -/
theorem compactInductionSchroedingerEquiv_symm_indicatorZp_section (hψ : IsLocallyConstant ψ)
    (u : ℚ_[p]) :
    (((B p).compactInductionSchroedingerEquiv ψ ℂ hψ continuous_B).symm (indicatorZp p)).val.val
        ⟨1, ofAdd (u, 0)⟩ = (closedBall (0 : ℚ_[p]) 1).indicator 1 u := by
  simp [indicatorZp, Pi.one_def]

/-- *Check: compact-open support.* The covariant function attached to $`1_{\mathbb{Z}_p}` lies in
the compact induction from $`(H(Y), \psi_Y)`: it is smooth, and its support modulo $`H(Y)` is
compact. -/
theorem inducedSchroedingerSubgroupEquiv_symm_indicatorZp_mem_compactInduction
    (hψ : IsLocallyConstant ψ) :
    ((B p).inducedSchroedingerSubgroupEquiv ψ ℂ).symm (indicatorZp p : LocallyConstant ℚ_[p] ℂ) ∈
      ((B p).heisenbergLagrangianCharacter ψ ℂ).compactInduction := by
  rw [LinearMap.mem_compactInduction_heisenbergLagrangian_iff hψ continuous_B,
    LinearEquiv.apply_symm_apply]
  exact ⟨(indicatorZp p : LocallyConstant ℚ_[p] ℂ).isLocallyConstant,
    LocallyConstant.mem_compactlySupported.mp (indicatorZp p).property⟩

end TauCeti.SchroedingerPadicExamples

namespace TauCeti.SchroedingerDyadicExamples

open TauCeti.SchroedingerPadicExamples

/-- The standard character {name}`ψ₂` of $`\mathbb{Q}_2` ({lean}`TauCeti.padicAddChar 2`), with
values in $`\mathbb{C}`. -/
def ψ₂ : AddChar ℚ_[2] ℂ :=
  Circle.coeHom.compAddChar (padicAddChar 2)

/-- {name}`ψ₂` is the coercion of the standard character. -/
theorem ψ₂_apply (x : ℚ_[2]) : ψ₂ x = padicAddChar 2 x :=
  (rfl)

/-- *Check: {lean}`ψ₂ (1 / 2) = -1`.* -/
theorem ψ₂_one_div_two : ψ₂ (1 / 2) = -1 := by
  have h : (1 / 2 : ℚ_[2]) = ((1 : ℤ) : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ 1 := by norm_num
  rw [ψ₂_apply, h, padicAddChar_intCast_div_pow, Real.fourierChar_apply]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- *Check: {name}`ψ₂` is locally constant*, being trivial on the open subgroup $`\mathbb{Z}_2`. -/
theorem isLocallyConstant_ψ₂ : IsLocallyConstant ψ₂ := by
  rw [show ⇑ψ₂ = (↑) ∘ padicAddChar 2 from funext ψ₂_apply]
  exact isLocallyConstant_padicAddChar.comp _

/-- *Check: the conductor of {name}`ψ₂` is $`\mathbb{Z}_2`.* For $`y \in \mathbb{Q}_2`,
$`\psi_2(x y) = 1` for every $`x \in \mathbb{Z}_2` exactly when $`y \in \mathbb{Z}_2`. -/
theorem forall_ψ₂_mul_eq_one_iff (y : ℚ_[2]) :
    (∀ x : ℚ_[2], ‖x‖ ≤ 1 → ψ₂ (x * y) = 1) ↔ ‖y‖ ≤ 1 := by
  simp_rw [ψ₂_apply, Circle.coe_eq_one]
  exact forall_padicAddChar_mul_eq_one_iff y

/-- *Check: the central character of the compact induction.* The covariant function attached to
$`1_{\mathbb{Z}_2}` in the compact induction from $`(H(Y), \psi_2)` takes the value
{lean}`ψ₂ (1 / 2) = -1` at the central element $`(1 / 2, (0, 0))`. -/
theorem compactInductionSchroedingerEquiv_symm_indicatorZp_central :
    (((B 2).compactInductionSchroedingerEquiv ψ₂ ℂ isLocallyConstant_ψ₂ continuous_B).symm
        (indicatorZp 2)).val.val ⟨ofAdd (1 / 2), 1⟩ = -1 := by
  rw [compactInductionSchroedingerEquiv_symm_indicatorZp_apply]
  simpa using ψ₂_one_div_two

end TauCeti.SchroedingerDyadicExamples

namespace TauCeti.SchroedingerRationalExamples

/-- *Check: a character of $`\mathbb{Q}` with {lean}`ψ (1 / 2) = -1`.* Such a character is trivial
at $`1`, nontrivial, and does not take $`1 / 2` to $`1`. -/
theorem apply_one_eq_one_and_ne_one_and_apply_half_ne_one_of_apply_half_eq_neg_one
    (ψ : AddChar ℚ ℂ) (hψ : ψ (1 / 2) = -1) :
    ψ 1 = 1 ∧ ψ ≠ 1 ∧ ψ (1 / 2) ≠ 1 := by
  have hne : ψ (1 / 2) ≠ 1 := by
    rw [hψ]
    norm_num
  refine ⟨?_, fun h ↦ hne (by rw [h, one_apply]), hne⟩
  rw [show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, AddChar.map_add_eq_mul, hψ]
  norm_num

end TauCeti.SchroedingerRationalExamples
