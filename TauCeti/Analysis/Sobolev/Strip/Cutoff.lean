/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.Analysis.Sobolev.Strip.Frame
import scripts.DocRoles

set_option doc.verso true

/-!
# Spaces of sections invariant under cutoffs in $`s`

Multiplying a section $`\xi : \mathbb{R} \times \mathbb{R} \to V` by a function $`\beta(s)` of the
first coordinate acts on its jet $`(\xi, \partial s \xi, \partial t \xi)` through the coefficient
field {name}`TauCeti.StripSobolev.cutoffCoeff`,
$`(\xi, \xi_s, \xi_t) \mapsto (\beta \xi, \beta \xi_s + \beta' \xi, \beta \xi_t)`. Cutting sections
off along a long neck, and splicing two of them together, is how the linear gluing of first-order
operators over the strip and over the cylinder proceeds, so the Sobolev spaces
$`\operatorname{jetClosure}(p, S)` used there have to be invariant under these multiplications.

A space $`S` of sections is *invariant under cutoffs*
({forward}`TauCeti.StripSobolev.IsCutoffInvariant`) when $`z \mapsto \beta(z_1) \cdot \xi(z)` lies
in $`S` for every $`\xi \in S` and every $`C^2` function $`\beta`. Then:

* on the $`L^p` jet of an element $`\xi` of $`S`, the operator of
  $`\operatorname{cutoffCoeff}(V, \beta)` is the $`L^p` jet of the product $`\beta \xi`, for
  $`\beta` and $`\beta'` bounded ({forward}`TauCeti.StripSobolev.jetOperator_cutoffCoeff_jetLp`);
* so this operator maps the closure $`\operatorname{jetClosure}(p, S)` into itself
  ({forward}`TauCeti.StripSobolev.jetOperator_cutoffCoeff_mem_jetClosure`), which gives the bounded
  operator {forward}`TauCeti.StripSobolev.cutoffL` of multiplication by $`\beta(s)` on
  $`\operatorname{jetClosure}(p, S)`, of norm at most $`2 B` when $`|\beta| \le B` and
  $`|\beta'| \le B` ({forward}`TauCeti.StripSobolev.norm_cutoffL_apply_le`);
* two cutoffs with $`\gamma_1 + \gamma_2 = 1` add up to the identity
  ({forward}`TauCeti.StripSobolev.cutoffL_add_cutoffL`), and a cutoff locally equal to a constant
  $`b` on a set acts there as multiplication by $`b`
  ({forward}`TauCeti.StripSobolev.indicatorMultiplication_cutoffL`).

The test sections of the strip with boundary conditions in two subspaces $`F_0` and $`F_1` are
invariant under cutoffs, since multiplying by the scalar $`\beta(s)` preserves the boundary
conditions ({forward}`TauCeti.StripSobolev.smul_fst_mem_testSection`), so
{forward (full := TauCeti.StripSobolev.cutoffL)}`cutoffL` acts on
$`W^{1,p}_F(\mathbb{R} \times [0, 1], V)`
({name (scope := "TauCeti.Analysis.Sobolev.Strip.W1p")}`TauCeti.StripSobolev.W1p`). So are the test
sections of the cylinder, since it preserves periodicity in $`t`
({name (scope := "TauCeti.Analysis.Sobolev.Cylinder")}`TauCeti.CylinderSobolev.smul_fst_mem_testSection`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A space {lean}`S` of maps $`\xi : \mathbb{R} \times \mathbb{R} \to V` that is invariant under
multiplication by $`C^2` functions of the first coordinate, $`\xi \mapsto \beta(s) \xi`. The
operator of {lean}`fun β : ℝ → ℝ => TauCeti.StripSobolev.cutoffCoeff V β` applied to $`\beta`, which
multiplies jets by $`\beta(s)`, then maps $`\operatorname{jetClosure}(p, S)` into itself when
$`\beta` and $`\beta'` are bounded
({forward}`TauCeti.StripSobolev.jetOperator_cutoffCoeff_mem_jetClosure`). -/
class IsCutoffInvariant (S : Submodule ℝ (ℝ × ℝ → V)) : Prop where
  /-- The product $`\beta(s) \xi` of an element {lean}`ξ` of {lean}`S` with a $`C^2` function
  {lean}`β` lies in {lean}`S`. -/
  smul_fst_mem : ∀ ξ ∈ S, ∀ β : ℝ → ℝ, ContDiff ℝ 2 β → (fun z ↦ β z.1 • ξ z) ∈ S

section JetClosure

variable {p : ℝ≥0∞} {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsCutoffInvariant S]
  {β : ℝ → ℝ} {B : ℝ}

variable (p) in
/-- On the $`L^p` jet of an element {lean}`ξ` of {lean}`S`, multiplication by a $`C^2` function
$`\beta(s)` with {lean}`β` and $`\beta'` bounded gives the $`L^p` jet of the product
$`\beta(s) \xi`. -/
theorem jetOperator_cutoffCoeff_jetLp [Fact (1 ≤ p)] (hβ : ContDiff ℝ 2 β)
    (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) (ξ : S) :
    jetOperator p stripMeasure (cutoffCoeff V β) (jetLp p S ξ) =
      jetLp p S ⟨_, IsCutoffInvariant.smul_fst_mem _ ξ.property β hβ⟩ := by
  have hβd : Differentiable ℝ β := hβ.differentiable (by norm_num)
  have hξd : Differentiable ℝ (ξ : ℝ × ℝ → V) := HasLpJets.differentiable p _ ξ.property
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (jetLp p S ξ), coeFn_jetLp p ξ,
    coeFn_jetLp p (S := S) ⟨_, IsCutoffInvariant.smul_fst_mem _ ξ.property β hβ⟩]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, cutoffCoeff_eq_frameJetCoeff (hβd z.1)]
  exact (jet_frame_eq_frameJetCoeff (((hβd.comp differentiable_fst).smul_const
    (ContinuousLinearMap.id ℝ V)) z) (hξd z)).symm

variable [Fact (1 ≤ p)]

/-- *Cutoffs preserve {lean}`jetClosure p S`.* For a space {lean}`S` invariant under cutoffs and a
$`C^2` function {lean}`β` with {lean}`β` and $`\beta'` bounded, the operator of the coefficient
field {lean}`cutoffCoeff V β`, which multiplies a section by $`\beta(s)`, maps
{lean}`jetClosure p S` into itself. -/
theorem jetOperator_cutoffCoeff_mem_jetClosure (hβ : ContDiff ℝ 2 β) (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) {f : Lp (V × V × V) p stripMeasure}
    (hf : f ∈ jetClosure p S) :
    jetOperator p stripMeasure (cutoffCoeff V β) f ∈ jetClosure p S := by
  refine jetClosure_subset_of_isClosed
    (s := jetOperator p stripMeasure (cutoffCoeff V β) ⁻¹'
      (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)))
    ((isClosed_jetClosure p S).preimage (jetOperator p stripMeasure _).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  rw [mem_preimage, SetLike.mem_coe, jetOperator_cutoffCoeff_jetLp p hβ hβB hβ'B ξ]
  exact jetLp_mem_jetClosure _

variable (p) in
/-- Multiplication by a $`C^2` function $`\beta(s)` with {lean}`β` and $`\beta'` bounded, as an
operator on {lean}`jetClosure p S`: the operator of the coefficient field {lean}`cutoffCoeff V β`,
restricted to {lean}`jetClosure p S` ({forward}`TauCeti.StripSobolev.coe_cutoffL`). -/
def cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) : jetClosure p S →L[ℝ] jetClosure p S :=
  ((jetOperator p stripMeasure (cutoffCoeff V β)).comp (jetClosure p S).subtypeL).codRestrict
    (jetClosure p S) fun x ↦ jetOperator_cutoffCoeff_mem_jetClosure hβ hβB hβ'B x.property

/-- As an $`L^p` jet, {name}`cutoffL` is the operator of the coefficient field
{lean}`cutoffCoeff V β`. -/
@[simp]
theorem coe_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : jetClosure p S) :
    (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =
      jetOperator p stripMeasure (cutoffCoeff V β) (x : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- Almost everywhere on the strip, the jet of {lean}`cutoffL p hβ hβB hβ'B x` is the jet of
$`\beta(s) x`, namely $`\operatorname{cutoffCoeff}(V, \beta, z)` applied to the jet of {lean}`x`. -/
theorem coeFn_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : jetClosure p S) :
    (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ cutoffCoeff V β z ((x : Lp (V × V × V) p stripMeasure) z) := by
  rw [coe_cutoffL]
  exact coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B) _

/-- The cutoff operator does not depend on the bound used to define it. -/
theorem cutoffL_congr {β : ℝ → ℝ} (hβ hβ' : ContDiff ℝ 2 β) {B B' : ℝ}
    (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) (hβB' : ∀ s, |β s| ≤ B')
    (hβ'B' : ∀ s, |deriv β s| ≤ B') :
    cutoffL (S := S) p hβ hβB hβ'B = cutoffL p hβ' hβB' hβ'B' :=
  ContinuousLinearMap.ext fun x ↦ Subtype.ext (by rw [coe_cutoffL, coe_cutoffL])

/-- Multiplication by $`\beta(s)` with $`|\beta| \le B` and $`|\beta'| \le B` has norm at most
$`2 B` on {lean}`jetClosure p S`. -/
theorem norm_cutoffL_apply_le {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : jetClosure p S) :
    ‖cutoffL p hβ hβB hβ'B x‖ ≤ (B + B) * ‖x‖ := by
  have hb : ∀ᵐ z ∂stripMeasure, ‖cutoffCoeff V β z‖ ≤ B + B :=
    ae_of_all _ fun z ↦ (norm_cutoffCoeff_le β z).trans (add_le_add (hβB _) (hβ'B _))
  have h := norm_jetOperator_apply_le (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B) hb
    (x : Lp (V × V × V) p stripMeasure)
  rw [← Submodule.norm_coe, coe_cutoffL, ← Submodule.norm_coe x]
  exact h

/-- Two cutoff operators on {lean}`jetClosure p S` with $`\gamma_1 + \gamma_2 = 1` add up to the
identity. -/
theorem cutoffL_add_cutoffL {γ₁ γ₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hγ₁ : ContDiff ℝ 2 γ₁)
    (hγ₁B : ∀ s, |γ₁ s| ≤ B₁) (hγ₁'B : ∀ s, |deriv γ₁ s| ≤ B₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₂B : ∀ s, |γ₂ s| ≤ B₂) (hγ₂'B : ∀ s, |deriv γ₂ s| ≤ B₂) (h : γ₁ + γ₂ = 1)
    (x : jetClosure p S) :
    cutoffL p hγ₁ hγ₁B hγ₁'B x + cutoffL p hγ₂ hγ₂B hγ₂'B x = x := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add, coe_cutoffL, coe_cutoffL]
  filter_upwards [Lp.coeFn_add
      (jetOperator p stripMeasure (cutoffCoeff V γ₁) (x : Lp (V × V × V) p stripMeasure))
      (jetOperator p stripMeasure (cutoffCoeff V γ₂) (x : Lp (V × V × V) p stripMeasure)),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ₁.of_le one_le_two) hγ₁B hγ₁'B)
      (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ₂.of_le one_le_two) hγ₂B hγ₂'B)
      (x : Lp (V × V × V) p stripMeasure)]
    with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, ← add_apply, cutoffCoeff_add_cutoffCoeff
    (hγ₁.differentiable (by norm_num) _) (hγ₂.differentiable (by norm_num) _), h, cutoffCoeff_one,
    ContinuousLinearMap.id_apply]

/-- Multiplying by a cutoff $`\beta(s)` that is locally constant, equal to {lean}`b`, on the first
coordinates of a measurable set {lean}`A` is multiplication by {lean}`b` on {lean}`A`. -/
theorem indicatorMultiplication_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    {B : ℝ} (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) {b : ℝ} (h : ∀ z ∈ A, β =ᶠ[𝓝 z.1] fun _ ↦ b) (x : jetClosure p S) :
    Lp.indicatorMultiplication ℝ p hA
        (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =
      b • Lp.indicatorMultiplication ℝ p hA (x : Lp (V × V × V) p stripMeasure) := by
  refine Lp.ext ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA
      (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure),
    Lp.coeFn_smul b (Lp.indicatorMultiplication ℝ p hA
      (x : Lp (V × V × V) p stripMeasure)),
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (x : Lp (V × V × V) p stripMeasure)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz, coe_cutoffL, h₄,
      cutoffCoeff_of_eventuallyEq (h z hz), smul_apply,
      ContinuousLinearMap.id_apply]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]

end JetClosure

/-! ## The test sections of the strip -/

variable {F₀ F₁ : Submodule ℝ V} {ξ : ℝ × ℝ → V}

/-- The product $`\beta(s) \xi` of a test section of the strip with a $`C^2` function {lean}`β` is a
test section, with the same boundary conditions. -/
theorem smul_fst_mem_testSection (hξ : ξ ∈ testSection F₀ F₁) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) :
    (fun z ↦ β z.1 • ξ z) ∈ testSection F₀ F₁ := by
  obtain ⟨h2, h0, h1, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨(hβ.comp contDiff_fst).smul h2, fun s ↦ F₀.smul_mem _ (h0 s),
    fun s ↦ F₁.smul_mem _ (h1 s), R, fun s t hs ↦ by simp [hR s t hs]⟩

/-- The test sections of the strip with boundary conditions are invariant under cutoffs in $`s`, so
cutoffs act on $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` with $`F = (F_0, F_1)`
({name (scope := "TauCeti.Analysis.Sobolev.Strip.W1p")}`TauCeti.StripSobolev.W1p`,
{name}`TauCeti.StripSobolev.jetOperator_cutoffCoeff_mem_jetClosure`).
-/
instance : IsCutoffInvariant (testSection F₀ F₁) :=
  ⟨fun _ hξ _ hβ ↦ smul_fst_mem_testSection hξ hβ⟩

end TauCeti.StripSobolev
