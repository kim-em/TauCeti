/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.FaceFlat
import scripts.DocRoles

set_option doc.verso true

/-!
# Collar weights of face-flat carriers

Gluing estimates near the true faces of a moduli space with corners come with weights $`G \ge 1`
that are only defined, and only locally bounded, on a collar of the faces: on $`0 < x < 2 x_0` for a
collar coordinate $`x`, or on a product collar at a corner. To use them as weights of the face-flat
carrier {name}`TauCeti.FaceFlatCarrier`, whose weights are functions on the whole space bounded on
the compact subsets of the free interior $`U`, they are extended by a cut-off. For a cut-off
$`\vartheta` valued in $`[0, 1]`, equal to $`1` on the closed outer subcollar $`0 < x \le x_0` and
supported in the larger collar, the *global extension* of $`G`
({forward}`TauCeti.collarWeightExtension`) is

$`G' = 1 + \vartheta (G - 1) = (1 - \vartheta) + \vartheta G`.

It equals $`G` where $`\vartheta = 1` ({forward}`TauCeti.collarWeightExtension_of_eq_one`) and $`1`
where $`\vartheta = 0` ({forward}`TauCeti.collarWeightExtension_of_eq_zero`), in particular off the
support of $`\vartheta`. It is at least $`1` wherever $`G` is
({forward}`TauCeti.one_le_collarWeightExtension`), and at most {forward_lean}`max 1 G`
({forward}`TauCeti.collarWeightExtension_le_max`). So it is bounded on every compact subset of the
free interior $`U` as soon as $`G` is bounded on the compact subsets of an open collar $`V`
containing the part of the support of $`\vartheta` in $`U`
({forward}`IsCompact.exists_collarWeightExtension_le`); $`G` may blow up at the faces, where
$`\vartheta = 1`. The truncation $`\vartheta G` would not do: it vanishes off the support of
$`\vartheta`, where the weighted expression would then control nothing.

The *collar weight* ({forward}`TauCeti.collarWeight`) is $`G' \rho^{-m}`, for a function $`\rho`
measuring the distance to the faces, such as the distance $`\operatorname{infEDist}(x, U^c)` to the
complement of the free interior or a product of collar coordinates. It is bounded on the compact
subsets of $`U` where $`\rho^{-1}` is ({forward}`IsCompact.exists_collarWeight_le`), so it is an
admissible weight of the face-flat carrier, and it dominates $`\rho^{-m}`
({forward}`TauCeti.inv_pow_le_collarWeight`), so the elements of the carrier are $`O(\rho^m)` at the
faces ({name}`TauCeti.exists_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`). On the closed outer
subcollar it is $`G \rho^{-m}`, and the elements $`f` of the carrier satisfy the collar estimate
$`G \rho^{-m} |\nabla^j f| \le C \|f\|` there
({forward}`TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le_of_eq_collarWeight`), a
case of the pointwise weighted bound
{name}`TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le`. A function such as
$`\exp (-1 / x)`, flat at the face $`x = 0`, has finite collar suprema for every $`G` of polynomial
growth at the face
({name (scope := "TauCeti.Analysis.SpecialFunctions.SmoothTransition.Flat")}`expNegInvGlue.biSup_mul_inv_pow_mul_eNorm_iteratedDeriv_ne_top`).

## Main definitions

* {forward_lean}`TauCeti.collarWeightExtension ϑ G`: the global extension $`1 + \vartheta (G - 1)`
  of a collar weight.
* {forward_lean}`TauCeti.collarWeight ϑ G ρ m`: the weight $`G' \rho^{-m}` in
  $`\mathbb{R}\ge0\infty`.

## Main results

* {forward}`IsCompact.exists_collarWeightExtension_le`, {forward}`IsCompact.exists_collarWeight_le`:
  the global extension and the collar weight are bounded on compact subsets of the free interior.
* {forward}`TauCeti.exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le_of_eq_collarWeight`: the
  collar estimate on the closed outer subcollar for the elements of the face-flat carrier.

## References

* A. Floer, _The unregularized gradient flow of the symplectic action_, Comm. Pure Appl. Math. 41
  (1988), 775–813, Section 5 (the space $`C_{\varepsilon}` of smooth perturbations).
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.2.
-/

public section

open Set TopologicalSpace
open scoped Distributions NNReal ENNReal

namespace TauCeti

section Extension

variable {X : Type*} {ϑ G : X → ℝ} {x : X}

/-- The *global extension* $`G' = 1 + \vartheta (G - 1)` of a weight {lean}`G` defined on a collar,
for a cut-off {lean}`ϑ`: it equals {lean}`G` where $`\vartheta = 1` and $`1` where $`\vartheta = 0`.
-/
noncomputable def collarWeightExtension (ϑ G : X → ℝ) (x : X) : ℝ :=
  1 + ϑ x * (G x - 1)

theorem collarWeightExtension_apply (ϑ G : X → ℝ) (x : X) :
    collarWeightExtension ϑ G x = 1 + ϑ x * (G x - 1) := (rfl)

/-- The global extension is the combination $`(1 - \vartheta) + \vartheta G`, a convex combination
of $`1` and {lean}`G` when {lean}`ϑ` is valued in $`[0, 1]`. -/
theorem collarWeightExtension_eq_sub_add_mul (ϑ G : X → ℝ) (x : X) :
    collarWeightExtension ϑ G x = 1 - ϑ x + ϑ x * G x := by
  rw [collarWeightExtension_apply]
  ring

/-- Where the cut-off is $`1`, the global extension is the collar weight. -/
@[simp]
theorem collarWeightExtension_of_eq_one (h : ϑ x = 1) : collarWeightExtension ϑ G x = G x := by
  simp [collarWeightExtension_apply, h]

/-- Where the cut-off vanishes, in particular off its support, the global extension is $`1`. -/
@[simp]
theorem collarWeightExtension_of_eq_zero (h : ϑ x = 0) : collarWeightExtension ϑ G x = 1 := by
  simp [collarWeightExtension_apply, h]

/-- The global extension is at least $`1` wherever the cut-off is nonnegative and the collar weight
is at least $`1`. -/
theorem one_le_collarWeightExtension (hϑ : 0 ≤ ϑ x) (hG : 1 ≤ G x) :
    1 ≤ collarWeightExtension ϑ G x := by
  rw [collarWeightExtension_apply]
  nlinarith

/-- For a cut-off valued in $`[0, 1]`, the global extension is at most {lean}`max 1 G`. -/
theorem collarWeightExtension_le_max (hϑ₀ : 0 ≤ ϑ x) (hϑ₁ : ϑ x ≤ 1) :
    collarWeightExtension ϑ G x ≤ max 1 (G x) := by
  rw [collarWeightExtension_eq_sub_add_mul]
  nlinarith [le_max_left 1 (G x), le_max_right 1 (G x)]

end Extension

/-- *The global extension is bounded on compact subsets of the free interior.* Let {lean}`ϑ` be a
cut-off valued in $`[0, 1]` whose support meets the free interior {lean}`U` inside a set {lean}`V`,
such as an open collar of the faces, and {lean}`G` a weight bounded on the compact subsets of
{lean}`V`. Then the global extension $`1 + \vartheta (G - 1)` is bounded on every compact subset of
{lean}`U`. The cut-off may equal $`1` up to the faces, outside {lean}`U`, where {lean}`G` need not
be bounded. -/
theorem _root_.IsCompact.exists_collarWeightExtension_le {X : Type*} [TopologicalSpace X]
    {ϑ G : X → ℝ} {L U V : Set X} (hL : IsCompact L) (hLU : L ⊆ U) (hϑ₀ : ∀ x, 0 ≤ ϑ x)
    (hϑ₁ : ∀ x, ϑ x ≤ 1) (hϑV : tsupport ϑ ∩ U ⊆ V)
    (hG : ∀ L', IsCompact L' → L' ⊆ V → ∃ C, ∀ x ∈ L', G x ≤ C) :
    ∃ C, ∀ x ∈ L, TauCeti.collarWeightExtension ϑ G x ≤ C := by
  obtain ⟨C, hC⟩ := hG _ (hL.inter_right (isClosed_tsupport ϑ))
    (fun x hx ↦ hϑV ⟨hx.2, hLU hx.1⟩)
  refine ⟨max 1 C, fun x hx ↦ ?_⟩
  by_cases hxϑ : x ∈ tsupport ϑ
  · exact (TauCeti.collarWeightExtension_le_max (hϑ₀ x) (hϑ₁ x)).trans
      (max_le_max le_rfl (hC x ⟨hx, hxϑ⟩))
  · rw [TauCeti.collarWeightExtension_of_eq_zero (image_eq_zero_of_notMem_tsupport hxϑ)]
    exact le_max_left _ _

section Weight

variable {X : Type*} {ϑ G : X → ℝ} {ρ : X → ℝ≥0∞} {m : ℕ} {x : X}

/-- The *collar weight* $`G' \rho^{-m}` in $`\mathbb{R}\ge0\infty`, for the global extension
$`G' = 1 + \vartheta (G - 1)` of a weight {lean}`G` defined on a collar
({name}`TauCeti.collarWeightExtension`) and a function {lean}`ρ` measuring the distance to the
faces. It is infinite where {lean}`ρ` vanishes, $`G'` is positive and $`m \ge 1`. -/
noncomputable def collarWeight (ϑ G : X → ℝ) (ρ : X → ℝ≥0∞) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (collarWeightExtension ϑ G x) * (ρ x)⁻¹ ^ m

theorem collarWeight_apply (ϑ G : X → ℝ) (ρ : X → ℝ≥0∞) (m : ℕ) (x : X) :
    collarWeight ϑ G ρ m x = ENNReal.ofReal (collarWeightExtension ϑ G x) * (ρ x)⁻¹ ^ m := (rfl)

/-- Where the cut-off is $`1`, on the closed outer subcollar, the collar weight is $`G \rho^{-m}`.
-/
@[simp]
theorem collarWeight_of_eq_one (h : ϑ x = 1) :
    collarWeight ϑ G ρ m x = ENNReal.ofReal (G x) * (ρ x)⁻¹ ^ m := by
  rw [collarWeight_apply, collarWeightExtension_of_eq_one h]

/-- Where the cut-off vanishes, in particular off its support, the collar weight is $`\rho^{-m}`. -/
@[simp]
theorem collarWeight_of_eq_zero (h : ϑ x = 0) : collarWeight ϑ G ρ m x = (ρ x)⁻¹ ^ m := by
  rw [collarWeight_apply, collarWeightExtension_of_eq_zero h, ENNReal.ofReal_one, one_mul]

/-- The collar weight dominates $`\rho^{-m}` wherever the cut-off is nonnegative and $`G \ge 1`. -/
theorem inv_pow_le_collarWeight (hϑ : 0 ≤ ϑ x) (hG : 1 ≤ G x) :
    (ρ x)⁻¹ ^ m ≤ collarWeight ϑ G ρ m x := by
  rw [collarWeight_apply]
  exact le_mul_of_one_le_left zero_le
    (ENNReal.one_le_ofReal.2 (one_le_collarWeightExtension hϑ hG))

end Weight

/-- *The collar weight is bounded on compact subsets of the free interior.* Let {lean}`ϑ` be a
cut-off valued in $`[0, 1]` whose support meets the free interior {lean}`U` inside {lean}`V`,
{lean}`G` a weight bounded on the compact subsets of {lean}`V`, and $`L \subseteq U` a compact set
on which $`\rho^{-1}` is bounded, as it is for the distance
$`\rho = \operatorname{infEDist}(\cdot, U^c)` to the faces
({name (scope := "TauCeti.Topology.MetricSpace.HausdorffDistance")}`IsCompact.exists_forall_inv_infEDist_le`).
Then the collar weight $`G' \rho^{-m}` is bounded on {lean}`L`. -/
theorem _root_.IsCompact.exists_collarWeight_le {X : Type*} [TopologicalSpace X] {ϑ G : X → ℝ}
    {ρ : X → ℝ≥0∞} {L U V : Set X} (hL : IsCompact L) (hLU : L ⊆ U) (hϑ₀ : ∀ x, 0 ≤ ϑ x)
    (hϑ₁ : ∀ x, ϑ x ≤ 1) (hϑV : tsupport ϑ ∩ U ⊆ V)
    (hG : ∀ L', IsCompact L' → L' ⊆ V → ∃ C, ∀ x ∈ L', G x ≤ C)
    (hρ : ∃ C : ℝ≥0, ∀ x ∈ L, (ρ x)⁻¹ ≤ C) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x ∈ L, TauCeti.collarWeight ϑ G ρ m x ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hL.exists_collarWeightExtension_le hLU hϑ₀ hϑ₁ hϑV hG
  obtain ⟨C₂, hC₂⟩ := hρ
  refine ⟨C₁.toNNReal * C₂ ^ m, fun x hx ↦ ?_⟩
  rw [TauCeti.collarWeight_apply, ENNReal.coe_mul, ENNReal.coe_pow]
  gcongr
  · exact ENNReal.ofReal_le_ofReal (hC₁ x hx)
  · exact hC₂ x hx

section Carrier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] {n : ℕ∞} {K : Compacts E}
  {U V : Set E} {W : ℕ → E → ℝ≥0∞} {ϑ G : E → ℝ} {ρ : E → ℝ≥0∞} {i j m : ℕ}

/-- *The collar estimate on the face-flat carrier.* Suppose that one of the weights of the face-flat
carrier is the collar weight $`G' \rho^{-m}` ({name}`TauCeti.collarWeight`) of a cut-off {lean}`ϑ`
valued in $`[0, 1]` whose support meets the free interior {lean}`U` inside {lean}`V`, of a weight
{lean}`G` bounded on the compact subsets of {lean}`V`, and of a function {lean}`ρ` whose inverse is
bounded on the compact subsets of {lean}`U`. The cut-off may equal $`1` up to the faces, where
{lean}`G` may blow up. Then for every order $`j \le n`, on the closed outer subcollar
$`\{\vartheta = 1\}` the elements $`f` of the carrier satisfy
$`G \rho^{-m} |\nabla^j f| \le C \|f\|_e`, with $`C` independent of $`f`. -/
theorem exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le_of_eq_collarWeight
    (hWi : W i = collarWeight ϑ G ρ m) (hϑ₀ : ∀ x, 0 ≤ ϑ x) (hϑ₁ : ∀ x, ϑ x ≤ 1)
    (hϑV : tsupport ϑ ∩ U ⊆ V) (hG : ∀ L, IsCompact L → L ⊆ V → ∃ C, ∀ x ∈ L, G x ≤ C)
    (hρ : ∀ L, IsCompact L → L ⊆ U → ∃ C : ℝ≥0, ∀ x ∈ L, (ρ x)⁻¹ ≤ C) (hj : j ≤ n) :
    ∃ C : ℝ≥0, ∀ (f : FaceFlatCarrier E F n K U W) (y : E), ϑ y = 1 →
      ENNReal.ofReal (G y) * (ρ y)⁻¹ ^ m *
        ‖iteratedFDeriv ℝ j (faceFlatCarrierMap E F n K U W f) y‖ₑ ≤ C * ‖f‖ₑ := by
  obtain ⟨C, hC⟩ := exists_mul_eNorm_iteratedFDeriv_faceFlatCarrierMap_le (F := F) (K := K)
    (W := W) (i := i) (fun L hL hLU ↦ hWi ▸
      hL.exists_collarWeight_le hLU hϑ₀ hϑ₁ hϑV hG (hρ L hL hLU) m) hj
  refine ⟨C, fun f y hy ↦ ?_⟩
  rw [← collarWeight_of_eq_one hy, ← hWi]
  exact hC f y

end Carrier

end TauCeti
