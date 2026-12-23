/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and inverses of Sobolev maps into a closed subgroup of $`U(n)`

Let $`G` be a closed subgroup of the unitary group $`U(n)`. Elements of the Sobolev classes
$`G^{k,p}(\Omega)` and $`G^{k,p}_{\mathrm{loc}}(\Omega)` ({name}`ClosedSubgroup.MemWkp`,
{name}`ClosedSubgroup.MemWkpLoc`) take values in $`G` only almost everywhere, and at the critical
exponent they need not be continuous. This file shows that the group operations of $`G` act on them,
and computes the weak derivatives of products and inverses.

* Inversion $`O \mapsto O^{-1}` preserves $`G^{k,p}` and $`G^{k,p}_{\mathrm{loc}}` for every $`k`
  and $`p` ({forward}`ClosedSubgroup.MemWkp.inv`, {forward}`ClosedSubgroup.MemWkpLoc.inv`). Almost
  everywhere $`O^{-1}` is the conjugate transpose $`O^{\mathsf{H}}`, and the conjugate transpose is
  a real-linear isometry of the matrices.
* For $`p > 1` the pointwise product preserves $`G^{1,p}` and $`G^{1,p}_{\mathrm{loc}}`
  ({forward}`ClosedSubgroup.MemWkp.mul`, {forward}`ClosedSubgroup.MemWkpLoc.mul`).
* For $`p > 1`, the weak derivatives of products and inverses of elements of
  $`G^{1,p}_{\mathrm{loc}}`, and so of $`G^{k,p}_{\mathrm{loc}}` for every $`k \ge 1`, are given by
  the Leibniz rule $`\partial_v(O_1 O_2) = (\partial_v O_1) O_2 + O_1 \partial_v O_2`
  ({forward}`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`) and by
  $`\partial_v(O^{-1}) = -O^{-1} (\partial_v O) O^{-1}`
  ({forward}`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_inv`).
* Consequently the right Maurer–Cartan forms $`O;v = (\partial_v O) O^{-1}`, formed with weak
  derivatives, satisfy almost everywhere the identities
  $`(O_1 O_2);v = O_1;v + \operatorname{Ad}(O_1)(O_2;v)`
  ({forward}`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mul`) and
  $`(O^{-1});v = -\operatorname{Ad}(O^{-1})(O;v)`
  ({forward}`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_inv`), the Sobolev counterparts of
  {name (scope := "TauCeti.Analysis.PDE.YangMills.GaugeIdentities")}`TauCeti.rightMaurerCartan_mul`
  and
  {name (scope := "TauCeti.Analysis.PDE.YangMills.GaugeIdentities")}`TauCeti.rightMaurerCartan_ringInverse`
  for smooth maps.

The only property of the values used is that they are unitary, hence bounded, so that the
Leibniz rule for weak derivatives applies with a bounded factor
({name}`TauCeti.HasWeakFDerivOn.bilin_of_memLp_top`); that rule asks for derivatives in $`L^p` with
$`p > 1`, which covers the critical exponents $`p = d / k`, $`1 \le k < d`. At order one the two
terms of the Leibniz rule are products of an $`L^p` derivative and a bounded factor, so the product
stays in $`G^{1,p}`. At orders $`k \ge 2` the Leibniz rule produces products of intermediate
derivatives of both factors, and membership of the product in $`G^{k,p}` at the critical exponent
$`p = d / k` rests on the Sobolev embeddings of these derivatives; this file treats the product at
order one.

## Main declarations

* {forward}`ClosedSubgroup.MemWkp.inv`, {forward}`ClosedSubgroup.MemWkpLoc.inv`: inverses.
* {forward}`ClosedSubgroup.MemWkp.mul`, {forward}`ClosedSubgroup.MemWkpLoc.mul`: products at order
  one.
* {forward}`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`,
  {forward}`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_inv`: the weak derivatives of products and
  inverses.
* {forward}`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mul`,
  {forward}`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_inv`: the right Maurer–Cartan identities
  almost everywhere.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemmas 3.1, 3.3
  and 3.4).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {k : ℕ} {p : ℝ≥0∞} {Ω : Opens E}
  {O O₁ O₂ : E → Matrix n n 𝕜} {μ : Measure E}

/-! ### Inverses -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The product of two maps with values in {lean}`G` almost everywhere has values in {lean}`G`
almost everywhere. -/
private theorem ae_mul_mem_image {ν : Measure E}
    (h₁ : ∀ᵐ x ∂ν, O₁ x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (h₂ : ∀ᵐ x ∂ν, O₂ x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ∀ᵐ x ∂ν, (O₁ * O₂) x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G := by
  filter_upwards [h₁, h₂] with x using mul_mem_image_coe_matrix

/-- The inverse of an element of $`G^{k,p}_{\mathrm{loc}}(\Omega)` agrees almost everywhere on
{lean}`Ω` with its conjugate transpose. -/
private theorem MemWkpLoc.inv_ae_eq_star (h : G.MemWkpLoc k p Ω O μ) :
    (fun x => star (O x)) =ᵐ[μ.restrict Ω] O⁻¹ :=
  h.ae_mem.mono fun _ ⟨g, _, hg⟩ => by
    simp only [Pi.inv_apply, ← hg, Matrix.UnitaryGroup.coe_nonsing_inv]

section Inv

variable [OpensMeasurableSpace E]

/-- *Inverses in $`G^{k,p}`.* If $`O \in G^{k,p}(\Omega)`, then $`O^{-1} \in G^{k,p}(\Omega)`. -/
theorem MemWkp.inv (h : G.MemWkp k p Ω O μ) : G.MemWkp k p Ω O⁻¹ μ :=
  memWkp_iff.2 ⟨(h.memWkp.clm_comp
      (starL' ℝ : Matrix n n 𝕜 ≃L[ℝ] Matrix n n 𝕜).toContinuousLinearMap).congr_ae
      h.memWkpLoc.inv_ae_eq_star,
    h.ae_mem.mono fun _ => inv_mem_image_coe_matrix⟩

/-- *Inverses in $`G^{k,p}_{\mathrm{loc}}`.* If $`O \in G^{k,p}_{\mathrm{loc}}(\Omega)`, then
$`O^{-1} \in G^{k,p}_{\mathrm{loc}}(\Omega)`. -/
theorem MemWkpLoc.inv (h : G.MemWkpLoc k p Ω O μ) : G.MemWkpLoc k p Ω O⁻¹ μ :=
  memWkpLoc_iff.2 ⟨fun _ hW hWΩ => (h.memWkp_of_isCompact_closure hW hWΩ).inv.memWkp,
    h.ae_mem.mono fun _ => inv_mem_image_coe_matrix⟩

end Inv

/-! ### Weak derivatives of products and inverses -/

section WeakDeriv

-- The weak derivatives are bound without a type ascription, so that they get their type from
-- `TauCeti.HasWeakFDerivOn`: their codomain then carries the topology of the operator norm, as
-- `ContinuousLinearMap.precompL` and `ContinuousLinearMap.mulLeftRight` require. The plain
-- `E →L[ℝ] Matrix n n 𝕜` would elaborate with the product topology of the matrices, which is
-- equal to it but not reducibly so.
variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- *The Leibniz rule in $`G^{1,p}_{\mathrm{loc}}`.* For $`p > 1`, if
$`O_1, O_2 \in G^{1,p}_{\mathrm{loc}}(\Omega)` have weak derivatives {lean}`D₁` and {lean}`D₂`, then
$`O_1 O_2` has weak derivative $`v \mapsto D_1(v) O_2 + O_1 D_2(v)` on {lean}`Ω`. This applies to
$`G^{k,p}_{\mathrm{loc}}(\Omega) \subseteq G^{1,p}_{\mathrm{loc}}(\Omega)` for every $`k \ge 1`. -/
theorem MemWkpLoc.hasWeakFDerivOn_mul (h₁ : G.MemWkpLoc 1 p Ω O₁ μ) (h₂ : G.MemWkpLoc 1 p Ω O₂ μ)
    (hp : 1 < p) {D₁ D₂} (hD₁ : TauCeti.HasWeakFDerivOn μ Ω O₁ D₁)
    (hD₂ : TauCeti.HasWeakFDerivOn μ Ω O₂ D₂) :
    TauCeti.HasWeakFDerivOn μ Ω (O₁ * O₂) fun x =>
      (mul ℝ (Matrix n n 𝕜)).precompL E (D₁ x) (O₂ x) +
        (mul ℝ (Matrix n n 𝕜)).precompR E (O₁ x) (D₂ x) := by
  -- The bilinear Leibniz rule is stated for `x ↦ mul ℝ _ (O₁ x) (O₂ x)`, which is `O₁ * O₂`.
  have hmul : (fun x => mul ℝ (Matrix n n 𝕜) (O₁ x) (O₂ x)) = O₁ * O₂ :=
    funext fun x => by rw [mul_apply', Pi.mul_apply]
  rw [← hmul]
  exact hD₁.bilin_of_memLp_top (mul ℝ (Matrix n n 𝕜)) hp hD₂
    (fun _ _ hKΩ => h₁.memLp_top.mono_measure (Measure.restrict_mono_set μ hKΩ))
    (fun _ hK hKΩ => TauCeti.memLpLoc_iff.1
      ((h₁.memW1pLoc le_rfl).memLpLoc_of_hasWeakFDerivOn hD₁) _ hKΩ hK)
    (fun _ _ hKΩ => h₂.memLp_top.mono_measure (Measure.restrict_mono_set μ hKΩ))
    (fun _ hK hKΩ => TauCeti.memLpLoc_iff.1
      ((h₂.memW1pLoc le_rfl).memLpLoc_of_hasWeakFDerivOn hD₂) _ hKΩ hK)

/-- *The weak derivative of the inverse in $`G^{1,p}_{\mathrm{loc}}`.* For $`p > 1`, if
$`O \in G^{1,p}_{\mathrm{loc}}(\Omega)` has weak derivative {lean}`D`, then $`O^{-1}` has weak
derivative $`v \mapsto -O^{-1} D(v) O^{-1}` on {lean}`Ω`. -/
theorem MemWkpLoc.hasWeakFDerivOn_inv (h : G.MemWkpLoc 1 p Ω O μ) (hp : 1 < p)
    {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    TauCeti.HasWeakFDerivOn μ Ω O⁻¹ fun x =>
      -(mulLeftRight ℝ (Matrix n n 𝕜) (O x)⁻¹ (O x)⁻¹ ∘L D x) := by
  -- Differentiating `O O⁻¹ = 1` determines a weak derivative `D'` of `O⁻¹` through `D`.
  obtain ⟨D', hD', -⟩ := (h.inv.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  have h1 : TauCeti.HasWeakFDerivOn μ Ω (O * O⁻¹) fun _ => 0 :=
    (TauCeti.hasWeakFDerivOn_const (1 : Matrix n n 𝕜)).congr_ae <| h.ae_mem.mono fun x hx =>
      (Matrix.mul_nonsing_inv _ (isUnit_det_of_mem_image_coe_matrix hx)).symm
  refine hD'.congr_ae_deriv ?_
  filter_upwards [(h.hasWeakFDerivOn_mul h.inv hp hD hD').ae_eq h1, h.ae_mem] with x hx hOx
  ext1 v
  have hv := congrArg (· v) hx
  simp only [Pi.inv_apply, add_apply, precompL_apply, precompR_apply, compL_apply, comp_apply,
    mul_apply', zero_apply] at hv
  -- From `(D v) O⁻¹ + O (D' v) = 0`, multiply on the left by `O⁻¹`.
  rw [← Matrix.one_mul (D' x v),
    ← Matrix.nonsing_inv_mul _ (isUnit_det_of_mem_image_coe_matrix hOx), Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_right hv]
  simp only [neg_apply, comp_apply, mulLeftRight_apply, Matrix.mul_neg, Matrix.mul_assoc]

/-- *The Maurer–Cartan form of a product, almost everywhere.* For $`p > 1`, let
$`O_1, O_2 \in G^{1,p}_{\mathrm{loc}}(\Omega)` have weak derivatives {lean}`D₁`, {lean}`D₂`, and let
{lean}`D` be a weak derivative of $`O_1 O_2`. Then the right Maurer–Cartan forms satisfy
$`(O_1 O_2);v = O_1;v + \operatorname{Ad}(O_1)(O_2;v)` almost everywhere on {lean}`Ω`, that is,
$`(D v) (O_1 O_2)^{-1} = (D_1 v) O_1^{-1} + O_1 ((D_2 v) O_2^{-1}) O_1^{-1}`. -/
theorem MemWkpLoc.ae_rightMaurerCartan_mul (h₁ : G.MemWkpLoc 1 p Ω O₁ μ)
    (h₂ : G.MemWkpLoc 1 p Ω O₂ μ) (hp : 1 < p) {D₁ D₂ D}
    (hD₁ : TauCeti.HasWeakFDerivOn μ Ω O₁ D₁) (hD₂ : TauCeti.HasWeakFDerivOn μ Ω O₂ D₂)
    (hD : TauCeti.HasWeakFDerivOn μ Ω (O₁ * O₂) D) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D x v * (O₁ x * O₂ x)⁻¹ =
      D₁ x v * (O₁ x)⁻¹ + O₁ x * (D₂ x v * (O₂ x)⁻¹) * (O₁ x)⁻¹ := by
  filter_upwards [hD.ae_eq (h₁.hasWeakFDerivOn_mul h₂ hp hD₁ hD₂), h₂.ae_mem] with x hx hO₂ v
  rw [hx]
  simp only [add_apply, precompL_apply, precompR_apply, compL_apply, comp_apply, mul_apply',
    Matrix.mul_inv_rev, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_of_mem_image_coe_matrix hO₂)]

/-- *The Maurer–Cartan form of the inverse, almost everywhere.* For $`p > 1`, let
$`O \in G^{1,p}_{\mathrm{loc}}(\Omega)` have weak derivative {lean}`D`, and let {lean}`D'` be a weak
derivative of $`O^{-1}`. Then the right Maurer–Cartan forms satisfy
$`(O^{-1});v = -\operatorname{Ad}(O^{-1})(O;v)` almost everywhere on {lean}`Ω`, that is,
$`(D' v) (O^{-1})^{-1} = -O^{-1} ((D v) O^{-1}) O`. -/
theorem MemWkpLoc.ae_rightMaurerCartan_inv (h : G.MemWkpLoc 1 p Ω O μ) (hp : 1 < p)
    {D D'} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hD' : TauCeti.HasWeakFDerivOn μ Ω O⁻¹ D') :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D' x v * ((O x)⁻¹)⁻¹ = -((O x)⁻¹ * (D x v * (O x)⁻¹) * O x) := by
  filter_upwards [hD'.ae_eq (h.hasWeakFDerivOn_inv hp hD), h.ae_mem] with x hx hOx v
  rw [hx, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_mem_image_coe_matrix hOx)]
  simp only [neg_apply, comp_apply, mulLeftRight_apply, Matrix.neg_mul, Matrix.mul_assoc]

end WeakDeriv

/-! ### Products at order one -/

section Mul

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- *Products in $`G^{1,p}`.* For $`p > 1`, if $`O_1, O_2 \in G^{1,p}(\Omega)`, then
$`O_1 O_2 \in G^{1,p}(\Omega)`. -/
theorem MemWkp.mul (h₁ : G.MemWkp 1 p Ω O₁ μ) (h₂ : G.MemWkp 1 p Ω O₂ μ) (hp : 1 < p) :
    G.MemWkp 1 p Ω (O₁ * O₂) μ := by
  obtain ⟨D₁, hD₁p, hD₁⟩ := h₁.memWkp.exists_memLp_hasWeakFDerivOn (k := 0)
  obtain ⟨D₂, hD₂p, hD₂⟩ := h₂.memWkp.exists_memLp_hasWeakFDerivOn (k := 0)
  -- The product `O₁ * O₂` is the image of `(O₁, O₂)` under the bilinear map `mul ℝ _`.
  have hmul : (fun x => ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (O₁ x) (O₂ x)) = O₁ * O₂ :=
    funext fun x => by rw [mul_apply', Pi.mul_apply]
  -- Both terms of the Leibniz rule are products of an `Lᵖ` derivative and a bounded factor.
  refine memWkp_iff.2 ⟨(h₁.memWkpLoc.hasWeakFDerivOn_mul h₂.memWkpLoc hp hD₁ hD₂).memWkp_one
    (hmul ▸ (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).memLp_of_bilin p h₁.memWkp.memLp
      h₂.memLp_top)
    ((((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompL E).memLp_of_bilin p hD₁p
      h₂.memLp_top).add
      (((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).precompR E).memLp_of_bilin p h₁.memLp_top
        hD₂p)),
    ae_mul_mem_image h₁.ae_mem h₂.ae_mem⟩

/-- *Products in $`G^{1,p}_{\mathrm{loc}}`.* For $`p > 1`, if
$`O_1, O_2 \in G^{1,p}_{\mathrm{loc}}(\Omega)`, then $`O_1 O_2 \in G^{1,p}_{\mathrm{loc}}(\Omega)`.
-/
theorem MemWkpLoc.mul (h₁ : G.MemWkpLoc 1 p Ω O₁ μ) (h₂ : G.MemWkpLoc 1 p Ω O₂ μ) (hp : 1 < p) :
    G.MemWkpLoc 1 p Ω (O₁ * O₂) μ :=
  memWkpLoc_iff.2 ⟨fun _ hW hWΩ => ((h₁.memWkp_of_isCompact_closure hW hWΩ).mul
      (h₂.memWkp_of_isCompact_closure hW hWΩ) hp).memWkp,
    ae_mul_mem_image h₁.ae_mem h₂.ae_mem⟩

end Mul

end ClosedSubgroup
