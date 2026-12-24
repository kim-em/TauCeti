/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of variables in local Sobolev classes on planar sets

Let $`\Phi` be a $`C^1` map on an open set $`\Omega \subseteq \mathbb{C}`, with invertible
derivative on a set $`U \subseteq \Omega` and mapping $`U` into $`V`; $`\Phi` need not be injective.
Precomposition with $`\Phi` maps $`\operatorname{MemWkpLoc}(p, V, k)` into
$`\operatorname{MemWkpLoc}(p, U, k)` for $`k \le 1`, for arbitrary sets $`U` and $`V` reaching their
boundary; by the inverse function theorem $`\Phi` maps $`\operatorname{interior}(U)` into
$`\operatorname{interior}(V)` ({name}`Set.MapsTo.interior_of_contDiffOn`). The local $`L^p`
conditions on $`u \circ \Phi` and on its weak derivative $`Du(\Phi(z)) \circ D\Phi(z)` hold on every
finite-dimensional source ({name}`TauCeti.MemLpLoc.comp_contDiffOn_diffeo`,
{name}`TauCeti.MemLpLoc.comp_fderiv_contDiffOn_diffeo`), and the weak derivative itself comes from
the chain rule {name}`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo` on
$`\operatorname{interior}(U)`.

In particular a $`C^1` diffeomorphism of half-discs preserving the real axis and the upper
half-plane preserves the half-disc classes. For real-affine maps $`z \mapsto A z + b` every order is
preserved, by induction on the order from the first-order formula $`Du(A z + b) \circ A`
({name}`TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_add`). The dilation $`z \mapsto 2 z`
scales the weak derivative of order $`i` by $`2^i`, read on the iterated weak gradients
({forward}`TauCeti.HasWeakFDerivOn.iteratedGradient_comp_two_mul`), and the reflection
$`z \mapsto -\operatorname{conj}(z)` preserves the half-disc classes. The rotation $`z \mapsto i z`
does not preserve the real axis
({name (scope := "TauCeti.Analysis.Complex.Basic")}`TauCeti.not_mapsTo_I_mul_setOf_im_eq_zero`), and
does not preserve the half-disc classes; the counterexample is in
{module -checked}`TauCeti.Analysis.Sobolev.Local.Examples`.

Higher orders for nonlinear $`\Phi` need the multiplication of local Sobolev maps by smooth
coefficients and are not treated here.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.comp_contDiffOn_diffeo`: invariance of the local classes of order at
  most one.
* {forward}`TauCeti.MemWkpLoc.comp_contDiffOn_diffeo_halfPlane`: the half-disc version.
* {forward}`TauCeti.MemLpLoc.comp_continuousLinearEquiv_add`,
  {forward}`TauCeti.MemWkpLoc.comp_continuousLinearEquiv_add`: invariance of local $`L^p` membership
  and of every order under real-affine maps.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1.
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.6.
-/

public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ComplexConjugate

namespace TauCeti

/-! ### Local Sobolev classes on planar sets -/

section Planar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ENNReal} {Φ : ℂ → ℂ} {Ω U V : Set ℂ} {k : ℕ}

/-- *Change of variables in local Sobolev classes of order at most one.* Let {lean}`Φ` be $`C^1` on
an open set $`\Omega \supseteq U`, with invertible derivative on {lean}`U` and mapping {lean}`U`
into {lean}`V`. Then precomposition with {lean}`Φ` maps $`\operatorname{MemWkpLoc}(p, V, k)` into
$`\operatorname{MemWkpLoc}(p, U, k)` for $`k \le 1`. The map {lean}`Φ` need not be injective, and
the sets {lean}`U` and {lean}`V` may reach their boundaries, as half-discs do. On {lean}`interior U`
the weak derivative of $`u \circ \Phi` is given by
{name}`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`. -/
theorem MemWkpLoc.comp_contDiffOn_diffeo {u : ℂ → F} (hk : k ≤ 1) (hu : MemWkpLoc p V k u)
    (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hdet : ∀ z ∈ U, (fderiv ℝ Φ z).det ≠ 0) (hUΩ : U ⊆ Ω) (hmaps : MapsTo Φ U V) :
    MemWkpLoc p U k (fun z => u (Φ z)) := by
  have hint : MapsTo Φ (interior U) (interior V) :=
    hmaps.interior_of_contDiffOn (hΦ.mono hUΩ) le_rfl fun z hz =>
      ⟨(fderiv ℝ Φ z).toContinuousLinearEquivOfDetNeZero (hdet z (interior_subset hz)),
        ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact memWkpLoc_zero_iff.2
      (MemLpLoc.comp_contDiffOn_diffeo (memWkpLoc_zero_iff.1 hu) hΩ hΦ hdet hUΩ hmaps)
  · obtain ⟨hLp, D, hD, hD0⟩ := memWkpLoc_succ_iff.1 hu
    refine memWkpLoc_succ_iff.2 ⟨hLp.comp_contDiffOn_diffeo hΩ hΦ hdet hUΩ hmaps, _, ?_,
      memWkpLoc_zero_iff.2 (MemLpLoc.comp_fderiv_contDiffOn_diffeo (memWkpLoc_zero_iff.1 hD0)
        hΩ hΦ hdet hUΩ hmaps)⟩
    exact hD.comp_contDiffOn_diffeo (hΦ.mono (interior_subset.trans hUΩ))
      (fun z hz => hdet z (interior_subset hz)) (by simpa using hint)

/-- *Change of variables between open planar domains.* For open {lean}`U` and {lean}`V`, a $`C^1`
map with invertible derivative on {lean}`U` and mapping {lean}`U` into {lean}`V` preserves the local
classes of order at most one. -/
theorem MemWkpLoc.comp_contDiffOn_diffeo_of_isOpen {U V : Opens ℂ} {u : ℂ → F} (hk : k ≤ 1)
    (hu : MemWkpLoc p V k u) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ z ∈ (U : Set ℂ), (fderiv ℝ Φ z).det ≠ 0) (hmaps : MapsTo Φ U V) :
    MemWkpLoc p U k (fun z => u (Φ z)) :=
  hu.comp_contDiffOn_diffeo hk U.isOpen hΦ hdet subset_rfl hmaps

/-- *Change of variables on half-discs.* Let {lean}`Φ` be $`C^1` on an open set {lean}`U'`, with
invertible derivative on the closed upper part {lean}`U' ∩ {z | 0 ≤ z.im}`, mapping it into
{lean}`V'`, mapping the real axis into itself and the upper half-plane into the closed upper
half-plane. Then precomposition with {lean}`Φ` maps the half-disc class
$`\operatorname{MemWkpLoc}(p, V' \cap \{0 \le \operatorname{im}\}, k)` into
$`\operatorname{MemWkpLoc}(p, U' \cap \{0 \le \operatorname{im}\}, k)` for $`k \le 1`. -/
theorem MemWkpLoc.comp_contDiffOn_diffeo_halfPlane {U' V' : Set ℂ} {u : ℂ → F} (hk : k ≤ 1)
    (hu : MemWkpLoc p (V' ∩ {z | 0 ≤ z.im}) k u) (hU' : IsOpen U') (hΦ : ContDiffOn ℝ 1 Φ U')
    (hdet : ∀ z ∈ U' ∩ {z | 0 ≤ z.im}, (fderiv ℝ Φ z).det ≠ 0)
    (hmaps : MapsTo Φ (U' ∩ {z | 0 ≤ z.im}) V') (hreal : ∀ z ∈ U', z.im = 0 → (Φ z).im = 0)
    (hupper : ∀ z ∈ U', 0 < z.im → 0 ≤ (Φ z).im) :
    MemWkpLoc p (U' ∩ {z | 0 ≤ z.im}) k (fun z => u (Φ z)) := by
  refine hu.comp_contDiffOn_diffeo hk hU' hΦ hdet inter_subset_left fun z hz => ?_
  refine ⟨hmaps hz, ?_⟩
  rcases (show 0 ≤ z.im from hz.2).lt_or_eq with h | h
  · exact hupper z hz.1 h
  · exact (hreal z hz.1 h.symm).ge

omit [NormedSpace ℝ F] in
/-- Real-affine changes of variables preserve local $`L^p` membership: for {lean}`A : ℂ ≃L[ℝ] ℂ`,
$`b : \mathbb{C}` and $`z \mapsto A z + b` mapping {lean}`U` into {lean}`V`, precomposition maps
$`\operatorname{MemLpLoc}(p, V)` into $`\operatorname{MemLpLoc}(p, U)`. -/
theorem MemLpLoc.comp_continuousLinearEquiv_add {u : ℂ → F} (hu : MemLpLoc p V u)
    (A : ℂ ≃L[ℝ] ℂ) (b : ℂ) (hmaps : MapsTo (fun z => A z + b) U V) :
    MemLpLoc p U (fun z => u (A z + b)) :=
  hu.comp_contDiffOn_diffeo isOpen_univ (A.contDiff.add contDiff_const).contDiffOn
    (fun z _ => by
      rw [fderiv_add_const, A.fderiv]
      exact A.toLinearEquiv.isUnit_det'.ne_zero)
    (subset_univ _) hmaps

/-- *Real-affine changes of variables preserve every order.* For {lean}`A : ℂ ≃L[ℝ] ℂ`,
$`b : \mathbb{C}` and $`z \mapsto A z + b` mapping {lean}`U` into {lean}`V`, precomposition maps
$`\operatorname{MemWkpLoc}(p, V, k)` into $`\operatorname{MemWkpLoc}(p, U, k)`. The first weak
derivative is given by {name}`TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_add`. -/
theorem MemWkpLoc.comp_continuousLinearEquiv_add {u : ℂ → F} (hu : MemWkpLoc p V k u)
    (A : ℂ ≃L[ℝ] ℂ) (b : ℂ) (hmaps : MapsTo (fun z => A z + b) U V) :
    MemWkpLoc p U k (fun z => u (A z + b)) := by
  set Φ : ℂ → ℂ := fun z => A z + b
  have hΦ : ContDiffOn ℝ 1 Φ univ := (A.contDiff.add contDiff_const).contDiffOn
  have hfd : ∀ z, fderiv ℝ Φ z = (A : ℂ →L[ℝ] ℂ) := fun z => by
    simp only [Φ, fderiv_add_const, A.fderiv]
  have hint : MapsTo Φ (interior U) (interior V) :=
    hmaps.interior_of_contDiffOn (hΦ.mono (subset_univ U)) le_rfl fun z _ => ⟨A, (hfd z).symm⟩
  induction k generalizing F with
  | zero =>
    exact memWkpLoc_zero_iff.2 ((memWkpLoc_zero_iff.1 hu).comp_continuousLinearEquiv_add A b hmaps)
  | succ k ih =>
    obtain ⟨hLp, D, hD, hk⟩ := memWkpLoc_succ_iff.1 hu
    have := hD.completeSpace
    refine memWkpLoc_succ_iff.2
      ⟨hLp.comp_continuousLinearEquiv_add A b hmaps,
      fun z => ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip (A : ℂ →L[ℝ] ℂ)) (D (Φ z)), ?_,
      (ih hk).clm_comp _⟩
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, Φ] using
      hD.comp_continuousLinearEquiv_add (U := Opens.interior U) A b (by simpa using hint)

/-! ### Checks -/

/-- The dilation $`z \mapsto 2 z` carries
$`\operatorname{MemWkpLoc}(p, \operatorname{ball}(0, 2), k)` to
$`\operatorname{MemWkpLoc}(p, \operatorname{ball}(0, 1), k)`.
-/
theorem MemWkpLoc.ball_one_comp_two_mul {u : ℂ → F}
    (hu : MemWkpLoc p (Metric.ball 0 2) k u) :
    MemWkpLoc p (Metric.ball 0 1) k (fun z => u (2 * z)) := by
  convert hu.comp_continuousLinearEquiv_add
    (LinearEquiv.smulOfNeZero ℝ ℂ 2 two_ne_zero).toContinuousLinearEquiv 0 ?_ using 2 with z
  · simp [Complex.real_smul]
  · intro z hz
    simp only [Metric.mem_ball, dist_zero_right, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.smulOfNeZero_apply, add_zero, norm_smul, Real.norm_ofNat] at hz ⊢
    linarith

/-- The dilation $`z \mapsto 2 z` scales the first weak derivative by $`2`: if {lean}`Du` is a weak
derivative of {lean}`u` on {lean}`V`, then {lean}`fun z => (2 : ℝ) • Du (2 * z)` is a weak
derivative of $`z \mapsto u (2 z)` on every open set mapped into {lean}`V` by $`z \mapsto 2 z`. -/
theorem HasWeakFDerivOn.comp_two_mul {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {U V : Opens ℂ}
    (hu : HasWeakFDerivOn volume V u Du) (hUV : MapsTo (2 * ·) (U : Set ℂ) V) :
    HasWeakFDerivOn volume U (fun z => u (2 * z)) (fun z => (2 : ℝ) • Du (2 * z)) := by
  set A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ 2 two_ne_zero).toContinuousLinearEquiv
  have hA : ∀ z, A z = 2 * z := fun z => by simp [A, Complex.real_smul]
  have h := hu.comp_continuousLinearEquiv_add (U := U) A 0 fun z hz => by
    simpa [hA] using hUV hz
  convert h using 2 with z
  · simp [hA]
  · ext v
    simp [hA, Complex.real_smul, ← map_smul]

/-- The dilation $`z \mapsto 2 z` scales the first weak derivative by $`2`: if {lean}`Du` is a weak
derivative of {lean}`u` on $`\operatorname{ball}(0, 2)`, then {lean}`fun z => (2 : ℝ) • Du (2 * z)`
is a weak derivative of $`z \mapsto u (2 z)` on $`\operatorname{ball}(0, 1)`. -/
theorem HasWeakFDerivOn.ball_one_comp_two_mul {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F}
    (hu : HasWeakFDerivOn volume ⟨Metric.ball 0 2, Metric.isOpen_ball⟩ u Du) :
    HasWeakFDerivOn volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (fun z => u (2 * z))
      (fun z => (2 : ℝ) • Du (2 * z)) :=
  hu.comp_two_mul fun z hz => by
    simp only [Opens.coe_mk, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_ofNat]
      at hz ⊢
    linarith

/-- *The dilation $`z \mapsto 2 z` scales the weak derivative of order $`i + 1` by $`2^{i + 1}`.*
Let {lean}`u` be real with iterated weak gradients $`G 0, \ldots, G n` on {lean}`V`, in the form of
{name (scope := "TauCeti.Analysis.Sobolev.Local.Wkp")}`TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient`:
the weak derivative of {lean}`u` is {lean}`innerSL ℝ ∘ G 0`, and each $`G(i + 1)` is the weak
derivative of $`G(i)`. Then on every open set mapped into {lean}`V` by $`z \mapsto 2 z`, the map
$`z \mapsto u (2 z)` has the iterated weak gradients $`z \mapsto 2^{i + 1} \cdot G i (2 z)`. -/
theorem HasWeakFDerivOn.iteratedGradient_comp_two_mul {n : ℕ} {u : ℂ → ℝ}
    {G : (i : ℕ) → ℂ → IteratedGradient ℂ i} {U V : Opens ℂ}
    (h0 : HasWeakFDerivOn volume V u fun z => innerSL ℝ (G 0 z))
    (hG : ∀ i < n, HasWeakFDerivOn volume V (G i) (G (i + 1)))
    (hUV : MapsTo (2 * ·) (U : Set ℂ) V) :
    HasWeakFDerivOn volume U (fun z => u (2 * z))
        (fun z => innerSL ℝ ((2 : ℝ) ^ (0 + 1) • G 0 (2 * z))) ∧
      ∀ i < n, HasWeakFDerivOn volume U (fun z => (2 : ℝ) ^ (i + 1) • G i (2 * z))
        fun z => (2 : ℝ) ^ (i + 1 + 1) • G (i + 1) (2 * z) := by
  refine ⟨by simpa using h0.comp_two_mul hUV, fun i hi => ?_⟩
  simpa only [Pi.smul_def, smul_smul, ← pow_succ] using
    ((hG i hi).comp_two_mul hUV).const_smul ((2 : ℝ) ^ (i + 1))

/-- Complex conjugation preserves every local Sobolev class on sets it maps into one another. -/
theorem MemWkpLoc.comp_conj {u : ℂ → F} (hu : MemWkpLoc p V k u)
    (hmaps : MapsTo (conj ·) U V) : MemWkpLoc p U k (fun z => u (conj z)) := by
  simpa using hu.comp_continuousLinearEquiv_add Complex.conjCLE 0 (by simpa using hmaps)

/-- The reflection {lean}`fun z : ℂ => -conj z` across the imaginary axis preserves every local
Sobolev class on sets it maps into one another. -/
theorem MemWkpLoc.comp_neg_conj {u : ℂ → F} (hu : MemWkpLoc p V k u)
    (hmaps : MapsTo (fun z => -conj z) U V) : MemWkpLoc p U k (fun z => u (-conj z)) := by
  simpa using hu.comp_continuousLinearEquiv_add (Complex.conjCLE.trans
    (ContinuousLinearEquiv.neg ℝ)) 0 (by simpa using hmaps)

/-- The reflection {lean}`fun z : ℂ => -conj z` across the imaginary axis preserves the real axis
and the upper half-plane, hence the half-disc classes on the unit half-disc, at every order. -/
theorem MemWkpLoc.halfDisc_comp_neg_conj {u : ℂ → F}
    (hu : MemWkpLoc p (Metric.ball 0 1 ∩ {z | 0 ≤ z.im}) k u) :
    MemWkpLoc p (Metric.ball 0 1 ∩ {z | 0 ≤ z.im}) k (fun z => u (-conj z)) :=
  hu.comp_neg_conj fun z hz => by simpa using hz

end Planar

end TauCeti
