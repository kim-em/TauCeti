/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Multiplication.Higher
import TauCeti.Analysis.Sobolev.Local.Multiplication.HalfDisc
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Sobolev.Local.Locality
import TauCeti.Analysis.Sobolev.Local.Reflection
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc
import TauCeti.Analysis.Sobolev.Local.SmoothCoefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed-exponent products of local Sobolev maps on half-discs at every order

Let $`p > 2`, $`1 < q \le p` and let $`B : F \times G \to H` be continuous bilinear with $`F` and
$`G` finite-dimensional. For every $`i \ge 1`, if $`f \in W^{i,p}_{\mathrm{loc}}` and
$`g \in W^{i,q}_{\mathrm{loc}}` on the relatively open set
$`\Omega \cap \{0 \le \operatorname{im}\}` of the closed upper half-plane, then
$`B(f, g) \in W^{i,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})`. At $`q = p` this is
the algebra property of $`W^{i,p}_{\mathrm{loc}}` on half-discs under continuous bilinear maps. This
carries {name}`TauCeti.MemWkpLoc.bilin_succ` from open planar domains to half-discs.

Exponents $`q > p` are also allowed for fields of linear maps when the coefficient has one more
derivative: if $`f \in W^{\ell-1,p}_{\mathrm{loc}}` with $`p > 2`, $`g \in W^{r+1,q}_{\mathrm{loc}}`
with $`1 < q`, $`r + 2 \le \mathcal{l}`, and $`(r + 2) - 2/q \le \mathcal{l} - 2/p`, then
$`z \mapsto f(z)(g(z)) \in W^{r+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})`.

Near a boundary point of a pseudoholomorphic curve with boundary, the curve is modelled on a
half-disc, and the boundary bootstrap multiplies the map and its derivatives by coefficient
fields in the same local Sobolev classes, up to the real axis.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.bilin_succ_halfPlane`: mixed-exponent products at every positive
  order.
* {forward}`TauCeti.MemWkpLoc.clm_apply_succ_halfPlane`: the field form $`z \mapsto A(z)(u(z))`.
* {forward}`TauCeti.MemWkpLoc.compL_succ_halfPlane`: the composition form
  $`z \mapsto A(z) \circ C(z)`.
* {forward}`TauCeti.MemWkpLoc.bilin_of_memWkpLoc_succ_halfPlane`: products of a
  $`W^{k,p}_{\mathrm{loc}}` map with a $`W^{k+1,q}_{\mathrm{loc}}` map are in
  $`W^{k,q}_{\mathrm{loc}}`, for every $`k \ge 0`.
* {forward}`TauCeti.MemWkpLoc.clm_apply_succ_halfPlane_of_admissible`: the field form in the
  admissible exponent range $`(r + 2) - 2/q \le \mathcal{l} - 2/p`, including $`q > p`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Proposition B.1.19.
-/

public noncomputable section

open Set TopologicalSpace Metric
open scoped ENNReal NNReal

namespace TauCeti

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Opens ℂ} {p q : ℝ≥0}

/-- *Mixed-exponent products on half-discs at every positive order.* For $`p > 2` and
$`1 < q \le p`, the product of a $`W^{k+1,p}_{\mathrm{loc}}` map with a $`W^{k+1,q}_{\mathrm{loc}}`
map on $`\Omega \cap \{0 \le \operatorname{im}\}`, both with finite-dimensional values, is in
$`W^{k+1,q}_{\mathrm{loc}}` there. At $`q = p` this is the algebra property of
$`W^{k+1,p}_{\mathrm{loc}}` on half-discs under continuous bilinear maps. -/
theorem MemWkpLoc.bilin_succ_halfPlane [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H) (hp : 2 < p)
    (hq : 1 < q) (hqp : q ≤ p) {k : ℕ} {f : ℂ → F} {g : ℂ → G}
    (hf : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) f)
    (hg : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) g) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => B (f z) (g z)) := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq.le
  have hp1 : (1 : ℝ≥0∞) ≤ p := hq1.trans (by exact_mod_cast hqp)
  refine inter_setOf_im_nonneg_induction (MemWkpLoc q · (k + 1) fun z => B (f z) (g z))
    memWkpLoc_iff_locally.2
    ((hf.mono Ω.coe_upperHalf_subset).bilin_succ B hp hq hqp (hg.mono Ω.coe_upperHalf_subset))
    fun x r _ hΩ => ?_
  exact MemWkpLoc.congr_mono
    (MemWkpLoc.bilin_succ (Ω := ⟨_, isOpen_ball⟩) B hp hq hqp
      (MemWkpLoc.planarReflection_higherReflectionCoeff_ball hp1 x r
        (hf.mono (inter_subset_inter_left _ hΩ)))
      (MemWkpLoc.planarReflection_higherReflectionCoeff_ball hq1 x r
        (hg.mono (inter_subset_inter_left _ hΩ))))
    (fun z hz => by simp [planarReflection_of_nonneg _ _ hz.2]) inter_subset_left

/-- *Coefficient fields acting on local Sobolev maps on half-discs.* For $`p > 2` and
$`1 < q \le p`, a coefficient field
$`A \in W^{k+1,p}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})` with values in continuous
$`\mathbb{R}`-linear maps from $`F` to $`G` applied to a map
$`u \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\}; F)` gives
$`z \mapsto A(z)(u(z)) \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\}; G)`. -/
theorem MemWkpLoc.clm_apply_succ_halfPlane (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p) {k : ℕ}
    {A : ℂ → F →L[ℝ] G} {u : ℂ → F}
    (hA : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) A)
    (hu : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => A z (u z)) :=
  hA.bilin_succ_halfPlane (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hp hq hqp hu

/-- *Composition of local Sobolev fields of linear maps on half-discs.* For $`p > 2` and
$`1 < q \le p`, if $`A \in W^{k+1,p}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})` with
values in continuous $`\mathbb{R}`-linear maps from $`G` to $`H` and
$`C \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})` with values in continuous
$`\mathbb{R}`-linear maps from $`F` to $`G`, then
$`z \mapsto A(z) \circ C(z) \in W^{k+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})`
with values in continuous $`\mathbb{R}`-linear maps from $`F` to $`H`. -/
theorem MemWkpLoc.compL_succ_halfPlane [FiniteDimensional ℝ H] (hp : 2 < p) (hq : 1 < q)
    (hqp : q ≤ p) {k : ℕ} {A : ℂ → G →L[ℝ] H} {C : ℂ → F →L[ℝ] G}
    (hA : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) A)
    (hC : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) C) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) (fun z => (A z).comp (C z)) :=
  hA.bilin_succ_halfPlane (ContinuousLinearMap.compL ℝ F G H) hp hq hqp hC

/-- *Mixed-exponent products losing one order on half-discs.* For $`p > 2` and $`1 < q \le p`, the
product of a $`W^{k,p}_{\mathrm{loc}}` map with a $`W^{k+1,q}_{\mathrm{loc}}` map on
$`\Omega \cap \{0 \le \operatorname{im}\}`, both with finite-dimensional values, is in
$`W^{k,q}_{\mathrm{loc}}` there, for every $`k \ge 0`. At $`k = 0` this is the order-zero product
{name}`TauCeti.MemLpLoc.bilin_of_memWkpLoc_halfPlane`; for $`k \ge 1` it follows from
{name}`TauCeti.MemWkpLoc.bilin_succ_halfPlane`. -/
theorem MemWkpLoc.bilin_of_memWkpLoc_succ_halfPlane [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H)
    (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p) {k : ℕ} {f : ℂ → F} {g : ℂ → G}
    (hf : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k f)
    (hg : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) g) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k (fun z => B (f z) (g z)) := by
  cases k with
  | zero =>
    let _ : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq.le⟩
    exact memWkpLoc_zero_iff.2 (hf.memLpLoc.bilin_of_memWkpLoc_halfPlane B hp hqp hg)
  | succ k => exact hf.bilin_succ_halfPlane B hp hq hqp hg.of_succ

/-- *Admissible products on half-discs.* Let $`2 < p`, $`1 < q`, $`r + 2 \le \mathcal{l}` and
$`(r + 2) - 2/q \le \mathcal{l} - 2/p`. If
$`f \in W^{\ell-1,p}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})` with values in
continuous $`\mathbb{R}`-linear maps from $`F` to $`G` and
$`g \in W^{r+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\}; F)`, then
$`z \mapsto f(z)(g(z)) \in W^{r+1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\}; G)`. -/
theorem MemWkpLoc.clm_apply_succ_halfPlane_of_admissible {ℓ r : ℕ}
    {f : ℂ → F →L[ℝ] G} {g : ℂ → F}
    (hp : 2 < p) (hq : 1 < q) (hrℓ : r + 2 ≤ ℓ)
    (had : ((r : ℝ) + 2) - 2 / (q : ℝ) ≤ (ℓ : ℝ) - 2 / (p : ℝ))
    (hf : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (ℓ - 1) f)
    (hg : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (r + 1) g) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (r + 1) (fun z ↦ f z (g z)) := by
  -- For `q ≤ p` the same-order product applies. For `q > p`, admissibility forces `r + 2 < ℓ`,
  -- so Morrey's inequality gives a `C^{r+1}` coefficient up to the real axis.
  by_cases hqp : q ≤ p
  · exact (hf.of_le (show r + 1 ≤ ℓ - 1 by omega)).clm_apply_succ_halfPlane hp hq hqp hg
  · have hlt : r + 2 < ℓ := by
      by_contra! hle
      have heq : ℓ = r + 2 := le_antisymm hle hrℓ
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p from zero_lt_two.trans hp)
      have hltpq : (p : ℝ) < q := by exact_mod_cast lt_of_not_ge hqp
      have hdiv : 2 / (q : ℝ) < 2 / (p : ℝ) := div_lt_div_of_pos_left (by norm_num) hp0 hltpq
      rw [heq, Nat.cast_add, Nat.cast_ofNat] at had
      linarith
    obtain ⟨U, hU, -, f', hf', hff'⟩ :=
      (hf.of_le (show r + 2 ≤ ℓ - 1 by omega)).exists_contDiffOn_ae_eq_inter_setOf_im_nonneg
        (by exact_mod_cast hp)
    exact (hg.contDiffOn_clm_apply hf' le_rfl hU).congr_ae
      (hff'.symm.mono fun z hz ↦ congrArg (fun L : F →L[ℝ] G ↦ L (g z)) hz)

end TauCeti
