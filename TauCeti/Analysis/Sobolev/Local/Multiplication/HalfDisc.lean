/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Multiplication
import TauCeti.Analysis.Sobolev.Local.Locality
import TauCeti.Analysis.Sobolev.Local.Reflection
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed-exponent products of local Sobolev maps on half-discs

Let $`p > 2`, $`1 \le q \le p` (with $`1 < q` at order one) and let $`B : F \times G \to H` be
continuous bilinear with $`G` finite-dimensional. This file carries the order-zero and order-one
mixed-exponent product theorems of {module}`TauCeti.Analysis.Sobolev.Local.Multiplication` from an
open planar domain $`\Omega` to the relatively open set $`\Omega \cap \{0 \le \operatorname{im}\}`
of the closed upper half-plane, with $`L^p` bounds up to the real axis.

Near a boundary point of a pseudoholomorphic curve with boundary, the curve is modelled on a
half-disc, and elliptic bootstrapping must control nonlinear terms that are bilinear in the map and
its derivatives, in local Sobolev classes whose bounds reach the real axis. These theorems supply
that control: a product of an $`L^p_{\mathrm{loc}}` factor with a $`W^{1,q}_{\mathrm{loc}}` factor
stays in $`L^q_{\mathrm{loc}}`, and a product of $`W^{1,p}_{\mathrm{loc}}` and
$`W^{1,q}_{\mathrm{loc}}` factors stays in $`W^{1,q}_{\mathrm{loc}}`, all up to the boundary,
provided the $`W^{1,p}_{\mathrm{loc}}` factor is also in $`L^\infty_{\mathrm{loc}}`. Products of
finite-dimensional factors at every positive order, including order one, are
{name (scope := "TauCeti.Analysis.Sobolev.Local.Multiplication.HalfDisc.Higher")}`TauCeti.MemWkpLoc.bilin_succ_halfPlane`.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.memLpLoc_of_holderTriple_halfPlane`: the local gain of integrability
  $`W^{1,q} \subset L^r` with $`1/p + 1/r = 1/q`.
* {forward}`TauCeti.MemLpLoc.bilin_of_memWkpLoc_halfPlane`: order zero,
  $`L^p \cdot W^{1,q} \subset L^q`.
* {forward}`TauCeti.MemWkpLoc.bilin_of_memLpLoc_top_halfPlane`: order one,
  $`W^{1,p} \cdot W^{1,q} \subset W^{1,q}` for a first factor that is also in
  $`L^\infty_{\mathrm{loc}}`.

## Implementation notes

Near a point of the real axis, both factors on a disc centred on the axis are extended across the
axis by the even reflection, {name}`TauCeti.MemWkpLoc.planarReflection_higherReflectionCoeff_ball`,
the interior theorem is applied on the disc, and the result is restricted back to the half-disc by
{name}`TauCeti.MemLpLoc.congr_mono` or {name}`TauCeti.MemWkpLoc.congr_mono`, since the reflection
agrees with the original map there. Near a point off the axis the interior theorem applies directly.
{name}`TauCeti.inter_setOf_im_nonneg_induction` glues the two cases.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Proposition B.1.19.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Opens ℂ} {p q : ℝ≥0}

/-- *Local gain of integrability on half-discs.* For $`p > 2` and $`1 \le q \le p`, a map in
$`W^{1,q}_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})` with finite-dimensional values is
in $`L^r_{\mathrm{loc}}(\Omega \cap \{0 \le \operatorname{im}\})` for $`1/p + 1/r = 1/q`, with
bounds up to the real axis. -/
theorem MemWkpLoc.memLpLoc_of_holderTriple_halfPlane (hp : 2 < p) [Fact (1 ≤ (q : ℝ≥0∞))]
    {r : ℝ≥0∞} [ENNReal.HolderTriple p r q] {g : ℂ → G}
    (hg : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 g) :
    MemLpLoc r ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g := by
  have hqp : q ≤ p := ENNReal.coe_le_coe.1 (ENNReal.HolderTriple.le p r q)
  refine inter_setOf_im_nonneg_induction (MemLpLoc r · g) memLpLoc_iff_locally.2
    ((hg.mono Ω.coe_upperHalf_subset).memLpLoc_of_holderTriple hp hqp)
    fun x r _ hΩ => ?_
  exact (MemWkpLoc.memLpLoc_of_holderTriple (Ω := ⟨_, isOpen_ball⟩) hp hqp
      (MemWkpLoc.planarReflection_higherReflectionCoeff_ball Fact.out x r
        (hg.mono (inter_subset_inter_left _ hΩ)))).congr_mono
    (fun z hz => (planarReflection_of_nonneg _ _ hz.2).symm) inter_subset_left

/-- *Order-zero mixed products on half-discs.* For $`p > 2` and $`1 \le q \le p`, the product of a
locally $`L^p` map with a $`W^{1,q}_{\mathrm{loc}}` map with finite-dimensional values on
$`\Omega \cap \{0 \le \operatorname{im}\}` is locally $`L^q` there, with bounds up to the real axis.
-/
theorem MemLpLoc.bilin_of_memWkpLoc_halfPlane (B : F →L[ℝ] G →L[ℝ] H) (hp : 2 < p)
    (hqp : q ≤ p) [Fact (1 ≤ (q : ℝ≥0∞))] {f : ℂ → F} {g : ℂ → G}
    (hf : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) f)
    (hg : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 g) :
    MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (fun z => B (f z) (g z)) := by
  refine inter_setOf_im_nonneg_induction (MemLpLoc q · fun z => B (f z) (g z))
    memLpLoc_iff_locally.2
    ((hf.mono_set Ω.coe_upperHalf_subset).bilin_of_memWkpLoc B hp hqp
      (hg.mono Ω.coe_upperHalf_subset)) fun x r _ hΩ => ?_
  exact (MemLpLoc.bilin_of_memWkpLoc (Ω := ⟨_, isOpen_ball⟩) B hp hqp
      ((hf.mono_set (inter_subset_inter_left _ hΩ)).planarReflection_ball x r
        (higherReflectionCoeff 1))
      (MemWkpLoc.planarReflection_higherReflectionCoeff_ball Fact.out x r
        (hg.mono (inter_subset_inter_left _ hΩ)))).congr_mono
    (fun z hz => by simp [planarReflection_of_nonneg _ _ hz.2]) inter_subset_left

/-- *Order-one mixed products on half-discs.* For $`p > 2` and $`1 < q \le p`, the product of a
locally bounded $`W^{1,p}_{\mathrm{loc}}` map with a $`W^{1,q}_{\mathrm{loc}}` map with
finite-dimensional values on $`\Omega \cap \{0 \le \operatorname{im}\}` is in
$`W^{1,q}_{\mathrm{loc}}` there, with bounds up to the real axis. -/
theorem MemWkpLoc.bilin_of_memLpLoc_top_halfPlane [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H)
    (hp : 2 < p) (hq : 1 < q) (hqp : q ≤ p) {f : ℂ → F} {g : ℂ → G}
    (hf : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 f)
    (hfi : MemLpLoc ∞ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) f)
    (hg : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 g) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 (fun z => B (f z) (g z)) := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq.le
  have hp1 : (1 : ℝ≥0∞) ≤ p := hq1.trans (by exact_mod_cast hqp)
  refine inter_setOf_im_nonneg_induction (MemWkpLoc q · 1 fun z => B (f z) (g z))
    memWkpLoc_iff_locally.2
    ((hf.mono Ω.coe_upperHalf_subset).bilin_of_memLpLoc_top B hp hq hqp
      (hfi.mono_set Ω.coe_upperHalf_subset) (hg.mono Ω.coe_upperHalf_subset))
    fun x r _ hΩ => ?_
  exact MemWkpLoc.congr_mono
    (MemWkpLoc.bilin_of_memLpLoc_top (Ω := ⟨_, isOpen_ball⟩) B hp hq hqp
      (MemWkpLoc.planarReflection_higherReflectionCoeff_ball hp1 x r
        (hf.mono (inter_subset_inter_left _ hΩ)))
      ((hfi.mono_set (inter_subset_inter_left _ hΩ)).planarReflection_ball x r
        (higherReflectionCoeff 1))
      (MemWkpLoc.planarReflection_higherReflectionCoeff_ball hq1 x r
        (hg.mono (inter_subset_inter_left _ hΩ))))
    (fun z hz => by simp [planarReflection_of_nonneg _ _ hz.2]) inter_subset_left

end TauCeti
