/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.Strip.W1p
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak derivatives of the elements of $`W^{1,p}` of the strip

The Sobolev space $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` of the strip with boundary values in
subspaces $`F_0` and $`F_1` ({name}`TauCeti.StripSobolev.W1p` applied to F₀, F₁ and p) is the
closure of the jets $`(\xi, \partial s \xi, \partial t \xi)` of test sections in
$`L^p(\mathbb{R} \times [0, 1], V \times V \times V)`, so its elements are $`L^p` jets
$`(\xi, \xi_s, \xi_t)`. This file shows that $`\xi_s` and $`\xi_t` are the weak partial derivatives
of $`\xi` on the open strip $`\mathbb{R} \times (0, 1)`, for Lebesgue measure, in the sense of
{name}`TauCeti.HasWeakFDerivOn` used by the local Sobolev classes and by interior elliptic
regularity.

* *Weak derivatives of the value.* For every $`1 \le p`,
  $`z \mapsto ds \otimes \xi_s z + dt \otimes \xi_t z` is the weak derivative of $`\xi` on the open
  strip ({forward}`TauCeti.StripSobolev.hasWeakFDerivOn_of_mem_W1p`). The identity for test
  functions supported in the open strip is integration by parts on the strip, with no boundary
  terms, and passes from test sections to their closure
  ({name}`TauCeti.StripSobolev.hasWeakLineDerivOn_of_mem_jetClosure`). Hence $`\xi` lies in the
  first-order local Sobolev class $`W^{1,p}_{\mathrm{loc}}` of the open strip
  ({forward}`TauCeti.StripSobolev.memW1pLoc_of_mem_W1p`): the restriction of an element of
  $`W^{1,p}` to the open strip is a local Sobolev function in the sense of
  {name}`TauCeti.MemW1pLoc`.
* *The continuous representative.* For $`2 < p < \infty` the value has a continuous representative,
  {forward}`TauCeti.StripSobolev.continuousValueIccExtend` applied to F₀, F₁, p and x, the Sobolev
  embedding of the strip read on the plane. It has the same weak derivative on the open strip
  ({forward}`TauCeti.StripSobolev.hasWeakFDerivOn_continuousValueIccExtend`) and lies in
  $`W^{1,p}_{\mathrm{loc}}` of the open strip
  ({forward}`TauCeti.StripSobolev.memW1pLoc_continuousValueIccExtend`).

The boundary conditions play no role in these interior statements. The nonlinear Floer section of a
strip is formed on increments in $`W^{1,p}`, $`p > 2`; these weak derivatives are the passage from
such increments to the weak solutions of Cauchy–Riemann equations on the open strip, to which
interior elliptic bootstrapping applies
({module -checked}`TauCeti.Analysis.Sobolev.Strip.CauchyRiemann`).

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Appendix B.1,
  on weak derivatives and Sobolev spaces on surfaces.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞}

/-- The open strip $`\mathbb{R} \times (0, 1)` lies in the closed strip $`\mathbb{R} \times [0, 1]`
carrying the strip measure. -/
private lemma openStrip_subset : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
  prod_mono subset_rfl Ioo_subset_Icc_self

/-- A function in $`L^p` of the strip is locally $`L^p` on the open strip for Lebesgue measure. -/
private lemma memLpLoc_openStrip {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : MemLp f p stripMeasure) : MemLpLoc p (univ ×ˢ Ioo 0 1) f :=
  (MemLp.memLpLoc hf).mono_set openStrip_subset

variable [Fact (1 ≤ p)]

/-- The derivative $`z \mapsto ds \otimes \xi_s z + dt \otimes \xi_t z` read off the jet of an
element of $`W^{1,p}` of the strip is locally $`L^p` on the closed strip
$`\mathbb{R} \times [0, 1]`, up to its two edges. -/
theorem memLpLoc_fst_smulRight_add_snd_smulRight (x : W1p F₀ F₁ p) :
    MemLpLoc p (univ ×ˢ Icc 0 1) (fun z ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.2) := by
  have hy := Lp.memLp (x : Lp (V × V × V) p stripMeasure)
  have hs := MemLp.memLpLoc
    (((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' hy)
  have ht := MemLp.memLpLoc
    (((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp' hy)
  refine ((hs.clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) V
    (ContinuousLinearMap.fst ℝ ℝ ℝ))).add (ht.clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun z _ ↦ ?_
  ext <;> simp

variable [CompleteSpace V]

/-! ### Weak derivatives of the value -/

/-- *The weak derivative of an element of $`W^{1,p}` of the strip.* For $`1 \le p` and
$`x = (\xi, \xi_s, \xi_t) \in W^{1,p}_F(\mathbb{R} \times [0, 1], V)`, the map
$`z \mapsto ds \otimes \xi_s z + dt \otimes \xi_t z` is the weak derivative of $`\xi` on the open
strip $`\mathbb{R} \times (0, 1)`, for Lebesgue measure. -/
theorem hasWeakFDerivOn_of_mem_W1p (x : W1p F₀ F₁ p) :
    HasWeakFDerivOn volume ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1) (fun z ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            ((x : Lp (V × V × V) p stripMeasure) z).2.2) := by
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hs := (hasWeakLineDerivOn_snd_fst_of_mem_jetClosure x.property).of_restrict hS
    openStrip_subset
  have ht := (hasWeakLineDerivOn_snd_snd_of_mem_jetClosure x.property).of_restrict hS
    openStrip_subset
  refine (Module.Basis.finTwoProd ℝ).hasWeakFDerivOn_of_forall hs.locallyIntegrableOn fun i ↦ ?_
  fin_cases i
  · simpa using hs
  · simpa using ht

/-- *$`W^{1,p}` of the strip lies in $`W^{1,p}_{\mathrm{loc}}` of the open strip.* For $`1 \le p`,
the value $`\xi` of an element $`x = (\xi, \xi_s, \xi_t)` of
$`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` belongs to the first-order local Sobolev class of the open
strip $`\mathbb{R} \times (0, 1)`, with weak derivative
$`z \mapsto ds \otimes \xi_s z + dt \otimes \xi_t z`
({name}`TauCeti.StripSobolev.hasWeakFDerivOn_of_mem_W1p`). -/
theorem memW1pLoc_of_mem_W1p (x : W1p F₀ F₁ p) :
    MemW1pLoc p ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1) :=
  memW1pLoc_iff.2 ⟨memLpLoc_openStrip
      ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp'
        (Lp.memLp (x : Lp (V × V × V) p stripMeasure))),
    _, hasWeakFDerivOn_of_mem_W1p x,
    (memLpLoc_fst_smulRight_add_snd_smulRight x).mono_set openStrip_subset⟩

/-! ### The continuous representative -/

/-- *The weak derivative of the continuous representative.* For $`2 < p < \infty` and
$`x = (\xi, \xi_s, \xi_t) \in W^{1,p}_F(\mathbb{R} \times [0, 1], V)`, the map
$`z \mapsto ds \otimes \xi_s z + dt \otimes \xi_t z` is the weak derivative on the open strip
$`\mathbb{R} \times (0, 1)` of the continuous representative
{lean}`TauCeti.StripSobolev.continuousValueIccExtend F₀ F₁ p x` of $`\xi`. -/
theorem hasWeakFDerivOn_continuousValueIccExtend (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) :
    HasWeakFDerivOn volume ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (continuousValueIccExtend F₀ F₁ p x) (fun z ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            ((x : Lp (V × V × V) p stripMeasure) z).2.2) :=
  (hasWeakFDerivOn_of_mem_W1p x).congr_ae <|
    ae_restrict_openStrip_of_ae_stripMeasure (fst_ae_eq_continuousValueIccExtend hp hpt x)

/-- *The continuous representative lies in $`W^{1,p}_{\mathrm{loc}}` of the open strip.* For
$`2 < p < \infty`, the continuous representative
{lean}`TauCeti.StripSobolev.continuousValueIccExtend F₀ F₁ p x` of the value of an element of
$`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` belongs to the first-order local Sobolev class of the open
strip $`\mathbb{R} \times (0, 1)`. -/
theorem memW1pLoc_continuousValueIccExtend (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) :
    MemW1pLoc p ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (continuousValueIccExtend F₀ F₁ p x) :=
  memW1pLoc_iff.2 ⟨(continuousValueIccExtend F₀ F₁ p x).continuous.memLpLoc, _,
    hasWeakFDerivOn_continuousValueIccExtend hp hpt x,
    (memLpLoc_fst_smulRight_add_snd_smulRight x).mono_set openStrip_subset⟩

end TauCeti.StripSobolev
