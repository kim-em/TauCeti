/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.Local.Norm
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import scripts.DocRoles

set_option doc.verso true

/-!
# Order-one local Sobolev functions and {name}`TauCeti.W1p`

Let $`\Omega` be an open subset of a finite-dimensional real inner product space $`E` carrying a
Borel additive Haar measure $`\mu`. This file compares the first-order local Sobolev class
$`\operatorname{MemW1pLoc}(p, \Omega)` of real-valued functions with {name}`TauCeti.W1p`: a real
function lies in $`\operatorname{MemW1pLoc}(p, \Omega, u, \mu)` exactly when its restriction to
every open $`W` with compact closure contained in $`\Omega` is represented by an element of
$`\operatorname{W1p}(\mu, W, p)`. The weak gradient of that element is dual, through
{name}`InnerProductSpace.toDual`, to the weak derivative of the function on $`\Omega`. On
$`\mathbb{C}`, the planar order-one class $`\operatorname{MemWkpLoc}(p, \Omega, 1)` agrees with
{forward_lean (ns := TauCeti)}`MemW1pLoc (E := ℂ) (F := ℝ) p Ω`
({name}`TauCeti.memWkpLoc_one_iff_memW1pLoc`), and a real function of finite
$`W^{1,p}(\Omega)` norm {forward_lean (ns := TauCeti)}`eLpNormWkp (F := ℝ) p Ω 1` is represented
by an element of $`\operatorname{W1p}(\mathrm{volume}, \Omega, p)` whose norm is at most that
size.

## Main declarations

* {forward}`TauCeti.MemW1pLoc.exists_w1p`: a real member of
  $`\operatorname{MemW1pLoc}(p, \Omega)` is represented by an element of {name}`TauCeti.W1p` on
  every relatively compact open subset of $`\Omega`, with the dual weak gradient.
* {forward}`TauCeti.W1p.memW1pLoc_value`: the value of an element of
  $`\operatorname{W1p}(\mu, \Omega, p)` lies in $`\operatorname{MemW1pLoc}(p, \Omega)`.
* {forward}`TauCeti.memW1pLoc_iff_forall_w1p`: characterization of real-valued
  $`\operatorname{MemW1pLoc}(p, \Omega)` by $`\operatorname{W1p}(\mu, W, p)` on relatively compact
  open subsets $`W` of $`\Omega`.
* {name}`TauCeti.memWkpLoc_one_iff_memW1pLoc`: on open subsets of $`\mathbb{C}`,
  {forward_lean (ns := TauCeti)}`MemWkpLoc (E := ℂ) (F := ℝ) p Ω 1` agrees with
  {forward_lean (ns := TauCeti)}`MemW1pLoc (E := ℂ) (F := ℝ) p Ω`.
* {forward}`TauCeti.exists_w1p_enorm_le_eLpNormWkp`: a real function on
  $`\Omega \subseteq \mathbb{C}` of finite $`W^{1,p}(\Omega)` norm is represented in
  $`\operatorname{W1p}(\mathrm{volume}, \Omega, p)` with no larger norm.

## References

* W. P. Ziemer, _Weakly Differentiable Functions_, Graduate Texts in Mathematics 120, Springer,
  1989, §2.1.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (local Sobolev spaces).
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E}

/-- *Local Sobolev functions are Sobolev on relatively compact subdomains.* Let
{lean}`MemW1pLoc p Ω u μ` be real-valued, with weak derivative {lean}`D` on {lean}`Ω`. On every open
{lean}`W` whose closure is compact and contained in {lean}`Ω`, {lean}`u` is represented by an
element of {lean}`W1p μ W p` whose weak gradient is dual to {lean}`D`. -/
theorem MemW1pLoc.exists_w1p {u : E → ℝ} (hu : MemW1pLoc p Ω u μ)
    {D : E → E →L[ℝ] ℝ} (hD : HasWeakFDerivOn μ Ω u D) {W : Opens E}
    (hWc : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    ∃ v : W1p μ W p, W1p.value v =ᵐ[μ.restrict W] u ∧
      W1p.gradient v =ᵐ[μ.restrict W]
        fun x => (InnerProductSpace.toDual ℝ E).symm (D x) :=
  W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (hu.memLpLoc.memLp_restrict_of_isCompact_closure hWc hWΩ)
    ((hu.memLpLoc_of_hasWeakFDerivOn hD).memLp_restrict_of_isCompact_closure hWc hWΩ)
    (hD.mono (SetLike.coe_subset_coe.1 (subset_closure.trans hWΩ)))

/-- *Comparison of {name}`MemW1pLoc` with {name}`W1p`.* A real-valued function on
$`\Omega \subseteq E` lies in $`\operatorname{MemW1pLoc}(p, \Omega)` if and only if its restriction
to every open $`W` with compact closure contained in {lean}`Ω` is represented by an element of
$`\operatorname{W1p}(\mu, W, p)`. The weak gradients then correspond to the weak derivative of
{lean}`u` on {lean}`Ω` through {name}`InnerProductSpace.toDual`, by
{name}`TauCeti.MemW1pLoc.exists_w1p`. -/
theorem memW1pLoc_iff_forall_w1p {u : E → ℝ} :
    MemW1pLoc p Ω u μ ↔ ∀ W : Opens E, IsCompact (closure (W : Set E)) →
      closure (W : Set E) ⊆ Ω → ∃ v : W1p μ W p, W1p.value v =ᵐ[μ.restrict W] u := by
  constructor
  · intro hu W hWc hWΩ
    obtain ⟨D, hD, -⟩ := hu.exists_hasWeakFDerivOn
    obtain ⟨v, hv, -⟩ := hu.exists_w1p hD hWc hWΩ
    exact ⟨v, hv⟩
  · intro h
    have hcover : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ W : Opens E, K ⊆ W ∧ W ≤ Ω ∧
        ∃ v : W1p μ W p, W1p.value v =ᵐ[μ.restrict W] u := by
      intro K hK hKΩ
      obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
      exact ⟨W, hKW, SetLike.coe_subset_coe.1 (subset_closure.trans hWΩ), h W hWc hWΩ⟩
    obtain ⟨D, hD⟩ : ∃ D : E → E →L[ℝ] ℝ, HasWeakFDerivOn μ Ω u D := by
      refine exists_hasWeakFDerivOn_iff_locally.2 fun x hx => ?_
      obtain ⟨W, hxW, -, v, hv⟩ := hcover {x} isCompact_singleton (singleton_subset_iff.2 hx)
      exact ⟨W, hxW rfl, _, (W1p.hasWeakFDerivOn v).congr_ae hv⟩
    refine memW1pLoc_iff.2
      ⟨memLpLoc_iff.2 fun K hKΩ hK => ?_, D, hD, memLpLoc_iff.2 fun K hKΩ hK => ?_⟩
    · obtain ⟨W, hKW, -, v, hv⟩ := hcover K hK hKΩ
      have hmono : μ.restrict K ≤ μ.restrict (W : Set E) := Measure.restrict_mono hKW le_rfl
      exact ((Lp.memLp (W1p.value v)).mono_measure hmono).ae_eq (ae_mono hmono hv)
    · obtain ⟨W, hKW, hWΩ, v, hv⟩ := hcover K hK hKΩ
      have hmono : μ.restrict K ≤ μ.restrict (W : Set E) := Measure.restrict_mono hKW le_rfl
      have hae : (fun x => innerSL ℝ (W1p.gradient v x)) =ᵐ[μ.restrict W] D :=
        ((W1p.hasWeakFDerivOn v).congr_ae hv).ae_eq (hD.mono hWΩ)
      exact (((innerSL ℝ).comp_memLp' (Lp.memLp (W1p.gradient v))).mono_measure hmono).ae_eq
        (ae_mono hmono hae)

/-- *Sobolev functions are local Sobolev functions.* The value of an element of {lean}`W1p μ Ω p`
lies in $`\operatorname{MemW1pLoc}(p, \Omega)`. -/
theorem W1p.memW1pLoc_value (u : W1p μ Ω p) : MemW1pLoc p Ω (W1p.value u) μ :=
  memW1pLoc_iff.2 ⟨(Lp.memLp (W1p.value u)).memLpLoc, _, W1p.hasWeakFDerivOn u,
    ((innerSL ℝ).comp_memLp' (Lp.memLp (W1p.gradient u))).memLpLoc⟩

end InnerProduct

section Planar

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens ℂ}

/-- *The {name}`W1p` norm is bounded by the $`W^{1,p}` norm.* A real function {lean}`u` whose
$`W^{1,p}(\Omega)` norm {lean}`TauCeti.eLpNormWkp p Ω 1 u` is finite is represented by an element of
{lean}`W1p volume Ω p` whose extended norm is at most {lean}`eLpNormWkp p Ω 1 u`. -/
theorem exists_w1p_enorm_le_eLpNormWkp {u : ℂ → ℝ} (hu : eLpNormWkp p Ω 1 u ≠ ∞) :
    ∃ v : W1p volume Ω p, W1p.value v =ᵐ[volume.restrict Ω] u ∧ ‖v‖ₑ ≤ eLpNormWkp p Ω 1 u := by
  obtain ⟨D, hD, hDfin⟩ := exists_hasWeakFDerivOn_of_eLpNormWkp_succ_ne_top hu
  rw [Opens.interior_coe] at hD
  rw [eLpNormWkp_zero, ← lt_top_iff_ne_top] at hDfin
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hu1 : MemLp u p (volume.restrict Ω) := memLp_of_eLpNormWkp_ne_top hp0 hu
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu1
    ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hDfin) hD
  rw [eLpNormWkp_succ_eq_of_hasWeakFDerivOn hD, eLpNormWkp_zero]
  exact ⟨v, hv, W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hv hg⟩

end Planar

end TauCeti
