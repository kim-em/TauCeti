/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.LipschitzDomain
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending quasilinear coefficients from $`\Omega` to $`\operatorname{closure}(\Omega)`

The global Hölder and Schauder theorems for quasilinear divergence-form equations
$`-\partial_i(A^{ij}(x, u) \partial_j u) = f - \operatorname{div} G` take their coefficients on
$`\operatorname{closure}(\Omega)`: uniform ellipticity there, and on each bounded range
$`s \in [-M, M]` a bound in $`x` uniform in $`s` and a Lipschitz bound in $`s` uniform in $`x`. This
file derives these hypotheses from hypotheses on $`\Omega` alone.

Let $`\Omega` be a bounded Lipschitz domain and let $`A(x, s)` be uniformly elliptic on $`\Omega`
for every $`s`, with entries differentiable in $`(x, s)` on $`\Omega \times \mathbb{R}` and
derivatives bounded on each $`\Omega \times [-M, M]`. The entries of $`A(\cdot, s)` are bounded by
$`\Lambda`, so on the Lipschitz domain $`\Omega` they are Lipschitz uniformly in $`s \in [-M, M]`
({name}`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`), and by the mean value
inequality they are Lipschitz in $`s \in [-M, M]` uniformly in $`x \in \Omega`. Extending each entry
to $`\operatorname{closure}(\Omega)` by its limit along $`\Omega`
({name}`HolderOnWith.extendFrom_closure`) gives a field $`A'` that agrees with $`A` on $`\Omega`, is
uniformly elliptic on $`\operatorname{closure}(\Omega)`, since ellipticity is a closed condition,
and keeps both Lipschitz bounds there.

## Main results

* {forward}`TauCeti.PDE.exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn`:
  the extension $`A'` and its properties on $`\operatorname{closure}(\Omega)`.
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace TauCeti

namespace PDE

section CoefficientExtension

variable {E E' ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fintype ι] [DecidableEq ι] {Ω : Set E}
  {A : E → ℝ → Matrix ι ι ℝ}

/-- *The entries on {lean}`Ω`.* Under the hypotheses of
{forward}`TauCeti.PDE.exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn`,
for every {lean}`M` each entry of {lean}`A` is Lipschitz in $`x \in \Omega`, with a constant
independent of $`s \in [-M, M]`, and Lipschitz in $`s \in [-M, M]`, with a constant independent of
$`x \in \Omega`. -/
private theorem exists_lipschitzOnWith_apply_apply_of_differentiableOn [ProperSpace E]
    (hb : Bornology.IsBounded Ω) (hLip : Ω.IsLipschitzDomain E') {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn Ω (fun x => A x s) lam Lam)
    (hAd : ∀ i j, DifferentiableOn ℝ (fun p : E × ℝ => A p.1 p.2 i j) (Ω ×ˢ univ))
    (hdA : ∀ (M : ℝ) (i j : ι), ∃ L : ℝ, ∀ p ∈ Ω ×ˢ Icc (-M) M,
      ‖fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) p‖ ≤ L) (M : ℝ) (i j : ι) :
    (∃ K : ℝ≥0, ∀ s ∈ Icc (-M) M, LipschitzOnWith K (fun x => A x s i j) Ω) ∧
      ∃ L : ℝ≥0, ∀ x ∈ Ω, LipschitzOnWith L (fun s => A x s i j) (Icc (-M) M) := by
  have hd : ∀ x ∈ Ω, ∀ s, DifferentiableAt ℝ (fun p : E × ℝ => A p.1 p.2 i j) (x, s) :=
    fun x hx s =>
      (hAd i j _ ⟨hx, trivial⟩).differentiableAt
        ((hLip.isOpen.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
  obtain ⟨L, hL⟩ := hdA M i j
  constructor
  · -- **In `x`**: on the Lipschitz domain `Ω`, the entries are bounded by `Λ` and have bounded
    -- derivatives, so they are Lipschitz on `Ω`.
    obtain ⟨C, hC⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
    have hslice : ∀ x ∈ Ω, ∀ s, HasFDerivAt (fun y => A y s i j)
        ((fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) (x, s)).comp (.inl ℝ E ℝ)) x :=
      fun x hx s => HasFDerivAt.comp (g := fun p : E × ℝ => A p.1 p.2 i j) x
        (hd x hx s).hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
    refine ⟨_, fun s hs => holderOnWith_one.1 <| hC (M := Lam.toNNReal) (L := L.toNNReal)
      (fun x hx => (hslice x hx s).differentiableAt) (fun x hx => ?_) fun x hx => ?_⟩
    · rw [Real.norm_eq_abs]
      exact ((hA s).abs_apply_le hx i j).trans (Real.le_coe_toNNReal _)
    · rw [(hslice x hx s).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)).trans
          ((hL _ ⟨hx, hs⟩).trans (Real.le_coe_toNNReal _)))
  · -- **In `s`**: by the mean value inequality on `[-M, M]`.
    have hslice : ∀ x ∈ Ω, ∀ s, HasFDerivAt (fun t => A x t i j)
        ((fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) (x, s)).comp (.inr ℝ E ℝ)) s :=
      fun x hx s => HasFDerivAt.comp (g := fun p : E × ℝ => A p.1 p.2 i j) s
        (hd x hx s).hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) x s)
    exact ⟨L.toNNReal, fun x hx => (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun s _ => (hslice x hx s).hasFDerivWithinAt) fun s hs => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E ℝ)).trans
            ((hL _ ⟨hx, hs⟩).trans (Real.le_coe_toNNReal _))⟩

/-- *Coefficients of class $`C^1` on $`\Omega \times \mathbb{R}` extend to {lean}`closure Ω`.* Let
{lean}`Ω` be a bounded Lipschitz domain and let $`A(x, s)` be a field of matrices which, for every
$`s`, is uniformly elliptic on {lean}`Ω` with constants $`\lambda, \Lambda`, whose entries are
differentiable in $`(x, s)` on $`\Omega \times \mathbb{R}`, with derivatives bounded on
$`\Omega \times [-M, M]` for every $`M`. Then {lean}`A` agrees on {lean}`Ω` with a field $`A'`
which, on {lean}`closure Ω`, is uniformly elliptic with the same constants and, for every $`M`,
Lipschitz in $`x` with a constant independent of $`s \in [-M, M]` and Lipschitz in $`s \in [-M, M]`
with a constant independent of $`x`. Nothing is assumed of {lean}`A` outside {lean}`Ω`, and only the
values of {lean}`A` on {lean}`Ω` enter a weak formulation on {lean}`Ω`, so this supplies the
coefficient hypotheses on {lean}`closure Ω` of the global Hölder and Schauder theorems for
quasilinear equations from hypotheses on {lean}`Ω` alone. -/
theorem exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn
    [ProperSpace E] (hb : Bornology.IsBounded Ω) (hLip : Ω.IsLipschitzDomain E') {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn Ω (fun x => A x s) lam Lam)
    (hAd : ∀ i j, DifferentiableOn ℝ (fun p : E × ℝ => A p.1 p.2 i j) (Ω ×ˢ univ))
    (hdA : ∀ (M : ℝ) (i j : ι), ∃ L : ℝ, ∀ p ∈ Ω ×ˢ Icc (-M) M,
      ‖fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) p‖ ≤ L) :
    ∃ A' : E → ℝ → Matrix ι ι ℝ, (∀ x ∈ Ω, A' x = A x) ∧
      (∀ s, UniformlyEllipticOn (closure Ω) (fun x => A' x s) lam Lam) ∧
      (∀ M : ℝ, ∃ K : ℝ≥0, ∀ s ∈ Icc (-M) M,
        LipschitzOnWith K (fun x => matrixBilinearForm (A' x s)) (closure Ω)) ∧
      ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure Ω,
        LipschitzOnWith L (fun s => matrixBilinearForm (A' x s)) (Icc (-M) M) := by
  have h := exists_lipschitzOnWith_apply_apply_of_differentiableOn hb hLip hA hAd hdA
  choose Kx hKx using fun M i j => (h M i j).1
  choose Ls hLs using fun M i j => (h M i j).2
  -- **The extension**: each entry is extended to `closure Ω` by its limit along `Ω`.
  have hext : ∀ (M s : ℝ), s ∈ Icc (-M) M → ∀ i j,
      EqOn (extendFrom Ω fun y => A y s i j) (fun y => A y s i j) Ω ∧
        HolderOnWith (Kx M i j) 1 (extendFrom Ω fun y => A y s i j) (closure Ω) :=
    fun M s hs i j => (hKx M i j s hs).holderOnWith.extendFrom_closure one_pos
  have habs : ∀ s : ℝ, s ∈ Icc (-|s|) |s| := fun s => abs_le.1 le_rfl
  refine ⟨fun x s => Matrix.of fun i j => extendFrom Ω (fun y => A y s i j) x,
    fun x hx => funext fun s => Matrix.ext fun i j => (hext _ s (habs s) i j).1 hx, fun s => ?_,
    fun M => ⟨∑ i, ∑ j, Kx M i j, fun s hs => holderOnWith_one.1
      (holderOnWith_matrixBilinearForm_of_forall fun i j => (hext M s hs i j).2)⟩,
    fun M => ⟨∑ i, ∑ j, Ls M i j, fun x hx => holderOnWith_one.1
      (holderOnWith_matrixBilinearForm_of_forall fun i j => ?_)⟩⟩
  · -- Ellipticity is a closed condition, and the extension is continuous on `closure Ω`.
    refine ((hA s).congr fun x hx => Matrix.ext fun i j => (hext _ s (habs s) i j).1 hx)
      |>.closure_of_continuousOn ?_
    exact (holderOnWith_matrixBilinearForm_of_forall fun i j =>
      (hext _ s (habs s) i j).2).continuousOn one_pos
  · -- The Lipschitz bound in `s` passes to the limit along `Ω`.
    have := mem_closure_iff_nhdsWithin_neBot.1 hx
    refine holderOnWith_one.2 (LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_)
    exact le_of_tendsto (((hKx _ i j s (habs s)).holderOnWith.tendsto_extendFrom one_pos hx).dist
      ((hKx _ i j t (habs t)).holderOnWith.tendsto_extendFrom one_pos hx))
      (eventually_nhdsWithin_of_forall fun y hy => (hLs M i j y hy).dist_le_mul s hs t ht)

end CoefficientExtension

end PDE

end TauCeti
