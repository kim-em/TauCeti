/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Local
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.FractionalMultiplication
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of locally $`H^{s,p}` functions

Let $`\Omega` be an open subset of a finite-dimensional real inner product space $`E` of dimension
$`n`. This file proves the product rules for the local Bessel-potential regularity
{name}`Distribution.IsLocallyMemSobolevAt` that a bootstrap argument for a nonlinear elliptic
equation uses, besides elliptic regularity itself and the local embeddings of
{module -checked}`TauCeti.Analysis.Sobolev.BesselPotential.Local.Embedding`.

Let $`a : E \to A` and $`b : E \to B` be locally integrable functions with values in
finite-dimensional real spaces, read through their real components $`\mathcal{l} \circ a`, and let
$`g`, a function on $`E` whose values are continuous real-linear maps from $`A` to the continuous
real-linear maps from $`B` to $`\mathbb{R}`, be a family of bilinear forms smooth on $`\Omega`. If
the components of $`a` are $`L^p` near $`x` and those of $`b` are $`L^q` near $`x`, then
$`y \mapsto g(y)(a(y))(b(y))` is $`L^r` near $`x` for $`1 / r = 1 / p + 1 / q`
({forward}`Distribution.isLocallyMemSobolevAt_ofFun_bilin_zero`, Hölder's inequality). If
$`1 < p < \infty`, $`s` is a real order with $`s p > n` and the components of $`a` and $`b` are
$`H^{s,p}` near $`x`, then so is $`y \mapsto g(y)(a(y))(b(y))`
({forward}`Distribution.isLocallyMemSobolevAt_ofFun_bilin_of_finrank_lt_mul`): these spaces are
algebras ({name}`TemperedDistribution.MemSobolev.exists_memSobolev_complexBilin`). The same holds on
the $`L^2` scale: if $`n < 2 s` and the components of $`a` and $`b` are $`H^s` near $`x`, then so is
$`y \mapsto g(y)(a(y))(b(y))`
({forward}`Distribution.isLocallyMemSobolevAt_ofFun_bilin_of_finrank_lt_two_mul`), since $`H^s(E)`
is an algebra for $`s > n / 2` ({name}`TemperedDistribution.MemSobolev.mul`).

The products are stated for the regular distributions {name}`Distribution.ofFun` of
{name}`MeasureTheory.MeasureSpace.volume`. Local regularity of {name}`Distribution.ofFun` does not
depend on the add Haar measure ({name}`Distribution.isLocallyMemSobolevAt_ofFun_iff_volume`), which
carries them over to any add Haar measure. This is how they apply to the components of a section of
a vector bundle read in a chart and a frame, where the measure is the Haar measure of a fixed basis
of the model.

## References

* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39 (products).
* M. E. Taylor, _Partial Differential Equations III: Nonlinear Equations_, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Proposition 3.7 (the algebra
  $`H^s(\mathbb{R}^n)`, $`s > n / 2`).
* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture II, (5.1)–(5.8) (the bootstrap for nonlinear elliptic equations).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TestFunction Module
open scoped ENNReal NNReal Topology SchwartzMap Distributions ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T : 𝓓'(Ω, ℂ)} {x : E} {s : ℝ}

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The pointwise identity behind the local products: $`\psi L(u, v)` is the sum over two bases of
the coefficients of {lean}`L` times {lean}`ψ`, times the coordinates of {lean}`u` and {lean}`v` cut
off by {lean}`χ`, provided that $`\chi = 1` where $`\psi \ne 0`. -/
private theorem mul_apply_eq_sum_finBasis {ψ χ : ℂ} (h : ψ ≠ 0 → χ = 1)
    (L : A →L[ℝ] B →L[ℝ] ℝ) (u : A) (v : B) :
    ∑ ij : Fin (finrank ℝ A) × Fin (finrank ℝ B),
      (L (finBasis ℝ A ij.1) (finBasis ℝ B ij.2) : ℂ) * ψ *
        (χ * ((finBasis ℝ A).repr u ij.1 : ℂ) * (χ * ((finBasis ℝ B).repr v ij.2 : ℂ))) =
      ψ * (L u v : ℂ) := by
  rcases eq_or_ne ψ 0 with rfl | hψ
  · simp
  have hL := LinearMap.sum_repr_mul_repr_mul (finBasis ℝ A) (finBasis ℝ B)
    (B := L.toLinearMap₁₂) u v
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, smul_eq_mul, zero_mul,
    mul_zero, implies_true, Finsupp.sum_fintype, Finset.sum_const_zero] at hL
  rw [h hψ, ← hL, Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- *The product rule behind both local product theorems.* Assume a product rule
$`H^{s,p} \times H^{s,q} \to H^{s,r}` for $`L^p` and $`L^q` functions and that Schwartz multipliers
preserve $`H^{s,r}`. If the components of {lean}`a` are $`H^{s,p}` near {lean}`x` and those of
{lean}`b` are $`H^{s,q}` near {lean}`x`, then $`y \mapsto g(y)(a(y))(b(y))` is $`H^{s,r}` near
{lean}`x`, for a family {lean}`g` of bilinear forms smooth on {lean}`Ω`. -/
private theorem isLocallyMemSobolevAt_ofFun_bilin_of {p q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hs : 0 ≤ s)
    (hmul : ∀ (α : Lp ℂ p (volume : Measure E)) (β : Lp ℂ q (volume : Measure E)),
      TemperedDistribution.MemSobolev s p (α : 𝓢'(E, ℂ)) →
        TemperedDistribution.MemSobolev s q (β : 𝓢'(E, ℂ)) →
          ∃ w : Lp ℂ r (volume : Measure E), (w =ᵐ[volume] fun y ↦ α y * β y) ∧
            TemperedDistribution.MemSobolev s r (w : 𝓢'(E, ℂ)))
    (hsmul : ∀ (φ : 𝓢(E, ℂ)) (w v : Lp ℂ r (volume : Measure E)),
      TemperedDistribution.MemSobolev s r (w : 𝓢'(E, ℂ)) →
        (v : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) (w : 𝓢'(E, ℂ)) →
          TemperedDistribution.MemSobolev s r (v : 𝓢'(E, ℂ)))
    {a : E → A} {b : E → B} {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s q x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s r x := by
  have hx : x ∈ Ω := (ha' 0).mem
  by_cases hgab : LocallyIntegrableOn (fun y ↦ (g y (a y) (b y) : ℂ)) Ω
  swap
  · rw [ofFun_eq_zero hgab]
    exact isLocallyMemSobolevAt_zero_iff.2 hx
  set eA := finBasis ℝ A
  set eB := finBasis ℝ B
  let cA (i) : A →L[ℝ] ℝ := (eA.coord i).toContinuousLinearMap
  let cB (j) : B →L[ℝ] ℝ := (eB.coord j).toContinuousLinearMap
  -- A cutoff `χ`, equal to one on a neighbourhood `V` of `x`, under which the components of `a`
  -- and `b` are `Lᵖ` and `L^q` functions `α i` and `β j`, in `H^{s,p}` and `H^{s,q}`.
  obtain ⟨U, hU, hUa⟩ := exists_nhds_forall_memSobolev_cutoffTempered fun i ↦ ha' (cA i)
  obtain ⟨U', hU', hUb⟩ := exists_nhds_forall_memSobolev_cutoffTempered fun j ↦ hb' (cB j)
  obtain ⟨χ, V, hV, hxV, hχ1, hχU⟩ :=
    exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (inter_mem hU hU') hx
  choose α hα hαS using fun i ↦ exists_lp_ae_eq_mul_of_memSobolev_cutoffTempered hs
    ((Complex.ofRealCLM.comp (cA i)).locallyIntegrableOn_comp ha)
    (hUa χ (hχU.trans inter_subset_left) i)
  choose β hβ hβS using fun j ↦ exists_lp_ae_eq_mul_of_memSobolev_cutoffTempered hs
    ((Complex.ofRealCLM.comp (cB j)).locallyIntegrableOn_comp hb)
    (hUb χ (hχU.trans inter_subset_right) j)
  choose w hw hwS using fun ij : Fin (finrank ℝ A) × Fin (finrank ℝ B) ↦
    hmul (α ij.1) (β ij.2) (hαS ij.1) (hβS ij.2)
  refine isLocallyMemSobolevAt_iff.2 ⟨V ∩ Ω, inter_mem (hV.mem_nhds hxV)
    (Ω.isOpen.mem_nhds hx), inter_subset_right, fun ψ hψ ↦ ?_⟩
  -- The coefficients of `g` in the two bases, times `ψ`, are Schwartz functions `φ ij`.
  have hgij (ij : Fin (finrank ℝ A) × Fin (finrank ℝ B)) :
      ContDiffOn ℝ ∞ (fun y ↦ g y (eA ij.1) (eB ij.2)) Ω :=
    (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  let φ (ij : Fin (finrank ℝ A) × Fin (finrank ℝ B)) : 𝓢(E, ℂ) :=
    toSchwartzMapCLM ℂ (TestFunction.smulLeftCLMOfContDiffOn (hgij ij) ψ)
  have hφ (ij) (y : E) : φ ij y = (g y (eA ij.1) (eB ij.2) : ℂ) * ψ y := by
    simp [φ, TestFunction.smulLeftCLMOfContDiffOn_apply, Complex.real_smul]
  choose v hv using fun ij ↦ Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le
    (.of_forall fun y ↦ (φ ij).norm_le_seminorm ℝ y) (w ij)
  have hvw (ij) := (Lp.toTemperedDistribution_eq_smulLeftCLM_iff (φ ij).hasTemperateGrowth (v ij)
    (w ij)).1 (hv ij).1.symm
  -- `ψ g (a, b) = ∑ φ ij α i β j` almost everywhere, since `χ = 1` on the support of `ψ`.
  rw [cutoffTempered_ofFun_eq hgab ψ (g := ∑ ij, v ij) ?_, Lp.toTemperedDistribution_sum]
  · exact TemperedDistribution.MemSobolev.sum fun ij _ ↦
      hsmul (φ ij) (w ij) (v ij) (hwS ij) (hv ij).1.symm
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.2 hvw, ae_all_iff.2 hw,
    ae_all_iff.2 hα, ae_all_iff.2 hβ] with y hsum hvy hwy hαy hβy
  rw [hsum]
  simp only [hvy, hwy, hαy, hβy, hφ, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.coe_comp, Complex.ofRealCLM_apply, cA, cB,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  exact mul_apply_eq_sum_finBasis (fun h ↦ hχ1 (hψ (subset_tsupport _ h)).1) (g y) (a y) (b y)

/-- *Products of locally $`L^p` functions* (Hölder's inequality). Let $`1 / r = 1 / p + 1 / q`. If
the real components of {lean}`a` are $`L^p` near {lean}`x` and those of {lean}`b` are $`L^q` near
{lean}`x`, then for a family {lean}`g` of bilinear forms smooth on {lean}`Ω` the function
$`y \mapsto g(y)(a(y))(b(y))` is $`L^r` near {lean}`x`. -/
theorem isLocallyMemSobolevAt_ofFun_bilin_zero {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ r)] [p.HolderTriple q r] {a : E → A} {b : E → B} {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt 0 p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt 0 q x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt 0 r x := by
  refine isLocallyMemSobolevAt_ofFun_bilin_of le_rfl (fun α β _ _ ↦ ?_)
    (fun _ _ v _ _ ↦ TemperedDistribution.memSobolev_zero_iff.2 ⟨v, rfl⟩) ha hb hg ha' hb'
  have h := (ContinuousLinearMap.mul ℝ ℂ).memLp_of_bilin r (Lp.memLp α) (Lp.memLp β)
  exact ⟨h.toLp _, h.coeFn_toLp, TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩⟩

/-- *Products of locally $`H^{s,p}` functions of real order above the critical exponent.* Let
$`1 < p < \infty` and let {lean}`s` be a real order with $`s p > n`, where $`n` is the dimension of
{lean}`E`. If the real components of {lean}`a` and of {lean}`b` are $`H^{s,p}` near {lean}`x`, then
for a family {lean}`g` of bilinear forms smooth on {lean}`Ω` the function
$`y \mapsto g(y)(a(y))(b(y))` is $`H^{s,p}` near {lean}`x`. -/
theorem isLocallyMemSobolevAt_ofFun_bilin_of_finrank_lt_mul {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) {a : E → A} {b : E → B}
    {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x :=
  isLocallyMemSobolevAt_ofFun_bilin_of (TauCeti.pos_of_finrank_lt_mul p.coe_nonneg hsp).le
    (fun α β hα hβ ↦
      hα.exists_memSobolev_complexBilin hp hsp (ContinuousLinearMap.mul ℂ ℂ) hβ)
    (fun φ w v hw hv ↦ hv ▸ hw.smulLeftCLM_schwartzMap (by exact_mod_cast hp) ENNReal.coe_ne_top φ)
    ha hb hg ha' hb'

/-- *Products of locally $`H^s` functions above half the dimension.* Let $`n < 2 s`, where $`n` is
the dimension of {lean}`E`, for a real order {lean}`s`. If the real components of {lean}`a` and of
{lean}`b` are $`H^s` near {lean}`x`, then for a family {lean}`g` of bilinear forms smooth on
{lean}`Ω` the function $`y \mapsto g(y)(a(y))(b(y))` is $`H^s` near {lean}`x`: $`H^s(E)` is an
algebra for $`s > n / 2` ({name}`TemperedDistribution.MemSobolev.mul`). -/
theorem isLocallyMemSobolevAt_ofFun_bilin_of_finrank_lt_two_mul (hs : finrank ℝ E < 2 * s)
    {a : E → A} {b : E → B} {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s 2 x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s 2 x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s 2 x :=
  isLocallyMemSobolevAt_ofFun_bilin_of (TauCeti.nonneg_of_finrank_lt_two_mul hs)
    (fun _ β hα hβ ↦ ⟨_, (hα.memLp_mul hs β).coeFn_toLp, hα.mul hs hβ⟩)
    (fun φ _ _ hw hv ↦ hv ▸ hw.smulLeftCLM φ) ha hb hg ha' hb'

end Distribution
