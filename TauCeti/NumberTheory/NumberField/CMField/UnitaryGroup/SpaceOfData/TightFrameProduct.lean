/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.FrameMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox
import scripts.DocRoles

set_option doc.verso true

/-!
# Resolution products of CM theta sections along a tight frame

Let $`E` be a CM field with CM type $`\Phi` and Weil data $`W`, and let $`w : I \to E` be a tight
frame with multiplicities $`m : I \to \mathbb{N}` for $`\Phi`. We package the resolution-product
relation ({forward}`TauCeti.WeilData.IsResolutionProduct`) for a vector $`F` in
{name}`TauCeti.WeilData.finitePart` of $`W` at $`1` whose rational translates have entire theta
functions equal to products of twisted translates of entire functions along
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.FrameMatrix")}`TauCeti.WeilData.frameMatrix`
of $`W`, and prove that its rational theta values are products of the translated values at $`0`
({forward}`TauCeti.WeilData.IsResolutionProduct.theta_translate`), that uniform factor-norm bounds
at rational translates imply norm bounds at all finite adelic vectors
({forward}`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one`), and that for
monomial sections of weighted degree $`m(i_1)` of a normalised pointed lattice $`(L, t, a_1)` along
a frame whose rows map every rational real image into torsion points of the lattice
{name}`PeriodPair.lattice` of $`L`, all finite adelic values of $`F` are integral at every
ultrametric place where $`\|\iota a_1^4 - 64\| = 1`
({forward}`TauCeti.WeilData.IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection`).

## Provenance

Adapted from the source's resolution-product structure, the source's theta-translate lemma, and the
source's integrality lemma for the norm of $`\iota`-images in
[grh/src/New/Derivatives/Vacuum/TightFrames.lean][TightFrames] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache
2.0, Copyright 2026 Anthropic, PBC), generalized from the source's parameter namespace and
$`\mathbb{C}_p` to arbitrary {name}`TauCeti.WeilData`, {name}`PeriodPair`, and seminormed /
ultrametric rings.

## References

* J. H. Conway, N. J. A. Sloane, _Low-dimensional lattices V_, Proc. Roy. Soc. London Ser. A 426
  (1989), 211–232.
* T. Finis, *Divisibility of anticyclotomic L-functions and theta functions with complex
  multiplication*, Ann. of Math. 163 (2006), 767–807.

[TightFrames]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/TightFrames.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Resolution products and ultrametric integrality -/

section ResolutionProduct

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I]

/-- A vector {lean}`F ∈ W.finitePart 1` is a *resolution product* of the entire functions $`f(i)`
along the frame $`w : I \to E` with multiplicities $`m : I \to \mathbb{N}` at scale {lean}`b` for
the lattice {lean}`L` (read through the continuous linear functional {lean}`θ`) if for every
rational vector $`\gamma : n \to E`, the entire theta function of the finite translate
$`\varrho(\operatorname{finVec}(\alpha^{-1} \gamma)) F` is the product of the degree-$`m(i_1)`
twisted translates of $`f(i)` by
$`-\bigl(\operatorname{frameMatrix}_W(n, b, w) \cdot \operatorname{realImage}_W(\gamma)\bigr)_i`,
evaluated along the rows of {lean}`W.frameMatrix n b w`. -/
structure IsResolutionProduct (L : PeriodPair) (b : ℂ) (w : I → E) (m : I → ℕ)
    (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ) (f : I × n → ℂ → ℂ)
    (F : W.spaceOfData (1 : n → ℤˣ)) : Prop where
  /-- {lean}`F` lies in the finite part of the space of data. -/
  mem_finitePart : F ∈ W.finitePart 1
  /-- Each factor {lean}`f i` is an entire function. -/
  differentiable (i : I × n) : Differentiable ℂ (f i)
  /-- The entire theta function of every rational finite translate factors along
  {name}`frameMatrix`. -/
  entireTheta_translate (γ : n → E) (z : InfinitePlace E × n → ℂ) :
    W.entireTheta θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F) z =
      ∏ i : I × n,
        (m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
          (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) ((W.frameMatrix n b w *ᵥ z) i)

/-- The theta value of a rational finite translate of a resolution product {lean}`F` is the product
of the translated factor values at $`0`. -/
theorem IsResolutionProduct.theta_translate {W : WeilData Φ} {L : PeriodPair} {b : ℂ}
    {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F) (γ : n → E) :
    θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F) =
      ∏ i : I × n,
        (m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
          (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) 0 := by
  have h0 := hF.entireTheta_translate γ 0
  rw [W.entireTheta_apply, W.realVec_zero, (W.dataHeisenbergRep 1).zero_apply] at h0
  simpa only [Pi.zero_apply, norm_zero, ofReal_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
    zero_div, Complex.exp_zero, mul_one, mulVec_zero] using h0

/-- *Norm bound for finite values of a resolution product.* If every twisted-translated factor at a
rational vector has image of norm at most $`1` under {lean}`ι : ℂ →+* K`, then
$`\|\iota(\theta(\varrho(\operatorname{finVec}(y)) F))\| \le 1` for every finite adelic vector
$`y \in \mathbb{A}_f^n`. -/
theorem IsResolutionProduct.norm_map_apply_finVec_le_one {W : WeilData Φ} {L : PeriodPair} {b : ℂ}
    {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {f : I × n → ℂ → ℂ}
    {F : W.spaceOfData (1 : n → ℤˣ)} (hF : W.IsResolutionProduct L b w m θ f F)
    {K : Type*} [SeminormedCommRing K] [NormOneClass K] (ι : ℂ →+* K)
    (hbound : ∀ (γ : n → E) (i : I × n),
      ‖ι ((m i.1 • ZLattice.sigmaSignData L.lattice).twistedTranslate
        (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) (f i) 0)‖ ≤ 1)
    (y : n → 𝔸ᶠ[E]) :
    ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ 1 := by
  obtain ⟨γ, -, hγ⟩ := W.exists_finImage_approx hF.mem_finitePart y
  rw [← hγ, hF.theta_translate γ, map_prod]
  exact TauCeti.norm_prod_le_one fun i _ ↦ hbound γ i

/-- *Ultrametric integrality of finite values of a monomial resolution product.* If {lean}`F` is a
resolution product of monomial sections of weighted degree $`m(i_1)` of a normalised pointed lattice
$`(L, t, a_1)` along a frame {lean}`w` whose rows carry every rational real image into torsion
points of {lean}`L.lattice`, then for every ultrametric normed field {lean}`K` and ring homomorphism
{lean}`ι : ℂ →+* K` with {lean}`‖ι a₁ ^ 4 - 64‖ = 1`, the value
$`\theta(\varrho(\operatorname{finVec}(y)) F)` is integral
($`\|\iota(\theta(\varrho(\operatorname{finVec}(y)) F))\| \le 1`) for every $`y \in \mathbb{A}_f^n`.
-/
theorem IsResolutionProduct.norm_map_apply_finVec_le_one_of_monomialSection {W : WeilData Φ}
    {L : PeriodPair} {t a₁ b : ℂ} {w : I → E} {m : I → ℕ}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {F : W.spaceOfData (1 : n → ℤˣ)}
    {x : I × n → ℕ × ℕ × ℕ}
    (h : L.IsNormalizedPointed t a₁) (hx : ∀ i, (x i).1 + 2 * (x i).2.1 + 3 * (x i).2.2 = m i.1)
    (hF : W.IsResolutionProduct L b w m θ
      (fun i ↦ L.monomialSection t a₁ (x i).1 (x i).2.1 (x i).2.2) F)
    (htors : ∀ (γ : n → E) (i : I × n),
      (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice.torsionPoints)
    {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1)
    (y : n → 𝔸ᶠ[E]) :
    ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec y) F))‖ ≤ 1 :=
  hF.norm_map_apply_finVec_le_one ι (fun γ i ↦ by
    obtain ⟨k, hk, hmem⟩ := Submodule.mem_torsionPoints_iff.mp (htors γ i)
    have hneg : (k : ℂ) * (-(W.frameMatrix n b w *ᵥ W.realImage γ) i) ∈ L.lattice := by
      rw [mul_neg, ← nsmul_eq_mul]
      exact L.lattice.neg_mem hmem
    rw [← hx i]
    exact h.norm_twistedTranslate_monomialSection_zero_le_one ι hdisc hk hneg
      (x i).1 (x i).2.1 (x i).2.2) y

end ResolutionProduct

end TauCeti.WeilData
