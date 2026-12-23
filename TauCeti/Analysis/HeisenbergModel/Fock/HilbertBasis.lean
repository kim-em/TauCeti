/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.HeisenbergModel.Fock.Monomials
import TauCeti.Data.Finsupp.Factorial
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hilbert basis of normalised monomials of the Bargmann space

Write $`|z|^2 = \sum_i \|z_i\|^2` on $`\iota \to \mathbb{C}`, $`\mu = \pi^{-|\iota|} dz`
({name}`TauCeti.Fock.measure`), and let $`\mathcal{B}` be the Bargmann space of entire functions
$`F` on $`\iota \to \mathbb{C}` with
$`\|F\|_{\mathcal{B}}^2 = \int |F(z)|^2 \exp(-|z|^2) \, d\mu(z) < \infty`
({name}`TauCeti.Fock.bargmannSpace`). For a multi-index $`\alpha : \iota \to_0 \mathbb{N}` write
$`z^{\alpha} = \prod_i z_i^{\alpha_i}` and $`\alpha! = \prod_i (\alpha_i)!`.

The polynomials lie in $`\mathcal{B}` ({name}`MvPolynomial.integrable_norm_eval_sq_mul_exp`), the
monomials are orthogonal with $`\|z^{\alpha}\|_{\mathcal{B}}^2 = \alpha!`
({name}`Finsupp.integral_conj_eval_monomial_mul_eval_monomial_mul_exp`), and an element of
$`\mathcal{B}` orthogonal to every monomial is zero
({name}`TauCeti.Fock.eq_zero_of_forall_integral_conj_eval_monomial_mul_mul_exp_eq_zero`). So the
normalised monomials $`(\alpha!)^{-1/2} z^{\alpha}` form a Hilbert basis of $`\mathcal{B}`. Every
$`F \in \mathcal{B}` is then the sum of its expansion in them in $`\mathcal{B}`
({name}`HilbertBasis.hasSum_repr`), hence also pointwise, as point evaluations are continuous on
$`\mathcal{B}`. Through the Bargmann map $`\mathfrak{b}`, which sends the polynomial vector $`v_P`
of the Fock space $`\mathcal{F}(\varepsilon)` to $`P`, the basis vectors are the images
$`(\alpha!)^{-1/2} \mathfrak{b} v_{z^{\alpha}}` of the normalised monomial vectors.

## Main definitions

* {forward}`TauCeti.Fock.BargmannSpace.ofMvPolynomial`: a polynomial as an element of
  $`\mathcal{B}`.
* {forward}`TauCeti.Fock.monomialBasis`: the Hilbert basis
  $`\alpha \mapsto (\alpha!)^{-1/2} z^{\alpha}` of $`\mathcal{B}`.

## Main results

* {forward}`TauCeti.Fock.BargmannSpace.inner_ofMvPolynomial_left`:
  $`\langle P, F\rangle_{\mathcal{B}}` as an integral.
* {forward}`TauCeti.Fock.BargmannSpace.inner_ofMvPolynomial_monomial`,
  {forward}`TauCeti.Fock.BargmannSpace.norm_ofMvPolynomial_monomial`:
  $`\langle z^{\alpha}, z^{\beta}\rangle_{\mathcal{B}}` is $`\alpha!` if $`\alpha = \beta` and $`0`
  otherwise, and $`\|z^{\alpha}\|_{\mathcal{B}} = \sqrt{\alpha}!`.
* {forward}`TauCeti.Fock.BargmannSpace.eq_zero_of_forall_inner_ofMvPolynomial_monomial_eq_zero`: an
  element of $`\mathcal{B}` orthogonal to every monomial is zero.
* {forward}`TauCeti.Fock.coe_monomialBasis`, {forward}`TauCeti.Fock.monomialBasis_apply`,
  {forward}`TauCeti.Fock.representative_monomialBasis`: the basis vectors.
* {forward}`TauCeti.Fock.hasSum_representative_monomialBasis`:
  $`F(z) = \sum_{\alpha} \langle b_{\alpha}, F\rangle_{\mathcal{B}} \, b_{\alpha}(z)` for every
  $`F \in \mathcal{B}` and every $`z`, for the basis $`b`.
* {forward}`TauCeti.Fock.bargmannL2_polyVector`,
  {forward}`TauCeti.Fock.monomialBasis_eq_smul_bargmannL2_polyVector`: $`\mathfrak{b} v_P = P` in
  $`\mathcal{B}`, and $`b_{\alpha} = (\alpha!)^{-1/2} \mathfrak{b} v_{z^{\alpha}}`.
-/

public noncomputable section

open MeasureTheory Complex MvPolynomial
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι]

namespace BargmannSpace

/-- A polynomial {lean}`P` lies in $`L^2(\exp(-|z|^2) \mu)`. -/
private theorem memLp_two_eval (P : MvPolynomial ι ℂ) :
    MemLp (fun z ↦ eval z P) 2 (gaussianMeasure ι) :=
  (memLp_two_gaussianMeasure_iff (continuous_eval P).aestronglyMeasurable).2
    (integrable_norm_eval_sq_mul_exp P)

/-- A polynomial $`P` on $`\iota \to \mathbb{C}` as an element of the Bargmann space. -/
def ofMvPolynomial : MvPolynomial ι ℂ →ₗ[ℂ] bargmannSpace ι where
  toFun P := of (fun z ↦ eval z P)
    (differentiableOn_univ.mp (AnalyticOnNhd.eval_mvPolynomial P).differentiableOn)
    (memLp_two_eval P)
  map_add' P Q := ext <| by
    ext z
    simp
  map_smul' c P := ext <| by
    ext z
    simp

/-- The representative of the polynomial {lean}`P` in the Bargmann space is $`z \mapsto P(z)`. -/
@[simp]
theorem representative_ofMvPolynomial (P : MvPolynomial ι ℂ) :
    representative (ofMvPolynomial P) = fun z ↦ eval z P :=
  representative_of _ _ _

/-- *Inner products with a polynomial*:
$`\langle P, f\rangle_{\mathcal{B}} = \int \overline{P(z)} \, F(z) \exp(-|z|^2) \, d\mu(z)` for the
entire representative $`F` of {lean}`f`. -/
theorem inner_ofMvPolynomial_left (P : MvPolynomial ι ℂ) (f : bargmannSpace ι) :
    ⟪ofMvPolynomial P, f⟫_ℂ =
      ∫ z, conj (eval z P) * representative f z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι := by
  rw [Submodule.coe_inner]
  exact inner_gaussianMeasure_eq_integral (coeFn_of _ _ _) (coeFn_ae_eq_representative f)

/-- *The monomials are orthogonal in the Bargmann space*:
$`\langle z^{\alpha}, z^{\beta}\rangle_{\mathcal{B}}` is $`\alpha! = \prod_i (\alpha_i)!` if
$`\alpha = \beta` and $`0` otherwise. -/
theorem inner_ofMvPolynomial_monomial [DecidableEq ι] (α β : ι →₀ ℕ) :
    ⟪ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ), ofMvPolynomial (monomial β 1)⟫_ℂ =
      if α = β then α.prod fun _ n ↦ (n.factorial : ℂ) else 0 := by
  rw [inner_ofMvPolynomial_left, representative_ofMvPolynomial,
    Finsupp.integral_conj_eval_monomial_mul_eval_monomial_mul_exp]

/-- *The norm of a monomial in the Bargmann space*:
$`\|z^{\alpha}\|_{\mathcal{B}} = \sqrt{\alpha}!`. -/
theorem norm_ofMvPolynomial_monomial (α : ι →₀ ℕ) :
    ‖ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ)‖ =
      Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)) := by
  classical
  have h := inner_ofMvPolynomial_monomial α α
  simp only [inner_self_eq_norm_sq_to_K, ↓reduceIte, Finsupp.prod] at h
  rw [Finsupp.prod, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  apply ofReal_injective
  push_cast
  exact h

/-- *The monomials are complete in the Bargmann space*: an element orthogonal to every monomial
$`z^{\alpha}` is zero. -/
theorem eq_zero_of_forall_inner_ofMvPolynomial_monomial_eq_zero {f : bargmannSpace ι}
    (h : ∀ α : ι →₀ ℕ, ⟪ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ), f⟫_ℂ = 0) :
    f = 0 := by
  have h2 := (memLp_two_gaussianMeasure_iff
    (differentiable_representative f).continuous.aestronglyMeasurable).1
    ((Lp.memLp _).ae_eq (coeFn_ae_eq_representative f))
  refine ext ?_
  rw [representative_zero]
  exact eq_zero_of_forall_integral_conj_eval_monomial_mul_mul_exp_eq_zero
    (differentiable_representative f) h2 fun α ↦ by rw [← inner_ofMvPolynomial_left, h α]

end BargmannSpace

open BargmannSpace

/-- The normalised monomials $`(\alpha!)^{-1/2} z^{\alpha}` are orthonormal in the Bargmann space.
-/
private theorem orthonormal_monomial :
    Orthonormal ℂ fun α : ι →₀ ℕ ↦ ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  rw [inner_smul_left (E := bargmannSpace ι), inner_smul_right (E := bargmannSpace ι),
    inner_ofMvPolynomial_monomial]
  split_ifs with hαβ
  · subst hαβ
    have hpos : 0 < α.prod fun _ n ↦ (n.factorial : ℝ) := α.prod_factorial_pos
    rw [map_inv₀, conj_ofReal, ← mul_assoc, ← mul_inv, ← ofReal_mul,
      Real.mul_self_sqrt hpos.le]
    simp only [Finsupp.prod] at hpos ⊢
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')
  · simp

/-- The span of the normalised monomials has zero orthogonal complement in the Bargmann space. -/
private theorem orthogonal_span_monomial_eq_bot :
    (Submodule.span ℂ (Set.range fun α : ι →₀ ℕ ↦
      ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
        ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦
    eq_zero_of_forall_inner_ofMvPolynomial_monomial_eq_zero fun α ↦ ?_
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self α)) hf
  have hpos : 0 < α.prod fun _ n ↦ (n.factorial : ℝ) := α.prod_factorial_pos
  rw [inner_smul_left (E := bargmannSpace ι)] at h
  simp only [mul_eq_zero, map_eq_zero, ofReal_eq_zero, inv_eq_zero,
    Real.sqrt_eq_zero hpos.le] at h
  exact h.resolve_left hpos.ne'

variable (ι) in
/-- *The normalised monomials form a Hilbert basis of the Bargmann space*: the basis vector of index
$`\alpha : \iota \to_0 \mathbb{N}` is $`(\alpha!)^{-1/2} z^{\alpha}`, for
$`z^{\alpha} = \prod_i z_i^{\alpha_i}` and $`\alpha! = \prod_i (\alpha_i)!`.
-/
def monomialBasis : HilbertBasis (ι →₀ ℕ) ℂ (bargmannSpace ι) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_monomial orthogonal_span_monomial_eq_bot

/-- The basis vector of index $`\alpha` of {lean}`monomialBasis ι` is
$`(\alpha!)^{-1/2} z^{\alpha}`. -/
theorem coe_monomialBasis :
    ⇑(monomialBasis ι) = fun α ↦ ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The basis vector of index {lean}`α` of {lean}`monomialBasis ι` is
$`(\alpha!)^{-1/2} z^{\alpha}`. -/
@[simp]
theorem monomialBasis_apply (α : ι →₀ ℕ) :
    monomialBasis ι α = ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      ofMvPolynomial (monomial α 1 : MvPolynomial ι ℂ) := by
  rw [coe_monomialBasis]

/-- The representative of the basis vector of index {lean}`α` is
$`z \mapsto (\alpha!)^{-1/2} z^{\alpha}`. -/
theorem representative_monomialBasis (α : ι →₀ ℕ) :
    representative (monomialBasis ι α) = fun z ↦
      ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) * eval z (monomial α 1) := by
  ext z
  simp

/-- *Pointwise expansion in the normalised monomials*: for every {lean}`f` in the Bargmann space
with entire representative $`F` and every {lean}`z`,
$`F(z) = \sum_{\alpha} \langle b_{\alpha}, f\rangle_{\mathcal{B}} \, b_{\alpha}(z)` for the basis
$`b = \operatorname{monomialBasis}(\iota)`, the sum converging unconditionally. -/
theorem hasSum_representative_monomialBasis (f : bargmannSpace ι) (z : ι → ℂ) :
    HasSum (fun α ↦ ⟪monomialBasis ι α, f⟫_ℂ * representative (monomialBasis ι α) z)
      (representative f z) := by
  simpa [HilbertBasis.repr_apply_apply] using
    (evalCLM z).hasSum ((monomialBasis ι).hasSum_repr f)

/-- *Polynomial vectors through the Bargmann map*: $`\mathfrak{b} v_P = P` in the Bargmann space,
for any signs {lean}`ε`. -/
@[simp]
theorem bargmannL2_polyVector [DecidableEq ι] (ε : ι → ℤˣ) (P : MvPolynomial ι ℂ) :
    bargmannL2 ε (polyVector ε P) = ofMvPolynomial P := by
  ext z
  simp [bargmann_polyVector]

/-- *The basis through the Bargmann map*: the basis vector of index {lean}`α` is the image
$`(\alpha!)^{-1/2} \mathfrak{b} v_{z^{\alpha}}` of the normalised polynomial vector of the monomial
$`z^{\alpha}`, for any signs {lean}`ε`. -/
theorem monomialBasis_eq_smul_bargmannL2_polyVector [DecidableEq ι] (ε : ι → ℤˣ)
    (α : ι →₀ ℕ) :
    monomialBasis ι α = ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      bargmannL2 ε (polyVector ε (monomial α 1)) := by
  rw [bargmannL2_polyVector, monomialBasis_apply]

end TauCeti.Fock
