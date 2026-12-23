/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import scripts.DocRoles

set_option doc.verso true

/-!
# Left quantization on the torus

The left quantization on the torus $`\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d`
({forward_lean}`UnitAddTorus d`) of a symbol $`a(x, k)`, continuous in $`x \in \mathbb{T}^d` and
indexed by the frequency $`k \in \mathbb{Z}^d`, acts on trigonometric polynomials
$`\sum_k u(k) e_k`, with finitely supported coefficients $`u` and the Fourier modes $`e_k` =
{name}`UnitAddTorus.mFourier` $`k`, by $`\operatorname{Op}(a) e_k = a(\cdot, k) e_k`. Informally,
for a bounded symbol $`a` that does not depend on $`x` this agrees on trigonometric polynomials with
the Fourier multiplier
{name (scope := "TauCeti.Analysis.Fourier.Torus.Multiplier")}`TauCeti.UnitAddTorus.fourierMultiplier`
(no lemma here proves this); here the symbol may depend on $`x` and need not be bounded in $`k`.

For a symbol $`b(k) e_{\nu}(x)` with one spatial frequency $`\nu`, the formal adjoint of
$`\operatorname{Op}(a)` for the $`L^2` pairing is the quantization of
$`\overline{b(k - \nu)}\, e_{-\nu}(x)`: the frequency at which $`b` is evaluated is shifted by
$`\nu` ({forward}`TauCeti.UnitAddTorus.inner_quantize_smul_mFourier`). The $`L^2` statements use the
product of the Haar probability measures on the circle factors as the volume, which
{syntax command}`open scoped TauCeti.UnitAddTorus.Haar` provides.

## Main declarations

* {forward}`TauCeti.UnitAddTorus.quantize`: the left quantization of a symbol on trigonometric
  polynomials.
* {forward}`TauCeti.UnitAddTorus.quantize_single`: $`\operatorname{Op}(a) e_k = a(\cdot, k) e_k`.
* {forward}`TauCeti.UnitAddTorus.inner_toLp_mFourier`: the Fourier modes are orthonormal in
  $`L^2(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.inner_quantize_smul_mFourier`: the formal adjoint of a symbol with
  one spatial frequency.

## References

* M. Ruzhansky and V. Turunen, _Pseudo-Differential Operators and Symmetries_, Birkhäuser, 2010,
  Chapter 4 (toroidal quantization of symbols on the torus).
-/

public section

noncomputable section

open MeasureTheory _root_.UnitAddTorus
-- Mathlib states the orthonormality of the Fourier modes `UnitAddTorus.orthonormal_mFourier` for
-- the product of the Haar probability measures on the circle factors, which this scope makes the
-- volume. Users of the `L²` statements below open it too.
open scoped InnerProductSpace TauCeti.UnitAddTorus.Haar

namespace TauCeti.UnitAddTorus

/-- The inclusion `C(𝕋ᵈ, ℂ) → L²(𝕋ᵈ)`. -/
local notation "ι" => ContinuousMap.toLp (E := ℂ) 2 volume ℂ

variable {d : Type*} [Fintype d]

/-- The Fourier modes are orthonormal in $`L^2(\mathbb{T}^d)`:
$`\langle e_j, e_k \rangle = \delta_{jk}`. -/
@[simp]
theorem inner_toLp_mFourier (j k : d → ℤ) :
    ⟪ι (mFourier j), ι (mFourier k)⟫_ℂ = if j = k then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_mFourier j k

/-- The *left quantization on the torus* $`\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d` of a symbol
$`a(x, k)`, continuous in $`x \in \mathbb{T}^d` and indexed by the frequency $`k \in \mathbb{Z}^d`,
acting on trigonometric polynomials: the polynomial $`\sum_k u(k) e_k`, with finitely supported
coefficients $`u` and the Fourier modes $`e_k` = {name}`UnitAddTorus.mFourier` $`k`, is sent to
$`\operatorname{Op}(a) u = \sum_k u(k) a(\cdot, k) e_k`. So
$`\operatorname{Op}(a) e_k = a(\cdot, k) e_k` ({forward}`quantize_single`), and
$`\operatorname{Op}(1) u` is the polynomial itself. -/
def quantize (a : (d → ℤ) → C(UnitAddTorus d, ℂ)) :
    ((d → ℤ) →₀ ℂ) →ₗ[ℂ] C(UnitAddTorus d, ℂ) :=
  Finsupp.linearCombination ℂ fun k ↦ a k * mFourier k

/-- $`\operatorname{Op}(a)` sends the trigonometric polynomial $`\sum_k u(k) e_k` to
$`\sum_k u(k) a(\cdot, k) e_k`. -/
theorem quantize_apply (a : (d → ℤ) → C(UnitAddTorus d, ℂ)) (u : (d → ℤ) →₀ ℂ) :
    quantize a u = u.sum fun k c ↦ c • (a k * mFourier k) :=
  Finsupp.linearCombination_apply ..

/-- $`\operatorname{Op}(a)` sends the multiple $`c e_k` of a Fourier mode to $`c a(\cdot, k) e_k`.
-/
@[simp]
theorem quantize_single (a : (d → ℤ) → C(UnitAddTorus d, ℂ)) (k : d → ℤ) (c : ℂ) :
    quantize a (Finsupp.single k c) = c • (a k * mFourier k) :=
  Finsupp.linearCombination_single ..

/-- $`\operatorname{Op}(1)` sends the multiple $`c e_k` of a Fourier mode to $`c e_k`. -/
theorem quantize_one_single (k : d → ℤ) (c : ℂ) :
    quantize 1 (Finsupp.single k c) = c • mFourier k := by
  rw [quantize_single, Pi.one_apply, one_mul]

/-- A symbol $`b(k) e_{\nu}(x)` with the single spatial frequency {lean}`ν` sends the mode $`e_k` to
the mode $`e_{\nu + k}`. -/
theorem quantize_smul_mFourier_single (ν : d → ℤ) (b : (d → ℤ) → ℂ) (k : d → ℤ) (c : ℂ) :
    quantize (fun k ↦ b k • mFourier ν) (Finsupp.single k c) =
      (c * b k) • mFourier (ν + k) := by
  rw [quantize_single, smul_mul_assoc, smul_smul]
  congr 1
  ext x
  simp [mFourier_add]

/-- *The formal adjoint of a symbol with one spatial frequency.* For the $`L^2` pairing of
trigonometric polynomials, the formal adjoint of the left quantization of $`b(k) e_{\nu}(x)` is the
left quantization of $`\overline{b(k - \nu)}\, e_{-\nu}(x)`: the frequency at which {lean}`b` is
evaluated is shifted by {lean}`ν`. -/
theorem inner_quantize_smul_mFourier (ν : d → ℤ) (b : (d → ℤ) → ℂ)
    (u v : (d → ℤ) →₀ ℂ) :
    ⟪ι (quantize (fun k ↦ b k • mFourier ν) u), ι (quantize 1 v)⟫_ℂ =
      ⟪ι (quantize 1 u),
        ι (quantize (fun k ↦ starRingEnd ℂ (b (k - ν)) • mFourier (-ν)) v)⟫_ℂ := by
  -- Both sides are sesquilinear in `(u, v)`, so it suffices to compare them on pairs of modes.
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | single j c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | single k c' =>
      simp only [quantize_smul_mFourier_single, quantize_one_single, map_smul, inner_smul_left,
        inner_smul_right, inner_toLp_mFourier]
      by_cases h : ν + j = k
      · subst h
        simp only [add_sub_cancel_left, neg_add_cancel_left, ↓reduceIte, map_mul]
        ring
      · have h' : j ≠ -ν + k := fun h' ↦ h (by rw [h', add_neg_cancel_left])
        simp [h, h']

end TauCeti.UnitAddTorus
