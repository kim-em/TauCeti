/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.MeasureTheory.Function.Lp.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation on $`L^2`

Pointwise complex conjugation {name}`star` on $`L^2(\nu)` interacts with the inner product by
$`\langle \operatorname{star}(f), \operatorname{star}(g) \rangle = \langle g, f \rangle`, and the
bilinear pairing $`\langle \operatorname{star}(f), g \rangle = \int f g` is symmetric. Consequently
the pointwise conjugate of a Hilbert basis of $`L^2(\nu)` is again a Hilbert basis.

## Main declarations

* {forward}`MeasureTheory.Lp.inner_star_star`:
  $`\langle \operatorname{star}(f), \operatorname{star}(g) \rangle = \langle g, f \rangle`.
* {forward}`MeasureTheory.Lp.inner_star_comm`:
  $`\langle \operatorname{star}(f), g \rangle = \langle \operatorname{star}(g), f \rangle`.
* {forward}`MeasureTheory.Lp.inner_star_eq_integral_mul`:
  $`\langle \operatorname{star}(f), g \rangle = \int f g`.
* {forward}`HilbertBasis.star`: the complex conjugate of a Hilbert basis of $`L^2`, with
  {forward}`HilbertBasis.star_apply`, {forward}`HilbertBasis.star_star` and
  {forward}`HilbertBasis.repr_star_star_apply`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

variable {β 𝕜 : Type*} [RCLike 𝕜] {mβ : MeasurableSpace β} {ν : Measure β}

namespace MeasureTheory.Lp

/-- Conjugating both arguments of the $`L^2` inner product swaps them. -/
@[simp]
theorem inner_star_star (f g : Lp 𝕜 2 ν) : ⟪star f, star g⟫_𝕜 = ⟪g, f⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_star f, coeFn_star g] with y hf hg
  simp [hf, hg, RCLike.inner_apply, mul_comm]

/-- Conjugating the first argument of the $`L^2` inner product gives the bilinear pairing
$`\int f g`, which is symmetric. -/
theorem inner_star_comm (f g : Lp 𝕜 2 ν) : ⟪star f, g⟫_𝕜 = ⟪star g, f⟫_𝕜 := by
  simpa only [star_star] using inner_star_star f (star g)

/-- $`\langle \operatorname{star}(f), g \rangle = \int f g`: the inner product against a conjugate
is the bilinear pairing. -/
theorem inner_star_eq_integral_mul (f g : Lp 𝕜 2 ν) : ⟪star f, g⟫_𝕜 = ∫ x, f x * g x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_star f] with x hx
  rw [hx, Pi.star_apply, RCLike.inner_apply, RCLike.star_def, RCLike.conj_conj, mul_comm]

end MeasureTheory.Lp

namespace HilbertBasis

variable {ι : Type*}

/-- The pointwise complex conjugate of a Hilbert basis of $`L^2(\nu)` is again a Hilbert basis. -/
protected def star (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ star (b i))
    (by
      classical
      have hb := orthonormal_iff_ite.1 b.orthonormal
      refine orthonormal_iff_ite.2 fun i j ↦ ?_
      rw [Lp.inner_star_star, hb j i]
      simp only [eq_comm])
    (by
      refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
      rw [Submodule.mem_orthogonal] at hh
      rw [← star_star h, star_eq_zero]
      refine b.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
      rw [Lp.inner_star_comm]
      exact hh _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp]
theorem star_apply (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (i : ι) : b.star i = star (b i) := by
  rw [HilbertBasis.star, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Conjugating a Hilbert basis of $`L^2` twice gives it back. -/
@[simp]
protected theorem star_star (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) : b.star.star = b :=
  HilbertBasis.eq_of_apply_eq fun i ↦ by rw [star_apply, star_apply, _root_.star_star]

/-- The coordinates of {lean}`star f` in the conjugate basis are the conjugates of the coordinates
of {lean}`f`. -/
@[simp]
theorem repr_star_star_apply (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (f : Lp 𝕜 2 ν) (i : ι) :
    b.star.repr (star f) i = star (b.repr f i) := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, star_apply,
    Lp.inner_star_star, RCLike.star_def, inner_conj_symm]

end HilbertBasis
