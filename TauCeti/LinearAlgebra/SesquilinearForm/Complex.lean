/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermitian sesquilinear forms over the complex numbers

A sesquilinear form
{lean}`fun (V : Type) [AddCommMonoid V] [Module ℂ V] (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) => H`,
conjugate-linear in its first argument, is Hermitian ({name}`LinearMap.IsSymm` for the conjugation
{lean}`starRingEnd ℂ`, that is $`\operatorname{starRingEnd}(\mathbb{C}, H(x, y)) = H(y, x)`) as soon
as every diagonal value $`H(x, x)` is real. This is special to $`\mathbb{C}`: by polarization the
diagonal of a complex sesquilinear form determines the whole form, whereas the diagonal of a real
bilinear form only sees its symmetric part, so over $`\mathbb{R}` real diagonal values say nothing.

In particular a form that is nonnegative on the diagonal is Hermitian. Nonnegativity here is
Mathlib's {name}`LinearMap.IsNonneg` for the scoped partial order {name}`Complex.partialOrder` on
$`\mathbb{C}` (activate it with {syntax command}`open scoped ComplexOrder`), and Mathlib's
{name}`LinearMap.IsPosSemidef` bundles {name}`LinearMap.IsSymm` with it; over $`\mathbb{C}` the
nonnegativity half alone therefore already gives positive semidefiniteness.

## Main statements

* {forward}`LinearMap.isSymm_iff_forall_isSelfAdjoint`: a sesquilinear form over $`\mathbb{C}` is
  Hermitian exactly when all its diagonal values are self-adjoint, that is, real.
* {forward}`LinearMap.IsNonneg.isSymm`: a nonnegative sesquilinear form over $`\mathbb{C}` is
  Hermitian.
-/

public section

namespace LinearMap

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- *A sesquilinear form over $`\mathbb{C}` is Hermitian exactly when its diagonal is real*:
$`\operatorname{starRingEnd}(\mathbb{C}, H(x, y)) = H(y, x)` for all $`x` and $`y` if and only if
$`H(x, x)` is self-adjoint for every $`x`. No order on $`\mathbb{C}` is involved. -/
theorem isSymm_iff_forall_isSelfAdjoint {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    H.IsSymm ↔ ∀ x, IsSelfAdjoint (H x x) := by
  refine ⟨fun hH x => (starRingEnd_apply (H x x)).symm.trans (hH.eq x x), fun h => ⟨fun x y => ?_⟩⟩
  have real : ∀ z, starRingEnd ℂ (H z z) = H z z := fun z => by
    rw [starRingEnd_apply]; exact (h z).star_eq
  -- Polarize: the real diagonal values at `x + y` and `x + I • y` recover `H x y` from `H y x`.
  have h1 := real (x + y)
  have h2 := real (x + Complex.I • y)
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    map_mul, map_neg, Complex.conj_I, RingHom.id_apply, real] at h1 h2
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
    (1 / 2 : ℂ) * (h1 + Complex.I * h2)

open scoped ComplexOrder in
/-- *A nonnegative sesquilinear form over $`\mathbb{C}` is Hermitian*: for the scoped partial order
{name}`Complex.partialOrder`, $`0 \le H x x` for every $`x` already gives
$`\operatorname{starRingEnd}(\mathbb{C}, H(x, y)) = H(y, x)`. So {lean}`H.IsNonneg` alone yields
{lean}`H.IsPosSemidef`, as {lean}`(⟨hH.isSymm, hH⟩ : H.IsPosSemidef)`. -/
theorem IsNonneg.isSymm {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hH : H.IsNonneg) : H.IsSymm :=
  isSymm_iff_forall_isSelfAdjoint.mpr fun x => IsSelfAdjoint.of_nonneg (hH.nonneg x)

end LinearMap
