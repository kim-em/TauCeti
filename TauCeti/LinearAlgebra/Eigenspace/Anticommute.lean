/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.Smul
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspaces of anticommuting endomorphisms

Let $`f` and $`g` be endomorphisms of a module with $`f \cdot g + g \cdot f = 0`. Then
$`(f + \mu) g = -g (f - \mu)`, so $`g` carries the generalized $`\mu`-eigenspace of $`f` into its
generalized $`-\mu`-eigenspace, for every exponent. When $`g = e` is invertible, its inverse also
anticommutes with $`f`, and $`e` identifies the two generalized eigenspaces, which therefore have
equal {forward_lean (ns := Module.End)}`finrank`. In particular, for a finite-dimensional vector
space over a field, the eigenvalues of $`f` come in pairs $`\pm\mu` with equal geometric and
algebraic multiplicities, and $`e` preserves every generalized eigenspace of $`f` at $`0`.

The basic example is a shape operator $`S` of a complex submanifold, which anticommutes with the
complex structure $`J`: its principal curvatures come in pairs $`\pm\kappa`.

## Main declarations

* {forward}`Module.End.genEigenspace_neg`: the generalized eigenspaces of $`-f` are those of $`f` at
  the negated eigenvalue.
* {forward}`Module.End.mapsTo_genEigenspace_neg_of_anticommute`: an endomorphism anticommuting with
  $`f` maps the generalized $`\mu`-eigenspace of $`f` into its generalized $`-\mu`-eigenspace.
* {forward}`Module.End.map_genEigenspace_of_anticommute`: for an invertible such endomorphism this
  is an equality of submodules.
* {forward}`Module.End.genEigenspaceEquivOfAnticommute`: the induced linear equivalence between the
  generalized $`\mu`- and $`-\mu`-eigenspaces.
* {forward}`Module.End.finrank_genEigenspace_neg_of_anticommute`: the two generalized eigenspaces
  have the same dimension.
* {forward}`Module.End.hasUnifEigenvalue_neg_iff_of_anticommute`: $`-\mu` is a (generalized)
  eigenvalue exactly when $`\mu` is.

## References

* J. Milnor, _Morse Theory_, Princeton University Press, 1963, Section 7.
-/

public section

open Set

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The generalized eigenspaces of $`-f` are the generalized eigenspaces of {lean}`f` at the negated
eigenvalue. -/
@[simp]
theorem genEigenspace_neg (f : End R M) (μ : R) (k : ℕ∞) :
    (-f).genEigenspace μ k = f.genEigenspace (-μ) k := by
  simpa using genEigenspace_smul f (isUnit_one.neg.isSMulRegular M) (-μ) k

variable {f : End R M}

/-- An endomorphism {lean}`g` anticommuting with {lean}`f` maps the generalized {lean}`μ`-eigenspace
of {lean}`f` into its generalized $`-\mu`-eigenspace. -/
theorem mapsTo_genEigenspace_neg_of_anticommute {g : End R M} (h : f * g + g * f = 0)
    (μ : R) (k : ℕ∞) :
    MapsTo g (f.genEigenspace μ k) (f.genEigenspace (-μ) k) := by
  have hg : (-f) ∘ₗ g = g ∘ₗ f := by
    rw [LinearMap.neg_comp, ← mul_eq_comp, eq_neg_of_add_eq_zero_left h, neg_neg, mul_eq_comp]
  rw [← genEigenspace_neg]
  exact mapsTo_genEigenspace_of_comp g hg μ k

/-- The inverse of an invertible endomorphism anticommuting with {lean}`f` also anticommutes with
{lean}`f`. -/
theorem mul_symm_add_symm_mul_eq_zero {e : M ≃ₗ[R] M} (h : f * e + e * f = 0) :
    f * e.symm + e.symm * f = 0 := by
  ext x
  simpa [add_comm] using congrArg e.symm (LinearMap.congr_fun h (e.symm x))

/-- An invertible endomorphism {lean}`e` anticommuting with {lean}`f` maps the generalized
{lean}`μ`-eigenspace of {lean}`f` onto its generalized $`-\mu`-eigenspace. -/
theorem map_genEigenspace_of_anticommute (e : M ≃ₗ[R] M) (h : f * e + e * f = 0) (μ : R)
    (k : ℕ∞) :
    (f.genEigenspace μ k).map (e : M →ₗ[R] M) = f.genEigenspace (-μ) k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx ↦
    mapsTo_genEigenspace_neg_of_anticommute h μ k hx) fun y hy ↦ ?_
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  simpa using mapsTo_genEigenspace_neg_of_anticommute (mul_symm_add_symm_mul_eq_zero h) (-μ) k hy

/-- An invertible endomorphism {lean}`e` anticommuting with {lean}`f` restricts to a linear
equivalence between the generalized {lean}`μ`- and $`-\mu`-eigenspaces of {lean}`f`. -/
def genEigenspaceEquivOfAnticommute (e : M ≃ₗ[R] M) (h : f * e + e * f = 0) (μ : R)
    (k : ℕ∞) :
    f.genEigenspace μ k ≃ₗ[R] f.genEigenspace (-μ) k :=
  e.ofSubmodules _ _ (map_genEigenspace_of_anticommute e h μ k)

@[simp]
theorem coe_genEigenspaceEquivOfAnticommute_apply (e : M ≃ₗ[R] M) (h : f * e + e * f = 0)
    (μ : R) (k : ℕ∞) (x : f.genEigenspace μ k) :
    (genEigenspaceEquivOfAnticommute e h μ k x : M) = e x := by
  rw [genEigenspaceEquivOfAnticommute, LinearEquiv.ofSubmodules_apply]

@[simp]
theorem coe_genEigenspaceEquivOfAnticommute_symm_apply (e : M ≃ₗ[R] M)
    (h : f * e + e * f = 0) (μ : R) (k : ℕ∞) (x : f.genEigenspace (-μ) k) :
    ((genEigenspaceEquivOfAnticommute e h μ k).symm x : M) = e.symm x := by
  rw [genEigenspaceEquivOfAnticommute, LinearEquiv.ofSubmodules_symm_apply]

/-- If an invertible endomorphism anticommutes with {lean}`f`, the generalized {lean}`μ`- and
$`-\mu`-eigenspaces of {lean}`f` have the same {name}`finrank`. For a finite-dimensional vector
space over a field, these are the geometric multiplicities of {lean}`μ` and $`-\mu` when $`k = 1`,
and their algebraic multiplicities when $`k = \top`. -/
theorem finrank_genEigenspace_neg_of_anticommute (e : M ≃ₗ[R] M) (h : f * e + e * f = 0)
    (μ : R) (k : ℕ∞) :
    Module.finrank R (f.genEigenspace (-μ) k) = Module.finrank R (f.genEigenspace μ k) :=
  (genEigenspaceEquivOfAnticommute e h μ k).finrank_eq.symm

/-- If an invertible endomorphism anticommutes with {lean}`f`, then $`-\mu` is a generalized
eigenvalue of {lean}`f` exactly when {lean}`μ` is. -/
theorem hasUnifEigenvalue_neg_iff_of_anticommute (e : M ≃ₗ[R] M) (h : f * e + e * f = 0)
    {μ : R} {k : ℕ∞} :
    f.HasUnifEigenvalue (-μ) k ↔ f.HasUnifEigenvalue μ k := by
  rw [HasUnifEigenvalue, HasUnifEigenvalue, ← map_genEigenspace_of_anticommute e h μ k,
    Submodule.map_ne_bot_iff]

/-- If an invertible endomorphism anticommutes with {lean}`f`, then $`-\mu` is an eigenvalue of
{lean}`f` exactly when {lean}`μ` is. -/
theorem hasEigenvalue_neg_iff_of_anticommute (e : M ≃ₗ[R] M) (h : f * e + e * f = 0)
    {μ : R} :
    f.HasEigenvalue (-μ) ↔ f.HasEigenvalue μ :=
  hasUnifEigenvalue_neg_iff_of_anticommute e h

end Module.End
