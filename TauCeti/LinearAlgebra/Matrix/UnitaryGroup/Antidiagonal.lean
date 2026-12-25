/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude
import TauCeti.Algebra.Group.Pi.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The split skew-hermitian form and its unitary similitudes

Let $`\sigma` be a ring endomorphism of a commutative ring $`A`. On $`A^{m + m}`, with basis vectors
$`u_i = e_i` and $`f_i = e_{2m-1-i}`, the antidiagonal matrix $`Q` =
{forward_lean}`TauCeti.JAntidiag m A` of the alternating form $`[[0, H], [-H, 0]]` is also the Gram
matrix of the $`\sigma`-sesquilinear form

$`B(x, y) = \sigma(x)^T Q y = \sum_i (\sigma(x_{u_i}) y_{f_i} - \sigma(x_{f_i}) y_{u_i})`

({forward}`TauCeti.comp_dotProduct_JAntidiag_mulVec`). Since $`Q` has integer entries and
$`Q^T = -Q`, the form is skew-hermitian for an involution $`\sigma`: $`\sigma(B(x, y)) = -B(y, x)`.
For complex conjugation on a CM field $`F` this is the split skew-hermitian space of dimension $`2m`
defining the quasi-split unitary similitude group, whose points form the group
{name}`Matrix.similitudeGroupOf` of $`Q` and $`\sigma`.

This file records two facts about this form.

* The $`K`-valued trace form $`\operatorname{Tr}_{A/K} B(x, y)` ({name}`Matrix.sesqTraceForm`) is
  alternating, in every characteristic ({forward}`TauCeti.isAlt_sesqTraceForm_JAntidiag`):
  $`B(x, x)` is a sum of terms $`\sigma(w) - w`, which have trace zero. Hence it is also
  skew-symmetric ({name}`LinearMap.IsAlt.neg`). For a CM field over $`\mathbb{Q}` this is the
  alternating form $`tr_{F/\mathbb{Q}} \langle x, y\rangle` of the PEL datum.
* The multiplier of a unitary similitude is fixed by $`\sigma`
  ({forward}`TauCeti.apply_snd_eq_self_of_mem_similitudeGroupOf_JAntidiag`): the condition
  $`\sigma(c) = c` on the similitude factor is automatic once $`m > 0`.

## Main results

* {forward}`TauCeti.comp_dotProduct_JAntidiag_mulVec`: the explicit formula for $`B(x, y)`.
* {forward}`TauCeti.isAlt_sesqTraceForm_JAntidiag`: the trace form is alternating.
* {forward}`TauCeti.apply_snd_eq_self_of_mem_similitudeGroupOf_JAntidiag`: similitude factors are
  $`\sigma`-invariant.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

open Matrix

namespace TauCeti

variable {m : ℕ} {A : Type*} [CommRing A]

/-- *The split skew-hermitian form in coordinates.* For the antidiagonal Gram matrix $`Q`,
$`\sigma(x)^T Q y = \sum_i (\sigma(x_{u_i}) y_{f_i} - \sigma(x_{f_i}) y_{u_i})`, where $`u_i = e_i`
and $`f_i = e_{2m-1-i}`. -/
theorem comp_dotProduct_JAntidiag_mulVec (σ : A →+* A) (x y : Fin (m + m) → A) :
    (σ ∘ x) ⬝ᵥ (JAntidiag m A *ᵥ y) = ∑ i : Fin m,
      (σ (x (i.castAdd m)) * y (i.rev.addNat m) - σ (x (i.rev.addNat m)) * y (i.castAdd m)) := by
  rw [dotProduct, Fin.sum_univ_add, Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · rw [← Equiv.sum_comp Fin.revPerm]
    simp [Fin.natAdd_eq_addNat]

/-- *The trace form of the split skew-hermitian form is alternating.* For an involutive
{lean}`K`-algebra endomorphism {lean}`σ` of {lean}`A`,
$`\operatorname{Tr}_{A/K}(\sigma(x)^T Q x) = 0` for the antidiagonal matrix $`Q`, in every
characteristic. -/
theorem isAlt_sesqTraceForm_JAntidiag {K : Type*} [CommRing K] [Algebra K A] {σ : A →ₐ[K] A}
    (hσ : Function.Involutive σ) : (sesqTraceForm K σ (JAntidiag m A)).IsAlt := by
  intro x
  rw [sesqTraceForm_apply, ← AlgHom.coe_toRingHom, comp_dotProduct_JAntidiag_mulVec, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  -- the `i`-th term is `σ(w) - w` for `w = σ(x_{f_i}) x_{u_i}`, and `σ` preserves the trace
  have hw : σ (x (i.castAdd m)) * x (i.rev.addNat m) =
      AlgEquiv.ofBijective σ hσ.bijective (σ (x (i.rev.addNat m)) * x (i.castAdd m)) := by
    rw [AlgEquiv.ofBijective_apply, map_mul, hσ, mul_comm]
  rw [AlgHom.coe_toRingHom, map_sub, hw, Algebra.trace_eq_of_algEquiv, sub_self]

/-- *Similitude factors are {lean}`σ`-invariant.* For an involution {lean}`σ` of {lean}`A` and
$`m > 0`, the multiplier $`c \in A^x` of a similitude $`\sigma(g)^T Q g = c Q` of the antidiagonal
matrix $`Q` satisfies $`\sigma(c) = c`: the condition is forced by the skew-hermitian symmetry of
$`Q`. -/
theorem apply_snd_eq_self_of_mem_similitudeGroupOf_JAntidiag [NeZero m] {σ : A →+* A}
    (hσ : Function.Involutive σ)
    {p : GL (Fin (m + m)) A × Aˣ} (hp : p ∈ similitudeGroupOf A σ (JAntidiag m A)) :
    σ p.2 = p.2 := by
  classical
  have hQ : ((JAntidiag m A).map σ)ᵀ = (-1 : A) • JAntidiag m A := by simp
  -- `B(u, v) = 1` for `u = u_0` and `v = f_0`
  set u : Fin (m + m) → A := Pi.single ((0 : Fin m).castAdd m) 1
  set v : Fin (m + m) → A := Pi.single ((0 : Fin m).rev.addNat m) 1
  have huv : (σ ∘ u) ⬝ᵥ (JAntidiag m A *ᵥ v) = 1 := by
    simp [u, v, TauCeti.map_comp_single]
  have hvu : (σ ∘ v) ⬝ᵥ (JAntidiag m A *ᵥ u) = -1 := by
    have := apply_comp_dotProduct_mulVec hσ hQ u v
    rw [huv, map_one] at this
    linear_combination this
  have h := mem_similitudeGroupOf_iff_forall.mp hp
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  -- apply `σ` to `B(g u, g v) = c B(u, v)` and use `σ(B(x, y)) = -B(y, x)` on the left
  have key := congrArg σ (h u v)
  rw [apply_comp_dotProduct_mulVec hσ hQ, map_mul, huv, map_one, h, hvu] at key
  linear_combination -key

end TauCeti
