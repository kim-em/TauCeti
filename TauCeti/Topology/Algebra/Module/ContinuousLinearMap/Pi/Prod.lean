/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous linear maps on products and Pi types

This file collects supplementary results about continuous linear maps on indexed products
$`\iota \to R`.

## Main results

* {forward}`ContinuousLinearMap.eq_smul_id_of_unique`: every continuous linear endomorphism of a
  one-coordinate space $`\iota \to R` over a topological commutative semiring $`R` with continuous
  scalar multiplication is a scalar multiple of the identity.
* {forward}`ContinuousLinearMap.update_proj_apply`: the family of projections
  {name}`ContinuousLinearMap.proj` updated by {name}`Function.update` at $`i` to $`\alpha`, which
  replaces the projection to the coordinate $`i` by $`\alpha`, evaluates at $`j` and $`v` to the
  coordinate $`j` of the update of $`v` at $`i` to $`\alpha(v)`.
* {forward}`ContinuousLinearMap.mem_ker_pi_proj_comp`: a vector lies in the kernel of the
  coordinates of $`q` labelled by a set $`t` exactly when these coordinates of $`q` vanish at it.
* {forward}`ContinuousLinearMap.restrictScalars_proj`: restricting the scalars of a coordinate
  projection gives the coordinate projection over the smaller ring, for example the complex
  projection of $`\iota \to \mathbb{C}` viewed as a real-linear map is the real projection.
* {forward}`Fin.coe_compRightL_succ`: right composition with {name}`Fin.succ`, the bundled
  continuous linear map {name}`Pi.compRightL` along {name}`Fin.succ`, is {name}`Fin.tail`.
  Rewriting with this equation lets the derivative of a function of {forward_lean}`Fin.tail z` be
  read off from the derivative {name}`Pi.compRightL` along {name}`Fin.succ` of the tail.
-/

public section

namespace ContinuousLinearMap

section CommSemiring

variable {R : Type*} [CommSemiring R] [TopologicalSpace R]

/-- Every continuous linear endomorphism of a one-coordinate space $`\iota \to R` is a scalar
multiple of the identity. -/
theorem eq_smul_id_of_unique {ι : Type*} [Unique ι] [ContinuousConstSMul R R]
    (T : (ι → R) →L[R] (ι → R)) :
    T = T (fun _ ↦ 1) default • ContinuousLinearMap.id R (ι → R) := by
  ext v i
  have hv : v = v default • (fun _ : ι ↦ (1 : R)) := by
    ext j
    simp [Unique.eq_default j]
  conv_lhs => rw [hv]
  simp [Unique.eq_default i, mul_comm]

end CommSemiring

/-- Evaluating the family {lean}`Function.update (fun m ↦ proj m) i α`, which replaces the
projection to the coordinate {lean}`i` by the continuous linear map {lean}`α`, at {lean}`j` and
{lean}`v` gives the coordinate {lean}`j` of {lean}`Function.update v i (α v)`. With
{name}`ContinuousLinearMap.coe_pi'`, {tactic}`simp` uses it to evaluate
{lean}`pi (Function.update (fun m ↦ proj m) i α) v`. -/
@[simp]
theorem update_proj_apply {ι R : Type*} [DecidableEq ι] [Semiring R]
    {φ : ι → Type*} [∀ m, TopologicalSpace (φ m)] [∀ m, AddCommMonoid (φ m)] [∀ m, Module R (φ m)]
    (i : ι) (α : (∀ m, φ m) →L[R] φ i) (j : ι) (v : ∀ m, φ m) :
    Function.update (fun m ↦ proj m) i α j v = Function.update v i (α v) j :=
  Function.apply_update (fun _ g ↦ g v) (fun m ↦ proj m) i α j

section Pi

variable {R M ι : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  {φ : ι → Type*} [∀ i, TopologicalSpace (φ i)] [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)]

/-- A vector lies in the kernel of the coordinates of {lean}`q` labelled by a set {lean}`t` exactly
when these coordinates of {lean}`q` vanish at it. -/
theorem mem_ker_pi_proj_comp {q : M →L[R] ∀ i, φ i} {t : Set ι} {v : M} :
    v ∈ (pi fun i : t ↦ (proj (i : ι)).comp q).ker ↔ ∀ i ∈ t, q v i = 0 := by
  rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
  simp only [coe_coe, pi_apply, comp_apply, proj_apply, Pi.zero_apply]

/-- Restricting the scalars of the coordinate projection over {lean}`A` to {lean}`R` gives the
coordinate projection over {lean}`R`; for example, the complex projection of
$`\iota \to \mathbb{C}`, viewed as a real-linear map, is the real projection. -/
@[simp]
theorem restrictScalars_proj {A : Type*} [Semiring A] [∀ i, Module A (φ i)] (i : ι)
    [LinearMap.CompatibleSMul (∀ i, φ i) (φ i) R A] :
    (proj (R := A) (φ := φ) i).restrictScalars R = proj i :=
  rfl

end Pi

end ContinuousLinearMap

namespace Fin

variable {R : Type*} [Semiring R] {n : ℕ} {φ : Fin (n + 1) → Type*}
  [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] [∀ i, TopologicalSpace (φ i)]

/-- The bundled continuous linear map {lean}`Pi.compRightL R φ Fin.succ` is {name}`Fin.tail`. -/
theorem coe_compRightL_succ : ⇑(Pi.compRightL R φ Fin.succ) = Fin.tail := by
  ext z i
  simp [Fin.tail_def]

end Fin
