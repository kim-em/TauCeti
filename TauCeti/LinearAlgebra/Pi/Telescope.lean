/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Algebra.Ring.Commute
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted shifts and telescope maps of sequences

Let $`a` be a sequence of elements of a commutative semiring $`R` and $`M` an $`R`-module. The
weighted shift {forward}`TauCeti.weightedShift` of $`M` and $`a` is the endomorphism
$`(x_k) \mapsto (a_k \cdot x_{k+1})` of the module $`\mathbb{N} \to M` of sequences in $`M`; its
$`n`-th power multiplies $`x_{k+n}` by the product $`a_k \cdots a_{k+n-1}`
({forward}`TauCeti.weightedShift_pow_apply`). When $`M` is an additive group, the telescope map
{forward}`TauCeti.seqTelescope` of $`M` and $`a`, which is $`1 -` {forward}`TauCeti.weightedShift`
of $`M` and $`a` sends $`(x_k)` to $`(x_k - a_k \cdot x_{k+1})`. It is the shift map of the tower
$`M \leftarrow a_0 M \leftarrow a_1 M \leftarrow \cdots`, whose transition $`M_{k+1} \to M_k` is
multiplication by $`a_k`: its kernel is the module of families with $`x_k = a_k \cdot x_{k+1}` for
all $`k`, the limit of the tower, and its cokernel is $`\lim^1` of the tower. Through the telescope
presentation of a sequential colimit $`R \to a_0 R \to a_1 R \to \cdots`, these maps compute
$`\operatorname{Hom}` and $`\operatorname{Ext}` out of localizations at countably generated
multiplicative sets, such as the localization of $`R[q]` at all $`q^m - 1`.

If the telescope map is injective and every $`a_k` acts surjectively, then $`M = 0`
({forward}`TauCeti.subsingleton_of_injective_seqTelescope`): this is Nakayama's lemma for the tower.

If the telescope map of a constant sequence $`f` is bijective on $`M`, then $`1 - f \cdot W` is
bijective for every endomorphism $`W` of $`M`
({forward}`Function.Bijective.bijective_one_sub_smul_of_seqTelescope`): the telescope map sends the
orbit $`n \mapsto W^n x` to the orbit of $`(1 - f \cdot W) x`. Applied to endomorphisms of
$`\mathbb{N} \to M`, this shows that the elements $`f` whose constant telescope map is bijective on
$`M` are closed under multiples $`r \cdot f` and sums $`f + g`.

## Main definitions

* {forward}`TauCeti.weightedShift` of $`M` and $`a`: the map $`(x_k) \mapsto (a_k \cdot x_{k+1})` on
  $`\mathbb{N} \to M`.
* {forward}`TauCeti.seqTelescope` of $`M` and $`a`: the map
  $`(x_k) \mapsto (x_k - a_k \cdot x_{k+1})` on $`\mathbb{N} \to M`.

## Main results

* {forward}`TauCeti.weightedShift_pow_apply`: the powers of a weighted shift.
* {forward}`TauCeti.bijective_seqTelescope_iff_of_linearEquiv`: bijectivity of the telescope map is
  invariant under linear equivalences.
* {forward}`TauCeti.subsingleton_of_injective_seqTelescope`: a module with injective telescope map
  on which every $`a_k` acts surjectively is zero.
* {forward}`Function.Bijective.bijective_one_sub_smul_of_seqTelescope`: if the telescope map of the
  constant sequence $`f` is bijective on $`M`, then $`1 - f \cdot W` is bijective for every
  $`W` in {name}`Module.End` $`R` $`M`.
* {forward}`TauCeti.bijective_seqTelescope_pi`: the telescope map is bijective on a product of
  modules on each of which it is bijective.
* {forward}`Function.Bijective.seqTelescope_const_mul`,
  {forward}`Function.Bijective.seqTelescope_const_add`: bijectivity of the telescope map of the
  constant sequence $`f` passes to $`r \cdot f`, and from $`f` and $`g` to $`f + g`.

## References

* [src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean][DividedPowerEnvelope]
  (the source's lemma
  [New.Variety.IsCompleteTorsionFree.bijective\_one\_sub\_smul][DividedPowerEnvelope-406] on
  complete torsion-free modules) in
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207`, Apache
  2.0, Copyright 2026 Anthropic, PBC. The proof of
  {forward}`Function.Bijective.bijective_one_sub_smul_of_seqTelescope` is adapted from this lemma,
  with the telescope map in place of derived completeness.

[DividedPowerEnvelope]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean
[DividedPowerEnvelope-406]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean#L406
-/

public section

open Finset Function

namespace TauCeti

variable {R : Type*} [CommSemiring R]

section WeightedShift

variable {M : Type*} [AddCommMonoid M] [Module R M]

variable (M) in
/-- The weighted shift $`(x_k) \mapsto (a_k \cdot x_{k+1})` of a sequence {lean}`a` of scalars, on
sequences in {lean}`M`. -/
def weightedShift (a : ℕ → R) : Module.End R (ℕ → M) :=
  LinearMap.pi fun k ↦ a k • LinearMap.proj (k + 1)

/-- The {lean}`k`-th term of the weighted shift of {lean}`x` is $`a_k \cdot x_{k+1}`. -/
@[simp]
theorem weightedShift_apply (a : ℕ → R) (x : ℕ → M) (k : ℕ) :
    weightedShift M a x k = a k • x (k + 1) :=
  (rfl)

/-- The {lean}`n`-th power of the weighted shift by {lean}`a` multiplies $`x_{k+n}` by the product
of the {lean}`n` terms of {lean}`a` from $`a_k` on. -/
theorem weightedShift_pow_apply (a : ℕ → R) (n : ℕ) (x : ℕ → M) (k : ℕ) :
    (weightedShift M a ^ n) x k = (∏ j ∈ Ico k (k + n), a j) • x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    simp [pow_succ, mul_apply_eq_comp, ih, smul_smul, ← Nat.add_assoc,
      prod_Ico_succ_top (Nat.le_add_right k n)]

end WeightedShift

section SeqTelescope

variable {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

variable (M) in
/-- The telescope map $`(x_k) \mapsto (x_k - a_k \cdot x_{k+1})` of a sequence {lean}`a` of scalars,
on sequences in {lean}`M`. It is the shift map of the tower
$`M \leftarrow a_0 M \leftarrow a_1 M \leftarrow \cdots`, whose transition $`M_{k+1} \to M_k` is
multiplication by $`a_k`, so its kernel and cokernel are the $`\lim` and $`\lim^1` of this tower. -/
def seqTelescope (a : ℕ → R) : (ℕ → M) →ₗ[R] (ℕ → M) :=
  LinearMap.id - weightedShift M a

/-- The {lean}`k`-th term of the telescope of {lean}`x` is $`x_k - a_k \cdot x_{k+1}`. -/
@[simp]
theorem seqTelescope_apply (a : ℕ → R) (x : ℕ → M) (k : ℕ) :
    seqTelescope M a x k = x k - a k • x (k + 1) :=
  (rfl)

/-- The telescope map is one minus the weighted shift. -/
theorem seqTelescope_eq_one_sub (a : ℕ → R) : seqTelescope M a = 1 - weightedShift M a :=
  (rfl)

/-- The telescope map of a sequence of scalars commutes with a linear map applied termwise. -/
theorem compLeft_comp_seqTelescope (a : ℕ → R) (g : M →ₗ[R] N) :
    g.compLeft ℕ ∘ₗ seqTelescope M a = seqTelescope N a ∘ₗ g.compLeft ℕ := by
  ext x k
  simp

/-- The telescope map of a sequence of scalars is bijective on {lean}`M` if and only if it is
bijective on a module linearly equivalent to {lean}`M`. -/
theorem bijective_seqTelescope_iff_of_linearEquiv (e : M ≃ₗ[R] N) (a : ℕ → R) :
    Bijective (seqTelescope M a) ↔ Bijective (seqTelescope N a) := by
  have he : Bijective (e.toLinearMap.compLeft ℕ) :=
    ⟨e.injective.comp_left, e.surjective.comp_left⟩
  rw [← Bijective.of_comp_iff' he, ← LinearMap.coe_comp, compLeft_comp_seqTelescope,
    LinearMap.coe_comp, Bijective.of_comp_iff _ he]

/-- *Nakayama's lemma for telescopes.* If the telescope map of {lean}`a` is injective on {lean}`M`
and every $`a_k` acts surjectively on {lean}`M`, then $`M = 0`. -/
theorem subsingleton_of_injective_seqTelescope {a : ℕ → R} (h : Injective (seqTelescope M a))
    (ha : ∀ k, Surjective fun y : M ↦ a k • y) : Subsingleton M := by
  choose s hs using ha
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  -- Lift `y` step by step along multiplication by `aₖ` to a family `(xₖ)` with `x₀ = y` and
  -- `xₖ = aₖ • xₖ₊₁`, which the telescope map sends to zero.
  let x : ℕ → M := fun k ↦ Nat.rec (motive := fun _ ↦ M) y (fun k z ↦ s k z) k
  have hx : seqTelescope M a x = seqTelescope M a 0 := by
    ext k
    simp [x, hs]
  exact congrFun (h hx) 0

/-- *Neumann invertibility from a bijective telescope.* If the telescope map
$`(x_k) \mapsto (x_k - f \cdot x_{k+1})` is bijective on {lean}`M`, then $`1 - f \cdot W` is
bijective for every {lean}`R`-linear endomorphism {lean}`W` of {lean}`M`. -/
theorem _root_.Function.Bijective.bijective_one_sub_smul_of_seqTelescope {f : R}
    (h : Bijective (seqTelescope M fun _ ↦ f)) (W : Module.End R M) :
    Bijective (1 - f • W : Module.End R M) := by
  -- The telescope map sends the orbit `n ↦ Wⁿ x` to the orbit of `(1 - f • W) x`.
  have horbit (x : M) : seqTelescope M (fun _ ↦ f) (fun n ↦ (W ^ n) x) =
      fun n ↦ (W ^ n) ((1 - f • W) x) := funext fun n ↦ by
    simp [pow_succ]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have h0 : (fun n ↦ (W ^ n) x) = 0 :=
      (map_eq_zero_iff _ h.1).1 <| by rw [horbit, hx]; ext; simp
    simpa using congrFun h0 0
  · -- Solve the telescope equation with right side the orbit of `y`; applying `1 - f • W`
    -- termwise to the solution gives a sequence with the same telescope as this orbit.
    obtain ⟨u, hu⟩ := h.2 fun n ↦ (W ^ n) y
    have hφu : (1 - f • W).compLeft ℕ u = fun n ↦ (W ^ n) y := h.1 <| by
      calc seqTelescope M (fun _ ↦ f) ((1 - f • W).compLeft ℕ u)
          = (1 - f • W).compLeft ℕ (seqTelescope M (fun _ ↦ f) u) :=
            (LinearMap.congr_fun (compLeft_comp_seqTelescope _ (1 - f • W)) u).symm
        _ = fun n ↦ ((1 - f • W) * W ^ n) y := by
            rw [hu]
            funext n
            simp only [LinearMap.compLeft_apply, comp_apply, mul_apply_eq_comp]
        _ = fun n ↦ (W ^ n * (1 - f • W)) y := funext fun n ↦ by
            rw [((Commute.self_pow W n).one_sub_smul_left f).eq]
        _ = _ := (horbit y).symm
    exact ⟨u 0, by
      simpa only [LinearMap.compLeft_apply, comp_apply, pow_zero, one_apply_eq_self] using
        congrFun hφu 0⟩

/-- The telescope map of {lean}`a` is bijective on a product of modules on each of which it is
bijective: up to swapping the two indices, it is the product of the telescope maps of the
factors. -/
theorem bijective_seqTelescope_pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] {a : ℕ → R} (h : ∀ i, Bijective (seqTelescope (M i) a)) :
    Bijective (seqTelescope (∀ i, M i) a) := by
  have hpi : ⇑(seqTelescope (∀ i, M i) a) = Equiv.piComm (fun (_ : ι) (_ : ℕ) ↦ _) ∘
      Pi.map (fun i ↦ seqTelescope (M i) a) ∘ Equiv.piComm fun (_ : ℕ) (i : ι) ↦ M i := by
    ext x n i
    simp [Equiv.piComm, swap]
  rw [hpi]
  exact (Equiv.bijective _).comp ((Bijective.piMap h).comp (Equiv.bijective _))

/-- If the telescope map $`(x_k) \mapsto (x_k - f \cdot x_{k+1})` is bijective on {lean}`M`, then so
is the telescope map $`(x_k) \mapsto (x_k - (r \cdot f) \cdot x_{k+1})` for every {lean}`r`. -/
theorem _root_.Function.Bijective.seqTelescope_const_mul {f : R}
    (h : Bijective (seqTelescope M fun _ ↦ f)) (r : R) :
    Bijective (seqTelescope M fun _ ↦ r * f) := by
  -- The telescope map of `r * f` is `1 - f • W` for the weighted shift `W = (xₖ) ↦ (r • xₖ₊₁)`.
  have hW : seqTelescope M (fun _ ↦ r * f) = 1 - f • weightedShift M (fun _ ↦ r) := by
    ext x n
    simp [smul_smul, mul_comm]
  rw [hW]
  exact (bijective_seqTelescope_pi fun _ : ℕ ↦ h).bijective_one_sub_smul_of_seqTelescope _

/-- If the telescope maps $`(x_k) \mapsto (x_k - f \cdot x_{k+1})` and
$`(x_k) \mapsto (x_k - g \cdot x_{k+1})` are bijective on {lean}`M`, then so is the telescope map
$`(x_k) \mapsto (x_k - (f + g) \cdot x_{k+1})`. -/
theorem _root_.Function.Bijective.seqTelescope_const_add {f g : R}
    (hf : Bijective (seqTelescope M fun _ ↦ f)) (hg : Bijective (seqTelescope M fun _ ↦ g)) :
    Bijective (seqTelescope M fun _ ↦ f + g) := by
  -- With `T` the telescope map of `f` and `S` the shift, the telescope map of `f + g` is
  -- `T - g • S = T (1 - g • T⁻¹ S)`.
  let T := LinearEquiv.ofBijective (seqTelescope M fun _ ↦ f) hf
  let S : Module.End R (ℕ → M) := weightedShift M fun _ ↦ 1
  have hTT : (T.toLinearMap * T.symm.toLinearMap : Module.End R (ℕ → M)) = 1 := T.comp_symm
  have hT : seqTelescope M (fun _ ↦ f + g) =
      T.toLinearMap * (1 - g • (T.symm.toLinearMap * S)) :=
    calc seqTelescope M (fun _ ↦ f + g) = T.toLinearMap - g • S := by
          ext x n
          simp [T, S, add_smul, sub_sub]
      _ = T.toLinearMap * 1 - g • (T.toLinearMap * T.symm.toLinearMap * S) := by simp [hTT]
      _ = _ := by rw [mul_sub, mul_smul_comm, mul_assoc]
  rw [hT]
  exact T.bijective.comp
    ((bijective_seqTelescope_pi fun _ : ℕ ↦ hg).bijective_one_sub_smul_of_seqTelescope _)

end SeqTelescope

end TauCeti
