/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.TensorProduct.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# One-variable basis of the rational divided power pre-envelope

Let $`B` be a $`\mathbb{Z}`-torsion-free commutative ring and $`T` a $`B`-algebra with a $`B`-basis
of the form $`u_a \cdot v^n` ($`a \in I`, $`n \in \mathbb{N}`). For $`t \in B` and
$`z = \operatorname{algebraMap}(B, T, t) - v`, this file constructs a $`B`-basis of
{name}`TauCeti.rationalPDPreEnvelope` of $`T` at $`\{z\}` consisting of the elements
$`\operatorname{algebraMap}(T, -, u_a) \cdot`
{forward_lean (ns := TauCeti.rationalPDPreEnvelope)}`dpowGen (Set.mem_singleton z) n`.

More generally,
{forward (full := TauCeti.rationalPDPreEnvelope.span_mul_dpowGen_eq_top)}`span_mul_dpowGen_eq_top`
shows that spanning of $`T` by $`u_a \cdot z^n` implies spanning of
{name}`TauCeti.rationalPDPreEnvelope` of $`T` at $`\{z\}` by
$`u_a \cdot` {forward_lean (ns := TauCeti.rationalPDPreEnvelope)}`dpowGen (Set.mem_singleton z) n`
(with no torsion-freeness assumption on $`B`),
{forward (full := TauCeti.rationalPDPreEnvelope.basisOfMulPow)}`basisOfMulPow` builds the $`B`-basis
when $`T` already has a $`B`-basis $`u_a \cdot z^n`, and
{forward (full := TauCeti.rationalPDPreEnvelope.basisOfShift)}`basisOfShift` deduces the shifted
case $`z = \operatorname{algebraMap}(B, T, t) - v` via the $`B`-linear involution $`v \mapsto t - v`
on $`T`.

## Main definitions

* {forward}`TauCeti.rationalPDPreEnvelope.basisOfMulPow`: the $`B`-basis $`u_a \cdot z^n / n!` of
  {name}`TauCeti.rationalPDPreEnvelope` of $`T` at $`\{z\}` from a $`B`-basis $`u_a \cdot z^n` of
  $`T`.
* {forward}`TauCeti.rationalPDPreEnvelope.basisOfShift`: the $`B`-basis $`u_a \cdot z^n / n!` of
  {name}`TauCeti.rationalPDPreEnvelope` of $`T` at $`\{z\}` from a $`B`-basis $`u_a \cdot v^n` of
  $`T` and $`z = t - v`.

## Main results

* {forward}`TauCeti.rationalPDPreEnvelope.span_mul_dpowGen_eq_top`: $`B`-spanning of $`u_a \cdot`
  {forward_lean (ns := TauCeti.rationalPDPreEnvelope)}`dpowGen (Set.mem_singleton z) n` from a
  spanning family $`u_a \cdot z^n` of $`T`.
* {forward}`TauCeti.rationalPDPreEnvelope.linearIndependent_mul_dpowGen`: $`B`-linear independence
  of $`u_a \cdot`
  {forward_lean (ns := TauCeti.rationalPDPreEnvelope)}`dpowGen (Set.mem_singleton z) n` when $`B` is
  $`\mathbb{Z}`-torsion-free.
* {forward}`TauCeti.rationalPDPreEnvelope.basisOfMulPow_apply`,
  {forward}`TauCeti.rationalPDPreEnvelope.basisOfShift_apply`: evaluation of the constructed bases.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean
(the source's lemma on the existence of a pre-envelope basis).
-/

public section

open scoped Nat TensorProduct

namespace TauCeti.rationalPDPreEnvelope

section Basis

variable {B T I : Type*} [CommRing B] [CommRing T] [Algebra B T]

private noncomputable abbrev mulDpowGen (u : I → T) (z : T) (j : I × ℕ) :
    rationalPDPreEnvelope T {z} :=
  algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) * dpowGen (Set.mem_singleton z) j.snd

private lemma map_mulRight_span_mulDpowGen_le (u : I → T) (z : T) (m : ℕ) :
    (Submodule.span B (Set.range (mulDpowGen u z))).map
        (LinearMap.mulRight B (dpowGen (Set.mem_singleton z) m)) ≤
      Submodule.span B (Set.range (mulDpowGen u z)) := by
  refine (Submodule.map_span_le _ _ _).mpr ?_
  rintro _ ⟨⟨a, n⟩, rfl⟩
  have heq : mulDpowGen u z (a, n) * dpowGen (Set.mem_singleton z) m =
      ((n + m).choose n : ℕ) • mulDpowGen u z (a, n + m) := by
    dsimp only [mulDpowGen]
    rw [mul_assoc, mul_dpowGen, ← nsmul_eq_mul, mul_smul_comm]
  rw [LinearMap.mulRight_apply, heq]
  exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (a, n + m))) _

private lemma algebraMap_mem_span_mulDpowGen (u : I → T) (z : T)
    (hspan : Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd) = ⊤) (t : T) :
    algebraMap T (rationalPDPreEnvelope T {z}) t ∈
      Submodule.span B (Set.range (mulDpowGen u z)) := by
  have hle : (Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd)).map
      (IsScalarTower.toAlgHom B T (rationalPDPreEnvelope T {z})).toLinearMap ≤
      Submodule.span B (Set.range (mulDpowGen u z)) := by
    refine (Submodule.map_span_le _ _ _).mpr ?_
    rintro _ ⟨⟨a, n⟩, rfl⟩
    have heq : algebraMap T (rationalPDPreEnvelope T {z}) (u a * z ^ n) =
        n ! • mulDpowGen u z (a, n) := by
      dsimp only [mulDpowGen]
      rw [map_mul, map_pow, ← factorial_mul_dpowGen (Set.mem_singleton z) n,
        ← nsmul_eq_mul, mul_smul_comm]
    rw [AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply, heq]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (a, n))) _
  exact hle (Submodule.mem_map_of_mem (hspan.symm ▸ Submodule.mem_top))

/-- If $`u_a \cdot z^n` spans {lean}`T` over {lean}`B`, then the family
{lean}`fun (a : I) (n : ℕ) => algebraMap T _ (u a) * dpowGen (Set.mem_singleton z) n`
spans {lean}`rationalPDPreEnvelope T {z}`
over {lean}`B`. -/
theorem span_mul_dpowGen_eq_top (u : I → T) (z : T)
    (hspan : Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd) = ⊤) :
    Submodule.span B (Set.range fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd) = ⊤ := by
  let S : Submodule B (rationalPDPreEnvelope T {z}) :=
    Submodule.span B (Set.range (mulDpowGen u z))
  have h_mul_T : ∀ t : T,
      S.map (LinearMap.mulLeft B (algebraMap T (rationalPDPreEnvelope T {z}) t)) ≤ S := by
    intro t
    refine (Submodule.map_span_le _ _ _).mpr ?_
    rintro _ ⟨⟨a, n⟩, rfl⟩
    rw [LinearMap.mulLeft_apply, mulDpowGen, ← mul_assoc, ← map_mul]
    exact map_mulRight_span_mulDpowGen_le u z n
      (Submodule.mem_map_of_mem (algebraMap_mem_span_mulDpowGen u z hspan (t * u a)))
  have h1 : (1 : rationalPDPreEnvelope T {z}) ∈ S := by
    simpa only [map_one] using algebraMap_mem_span_mulDpowGen u z hspan 1
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have hmem : ∀ s ∈ S, s * x ∈ S := by
    induction x using rationalPDPreEnvelope.induction with
    | dpowGen hx' m =>
      intro s hs
      obtain rfl := Set.mem_singleton_iff.mp hx'
      exact map_mulRight_span_mulDpowGen_le u _ m (Submodule.mem_map_of_mem hs)
    | algebraMap t =>
      intro s hs
      rw [mul_comm]
      exact h_mul_T t (Submodule.mem_map_of_mem hs)
    | add a b iha ihb =>
      intro s hs
      rw [mul_add]
      exact add_mem (iha s hs) (ihb s hs)
    | mul a b iha ihb =>
      intro s hs
      rw [← mul_assoc]
      exact ihb _ (iha s hs)
  simpa only [one_mul] using hmem 1 h1

/-- If {lean}`B` is $`\mathbb{Z}`-torsion-free and {lean}`T` has a {lean}`B`-basis
$`b(a, n) = u(a) \cdot z^n`, then the family
{lean}`fun (a : I) (n : ℕ) => algebraMap T _ (u a) * dpowGen (Set.mem_singleton z) n`
is {lean}`B`-linearly independent in
{lean}`rationalPDPreEnvelope T {z}`. -/
theorem linearIndependent_mul_dpowGen [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
    LinearIndependent B (fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd) := by
  refine LinearIndependent.of_comp ((rationalPDPreEnvelope T {z}).val.restrictScalars B).toLinearMap
    ?_
  convert Algebra.TensorProduct.linearIndependent_basis_tmul
    (Algebra.TensorProduct.includeLeft_injective (S := ℤ) (A := B) (B := ℚ) Int.cast_injective)
    b (fun j => ((j.snd)! : ℚ)⁻¹)
    (fun j => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) using 1
  ext ⟨a, n⟩
  simp [hb, val_dpowGen, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

private lemma span_mul_pow_eq_top (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
    Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd) = ⊤ := by
  have hfun : (fun j : I × ℕ => u j.fst * z ^ j.snd) = ⇑b := funext fun ⟨a, n⟩ => (hb a n).symm
  rw [hfun]
  exact b.span_eq

/-- The {lean}`B`-basis $`u_a \cdot`
{forward_lean (ns := TauCeti.rationalPDPreEnvelope)}`dpowGen (Set.mem_singleton z) n` of
{lean}`rationalPDPreEnvelope T {z}` constructed from a {lean}`B`-basis $`b(a, n) = u(a) \cdot z^n`
of {lean}`T`. -/
noncomputable def basisOfMulPow [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
    Module.Basis (I × ℕ) B (rationalPDPreEnvelope T {z}) :=
  Module.Basis.mk (linearIndependent_mul_dpowGen b u z hb)
    (span_mul_dpowGen_eq_top u z (span_mul_pow_eq_top b u z hb)).ge

/-- Evaluation of {name}`basisOfMulPow` at $`(a, n)`. -/
@[simp]
theorem basisOfMulPow_apply [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) (a : I) (n : ℕ) :
    basisOfMulPow b u z hb (a, n) =
      algebraMap T (rationalPDPreEnvelope T {z}) (u a) * dpowGen (Set.mem_singleton z) n :=
  Module.Basis.mk_apply (linearIndependent_mul_dpowGen b u z hb)
    (span_mul_dpowGen_eq_top u z (span_mul_pow_eq_top b u z hb)).ge (a, n)

private noncomputable def shiftConstr (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T) :
    T →ₗ[B] T :=
  b.constr B fun j => u j.fst * z ^ j.snd

private lemma shiftConstr_mul_aeval (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (a : I) (p : Polynomial B) :
    shiftConstr b u z (u a * Polynomial.aeval v p) = u a * Polynomial.aeval z p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [mul_add, ihp, ihq]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, ← Algebra.smul_def, ← hb, shiftConstr]

private lemma involutive_shiftConstr (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B}
    (z : T) (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z) :
    Function.Involutive (shiftConstr b u z) := by
  have hcomp : (shiftConstr b u z).comp (shiftConstr b u z) = LinearMap.id := by
    refine b.ext fun ⟨a, n⟩ => ?_
    have h1 : shiftConstr b u z (b (a, n)) =
        u a * Polynomial.aeval v ((Polynomial.C t - Polynomial.X) ^ n) := by
      simp [shiftConstr, ← hz]
    rw [LinearMap.comp_apply, LinearMap.id_apply, h1, shiftConstr_mul_aeval b u z hb]
    simp [← hz, sub_sub_cancel, hb]
  exact fun x => LinearMap.congr_fun hcomp x

private lemma basis_map_shiftConstr_apply (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T}
    {t : B} (z : T) (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n)
    (hz : algebraMap B T t - v = z) (a : I) (n : ℕ) :
    b.map (LinearEquiv.ofInvolutive (shiftConstr b u z) (involutive_shiftConstr b u z hb hz))
      (a, n) = u a * z ^ n := by
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive]
  exact b.constr_basis B (fun j => u j.fst * z ^ j.snd) (a, n)

/-- The {lean}`B`-basis $`u_a \cdot`
{forward_lean (ns := TauCeti.rationalPDPreEnvelope)}`dpowGen (Set.mem_singleton z) n` of
{lean}`rationalPDPreEnvelope T {z}` constructed from a {lean}`B`-basis $`b(a, n) = u(a) \cdot v^n`
of {lean}`T` and {lean}`z = algebraMap B T t - v`. -/
noncomputable def basisOfShift [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B} (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z) :
    Module.Basis (I × ℕ) B (rationalPDPreEnvelope T {z}) :=
  basisOfMulPow
    (b.map (LinearEquiv.ofInvolutive (shiftConstr b u z) (involutive_shiftConstr b u z hb hz)))
    u z (basis_map_shiftConstr_apply b u z hb hz)

/-- Evaluation of {name}`basisOfShift` at $`(a, n)`. -/
@[simp]
theorem basisOfShift_apply [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B} (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z)
    (a : I) (n : ℕ) :
    basisOfShift b u z hb hz (a, n) =
      algebraMap T (rationalPDPreEnvelope T {z}) (u a) * dpowGen (Set.mem_singleton z) n :=
  basisOfMulPow_apply _ u z _ a n

end Basis

end TauCeti.rationalPDPreEnvelope
