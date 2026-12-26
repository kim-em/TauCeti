/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Tactic.Module
import TauCeti.QuantumGroups.HalfAlgebra.Coproduct.Cartan
import TauCeti.QuantumGroups.HalfAlgebra.Relations
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf algebra structure on the quantized enveloping algebra

This file constructs the counit, coproduct, bialgebra structure, and Hopf algebra structure on
{name}`TauCeti.QuantizedEnvelopingAlgebra` applied to $`D` and $`q` for a Cartan datum $`D` and
parameter $`q` in a field $`K`, with divided-power coproduct formulas and functoriality along
morphisms of Cartan data.

With $`q_i = q^{\operatorname{symmetrizer}(D, i)}`, $`K_i = \operatorname{simpleK}(D, q, i)`, and
$`K_i^{-1} = \operatorname{simpleKInv}(D, q, i)`:
* $`\varepsilon(E_i) = 0`, $`\varepsilon(F_i) = 0`, $`\varepsilon(K_y) = 1` (unconditional in $`q`,
  proving {name}`Nontrivial`);
* $`\Delta(E_i) = E_i \otimes 1 + K_i \otimes E_i`,
  $`\Delta(F_i) = F_i \otimes K_i^{-1} + 1 \otimes F_i`, $`\Delta(K_y) = K_y \otimes K_y`.

The structure exists for every $`q`. The families $`E_i \otimes 1` and $`K_i \otimes E_i` satisfy
the relations of Lusztig's radical, the second one as a twist of $`1 \otimes E_i` by toral elements,
and they commute up to the bicharacter. So their sum satisfies these relations too, as the radical
is a coideal for the braided coproduct ({name}`AddChar.lift_add_eq_zero_of_mem_halfRadical`);
similarly for the $`F_i`.

## Main definitions and results

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.counitAlgHom`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom)}`comulAlgHom`: counit and
  coproduct, with
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_quantumDividedPower_e)}`comulAlgHom_quantumDividedPower_e`
  and
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_quantumDividedPower_f)}`comulAlgHom_quantumDividedPower_f`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.instBialgebra`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.instHopfAlgebra)}`instHopfAlgebra`: Mathlib
  {name}`Bialgebra` and {name}`HopfAlgebra` structures,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_antipodeLinearEquiv)}`comulAlgHom_antipodeLinearEquiv`,
  and {forward (full := TauCeti.QuantizedEnvelopingAlgebra.exists_antipode)}`exists_antipode`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.mapBialgHom`: functoriality under
  {name (full := TauCeti.CartanDatum.Hom)}`CartanDatum.Hom`.

## References

* G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*, J. Amer. Math. Soc. 3 (1990), 257--296, Proposition 4.8.
* G. Lusztig, _Introduction to Quantum Groups_, Progress in Math. 110, Birkhäuser, 1993, Ch. 3.
* J. C. Jantzen, _Lectures on Quantum Groups_, Graduate Studies in Mathematics 6, AMS, 1996, Ch. 4.
* S. Lentner, _Quantum groups and Nichols algebras acting on conformal field theories_, Adv. Math.
  268 (2015), 247--316, Section 3.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section CounitAndCoproduct

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

private noncomputable def counitTuple : GeneratorTuple D q K where
  toGeneratorTuple := WithoutSerre.counitTuple
  radical_e x hx := by
    simpa only [WithoutSerre.counitTuple_e] using lift_zero_eq_zero_of_mem_halfRadical hx
  radical_f x hx := by
    simpa only [WithoutSerre.counitTuple_f] using lift_zero_eq_zero_of_mem_halfRadical hx

/-- The unconditional counit $`\varepsilon`, a $`K`-algebra homomorphism from $`U_q(D)` to $`K`,
sending $`E_i` and $`F_i` to $`0` and $`K_y` to $`1`. -/
noncomputable def counitAlgHom : QuantizedEnvelopingAlgebra D q →ₐ[K] K :=
  lift (counitTuple D q)

@[simp] theorem counitAlgHom_e (i : ι) : counitAlgHom D q (e D q i) = 0 := by
  simp [counitAlgHom, counitTuple]
@[simp] theorem counitAlgHom_f (i : ι) : counitAlgHom D q (f D q i) = 0 := by
  simp [counitAlgHom, counitTuple]
@[simp] theorem counitAlgHom_k (y : Y) : counitAlgHom D q (k D q y) = 1 := by
  simp [counitAlgHom, counitTuple]
@[simp] theorem counitAlgHom_simpleK (i : ι) : counitAlgHom D q (simpleK D q i) = 1 := by
  simp [simpleK_def]
@[simp] theorem counitAlgHom_simpleKInv (i : ι) : counitAlgHom D q (simpleKInv D q i) = 1 := by
  simp [simpleKInv_def]
@[simp] theorem counitAlgHom_normalizedE (i : ι) : counitAlgHom D q (normalizedE D q i) = 0 := by
  simp [normalizedE_def]
@[simp] theorem counitAlgHom_normalizedF (i : ι) : counitAlgHom D q (normalizedF D q i) = 0 := by
  simp [normalizedF_def]

/-- The unconditional counit
{lean}`(counitAlgHom D q : QuantizedEnvelopingAlgebra D q →ₐ[K] K)` witnesses nontriviality of
{lean}`QuantizedEnvelopingAlgebra D q` for every parameter $`q : K`, including degenerate ones. -/
noncomputable instance : Nontrivial (QuantizedEnvelopingAlgebra D q) :=
  (counitAlgHom D q).toRingHom.domain_nontrivial

/-! ### Coproduct and divided-power coproduct formulas -/

private noncomputable def comulElemE (i : ι) :
    QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q :=
  e D q i ⊗ₜ[K] 1 + simpleK D q i ⊗ₜ[K] e D q i

private noncomputable def comulElemF (i : ι) :
    QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q :=
  f D q i ⊗ₜ[K] simpleKInv D q i + 1 ⊗ₜ[K] f D q i

private theorem comulElemE_summand_comm (i : ι) :
    (simpleK D q i ⊗ₜ[K] e D q i) * (e D q i ⊗ₜ[K] 1) =
      (q ^ D.symmetrizer i) ^ 2 • ((e D q i ⊗ₜ[K] 1) * (simpleK D q i ⊗ₜ[K] e D q i)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    simpleK_mul_e, D.cartan_apply_self, zpow_two, ← pow_two, TensorProduct.smul_tmul']

private theorem comulElemF_summand_comm (i : ι) :
    (f D q i ⊗ₜ[K] simpleKInv D q i) * (1 ⊗ₜ[K] f D q i) =
      (q ^ D.symmetrizer i) ^ 2 • ((1 ⊗ₜ[K] f D q i) * (f D q i ⊗ₜ[K] simpleKInv D q i)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    simpleKInv_mul_f, D.cartan_apply_self, zpow_two, ← pow_two, TensorProduct.tmul_smul]

private theorem quantumDividedPower_comulElemE {i : ι} {n : ℕ}
    (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (comulElemE D q i) n =
      ∑ a ∈ range (n + 1), (q ^ D.symmetrizer i) ^ (a * (n - a)) •
        ((quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a * simpleK D q i ^ (n - a)) ⊗ₜ[K]
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (n - a)) := by
  rw [comulElemE, quantumDividedPower_add (comulElemE_summand_comm D q i) hn]
  refine sum_congr rfl fun a _ => ?_
  rw [quantumDividedPower_tmul_left, one_pow, quantumDividedPower_tmul_right,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem quantumDividedPower_comulElemF {i : ι} {n : ℕ}
    (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (comulElemF D q i) n =
      ∑ a ∈ range (n + 1), (q ^ D.symmetrizer i) ^ (a * (n - a)) •
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) a ⊗ₜ[K]
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (n - a) *
            simpleKInv D q i ^ a)) := by
  rw [comulElemF, add_comm, quantumDividedPower_add (comulElemF_summand_comm D q i) hn,
    ← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  simp only [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self han]
  rw [Nat.mul_comm (n - a) a, quantumDividedPower_tmul_right, one_pow,
    quantumDividedPower_tmul_left, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem comul_commutator_self (i : ι) :
    comulElemE D q i * comulElemF D q i - comulElemF D q i * comulElemE D q i =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (k D q (D.simpleTorus i) ⊗ₜ[K] k D q (D.simpleTorus i) -
          k D q (-D.simpleTorus i) ⊗ₜ[K] k D q (-D.simpleTorus i)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [comulElemE, comulElemF, zero_pow (D.symmetrizer_pos i).ne']
  simp only [comulElemE, comulElemF, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, ← simpleK_def, ← simpleKInv_def]
  have hcross : (simpleK D q i * f D q i) ⊗ₜ[K] (e D q i * simpleKInv D q i) =
      (f D q i * simpleK D q i) ⊗ₜ[K] (simpleKInv D q i * e D q i) := by
    rw [simpleK_mul_f, e_mul_simpleKInv]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul,
      ← zpow_add₀ (pow_ne_zero _ hq), add_neg_cancel, zpow_zero, one_smul]
  rw [hcross]
  calc _ = (e D q i * f D q i - f D q i * e D q i) ⊗ₜ[K] simpleKInv D q i +
          simpleK D q i ⊗ₜ[K] (e D q i * f D q i - f D q i * e D q i) := by
        simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
    _ = _ := by
        rw [e_mul_f_sub_f_mul_e_self]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub, smul_sub]
        module

private theorem comul_commutator_ne {i j : ι} (hij : i ≠ j) :
    comulElemE D q i * comulElemF D q j - comulElemF D q j * comulElemE D q i = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [comulElemE, comulElemF]
  simp only [comulElemE, comulElemF, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]
  have hcross : (simpleK D q i * f D q j) ⊗ₜ[K] (e D q i * simpleKInv D q j) =
      (f D q j * simpleK D q i) ⊗ₜ[K] (simpleKInv D q j * e D q i) := by
    rw [simpleK_mul_f, e_mul_simpleKInv, zpow_symmetrizer_cartan_comm D q j i]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul,
      ← zpow_add₀ (pow_ne_zero _ hq), add_neg_cancel, zpow_zero, one_smul]
  rw [hcross, (commute_e_f D q hij).eq]; abel

/-- The family $`K_i \otimes E_i` satisfies the relations of Lusztig's radical: it is the family
$`1 \otimes E_i` twisted by the commuting elements $`K_i \otimes 1`. -/
theorem lift_simpleK_tmul_e_eq_zero_of_mem_halfRadical {x : FreeAlgebra K ι}
    (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (fun i => simpleK D q i ⊗ₜ[K] e D q i) x = 0 := by
  let U := QuantizedEnvelopingAlgebra D q
  simpa using lift_mul_eq_zero_of_mem_halfRadical (χ := cartanBraiding D q)
    (κ := fun i => simpleK D q i ⊗ₜ[K] (1 : U)) (a := fun i => (1 : U) ⊗ₜ[K] e D q i)
    (c := 1) (fun _ _ => rfl)
    (fun i j => by simp [commute_iff_eq, (commute_simpleK_simpleK D q i j).eq])
    (fun i j => by simp) (fun x hx => by
      simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
        congrArg (Algebra.TensorProduct.includeRight : U →ₐ[K] U ⊗[K] U)
          (freeAlgebraLift_e_eq_zero_of_mem_halfRadical hx)) hx

private theorem comul_radical_e {x : FreeAlgebra K ι}
    (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (comulElemE D q) x = 0 := by
  let U := QuantizedEnvelopingAlgebra D q
  refine lift_add_eq_zero_of_mem_halfRadical_cartanBraiding (a := fun i => e D q i ⊗ₜ[K] (1 : U))
    (b := fun i => simpleK D q i ⊗ₜ[K] e D q i) (fun i j => ?_) (fun x hx => ?_)
    (fun x hx => ?_) hx
  · simp [simpleK_mul_e, TensorProduct.smul_tmul']
  · simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
      congrArg (Algebra.TensorProduct.includeLeft : U →ₐ[K] U ⊗[K] U)
        (freeAlgebraLift_e_eq_zero_of_mem_halfRadical hx)
  · exact lift_simpleK_tmul_e_eq_zero_of_mem_halfRadical D q hx

private theorem comul_radical_f {x : FreeAlgebra K ι}
    (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (comulElemF D q) x = 0 := by
  let U := QuantizedEnvelopingAlgebra D q
  let ω := (chevalleyInvolution D q).toAlgHom
  let g := (Algebra.TensorProduct.map ω ω).comp (Algebra.TensorProduct.comm K U U).toAlgHom
  have hg : g ∘ comulElemE D q = comulElemF D q := by
    funext i
    simp [g, ω, comulElemE, comulElemF, simpleK_def, simpleKInv_def, add_comm]
  rw [← hg, ← FreeAlgebra.hom_map_lift, comul_radical_e D q hx, map_zero]

private noncomputable def comulTuple :
    GeneratorTuple D q (QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q) where
  e := comulElemE D q
  f := comulElemF D q
  k y := k D q y ⊗ₜ[K] k D q y
  k_zero := by rw [k_zero, Algebra.TensorProduct.one_def]
  k_mul_k y z := by rw [Algebra.TensorProduct.tmul_mul_tmul, k_mul_k]
  conjugate_e y i := by
    simp only [comulElemE, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      k_mul_e_mul_k_neg, k_mul_k_neg, simpleK_def]
    rw [(commute_k_k D q y (D.simpleTorus i)).eq, mul_assoc, k_mul_k_neg, mul_one,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add]
  conjugate_f y i := by
    simp only [comulElemF, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      k_mul_f_mul_k_neg, k_mul_k_neg, simpleKInv_def]
    rw [(commute_k_k D q y (-D.simpleTorus i)).eq, mul_assoc, k_mul_k_neg, mul_one,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add]
  commutator_self := comul_commutator_self D q
  commutator_ne := comul_commutator_ne D q
  radical_e _ := comul_radical_e D q
  radical_f _ := comul_radical_f D q

/-- The coproduct $`\Delta`, a $`K`-algebra homomorphism from $`U_q(D)` to
$`U_q(D) \otimes_K U_q(D)`. -/
noncomputable def comulAlgHom :
    QuantizedEnvelopingAlgebra D q →ₐ[K]
      QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q :=
  lift (comulTuple D q)

@[simp] theorem comulAlgHom_e (i : ι) :
    comulAlgHom D q (e D q i) = e D q i ⊗ₜ[K] 1 + simpleK D q i ⊗ₜ[K] e D q i :=
  lift_e (comulTuple D q) i
@[simp] theorem comulAlgHom_f (i : ι) :
    comulAlgHom D q (f D q i) = f D q i ⊗ₜ[K] simpleKInv D q i + 1 ⊗ₜ[K] f D q i :=
  lift_f (comulTuple D q) i
@[simp] theorem comulAlgHom_k (y : Y) :
    comulAlgHom D q (k D q y) = k D q y ⊗ₜ[K] k D q y :=
  lift_k (comulTuple D q) y
@[simp] theorem comulAlgHom_simpleK (i : ι) :
    comulAlgHom D q (simpleK D q i) = simpleK D q i ⊗ₜ[K] simpleK D q i := by
  simp [simpleK_def]
@[simp] theorem comulAlgHom_simpleKInv (i : ι) :
    comulAlgHom D q (simpleKInv D q i) = simpleKInv D q i ⊗ₜ[K] simpleKInv D q i := by
  simp [simpleKInv_def]

@[simp] theorem comulAlgHom_normalizedE (i : ι) :
    comulAlgHom D q (normalizedE D q i) =
      normalizedE D q i ⊗ₜ[K] simpleKInv D q i + 1 ⊗ₜ[K] normalizedE D q i := by
  rw [normalizedE_def, map_mul, comulAlgHom_simpleKInv, comulAlgHom_e, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    simpleKInv_mul_simpleK, ← normalizedE_def]

@[simp] theorem comulAlgHom_normalizedF (i : ι) :
    comulAlgHom D q (normalizedF D q i) =
      normalizedF D q i ⊗ₜ[K] 1 + simpleK D q i ⊗ₜ[K] normalizedF D q i := by
  rw [normalizedF_def, map_mul, comulAlgHom_f, comulAlgHom_simpleK, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    simpleKInv_mul_simpleK, ← normalizedF_def]

/-- *Coproduct of raising divided powers*: when $`[n]_{q_i}! \ne 0`,
$`\Delta(E_i^n) = \sum_{a=0}^n q_i^{a(n - a)} \cdot ((E_i^a K_i^{n - a}) \otimes E_i^{n - a})`. -/
theorem comulAlgHom_quantumDividedPower_e {i : ι} {n : ℕ}
    (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    comulAlgHom D q (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) =
      ∑ a ∈ range (n + 1), (q ^ D.symmetrizer i) ^ (a * (n - a)) •
        ((quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a * simpleK D q i ^ (n - a)) ⊗ₜ[K]
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (n - a)) := by
  rw [map_quantumDividedPower, comulAlgHom_e, ← comulElemE, quantumDividedPower_comulElemE D q hn]

/-- *Coproduct of lowering divided powers*: when $`[n]_{q_i}! \ne 0`,
$`\Delta(F_i^n) = \sum_{a=0}^n q_i^{a(n - a)} \cdot (F_i^a \otimes (F_i^{n - a} K_i^{-a}))`. -/
theorem comulAlgHom_quantumDividedPower_f {i : ι} {n : ℕ}
    (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    comulAlgHom D q (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n) =
      ∑ a ∈ range (n + 1), (q ^ D.symmetrizer i) ^ (a * (n - a)) •
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) a ⊗ₜ[K]
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (n - a) *
            simpleKInv D q i ^ a)) := by
  rw [map_quantumDividedPower, comulAlgHom_f, ← comulElemF, quantumDividedPower_comulElemF D q hn]

/-! ### Bialgebra, Hopf algebra, and functoriality -/

/-- Coassociativity of {name}`comulAlgHom`:
$`(\Delta \otimes id) \circ \Delta = (id \otimes \Delta) \circ \Delta`. -/
theorem comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc K K K _ _ _).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlgHom D q) (.id K _)).comp
        (comulAlgHom D q)) =
      (Algebra.TensorProduct.map (.id K _) (comulAlgHom D q)).comp
        (comulAlgHom D q) := by
  apply hom_ext <;> intro x <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc, Algebra.TensorProduct.one_def]

/-- Left counit identity for {name}`counitAlgHom` and {name}`comulAlgHom`:
$`(\varepsilon \otimes \operatorname{id}) \circ \Delta = \operatorname{lid}^{-1}`.
-/
theorem counitAlgHom_comulAlgHom_left :
    (Algebra.TensorProduct.map (counitAlgHom D q) (.id K _)).comp (comulAlgHom D q) =
      (Algebra.TensorProduct.lid K (QuantizedEnvelopingAlgebra D q)).symm.toAlgHom := by
  apply hom_ext <;> intro x <;> simp

/-- Right counit identity for {name}`counitAlgHom` and {name}`comulAlgHom`:
$`(\operatorname{id} \otimes \varepsilon) \circ \Delta = \operatorname{rid}^{-1}`.
-/
theorem counitAlgHom_comulAlgHom_right :
    (Algebra.TensorProduct.map (.id K _) (counitAlgHom D q)).comp (comulAlgHom D q) =
      (Algebra.TensorProduct.rid K K (QuantizedEnvelopingAlgebra D q)).symm.toAlgHom := by
  apply hom_ext <;> intro x <;> simp

noncomputable instance instBialgebra : Bialgebra K (QuantizedEnvelopingAlgebra D q) :=
  Bialgebra.ofAlgHom (comulAlgHom D q) (counitAlgHom D q)
    (comulAlgHom_coassoc D q) (counitAlgHom_comulAlgHom_left D q)
    (counitAlgHom_comulAlgHom_right D q)

@[simp] theorem bialgebra_comulAlgHom :
    Bialgebra.comulAlgHom K (QuantizedEnvelopingAlgebra D q) = comulAlgHom D q :=
  AlgHom.ext fun _ => rfl
@[simp] theorem bialgebra_comul :
    Coalgebra.comul (R := K) (A := QuantizedEnvelopingAlgebra D q) =
      (comulAlgHom D q).toLinearMap := (rfl)
@[simp] theorem bialgebra_counitAlgHom :
    Bialgebra.counitAlgHom K (QuantizedEnvelopingAlgebra D q) = counitAlgHom D q :=
  AlgHom.ext fun _ => rfl
@[simp] theorem bialgebra_counit :
    Coalgebra.counit (R := K) (A := QuantizedEnvelopingAlgebra D q) =
      (counitAlgHom D q).toLinearMap := (rfl)

/-- The Hopf algebra structure of the quantized enveloping algebra, with antipode
{lean}`antipodeLinearEquiv D q`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra K (QuantizedEnvelopingAlgebra D q) :=
  HopfAlgebra.ofAntipodeOfAdjoin (antipodeOp D q) (adjoin_range_generator D q)
    (by rintro _ ⟨i | i | y, rfl⟩ <;> simp [bialgebra_comul, bialgebra_counit, mul_assoc])
    (by rintro _ ⟨i | i | y, rfl⟩ <;>
      simp [bialgebra_comul, bialgebra_counit, simpleK_mul_simpleKInv_assoc])

/-- Every toral element $`K_y` is group-like. -/
theorem isGroupLikeElem_k (y : Y) :
    IsGroupLikeElem K (k D q y) := by
  exact ⟨by simp [bialgebra_counit], by simp [bialgebra_comul]⟩

@[simp] theorem hopfAlgebra_antipode :
    HopfAlgebraStruct.antipode K (A := QuantizedEnvelopingAlgebra D q) =
      (antipodeLinearEquiv D q).toLinearMap := by
  ext x; exact (antipodeLinearEquiv_apply D q x).symm

/-- The antipode of $`U_q(D)` is bijective. -/
theorem antipode_bijective :
    Function.Bijective
      (HopfAlgebraStruct.antipode K :
        QuantizedEnvelopingAlgebra D q →ₗ[K] QuantizedEnvelopingAlgebra D q) := by
  rw [hopfAlgebra_antipode D q]; exact (antipodeLinearEquiv D q).bijective

/-- The antipode is a coalgebra anti-automorphism:
$`\Delta(S(x)) = (S \otimes S)(\operatorname{swap}(\Delta(x)))`. -/
theorem comulAlgHom_antipodeLinearEquiv (x : QuantizedEnvelopingAlgebra D q) :
    comulAlgHom D q (antipodeLinearEquiv D q x) =
      TensorProduct.map (antipodeLinearEquiv D q).toLinearMap
        (antipodeLinearEquiv D q).toLinearMap
        (TensorProduct.comm K _ _ (comulAlgHom D q x)) := by
  simpa only [hopfAlgebra_antipode D q, bialgebra_comul,
    AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap] using
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply (R := K) x

/-- Existence and characterization of the bijective antipode of $`U_q(D)`. -/
theorem exists_antipode :
    ∃ S : QuantizedEnvelopingAlgebra D q →ₗ[K] QuantizedEnvelopingAlgebra D q,
      LinearMap.mul' K _ ∘ₗ S.rTensor _ ∘ₗ Coalgebra.comul =
          Algebra.linearMap K _ ∘ₗ Coalgebra.counit ∧
        LinearMap.mul' K _ ∘ₗ S.lTensor _ ∘ₗ Coalgebra.comul =
          Algebra.linearMap K _ ∘ₗ Coalgebra.counit ∧
        Function.Bijective S ∧
        (∀ i, S (e D q i) = -(simpleKInv D q i * e D q i)) ∧
        (∀ i, S (f D q i) = -(f D q i * simpleK D q i)) ∧
        ∀ y, S (k D q y) = k D q (-y) := by
  refine ⟨HopfAlgebraStruct.antipode K, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul, antipode_bijective D q, ?_⟩
  rw [hopfAlgebra_antipode D q]
  exact ⟨antipodeLinearEquiv_e D q, antipodeLinearEquiv_f D q, antipodeLinearEquiv_k D q⟩

end CounitAndCoproduct

section Functoriality

variable {ι X Y X' Y' K : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'}

/-- A morphism of Cartan data preserves the counit:
$`\varepsilon' \circ \operatorname{map}(\varphi, q) = \varepsilon`. -/
@[simp] theorem counitAlgHom_comp_map (φ : CartanDatum.Hom D D') (q : K) :
    (counitAlgHom D' q).comp (map φ q) = counitAlgHom D q := by
  apply hom_ext <;> intro x <;> simp

variable (φ : CartanDatum.Hom D D') (q : K)

/-- A morphism of Cartan data preserves the coproduct:
$`(\operatorname{map}(\varphi, q) \otimes \operatorname{map}(\varphi, q)) \circ \Delta = \Delta' \circ \operatorname{map}(\varphi, q)`.
-/
theorem map_comp_comulAlgHom :
    (Algebra.TensorProduct.map (map φ q) (map φ q)).comp (comulAlgHom D q) =
      (comulAlgHom D' q).comp (map φ q) := by
  apply hom_ext <;> intro x <;> simp

/-- A morphism of Cartan data induces a bialgebra homomorphism between the corresponding quantized
enveloping algebras. -/
noncomputable def mapBialgHom :
    QuantizedEnvelopingAlgebra D q →ₐc[K] QuantizedEnvelopingAlgebra D' q :=
  BialgHom.ofAlgHom (map φ q)
    (by simpa only [bialgebra_counitAlgHom] using counitAlgHom_comp_map φ q)
    (by simpa only [bialgebra_comulAlgHom] using map_comp_comulAlgHom φ q)

@[simp] theorem mapBialgHom_toAlgHom :
    (mapBialgHom φ q : QuantizedEnvelopingAlgebra D q →ₐ[K]
      QuantizedEnvelopingAlgebra D' q) = map φ q := (rfl)

@[simp] theorem mapBialgHom_apply (x : QuantizedEnvelopingAlgebra D q) :
    mapBialgHom φ q x = map φ q x := (rfl)

end Functoriality

end QuantizedEnvelopingAlgebra

end TauCeti
