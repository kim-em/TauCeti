/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.DeRham.Differential
import TauCeti.GroupTheory.Perm.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Connes' operator is the de Rham differential under HKR

This file uses Connes' operator
{name (full := TauCeti.normalizedHochschildChains.homologyB)}`homologyB`
$`: HH_n(A/R) \to HH_{n+1}(A/R)` on normalized Hochschild homology (from
{module}`TauCeti.RingTheory.CyclicCohomology.Normalized.Chains`) and the fact that Connes' boundary
$`B` inserts the coefficient of an antisymmetrized chain as a new first entry
({name (full := TauCeti.normalizedHochschildChains.B_antisymmetrizedChain)}`B_antisymmetrizedChain`,
from {module}`TauCeti.RingTheory.CyclicCohomology.Normalized.Antisymmetrization`).

For a commutative algebra it proves $`B \circ \varepsilon_n = \varepsilon_{n+1} \circ d` on
Hochschild homology, where $`\varepsilon` is the antisymmetrization map and $`d` the de Rham
differential. Dually, on chains, it proves $`\pi_{n+1} \circ B = (n + 1) \cdot d \circ \pi_n` for
the HKR projection $`\pi`.

## Main results

* {forward}`TauCeti.normalizedHochschildChains.homologyB_antisymmetrizedClass`: Connes' operator
  sends $`\varepsilon(a_0; a_1, \ldots, a_n)` to $`\varepsilon(1; a_0, a_1, \ldots, a_n)`.
* {forward}`TauCeti.normalizedHochschildChains.homologyB_hkrAntisymmetrization`:
  $`B \circ \varepsilon_n = \varepsilon_{n+1} \circ d`.
* {forward}`TauCeti.normalizedHochschildChains.hkrProjection_B`:
  $`\pi_{n+1} \circ B = (n + 1) \cdot d \circ \pi_n`.

## References

* J.-L. Loday and D. Quillen, _Cyclic homology and the Lie algebra homology of matrices_,
  Comment. Math. Helv. 59 (1984) 565–591, Proposition 2.2 and its proof, pp. 572–573.
-/
public section

open Equiv
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

section Commutative

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Connes' operator sends the antisymmetrized class $`\varepsilon(a_0; a_1, \ldots, a_n)` to
$`\varepsilon(1; a_0, a_1, \ldots, a_n)`. -/
@[simp]
theorem homologyB_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    homologyB R A n (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A (n + 1) 1 (Fin.cons a₀ a) := by
  rw [antisymmetrizedClass_apply, antisymmetrizedClass_apply]
  refine homologyB_homologyπ_of_chain R A ?_
  rw [iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle, B_antisymmetrizedChain]

/-- *Connes' operator is the de Rham differential under HKR*:
$`B \circ \varepsilon_n = \varepsilon_{n+1} \circ d` on Hochschild homology, for the
antisymmetrization map $`\varepsilon` and the de Rham differential $`d`. -/
@[simp]
theorem homologyB_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    homologyB R A n (hkrAntisymmetrization R A n ω) =
      hkrAntisymmetrization R A (n + 1) (TauCeti.DeRham.d R A n ω) := by
  induction ω using TauCeti.DeRham.induction_elementary with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add ω η hω hη => rw [map_add, map_add, hω, hη, map_add, map_add]
  | elem a₀ a =>
    rw [TauCeti.DeRham.d_elementary_cons, hkrAntisymmetrization_ιMulti,
      TauCeti.DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      homologyB_antisymmetrizedClass]

/-- *The HKR projection intertwines {name}`B` with $`(n + 1) \cdot d`*: on normalized chains,
$`\pi_{n+1} \circ B = (n + 1) \cdot d \circ \pi_n`. -/
theorem hkrProjection_B (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrProjection R A (n + 1) (B R A n x) =
      (n + 1) • TauCeti.DeRham.d R A n (hkrProjection R A n x) := by
  have h : hkrProjection R A (n + 1) ∘ₗ B R A n =
      (n + 1) • (TauCeti.DeRham.d R A n ∘ₗ hkrProjection R A n) := by
    apply hom_ext
    intro a
    have hrot (k : ℕ) : hkrProjection R A (n + 1)
        (tensor R A (n + 1) (Fin.cons 1 (a ∘ (finRotate (n + 1) ^ k).symm))) =
          (-1 : ℤ) ^ (n * k) •
            exteriorPower.ιMulti A (n + 1) (fun i ↦ KaehlerDifferential.D R A (a i)) := by
      rw [hkrProjection_tensor_cons_comp_perm, Perm.sign_finRotate_pow_symm, one_smul]
      simp
    have hd : TauCeti.DeRham.d R A n (hkrProjection R A n (tensor R A n a)) =
        exteriorPower.ιMulti A (n + 1) (fun i ↦ KaehlerDifferential.D R A (a i)) := by
      rw [hkrProjection_tensor, ← TauCeti.DeRham.elementary_def,
        TauCeti.DeRham.d_elementary_cons, ← Fin.tail_def, Fin.cons_self_tail]
    rw [LinearMap.comp_apply, B_tensor, map_sum, LinearMap.smul_apply, LinearMap.comp_apply, hd]
    simp only [map_zsmul, hrot, ← mul_zsmul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_zsmul, Finset.sum_const, Finset.card_range]
  exact LinearMap.congr_fun h x

end Commutative

end TauCeti.normalizedHochschildChains
