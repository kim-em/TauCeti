/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Matrix.Basis
public import TauCeti.RingTheory.Isocrystal.Monodromy.Transport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for monodromy transport

These examples evaluate {name}`TauCeti.monodromyTransport` on the two-dimensional monodromy of a
semistable point over a field $`K` of characteristic zero: $`N e_1 = e_0` and $`N e_0 = 0`, written
as the matrix unit {forward_lean}`E₀₁ = Matrix.single 0 1 1` acting on {forward_lean}`Fin 2 → K`. It
satisfies $`N^2 = 0`.

* The transport along $`c` sends $`e_1` to $`e_1 - c e_0` and fixes $`e_0`; the transport
  $`\exp(+c N)`, that is the transport along $`-c`, would send $`e_1` to $`e_1 + c e_0`, which
  differs when $`c \ne 0`.
* At $`c = 0` and at $`N = 0` the transport is the identity.
* For ramification index $`e = 2`, raw monodromy $`N_{\mathrm{raw}} = E_{01}`, normalized monodromy
  $`N_{\mathrm{norm}} = E_{01} / 2` and logarithm $`\mathcal{l} = \log_K(u)`, the transport of
  $`N_{\mathrm{norm}}` along $`2 \mathcal{l}` is $`1 - \mathcal{l} E_{01}`, which is also the
  transport of $`N_{\mathrm{raw}}` along $`\mathcal{l}`. Using $`\mathcal{l}` with
  $`N_{\mathrm{norm}}` would instead give $`1 - (\mathcal{l} / 2) E_{01}`, which differs when
  $`\mathcal{l} \ne 0`.
* For $`N` with $`N^2 = 0`, the transports along $`c` and $`d` compose to the transport along
  $`c + d`, which is $`1 - (c + d) N`.
-/

public section

open Matrix TauCeti

namespace TauCeti.MonodromyTransportChecks

variable (K : Type*) [Field K]

/-- The monodromy $`N e_0 = 0`, $`N e_1 = e_0` of a semistable point, as the matrix unit $`E_{01}`.
-/
noncomputable abbrev mono : Matrix (Fin 2) (Fin 2) K := single 0 1 1

variable {K}

lemma mono_sq : (mono K) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]

variable [CharZero K]

-- The transport along `c` sends `e₁` to `e₁ - c e₀` and fixes `e₀`.
example (c : K) :
    monodromyTransport c (mono K) *ᵥ Pi.single 1 1 = ![-c, 1] ∧
      monodromyTransport c (mono K) *ᵥ Pi.single 0 1 = ![1, 0] := by
  rw [monodromyTransport_eq_one_sub_smul mono_sq]
  constructor <;> ext i <;> fin_cases i <;> simp

-- The opposite sign `exp(+c N)` sends `e₁` to `e₁ + c e₀`, which differs when `c ≠ 0`.
example {c : K} (hc : c ≠ 0) :
    monodromyTransport (-c) (mono K) *ᵥ Pi.single 1 1 = ![c, 1] ∧
      monodromyTransport (-c) (mono K) ≠ monodromyTransport c (mono K) := by
  rw [monodromyTransport_eq_one_sub_smul mono_sq, monodromyTransport_eq_one_sub_smul mono_sq]
  refine ⟨by ext i; fin_cases i <;> simp, fun h ↦ hc ?_⟩
  have := congr_fun₂ h 0 1
  simp at this
  linear_combination this / 2

-- At `c = 0` and at `N = 0` the transport is the identity.
example (c : K) (N : Matrix (Fin 2) (Fin 2) K) :
    monodromyTransport (0 : K) N = 1 ∧ monodromyTransport c (0 : Matrix (Fin 2) (Fin 2) K) = 1 :=
  ⟨monodromyTransport_zero_left N, monodromyTransport_zero_right c⟩

-- At `e = 2`, the transport of `N_norm = E₀₁ / 2` along `2 ℓ` is `1 - ℓ E₀₁`, the transport of
-- `N_raw = E₀₁` along `ℓ`.
example (ℓ : K) :
    monodromyTransport (2 * ℓ) ((2 : K)⁻¹ • mono K) = 1 - ℓ • mono K ∧
      monodromyTransport (2 * ℓ) ((2 : K)⁻¹ • mono K) = monodromyTransport ℓ (mono K) := by
  refine ⟨?_, monodromyTransport_mul_inv_smul two_ne_zero ℓ _⟩
  rw [monodromyTransport_mul_inv_smul two_ne_zero, monodromyTransport_eq_one_sub_smul mono_sq]

-- Pairing `ℓ` with `N_norm` gives `1 - (ℓ / 2) E₀₁` instead, which differs when `ℓ ≠ 0`.
example {ℓ : K} (hℓ : ℓ ≠ 0) :
    monodromyTransport ℓ ((2 : K)⁻¹ • mono K) = 1 - (ℓ / 2) • mono K ∧
      monodromyTransport ℓ ((2 : K)⁻¹ • mono K) ≠
        monodromyTransport (2 * ℓ) ((2 : K)⁻¹ • mono K) := by
  have hsq : ((2 : K)⁻¹ • mono K) ^ 2 = 0 := by rw [smul_pow, mono_sq, smul_zero]
  rw [monodromyTransport_eq_one_sub_smul hsq, monodromyTransport_eq_one_sub_smul hsq, smul_smul,
    smul_smul]
  refine ⟨by rw [div_eq_mul_inv], fun h ↦ hℓ ?_⟩
  have := congr_fun₂ h 0 1
  simp at this
  linear_combination -this

-- For `N ^ 2 = 0`, the transports along `c` and `d` compose to the transport along `c + d`, which
-- is `1 - (c + d) N`.
example {A : Type*} [Ring A] [Algebra K A] [Module ℚ A] {N : A} (hN : N ^ 2 = 0) (c d : K) :
    monodromyTransport c N * monodromyTransport d N = monodromyTransport (c + d) N ∧
      monodromyTransport (c + d) N = 1 - (c + d) • N :=
  ⟨(monodromyTransport_add ⟨2, hN⟩ c d).symm, monodromyTransport_eq_one_sub_smul hN (c + d)⟩

end TauCeti.MonodromyTransportChecks
